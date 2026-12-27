;;; blog.el --- Host the Jekyll blog in this repository  -*- lexical-binding: t; -*-

;;; Commentary:

;; Provides the `blog-host' command, which runs `bundle exec jekyll
;; serve' in the blog directory and shows the server log in the
;; `*blog-server*' buffer.  Jekyll regenerates the site automatically
;; as files change.  When the server is up, the site URL is opened in
;; a web browser and the window showing the log is closed (the buffer
;; itself remains available for inspection).
;;
;; It also provides `blog-insert-post-link', which inserts a
;; Markdown link to another post in this blog at point.
;;
;; This library is loaded automatically by .dir-locals.el the first
;; time a file in this repository is visited, so these commands are
;; available only while working on this blog.  Nothing goes in your
;; init file; answer `!' if Emacs asks about the eval form the first
;; time.

;;; Code:

(require 'subr-x)

(defgroup blog nil
  "Serve the Jekyll blog in this repository."
  :group 'convenience)

(defcustom blog-directory
  (file-name-directory (or load-file-name buffer-file-name default-directory))
  "Root directory of the Jekyll blog."
  :type 'directory
  :group 'blog)

(defcustom blog-url "http://127.0.0.1:4000/myblog/"
  "URL where `jekyll serve' exposes the blog (baseurl included)."
  :type 'string
  :group 'blog)

(defcustom blog-buffer "*blog-server*"
  "Buffer showing the output of the Jekyll server process."
  :type 'string
  :group 'blog)

(defcustom blog-open-browser t
  "When non-nil, open `blog-url' once the server is ready."
  :type 'boolean
  :group 'blog)

(defcustom blog-gem-bin-globs
  '("~/.local/share/gem/ruby/*/bin" "~/.gem/ruby/*/bin")
  "Globs searched for `bundle' when it is not on `exec-path'.
GUI Emacs does not inherit the shell's PATH, so `bundle'
installed with the user gem directory is typically only
reachable through one of these."
  :type '(repeat string)
  :group 'blog)

(defun blog--gem-bin-dir-with-bundle ()
  "Return the first gem bin directory from `blog-gem-bin-globs'
containing a `bundle' executable, or nil."
  (catch 'found
    (dolist (glob blog-gem-bin-globs)
      (dolist (dir (file-expand-wildcards glob))
        (when (file-executable-p (expand-file-name "bundle" dir))
          (throw 'found (expand-file-name dir)))))
    nil))

(defun blog--find-bundle ()
  "Return (BUNDLE-PROGRAM . BIN-DIR) for running `bundle'.
BUNDLE-PROGRAM is the executable to run and BIN-DIR is the gem
bin directory containing it, or nil when `bundle' is already on
`exec-path'.  Signal an error if it is nowhere to be found."
  (let* ((on-path (executable-find "bundle"))
         (dir (or on-path (blog--gem-bin-dir-with-bundle))))
    (unless dir
      (error "blog-host: cannot find `bundle' on `exec-path' or in %s; \
install bundler or customize `blog-gem-bin-globs'"
             (mapconcat #'identity blog-gem-bin-globs ", ")))
    (if on-path
        (cons on-path nil)
      (cons (expand-file-name "bundle" dir) dir))))

(defun blog--live-process ()
  "Return the live Jekyll server process, or nil."
  (let ((buffer (get-buffer blog-buffer)))
    (when buffer
      (let ((proc (get-buffer-process buffer)))
        (and (process-live-p proc) proc)))))

(defun blog--filter (proc string)
  "Insert PROC output STRING into the server buffer; open site when ready."
  (when (buffer-live-p (process-buffer proc))
    (with-current-buffer (process-buffer proc)
      (let ((follow (= (point) (process-mark proc))))
        (save-excursion
          (goto-char (process-mark proc))
          (insert string)
          (set-marker (process-mark proc) (point)))
        (when follow
          (goto-char (process-mark proc))))
      ;; Jekyll prints e.g. "Server address: http://127.0.0.1:4000/myblog/";
      ;; prefer the URL it reports over `blog-url'.
      (when (string-match-p "Server address" string)
        (let ((url (or (and (string-match "Server address: \\(.+\\)" string)
                            (match-string 1 string))
                       blog-url)))
          (message "blog-host: serving at %s" url)
          (when blog-open-browser
            (browse-url url))
          ;; The server is up: close the window(s) showing this log.
          ;; The buffer stays alive for inspection (it is shown again
          ;; if the server later exits abnormally).
          (quit-windows-on (current-buffer)))))))

(defun blog--sentinel (proc event)
  "Report when the Jekyll server PROC exits with EVENT."
  (when (memq (process-status proc) '(signal exit))
    (message "blog-host: server %s" (string-trim event))
    ;; Show the log so the error (e.g. missing `bundle', port in use)
    ;; is visible.
    (when (and (/= 0 (process-exit-status proc))
               (buffer-live-p (process-buffer proc)))
      (display-buffer (process-buffer proc)))))

;;;###autoload
(defun blog-host ()
  "Start hosting the blog with `bundle exec jekyll serve'.

The server log goes to the `*blog-server*' buffer, whose window
closes automatically once the server is ready (the buffer
itself is kept; it is shown again if the server exits
abnormally).  Does nothing if the server is already running.
If `bundle' is not on `exec-path'
(as happens in GUI Emacs, which does not inherit the shell's PATH),
the gem directories in `blog-gem-bin-globs' are searched."
  (interactive)
  (if (blog--live-process)
      (message "blog-host: already running at %s" blog-url)
    (let* ((default-directory blog-directory)
           (bundle (blog--find-bundle)))
      (with-current-buffer (get-buffer-create blog-buffer)
        (let ((inhibit-read-only t))
          (erase-buffer))
        (message "blog-host: starting Jekyll server in %s..."
                 (abbreviate-file-name blog-directory))
        ;; Put the gem bin directory on the PATH of Emacs and of the
        ;; server process, so `bundle' and anything it spawns resolve.
        (let* ((bin-dir (cdr bundle))
               (exec-path (if bin-dir (cons bin-dir exec-path) exec-path))
               (process-environment
                (if bin-dir
                    (cons (concat "PATH=" bin-dir path-separator
                                  (getenv "PATH"))
                          process-environment)
                  process-environment))
               (proc (start-process "jekyll-serve" (current-buffer)
                                    (car bundle) "exec" "jekyll" "serve")))
          (set-process-filter proc #'blog--filter)
          (set-process-sentinel proc #'blog--sentinel)
          (display-buffer (current-buffer)))))))

(defun blog--baseurl ()
  "Return the site's baseurl without a trailing slash.
Read from `_config.yml' in `blog-directory', or return the
empty string when it is missing or has no baseurl."
  (let ((config (expand-file-name "_config.yml" blog-directory)))
    (if (not (file-readable-p config))
        ""
      (with-temp-buffer
        (insert-file-contents config)
        (goto-char (point-min))
        (if (not (re-search-forward "^baseurl:[ \t]*\\(.*?\\)[ \t]*$" nil t))
            ""
          (string-trim-right
           (blog--yaml-string (match-string 1))
           "/"))))))

(defun blog--yaml-string (value)
  "Parse the YAML scalar VALUE, ignoring any trailing comment."
  (let ((value (string-trim value)))
    (cond
     ((string-match "\\`\"\\(\\(?:[^\"\\\\]\\|\\\\.\\)*\\)\"" value)
      (replace-regexp-in-string
       "\\\\\\(.\\)" "\\1" (match-string 1 value)))
     ((string-match "\\`'\\(\\(?:[^']\\|''\\)*\\)'" value)
      (replace-regexp-in-string "''" "'" (match-string 1 value)))
     (t (string-trim (car (split-string value "#")))))))

(defun blog--front-matter (file)
  "Return an alist of top-level scalar fields from FILE's YAML front matter.
Keys and values are strings; values are parsed with `blog--yaml-string'."
  (with-temp-buffer
    (insert-file-contents file nil nil 8192)
    (goto-char (point-min))
    (when (looking-at "---[ \t]*\n")
      (forward-line 1)
      (let ((start (point))
            (end (and (re-search-forward "^---[ \t]*$" nil t)
                      (match-beginning 0)))
            fields)
        (when end
          (goto-char start)
          (while (re-search-forward
                  "^\\([A-Za-z0-9_-]+\\):[ \t]*\\(.*\\)$" end t)
            (let ((key (match-string-no-properties 1))
                  (raw (match-string-no-properties 2)))
              (push (cons key (blog--yaml-string raw)) fields)))
          (nreverse fields))))))

(defun blog--series-descriptions ()
  "Return an alist mapping series keys to descriptions from `_data/series.yml'."
  (let ((file (expand-file-name "_data/series.yml" blog-directory))
        (current nil)
        descriptions)
    (when (file-readable-p file)
      (with-temp-buffer
        (insert-file-contents file)
        (goto-char (point-min))
        (while (not (eobp))
          (cond
           ((looking-at "^[ \t]*\\(?:#.*\\)?$"))
           ((looking-at "^\\([A-Za-z0-9_-]+\\):[ \t]*\\(?:#.*\\)?$")
            (setq current (match-string-no-properties 1)))
           ((and current
                 (looking-at "^[ \t]+description:[ \t]*\\(.*\\)$"))
            (let ((raw (match-string-no-properties 1)))
              (push (cons current (blog--yaml-string raw))
                    descriptions))))
          (forward-line 1))))
    descriptions))

(defun blog--series-post-lessp (a b)
  "Return non-nil when series post A comes before B.
Mirrors `_plugins/series.rb': posts with `series_order' come first,
then by date, then by file path."
  (let ((order-a (plist-get a :series-order))
        (order-b (plist-get b :series-order)))
    (cond
     ((and order-a order-b (/= order-a order-b)) (< order-a order-b))
     ((and order-a (not order-b)) t)
     ((and order-b (not order-a)) nil)
     ((not (equal (plist-get a :date) (plist-get b :date)))
      (string< (plist-get a :date) (plist-get b :date)))
     (t (string< (plist-get a :file) (plist-get b :file))))))

(defun blog--posts ()
  "Return a list of posts in this blog, newest first.
Each element is a plist with :title, :date, :url and :file.  Posts
belonging to a series also have :series, :series-part, :series-size
and :series-description."
  (let* ((dir (expand-file-name "_posts" blog-directory))
         (baseurl (blog--baseurl))
         (current (and buffer-file-name
                       (expand-file-name buffer-file-name)))
         raw-posts)
    (dolist (file (and (file-directory-p dir) (directory-files dir t)))
      (let ((name (file-name-nondirectory file)))
        (when (and (not (string-prefix-p "." name))
                   (not (equal (expand-file-name file) current))
                   (string-match
                    "\\`\\([0-9]\\{4\\}\\)-\\([0-9]\\{2\\}\\)-\\([0-9]\\{2\\}\\)-\\(.+\\)\\.[^.]*\\'"
                    name))
          (let* ((year (match-string 1 name))
                 (month (match-string 2 name))
                 (day (match-string 3 name))
                 (slug (match-string 4 name))
                 (date (concat year "-" month "-" day))
                 (fields (blog--front-matter file))
                 (title (cdr (assoc "title" fields)))
                 (series (cdr (assoc "series" fields)))
                 (order-raw (cdr (assoc "series_order" fields)))
                 (order (and order-raw
                             (string-match-p "\\`[0-9]+\\'" order-raw)
                             (string-to-number order-raw))))
            (when (and series (string-empty-p series))
              (setq series nil))
            (push (list :title (if (and title (not (string-empty-p title)))
                                   title
                                 (file-name-nondirectory
                                  (file-name-sans-extension file)))
                        :date date
                        :url (format "%s/%s/%s/%s/%s.html"
                                     baseurl year month day slug)
                        :file (expand-file-name file)
                        :series series
                        :series-order order)
                  raw-posts)))))
    ;; Work out each series' part numbers and description, like series.rb.
    (let ((groups (make-hash-table :test #'equal))
          (info (make-hash-table :test #'equal))
          (descriptions (blog--series-descriptions)))
      (dolist (post raw-posts)
        (let ((series (plist-get post :series)))
          (when series
            (puthash series (cons post (gethash series groups)) groups))))
      (maphash
       (lambda (series group)
         (let* ((sorted (sort group #'blog--series-post-lessp))
                (size (length sorted))
                (description (cdr (assoc series descriptions)))
                (part 0))
           (dolist (post sorted)
             (setq part (1+ part))
             (puthash (plist-get post :file)
                      (list :series-part part
                            :series-size size
                            :series-description description)
                      info))))
       groups)
      (sort (mapcar (lambda (post)
                      (let ((extra (gethash (plist-get post :file) info)))
                        (if extra (append post extra) post)))
                    raw-posts)
            (lambda (a b)
              (let ((date-a (plist-get a :date))
                    (date-b (plist-get b :date)))
                (if (equal date-a date-b)
                    (string> (plist-get a :file) (plist-get b :file))
                  (string> date-a date-b))))))))

(defun blog--post-label (post)
  "Return the completion label for POST, including series information."
  (let ((series (plist-get post :series))
        (part (plist-get post :series-part))
        (size (plist-get post :series-size))
        (description (plist-get post :series-description)))
    (concat
     (plist-get post :title)
     (if series
         (format " (%s %s%s)"
                 (if (and part size (> size 1))
                     (format "Part %d/%d of" part size)
                   "series")
                 series
                 (if description (format ": %s" description) ""))
       "")
     (format " (%s)" (plist-get post :date)))))

(defun blog--read-post ()
  "Prompt for a blog post and return its plist."
  (let (candidates)
    (dolist (post (blog--posts))
      (push (cons (blog--post-label post) post) candidates))
    (unless candidates
      (user-error "blog: no other posts found in %s"
                  (expand-file-name "_posts" blog-directory)))
    (cdr (assoc (completing-read "Link to post: " candidates nil t)
                candidates))))

;;;###autoload
(defun blog-insert-post-link (&optional custom-text)
  "Insert a Markdown link to another post in this blog at point.
The post is chosen with completion from the posts in `_posts'.
With an active region, the region becomes the link text.  With prefix
argument CUSTOM-TEXT, prompt for the link text; otherwise use the
post's title."
  (interactive "P")
  (let* ((post (blog--read-post))
         (url (plist-get post :url))
         (title (plist-get post :title))
         (region (use-region-p))
         (beg (and region (copy-marker (region-beginning))))
         (end (and region (copy-marker (region-end) t))))
    (if region
        (progn
          (goto-char beg)
          (insert "[")
          (goto-char end)
          (insert "](" url ")")
          (set-marker beg nil)
          (set-marker end nil)
          (deactivate-mark))
      (let ((text (if custom-text
                      (read-string (format "Link text (default %s): " title)
                                   nil nil title)
                    title)))
        (insert (format "[%s](%s)" text url))))))

(provide 'blog)
;;; blog.el ends here
