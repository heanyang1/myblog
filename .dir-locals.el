;;; .dir-locals.el --- Local variables for the blog  -*- lexical-binding: t; -*-

;; Load the `blog-host' command (M-x blog-host) the first time a file
;; in this repository is visited.  Emacs will ask whether to run the
;; eval form the first time; answer `!' to remember the choice.

((nil . ((eval . (unless (featurep 'blog)
                   (load (expand-file-name
                          "blog.el"
                          (locate-dominating-file default-directory ".dir-locals.el"))
                         nil t))))))
