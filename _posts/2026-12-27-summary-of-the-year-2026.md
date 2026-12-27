---
layout: post
title:  "Summary of the Year 2026"
---

In the last weekend of 2026, I'll spend some time to review what I have learned and written in the past year and see what I probably will do in the next year.

## Things I Have Read

I read (or [listen to](/myblog/2026/09/13/termux-hosting.html)) [Hacker News](https://news.ycombinator.com/) on daily basis and have found lots of interesting articles. These are the once I have finished reading (or at least have read 80% of the content to understand what's going on) and want to read again later.

Math-related:
- [What Gödel Discovered](https://stopa.io/post/269): Gödel's incompleteness theorem explained using lisp notations.
- [How real are real numbers?](https://arxiv.org/abs/math/0411418): Maybe real numbers is just a [spherical cow](https://wwwencyclopedia.thefreedictionary.com/Spherical+cow#1) in mathematics and the abstraction creates some interesting paradoxes.
- [A Tale of Dynamic Programming](https://iagoleal.com/posts/dynamic-programming/): Explains what DP is and why it's involved in solving Leetcode problems and reinforcement learning.
- [Connections in Math: the two kinds of random](https://stillthinking.net/posts/connections-in-math-two-kinds-of-random/): The key difference between a string in digits of \(\pi\) and a string of (true) random numbers is that the Kolmogorov complexity of the latter is significantly larger.

Programming-related:
- [Lil' Fun Langs](https://taylor.town/scrapscript-000) and [their guts](https://taylor.town/scrapscript-001): Some small ML-style programming languages.
- [What Color is Your Function?](https://journal.stuffwithstuff.com/2015/02/01/what-color-is-your-function/): The ergonomic problem of async/sync function in programming language. The problem can be generalized to cases where there are two incompatible ways of doing things like `const` v.s. non-`const` in C++.
- [Parse, don’t validate](https://lexi-lambda.github.io/blog/2019/11/05/parse-don-t-validate/): When designing API, use special types to make your partial function total rather than returning types that needs to be validated later. The idea is restated in [C++](https://derekrodriguez.dev/parse-dont-validate-through-the-years-with-c-/) and [Rust](https://harudagondi.space/blog/parse-dont-validate-and-type-driven-design-in-rust/).

"Softer" articles about software engineering:
- [Terrible Software](https://terriblesoftware.org/) has some great posts about soft skills as software engineer.
- [The Decoherence Trap](https://maevyn.codes/decoherence): Why I think AI won't solve software engineering, and we still need to understand the system we are building in LLM era.

Some literature I have read and are in public domain:
- [Frankenstein; or, The modern Prometheus](https://www.gutenberg.org/ebooks/84): Despite being categorized as horror tales, It's not very horrible, and I'm quite sympathetic to the monster.
- [The Great Gatsby](https://www.gutenberg.org/ebooks/64317): Living in a big city and not quite get used to its lifestyle and circles, I find myself in the same situation as Nick, except that I don't have a wealthy neighbor like Mr. Gatsby.

## Things I Want to Read

These are the posts I haven't read or have only read a small portion, so I won't make any comment. Hopefully I'll finish them next year.
- [Why Writing Correct Software Is Hard](https://pron.github.io/posts/correctness-and-complexity)
- [Understanding the VP \(\neq\) VNP Proof](https://www.daniellowengrub.com/blog/2026/11/29/vnp)
- [The algebra of dependent types](https://dotat.at/@/2025-05-28-types.html)
- [How to prove equations using diagrams](https://www.epatters.org/post/e-graphs-1/)
- [Notes on the complex roots of unity](https://eli.thegreenplace.net/2026/notes-on-the-complex-roots-of-unity/)
- [Music theory for programmers](https://runjs.app/blog/music-theory-for-programmers)
- [What Rose Petals Teach Us about Induction](https://www.oranlooney.com/post/rose-petals/)
- [Everything Is Logarithms](https://alexkritchevsky.com/2026/05/25/everything-is-logarithms.html)

## Things I Have Written

My blog posts are less organized than the posts mentioned above, but at least some of them are enjoyable to read.

For me, working on a small project is the best way to learn a new concept or language:
- I [implemented wave function collapse algorithm in J](/myblog/2026/03/14/wave-function-collapse-algorithm-in-j.html) and [tacitfied it](/myblog/2026/06/28/tacitfy-my-j-program.html) to understand the basics of array languages. I didn't go further because I haven't found any use case of it and I don't want to remember lots of primitives.
- I learned HM-style type inference by [implementing a type inference system for the interpreter I wrote](/myblog/2026/05/10/implementing-hm-type-inference-system.html).
- I [designed an interpreter and analyzer for a small language](/myblog/2026/07/19/data-flow-analysis-with-stapl.html) to understand data flow analysis.

And there are posts that try to explain the beauty of the world using simple math:
- [Why 80% of the words in a long book consists of only 20% of the corpus](/myblog/2026/03/29/designing-80-20-rule-languages.html),
- [What trick does painters use to make their paintings look realistic](/myblog/2026/12/06/math-behind-realistic-paintings.html)

I also try to connect between things I learn in novel ways:
- [Category theory can be used to explained typed lambda calculus and borrow checker in Rust](/myblog/2026/09/27/type-systems-categorically.html),
- [Computation theory can be used to (partly) explain operating systems](/myblog/2026/11/15/systems-and-computation-theory.html)

## Things To Do

By thinking about what I have done and what I'm doing, It's clear that what I'll need to do next year:
- Finish my reading list.
- Finish the project I'm currently doing, namely CS144 and 6.5840 in Rust.
- Finish what I have said to be done in my posts:
  - Finish the soundness proof of my type inference system.
  - Explain monoidal category using wiring diagrams.
  - Explain Haskell's reflection mechanism.
  - Learn about [Grothendieck universe](https://en.wikipedia.org/wiki/Grothendieck_universe) to understand how to make \(\mathsf{Set}\) and \(\mathsf{Cat}\) valid categories.
- Do some small projects:
  - Building a simulation engine to learn rigid-body physics.
  - Build something using an unfamiliar programming language like Forth or Erlang.
- Read more non-technical books.
- Be more public and make some friends.
