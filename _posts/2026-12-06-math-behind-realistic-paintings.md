---
layout: post
title:  "The Math behind Realistic Paintings"
---

Here's a painting drawn by [Simone Martini](https://en.wikipedia.org/wiki/Simone_Martini) in 1333 (source: [Wikipedia](https://commons.wikimedia.org/wiki/Special:Redirect/page/125636410), courtesy of Diego Delso, licensed under CC BY-SA-4.0):
![1](/myblog/assets/2026-12-06/1.jpg)

and another painting of the same topic by [Leonardo da Vinci](https://en.wikipedia.org/wiki/Leonardo_da_Vinci) about 150 years later (source: [Wikipedia](https://commons.wikimedia.org/wiki/Special:Redirect/page/13514513), public domain):
![2](/myblog/assets/2026-12-06/2.jpg)

The latter looks much more realistic, partly because it uses a trick called [perspective](https://en.wikipedia.org/wiki/Perspective_(graphical)) developed by painters in [the Renaissance](https://en.wikipedia.org/wiki/Renaissance) [^realistic]. In this post, I'll derive perspective from first principle using math, reveal the connection between perspective and projective geometry and explain why the painting looks realistic.

I'll assume that the reader have a decent understanding of linear algebra.

[^realistic]: Of course, perspective is not the only reason the painting looks more realistic. For example, Leonardo probably knows more about anatomy, so the posture looks more natural.

## Affine Spaces

We need a definition about what it means for a painting to be realistic. Informally, a painting is realistic if it feels like we are looking into the real world (or the world in the painters' mind) when looking at the painting. The world can just be \(\mathbb{R}^3\), [^world] but we can define it as a 3-dimensional *affine space* to highlight some of its properties.

[^world]: For simplicity, I'm ignoring the paintings that reflect spaces that aren't isomorphic to or can't be embedded into \(\mathbb{R}^3\).

**Definition.**\label{def:affine-space} An *affine space* is a set \(A\) (whose elements are called *points*) with a vector space \(\overrightarrow{A}\) and an operator \(+:A\times\overrightarrow{A}\to A\) such that
1. Let \(0\) be the zero vector in \(\overrightarrow{A}\), then \(a+0=a\) for every \(a\in A\).
2. For every \(v,w\in\overrightarrow{A}\) and \(a\in A\), \((a+v)+w=a+(v+w)\).
3. For every \(a\in A\), the mapping \(\overrightarrow{A}\to A:v\mapsto a+v\) is a bijection.

The *dimension* of \(A\) is defined as the dimension of \(\overrightarrow{A}\).

I'll list some simple properties that can be used as an exercise to check your understanding of the definition:

**Proposition.**\label{prop:affine-space} Let \(A\) be an affine space and \(\overrightarrow{A}\) be its vector space, then
1. For every \(a,b\in A\), there exists a unique vector \(u\in\overrightarrow{A}\) such that \(b=a+u\). \(u\) is usually denoted as \(b-a\).
2. For every \(v\in\overrightarrow{A}\), \(A\to A:a\mapsto a+v\) is bijection.
3. A vector space \(V\) is also an affine space.

*proof.*
1. by the third requirement, \(f_a:v\mapsto a+v\) is bijection, so for every \(b\in A\), there exists a vector \(u\) such that \(b=f_a(u)=a+u\).
2. For every \(a,b\in A\), if \(a+v=b+v\), then
   \[a=a+(v+(-v))=(a+v)+(-v)=(b+v)+(-v)=b+(v+(-v))=b,\]
   so \(g_v:a\mapsto a+v\) is injection.

   For every \(b\in A\), there exists a point \(a:=b+(-v)\) such that
   \[a=a+v+(-v)=(a+v)+(-v)=b+(-v)\Rightarrow b=a+v=g_v(a),\]
   therefore \(g_v\) is surjection.
3. The vector space is \(V\) itself and \(+\) is the addition in \(V\). It's trivial to verify that the requirements are satisfied. \(\Box\)

The binary operator \(-\) defined above works very well with the unary operator \(-\) defined in the vector spaces.

**Lemma.**\label{lem:affine-minus} Let \(A\) be an affine space and \(a,b\in A\), then \(-(a-b)=b-a\).

*proof.* Let \(u=a-b\), then \(a=b+u\) and \(a+(-u)=b\), therefore \(-u=b-a\). \(\Box\)

I don't really know how to define paintings, but paintings usually refers to something that can be displayed on a 2-dimensional plane, so we can define it as a subset of a 2-dimensional *affine subspace* (let's call it a *canvas*) of the world we are living in.

**Definition.**\label{def:affine-subspace} An *affine subspace* \(B\) of an affine space \(A\) is a subset of \(A\) such that there exists a point \(b\in B\) such that \(\overrightarrow{B}=\{x-b|x\in B\}\) is a linear subspace of \(\overrightarrow{A}\).

**Proposition.**\label{prop:affine-subspace} For the affine subspace \(B\) defined above,
1. \(B=\{b+v|v\in\overrightarrow{B}\}\).
2. \(B=\{b'+v|v\in\overrightarrow{B}\}\) for every \(b'\in B\), so there is nothing special about the point we have chosen.
3. \(B\) is an affine space.

*proof.* (1) For every \(x\in B\), \(x-b\in\overrightarrow{B}\). Let \(v=x-b\in\overrightarrow{B}\), then \(x=b+v\) by definition of \(-\), therefore \(x\in\{b+v|v\in\overrightarrow{B}\}\), which means that \(B\subseteq\{b+v|v\in\overrightarrow{B}\}\).

For every \(x\in\{b+v|v\in\overrightarrow{B}\}\), there exists a \(u\in\overrightarrow{B}\) such that \(x=b+u\). Because \(u\in\overrightarrow{B}\), therefore there exists \(y\in B\) such that \(u=y-b\), which means that \(y=b+u=x\). Therefore \(x\in B\) and thus \(\{b+v|v\in\overrightarrow{B}\}\subseteq B\).

(2) For a point \(b+v\) where \(v\in\overrightarrow{B}\) and a point \(b'\in B\), we have \(b+v=b'+(b-b')+v\). By \ref{lem:affine-minus}, \((b-b')+v=-(b'-b)+v\in\overrightarrow{B}\), therefore \(b'+(b-b')+v\in\{b'+v|v\in\overrightarrow{B}\}\) and \(B\subseteq\{b'+v|v\in\overrightarrow{B}\}\).

The other way should be similar except that you don't need to use the lemma.

(3) Proving the three requirements:
1. Because \(\overrightarrow{B}\) is a linear subspace of \(\overrightarrow{A}\), therefore \(0\in\overrightarrow{B}\) is also the zero of \(\overrightarrow{A}\). Because \(a+0=a\) for every \(a\in A\), therefore \(a+0=a\) for every \(a\in B\).
2. For every \(v,w\in\overrightarrow{B}\), \(v,w\) are also vector in \(\overrightarrow{A}\). Because \((a+v)+w=a+(w+v)\) holds for every \(a\in A\), so it holds for every \(a\in B\).
3. This is the direct result of (2).

To better describe the paintings and the world, we need a coordinate frame to encode the positions.

**Definition.**\label{def:affine-frame} An *affine frame* \((o,v_1,\dots,v_n)\) of an \(n\)-dimensional affine space \(A\) consists of a point of origin \(o\in A\) and a basis \((v_1,\dots,v_n)\) of \(\overrightarrow{A}\).

**Proposition.**\label{prop:affine-frame} Let \((o,v_1,\dots,v_n)\) be an affine frame of \(A\). For every point \(p\in A\), there exists an unique sequence \(\lambda_1,\dots,\lambda_n\) such that \(p=o+\lambda_1v_1+\dots+\lambda_nv_n\). \((\lambda_1,\dots,\lambda_n)\) is called the *affine coordinate* of \(p\) over the affine frame \((o,v_1,\dots,v_n)\).

*proof.* By the first result of \ref{prop:affine-space}, there exists a unique vector \(u\in\overrightarrow{A}\) such that \(p=o+u\). Because \((v_1,\dots,v_n)\) is a basis of \(\overrightarrow{A}\), there exists a unique sequence \(\lambda_1,\dots,\lambda_n\) such that \(u=\lambda_1v_1+\dots+\lambda_nv_n\). \(\Box\)

**Remark.**\label{rem:affine-vector} If an affine space \(A\) is also a vector space (as described in the third result of \ref{prop:affine-space}), then both \(o\) and \(v_i\) are vectors. This becomes handy when discussing the \(n\) dimensional subspace of an \(n+1\) dimensional affine space \(A\): let \((o,v_1,\dots,v_n)\) be a frame of an affine subspace \(B\) of \(A\). If \(o\notin\overrightarrow{B}\), then \(o\) is linearly independent of \(v_i\), so \((o,v_1,\dots,v_n)\) becomes a basis of \(A\). \ref{prop:affine-frame} says that every point in \(B\) will have the coordinate with the form \((1,\lambda_1,\dots,\lambda_n)\) over the basis \((o,v_1,\dots,v_n)\).

Although \ref{rem:affine-vector} applies to any vector space with any basis, in most examples in this post, we will use \(\mathbb{R}^3\) as the affine space (which is also a vector space) and \(((0,0,1),(1,0,0),(0,1,0))\) as the affine frame of the canvas (as well as the basis of the world). Intuitively, the canvas is the plane \(z=1\).

The action of painting something can be seen as a (partial) function that maps the world (which is an affine space) to a subset of the canvas (which is an affine subspace of the world). The function can be partial because the physics disallows some point in the world to be on the painting, or the artist simply doesn't want to.

An *affine map* from the world to the affine subspace generates a valid painting under this definition.

**Definition.**\label{def:affine-map} Let \(A,B\) be affine spaces. An *affine map* \(f\) is a function \(A\to B\) such that
\[\overrightarrow{f}:\begin{aligned}
\overrightarrow{A}&\to\overrightarrow{B} \\
a-b&\mapsto f(a)-f(b)
\end{aligned}\]
is a well-defined linear map.

**Proposition.**\label{prop:affine-map} Let \(f:A\to B\) be an affine map, then for every \(a\in A\) and \(v\in\overrightarrow{A}\), \(f(a+v)=f(a)+\overrightarrow{f}(v)\).

*proof.* Because \(v=(a+v)-a\) and \(\overrightarrow{f}\) is well-defined, therefore \(\overrightarrow{f}(v)=\overrightarrow{f}((a+v)-a)=f(a+v)-f(a)\). \(\Box\)

Combining \ref{prop:affine-frame} and \ref{prop:affine-map}, we can describe an affine map \(f\) using the matrix of \(\overrightarrow{f}\) and the point \(f(o)\).

**Example.**\label{ex:isometric} Given a point \((0,0,0)\in\mathbb{R}^3\), we can define an affine map \(f\) that maps everything to the subspace with frame \(((0,0,1),(1,0,0),(0,1,0))\) using the matrix
\[\frac{1}{\sqrt{6}}\begin{bmatrix}
\sqrt{3} & 0 & -\sqrt{3} \\
-1 & 2 & -1 \\
0 & 0 & 0 \\
\end{bmatrix}\]
and \(f((0,0,0))=(0,0,1)\).

The following is the image of unit cube and three vectors \(e_1=(1.7,0,0),e_2=(0,1.7,0),e_3=(0,0,1.7)\) under \(f\), assuming that the screen is the plane \(z=1\) [^generated]. Note that the length of the edges of the cube are the same because \(f\) is an [isometric projection](https://en.wikipedia.org/wiki/Isometric_projection):
```tikz
\documentclass[tikz]{standalone}
\usepackage{amsmath,amssymb}
\usetikzlibrary{arrows.meta}
\begin{document}
\begin{tikzpicture}[scale=1.9, font=\Large, line join=round, >={Stealth[length=2mm]}]
    % images of the unit vectors: (sqrt(3)/sqrt(6), -1/sqrt(6)) etc.
    \pgfmathsetmacro{\a}{sqrt(0.5)}
    \pgfmathsetmacro{\b}{sqrt(1/6)}
    \pgfmathsetmacro{\c}{sqrt(2/3)}
    % the vertices of the cube; (0,0,0) and (1,1,1) both project to (0,0)
    \coordinate (O) at (0,0);
    \coordinate (X) at (\a,-\b);
    \coordinate (Y) at (0,\c);
    \coordinate (Z) at (-\a,-\b);
    \coordinate (XY) at (\a,{\c-\b});
    \coordinate (XZ) at (0,{-\c});
    \coordinate (YZ) at (-\a,{\c-\b});
    % the outline and the visible edges at the near corner
    \draw (X) -- (XZ) -- (Z) -- (YZ) -- (Y) -- (XY) -- cycle;
    \draw (O) -- (XY);
    \draw (O) -- (XZ);
    \draw (O) -- (YZ);
    % the hidden edges, which are the images of the axes
    \draw[->,dashed] (O) -- (1.7*\a,-1.7*\b) node[below right] {$f(e_1)$};
    \draw[->,dashed] (O) -- (0,1.7*\c) node[right] {$f(e_2)$};
    \draw[->,dashed] (O) -- (-1.7*\a,-1.7*\b) node[below left] {$f(e_3)$};
\end{tikzpicture}
\end{document}
```

[^generated]: The tikz code is partially written by AI and is the only AI-generated thing in this post.

## Projective Spaces

Now we need to clarify what "feels like looking into the real world" means. For simplicity (and ease of drawing), let's consider the case of drawing an 1-dimensional picture that looks like a simple 2-dimensional world that only contain three points \(a,b,b'\). \(o\) in the picture is the viewer's eye and the vertical line is the canvas. The picture is a set of two points \(\{a_p,b_p\}\) and the function that represents the drawing is \(a\mapsto a_p,b\mapsto b_p,b'\mapsto b_p.\)
```tikz
\documentclass[tikz]{standalone}
\usepackage{amsmath,amssymb}
\begin{document}
\begin{tikzpicture}[scale=1.2]
  \node (eye)  at (0,0)      {$o$};
  \node (a)    at (4,2)      {$a$};
  \node [above left] (ac)   at (1,0.5)    {$a_p$};
  \filldraw[black] (1,0.5) circle (0.05);
  \node [below] (b)    at (3,-1)     {$b$};
  \filldraw[black] (3,-1) circle (0.05);
  \node (bf)   at (6,-2)     {$b'$};
  \node [below left] (bc)   at (1,-0.33)  {$b_p$};
  \filldraw[black] (1,-0.33) circle (0.05);
  \draw (1,2) -- (1,-2);
  \draw (a) -- (eye);
  \draw (bf) -- (eye);
\end{tikzpicture}
\end{document}
```

To simplify things:
- We only consider the affine spaces that are also a vector space, and always put the viewer's eye \(o\) at the point \(0\). This means that two points \(x,y\) will be mapped to the same point iff there exists \(\lambda\in K\backslash\{0\}\) such that \(x=\lambda y\).
- We assume that \(o\) is not on the canvas \(B\) (which makes sense in the real world), so by \ref{rem:affine-vector}, an affine frame of \(B\) automatically becomes a basis of \(A\).

Let \(A\) be a \(n+1\) dimensional vector space over field \(K\), \((v_0,v_1,\dots,v_n)\) be the affine frame of the subspace \(B\) and the basis of \(A\). Every point on \(B\) must has coordinate with the form \((1,\lambda_1,\dots,\lambda_n)\).

For a point \(x\in A\), if \(x\in\overrightarrow{B}\), then there exists \(\mu_i\in K\) such that \(x=\mu_1 v_1+\dots+\mu_n v_n\). It's impossible to find a \(\lambda\) such that \(\lambda x\) have the coordinate \((1,\lambda_1,\dots,\lambda_n)\).

If \(x\notin\overrightarrow{B}\), then there exists \(\mu_i\in K,\mu\in K\backslash\{0\}\) such that \(x=\mu v_0+\mu_1 v_1+\dots+\mu_n v_n\). Because \(\mu\neq 0\), we can easily construct the point we want:
\[f(x)=v_0+\frac{\mu_1}{\mu}v_1+\dots+\frac{\mu_n}{\mu}v_n.\tag{eq:realistic-painting}\]

There are some properties of Leonardo's painting above that can be explained using \ref{eq:realistic-painting}. For example, lines that are parallel in the world will meet at a point far away in the painting:

![3](/myblog/assets/2026-12-06/3.png)

Let
\[X=\{\lambda v_0+\lambda_1v_1+\dots+\lambda_nv_n|\lambda\in K\backslash\{0\}\}\quad (\lambda_i\neq 0)\]
be a line. It will be mapped to
\[\left\{v_0+\frac{\lambda_1}{\lambda}v_1+\dots+\frac{\lambda_n}{\lambda}v_n|\lambda\in K\backslash\{0\}\right\}.\]

Because [^limits]
\[\lim\limits_{\lambda\to\infty}v_0+\frac{\lambda_1}{\lambda}v_1+\dots+\frac{\lambda_n}{\lambda}v_n=v_0,\]

[^limits]: Let's assume that we can calculate limits on \(V\). It should be fine since we only care about \(\mathbb{R}^{n+1}\).

Therefore there is a point \(v_0\) in the painting that represents a point at infinity, and every line that is parallel to \(X\) will intersects with \(X\) at this point.

Equation \ref{eq:realistic-painting} is good enough for painters as it tells us which point on the world can be painted and where the point will be on the painting, but mathematicians won't be satisfied because we still don't have a clear definition of realistic paintings. This leads us to the definition of [projective spaces](https://en.wikipedia.org/wiki/Projective_space):

**Definition.**\label{def:projective-space} Let \(V\) be a vector space over a field \(K\), the *projective space* \(\mathbf{P}(V)\) is the set of [equivalence classes](https://en.wikipedia.org/wiki/Equivalence_class) \((V\backslash\{0\})/\sim\), where \(x\sim y\) iff there exists \(\lambda\in K\backslash\{0\}\) such that \(x=\lambda y\).

The equivalence classes in a projective space are called *points*, which is odd because it's actually a line in \(V\), but reasonable for modeling the painting function because everything in an equivalence class will be mapped to a point if there is one.

Given a basis \((v_0,\dots,v_n)\) of \(V\), to represent a point \(x\) in \(\mathbf{P}(V)\), we can use the coordinate of its representative. Suppose the representative's coordinate is \((\lambda_0,\lambda_1,\dots,\lambda_n)\), then we denote \([\lambda_0:\lambda_1:\dots:\lambda_n]\) as the *homogeneous coordinate* of \(x\) in \(\mathbf{P}(V)\). The coordinate is not unique since for every \(\lambda\in K\backslash\{0\}\), \([\lambda\lambda_0:\lambda\lambda_1:\dots:\lambda\lambda_n]\) is also a homogeneous coordinate of \(x\).

Now we are able to define realistic paintings using a well-defined function. \(\mathbf{P}(\overrightarrow{B})\) is used to exclude the points that are on \(\overrightarrow{B}\):

**Definition.**\label{def:realistic-painting} Let \(A,B,(v_0,v_1,\dots,v_n)\) be the same as definitions above. A *realistic painting* is a function
\[f:\begin{aligned}
\mathbf{P}(A)\backslash\mathbf{P}(\overrightarrow{B})&\to B \\
[\mu:\mu_1:\dots:\mu_n]&\mapsto v_0+\frac{\mu_1}{\mu}v_1+\dots+\frac{\mu_n}{\mu}v_n.
\end{aligned}\]

It's easy to verify that this function is a bijection.

## Closing Thought

Projective geometry is a deep topic, but we have to stop here because I don't know much about it besides basic concepts. I'm writing this post so these ideas won't stuck in my head, not because I'm an expert on geometry, computer graphics or fine art. I won't recommend any further reading for the same reasons.

The definitions of this post are from Wikipedia pages. The idea of using the same set of vectors to represent the basis of \(A\) and the affine frame of \(B\) is from *Introduction to Algebra, Part II: Linear Algebra* by A.I.Kostrikin. I have only read the Chinese version (代数学引论 第2卷，线性代数) published by the Higher Education Press (Beijing), ISBN: 978-7-04-021491-8.

I'll stop learning and writing math for a while to do some programming projects by hand to keep my coding skills from degrading as AI agents are writing 99% of my code at work. Here are the skeleton code of the projects:
- [Stanford CS 144 labs in Rust](https://github.com/heanyang1/cs144-rs)
- [MIT 6.5840 labs in Rust](https://github.com/heanyang1/6.5840-rs.git)

My solutions will not be published online because they are still being used as assignments of the courses, but maybe I'll write about how Rust can make these assignments easier to write.

