# Formalization of "[Extremal Collections of $k$-Uniform Vectors](https://arxiv.org/abs/1801.09609)" by Joseph Briggs and Wesley Pegden

## Formalization by Trellis

## Paper targets

> The reference paper in [`paper/`](paper/) is a **corrected copy** of
> [arXiv:1801.09609](https://arxiv.org/abs/1801.09609): a few statements carry
> minor corrections (e.g. finiteness and nonemptiness hypotheses) relative to
> the arXiv version. The statements below — and the Lean formalization — follow
> the corrected paper.

| Label | Node | Statement |
|---|---|---|
| `t.main` | `Tablet.TMain` | Let $\mathbf{k}\in\mathbb Z_{\geq1}^s$. If $s=1$ (so $\mathbf{k}=(k)$ and $\mathcal{L}=(L)$), there is an $R_k$ such that for all $r\ge R_k$, $\mathrm{ex}_{\mathbb{F},L}(r,k)=\binom{r+1}{k}$ when $L=\{\ell\}$ and $k\ell=0$ in $\mathbb{F}$, and $=\lvert L\rvert^k\binom{r}{k}$ otherwise. If instead each $L_i=\{\ell_i\}$ is a singleton, then once $r\ge R_{\mathbf{k}}$, $\mathrm{ex}_{\mathbb{F},\mathcal{L}}(r,\mathbf{k})=\binom{r+1}{\mathbf{k}}$ when $\sum_i\ell_i k_i=0$, and $=\mathcal{L}^{\mathbf{k}}\binom{r}{\mathbf{k}}$ otherwise, where $\binom{r}{\mathbf{k}}$ is the multinomial $\binom{r}{k_1,\dots,k_s,\,r-\sum_i k_i}$ and $\mathcal{L}^{\mathbf{k}}=\prod_i\lvert L_i\rvert^{k_i}$. Moreover, in both cases any extremal matrix has only $r+1$ or $r$ nonzero rows, respectively. |
| `t.mainspecial` | `Tablet.TMainSpecial` | For every prime power $q$ and every integer $k\ge 0$, there is an $R_{k,q}$ such that for every integer $r\ge R_{k,q}$, $\mathrm{ex}_q(r,k)=\binom{r+1}{k}$ if $q=2$ and $k$ is even, and $\mathrm{ex}_q(r,k)=\binom{r}{k}(q-1)^k$ otherwise. |
| `t.co` | `Tablet.TCo` | Suppose $q$ is a prime power and $\mathbb{F}_q\ne\mathbb{F}_2$. For every integer $k\ge 0$, there is a $\bar R_{k,q}$ such that for every integer $r\ge\bar R_{k,q}$, $\overline{\mathrm{ex}}_q(r,k)=\binom{r}{k}(q-1)^{r-k}$. |
| `t.cononzero` | `Tablet.TCoNonzero` | Let $q$ be a prime power with $\mathbb{F}_q\ne\mathbb{F}_2$, and let $k\ge 1$. Then $\overline{\mathrm{ex}}_q(r,k)=\binom{r}{k}(q-1)^{r-k}$ for every integer $r\ge\max\{3q^2k,\,q^{1/2}k^{3/2}\}$. Furthermore, every extremal matrix has exactly $r$ rows and consists of all vectors in $\mathbb{F}_q^r$ having exactly $k$ zero entries. |
| `t.even` | `Tablet.TEven` | Let $\mathbf{k}\in\mathbb Z_{\geq0}^s$, and suppose either every $L_i$ in $\mathcal{L}$ has size $1$, or $s=1$ (so $\mathcal{L}=(L_1)$, $\mathbf{k}=(k_1)$). Then there is a $Q_{\mathbf{k}}$ such that for all $r\ge Q_{\mathbf{k}}$, the affine extremal number $\mathrm{aex}_{\mathbb{F},\mathcal{L}}(r,\mathbf{k})=\binom{r-1}{k_1}\lvert L_1\rvert^{k_1}$ when $s=1$ and $\lvert L_1\rvert>1$, and $=\binom{r}{\mathbf{k}}$ when every $\lvert L_i\rvert=1$. Moreover, if $\lVert\mathbf{k}\rVert\ge1$, any extremal collection consists of vectors that are zero except in $r-1$ (respectively $r$) common positions. |
| `c.idealbd` | `Tablet.CIdealBound` | Let $r,k\in\mathbb Z_{\geq0}$, let $q$ be a prime power, let $\mathbb{F}$ be any field with label vector $\mathcal{L}$, and let $\mathbf{k}\in\mathbb Z_{\geq0}^s$. Then $\overline{\mathrm{ex}}_q(r,k)\le\sum_{0\le i\le k}\binom{r}{i}(q-1)^{r-i}$, $\mathrm{ex}_{\mathbb{F},\mathcal{L}}(r,\mathbf{k})\le\sum_{\mathbf{k}'\preceq\mathbf{k}}\binom{r}{\mathbf{k}'}\mathcal{L}^{\mathbf{k}'}$, and $\mathrm{ex}_q(r,k)\le\sum_{0\le i\le k}\binom{r}{i}(q-1)^i$. |
| `c.kzero` | `Tablet.CKZero` | Let $q$ be a prime power and $r\in\mathbb Z_{\geq0}$. Then $\overline{\mathrm{ex}}_q(r,0)=(q-1)^r$. Furthermore, any matrix $M$ with no zero entries, of rank $r$, and with $(q-1)^r$ distinct columns has $r$ rows $\mathbf{u}_1,\dots,\mathbf{u}_r$ such that every row is a scalar multiple of some $\mathbf{u}_i$. |
| `c.multweights` | `Tablet.CMultipleWeights` | Let $S\subset\mathbb Z_{\geq0}^s$ be finite and nonempty, and write $S^*:=S\setminus\{\mathbf{0}\}$. Suppose either $\lvert L_i\rvert=1$ for every $i$, or $s=1$, and suppose that either every $(\mathcal{L},\mathbf{k})$ with $\mathbf{k}\in S^*$ is shifted or every such pair is not shifted. Then there is an $R_S$ such that for all $r\ge R_S$, $\mathrm{ex}_{\mathbb{F},\mathcal{L}}(r,S)$ equals $1$ if $S^*=\varnothing$, equals $\sum_{\mathbf{k}\in S}\binom{r+1}{\mathbf{k}}$ if $S^*\ne\varnothing$ and every $(\mathcal{L},\mathbf{k})$ with $\mathbf{k}\in S^*$ is shifted, and equals $\sum_{\mathbf{k}\in S}\mathcal{L}^{\mathbf{k}}\binom{r}{\mathbf{k}}$ if $S^*\ne\varnothing$ and every such pair is not shifted. Moreover, if $S^*\ne\varnothing$, any extremal matrix has only $r+1$ or $r$ nonzero rows, respectively. |

## Semantic closure

| Node | Definition |
|---|---|
| `Tablet.VectorFamily` | A finite vector family over $F$ is a row count $n$ together with a finite set $\mathcal C\subseteq F^{[n]}$ of columns (distinct by construction); it models a matrix by its set of columns. |
| `Tablet.LabelFamily` | A label family of length $s$ is a tuple $\mathcal{L}=(L_i)_{i\in[s]}$ of finite, nonempty, pairwise-disjoint sets of nonzero labels ($0\notin L_i$). |
| `Tablet.IsProfile` | A vector $x$ has exact profile $(\mathcal{L},\mathbf{k})$ if exactly $k_i$ of its coordinates lie in $L_i$ for every $i$, and every other coordinate is zero. |
| `Tablet.IsProfileUnion` | A vector is an $(\mathcal{L},S)$-vector if it has exact profile $(\mathcal{L},\mathbf{k})$ for at least one $\mathbf{k}\in S$. |
| `Tablet.IsShiftedProfile` | The pair $(\mathcal{L},\mathbf{k})$ is shifted if every $L_i=\{\ell_i\}$ is a singleton and $\sum_i k_i\ell_i=0$ in $F$; then every $(\mathcal{L},\mathbf{k})$-vector lies in the hyperplane $\sum_j x_j=0$. |
| `Tablet.LinearRank` | The linear rank of a vector family $\mathcal C$ over a field $F$ is $\dim_F\langle\mathcal C\rangle$, the dimension of the span of its columns. |
| `Tablet.AffineRank` | The augmented affine rank of $\mathcal C$ is the linear rank of $\{(1,x):x\in\mathcal C\}\subseteq F\times F^{[n]}$. |
| `Tablet.CoWeight` | The co-weight of a vector is the number of its zero coordinates. |
| `Tablet.AttainableCardinalities` | Given a rank measure $\rho$, a column predicate $P$, and $r\ge0$, the attainable cardinalities are the sizes $m$ of a set of $m$ distinct columns (over some row count) each satisfying $P$ and having $\rho$-rank at most $r$. |
| `Tablet.ProfileExtremal` | $\mathrm{ex}_{\mathbb{F},\mathcal{L}}(r,S)$ is the supremum of the sizes of finite sets of distinct $(\mathcal{L},S)$-columns, over every row count, whose linear rank is at most $r$. |
| `Tablet.AffineProfileExtremal` | $\mathrm{aex}_{\mathbb{F},\mathcal{L}}(r,S)$ is defined as $\mathrm{ex}_{\mathbb{F},\mathcal{L}}(r,S)$ but bounding the augmented affine rank by $r$ instead of the linear rank. |
| `Tablet.WeightExtremal` | $\mathrm{ex}_F(r,T)$ is the supremum of the sizes of finite sets of distinct columns, over every row count, whose weights lie in $T$ and whose linear rank is at most $r$. |
| `Tablet.CoWeightExtremal` | $\overline{\mathrm{ex}}_F(r,T)$ is the supremum of the sizes of finite sets of distinct columns, over every row count, whose co-weights lie in $T$ and whose linear rank is at most $r$. |

## History: one Trellis run

This repository's history is a single complete autonomous Trellis run
(2026-07-26..28), one commit per supervisor checkpoint, reaching phase Complete
at cycle 176 with zero `sorry`s. The run formalized the paper "Extremal
Collections of $k$-Uniform Vectors" (Joseph Briggs, Wesley Pegden), stating and
then proving the eight paper targets above together with the supporting
definitions.

The only human input to the run was approval of the theorem statements at the
human gate after the theorem-stating phase; no mathematical content, proof steps,
or formalization hints were supplied by hand. The proof-formalization phase then
ran autonomously to completion.
