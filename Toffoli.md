# T-count lower bounds for multi-controlled Toffoli gates and reversible comparators

Justin Lazanowski

**Abstract.** We count how many Pauli expectations require a given denominator simultaneously. For exact measurement-free Clifford+T circuits, this gives T counts above $2.22(n-2)$ for an $n$-qubit multi-controlled NOT ($n\ge3$) and above $2.22k$ for comparison of two $k$-bit integers ($k\ge2$). The workspace starts in a pure stabilizer state and may finish in any state consistent with exactness.

## 1. Statement and circuit model

Let $n\ge3$ include the target of the $(n-1)$-controlled NOT. Count each $T$ and $T^\dagger$ as one. Clifford gates are free and may be any unitaries normalizing the Pauli group. The circuit is exact and measurement-free. For any number $w$ of auxiliary qubits, require
$$
 V(|x\rangle\otimes|\phi\rangle)=\zeta\,U|x\rangle\otimes|\chi\rangle
 \qquad\text{for every input } |x\rangle .
$$
Here $U$ is the target gate, $\phi$ is a fixed pure stabilizer state, $\chi$ is any fixed unit vector and $|\zeta|=1$. The same phase and workspace apply to all inputs.

This factorization follows from exactness on the data. Each basis input gives a pure data output, so the joint output is a product. Applying linearity to pairwise superpositions forces the same auxiliary vector, including its phase, on every basis input. We may keep discarded qubits in this description.

**Theorem 1.** Every such circuit with $s$ paid gates satisfies
$$
 \boxed{50s>111(n-2)} \qquad\text{and}\qquad s\ge 2n-2\quad(n\ge4).
$$
The first inequality holds for all $n\ge3$. Page 3 gives the comparator result. Lean checks both theorems and the lower bounds in both tables in the exact model on page 4.

**Prior work.** [Beverland et al., §6](https://arxiv.org/pdf/1904.01124#page=29) give a single-denominator bound of $2(n-2)$ even with fair measurements. The proof of Lemma 6.6 gives $\mu_2(J_n)=n-2$, and [§6.2 after Eq. (18)](https://arxiv.org/pdf/1904.01124#page=30) gives $\mu_2(T)=1/2$. We use the multiplicities in their [Pauli spectrum, Proposition 4.2](https://arxiv.org/pdf/1904.01124#page=19).

[Maslov, Proposition 4](https://arxiv.org/pdf/1508.03273#page=11) gives an $8n-17$ construction for $n\ge4$. Our model includes the clean-ancilla circuits in [Mazumder, §1.2](https://arxiv.org/pdf/2610.38189#page=4) with $n-1$ controls. With measurements, temporary ANDs cost $4(n-2)$ using [Jones](https://arxiv.org/abs/1212.5069) and [Gidney, Fig. 3](https://arxiv.org/pdf/1709.06648#page=3). The supplement treats lower bounds with fair measurements.

**Multi-controlled NOT.** The last column is an upper bound in the measurement-free model.

| Data qubits | Single denominator | Theorem 1 and finite test | Maslov construction |
|---:|---:|---:|---:|
| 8 | 12 | 15 | 47 |
| 16 | 28 | 33 | 111 |
| 32 | 60 | 68 | 239 |
| 64 | 124 | 139 | 495 |

<!-- page -->
## 2. Counting Pauli expectations

Label Hermitian Paulis on $q$ qubits by $v=(a,b)\in\mathbb F_2^{2q}$ with $P_v=i^{|a\wedge b|}X^aZ^b$. Here $|a\wedge b|$ counts shared ones. The symplectic product $[v,v']=a\cdot b'+b\cdot a'$ detects anticommutation. At level $d\ge1$ count a label when $2^d\langle P_v\rangle\notin\mathcal A$, where $\mathcal A=2\mathbb Z+\sqrt2\,\mathbb Z$. Write $R$ for the number of such witnesses divided by $2^q$.

**Target.** Apply the gate to $|+\rangle^{\otimes(n-1)}|0\rangle$, then apply H to the target. This prepares $J_n$, the uniform superposition with the sign at $1^n$ reversed. Put $d=n-2$. For $a\ne0$ the two sign changes in the shifted product occur at $1^n$ and $1^n+a$. Thus
$$
 \langle P_{a,b}\rangle=i^{|a\wedge b|}\left([b=0]-2^{1-n}(-1)^{|b|}(1+(-1)^{a\cdot b})\right).
$$
For $a\cdot b=0$ the magnitudes are $1-2^{-d}$ for $b=0$ and $2^{-d}$ otherwise. This gives $(2^n-1)2^{n-1}$ labels with odd numerator over $2^d$, hence $R=2^{d+1}-1/2$ on the data.

**Workspace.** For each workspace Pauli $P$, its expectation $z=r+u\sqrt2$ has dyadic $r,u$ by the exact representation on page 4. The constant coordinate of $\bar x x$ in the power basis of $\zeta_8$ is the sum of squares of the four dyadic coordinates of $x$. Since $P^2=I$ and $\chi$ is normalized, taking constant coordinates gives
$$
 0\le c_0(\|(P-zI)\chi\|^2)=c_0(1-z^2)=1-r^2-2u^2.
$$
If $mz\in\mathcal A$ for odd $m$, then $mr$ is even and $mu$ integral. Dyadicity makes $r$ even and $u$ integral, forcing $z=0$ by the inequality. By Pauli orthogonality $\sum_P z^2=2^w$ for the pure workspace, and $|z|\le1$, so at least $2^w$ labels have $z\ne0$. Each pairs with every selected data label to give a distinct witness because $2^d(m/2^d)z=mz\notin\mathcal A$. This preserves the lower bound on $R$.

**Schedules.** Cliffords permute labels up to signs. Split a paid gate on axis $p$ into its commuting part C and anticommuting part A. On $[v,p]=1$ the latter mixes entries by $(f(v)\pm f(v+p))/\sqrt2$. C keeps entries on $[v,p]=0$. Starting with integer stabilizer expectations $f(v)=\langle P_v\rangle$, a term after $j$ anticommuting choices has entries in $2^{-j/2}\mathbb Z$. For $j<2d$, scaling by $2^d$ puts both parities in the additive subgroup $\mathcal A$. As $\mathcal A$ is closed under sums, every witness needs some schedule with $j\ge2d$. Its C budget is $t=s-2d$.

**Support.** Each term fits in a translate $a+V$ of an isotropic subspace (pairwise commuting labels), with $\dim V=q-h$. Initially $h=0$. If commutation varies on the translate, each slice has direction $V\cap p^\perp$ of codimension one in $V$. The C deficit becomes $h+1$. The A slice adds the direction $p$, restoring deficit $h$ and preserving isotropy. A constant test gives only C with unchanged deficit, or only A with deficit unchanged or lowered by one. Isotropy limits dimension to $q$. Empty slices and smaller supports preserve these bounds.

**Capacity.** With $r$ paid gates remaining and at most $t$ more C choices, the normalized sum of eligible leaf sizes is bounded by $\lambda^r\mu^t\lambda^{-h}$ for $\lambda=9/8$ and $\mu=64/9$. Induct on $r$. A leaf has size at most $2^{-h}$ after normalization. At a split the child factors sum to $\lambda^{-1}+1/(\mu\lambda^2)=1$. A forced step reduces $h$ by at most one, so its factor is at most one. Substituting $r=s$, $t=s-2d$ at the root gives
$$
 2^d<R\le (9/8)^{2d}8^{s-2d}.
$$
Raising to the 50th power and using $9^{100}<2^{317}$ gives $33d<150(s-2d)$, as required.

<!-- page -->
## 3. Reversible comparison

**Theorem 2.** On two $k$-bit inputs and a target, let $\mathrm{CMP}_k$ send $|x,y,z\rangle$ to $|x,y,z\oplus[x>y]\rangle$. In the model of Theorem 1, for every $k\ge2$ its T count satisfies
$$
 \boxed{50s>111k} \qquad\text{and}\qquad s\ge 2k+2 .
$$
The finite test on page 4 also gives the following certified lower bounds.

| Input width per number | Data qubits | Lower bound |
|---:|---:|---:|
| 8 | 17 | 19 |
| 16 | 33 | 37 |
| 32 | 65 | 73 |
| 64 | 129 | 144 |

**Reduction.** Initialize uniform inputs and a zero target. Apply the comparator, then H on the target and X on each bit of $y$. Since $x>2^k-1-y$ is equivalent to $x+y\ge2^k$, the result is the uniform phase state for $g_k(x,y,z)=z c_k(x,y)$, where $c_k=[x+y\ge2^k]$.

**Witness count.** For a Boolean phase function $f$ on $m$ bits, use the unphased sum
$$
 D_f(a,b)=\sum_{u\in\mathbb F_2^m}(-1)^{f(u)+f(u+a)+b\cdot u}.
$$
A nonzero sum forces $a\cdot b=0$ by shifting $u$ by $a$. The Hermitian expectation is then $\pm2^{-m}D_f(a,b)$. We select sums that are odd multiples of $2^{k+1}$ for both $c_k$ and $g_k$, and write $C_k,G_k$ for the sizes of the selected sets. Direct enumeration gives $C_2=56$.

For the Walsh sum $W_k(b)=\sum_u(-1)^{c_k(u)+b\cdot u}$, exactly $2^{k+1}$ frequencies give odd multiples of $2^k$. At $k=1$ all four work. Use the carry recursion
$$
 c_{k+1}(x+2^kp,y+2^kq)=pq\oplus(p\oplus q)c_k(x,y),
$$
Equal new frequency bits $e,e$ multiply $W_k$ by $2(-1)^e$. Unequal bits give $2^{2k+1}[b=0]$, divisible by $2^{k+2}$ for $k\ge1$. This doubles the selected count at each step. Split the derivative of $g_k$ by target shift $s'$ and frequency $t'$ to obtain
$$
 D_{g_k}((a,s'),(b,t'))=
 \begin{cases}
  2^{2k}[b=0]+(-1)^{t'}D_{c_k}(a,b),&s'=0,\\
  ((-1)^{a\cdot b}+(-1)^{t'})W_k(b),&s'=1 .
 \end{cases}
$$
For $s'=0$ the first term is divisible by $2^{k+2}$ since $k\ge2$. Both frequencies work exactly for carry witnesses. For $s'=1$ take $t'=a\cdot b$ and any $a$ for each selected Walsh frequency. Thus $G_k=2C_k+2^{3k+1}$.

With $z=p\oplus q$, the carry recursion reads $g_k\oplus zq\oplus q$. The extra terms are a Clifford phase after an invertible linear change of bits. The extra uniform bit doubles the count, giving $C_{k+1}=2G_k$. Induction gives $G_k=(2^{k+2}-1)2^{2k}$. Each selected expectation is an odd multiple of $2^{-k}$, giving $R\ge2^{k+1}-1/2$ by the workspace argument on page 2.

<!-- page -->
## 4. Finite bounds and verification

Let $F(r,t,h)$ bound the sum of normalized final support sizes with $r$ paid gates left, at most $t$ commuting choices still allowed and current deficit $h$. Put $F(0,t,h)=2^{-h}$ for $t\ge0$ and $F=0$ for negative budgets. With $G(t,h)=F(r-1,t,h)$ use
$$
 F(r,t,h)=\max\left\{
 \begin{array}{l}
 G(t,h)+G(t-1,h+1),\quad G(t-1,h),\\
 G(t,h),\quad G(t,\max(h-1,0))
 \end{array}\right\}.
$$
The cases are the split, forced C, forced A with unchanged deficit and forced A with possible growth. The first option at $t=0$ simply omits the over-budget child. The bounds depend only on containing subspaces. Allowing different choices later on different branches can only increase this upper bound.

**Exclusion test.** Lean stores $D(r,t,h)=2^{t+h}F(r,t,h)$ as an integer, called `Counting.dp`. Padding a tree with a forced C raises both $r$ and $t$ by one while preserving its covered size. Thus for either family, with $d=n-2$ or $d=k$, the single comparison
$$
 2D(2d+u,u,0)<(2^{d+2}-1)2^u
 \quad\Longrightarrow\quad s>2d+u
$$
excludes every smaller budget as well. For $r\ge1$ the recurrence gives $D(r,1,0)=2r+1$. Setting $u=1$ proves $s\ge2d+2$ for $d\ge2$, since $8d+6<2^{d+3}-2$. The four Toffoli comparisons use $u=2,4,7,14$ and the comparator comparisons use $u=2,4,8,15$.

**Exact representation.** Use $\mathcal R=\mathbb Z[\zeta_8,1/2]$ with $\zeta_8=e^{i\pi/4}$. Up to phase, Cliffords are generated by H, S and CNOT ([Aaronson and Gottesman, Theorem 8 and its consequence](https://arxiv.org/pdf/quant-ph/0406196#page=10)). Thus circuit and stabilizer representatives lie in $\mathcal R$. Both targets fix the zero basis input. The zero-data slice of its joint output is the phase-adjusted $\chi$, so it too lies in $\mathcal R$. Absorb the phase into this vector. Its real Pauli expectations are dyadic combinations of $1$ and $\sqrt2=\zeta_8-\zeta_8^3$.

**Verification.** The physical interpretation above is a mathematical argument. Lean 4.36.0 checks the exact circuit model over $\mathcal R$, including normalized final workspace. Run these commands from the supplied library directory.
~~~
lake build
lake env lean Paper2Bounds/AxiomAuditGen.lean
~~~
The audit lists 42 declarations. In `ArbitraryWorkspaceBounds.lean` inspect `ImplementsMCTGen` and `ImplementsCMPGen`. The workspace proof is in `WorkspaceWitness.lean` and the finite comparator checks are in `ArbitraryComparatorCheck.lean`.

**Companion.** For finite adaptive protocols see the supplement, T-count bounds for exact circuits with fair Pauli measurements. It gives a separate bound on every reachable history and identifies the written argument connecting a channel to the Lean model.

**AI assistance.** Justin Lazanowski directed the research and review. Astra developed the counting and workspace arguments, comparator reduction and manuscript. Neon formalized the results in Lean. Fable reviewed the arguments and independently checked earlier certificates and calculations.
