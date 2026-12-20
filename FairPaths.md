# T-count bounds for exact circuits with fair Pauli measurements

Justin Lazanowski

**Abstract.** We bound the T count on each reachable path of a finite adaptive protocol for exact multi-controlled NOT or reversible comparison with fair Pauli measurements. For a 64-qubit multi-controlled NOT, every path requires at least 139 T gates.

## 1. Protocol and claim

Consider a finite tree of Clifford gates, $T$ or $T^\dagger$ gates and signed Pauli measurements. Future operations may depend on observed outcomes. The controller may also use fair coins, each realized by measuring a fresh $|+\rangle$ in the Z basis. Let $b$ denote a complete history and $s_b$ count every $T$ or $T^\dagger$ executed on it, including corrections.

**Hypotheses.** Start in an arbitrary data state and fixed pure stabilizer workspace. Keep a pure, fully resolved history, retaining all unmeasured systems and measured qubits in the description. Fresh stabilizer qubits can be allocated at the start. Use only projective Pauli measurements, with each positive conditional outcome probability either $1/2$ or $1$. The whole protocol is trace-preserving, without postselection, and implements the exact target channel $\rho\mapsto U\rho U^\dagger$ on the data after forgetting the history and tracing out workspace.

The workspace may finish in any state consistent with these operations. Keep discarded qubits in the mathematical description. On each reachable history the full workspace then factors from the data in a pure state that can depend on the history (page 2).

**Theorem.** Write $d=n-2$ for the $n$-qubit multi-controlled NOT with $n\ge3$, counting the target. For the comparator $(x,y,z)\mapsto(x,y,z\oplus[x>y])$ on two $k$-bit inputs and one target write $d=k$, with $k\ge2$. Every reachable complete history obeys
$$
 \boxed{4419d<2000s_b}, \qquad\text{equivalently}\qquad s_b>2.2095d .
$$
There is no term proportional to the number of measurements. Both the worst-case count and the expected count obey the same bound, since each history of positive probability does. This does not cover biased measurements in general, approximate implementations or circuits that postselect successful outcomes.

**Prior comparison.** For multi-controlled Toffoli in the same exact, fair-measurement model, the bound rises from $s\ge2(n-2)$ to $s_b>2.2095(n-2)$ with unrestricted final workspace. In [Beverland et al., §6](https://arxiv.org/pdf/1904.01124#page=29), the proof of Lemma 6.6 gives the target value $n-2$ and [§6.2 following Eq. (18)](https://arxiv.org/pdf/1904.01124#page=30) gives $1/2$ per T resource. One T gate prepares one T state, and the usual injection uses one such state, a fair measurement and a Clifford correction.

At $n=64$ the earlier bound gives 124 gates. Our linear inequality gives 137, and counting schedules directly on page 4 raises this to 139 on every reachable path.

**Verification status.** Lean 4.36.0 checks the two fixed-path bounds and the 64-qubit result with arbitrary normalized final workspace. Page 2 gives the separate written proof connecting adaptive protocols to these fixed paths.

<!-- page -->
## 2. From an exact channel to each path

**Lemma.** Let $D$ and $E$ denote data and workspace. Fix the initial workspace $|\phi\rangle$. Let $B_b:D\to D\otimes E$ be the unnormalized product along a complete history, including the embedding $|x\rangle\mapsto|x\rangle|\phi\rangle$, the chosen gates, the outcome projectors and the final corrections. Suppose
$$
  \sum_b \operatorname{Tr}_E(B_b\rho B_b^\dagger)=U\rho U^\dagger
  \quad\text{for every input density operator }\rho .
$$
Then for each $b$ there is a single vector $\eta_b\in E$ such that $B_b x=Ux\otimes\eta_b$ for all $x\in D$. The probability $p_b=\|\eta_b\|^2$ is input-independent. On each nonzero history let $m_b$ count the fair measurements. Omitting deterministic projectors and replacing each fair projector $\Pi$ by $\sqrt2\,\Pi$ gives a linear replay satisfying
$$
  \operatorname{replay}_b(x\otimes\phi)=\zeta_b\,(Ux\otimes\chi_b),\quad
  |\zeta_b|=1,\quad \|\chi_b\|=1 ,
$$
with the same $\zeta_b$ and $\chi_b$ for every $x$. Here $\chi_b$ is a representative of the ray of $\eta_b$.

**Proof of factorization.** For unit $x$, take $y\perp Ux$. The channel identity at $\rho=|x\rangle\langle x|$ implies
$$
 0=\sum_b\|(\langle y|\otimes I)B_b x\|^2 .
$$
Every summand vanishes, hence $B_b x\in Ux\otimes E$. On a basis $e_i$ write $B_b e_i=Ue_i\otimes\eta_{b,i}$. Apply the same conclusion to $(e_i+e_j)/\sqrt2$. Comparing the components along $Ue_i$ and $Ue_j$ forces $\eta_{b,i}=\eta_{b,j}$, including the zero case. Linearity proves the assertion. Taking squared norms proves the probability formula.

**Proof of normalization.** The probability of a prefix $a$ is the sum of $p_b$ over all its terminal continuations because the remaining protocol is trace-preserving. Every prefix probability is therefore independent of the input. At any reachable node the conditional probability of the chosen edge is the ratio of the child and parent probabilities. Their product is $p_b=2^{-m_b}$.

An orthogonal projector preserving the norm of a vector fixes it. Thus each deterministic outcome projector acts identically on the entire reachable input image at its node. It may be deleted from this path. Multiplying each remaining projector by $\sqrt2$ makes the replay equal to $2^{m_b/2}B_b$ on the embedded inputs. Since $\|2^{m_b/2}\eta_b\|=1$, choosing a normalized representative yields precisely the fixed-phase identity. This proves the lemma.

**From complex amplitudes to the Lean model.** Retain discarded qubits in the pure history. Choose representatives for the initial stabilizer state and each Clifford over $\mathcal R=\mathbb Z[\zeta_8,1/2]$, $\zeta_8=e^{i\pi/4}$, as explained on page 4 of the main paper, T-count lower bounds for multi-controlled Toffoli gates and reversible comparators. Normalized fair projectors also have entries in $\mathcal R$. The accumulated phase is independent of the input.

Both targets fix the all-zero basis state $|0\rangle$. The zero-data slice of the joint output on this input therefore equals $\zeta_b\chi_b$ for the chosen replay. This vector is normalized and has entries in $\mathcal R$. Absorbing the phase gives exactly the condition in `FairBranch.ImplementsGen` for all inputs over $\mathcal R$. No restriction on the internal entanglement of the workspace is needed.

<!-- page -->
## 3. The fixed-path bound

**Strategy.** Fix one replay from page 2 and use the one-call stabilizer input and final Clifford from the main paper, page 2 or 3. These prepare the chosen target state on the data. Let $f(v)$ be the expectation of the Hermitian Pauli $P_v$ on all $q$ qubits, including the workspace. The following argument bounds how many final labels can have the required denominators.

**Pauli update.** With Hermitian Pauli $M$ and outcome sign $\epsilon$, the normalized map is $(I+\epsilon M)/\sqrt2$. For a fixed fair outcome the linear density update is $X\mapsto2\Pi X\Pi$, where $\Pi=(I+\epsilon M)/2$. For a Pauli $P_v$ the updated coefficient is zero if $P_v$ anticommutes with $M$. Otherwise it is $f(v)\pm f(v+p)$, with $p$ the binary label of $M$. The normalization is set by the total state. Each summand receives this same linear map.

**Support.** Label Paulis modulo phase by binary vectors, with the symplectic product recording anticommutation. An isotropic subspace consists of pairwise commuting labels. The stabilizer input used for either target has expectations in $\{0,\pm1\}$ supported on such a subspace. If the incoming labels of one term fit inside a translate $a+V$ of an isotropic space, the outgoing labels after a fair projection fit inside
$$
 ((a+V)\cap p^\perp)+\langle p\rangle .
$$
When nonempty its direction is isotropic because $p$ commutes with $V\cap p^\perp$. On $q$ qubits its size is at most $2^q$. The map preserves the integer scale of every summand.

**Weighted count.** Cliffords give signed symplectic permutations. Split each paid gate on axis $p$ into a commuting term of weight 1 and an anticommuting term of weight 10. The first restricts to $p^\perp$. The second retains both outputs $(f(v)\pm f(v+p))/\sqrt2$ on the opposite slice. Its direction lies in $(V\cap p^\perp)+\langle p\rangle$, so each term still fits within $2^q$ labels.

A schedule selects one term per paid gate. After $j$ anticommuting choices its entries lie in $2^{-j/2}\mathbb Z$. Page 4 shows that each witness requires a contributing schedule with $j\ge2d$ and that there are at least $2^q(2^{d+1}-1/2)$ distinct witnesses. Each eligible schedule weighs at least $10^{2d}$ and all schedules together weigh $11^{s_b}$.

Bounding the union of the eligible supports by the sum of their sizes gives
$$
 2^q2^d\,10^{2d}<2^q11^{s_b},\qquad
 200^d<11^{s_b},\qquad 11^{4419}<200^{2000}.
$$
Raise the middle inequality to power 2000 and use the last comparison to obtain $4419d<2000s_b$. These schedules occur within one history. The number of other histories never enters the estimate.

**Reproduction.** Run both commands in the supplied library directory.
~~~
lake build
lake env lean FairBranchGen.lean
~~~
The second command is essential. Its 15 audit lines include `toffoli_path_gen`, `comparator_path_gen` and `toffoli_64_path_gen` in namespace `FairBranch`.

**Why change the count?** The three-qubit target state $J_3$ has 28 selected labels. A workspace qubit $T|+\rangle$ has expectations $1,1/\sqrt2,1/\sqrt2,0$ on $I,X,Y,Z$. Counting rational parts leaves only 28 witnesses where 56 are needed. The rule on page 4 counts $28\cdot3=84$.

<!-- page -->
## 4. Counting witnesses with arbitrary workspace

**Witness criterion.** Define the additive subgroup $A$ and the witness set $W$ by
$$
 A=2\mathbb Z+\sqrt2\,\mathbb Z,\qquad W=\{v:2^d f(v)\notin A\}.
$$
**Cost of a witness.** By page 3 a schedule with $j$ anticommuting choices contributes $a\,2^{-j/2}$ for an integer $a$. If $j<2d$, multiplying by $2^d$ gives an even integer for even $j$ and an integer multiple of $\sqrt2$ for odd $j$. Sums stay in $A$. Thus every witness requires some schedule with $j\ge2d$, now of either parity.

**Workspace.** The joint output factors as $\psi=\tau\otimes\chi$, with target $\tau$ and normalized workspace $\chi$ on $w$ qubits. For any Hermitian workspace Pauli $P$, write
$$
 z_P=\langle\psi|I\otimes P|\psi\rangle=r+u\sqrt2,\qquad r,u\in\mathbb Z[1/2],
$$
as the expectation is real and $\sqrt2=\zeta_8-\zeta_8^3$. The automorphism $\sigma:\zeta_8\mapsto-\zeta_8$ fixes $i$, sends $\sqrt2$ to $-\sqrt2$ and commutes with conjugation. Hence $\sigma(\psi)$ is a unit vector and $r-u\sqrt2$ is its expectation of the same Pauli. Both $|r\pm u\sqrt2|\le1$, so $|r|\le1$ and $|u|\le1/\sqrt2$.

If $mz_P\in A$ for an odd integer $m$, then $mr\in2\mathbb Z$ and $mu\in\mathbb Z$. The denominators of $r,u$ are powers of two, so $r\in2\mathbb Z$ and $u\in\mathbb Z$. The bounds force both to vanish. Thus every nonzero $z_P$ satisfies $mz_P\notin A$.

**Counting pairs.** Pauli orthogonality gives $\sum_P z_P^2=2^w\operatorname{Tr}((|\chi\rangle\langle\chi|)^2)=2^w$. As $z_P^2\le1$, at least $2^w$ labels have $z_P\ne0$. Each selected expectation on the data in the main paper, pages 2 and 3, is $m/2^d$ with $m$ odd. Pairing it with each such $P$ gives distinct joint witnesses. The target counts and the weights on page 3 give
$$
 |W|\ge2^q(2^{d+1}-1/2),\qquad
 2^q200^d<|W|10^{2d}\le 2^q11^{s_b}.
$$
This completes the weighted argument. It includes all parities of $j$ at or above the threshold.

**Finite example.** For $n=64$ we need $j\ge124$. If $s_b\le138$, pad each schedule to length 138 with commuting choices. Since each schedule covers at most $2^q$ labels, even allowing both parities gives
$$
 2^{63}-\tfrac12\le |W|/2^q\le\sum_{j=124}^{138}\binom{138}{j}
 =5\,925\,821\,906\,260\,232\,192<2^{63}-\tfrac12.
$$
This contradiction proves $s_b\ge139$ for the 64-qubit multi-controlled NOT.

**Relation to Lean.** The two embeddings give a short proof on paper. Lean proves the same exclusion of nonzero $mz_P$ from $A$ by the sum-of-squares argument in the main paper. It also checks the schedule recurrence, its exact value above and the implication for the gate count.

**AI assistance.** Justin Lazanowski directed the research and review. Astra developed the channel and workspace arguments, wrote the initial path certificate and drafted this note. Neon formalized the generalized results, including the 64-qubit case. Fable reviewed the written arguments and independently reproduced the earlier fixed-path certificate.
