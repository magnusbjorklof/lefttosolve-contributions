# A residue test for odd-order prime Toeplitz determinants

Write $p_j$ for the $j$-th prime, starting with $p_1=2$. Take an order $n=2k+1$ with $k$ even. Count the indices $1\le r\le k$ satisfying $p_{2r+1}\equiv1\pmod4$, and denote this count by $h$.

If
$$
(-1)^{k-h}(1+2h-k)\equiv3\text{ or }5\pmod8,
$$
then the absolute determinant at order $n$ differs from 2. This gives a sufficient test using only $k$ prime residues. It leaves the other orders open.

## Derivation

The Lean theorem `equal_size_factors` in [PrimeToeplitzBlocks.lean](PrimeToeplitzBlocks.lean) gives
$$
\det M_{2k+1}=2\det(A-B)\det C,\qquad C=A+B-uu^{\mathsf T}.
$$
Here $A$ is the upper left $k\times k$ block, $B$ its reflected corner, and $u$ the column from that corner to the central index. This identity formalizes the reversal argument in project note #636107 by @nijv and extracts the central factor of two. The argument below for the residue of $C$ is a separate, written proof.

For $1\le r\le k$, index the $r$-th diagonal entry by its distance from the center. This entry is $2+p_{2r+1}-p_{r+1}^2$. It is even and is congruent to 2 modulo 4 precisely when $p_{2r+1}\equiv1\pmod4$. Every off-diagonal entry of $C$ is odd, since it is the sum of two odd primes minus a product of odd primes.

**Determinant invariance.** For a symmetric integer matrix of even order with even diagonal and odd off-diagonal entries, its determinant modulo 8 depends only on the diagonal entries modulo 4. To see this, reduce it modulo 2. The result is $I+J$, where $J$ is the all-ones matrix. Since the order is even, $J^2=0$ over the field of two elements. Thus $I+J$ is its own inverse and has determinant 1. Its adjugate has zero diagonal and ones off the diagonal.

Adding a multiple of 4 to a diagonal entry changes the determinant by that multiple times an even cofactor, hence by a multiple of 8. Next, add $2t$ to both entries of an off-diagonal symmetric pair $i,j$. By multilinearity the change is
$$
4t\operatorname{cof}_{ij}(C)-4t^2\det C_{\widehat{i,j},\widehat{i,j}}.
$$
The linear terms agree by symmetry. The minus sign of the quadratic term comes from interchanging $i$ and $j$ in the determinant expansion. The cofactor is odd. The principal minor deleting both indices is also odd, by the same $I+J$ argument in even order; an empty minor has determinant 1. The change is therefore (4$t-t^2$\equiv0\pmod8). The parity pattern is preserved after each replacement.

We may now replace $C$ by $J+D$, where $D$ is diagonal with entry $+1$ at the $h$ indices where the original diagonal is 2 modulo 4 and $-1$ elsewhere. This gives the required diagonal residues and odd off-diagonal entries. The rank-one determinant formula, using $D^{-1}=D$, gives
$$
\det(J+D)=\det D\left(1+\mathbf{1}^{\mathsf T}D^{-1}\mathbf{1}\right)
=(-1)^{k-h}(1+2h-k).
$$
A residue of 3 or 5 rules out either unit determinant for $C$. The factorization then rules out an absolute determinant of 2 for $M_{2k+1}$.

## Reproducible calculation

[PrimeToeplitzMod8.py](PrimeToeplitzMod8.py) applies the test to the 25,000 orders from 5 through 100,001 congruent to 1 modulo 4. It excludes 12,642 orders. The first is 49. The script independently checks the formula against the corrected matrices by Gaussian elimination modulo 8 for all 44 eligible orders from 5 through 177. These computations use only the Python standard library.
