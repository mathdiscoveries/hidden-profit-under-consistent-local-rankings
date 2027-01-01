# Proof of the fixed-fraction theorem

Use the constants of the statement. The construction starts with inconsistent modular equations. A signed law solves each equation locally and gives nonnegative expectations to squares of functions of low degree. We encode its variables by integer sums of bits. Even after a large fraction of the bits are exposed, the unobserved bits make each conditional point probability close to a sum of such squares. A single correction to the signed law makes all required marginals positive. The final step turns a quadratic cost on bits into a linear cost on comparisons.

Throughout, \(N\ge N_0\) is a multiple of six. Write
\[
 M=5N,\qquad J=PM,\qquad \epsilon=1/s,\qquad
 \gamma=10^{-7},\qquad u=P^{1-a}.
\]
All constants other than \(N,M,J\) and the lengths derived from them can depend on \(d\). We use
\(e(t)=\exp(2\pi i t)\), the torus \(\mathbb T=\mathbb R/\mathbb Z\) with normalized Lebesgue measure, and \(\|t\|_{\mathbb T}\) for distance to the nearest integer.

For reference, the following coarse bounds used below all follow from the single choice of \(P\). With \(X=1000asBCq\), each of \(2,s,a+1,B,C,q,1/\beta\) is at most \(X\), and \(s\ge9\). Thus
\[
 \max\{64BC,\ 16s^4(a+1)^2,\ 2^{2s}8B^2s,\ 2s(2a+200),\
 7q,\ 2C^2(2a+11),\ 2Bq,\ 2C/\beta\}
 \le X^{2s+8}<P.
\]
All signed expectations here mean finite sums against real weights of total mass one, with no requirement that the weights be nonnegative.

## 1. A signed law for modular equations

We first choose \(4N\) sets \(S_l\) of six indices in \([N]\), each index used 24 times. Write \(r=\lfloor N/10^5\rfloor\). Require any \(j\) rows with \(1\le j\le 2r\) to cover more than \(4j\) indices. To see existence, take 24 independent uniform permutations, each split into consecutive groups of six. For given rows and a given set of \(4j\) indices, the probability that all their entries lie in the set is at most \((4j/N)^{6j}\), by sampling without replacement in each permutation. A union bound for size \(j\) is at most
\[
 {4N\choose j}{N\choose 4j}(4j/N)^{6j}
 \le (64\exp(5)j/N)^j.
\]
The geometric sum with ratio \(64\cdot3^5/50000<1/3\) is less than one. In such a union more than \(2j\) indices occur exactly once, by counting the \(6j\) entries. Hence if \(F\) is the row incidence matrix over \(\mathbb F_q\), then
\[
 0<|\operatorname{supp}\lambda|\le2r
 \quad\Longrightarrow\quad
 |\operatorname{supp} F^\top\lambda|>2|\operatorname{supp}\lambda|.
 \tag{1}
\]

Choose \(b\in\mathbb F_q^{4N}\) such that every \(x\in\mathbb F_q^N\) violates at least \(N\) equations of \(Fx=b\). For uniform \(b\), the probability that some \(x\) matches at least \(3N\) rows is at most \(q^N2^{4N}q^{-3N}<1\). Here and below finite choices satisfying the specified tests may be taken lexicographically first.

Define a real signed measure \(\sigma\) on \(\mathbb F_q^N\) by its Fourier moments, with \(\chi_v(x)=e(v\cdot x/q)\),
\[
 \mathbb E_\sigma\chi_v=
 \begin{cases}
 e(\lambda\cdot b/q)&v=F^\top\lambda,\quad|\operatorname{supp}\lambda|\le r,\\
 0&\text{if there is no such representation}.
 \end{cases} \tag{2}
\]
Equation (1) gives uniqueness. Finite character orthogonality gives the measure by inversion, with real entries by conjugate symmetry, total mass one, and \(\sum_x|\sigma(x)|\le q^N\) since every point mass has modulus at most one.

Call a function of \(x\) of degree at most \(r\) if it is a sum of functions each depending on at most \(r\) coordinates, equivalently a linear combination of characters of support size at most \(r\). We have
\[
           \mathbb E_\sigma |f|^2\ge0
              \qquad(\deg f\le r).                         \tag{3}
\]
Indeed, on the character indices of support size at most \(r\), relate \(v,w\) if \(v-w\) has a representation in (2). Two successive representations add to one of weight at most \(2r\). Its image has weight at most \(2r\), so (1) forces the sum to have weight at most \(r\). This proves transitivity, and the phases multiply along the relation by uniqueness. Each equivalence class therefore gives a rank-one positive semidefinite block in the matrix \((\mathbb E_\sigma\chi_v\overline{\chi_w})_{v,w}\), with zeros across classes. This proves (3).

In particular every marginal on at most \(r\) coordinates is a probability, by applying (3) to point indicators. On \(S_l\) the equation holds almost surely by (2), since the expectation of \(e(((Fx)_l-b_l)/q)\) is one. Take representatives in \(\{0,\ldots,q-1\}\) and set
\[
 z_i(x)=x_i\ (i\le N),\qquad
 z_{N+l}(x)=\left\lfloor\frac{\sum_{i\in S_l}x_i}{q}\right\rfloor .
\]
Each \(z_i\) uses at most six coordinates and lies in \([0,q-1]\). For integer \(w\in\mathbb Z^M\) put
\[
 \mathcal F(w)=\sum_{l=1}^{4N}
     \left(\sum_{i\in S_l}w_i-qw_{N+l}-B b_l\right)^2 .
\]
Then
\[
 \mathcal F(w)\ge N\quad\text{for every integer }w,
 \qquad \mathbb E_\sigma\mathcal F(Bz(x))=0.                \tag{4}
\]
The first inequality follows by reducing modulo \(q\) and multiplying the first \(N\) coordinates by \(B^{-1}\) in the field, since \(q>K\). Every failed equation has a nonzero integer residual, so it costs at least one. For the expectation, each square vanishes on its six-coordinate marginal.

## 2. An integer matrix that spreads frequencies

The role of \(B\) is twofold. It preserves the modular obstruction in (4) and absorbs small denominators in the following separation argument. We will need the conclusion even when the set of observed bits is chosen after the matrix is known.

We use a nonnegative integer matrix \(A\) of size \(M\times J\), with column sums at most \(C\) and row sums at most \(2CP/\beta\). Its needed property is
\[
 \#\{i:\|B\theta_i\|_{\mathbb T}>u\}\ge\beta M
 \quad\Longrightarrow\quad
 \#\{j:\|(A^\top\theta)_j\|_{\mathbb T}\le u/(2B)\}<\epsilon J
 \quad(\theta\in\mathbb T^M).                              \tag{5}
\]

For existence, draw independent columns, each the sum of \(D\) independent terms \(k\,\mathbf e_i\), with \(i\) uniform on \([M]\) and \(k\) uniform on \([K]\), independently. Let \(m=\lceil32BC/u\rceil\). On the grid of mesh \(1/m\), consider a vector \(v\) with at least \(\beta M/2\) coordinates satisfying \(\|Bv_i\|_{\mathbb T}>u/2\). The chance a column misses all these indices is at most \(\exp(-D\beta/2)\le\epsilon/64\). Otherwise condition on the indices and all coefficients except that of the first hit. Its \(K\) possible contributions are pairwise separated by more than \(u/(2B)\) on the circle. Indeed each positive difference of multipliers divides \(B\), and a distance at most \(u/(2B)\) would imply \(\|Bv_i\|_{\mathbb T}\le u/2\). Thus at most four choices put the column sum at distance at most \(u/B\) from zero. The probability is at most \(\epsilon/64+4/K<\epsilon/8\), including misses.

With positive probability, at every such grid vector fewer than \(\epsilon J/2\) columns have distance at most \(u/B\). For \(J\) independent indicators with success probabilities at most \(p\) and \(t\ge0\), the probability that their sum is at least \((p+t)J\) is at most \(\exp(-2t^2J)\). The log moment generating function of a centered indicator has second derivative at most \(1/4\) (a tilted Bernoulli variance), so it is at most the squared argument divided by eight. Applying the exponential Markov inequality with argument \(4t\ge0\) to the centered sum (which is at least \(tJ\) whenever the sum is at least \((p+t)J\)) gives the bound. Here \(p=\epsilon/8\) and \(t=3\epsilon/8\ge0\), so \(2t^2\ge\epsilon^2/4\), and the union bound is at most \(m^M\exp(-\epsilon^2 J/4)<1\), since
\(\log m\le(a+1)\log P\le(a+1)\sqrt P<P/(4s^2)\).
Rounding each coordinate to the grid changes a column phase by at most \(C/m\) and a \(B\)-multiple by at most \(B/m\). Consequently for the drawn matrix the conclusion of (5) holds even with \(\beta M/2\) in the premise.

Zero out every row of sum greater than \(2CP/\beta\). There are fewer than \(\beta M/2\) such rows if any, by the total column sum. Applying the preceding result with the corresponding coordinates of \(\theta\) zeroed proves (5). This construction needs only the finite grid test before deleting rows.

## 3. Encoding with bits and estimating every exposed marginal

There are \(J\) groups of \(L\) independent fair bits. Let \(Y_j\) be the number of ones in group \(j\) minus \(L/2\). Independently use the signed law \(\sigma\) for \(x\), and define
\[
                      t=Bz(x)-AY .
\]
Encode each \(t_i\) by the \(h\) ordinary binary digits of \(t_i+T\). This is possible since \(Bq+CPL/\beta<T\). Write \(\nu\) for the resulting signed law on \(JL+Mh=b_0N\) bits. In particular the integer vector \(w=t+AY\) always equals \(Bz(x)\) under this encoding.

Expose any set of at most \((1-4\epsilon)JL\) of the fair bits, fixing their values arbitrarily. Conditional masses below are divided by the common probability of that exposure, which is positive. We estimate the signed conditional mass of **every full value** of \(t\), even though a group of names might reveal only some of its digits. Write \(\ell_j\) for the number of unexposed bits of group \(j\), and \(Y=y^0+y\), where \(y^0\) is the observed count vector minus \(L/2\) coordinatewise and \(y_j\) are independent binomials with parameters \((\ell_j,1/2)\). At least \(3\epsilon J\) groups have \(\ell_j\ge\epsilon L\), by the number of unexposed bits. Call their index set \(I\).

We claim the uniform bound
\[
                  \nu(t\mid\text{exposure})\ge -P^{-(a+70)M}.        \tag{6}
\]
We give details since nonnegativity on rare exposures is essential.

### Fourier representation

Let \(g(y)\) be the square root of the probability of \(y\), extended by zero to \(\mathbb Z^J\), and \(\widehat g(\omega)=\sum_y g(y)e(-\omega\cdot y)\). Its squared modulus integrates to one. For fixed \(t,x\), define
\[
 f_x(\omega)=\int_{\mathbb T^M}
 \widehat g(\omega+A^\top\theta)
 e\big(\theta\cdot(Bz(x)-t-Ay^0)\big)\,d\theta.
\]
Integrating the finite sum term by term keeps precisely those \(y\) with \(Ay=Bz(x)-t-Ay^0\). Orthogonality in \(\omega\) now gives
\[
 \nu(t\mid\text{exposure})=\int_{\mathbb T^J}
                             \mathbb E_\sigma |f_x(\omega)|^2\,d\omega .
 \tag{7}
\]

For \(\xi\in\mathbb T^J\), declare it good if at most \(\epsilon J/2\) coordinates \(j\in I\) have \(\|\xi_j\|_{\mathbb T}>u/(8B)\). The bad set satisfies
\[
 \int_{\rm bad}|\widehat g(\xi)|^2d\xi
 \le 2^J\left(8B^2s/P^2\right)^{\epsilon J/2}
 \le P^{-(2a+200)M}.                                        \tag{8}
\]
To verify this, the probability density \(|\widehat g|^2\) factors over groups. For a binomial mass \(p_i=2^{-\ell}{\ell\choose i}\), with zeros outside its range,
\[
 \sum_i(\sqrt{p_i}-\sqrt{p_{i-1}})^2
 \le\sum_{i=0}^{\ell+1}\frac{(p_i-p_{i-1})^2}{p_i+p_{i-1}}
 =\frac{2}{\ell+1}.
\]
Indeed \(p_i+p_{i-1}\) is twice the binomial mass for \(\ell+1\), and the difference divided by the sum is \((\ell+1-2i)/(\ell+1)\). By orthogonality the left side is the expectation of \(|1-e(\xi_j)|^2\), which dominates \(16\|\xi_j\|_{\mathbb T}^2\). Each exceptional-coordinate probability in \(I\) is thus at most \(8B^2s/P^2\). A subset union bound gives (8), using \(2^{2s}8B^2s\le P\) and \(P/(2s)\ge2a+200\).

### Concentration along each integral

For a fixed \(\omega\) let \(D_\omega\) consist of the \(\theta\) for which \(\omega+A^\top\theta\) is good. Any two members \(\theta,\theta_0\) have at least \(2\epsilon J\) common nonexceptional coordinates in \(I\), so (5) implies
\[
 \#\{i:\|B(\theta_i-\theta_{0i})\|_{\mathbb T}>u\}<\beta M.   \tag{9}
\]
If nonempty, fix any \(\theta_0\) in this set. Since multiplication by \(B\) preserves uniform measure on the circle, a union over exceptional coordinates shows
\[
 |D_\omega|\le 2^M(2u)^{(1-\beta)M}\le P^{-(a-12)M}.         \tag{10}
\]
The bound includes the empty case. The last inequality uses
\((a-1)(1-\beta)-1\ge a-12\) and \(P\ge4\).

Write \(m_\omega,n_\omega\) for the integrals of \(|\widehat g(\omega+A^\top\theta)|\) over \(D_\omega\) and its complement, respectively. By Cauchy–Schwarz, translation invariance in \(\omega\), (8) and (10),
\[
 \int m_\omega^2\,d\omega\le P^{-(a-12)M},\qquad
 \int n_\omega^2\,d\omega\le P^{-(2a+200)M}.                \tag{11}
\]

Restrict \(f_x\) to the good integral and remove the unit phase \(e(\theta_0\cdot Bz(x))\). The remaining \(x\)-dependent factor in its integrand is
\[
            \prod_{i=1}^M e\big(B(\theta_i-\theta_{0i})z_i(x)\big).
\]
Retain the fewer than \(\beta M\) exceptional factors of (9) intact. For each other factor write it as \(1+\delta_i(x)\), where \(|\delta_i(x)|\le 7qu\). Expand, discarding terms using more than \(\lfloor\gamma M\rfloor\) of the \(\delta_i\). The pointwise discarded magnitude is at most
\[
                2^M(7qu)^{\gamma M}\le P^{-90M},            \tag{12}
\]
since \(7q\le P\) and \((a-2)\gamma-1>90\). Each retained term depends on at most \(6(\beta+\gamma)M\le r\) original variables. Integration preserves membership in this finite-dimensional degree space even though the exceptional set varies with \(\theta\).

Consequently the dephased good integral is within \(P^{-90M}m_\omega\) of a function of degree at most \(r\), uniformly in \(x\). Its squared modulus differs from that function's squared modulus by at most \(3P^{-90M}m_\omega^2\). For the empty set use the zero function. Restoring the bad integral changes the squared modulus by at most \(2m_\omega n_\omega+n_\omega^2\). Applying (3) pointwise in \(\omega\) gives
\[
 \mathbb E_\sigma |f_x(\omega)|^2\ge
 -q^N\big(3P^{-90M}m_\omega^2+2m_\omega n_\omega+n_\omega^2\big).
\]
This bound needs no measurable choice of centers since the right side is independent of them. Integrating with (11), using \(\int m_\omega^2\le1\) for the cross term and \(q^N\le P^M\), proves (6).

## 4. A single correction for all exposures

The box of possible \(t\) has \((2T)^M\) points. Near the conditional center we need a more concentrated correction than uniform on this box. Define an ordinary law \(\rho\) by drawing all fair bits as before. With probability \(1/2\) choose \(t\) uniformly in the entire box \([-T,T-1]^M\cap\mathbb Z^M\). Otherwise choose \(t\) uniformly among box points with
\[
                        |t+AY|_1\le M P^{a+3}.
\]
The second set contains \(-AY\). Its cardinality is at most
\[
 2^M {M P^{a+3}+M\choose M}
 \le (2\exp(1)(P^{a+3}+1))^M\le P^{(a+4)M}
\]
by counting nonnegative absolute values and signs. Let
\[
                  \nu'=(1-P^{-M})\nu+P^{-M}\rho .
\]
This is a signed law of total mass one. We show that for every allowed exposure its full conditional vector of masses on \(t\) is nonnegative.

Write \(\bar Y\) for the conditional mean of the completed count vector. Under the remaining independent fair bits,
\[
 \Pr\{|A(Y-\bar Y)|_1\ge MP^{a+2}/2\}
 \le 2^M\exp(-MP^3/(2C^2))
 \le q^{-N} P^{-(2a+10)M}.                                  \tag{13}
\]
Indeed maximize over the \(2^M\) sign vectors. For each one, the scalar sum has at most \(JL\) independent centered fair bits with multipliers of absolute value at most \(C\). The exponential bound from Section 2, with log moment generating function at most \(JL C^2 t^2/8\) at argument \(t\), gives the first inequality. For the second, \(P^3/(2C^2)\ge(2a+11)P\) and \(\log(2q)\le\log P\).

If \(|t+A\bar Y|_1\le MP^{a+2}\), then with probability at least \(1/2\) over completions, \(t\) belongs to the smaller set used in \(\rho\), by (13). Thus the conditional contribution of \(P^{-M}\rho\) is at least \(\frac14 P^{-(a+5)M}\), sufficient by (6). Otherwise \(t=Bz(x)-AY\) requires the deviation of (13) for every \(x\), since \(Bq\le P^{a+2}/2\). The absolute conditional mass from \(\nu\) is then at most \(P^{-(2a+10)M}\) by the total variation bound. The uniform part of \(P^{-M}\rho\) contributes at least \(\frac12 P^{-(2a+4)M}\), since \(2T\le P^{2a+3}\). This proves the required nonnegativity.

Summing over any unwanted digits gives genuine probability laws on all sets of at most \((1-4\epsilon)JL\) bits. They agree exactly on intersections because they are marginals of the same signed law. The signed law is a device for specifying these marginals. In particular it evaluates every quadratic bit polynomial using exactly their one-bit and two-bit probabilities.

## 5. A bounded quadratic cost

Write \(v\) for the entire bit vector, and \(Q(v)=\mathcal F(t+AY)\). It is quadratic, with squares of bits replaced by the bits themselves. By (4),
\[
                 \min_v Q(v)\ge N,\qquad \mathbb E_\nu Q=0.
\]
In an affine or polynomial expression use the sum of absolute coefficients including the constant as a norm bound. Each affine form inside a square has norm at most \(R\). In fact \(t_i\) has norm below \(3T\), each \(Y_j\) has norm \(3L/2\), and \((AY)_i\) has norm at most \(3CPL/\beta\). The extra \(T\) in \(4T+2CPL/\beta\) covers the difference. Thus \(Q\) has norm at most \(4NR^2\), and
\[
                      \mathbb E_{\nu'} Q\le 4NR^2 P^{-M}\le N/4.    \tag{14}
\]

Each square involves at most \(U\) bits by the row sum bound on \(A\). Each bit occurs in at most \(V\) squares since every coordinate of \(w\) occurs in at most 24 rows and each column of \(A\) meets at most \(C\) coordinates. It follows that the sum of absolute coefficients of nonconstant monomials containing a given bit is at most \(H\). The graph joining distinct bits in a common square has maximum degree at most \(UV\), so greedily color it with colors \(1,\ldots,c\).

## 6. Realizing the cost by comparisons

Use one name for each bit and anchors \(a_0,\ldots,a_{2c}\). Positions run from earlier (above) to later (below). The intended order of anchors is increasing. A name of color \(j\) representing zero goes between \(a_{j-1}\) and \(a_j\), and a name representing one goes between \(a_{c+j-1}\) and \(a_{c+j}\). Break ties within a gap by a fixed order of the names.

For an arbitrary ranking put \(X_i=[a_c\prec i]\). Form \(Q_0\) from the multilinear \(Q\) by replacing each linear bit by \(X_i\), and each product \(v_iv_j\), with the color of \(i\) smaller than the color of \(j\), by
\[
                          X_i-[j\prec i].
\]
On intended placements the latter equals \(v_iv_j\) because \(j\) precedes \(i\) exactly in the case \((v_i,v_j)=(1,0)\). Define, for a name \(i\) of color \(j\),
\[
 D_i=1-([a_{j-1}\prec i]-[a_j\prec i])
       -([a_{c+j-1}\prec i]-[a_{c+j}\prec i]).
\]
With ordered anchors this is the indicator of a disallowed placement. In that case, comparing \(Q_0\) to \(Q(X)\), every incorrect product has a misplaced endpoint and the error in its replacement is at most one, since it is the difference of \([j\prec i]\) and \(X_i(1-X_j)\) up to sign. Hence \(Q_0+H\sum_i D_i\ge Q(X)\) with ordered anchors, including when no name is misplaced.

The affine comparison expression \(Q_0+H\sum_iD_i\) has norm at most \(8NR^2+5Hb_0N=ZN\). Take the final score
\[
 \mathcal S=Q_0+H\sum_iD_i
            +(Z+1)N\sum_{j=1}^{2c}[a_j\prec a_{j-1}].
\]
If the anchors are out of order at least one of these last indicators is one, so the score is at least \(-ZN+(Z+1)N=N\). Thus **every** ranking has score at least \(N\), and on intended placements the score is exactly \(Q\). Its norm is at most \(WN\).

## 7. All sufficiently large market sizes

For \(n\ge n_0\) use the largest multiple of six \(N\) with \(b_0N+2c+1\le n\), adding any remaining names in fixed order after the anchors and bits. Then \(N\ge N_0\). We have \(h\le PL/s\) since \(h\le(2a+2)\log_2 P+3\) and \(P\ge 1000as\). Also \(2c+1\le N/s\) and the padding is less than \(6b_0\le b_0N/(2s)\). Consequently
\[
 n\le (1+3/s)JL,\qquad
 k=\lfloor dn\rfloor\le (1-8/s)(1+3/s)JL\le(1-4/s)JL .
\]
Here \(d\le1-8/s\) by the definition of \(s\). Use the construction through size \(\max\{2,k\}\) so that all pair prices are defined even if \(k<2\).

On each group take the law under \(\nu'\) of its bit names and rank the group by intended placements, keeping only the anchors and padding names in the group. This is well-defined even when anchors are absent, by sorting with the fixed gap and tie rules. Restriction commutes with the rule. Thus these are consistent probability laws. Their common pair probabilities give the affine score expectation (14), because the same deterministic ranking map on all bits pushes the signed measure to a signed measure with precisely these marginals.

Mix each law with weight \(1/(4W)\) of the uniform ranking law on its group. Uniform rankings restrict to uniform rankings. All resulting pair probabilities lie strictly between zero and one, and the mixed expected score is at most \(N/4+WN/(4W)=N/2\).

Finally combine opposite orientations using \([j\prec i]=1-[i\prec j]\), retaining the resulting constant. Write \(s_{ij}\) for the resulting coefficients in one orientation per unordered pair and \(\Lambda=\sum |s_{ij}|\). We have \(\Lambda\le WN\) and \(\Lambda>0\) since a constant score cannot have the displayed gap. Quote every pair with nonzero coefficient at its mixed probability and take positions \(s_{ij}/\Lambda\) with antisymmetric extension. The profit is the realized score minus its mixed expectation, divided by \(\Lambda\). Its minimum is at least \(N/(2WN)=1/(2W)\), proving the theorem.

## Check on the directed cycle

For comparison, put a common forward price \(1-\eta\) on a directed cycle of length \(n\ge4\), with \(0<\eta<1\). For consistency through any level at least three, write \(d_{ij}\) for the probability that \(i\) is below \(j\), including for unquoted pairs. Triple laws imply \(d_{ik}\le d_{ij}+d_{jk}\). Along the first \(n-1\) edges this gives \(1-\eta\le(n-1)\eta\), and reversing directions gives the other bound. The resulting interval \(1/n\le\eta\le1-1/n\) is sufficient even globally, by mixing uniform cyclic rotations of the forward list and of its reversal. For \(n=3\) the level \(n-1=2\) imposes no such restriction. This explains why near-certain cycle prices alone do not give the claimed asymptotic gap.

## Exact linear programs through six names

This section is independent of the asymptotic proof. The ray counts and mixture witnesses below come from an external program, `verify.py`, which uses exact rational arithmetic. The program, including its `rays` procedure and `certs` dictionary, is not part of the Lean proof. The public repository of this package has it as `paper/data/verify.py`, where `ordering_cones` checks the finite cones for three to six names and `triangle_lp` checks the linear-program certificates for six names at level three.

The [Lean certificate checks](lean-proof.md#exact-values-through-six-names) establish the profit bounds independently. For example, `certSixLarge_leads` checks the directions needed for the supporting inequalities without counting all extreme rays. For the four six-name representatives at level three, `mixturesSix_check` checks the common error bound \(1/18\). The tighter bounds of \(0\) and \(1/22\) for three of the representatives come from the external computation.

Index names from zero. In lexicographic pair order \(i<j\), take \(x_{ij}\) here to denote the probability that \(i\) is **later** than \(j\). Write \(O_n\) for the convex hull of the vectors \(([p_i>p_j])_{i<j}\) where \(p\) ranges over permutations of positions. This is the polytope of global pair probabilities. A consistent family supplies coordinates even on unquoted pairs. For a given vector \(x\), the linear program
\[
 \min \delta,\qquad -\delta\le y_{ij}-x_{ij}\le\delta,\qquad
 y=\sum_p\lambda_p([p_i>p_j])_{i<j},\quad
 \lambda_p\ge0,\quad\sum_p\lambda_p=1
\]
bounds guaranteed profit from above. Indeed any size-one portfolio has minimum no greater than its expectation under the mixture \(\lambda\), which is at most \(\delta\). This bound is convex in \(x\) by mixing feasible solutions. Boundary prices in lower certificates are interpreted by mixing an arbitrarily small positive weight of uniform rankings into all local laws, leaving the limiting profit unchanged. The supremum is always at least zero by buying a single contract at price tending to zero.

### Cone enumeration rule

The external verifier’s `rays` procedure operates on homogeneous inequalities \(u\cdot w\ge0\) defining a full-dimensional pointed cone in dimension \(m\). It picks \(m\) linearly independent rows by elimination, starting with the cone generated by their dual basis. Each remaining row cuts this cone. Retain all old rays on the nonnegative side and create a ray
\[
                   (u\cdot x)y-(u\cdot y)x
\]
for each adjacent pair of rays \(x,y\) strictly on the positive and negative sides respectively. Two distinct rays are adjacent precisely when no third ray satisfies all inequalities tight on both. Indeed these common equalities define their smallest face, and a pointed face is generated by its extreme rays. A two-dimensional pointed face has exactly two rays, and needs at least \(m-2\) common equalities. A new extreme ray must come from such a face, since a point in the relative interior of an old face of dimension at least three still has at least two dimensions available after imposing the new equality. Equivalently one can slice the initial cone by setting the sum of its independent forms equal to one, giving a bounded polytope at every step. The implementation records all tight rows by bit masks. All intermediate cones contain the full-dimensional final cone.

### Supporting inequalities

Consider the cone of scores minimized at the identity permutation, given by \(w\cdot v\ge0\) for every inversion vector \(v\) of a permutation. It is full-dimensional by taking all entries positive, and pointed since moving name \(i\) from its natural position just past \(j>i\) gives the sum of the coordinate vectors for \((i,i+1),\ldots,(i,j)\). These span the space by differencing. Any row that is the disjoint union of two nonzero inversion vectors can be dropped, recursively by support size. For the remaining rows the procedure above gives the following counts of extreme rays, scaled to maximum absolute entry one. Every nonzero entry is \(1\) or \(-1\). The headings give support size and number of negative entries.

| \(n\) | (1,0) | (3,1) | (9,2) | (11,3) |
|---|---:|---:|---:|---:|
| 3 | 3 | 1 | 0 | 0 |
| 4 | 6 | 4 | 0 | 0 |
| 5 | 10 | 10 | 0 | 0 |
| 6 | 15 | 20 | 3 | 18 |

The external verifier also checks that support size at most three uses at most three names, and each of the two larger types leaves some three names with no pair among them in the support. Testing these rays after all relabelings suffices for membership in \(O_n\). Indeed for any linear score relabel a minimizing permutation as the identity, complementing coordinates as needed. Subtracting the constant leaves a member of the cone, hence a nonnegative sum of the listed rays. Satisfaction of all supporting inequalities characterizes a closed convex polytope by separation.

* At level two, clip each coordinate into \([1/3,2/3]\). The resulting point satisfies every ray inequality under all relabelings since a ray of support \(l\) with \(b\) negatives gives at least \((l-3b)/3\ge0\). The linear program thus costs at most \(1/3\). A directed triangle with near-unit forward prices attains this in the limit by shorting each edge in amount \(1/3\).
* A level-three model satisfies all inequalities supported on at most three names, settling \(n\le5\). For \(n=6\) at level four, take any larger ray and choose the independent triple of names mentioned above. Sample the order of the other three names. Conditionally insert each independent name into a gap according to its four-name law with the sampled triple, using independent draws and fixed tie breaking. Consistency ensures these laws have the required common marginal. The result realizes every pair in this ray's support, so its inequality holds. This works separately for every ray, giving membership in \(O_6\).
* For \(n=2\) the pair price itself defines a global law.

### Six names at level three

The feasible closed region is
\[
 0\le x_{ij}\le1,\qquad 0\le x_{ij}+x_{jk}-x_{ik}\le1
 \quad(i<j<k).
\]
Necessity follows by testing rankings. Sufficiency follows because on three names the displayed bounds are precisely the cube cut by the two triangle inequalities, with the six inversion vectors as vertices. Each cut removes just one cube corner and passes through its three neighbors. The chosen triple laws automatically agree on all smaller sets.

Here is the full vertex certificate up to relabeling. Each string gives \(2x\) in the pair order above.
\[
 000000000000000,\quad 102110110211000,\quad
 010111121010110,\quad 001101211110000.
\]
The external verifier checks feasibility, generates their orbits (1,560 points altogether), and at each representative finds the rays of the cone of feasible directions from the tight inequalities. Full rank of these tight rows certifies a vertex, and the point with all entries \(1/2\) is strictly feasible. Following each ray to the next bound gives a member of the listed orbits. This proves completeness since the edge graph of a bounded polytope is connected. In detail, a linear form uniquely minimized at a chosen vertex has an improving edge at every other vertex, by decomposing the direction toward the minimum into extreme rays of the feasible cone. Those rays correspond to edges by the tight-face description above.

For each representative the external verifier’s `certs` dictionary gives nonnegative integer weights indexed by zero-based lexicographic ranks of position permutations. Dividing by their sums gives linear-program witnesses with maximum errors at most \(0,1/22,1/18,1/22\), respectively. Relabeling preserves maximum error, and convexity gives the upper bound \(1/18\) over the whole region.

For the matching lower certificate take names \(a_1,a_2,a_3,b_1,b_2,b_3\), prescribe \(\Pr(a_i\prec b_j)=0\) for \(i\ne j\), and set all other unordered comparisons to half. These satisfy the triangle constraints. In the [fence inequality stated by Doignon, Fiorini and Joret](https://gjoret.be/papers/facets-JMP.pdf#page=4), match each \(a_i\) to \(b_i\) and take \(x_{a_i b_j}=[a_i\prec b_j]\). Negating the left side gives our score
\[
       \sum_{i\ne j}[a_i\prec b_j]-\sum_i[a_i\prec b_i].
\]
If \(m\) diagonal events hold, each pair of them forces at least one distinct off-diagonal event. Thus the score is at least \({m\choose2}-m\ge-1\), whereas the local value is \(-3/2\). Its coefficient norm is nine. Uniform mixing and normalization give supremal profit at least \(1/18\), as required.

## The upper bound for every size

Let \(n\ge2\) and \(1\le k\le n\). Take a market with a \(k\)-consistent model and a portfolio of size one. Fix a set \(A\) of \(k-1\) names. Draw a ranking of \(A\) from its law in the model. Given this ranking, choose for each name \(v\notin A\) a gap of the ranking from the conditional law of \(A\cup\{v\}\), independently for different names \(v\). This is possible because the law of \(A\cup\{v\}\) restricts to the law of \(A\). Order names in the same gap by a fixed rule. The result is a law on the rankings of all \(n\) names. For every quoted pair with at least one name in \(A\) its pair probability is the price, because the pair lies in one of the sets \(A\cup\{v\}\) and the restricted law on that set is the law of the model.

Under this law every such pair contributes zero to the expected profit. Every other quoted pair \(\{i,j\}\) contributes at most \(|x_{ij}|\), because the difference of a probability and a price has absolute value at most one. So the minimum profit is at most the sum of \(|x_{ij}|\) over the quoted pairs that do not meet \(A\). Average this bound over all sets \(A\) of \(k-1\) names. A given pair does not meet \(A\) for the fraction
\[
 {n-2\choose k-1}\Big/{n\choose k-1}=\frac{(n-k+1)(n-k)}{n(n-1)}
\]
of these sets. Since the size is one, the minimum profit is at most this number.
