# Consistent local rankings can hide a sure profit at every fixed fraction below one

Let \(n\) names have all \(n!\) strict rankings as possible outcomes. A market consists of a set \(E\) of unordered pairs of distinct names and prices \(0<p_{ij}<1\) with \(p_{ji}=1-p_{ij}\) on these pairs. Write \([i\prec j]\) for the indicator that \(i\) finishes above \(j\). A portfolio has real positions \(x_{ij}=-x_{ji}\), size \(\sum_E |x_{ij}|\) and profit
\[
 \sum_E x_{ij}([i\prec j]-p_{ij}),
\]
using one orientation per unordered pair. A \(k\)-consistent model assigns a probability law on strict rankings to every set of at most \(k\) names. Its pair probabilities agree with the prices on every quoted pair in the set, and restriction from any such set to any subset gives exactly the assigned law of the subset.

Let \(G^*(n,k)\) be the supremum, over markets with a \(k\)-consistent model and portfolios of size one, of the minimum profit over all rankings. Put \(H^*(d)=\limsup_{n\to\infty}G^*(n,\lfloor dn\rfloor)\).

## Theorem

For every real \(0<d<1\), there are constants \(W<\infty\) and \(n_0\) specified below such that for **every** integer \(n\ge n_0\) there is a market with a \(\lfloor dn\rfloor\)-consistent model and a size-one portfolio whose profit in **every** ranking is at least \(1/(2W)\). Thus
\[
 H^*(d)\ \ge\ \liminf_{n\to\infty}G^*(n,\lfloor dn\rfloor)
 \ \ge\ 1/(2W)>0 .
\]
In particular there is no fixed threshold below one above which the limiting upper envelope vanishes.

## Explicit constants

Use the following integers and rational numbers.
\[
\begin{gathered}
 s=\lceil 8/(1-d)\rceil,\quad a=10^9,\quad \beta=10^{-8},
 \quad K=64s,\quad D=128s/\beta,\quad C=DK,\quad B=K!,\\
 q=\text{least prime greater than }K,\qquad
 P=(1000asBCq)^{100s},\quad L=P^{2a},\\
 T=\text{least power of two strictly greater than }P^{2a+2},
 \qquad h=\log_2(2T),\qquad b_0=5(PL+h),\\
 R=(6+q)(4T+2CPL/\beta)+Bq,\qquad
 U=7(h+2CPL/\beta),\qquad V=24(C+1),\\
 c=UV+1,\quad H=VR^2,\quad Z=8R^2+5Hb_0,\qquad
 W=Z+2c(Z+1),\\
 N_0=6\left\lceil\max\{10^6,16R^2,(2c+1)s,12s\}/6\right\rceil,
 \qquad n_0=b_0N_0+2c+1 .
\end{gathered}
\]

## Finite cases

For \(2\le k\le n\le6\) the exact values are
\[
 G^*(n,k)=
 \begin{cases}
 1/3 & k=2,\ 3\le n\le6,\\
 1/18 & (n,k)=(6,3),\\
 0 & \text{otherwise}.
 \end{cases}
\]
For \(n\ge4\), a directed \(n\)-cycle with common forward price \(1-\eta\), \(0<\eta<1\), admits an \((n-1)\)-consistent model if and only if \(1/n\le\eta\le1-1/n\). At \(n=3\) every such \(\eta\) is admissible at level two.

## An upper bound for every size

For all integers \(n\ge2\) and \(1\le k\le n\),
\[
 G^*(n,k)\ \le\ \frac{(n-k+1)(n-k)}{n(n-1)} .
\]
