# Verification of the finite inequalities

[Main proof](README.md) · [中文](calculation-zh.md) · [Run the checks](verification.md)

Equation numbers refer to the main proof. Terminating decimals are exact.

## Small sizes

A single row with nonempty union is impossible under the frequency cap. If $2\le m\le22$, choose among union-closed subfamilies with at least two members one with the smallest possible maximum frequency. Write $r$ for its size, $d$ for its largest degree and $h$ for the number of distinct nonzero columns. Then $d\le\lfloor(r-1)/2\rfloor$ and $h\le 1+d^2/r$.

For the second assertion set aside the top and the unions of rows missing each of the $h$ points. These $h+1$ rows are distinct by Section 2. Every maximal column occurs in $h$ of them and has at most $d-h$ further hits. Each column is contained in a maximal one, so the latter bound on further hits applies to every column. Fix a point of degree $d$. Exactly one of the set-aside rows misses it, since no strictly larger column exists. The $r-d\ge2$ rows missing it form a union-closed subfamily, with maximum degree between $(d/r)(r-d)$ and $d-h+1$. Rearranging proves the bound. See also [Support.lean](../formal/Frankl/Support.lean).

A singleton would pair each missing row injectively with a hit by adjoining the singleton. Likewise a row of size two would inject rows missing both points into rows containing both, making the sum of their degrees at least $r$. Thus $r+h+\binom h2\le2^h$. The quantity $2^h-h-\binom h2$ is nondecreasing in $h\ge1$. Even at $h=1+\lfloor\lfloor(r-1)/2\rfloor^2/r\rfloor$ the necessary inequality fails throughout $2\le r\le22$. [edges.py](edges.py) checks each value.

## Parameter ranges

The same script verifies $\ln23>3.10$, $\ln4096<8.32$, $\ln10000<9.22$ and $\ln32768<10.40$ by degree 74 Taylor sums for the exponential, using a geometric tail bound where needed. Use the following closed bands and put $F_*(y)=(y+y^2+6y^3)/8$. Where a band extends past a stated cutoff we prove the stronger coefficient on that overlap.

| Band | $L$ | $F(y)$ | $R$ | Frequency intervals |
|---:|---|---|---:|---:|
|0|[3.10,4.30]|$y^2$|12|5|
|1|[4.30,4.90]|$y^2$|12|7|
|2|[4.90,5.30]|$F_*(y)$|12|9|
|3|[5.30,5.68]|$F_*(y)$|12|10|
|4|[5.68,6.23]|$F_*(y)$|12|10|
|5|[6.23,7.34]|$y^3$|12|9|
|6|[7.34,8.32]|$y^4$|12|14|
|7|[8.32,9.22]|$y^4$|11|11|
|8|[9.22,10.40]|$y^4$|10|8|

The [certificate](witnesses.txt) has one line of integers per frequency interval. Divide by the indicated scales.

| Positions starting at 1 | Contents | Scales |
|---|---|---|
|1–4|band, $p_0,q,d_*$|$1,10^6,10^6,10^{12}$|
|5–8|$c,a,k,u$|$10^8$|
|9–14|$A,B,C,T,E,H_0$ at $p_0$|$10^8$|
|15–20|the same six at $q$|$10^8$|
|21 onward|triples $j,t_j,b_j$|$1,10^3,10^8$|

The intervals within each band tile $[0,1/2]$. Both programs check signs and coverage. For $d_*=0$ they require $u\ge kq$. Otherwise they check the domain, $u\ge kq(1-q)$ and both endpoint conditions of the [pair comparison](pair.md). In all cases (5) follows.

## Row test

At fixed $s,\delta$ both sides of (9) are affine in $p$. Check the two endpoints in $p$. To test the full range of $s$, let $V_\delta$ be the left side minus the right side of (9).

[replay.py](replay.py) takes a closed interval $[l,h]$ for $y=1-s$ of width $w$. It bounds the second derivative from below by a number $N$ valid for either flag $\delta$.

* The exponential term has second derivative at least $-2k\exp f$ since $f''\ge-2k$. Its value is at most $\max(\exp f(1-l),\exp f(1-h))\exp(kw^2/4)$ by comparison with the chord of $f(1-y)+ky^2$.
* For $l>0$, the second derivative of $F\ln F$ is at least $\min(0,1+\ln F(l))F''(h)$ since $(F')^2/F\ge0$ and $F''$ is nonnegative and increasing. For $l=0$ drop the entire nonpositive term on this interval, including when evaluating the right endpoint.
* Expand the remaining polynomial and bound the second derivative term by term using the sign of each coefficient. The marking terms are affine.

Each function is therefore bounded above by its larger endpoint value plus $\max(0,-N) w^2/8$ by convexity after subtracting $Ny^2/2$. One can take the larger flag value at each endpoint. If the bound is not strictly negative, bisect and check both closed halves.

[direct.cpp](direct.cpp) instead works in $s$. It encloses each residual by direct interval operations or by the midpoint value plus the displacement interval times an enclosure of the first derivative. Where a positive lower bound for $F$ is unavailable it uses the direct upper bound omitting $F\ln F$. It also bisects until both flags pass.

## Gap between (8) and (10)

We need the left side of (8) minus (10) to be positive. By (2) it suffices to use $Q\in[1/F(1-p_0),1/F(1/2)]$ independently of $p$. Let $\Delta=q-p_0$ and $p=p_0+t\Delta$. The gap equals its linear interpolation in $p$ plus

$$
 t(1-t)\Delta\big[(a+k)\Delta+B(q)-B(p_0)\big].
$$

Subtract $\max(0,-\Delta[(a+k)\Delta+B(q)-B(p_0)]/4)$ from **both** endpoint gaps. Positivity of the resulting endpoint expressions suffices. See [Dozen.lean](../formal/Frankl/Dozen.lean).

At each endpoint, enclose $\epsilon=e^{-L}$ between the midpoint tangent and the chord over the entire band. Test both or the worse of the two according to the sign of the coefficient. Each substitution gives an affine function of $L$ at fixed $Q$, so test both endpoints of the band.

The only nonlinear term in $Q$ is $(1-\lambda)\ln Q$. If $\lambda\le1$ the function is concave, so its minimum occurs at an endpoint. Otherwise divide the $Q$ interval into four equal parts in Python and eight in C++. Replace $\ln Q$ on each part by its upper tangent at the midpoint and test the endpoints of the resulting affine lower bound.

The [recorded run](checked.txt) gives a gap greater than $.000055358$ after the deductions, and strictly positive slack in (9). This completes the contradiction for the full continuum of parameters.
