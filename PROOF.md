# Why the cost per pentagon tends to two

**nayun (nerimoz)** · [Typeset article](paper/PentagonCode.pdf) · [Formal proof](PentagonCode.lean)

Imagine a collection of five-point rings. On each ring a hidden rule labels two or three points positive. You see some of the labels and want a second person to recover every label you saw. You may send only a subset of the positions you saw. You cannot send their values, their order, or the number of observations.

The problem gets interesting when there are many rings. The best scheme for one ring may need three positions. Why should a thousand rings cost only one point more than two thousand?

## The ten possible labelings

Number each ring by $B=\mathbb Z/5\mathbb Z$. All indices below wrap around. Write

$$
I_x=\{x,x+1,x+2\},\qquad J_x=\{x,x+2\}.
$$

The set of ones on each ring is independently one of these ten sets. They are exactly the cyclic words containing the pattern $1001$ on four consecutive positions. A sample on block $i$ consists of an observed domain $D_i$, with observed ones $S_i$ and observed zeros $T_i=D_i\setminus S_i$. We send $U_i\subseteq D_i$. The fixed decoder must output $G_i$ with $G_i\cap D_i=S_i$. Values at unseen positions are free.

Call three consecutive positions a **P triple**. The other five triples, the complements of the $J_x$, are **N triples**. Three observed ones always make a P triple, and three observed zeros always make an N triple. Either observation determines the entire block. This observation also appears in [Section 3 of the original paper](https://arxiv.org/pdf/1811.12471#page=4).

## A fixed decoder with two modes

**Ordinary mode.** If no block sends four or more points, read P triples as the ones and N triples as the zeros. Let $a,b$ count the P and N triples in the message. Read the other blocks as sets of zeros when $(a,b)=(1,0)$ or when $a=0$ and $b\ge1$. In every other case read them as sets of ones.

**Oriented mode.** We need a local rule $W$. Put $W(\varnothing)=\varnothing$. For a singleton, pair or P triple $U$, there is a unique $x\in U$ for which $U\subseteq I_x$. For a pair this is the start of the shorter arc. Decode

$$
W(U)=I_x\setminus (U\setminus\{x\}).
$$

This rule can handle every block at cost at most $4-|S_i|$. If no positive was observed, send nothing. Otherwise the observed positives fit inside a three-point interval. Start at its first observed positive $x$. The shifted interval $I_x$ still contains all the observed positives. Send $x$ and the observed zeros in $I_x$. At most $3-|S_i|$ zeros are sent. The receiver recovers $x$ from the shape of this subset. This procedure never sends an N triple or a four-set.

When a four-set is present, use $W$ wherever it applies. Read each N triple as zeros. Every four-set can be written uniquely as $Q_x=\{x,x+1,x+2,x+3\}$. Read it as $I_x$ if any N triple occurs in the message, or as $J_x$ otherwise. To make the decoder total, a five-point block also activates oriented mode and is decoded as the empty set of ones. The encoder never sends five points in one block.

## Why the encoder always fits

Let $p_i=|S_i|$, $q_i=|T_i|$, and let $p,q$ be the respective totals. Write $A$ for the blocks with $p_i=3$ and $C$ for those with $q_i=3$. They are disjoint. A block with all five positions observed is full.

Two special messages will be useful. The sum of the local allowances is $4m-p$.

| Rule | When it works | Message and cost |
|---|---|---|
| J | A full $J_x$ block and $p\ge 2m+1$ | Send $Q_x$ there and local messages elsewhere. This costs at most $4m-p+2$. |
| I | A full $I_x$ block, $p\ge 2m+2$ and some nonfull block in $C$ | Send $Q_x$ on the full block and the three zeros on one such nonfull block. Use local messages elsewhere. This costs at most $4m-p+3$. |

In rule I the nonfull block has at most one observed positive, so its three zeros fit the allowance. Only the four-set costs extra. Sending the three zeros on every nonfull block of $C$ works equally well when no member of $C$ is full.

Apply the following cases in order.

1. If $A$ is empty, send the ones. At most $2m$ points are needed.
2. If $C$ is empty, send three ones on one block of $A$ and zeros elsewhere. One P triple selects the zero convention. The cost is at most $3+2(m-1)$.
3. If $q\le 2m+1$, send every observed zero. There is at least one N triple.
4. Now $q\ge 2m+2$, so at least two blocks belong to $C$. Suppose $|A|=1$. If there is a full block of $C$ and $p\ge 2m+1$, use J. If there is a full block of $C$ and $p\le 2m$, send the positives except on that block, replacing its two ones by its three zeros. This costs $p+1$. If no block of $C$ is full, select two of them. On the first send three zeros. Send positives everywhere else. The second selected block costs at most one, the block in $A$ costs three, and every remaining block costs at most two. The total is at most $3+1+3+2(m-3)=2m+1$. Both mixed ordinary messages have one triple of each kind.
5. Now $|A|\ge 2$. If $p\le 2m+1$, send all positives. At least two P triples select the positive convention.
6. Finally $p,q\ge 2m+2$. Since $p+q>4m$, some block is full. A full block in $C$ permits J. Otherwise each full block belongs to $A$ and every block of $C$ is nonfull, so I applies.

The choice of case is never sent. The positions themselves tell the decoder how to read the message.

## The lower bound

Every pair on a ring realizes all four labelings. No triple can realize both constant labelings, because a P triple cannot be all zero and an N triple cannot be all one. The VC dimension is therefore exactly two per block. Independence gives a shattered set of $2m$ points by choosing a pair in every block.

On that fixed domain, each of the $2^{2m}$ labelings needs a distinct message. There are only $2^{2m}-1$ proper subsets. Some message uses all $2m$ points. Combining both bounds gives

$$
2\le \frac{\operatorname{UCS}(C_5^{*m})}{m}\le 2+\frac{1}{m}.
$$

Both ends tend to two. This disproves the strict inequality in [Conjecture 10](https://arxiv.org/pdf/1811.12471#page=5). It does not determine the exact minimum at every finite $m$.
