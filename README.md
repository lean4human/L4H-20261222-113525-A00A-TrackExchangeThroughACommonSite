# Track exchange through a common site

## Original statement

In a weighted undirected multigraph let two expanded tours of weight $c$ contain distinct exchange tracks with common site $s$. Write $A$ for the segment from $s$ to the interior vertex $x$ of the first track and $B$ for the segment from $s$ to the interior vertex $y$ of the second track. Write $R,S$ for the rest of the respective tours, returning from $x,y$ to $s$. Let $Q$ be a joining path from $x$ to $y$ with unit edge weights. If the crossed pairs of segments meet only at $s$ and $Q$ meets the pieces only at its indicated endpoints, the two exchanged routes are simple cycles. Their total weight is $2c+2e(Q)$, so one of them has weight greater than $c$.

## Source or original work

Xingzhi Zhan, Intersection of a longest path and a longest cycle in a k-connected graph, arXiv preprint 2612.14683, version 1, December 2026. Section 2, page 3, first sufficient track exchange.

## Definitions and assumptions

All specified route segments are simple paths. The crossed assignments join the second segment to the first remainder and the first segment to the second remainder.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Intersection of a longest path and a longest cycle in a k-connected graph

https://arxiv.org/pdf/2612.14683v1

File SHA-256: 5fe28b8577a7fba52a5ae5070ace55afef3a0cd71cd6857eb61c60e9961b62af

Section 2, page 3, first sufficient track exchange

These two cycles are simple and have total weight $2c+2e(Q)$, contrary to (1).
