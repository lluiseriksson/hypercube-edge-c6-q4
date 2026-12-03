# Certified Full-$Q_4$ Hypercube Edge Turán Record for $\pi_e(C_6)$

[![Verify Certificate & Lean 4](https://github.com/lluiseriksson/hypercube-edge-c6-q4/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/hypercube-edge-c6-q4/actions/workflows/ci.yml)

Exact rational, AST-audited zero-float flag-algebra certificate and Lean 4.31.0 structural formalization breaking the **14-year-old hypercube 6-cycle edge Turán record** of Rahil Baber (2012, [`arXiv:1201.3587`](https://arxiv.org/abs/1201.3587)):

| Historical Bound | Method | Upper Bound on $\pi_e(C_6)$ | Gap Remaining to Conder's $1/3$ |
| :--- | :--- | :---: | :---: |
| Chung (1992) | Analytic counting | $\sqrt{2}-1 \approx 0.41421$ | $0.08088$ |
| Balogh–Hu–Lidický–Liu (2014) / Baber (2012, $Q_3$) | $Q_3$ edge flag algebras | $0.37552$ ($0.37550$) | $0.04218$ |
| Baber (2012, partial $Q_4$) | Partially defined $Q_4$ (grey edges) | $0.36577$ | $0.03244$ |
| **This Work (Full $Q_4$, Exact Rational)** | **Two-Tier Opposite-Face Pigeonhole Full-$Q_4$** | **$\dfrac{23{,}066{,}807{,}586{,}971}{64{,}000{,}000{,}000{,}000} \approx 0.36041887 < \dfrac{36045}{100000}$** | **$0.02709$ ($16.50\%$ of remaining gap closed!)** |

As an immediate corollary of Marko Pejić's theorem $\pi_e(C_{10}) \le \pi_e(C_6)$ (August 2026, [`arXiv:2608.12237`](https://arxiv.org/abs/2608.12237)), this also improves the upper bound on $\pi_e(C_{10})$ from $0.36577$ to $0.36041887 < 36042/100000$.

## Core Structural Method

A monolithic full-$Q_4$ edge-colored flag-algebra SDP faces millions of $C_6$-free edge-coloring isomorphism classes of the 32-edge 4-cube $Q_4$, which forced Baber (2012) to relax to partially defined $Q_4$-hypercubes with uncolored ("grey") edges (`0.36577`).

We evaluate **full** (zero grey edges) $Q_4$ edge flag algebras unconditionally via our **Two-Tier Opposite-Face Pigeonhole Reduction on $Q_4$**:
1. **Case 1 (Opposite Pair in $\mathcal{S}_{\mathrm{enum}}$):** Choosing nested tight $Q_3$-facet sets $|\mathcal{S}_{\mathrm{flag}}| = 26 \subsetneq |\mathcal{S}_{\mathrm{enum}}| = 36 \subsetneq |\mathcal{H}_e(Q_3)| = 116$, we exhaustively certify all $1{,}578{,}442$ Case-1 representatives (covering $3{,}304{,}435$ labeled valid opposite pairs) modulo $\mathrm{Aut}(Q_3) \times \mathbb{Z}_2$ in exact integer arithmetic with common denominator $L_4 D^2 = 384 \cdot 10^{12}$ (`6.37s`).
2. **Case 2 (No Opposite Pair in $\mathcal{S}_{\mathrm{enum}}$):** Because $Q_4$ has 4 disjoint pairs of opposite $Q_3$-facets, avoiding opposite pairs in $\mathcal{S}_{\mathrm{enum}}$ forces $m_f + m_e \le 4$ and $k = 8 - m_f - m_e \ge 4$ slack facets outside $\mathcal{S}_{\mathrm{enum}}$ ($M_{\mathrm{out}} = 0.27073345$). Using per-face linear envelopes $(Q_\tau)_{a,b} \le \frac{1}{2}(u_{\mathrm{face}(a)} + u_{\mathrm{face}(b)})$ (`4,181` exact integer entries) on full-irrep $Q_2 \to Q_3$ Gram blocks collapses the entire no-opposite-pair complement to **15 exact linear inequalities** (tightest at $(4, 0, 4)$: $0.36041879$).

## Repository Layout

- `certs/cert_pi_e_c6_q4.json` (`45,561 B`, SHA-256 `b88e3943cde2b1bf6a898cfa260cc200ef1e8654d4451b993fccfeee3d73cddc`): Exact $D = 10^6$ Gram-factored rational certificate.
- `verify/verify_zero_float.py`: Pure Python 3 stdlib verifier with AST zero-float self-audit (`float_literals=0, float_names=0`), exact integer arithmetic (`L_4 = 384`), checking all `1,578,442` Case-1 $Q_4$'s, `4,181` envelope entries, and `15/15` pigeonhole tail inequalities (~6.4s).
- `verify/verify_cross_and_invariance.py`: Second distinct author-authored zero-float cross-verifier checking Burnside/labeled $Q_3$ counts (`116` classes, `3,481` valid), Conder's $1/3$ coloring on $Q_5$/$Q_6$ with strictly positive $Q_3$ and $Q_2 \to Q_3$ shifts, `50/50` exact $\mathrm{Aut}(Q_4)$ invariance, `200/200` random tail checks, and exact Case-1 orbit-sum completeness (`3,304,435` labeled pairs) (~2.3s).
- `HypercubeEdgeC6/`: Lean 4.31.0 formalization (`0 sorry`, `0 admit`, `0 native_decide`, standard axioms only):
  - `Basic.lean`: `closed_walk_even_count` and `closed_walk6_at_most_three_dirs` (proving every 6-cycle in $Q_n$ lies inside a single $Q_3$-subcube).
  - `PigeonholeQ4.lean`: `opposite_face_pigeonhole`, `q4_pigeonhole_two_tier`, `non_opposite_degree_le`, `gram_quad_nonneg`, `avg_le_of_pointwise_le`, `per_face_q2_envelope`, `two_tier_q4_master_bound`, `two_tier_universal_q4_bound`, `certified_record_comparisons`.
- `CheckAxioms.lean`: Axiom audit printing axioms for all 11 core Lean 4 theorems.
- `scripts/`: Discovery SDP script (`solve_q4_edge_sdp.py`) and constructive rounding script (`round_certificate.py`).

## Quick Verification

```bash
python3 verify/verify_zero_float.py
python3 verify/verify_cross_and_invariance.py
lake build && lake env lean CheckAxioms.lean
```

## Author & License

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)
- **License:** MIT License (see `LICENSE`)
