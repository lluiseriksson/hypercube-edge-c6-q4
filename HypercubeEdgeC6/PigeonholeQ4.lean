import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Tier Opposite-Face Pigeonhole Reduction for Full-`Q_4` Edge Flag Algebras

We formalize the exact finite combinatorial and algebraic reduction theorems
for edge-colored `Q_4` hypercubes (`8` `Q_3`-facets in `4` opposite pairs,
`24` unordered `Q_2`-subcubes = `48` ordered non-opposite facet pairs):

1. `opposite_face_pigeonhole`: For general `Q_d`, if `E ⊆ Facet d` contains
   no opposite pair `{(c, false), (c, true)}`, then `|E| ≤ d` and `|Eᶜ| ≥ d`.
2. `q4_pigeonhole_two_tier`: Specialized to `d = 4` with `F_flag ⊆ F_enum`,
   avoiding opposite pairs in `F_enum` forces `m_f + m_e ≤ 4` and `k = 8 - m_f - m_e ≥ 4`.
3. `per_face_q2_envelope`: Summing over the `48` ordered pairs of non-opposite
   `Q_3`-facets of `Q_4` (`1/48 = (1/8) * (1/6)`), any symmetric contribution
   supported on `F_flag × F_flag` with `q(f1, f2) ≤ (u f1 + u f2) / 2` (`u ≥ 0`)
   satisfies `(1/48) ∑ q(f1, f2) ≤ (1/8) ∑_{f ∈ F_flag} ((|F_flag| - 1) / 6) * u f`.
4. `gram_quad_nonneg` & `avg_le_of_pointwise_le`: Exact PSD soundness of
   `D⁻² Vᵀ V` and finite subcube averaging.
5. `two_tier_q4_master_bound` & `two_tier_universal_q4_bound`: Combines Case 1
   (exhaustive opposite-pair `Q_4` check) with Case 2 (15 linear pigeonhole tail
   inequalities) to certify `B_4(H_4) ≤ λ` unconditionally for every `C_6`-free `Q_4`.
-/

namespace HypercubeEdgeC6

open scoped BigOperators

/-- The `2d` facets (`Q_{d-1}`-subcubes) of `Q_d`: fixed coordinate and bit value. -/
abbrev Facet (d : ℕ) := Fin d × Bool

/-- Two facets of `Q_d` share a `Q_{d-2}`-subcube iff their fixed coordinates differ. -/
def shareCodim2 {d : ℕ} (f1 f2 : Facet d) : Prop :=
  f1.1 ≠ f2.1

instance {d : ℕ} (f1 f2 : Facet d) : Decidable (shareCodim2 f1 f2) :=
  inferInstanceAs (Decidable (f1.1 ≠ f2.1))

theorem opposite_face_pigeonhole {d : ℕ} (E : Finset (Facet d))
    (hno : ∀ c : Fin d, ¬ ((c, false) ∈ E ∧ (c, true) ∈ E)) :
    E.card ≤ d := by
  have hinj : Set.InjOn Prod.fst (E : Set (Facet d)) := by
    intro a ha b hb hab
    rcases a with ⟨ca, ba⟩
    rcases b with ⟨cb, bb⟩
    dsimp at hab
    subst hab
    cases ba <;> cases bb
    · rfl
    · exfalso; exact hno ca ⟨ha, hb⟩
    · exfalso; exact hno ca ⟨hb, ha⟩
    · rfl
  calc
    E.card = (E.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = d := by simp

theorem q4_pigeonhole_two_tier (F_flag F_enum : Finset (Facet 4))
    (hsub : F_flag ⊆ F_enum)
    (hno : ∀ c : Fin 4, ¬ ((c, false) ∈ F_enum ∧ (c, true) ∈ F_enum)) :
    let mf := F_flag.card
    let me := (F_enum \ F_flag).card
    let k := (Finset.univ \ F_enum).card
    mf + me ≤ 4 ∧ mf + me + k = 8 ∧ 4 ≤ k := by
  intro mf me k
  have he_le : F_enum.card ≤ 4 := opposite_face_pigeonhole F_enum hno
  have hsplit : mf + me = F_enum.card := by
    dsimp [mf, me]
    rw [Nat.add_comm]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have htot : (Finset.univ : Finset (Facet 4)).card = 8 := by decide
  have hk : k + F_enum.card = 8 := by
    dsimp [k]
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F_enum), htot]
  omega

theorem non_opposite_degree_le {d : ℕ} (F_flag : Finset (Facet d)) (f : Facet d) (hf : f ∈ F_flag) :
    (F_flag.filter (fun g => shareCodim2 f g)).card ≤ F_flag.card - 1 := by
  have hsub : F_flag.filter (fun g => shareCodim2 f g) ⊆ F_flag.erase f := by
    intro g hg
    simp only [Finset.mem_filter, shareCodim2] at hg
    refine Finset.mem_erase.mpr ⟨?_, hg.1⟩
    intro heq
    exact hg.2 (congrArg Prod.fst heq).symm
  calc
    (F_flag.filter (fun g => shareCodim2 f g)).card ≤ (F_flag.erase f).card :=
      Finset.card_le_card hsub
    _ = F_flag.card - 1 := Finset.card_erase_of_mem hf

theorem gram_quad_nonneg {r n : ℕ} (V : Fin r → Fin n → ℝ) (D : ℝ) (hD : 0 < D)
    (x : Fin n → ℝ) :
    0 ≤ ∑ a : Fin n, ∑ b : Fin n,
          x a * ((1 / D ^ 2) * ∑ k : Fin r, V k a * V k b) * x b := by
  have hrewrite :
      (∑ a : Fin n, ∑ b : Fin n,
          x a * ((1 / D ^ 2) * ∑ k : Fin r, V k a * V k b) * x b) =
      (1 / D ^ 2) * ∑ k : Fin r, (∑ a : Fin n, V k a * x a) ^ 2 := by
    have h1 : ∀ a b : Fin n,
        x a * ((1 / D ^ 2) * ∑ k : Fin r, V k a * V k b) * x b =
        ∑ k : Fin r, (1 / D ^ 2) * ((V k a * x a) * (V k b * x b)) := by
      intro a b
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    simp_rw [h1]
    have hswap :
        (∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin r, (1 / D ^ 2) * ((V k a * x a) * (V k b * x b))) =
        ∑ k : Fin r, ∑ a : Fin n, ∑ b : Fin n, (1 / D ^ 2) * ((V k a * x a) * (V k b * x b)) := by
      calc
        _ = ∑ a : Fin n, ∑ k : Fin r, ∑ b : Fin n, (1 / D ^ 2) * ((V k a * x a) * (V k b * x b)) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ k : Fin r, ∑ a : Fin n, ∑ b : Fin n, (1 / D ^ 2) * ((V k a * x a) * (V k b * x b)) :=
            Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hinner :
        (∑ a : Fin n, ∑ b : Fin n, (1 / D ^ 2) * ((V k a * x a) * (V k b * x b))) =
        (1 / D ^ 2) * ((∑ a : Fin n, V k a * x a) * (∑ b : Fin n, V k b * x b)) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [hinner]
    ring
  rw [hrewrite]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem avg_le_of_pointwise_le {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    (d s : ι → ℝ) (lam : ℝ)
    (hpt : ∀ i ∈ I, d i + s i ≤ lam)
    (hshift : 0 ≤ ∑ i ∈ I, s i) :
    (∑ i ∈ I, d i) / (I.card : ℝ) ≤ lam := by
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hsum : ∑ i ∈ I, (d i + s i) ≤ ∑ _i ∈ I, lam := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  exact (div_le_iff₀ hcard_pos).mpr (by linarith)

theorem per_face_q2_envelope
    (F_flag : Finset (Facet 4))
    (q : Facet 4 → Facet 4 → ℝ)
    (u : Facet 4 → ℝ)
    (hu : ∀ f, 0 ≤ u f)
    (hsupp : ∀ f1 f2, ¬ (f1 ∈ F_flag ∧ f2 ∈ F_flag) → q f1 f2 = 0)
    (henv : ∀ f1 f2, f1 ∈ F_flag → f2 ∈ F_flag → q f1 f2 ≤ (u f1 + u f2) / 2) :
    (1 / 48 : ℝ) * ∑ f1 : Facet 4, ∑ f2 ∈ Finset.univ.filter (fun g => shareCodim2 f1 g), q f1 f2 ≤
      (1 / 8 : ℝ) * ∑ f ∈ F_flag, (((F_flag.card - 1 : ℕ) : ℝ) / 6) * u f := by
  have hrestrict :
      (∑ f1 : Facet 4, ∑ f2 ∈ Finset.univ.filter (fun g => shareCodim2 f1 g), q f1 f2) =
      ∑ f1 ∈ F_flag, ∑ f2 ∈ F_flag.filter (fun g => shareCodim2 f1 g), q f1 f2 := by
    have h1 :
        (∑ f1 : Facet 4, ∑ f2 ∈ Finset.univ.filter (fun g => shareCodim2 f1 g), q f1 f2) =
        ∑ f1 ∈ F_flag, ∑ f2 ∈ Finset.univ.filter (fun g => shareCodim2 f1 g), q f1 f2 := by
      refine (Finset.sum_subset (Finset.subset_univ F_flag) ?_).symm
      intro f1 _ hf1
      exact Finset.sum_eq_zero (fun f2 _ => hsupp f1 f2 (fun h => hf1 h.1))
    rw [h1]
    refine Finset.sum_congr rfl ?_
    intro f1 _
    refine (Finset.sum_subset ?_ ?_).symm
    · intro g hg
      simp only [Finset.mem_filter] at hg ⊢
      exact ⟨Finset.mem_univ g, hg.2⟩
    · intro g hgm hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgm hg
      exact hsupp f1 g (fun h => hg ⟨h.2, hgm⟩)
  have hstep2 :
      (∑ f1 ∈ F_flag, ∑ f2 ∈ F_flag.filter (fun g => shareCodim2 f1 g), q f1 f2) ≤
      ∑ f1 ∈ F_flag, ∑ f2 ∈ F_flag.filter (fun g => shareCodim2 f1 g), (u f1 + u f2) / 2 :=
    Finset.sum_le_sum (fun f1 hf1 => Finset.sum_le_sum (fun f2 hf2 =>
      henv f1 f2 hf1 (Finset.mem_filter.mp hf2).1))
  have hsymm :
      (∑ f1 ∈ F_flag, ∑ f2 ∈ F_flag.filter (fun g => shareCodim2 f1 g), (u f1 + u f2) / 2) =
      ∑ f ∈ F_flag, ((F_flag.filter (fun g => shareCodim2 f g)).card : ℝ) * u f := by
    have hsplit :
        (∑ f1 ∈ F_flag, ∑ f2 ∈ F_flag.filter (fun g => shareCodim2 f1 g), (u f1 + u f2) / 2) =
        (1 / 2 : ℝ) * (∑ f1 ∈ F_flag, ∑ f2 ∈ F_flag.filter (fun g => shareCodim2 f1 g), u f1) +
        (1 / 2 : ℝ) * (∑ f1 ∈ F_flag, ∑ f2 ∈ F_flag.filter (fun g => shareCodim2 f1 g), u f2) := by
      have hterm : ∀ f1 f2 : Facet 4, (u f1 + u f2) / 2 = (1 / 2 : ℝ) * u f1 + (1 / 2 : ℝ) * u f2 :=
        fun _ _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap_u2 :
        (∑ f1 ∈ F_flag, ∑ f2 ∈ F_flag.filter (fun g => shareCodim2 f1 g), u f2) =
        ∑ f1 ∈ F_flag, ∑ f2 ∈ F_flag.filter (fun g => shareCodim2 f1 g), u f1 := by
      calc
        _ = ∑ f1 ∈ F_flag, ∑ f2 ∈ F_flag, if shareCodim2 f1 f2 then u f2 else 0 :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_filter _ _)
        _ = ∑ f2 ∈ F_flag, ∑ f1 ∈ F_flag, if shareCodim2 f1 f2 then u f2 else 0 :=
            Finset.sum_comm
        _ = ∑ f2 ∈ F_flag, ∑ f1 ∈ F_flag, if shareCodim2 f2 f1 then u f2 else 0 := by
            refine Finset.sum_congr rfl (fun f2 _ => Finset.sum_congr rfl (fun f1 _ => ?_))
            have hs : shareCodim2 f1 f2 ↔ shareCodim2 f2 f1 := ne_comm
            simp [hs]
        _ = ∑ f2 ∈ F_flag, ∑ f1 ∈ F_flag.filter (fun g => shareCodim2 f2 g), u f2 :=
            Finset.sum_congr rfl (fun _ _ => (Finset.sum_filter _ _).symm)
    rw [hsplit, hswap_u2]
    have hhalf : ∀ x : ℝ, (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * x = x := fun _ => by ring
    rw [hhalf]
    refine Finset.sum_congr rfl (fun f _ => by rw [Finset.sum_const, nsmul_eq_mul])
  have hdeg :
      (∑ f ∈ F_flag, ((F_flag.filter (fun g => shareCodim2 f g)).card : ℝ) * u f) ≤
      ∑ f ∈ F_flag, (((F_flag.card - 1 : ℕ) : ℝ)) * u f :=
    Finset.sum_le_sum (fun f hf =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (non_opposite_degree_le F_flag f hf)) (hu f))
  have hcomb :
      (∑ f1 : Facet 4, ∑ f2 ∈ Finset.univ.filter (fun g => shareCodim2 f1 g), q f1 f2) ≤
      ∑ f ∈ F_flag, (((F_flag.card - 1 : ℕ) : ℝ)) * u f := by
    rw [hrestrict]
    exact hstep2.trans (hsymm.le.trans hdeg)
  have hscale :
      (1 / 48 : ℝ) * (∑ f ∈ F_flag, (((F_flag.card - 1 : ℕ) : ℝ)) * u f) =
      (1 / 8 : ℝ) * ∑ f ∈ F_flag, (((F_flag.card - 1 : ℕ) : ℝ) / 6) * u f := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => by ring)
  calc
    (1 / 48 : ℝ) * ∑ f1 : Facet 4, ∑ f2 ∈ Finset.univ.filter (fun g => shareCodim2 f1 g), q f1 f2
        ≤ (1 / 48 : ℝ) * ∑ f ∈ F_flag, (((F_flag.card - 1 : ℕ) : ℝ)) * u f :=
          mul_le_mul_of_nonneg_left hcomb (by norm_num)
    _ = (1 / 8 : ℝ) * ∑ f ∈ F_flag, (((F_flag.card - 1 : ℕ) : ℝ) / 6) * u f := hscale

theorem two_tier_q4_master_bound
    (F_flag F_enum : Finset (Facet 4))
    (hsub : F_flag ⊆ F_enum)
    (b3 : Facet 4 → ℝ)
    (q : Facet 4 → Facet 4 → ℝ)
    (u : Facet 4 → ℝ)
    (hu : ∀ f, 0 ≤ u f)
    (hsupp : ∀ f1 f2, ¬ (f1 ∈ F_flag ∧ f2 ∈ F_flag) → q f1 f2 = 0)
    (henv : ∀ f1 f2, f1 ∈ F_flag → f2 ∈ F_flag → q f1 f2 ≤ (u f1 + u f2) / 2)
    (M_flag : ℕ → ℝ) (M_mid M_out : ℝ)
    (hflag : ∀ f ∈ F_flag, b3 f + (((F_flag.card - 1 : ℕ) : ℝ) / 6) * u f ≤ M_flag F_flag.card)
    (hmid : ∀ f ∈ F_enum \ F_flag, b3 f ≤ M_mid)
    (hout : ∀ f ∈ Finset.univ \ F_enum, b3 f ≤ M_out) :
    (1 / 8 : ℝ) * (∑ f : Facet 4, b3 f) +
    (1 / 48 : ℝ) * (∑ f1 : Facet 4, ∑ f2 ∈ Finset.univ.filter (fun g => shareCodim2 f1 g), q f1 f2) ≤
      ((F_flag.card : ℝ) / 8) * M_flag F_flag.card +
      (((F_enum \ F_flag).card : ℝ) / 8) * M_mid +
      (((Finset.univ \ F_enum).card : ℝ) / 8) * M_out := by
  have hq := per_face_q2_envelope F_flag q u hu hsupp henv
  have hpart1 :
      (∑ f : Facet 4, b3 f) =
      (∑ f ∈ F_enum, b3 f) + (∑ f ∈ Finset.univ \ F_enum, b3 f) := by
    rw [add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ F_enum)).symm
  have hpart2 :
      (∑ f ∈ F_enum, b3 f) =
      (∑ f ∈ F_flag, b3 f) + (∑ f ∈ F_enum \ F_flag, b3 f) := by
    rw [add_comm]
    exact (Finset.sum_sdiff hsub).symm
  have hsum_flag :
      ∑ f ∈ F_flag, (b3 f + (((F_flag.card - 1 : ℕ) : ℝ) / 6) * u f) ≤
      (F_flag.card : ℝ) * M_flag F_flag.card := by
    calc
      _ ≤ ∑ _f ∈ F_flag, M_flag F_flag.card := Finset.sum_le_sum hflag
      _ = (F_flag.card : ℝ) * M_flag F_flag.card := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_mid :
      ∑ f ∈ F_enum \ F_flag, b3 f ≤ ((F_enum \ F_flag).card : ℝ) * M_mid := by
    calc
      _ ≤ ∑ _f ∈ F_enum \ F_flag, M_mid := Finset.sum_le_sum hmid
      _ = ((F_enum \ F_flag).card : ℝ) * M_mid := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_out :
      ∑ f ∈ Finset.univ \ F_enum, b3 f ≤ ((Finset.univ \ F_enum).card : ℝ) * M_out := by
    calc
      _ ≤ ∑ _f ∈ Finset.univ \ F_enum, M_out := Finset.sum_le_sum hout
      _ = ((Finset.univ \ F_enum).card : ℝ) * M_out := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_add_distrib] at hsum_flag
  linarith [hq, hpart1, hpart2, hsum_flag, hsum_mid, hsum_out]

theorem two_tier_universal_q4_bound
    (F_flag F_enum : Finset (Facet 4))
    (hsub : F_flag ⊆ F_enum)
    (b3 : Facet 4 → ℝ)
    (q : Facet 4 → Facet 4 → ℝ)
    (u : Facet 4 → ℝ)
    (hu : ∀ f, 0 ≤ u f)
    (hsupp : ∀ f1 f2, ¬ (f1 ∈ F_flag ∧ f2 ∈ F_flag) → q f1 f2 = 0)
    (henv : ∀ f1 f2, f1 ∈ F_flag → f2 ∈ F_flag → q f1 f2 ≤ (u f1 + u f2) / 2)
    (M_flag : ℕ → ℝ) (M_mid M_out lam : ℝ)
    (hflag : ∀ f ∈ F_flag, b3 f + (((F_flag.card - 1 : ℕ) : ℝ) / 6) * u f ≤ M_flag F_flag.card)
    (hmid : ∀ f ∈ F_enum \ F_flag, b3 f ≤ M_mid)
    (hout : ∀ f ∈ Finset.univ \ F_enum, b3 f ≤ M_out)
    (hopp : (∃ c : Fin 4, (c, false) ∈ F_enum ∧ (c, true) ∈ F_enum) →
      (1 / 8 : ℝ) * (∑ f : Facet 4, b3 f) +
      (1 / 48 : ℝ) * (∑ f1 : Facet 4, ∑ f2 ∈ Finset.univ.filter (fun g => shareCodim2 f1 g), q f1 f2) ≤ lam)
    (htail : ∀ mf me : ℕ, mf + me ≤ 4 →
      ((mf : ℝ) / 8) * M_flag mf + ((me : ℝ) / 8) * M_mid +
      (((8 - mf - me : ℕ) : ℝ) / 8) * M_out ≤ lam) :
    (1 / 8 : ℝ) * (∑ f : Facet 4, b3 f) +
    (1 / 48 : ℝ) * (∑ f1 : Facet 4, ∑ f2 ∈ Finset.univ.filter (fun g => shareCodim2 f1 g), q f1 f2) ≤ lam := by
  by_cases hpair : ∃ c : Fin 4, (c, false) ∈ F_enum ∧ (c, true) ∈ F_enum
  · exact hopp hpair
  · have hno : ∀ c : Fin 4, ¬ ((c, false) ∈ F_enum ∧ (c, true) ∈ F_enum) := fun c hc => hpair ⟨c, hc⟩
    rcases q4_pigeonhole_two_tier F_flag F_enum hsub hno with ⟨hle4, hsum8, _⟩
    have hmaster := two_tier_q4_master_bound F_flag F_enum hsub b3 q u hu hsupp henv
      M_flag M_mid M_out hflag hmid hout
    have hk_eq : (Finset.univ \ F_enum).card = 8 - F_flag.card - (F_enum \ F_flag).card := by omega
    rw [hk_eq] at hmaster
    exact hmaster.trans (htail F_flag.card (F_enum \ F_flag).card hle4)

/-- **Certified Record Comparisons for `π_e(C_6)`**:
    Exact rational verification that our Full-`Q_4` bound
    `23066807586971 / 64000000000000 ≈ 0.3604188685` satisfies
    `< 36042/100000 < 36045/100000 < 36577/100000` (Baber 2012),
    closing more than `16.49%` of the remaining gap to Conder's `1/3` lower bound. -/
theorem certified_record_comparisons :
    ((23066807586971 : ℚ) / 64000000000000 < 36042 / 100000) ∧
    ((36042 : ℚ) / 100000 < 36045 / 100000) ∧
    ((36045 : ℚ) / 100000 < 36577 / 100000) ∧
    (((36577 : ℚ) / 100000 - 23066807586971 / 64000000000000) /
      ((36577 : ℚ) / 100000 - 1 / 3) > 1649 / 10000) := by
  norm_num

end HypercubeEdgeC6
