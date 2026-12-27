import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.WindowCM
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- General form of the window comparison, using the lattice and translation
lemmas adapted from dhw1225's cubic proof. -/

open Finset Metric
open scoped Classical
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field Supply Semi

structure Rim (Ω : Set Space) (ε E : ℝ) : Prop where
  bounded : Bornology.IsBounded Ω
  upper : vol (thickening (ε+ε) Ω) ≤ vol Ω + E
  lower : ∃ U : Set Space, Bornology.IsBounded U ∧ thickening (ε+ε) U ⊆ Ω ∧ vol Ω - E ≤ vol U

variable {t ε E Y : ℝ} {Ω : Set Space}

private theorem comparison {G : Type*} [AddCommGroup G] [Fintype G]
    (π : Quad →+ G) (ht : t^4 = 5) (hY : 0 < Y) (h : Rim Ω ε E)
    (he : radius ht 1 ≤ ε * Y) (hn : ∀ g, ∃ z, π z = g ∧ ‖z‖ < ε*Y) (w : G) :
    |(Fintype.card G:ℝ) * (((lattice t Ω Y).filter (fun x => π x = w)).card:ℝ) -
      vol Ω * Y^4| ≤ E * Y^4 := by
  have step {U V : Set Space} (hu : Bornology.IsBounded U) (hv : Bornology.IsBounded V)
      (huv : thickening ε U ⊆ V) (g : G) :
      ∃ z, π z = g ∧ ∀ x ∈ lattice t U Y, x+z ∈ lattice t V Y := by
    obtain ⟨z,hz,hb⟩ := hn g
    refine ⟨z,hz,fun x hx => (mem_lattice ht hv hY).mpr (huv
      (mem_thickening_iff.mpr ⟨_,(mem_lattice ht hu hY).mp hx,dist_small hY ?_⟩))⟩
    rw [← emb_sub,add_sub_cancel_left,emb,norm_coeff]
    exact hb
  obtain ⟨U,hU,hsub,hvol⟩ := h.lower
  have hs := (thickening_thickening_subset ε ε U).trans hsub
  have hb := h.bounded
  have hi : ((lattice t (thickening ε U) Y).card:ℝ) ≤ (Fintype.card G:ℝ) *
      (((lattice t Ω Y).filter (fun x => π x = w)).card:ℝ) := by
    exact_mod_cast (translate_card π _ _ (step hU.thickening hb hs) w).2
  have ho : (Fintype.card G:ℝ) * (((lattice t Ω Y).filter (fun x => π x = w)).card:ℝ) ≤
      (lattice t (thickening ε Ω) Y).card := by
    exact_mod_cast (translate_card π _ _ (step hb hb.thickening (Set.Subset.refl _)) w).1
  have hi' := ((mul_le_mul_of_nonneg_right hvol (by positivity : 0 ≤ Y^4)).trans
    ((lattice_bounds ht hU.thickening hY he).2 U (Set.Subset.refl _))).trans hi
  have ho' := (ho.trans (lattice_bounds ht hb.thickening hY he).1).trans
    (mul_le_mul_of_nonneg_right ((vol_mono hb.thickening
      (thickening_thickening_subset ε ε Ω)).trans h.upper) (by positivity : 0 ≤ Y^4))
  exact abs_sub_le_iff.mpr ⟨by linarith only [ho'],by linarith only [hi']⟩

theorem rim_window (ht : t^4 = 5) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M : Level} {Z : ℕ} {R Y E : ℝ} {Ω : Set Space},
      0 < M → 1 ≤ R → (idx M:ℝ) * (Z:ℝ)^2 ≤ R^4 → 0 < Y → Rim Ω (C*R/Y) E →
      Window M Z (lattice t Ω Y) (vol Ω * Y^4) (E * Y^4) := by
  obtain ⟨A,hA,hnear⟩ := near_level
  let C := A + radius ht 1
  have hr := radius_pos ht 1
  have hC : 1 ≤ C := by unfold C; linarith
  refine ⟨C,hC,?_⟩
  intro M Z R Y E Ω hm hR hs hy h q hp ho hq w
  let _ : Finite (O ⧸ modulus M) :=
    (modulus M).finiteQuotientOfFreeOfNeBot (modulus_ne hm)
  let _ := Fintype.ofFinite (O ⧸ modulus M)
  let _ : ∀ P : q, Fintype (O ⧸ P.val) := residueFintype hp
  have hs' : (idx M:ℝ) * period q ≤ R^4 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hs
    rw [sq (Z:ℝ)]
    exact_mod_cast hq
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have he : radius ht 1 ≤ C*R/Y*Y := by
    rw [div_mul_cancel₀ _ hy.ne']
    exact (show radius ht 1 ≤ C by unfold C; linarith).trans
      (le_mul_of_one_le_right (zero_le_one.trans hC) hR)
  have hn (g) : ∃ z, levelReduce M q z = g ∧ ‖z‖ < C*R/Y*Y := by
    obtain ⟨z,hz,hz'⟩ := hnear M q hm hp ho R hR hs' g
    rw [div_mul_cancel₀ _ hy.ne']
    exact ⟨z,hz,hz'.trans_lt (mul_lt_mul_of_pos_right (by unfold C; linarith) hpos)⟩
  have hh := comparison (levelReduce M q) ht hy h he hn w
  rw [Fintype.card_prod,level_card,residue_card,Nat.cast_mul] at hh
  convert hh using 1
  congr 5
  ext
  simp

lemma Window.single {M : Level} {s : Finset Quad} {V E : ℝ} (h : Window M 1 s V E)
    (w : Residue.Ring M) :
    |(idx M:ℝ) * ((s.filter (fun x => Residue.res M x = w)).card:ℝ) - V| ≤ E := by
  have he (x : Quad) : levelReduce M ∅ x = (w,0) ↔ Residue.res M x = w := by
    exact ⟨fun h => congrArg Prod.fst h,fun hx => Prod.ext hx (by funext i; exact absurd i.property (notMem_empty _))⟩
  simpa only [he,period,prod_empty,Nat.cast_one,mul_one] using
    h ∅ (by simp) (by simp) (by simp [period]) (w,0)

end Quartic5.Sieve
end
