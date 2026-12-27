import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SievePrelim
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.GraphTransfer
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.UnitPrimes
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.LocalWave
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-!
A four-shift Selberg sieve using prime ideals with four distinct forbidden
residues. The physical sum is over a single fixed congruence class.
-/

open Finset NumberField CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field Quartic5.Supply

theorem expect_pi_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ι → Type*} [∀ i, Fintype (R i)] (f : (i : ι) → R i → ℝ) :
    (𝔼 z : (i : ι) → R i, ∏ i, f i (z i)) = ∏ i, 𝔼 u, f i u := by
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_pi,Nat.cast_prod,
    prod_div_distrib,Fintype.prod_sum]

def shiftResidue (P : Ideal O) (u : Quad) := Ideal.Quotient.mk P (ofQuad u)

def separated (v : Fin 4 → Quad) (P : Ideal O) :=
  Function.Injective (fun i => shiftResidue P (v i))

def quadCost (P : Ideal O) : ℝ := 4 / ((P.absNorm:ℝ)-4)

def quadWeight (d : Finset (Ideal O)) := ∏ P ∈ d, quadCost P

def quadG (A : Finset (Ideal O)) (D : ℕ) := ∑ d ∈ selPack A D, quadWeight d

def quadResidues (v : Fin 4 → Quad) (P : Ideal O) :=
  univ.image (fun i => shiftResidue P (v i))

def quadAtom (v : Fin 4 → Quad) (P : Ideal O) (r : O ⧸ P) : ℝ :=
  if r ∈ quadResidues v P then -1 else quadCost P

def quadBasis (v : Fin 4 → Quad) (d : Finset (Ideal O)) (y : Quad) : ℝ :=
  ∏ P ∈ d, quadAtom v P (shiftResidue P y)

def quadSum (v : Fin 4 → Quad) (A : Finset (Ideal O)) (D : ℕ) (y : Quad) : ℝ :=
  ∑ d ∈ selPack A D, quadBasis v d y

lemma quadCost_pos {P : Ideal O} (h : 8 ≤ P.absNorm) : 0 < quadCost P := by
  have hn : (8:ℝ) ≤ P.absNorm := by exact_mod_cast h
  exact div_pos (by norm_num) (by linarith)

lemma quadCost_le_one {P : Ideal O} (h : 8 ≤ P.absNorm) : quadCost P ≤ 1 := by
  have hn : (8:ℝ) ≤ P.absNorm := by exact_mod_cast h
  exact div_le_one_of_le₀ (by linarith) (by linarith)

lemma quadWeight_nonneg {A : Finset (Ideal O)} (h : ∀ P ∈ A, 8 ≤ P.absNorm) :
    0 ≤ quadWeight A := prod_nonneg (fun P hP => (quadCost_pos (h P hP)).le)

lemma quadG_ge_one {A : Finset (Ideal O)} {D : ℕ}
    (h : ∀ P ∈ A, 8 ≤ P.absNorm) (hD : 1 ≤ D) : 1 ≤ quadG A D := by
  have he : ∅ ∈ selPack A D := pack_mem.mpr ⟨empty_subset _,by simpa [period]⟩
  refine le_trans ?_ (single_le_sum (f:=quadWeight)
    (fun d hd => quadWeight_nonneg (fun P hP => h P ((pack_mem.mp hd).1 hP))) he)
  simp [quadWeight]

lemma quadAtom_abs (v : Fin 4 → Quad) {P : Ideal O} (h : 8 ≤ P.absNorm)
    (r : O ⧸ P) : |quadAtom v P r| ≤ 1 := by
  unfold quadAtom
  split
  · norm_num
  rw [abs_of_pos (quadCost_pos h)]
  exact quadCost_le_one h

lemma quadAtom_avoid {v : Fin 4 → Quad} {P : Ideal O} (hp : Prime P)
    {y : Quad} (h : ∀ i, good (y - v i) ∧ P.absNorm < nval (y - v i)) :
    quadAtom v P (shiftResidue P y) = quadCost P := by
  apply ite_eq_right
  intro hm
  obtain ⟨i,_,hi⟩ := mem_image.mp hm
  apply avoids_small_prime hp (h i).1 (h i).2
  rw [map_sub,← Ideal.Quotient.eq]
  exact hi.symm

lemma quadSum_avoid {v : Fin 4 → Quad} {A : Finset (Ideal O)}
    (hp : ∀ P ∈ A, Prime P) (D : ℕ) {y : Quad}
    (h : ∀ P ∈ A, ∀ i, good (y - v i) ∧ P.absNorm < nval (y - v i)) :
    quadSum v A D y = quadG A D := by
  exact sum_congr rfl (fun d hd => prod_congr rfl (fun P hP =>
    quadAtom_avoid (hp P ((pack_mem.mp hd).1 hP)) (h P ((pack_mem.mp hd).1 hP))))

private lemma quadLocalMean {v : Fin 4 → Quad} {P : Ideal O}
    (hv : separated v P) [Fintype (O ⧸ P)] (a b : ℝ) :
    (𝔼 r : O ⧸ P, if r ∈ quadResidues v P then a else b) =
      (4*a + ((P.absNorm:ℝ)-4)*b) / P.absNorm := by
  have hq : (quadResidues v P).card = 4 := by
    rw [quadResidues,card_image_of_injective _ hv,card_univ,Fintype.card_fin]
  have hc : Fintype.card (O ⧸ P) = P.absNorm :=
    Nat.card_eq_fintype_card.symm.trans (Ideal.absNorm_eq_natCard P).symm
  rw [expect_eq_sum_div_card,sum_ite,filter_mem_eq_inter,univ_inter,← sdiff_eq_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),
    Nat.cast_sub (card_le_card (subset_univ _)),card_univ,hc,hq]
  push_cast
  rfl

lemma quadAtom_mean {v : Fin 4 → Quad} {P : Ideal O}
    (h : 8 ≤ P.absNorm) (hv : separated v P) [Fintype (O ⧸ P)] :
    (𝔼 r : O ⧸ P, quadAtom v P r) = 0 := by
  have hn : (8:ℝ) ≤ P.absNorm := by exact_mod_cast h
  have h₁ : (0:ℝ) < P.absNorm - 4 := by linarith
  rw [show (𝔼 r : O ⧸ P, quadAtom v P r) = _ from quadLocalMean hv (-1) (quadCost P),
    quadCost,mul_div_cancel₀ _ h₁.ne']
  norm_num

lemma quadAtom_sq_mean {v : Fin 4 → Quad} {P : Ideal O}
    (h : 8 ≤ P.absNorm) (hv : separated v P) [Fintype (O ⧸ P)] :
    (𝔼 r : O ⧸ P, quadAtom v P r * quadAtom v P r) = quadCost P := by
  have hn : (8:ℝ) ≤ P.absNorm := by exact_mod_cast h
  have h₀ : (0:ℝ) < P.absNorm := by linarith
  have h₁ : (0:ℝ) < P.absNorm - 4 := by linarith
  have he (r : O ⧸ P) : quadAtom v P r * quadAtom v P r =
      if r ∈ quadResidues v P then 1 else (quadCost P)^2 := by
    unfold quadAtom
    split <;> ring
  simp_rw [he]
  rw [quadLocalMean hv,quadCost]
  field_simp
  ring

def quadPair (v : Fin 4 → Quad) (d e : Finset (Ideal O)) (P : Ideal O)
    (r : O ⧸ P) : ℝ :=
  (if P ∈ d then quadAtom v P r else 1) * (if P ∈ e then quadAtom v P r else 1)

lemma quadPair_abs (v : Fin 4 → Quad) (d e : Finset (Ideal O)) {P : Ideal O}
    (h : 8 ≤ P.absNorm) (r : O ⧸ P) : |quadPair v d e P r| ≤ 1 := by
  rw [quadPair,abs_mul]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) ?_ <;> split
  all_goals first | exact quadAtom_abs _ h _ | simp

lemma quadPair_mean {v : Fin 4 → Quad} (d e : Finset (Ideal O)) {P : Ideal O}
    (h : 8 ≤ P.absNorm) (hv : separated v P) [Fintype (O ⧸ P)] :
    (𝔼 r : O ⧸ P, quadPair v d e P r) =
      if P ∈ d then (if P ∈ e then quadCost P else 0) else (if P ∈ e then 0 else 1) := by
  by_cases hd : P ∈ d <;> by_cases he : P ∈ e <;>
    simp [quadPair,hd,he,quadAtom_sq_mean h hv,quadAtom_mean h hv]

def quadLift (v : Fin 4 → Quad) (A d e : Finset (Ideal O)) (g : Residues A) :=
  ∏ P : A, quadPair v d e P.val (g P)

lemma quadLift_reduce (v : Fin 4 → Quad) {A d e : Finset (Ideal O)}
    (hd : d ⊆ A) (he : e ⊆ A) (y : Quad) :
    quadLift v A d e (reduce A y) = quadBasis v d y * quadBasis v e y := by
  have hx : quadLift v A d e (reduce A y) = ∏ P ∈ A, quadPair v d e P (shiftResidue P y) :=
    prod_attach A (fun P => quadPair v d e P (shiftResidue P y))
  rw [hx]
  simp only [quadPair,prod_mul_distrib,prod_ite_mem,inter_eq_right.mpr hd,
    inter_eq_right.mpr he,quadBasis]

lemma quadLift_abs (v : Fin 4 → Quad) {A : Finset (Ideal O)} (d e : Finset (Ideal O))
    (h : ∀ P ∈ A, 8 ≤ P.absNorm) (g : Residues A) : |quadLift v A d e g| ≤ 1 := by
  rw [quadLift,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _)
    (fun P _ => quadPair_abs _ _ _ (h P P.property) _)

theorem quadLift_mean {v : Fin 4 → Quad} {A d e : Finset (Ideal O)}
    (h : ∀ P ∈ A, 8 ≤ P.absNorm) (hv : ∀ P ∈ A, separated v P)
    (hd : d ⊆ A) (he : e ⊆ A) [∀ P : A, Fintype (O ⧸ P.val)] :
    (𝔼 g : Residues A, quadLift v A d e g) = if d = e then quadWeight d else 0 := by
  let f (P : Ideal O) := if P ∈ d then (if P ∈ e then quadCost P else 0)
    else (if P ∈ e then (0:ℝ) else 1)
  have hx : (𝔼 g : Residues A, quadLift v A d e g) = ∏ P ∈ A, f P := by
    rw [← prod_attach A f]
    refine (expect_pi_mul (fun P : A => quadPair v d e P.val)).trans ?_
    exact prod_congr rfl (fun P _ => quadPair_mean d e (h P P.property) (hv P P.property))
  rw [hx]
  by_cases hh : d = e
  · subst e
    rw [ite_eq_left rfl,quadWeight,← inter_eq_right.mpr hd,← prod_ite_mem]
    refine prod_congr rfl fun P _ => ?_
    by_cases hP : P ∈ d <;> simp [f,hP]
  rw [ite_eq_right hh]
  have hx' : ∃ P ∈ A, (P ∈ d ∧ P ∉ e) ∨ (P ∈ e ∧ P ∉ d) := by
    by_contra! hs
    apply hh
    ext P
    exact ⟨fun h => (hs P (hd h)).1 h, fun h => (hs P (he h)).2 h⟩
  obtain ⟨P,hP,hh'⟩ := hx'
  apply prod_eq_zero hP
  rcases hh' with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [f,h1,h2]

def boxVolume (T : ℕ) (M : Level) : ℝ := (2*(T:ℝ)+1)^4 / (idx M:ℝ)

def quadError (T : ℕ) (M : Level) (D : ℕ) : ℝ := 16 * (2*(T:ℝ)+1)^3 * ((idx M:ℝ) * (D:ℝ)^2)

theorem quadBasis_bound {M : Level} (hm : 0 < M) (T : ℕ) (x : O)
    {A d e : Finset (Ideal O)} {D : ℕ} {v : Fin 4 → Quad}
    (hp : ∀ P ∈ A, Prime P) (ho : ∀ P ∈ A, ¬P ∣ modulus M)
    (h : ∀ P ∈ A, 8 ≤ P.absNorm) (hv : ∀ P ∈ A, separated v P)
    (hd : d ∈ selPack A D) (he : e ∈ selPack A D) :
    (∑ y ∈ classBox T M x, quadBasis v d y * quadBasis v e y) ≤
      boxVolume T M * (if d = e then quadWeight d else 0) + quadError T M D := by
  have hs : d ∪ e ⊆ A := union_subset (pack_mem.mp hd).1 (pack_mem.mp he).1
  have hP (P) (hP : P ∈ d ∪ e) := hp P (hs hP)
  let _ : ∀ P : ↥(d ∪ e), Fintype (O ⧸ P.val) := residueFintype hP
  have h8 (P) (hP : P ∈ d ∪ e) := h P (hs hP)
  have hb := class_box_crt hm hP (fun P hP => ho P (hs hP)) T x
    (quadLift v (d ∪ e) d e) (quadLift_abs v d e h8)
  simp_rw [quadLift_reduce v subset_union_left subset_union_right] at hb
  rw [quadLift_mean h8 (fun P hP => hv P (hs hP)) subset_union_left subset_union_right,
    mul_one] at hb
  have hn : (period (d ∪ e):ℝ) ≤ (D:ℝ)^2 := by
    rw [sq]
    exact_mod_cast (period_union_le (e:=e) hp (pack_mem.mp hd).1).trans
      (Nat.mul_le_mul (pack_mem.mp hd).2 (pack_mem.mp he).2)
  rw [add_comm,← sub_le_iff_le_add]
  refine (abs_le.mp hb).2.trans ?_
  unfold quadError
  gcongr

theorem quadSum_square {M : Level} (hm : 0 < M) (T : ℕ) (x : O)
    {A : Finset (Ideal O)} (D : ℕ) {v : Fin 4 → Quad}
    (hp : ∀ P ∈ A, Prime P) (ho : ∀ P ∈ A, ¬P ∣ modulus M)
    (h : ∀ P ∈ A, 8 ≤ P.absNorm) (hv : ∀ P ∈ A, separated v P) :
    (∑ y ∈ classBox T M x, (quadSum v A D y)^2) ≤
      boxVolume T M * quadG A D + ((selPack A D).card:ℝ)^2 * quadError T M D := by
  simp only [quadSum,sq,sum_mul_sum]
  rw [sum_comm]
  have hl (d) (hd : d ∈ selPack A D) :
      (∑ y ∈ classBox T M x, ∑ e ∈ selPack A D, quadBasis v d y * quadBasis v e y) ≤
        boxVolume T M * quadWeight d + (selPack A D).card * quadError T M D := by
    rw [sum_comm]
    refine (sum_le_sum (fun e he => quadBasis_bound hm T x hp ho h hv hd he)).trans_eq ?_
    rw [sum_add_distrib,← mul_sum,sum_ite_eq,ite_eq_left hd,sum_const,nsmul_eq_mul]
  refine (sum_le_sum hl).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,quadG]
  ring

theorem quad_sieve {M : Level} (hm : 0 < M) (T : ℕ) (x : O)
    {A : Finset (Ideal O)} {D : ℕ} {v : Fin 4 → Quad}
    (hp : ∀ P ∈ A, Prime P) (ho : ∀ P ∈ A, ¬P ∣ modulus M)
    (h : ∀ P ∈ A, 8 ≤ P.absNorm) (hv : ∀ P ∈ A, separated v P)
    (hD : 1 ≤ D) (g : Quad → ℝ) (hg : ∀ y, g y ≤ 1)
    (hs : ∀ y, g y ≠ 0 → ofQuad y - x ∈ modulus M ∧
      ∀ P ∈ A, ∀ i, good (y - v i) ∧ P.absNorm < nval (y - v i)) :
    (∑ y ∈ box4 T, g y) ≤ boxVolume T M / quadG A D +
      ((selPack A D).card:ℝ)^2 * quadError T M D := by
  let G := quadG A D
  have hG : 1 ≤ G := quadG_ge_one h hD
  have hg0 := zero_lt_one.trans_le hG
  have hg2 := one_le_pow₀ hG (n:=2)
  have hs' : (∑ y ∈ box4 T, g y) * G^2 ≤
      ∑ y ∈ classBox T M x, (quadSum v A D y)^2 := by
    rw [sum_mul,classBox,sum_filter]
    refine sum_le_sum fun y _ => ?_
    by_cases hy : g y = 0
    · rw [hy,zero_mul]
      split
      · exact sq_nonneg _
      · exact le_rfl
    obtain ⟨hy₁,hy₂⟩ := hs y hy
    rw [ite_eq_left hy₁,quadSum_avoid hp D hy₂]
    exact mul_le_of_le_one_left (sq_nonneg _) (hg y)
  apply (le_div_iff₀ (show 0 < G^2 by positivity)).mpr
    (hs'.trans (quadSum_square hm T x D hp ho h hv)) |>.trans
  rw [add_div]
  refine add_le_add ?_ (div_le_self ?_ hg2)
  · change boxVolume T M * G / G^2 ≤ boxVolume T M / G
    exact le_of_eq (by field_simp)
  unfold quadError
  positivity


end Quartic5.Sieve

end
end

section

/-!
The logarithmic first moment of the four-dimensional sieve. Choosing
a sufficiently short prime range makes the discarded tail at most half.
-/

open NumberField CMGold Finset Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field

def quadEuler (A : Finset (Ideal O)) : ℝ := ∏ P ∈ A, (1 + quadCost P)

lemma quadEuler_pos {A : Finset (Ideal O)} (h : ∀ P ∈ A, 8 ≤ P.absNorm) :
    0 < quadEuler A := prod_pos (fun P hP => add_pos zero_lt_one (quadCost_pos (h P hP)))

lemma quadEuler_sum (A : Finset (Ideal O)) : quadEuler A = ∑ d ∈ A.powerset, quadWeight d :=
  prod_one_add _

lemma quad_cost_identity {P : Ideal O} (h : 8 ≤ P.absNorm) :
    4 / (P.absNorm:ℝ) * (1 + quadCost P) = quadCost P := by
  have hn : (8:ℝ) ≤ P.absNorm := by exact_mod_cast h
  have h0 : (0:ℝ) < P.absNorm := by linarith
  have h4 : (0:ℝ) < P.absNorm-4 := by linarith
  rw [quadCost]
  field_simp
  ring

lemma quad_contribution {P : Ideal O} (h : 8 ≤ P.absNorm)
    {A : Finset (Ideal O)} (hp : P ∈ A) :
    (∑ d ∈ A.powerset, if P ∈ d then quadWeight d else 0) =
      4 / (P.absNorm:ℝ) * quadEuler A := by
  rw [← insert_erase hp,sum_powerset_insert (notMem_erase P A),
    quadEuler,prod_insert (notMem_erase P A),← mul_assoc,quad_cost_identity h,
    prod_one_add,mul_sum]
  have hn (d) (hd : d ∈ (A.erase P).powerset) : P ∉ d :=
    fun h => notMem_erase P A (mem_powerset.mp hd h)
  rw [sum_eq_zero (fun d hd => ite_eq_right (hn d hd)),zero_add]
  exact sum_congr rfl (fun d hd => (ite_eq_left (mem_insert_self P d)).trans
    (prod_insert (hn d hd)))

lemma quad_log_moment {A : Finset (Ideal O)} (h : ∀ P ∈ A, 8 ≤ P.absNorm) :
    (∑ d ∈ A.powerset, log (period d) * quadWeight d) =
      4 * (∑ P ∈ A, log P.absNorm / (P.absNorm:ℝ)) * quadEuler A := by
  have hs (d) (hd : d ∈ A.powerset) : log (period d) * quadWeight d =
      ∑ P ∈ A, log P.absNorm * (if P ∈ d then quadWeight d else 0) := by
    have hd' := mem_powerset.mp hd
    have ht (P) (hP : P ∈ d) : (P.absNorm:ℝ) ≠ 0 := by
      have := h P (hd' hP)
      exact_mod_cast (by omega : P.absNorm ≠ 0)
    rw [period,Nat.cast_prod,log_prod ht,sum_mul]
    simp only [mul_ite,mul_zero,sum_ite_mem,inter_eq_right.mpr hd']
  rw [sum_congr rfl hs,sum_comm,mul_sum,sum_mul]
  refine sum_congr rfl fun P hP => ?_
  rw [← mul_sum,quad_contribution (h P hP) hP]
  ring

lemma quad_tail {A : Finset (Ideal O)} (h : ∀ P ∈ A, 8 ≤ P.absNorm)
    {D : ℕ} (hD : 1 ≤ D) :
    log D * (quadEuler A - quadG A D) ≤
      4 * (∑ P ∈ A, log P.absNorm / (P.absNorm:ℝ)) * quadEuler A := by
  rw [← quad_log_moment h,quadEuler_sum,quadG,selPack,sum_filter,
    ← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have h8 (P) (hP : P ∈ d) := h P (mem_powerset.mp hd hP)
  have h0 : 0 < period d := prod_pos (fun P hP => by have := h8 P hP; omega)
  have hn := quadWeight_nonneg h8
  change log D * (quadWeight d - (if period d ≤ D then quadWeight d else 0)) ≤ _
  split
  · rw [sub_self,mul_zero]
    exact mul_nonneg (log_nonneg (by exact_mod_cast h0)) hn
  rename_i hx
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_right (log_le_log (by exact_mod_cast hD)
    (Nat.cast_le.mpr (lt_of_not_ge hx).le)) hn

lemma quad_euler_lower {A : Finset (Ideal O)} (h : ∀ P ∈ A, 8 ≤ P.absNorm) :
    1 ≤ quadEuler A * (primeDensity A)^4 := by
  rw [quadEuler,primeDensity,← prod_pow,← prod_mul_distrib]
  apply one_le_prod₀
  intro P hP
  have hp := h P hP
  have hn : (8:ℝ) ≤ P.absNorm := by exact_mod_cast hp
  have h0 : (0:ℝ) < P.absNorm := by linarith
  have h1 : 1 / (P.absNorm:ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) h0.le
  have he := one_add_mul_le_pow (show -2 ≤ -(1/(P.absNorm:ℝ)) by linarith) 4
  rw [← sub_eq_add_neg] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (show 0 ≤ 1 + quadCost P from add_nonneg zero_le_one (quadCost_pos hp).le))
  push_cast
  apply le_of_eq
  linear_combination quad_cost_identity hp

theorem quad_denominator {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (h : ∀ P ∈ A, 8 ≤ P.absNorm) {D : ℕ} (hD : 1 < D)
    (ht : 8 * (∑ P ∈ A, log P.absNorm / ((P.absNorm:ℝ) - 1)) ≤ log D) :
    1 / quadG A D ≤ 2 * (primeDensity A)^4 := by
  have he := quadEuler_pos h
  have hg := zero_lt_one.trans_le (quadG_ge_one h hD.le)
  have hl := log_pos (show (1:ℝ) < D by exact_mod_cast hD)
  have ht' : 8 * (∑ P ∈ A, log P.absNorm / (P.absNorm:ℝ)) ≤ log D := by
    refine le_trans ?_ ht
    refine mul_le_mul_of_nonneg_left (sum_le_sum (fun P hP => ?_)) (by norm_num)
    exact div_le_div_of_nonneg_left (log_nonneg (norm_one (hp P hP)).le)
      (sub_pos.mpr (norm_one (hp P hP))) (sub_le_self _ zero_le_one)
  have hhalf : quadEuler A ≤ 2 * quadG A D := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [quad_tail h hD.le,mul_le_mul_of_nonneg_right ht' he.le]
  rw [div_le_iff₀ hg]
  refine (quad_euler_lower h).trans ?_
  exact (mul_le_mul_of_nonneg_right hhalf (pow_nonneg (primeDensity_pos hp).le 4)).trans_eq
    (by ring)

def quadLevel (T : ℕ) := ⌊exp (log T / 10)⌋₊

theorem quad_range :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ᶠ T : ℕ in atTop,
      1 < quadLevel T ∧
      ∀ A : Finset (Ideal O), (∀ P ∈ A, Prime P) → (∀ P ∈ A, 8 ≤ P.absNorm) →
        (∀ P ∈ A, (P.absNorm:ℝ) ≤ exp (θ * log T)) →
        1 / quadG A (quadLevel T) ≤ 2 * (primeDensity A)^4 := by
  obtain ⟨C,hC,h⟩ := prime_log_weight_le
  let θ := 1 / (160 * (1+C))
  have hθ : 0 < θ := by unfold θ; positivity
  have h1 : θ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  refine ⟨θ,hθ,h1,?_⟩
  have ht : Tendsto (fun T : ℕ => log T) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd := ht.atTop_div_const (by norm_num : (0:ℝ) < 10)
  have hq : Tendsto quadLevel atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp hd)
  filter_upwards [(ht.const_mul_atTop hθ).eventually h,hq.eventually (eventually_gt_atTop 1),
    hd.eventually (floor_exp_log_lower (by norm_num : (1:ℝ)/2 < 1)),
    ht.eventually (eventually_gt_atTop 0)] with T hw hD hl ht'
  refine ⟨hD,fun A hp h8 hle => quad_denominator hp h8 hD ?_⟩
  refine (mul_le_mul_of_nonneg_left (hw A (fun P hP => ⟨hp P hP,hle P hP⟩))
    (by norm_num : (0:ℝ) ≤ 8)).trans (le_trans ?_ hl)
  unfold θ
  field_simp
  linarith

end Quartic5.Sieve

end
end

section

/-!
Four independent shifts suffice. Repetitions are controlled before using
the sieve, by comparison with the number of injective four-tuples.
-/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Sieve

private lemma one_pair_count {W Y : Type*} [Fintype W] [DecidableEq Y] (F : W → Y)
    {D : ℝ} (hD : 0 ≤ D) (hf : ∀ v, (∑ u, if F u = v then (1:ℝ) else 0) ≤ D)
    (i j : Fin 4) :
    (∑ q : Fin 4 → W, if i ≠ j ∧ F (q i) = F (q j) then (1:ℝ) else 0) ≤
      D * (Fintype.card W:ℝ)^3 := by
  by_cases hij : i = j
  · subst j
    simp only [ne_eq,not_true_eq_false,false_and,ite_false,sum_const_zero]
    positivity
  let R := ({k : Fin 4 // k ≠ i} → W)
  let e : W × R ≃ (Fin 4 → W) := (Equiv.piSplitAt i (fun _ => W)).symm
  have hc : Fintype.card {k : Fin 4 // k ≠ i} = 3 := by
    rw [Fintype.card_subtype_compl (fun k => k = i),Fintype.card_subtype_eq,Fintype.card_fin]
  have hr : Fintype.card R = (Fintype.card W)^3 := by
    unfold R
    rw [Fintype.card_fun,hc]
  let g (q : Fin 4 → W) : ℝ := if i ≠ j ∧ F (q i) = F (q j) then 1 else 0
  change (∑ q, g q) ≤ _
  rw [← Equiv.sum_comp e g,Fintype.sum_prod_type,sum_comm]
  have hpair (z : R) : (∑ w, g (e (w,z))) ≤ D := by
    have he (w : W) : g (e (w,z)) =
        if F w = F (z ⟨j, Ne.symm hij⟩) then (1:ℝ) else 0 := by
      have he' (k : Fin 4) := Equiv.piSplitAt_symm_apply i (fun _ => W) (w,z) k
      unfold g e
      rw [he' i,he' j]
      simp [hij,Ne.symm hij]
    simp_rw [he]
    exact hf _
  refine (sum_le_sum (fun z _ => hpair z)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,hr,Nat.cast_pow,mul_comm]

lemma count_collisions {W Y : Type*} [Fintype W] [DecidableEq Y] (F : W → Y)
    {D : ℝ} (hD : 0 ≤ D) (hf : ∀ v, (∑ u, if F u = v then (1:ℝ) else 0) ≤ D) :
    (∑ q : Fin 4 → W, if ¬Function.Injective (fun i => F (q i)) then (1:ℝ) else 0) ≤
      16 * D * (Fintype.card W:ℝ)^3 := by
  let g (p : Fin 4 × Fin 4) (q : Fin 4 → W) :=
    if p.1 ≠ p.2 ∧ F (q p.1) = F (q p.2) then (1:ℝ) else 0
  have hn (p q) : 0 ≤ g p q := by unfold g; split <;> norm_num
  have hs (q : Fin 4 → W) :
      (if ¬Function.Injective (fun i => F (q i)) then (1:ℝ) else 0) ≤ ∑ p, g p q := by
    split
    · rename_i hq
      unfold Function.Injective at hq
      push Not at hq
      obtain ⟨i,j,hij,hne⟩ := hq
      refine le_trans ?_ (single_le_sum (fun p _ => hn p q) (mem_univ (i,j)))
      simp [g,hij,hne]
    exact sum_nonneg (fun p _ => hn p q)
  refine (sum_le_sum (fun q _ => hs q)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun p _ => one_pair_count F hD hf p.1 p.2)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin]
  push_cast
  ring

lemma repeated_small (W : Type*) [Fintype W] [DecidableEq W] :
    (Fintype.card W:ℝ)^4 ≤ 32^4 +
      2 * (∑ q : Fin 4 → W, if Function.Injective q then (1:ℝ) else 0) := by
  have hc := count_collisions (fun w : W => w) zero_le_one (by intro v; simp)
  have he : (∑ q : Fin 4 → W, if Function.Injective q then (1:ℝ) else 0) +
      (∑ q : Fin 4 → W, if ¬Function.Injective q then (1:ℝ) else 0) =
        (Fintype.card W:ℝ)^4 := by
    rw [← sum_add_distrib]
    have hh (q : Fin 4 → W) : (if Function.Injective q then (1:ℝ) else 0) +
        (if ¬Function.Injective q then (1:ℝ) else 0) = 1 := by
      by_cases h : Function.Injective q <;> simp [h]
    rw [sum_congr rfl (fun q _ => hh q)]
    simp
  change (∑ q : Fin 4 → W, if ¬Function.Injective q then (1:ℝ) else 0) ≤ _ at hc
  rcases le_total (Fintype.card W:ℝ) 32 with h|h
  · refine le_add_of_le_of_nonneg (pow_le_pow_left₀ (Nat.cast_nonneg _) h 4) ?_
    exact mul_nonneg (by norm_num) (sum_nonneg fun q _ => by split <;> norm_num)
  have hx := mul_le_mul_of_nonneg_right h
    (by positivity : (0:ℝ) ≤ (Fintype.card W:ℝ)^3)
  linarith only [hx,hc,he]

abbrev Draw (U : Finset Quad) := Fin 4 → U

def shifts {U : Finset Quad} (q : Draw U) : Fin 4 → Quad := fun i => (q i).val

def allFour (f : Quad → ℝ) (v : Fin 4 → Quad) (y : Quad) : ℝ :=
  if Function.Injective v ∧ ∀ i, f (y-v i) ≠ 0 then 1 else 0

private lemma successful_count (U : Finset Quad) (f : Quad → ℝ) (y : Quad) :
    let W := U.filter fun u => f (y-u) ≠ 0
    (∑ q : Draw W, if Function.Injective q then (1:ℝ) else 0) ≤
      ∑ q : Draw U, allFour f (shifts q) y := by
  intro W
  let embed (q : Draw W) : Draw U := fun i => ⟨(q i).val,(mem_filter.mp (q i).property).1⟩
  have hi : Function.Injective embed := by
    intro q r hqr
    funext i
    exact Subtype.ext (congrArg (fun u : U => u.val) (congrFun hqr i))
  have hn (q : Draw U) : 0 ≤ allFour f (shifts q) y := by
    unfold allFour
    split <;> norm_num
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image embed))
    (fun q _ _ => hn q))
  rw [sum_image hi.injOn]
  refine sum_le_sum fun q _ => ?_
  split
  · rename_i hq
    have hj : Function.Injective (shifts (embed q)) :=
      fun i j he => hq (Subtype.ext he)
    have hs (i : Fin 4) : f (y - shifts (embed q) i) ≠ 0 :=
      (mem_filter.mp (q i).property).2
    rw [allFour,ite_eq_left ⟨hj,hs⟩]
  exact hn _

theorem fourth_distinct (U : Finset Quad) (f : Quad → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (y : Quad) :
    (𝔼 u ∈ U, f (y-u))^4 ≤ (32/(U.card:ℝ))^4 +
      2 * (𝔼 q : Draw U, allFour f (shifts q) y) := by
  let W := U.filter (fun u => f (y-u) ≠ 0)
  have hs : (∑ u ∈ U, f (y-u)) ≤ (W.card:ℝ) := by
    have he : (∑ u ∈ W, f (y-u)) = ∑ u ∈ U, f (y-u) := by
      refine sum_subset (filter_subset _ _) (fun u hU hW => ?_)
      exact Classical.byContradiction fun h => hW (mem_filter.mpr ⟨hU,h⟩)
    rw [← he]
    simpa using (sum_le_sum (s:=W) (fun u _ => (hf (y-u)).2))
  have ht := repeated_small W
  rw [Fintype.card_coe] at ht
  have hu : (∑ u ∈ U, f (y-u))^4 ≤ 32^4 +
      2 * (∑ q : Draw U, allFour f (shifts q) y) := by
    refine (pow_le_pow_left₀ (sum_nonneg fun u _ => (hf (y-u)).1) hs 4).trans (ht.trans ?_)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (successful_count U f y) (by norm_num))
  simp only [expect_eq_sum_div_card,div_pow,card_univ,Draw,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_fin,Nat.cast_pow,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hu (by positivity)

theorem separation_prob {U : Finset Quad} (hu : 0 < U.card) (P : Ideal Field.O)
    {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ v : Field.O ⧸ P, ((U.filter fun u => shiftResidue P u = v).card:ℝ) ≤ D * U.card) :
    (𝔼 q : Draw U, if ¬separated (shifts q) P then (1:ℝ) else 0) ≤ 16 * D := by
  have hs (v : Field.O ⧸ P) : (∑ u : U, if shiftResidue P u.val = v then (1:ℝ) else 0)
      ≤ D * U.card := by
    rw [univ_eq_attach U,sum_attach U (fun u => if shiftResidue P u = v then (1:ℝ) else 0),
      sum_boole]
    exact hf _
  have hc := count_collisions (fun u : U => shiftResidue P u.val)
    (by positivity : 0 ≤ D * U.card) hs
  rw [Fintype.card_coe] at hc
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
    Nat.cast_pow,div_le_iff₀ (by positivity)]
  refine le_trans ?_ (show 16 * (D * U.card) * (U.card:ℝ)^3 ≤ 16 * D * (U.card:ℝ)^4
    from le_of_eq (by ring))
  refine le_trans (sum_le_sum ?_) hc
  intro q _
  unfold separated shifts
  by_cases h : Function.Injective (fun i => shiftResidue P (q i).val) <;> simp [h]

end Quartic5.Sieve

end
end

section

/-!
Local collision factors for the four-shift sieve. Small primes use the
given fibre estimate. Larger primes divide a nonzero shift difference.
-/

open NumberField CMGold Finset Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field Quartic5.Supply

def coincident (v : Fin 4 → Quad) (P : Ideal O) := ¬separated v P

def collisionProduct (v : Fin 4 → Quad) (A : Finset (Ideal O)) : ℝ :=
  ∏ P ∈ A, (1 + (if coincident v P then 80 / (P.absNorm:ℝ) else 0))

def collisionCost (v : Fin 4 → Quad) (A : Finset (Ideal O)) : ℝ :=
  if Function.Injective v then collisionProduct v A else 0

lemma collisionProduct_nonneg (v : Fin 4 → Quad) (A : Finset (Ideal O)) :
    0 ≤ collisionProduct v A := prod_nonneg (fun P _ => by split <;> positivity)

lemma collisionCost_nonneg (v : Fin 4 → Quad) (A : Finset (Ideal O)) :
    0 ≤ collisionCost v A := by
  unfold collisionCost
  split
  · exact collisionProduct_nonneg v A
  · exact le_rfl

lemma collision_loss {P : Ideal O} (hp : Prime P) :
    1 ≤ (1 - 1/(P.absNorm:ℝ))^4 * (1 + 80 / (P.absNorm:ℝ)) := by
  have hs := singular_pow_factor (norm_one hp).le (show (0:ℝ) ≤ 2 by norm_num) 4
  norm_num at hs
  have hc := cost_le_twice hp
  have ht : 0 < selCost P := selCost_pos hp
  have he : (1 - 1/(P.absNorm:ℝ)) * (1 + selCost P) = 1 := by
    rw [mul_add,mul_one,selCost_cancel hp]
    ring
  have hu := (pow_le_pow_left₀ (add_nonneg zero_le_one ht.le) (add_le_add le_rfl hc) 4).trans hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (pow_nonneg (factor_pos hp).le 4))
  rw [← mul_pow,he,one_pow]

lemma separated_density {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (v : Fin 4 → Quad) :
    (primeDensity (A.filter (separated v)))^4 ≤ (primeDensity A)^4 * collisionProduct v A := by
  rw [primeDensity,prod_filter,primeDensity,collisionProduct,← prod_pow,← prod_pow,
    ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun P hP => ?_
  by_cases h : separated v P
  · simp [h,coincident]
  simpa [h,coincident] using collision_loss (hp P hP)

lemma prime_hit_period {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    {x : Quad} (hx : x ≠ 0) (hm : ∀ P ∈ A, ofQuad x ∈ P) : period A ≤ nval x := by
  have hc : (A : Set (Ideal O)).Pairwise IsCoprime :=
    fun P hP Q hQ h => prime_coprime (hp P hP) (hp Q hQ) h
  have hd : (∏ P ∈ A,P) ∣ Ideal.span {ofQuad x} := by
    rw [Ideal.dvd_iff_le,Ideal.prod_eq_iInf_of_pairwise_isCoprime hc]
    exact le_iInf fun P => le_iInf fun hP =>
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hm P hP))
  have hz : ofQuad x ≠ 0 := by
    intro ha
    exact hx (ofQuad_inj (ha.trans (map_zero ofQuad).symm))
  have he := absNorm_le_of_dvd (spanI_eq_zero.not.mpr hz) hd
  rw [map_prod,spanI,Ideal.absNorm_span_singleton,norm_eq] at he
  exact he

lemma prime_hit_count {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    {x : Quad} (hx : x ≠ 0) (hm : ∀ P ∈ A, ofQuad x ∈ P) :
    (A.card:ℝ) * log 2 ≤ log (mass x) := by
  have he : (2:ℕ)^A.card ≤ period A := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun P h => two_le_absNorm_of_prime (hp P h))
  have hn : (2:ℝ)^A.card ≤ mass x := by
    unfold mass
    exact_mod_cast he.trans (prime_hit_period hp hx hm)
  rw [← log_pow]
  exact log_le_log (by positivity) hn

lemma short_height :
    ∀ᶠ T : ℕ in atTop, ∀ x : Quad, x ≠ 0 → ‖x‖ ≤ 2*(T:ℝ) →
      log (mass x) ≤ 8*log T := by
  obtain ⟨C,hC,_,_,h⟩ := coordinates_bound
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*C))]
    with T ht
  intro x hx hn
  have ha : (0:ℝ) < mass x := by
    unfold mass nval
    exact_mod_cast Int.natAbs_pos.mpr (norm_ne hx)
  have hb : C * ‖x‖ ≤ (T:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ C by linarith),
      mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) T)]
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hd := log_le_log ha ((h x).trans (pow_le_pow_left₀ (by positivity) hb 4))
  rw [log_pow,log_pow] at hd
  push_cast at hd
  linarith

lemma prime_hit_large {T : ℕ} (ht : 0 < log T) {A : Finset (Ideal O)}
    (hp : ∀ P ∈ A, Prime P) (hl : ∀ P ∈ A, log T < (P.absNorm:ℝ))
    {x : Quad} (hx : x ≠ 0) (hn : log (mass x) ≤ 8 * log T) :
    (∑ P ∈ A, if ofQuad x ∈ P then 1/(P.absNorm:ℝ) else 0) ≤ 8 / log 2 := by
  let B := A.filter (fun P => ofQuad x ∈ P)
  have hb := prime_hit_count (A:=B) (fun P h => hp P (mem_filter.mp h).1)
    hx (fun P h => (mem_filter.mp h).2)
  rw [← sum_filter]
  refine (sum_le_sum (s:=B) (fun P h => one_div_le_one_div_of_le ht
    (hl P (mem_filter.mp h).1).le)).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ ht (by positivity)]
  exact hb.trans hn

lemma quad_large_reciprocal {T : ℕ} (ht : 0 < log T) {A : Finset (Ideal O)}
    (hp : ∀ P ∈ A, Prime P) (hl : ∀ P ∈ A, log T < (P.absNorm:ℝ))
    {v : Fin 4 → Quad} (hi : Function.Injective v)
    (hn : ∀ i j, i ≠ j → log (mass (v i - v j)) ≤ 8 * log T) :
    (∑ P ∈ A.filter (coincident v), 1/(P.absNorm:ℝ)) ≤ 16 * (8 / log 2) := by
  let f (p : Fin 4 × Fin 4) (P : Ideal O) : ℝ :=
    if p.1 ≠ p.2 ∧ ofQuad (v p.1 - v p.2) ∈ P then 1/(P.absNorm:ℝ) else 0
  have hf (p P) : 0 ≤ f p P := by unfold f; split <;> positivity
  rw [sum_filter]
  have hs (P : Ideal O) :
      (if coincident v P then 1/(P.absNorm:ℝ) else 0) ≤ ∑ p, f p P := by
    split
    · rename_i hh
      unfold coincident separated Function.Injective at hh
      push Not at hh
      obtain ⟨i,j,hij,hi'⟩ := hh
      have he : ofQuad (v i - v j) ∈ P := by
        rw [map_sub,← Ideal.Quotient.eq]
        exact hij
      refine le_trans ?_ (single_le_sum (fun p _ => hf p P) (mem_univ (i,j)))
      exact le_of_eq (ite_eq_left ⟨hi',he⟩).symm
    exact sum_nonneg fun p _ => hf p P
  refine (sum_le_sum (fun P _ => hs P)).trans ?_
  rw [sum_comm]
  have hb (p : Fin 4 × Fin 4) : (∑ P ∈ A, f p P) ≤ 8 / log 2 := by
    obtain ⟨i,j⟩ := p
    by_cases he : i = j
    · subst j
      simp only [f,ne_eq,not_true_eq_false,false_and,ite_false,sum_const_zero]
      positivity
    simpa only [f,he,ne_eq,not_false_eq_true,true_and] using prime_hit_large ht hp hl
      (sub_ne_zero.mpr (mt (@hi i j) he)) (hn i j he)
  refine (sum_le_sum (fun p _ => hb p)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin]
  norm_num

lemma collision_split (v : Fin 4 → Quad) (A : Finset (Ideal O)) (r : ℝ) :
    collisionProduct v A =
      (∏ P ∈ (A.filter (fun P => r < (P.absNorm:ℝ))).filter (coincident v),
        (1 + 80/(P.absNorm:ℝ))) *
      collisionProduct v (A.filter (fun P => (P.absNorm:ℝ) ≤ r)) := by
  rw [collisionProduct,← prod_filter_mul_prod_filter_not A (fun P => r < (P.absNorm:ℝ))]
  simp only [not_lt,collisionProduct]
  congr 1
  rw [prod_filter (coincident v)]
  exact prod_congr rfl fun P _ => by split <;> simp

def FibreBound (U : Finset Quad) (A : Finset (Ideal O)) (D ζ δ : ℝ) (T : ℕ) : Prop :=
  ∀ P ∈ A, 8 ≤ P.absNorm → (P.absNorm:ℝ) ≤ log T → ∀ r : O ⧸ P,
    ((U.filter fun u => Ideal.Quotient.mk P (ofQuad u) = r).card:ℝ) ≤
      (D * (P.absNorm:ℝ)^(-ζ) + δ) * U.card

lemma collision_prob_bound {A : Finset (Ideal O)} {D ζ δ : ℝ} {T : ℕ}
    (hD : 0 ≤ D) (hζ : 0 < ζ) (hd : 0 ≤ δ) (hδ : δ * (log T)^(ζ/2) ≤ 1)
    {U : Finset Quad} (hU : 0 < U.card) (hf : FibreBound U A D ζ δ T)
    {P : Ideal O} (hp : P ∈ A) (h8 : 8 ≤ P.absNorm) (hl : (P.absNorm:ℝ) ≤ log T) :
    (𝔼 q : Draw U, if coincident (shifts q) P then (1:ℝ) else 0) ≤
      (16*(D+1)) * (P.absNorm:ℝ)^(-(ζ/2)) := by
  have hn : 1 ≤ (P.absNorm:ℝ) := by exact_mod_cast (by omega : 1 ≤ P.absNorm)
  have hn' := zero_lt_one.trans_le hn
  have he := separation_prob hU P (show 0 ≤ D*(P.absNorm:ℝ)^(-ζ)+δ by positivity)
    (hf P hp h8 hl)
  have hs : δ ≤ (P.absNorm:ℝ)^(-(ζ/2)) := by
    have hx := (mul_le_mul_of_nonneg_left (rpow_le_rpow hn'.le hl
      (show 0 ≤ ζ/2 by positivity)) hd).trans hδ
    rw [rpow_neg hn'.le,← one_div]
    exact (le_div_iff₀ (by positivity)).mpr hx
  have ha : (P.absNorm:ℝ)^(-ζ) ≤ (P.absNorm:ℝ)^(-(ζ/2)) :=
    rpow_le_rpow_of_exponent_le hn (by linarith)
  have he' : (𝔼 q : Draw U, if coincident (shifts q) P then (1:ℝ) else 0) =
      𝔼 q : Draw U, if ¬separated (shifts q) P then (1:ℝ) else 0 := by
    refine expect_congr rfl fun q _ => ?_
    by_cases h : separated (shifts q) P <;> simp [coincident,h]
  rw [he']
  refine he.trans ?_
  rw [mul_assoc (16:ℝ) (D+1),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ha hD) hs) (by norm_num)

theorem collision_cost_mean {D ζ : ℝ} (hD : 0 ≤ D) (hζ : 0 < ζ) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ T : ℕ in atTop, ∀ (A : Finset (Ideal O)) (U : Finset Quad)
      (δ : ℝ), (∀ P ∈ A, Prime P) → (∀ P ∈ A, 8 ≤ P.absNorm) →
      0 < U.card → (∀ u ∈ U, ‖u‖ ≤ (T:ℝ)) →
      0 ≤ δ → δ * (log T)^(ζ/2) ≤ 1 → FibreBound U A D ζ δ T →
      (𝔼 q : Draw U, collisionCost (shifts q) A) ≤ J := by
  obtain ⟨J,hJ,h⟩ := singular_mean_core (show 0 ≤ (80:ℝ) by norm_num)
    (show 0 ≤ 16*(D+1) by positivity) (show 0 < ζ/2 by positivity)
  let H := exp (80 * (16 * (8/log 2)))
  have hH : 0 < H := exp_pos _
  refine ⟨H * J,mul_pos hH hJ,?_⟩
  filter_upwards [short_height,eventually_gt_atTop 1] with T ht ht'
  intro A U δ hp h8 hu hn hd hδ hf
  have hL := log_pos (show 1 < (T:ℝ) by exact_mod_cast ht')
  let _ : Nonempty U := Finset.Nonempty.coe_sort (card_pos.mp hu)
  let S := A.filter fun P => (P.absNorm:ℝ) ≤ log T
  let L := A.filter fun P => log T < (P.absNorm:ℝ)
  have hl (P) (hP : P ∈ L) := (mem_filter.mp hP).2
  have hp' (P) (hP : P ∈ L) := hp P (mem_filter.mp hP).1
  have hs (P) (hP : P ∈ S) := (mem_filter.mp hP).1
  have hb := h (fun P (q : Draw U) => coincident (shifts q) P) S
    (fun P hP => hp P (hs P hP)) (fun P hP =>
      collision_prob_bound hD hζ hd hδ hu hf (hs P hP) (h8 P (hs P hP)) (mem_filter.mp hP).2)
  change (𝔼 q : Draw U, collisionProduct (shifts q) S) ≤ J at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hH.le)
  rw [mul_expect]
  refine expect_le_expect fun q _ => ?_
  unfold collisionCost
  split
  · rename_i hi
    have hv (i j : Fin 4) (hij : i ≠ j) : log (mass (shifts q i - shifts q j)) ≤
        8 * log T := by
      refine ht _ (sub_ne_zero.mpr (mt (@hi i j) hij)) ?_
      refine (norm_sub_le _ _).trans ?_
      rw [two_mul]
      exact add_le_add (hn _ (q i).property) (hn _ (q j).property)
    have hh := quad_large_reciprocal hL hp' hl hi hv
    have hh' := (singular_exp (show 0 ≤ (80:ℝ) by norm_num)
      (L.filter (coincident (shifts q)))).trans
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh (by norm_num)))
    rw [collision_split _ A (log T)]
    exact mul_le_mul_of_nonneg_right hh' (collisionProduct_nonneg _ _)
  exact mul_nonneg hH.le (collisionProduct_nonneg _ _)


end Quartic5.Sieve

end
end

section

/-!
Choosing the sieve range uniformly in the fixed modulus.
-/

open Finset NumberField CMGold Real Filter
open Seven (oneDegreePrimes mem_oneDegreePrimes prime_of_prime_norm mertens_oneDegree)
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field Quartic5.Supply

def quadPrimes (θ : ℝ) (T : ℕ) (A : Finset (Ideal O)) :=
  A.filter fun P => 8 ≤ P.absNorm ∧ (P.absNorm:ℝ) ≤ exp (θ*log T)

def fullCover (T : ℕ) (A F E : Finset (Ideal O)) : Prop :=
  ∀ P : Ideal O, P.absNorm.Prime → P.absNorm ≤ T → P ∈ A ∨ P ∈ F ∨ P ∈ E

lemma quadPrimes_sub (θ : ℝ) (T : ℕ) (A : Finset (Ideal O)) :
    quadPrimes θ T A ⊆ A := filter_subset _ _

lemma norm_cut_le {T : ℕ} (ht : 1 ≤ T) {θ : ℝ} (hθ : θ ≤ 1) :
    exp (θ * log T) ≤ T := by
  have h₁ : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  rw [← le_log_iff_exp_le (zero_lt_one.trans_le h₁)]
  exact mul_le_of_le_one_left (log_nonneg h₁) hθ

lemma small_cover {θ : ℝ} (hθ : θ ≤ 1) {T : ℕ} (ht : 1 ≤ T)
    {A F E : Finset (Ideal O)} (h : fullCover T A F E) :
    oneDegreePrimes K (θ * log T) ⊆ quadPrimes θ T A ∪ F ∪ E ∪ idealBall K 7 := by
  intro P hP
  obtain ⟨hp,hn⟩ := (mem_oneDegreePrimes K).mp hP
  have hT : P.absNorm ≤ T := Nat.cast_le.mp (hn.trans (norm_cut_le ht hθ))
  by_cases h8 : 8 ≤ P.absNorm
  · refine mem_union.mpr (Or.inl ?_)
    rcases h P hp hT with hA|hF|hE
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hA,h8,hn⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hF)))
    exact mem_union.mpr (Or.inr hE)
  exact mem_union.mpr (Or.inr (mem_idealBall.mpr ⟨(prime_of_prime_norm K hp).ne_zero,by omega⟩))

lemma inv_union_le (A B : Finset (Ideal O)) :
    (∑ P ∈ A ∪ B, 1 / (P.absNorm:ℝ)) ≤
      (∑ P ∈ A, 1 / (P.absNorm:ℝ)) + ∑ P ∈ B, 1 / (P.absNorm:ℝ) :=
  le_trans (le_add_of_nonneg_right (sum_nonneg (s:=A ∩ B)
    (f:=fun P => 1 / (P.absNorm:ℝ)) (by intros; positivity))) sum_union_inter.le

theorem quad_density {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ A F E : Finset (Ideal O),
      (∀ P ∈ A, Prime P) → (∀ P ∈ F, Prime P) → fullCover T A F E →
      (∑ P ∈ E, 1 / (P.absNorm:ℝ)) ≤ B →
      primeDensity (quadPrimes θ T A) ≤ C / (primeDensity F * log T) := by
  obtain ⟨D,hD,h⟩ := mertens_oneDegree K
  let b := ∑ P ∈ idealBall K 7, 1 / (P.absNorm:ℝ)
  let C := exp (D+B+b-log θ)
  refine ⟨C,exp_pos _,?_⟩
  have ht : Tendsto (fun T : ℕ => log T) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(ht.const_mul_atTop hθ).eventually h,eventually_gt_atTop 1] with T hv hT
  intro A F E hp hf hcov he
  let S := quadPrimes θ T A
  have hs (P) (hP : P ∈ S) := hp P (quadPrimes_sub _ _ _ hP)
  have hL := log_pos (show 1 < (T:ℝ) by exact_mod_cast hT)
  have hv' := (abs_le.mp hv).1
  rw [log_mul hθ.ne' hL.ne'] at hv'
  have hu := (sum_le_sum_of_subset_of_nonneg (small_cover h1 hT.le hcov)
    (f:=fun P => 1/(P.absNorm:ℝ)) (by intros; positivity)).trans
    (inv_union_le (S ∪ F ∪ E) (idealBall K 7))
  rw [le_div_iff₀ (mul_pos (primeDensity_pos hf) hL),← log_le_log_iff
    (mul_pos (primeDensity_pos hs) (mul_pos (primeDensity_pos hf) hL)) (exp_pos _),
    log_mul (primeDensity_pos hs).ne' (mul_pos (primeDensity_pos hf) hL).ne',
    log_mul (primeDensity_pos hf).ne' hL.ne',log_exp]
  unfold S b at *
  linarith only [hv',hu,inv_union_le (quadPrimes θ T A ∪ F) E,inv_union_le (quadPrimes θ T A) F,
    he,(density_log_bounds hs).1,(density_log_bounds hf).1]

lemma small_error_pow (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, C * (log T)^4 * (quadLevel T : ℝ)^4 ≤ (T:ℝ) := by
  have ht : Tendsto (fun T : ℕ => log T / 2) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp ht).const_mul (16*C)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 1] with T hv hT
  have h₁ : 1 < (T:ℝ) := by exact_mod_cast hT
  have hl := log_pos h₁
  change 16*C*((log T/2)^4 * exp (-(log T/2))) < 1 at hv
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_one (exp_pos _)] at hv
  have hx : C * (log T)^4 ≤ exp (log T/2) := by linarith
  have hy : (quadLevel T : ℝ)^4 ≤ exp (log T/2) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (exp_pos _).le) 4).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    linarith
  refine (mul_le_mul hx hy (by positivity) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,add_halves,exp_log (zero_lt_one.trans h₁)]

theorem quad_error_small {M : Level} (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ∀ R : ℕ, T ≤ R → ∀ A : Finset (Ideal O),
      (∀ P ∈ A, Prime P) →
      ((selPack A (quadLevel T)).card:ℝ)^2 * quadError R M (quadLevel T) ≤
        boxVolume R M / (log T)^4 := by
  obtain ⟨C,hC,h⟩ := pack_card_bound
  have ht : Tendsto (fun T : ℕ => log T) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto quadLevel atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp (ht.atTop_div_const (by norm_num)))
  filter_upwards [small_error_pow (16*C^2*(idx M:ℝ)^2),hd.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_gt_atTop 0)] with T hv hD hL
  intro R hr A hp
  have hw := pow_le_pow_left₀ (Nat.cast_nonneg _) (h _ hD A hp) 2
  have hh : 16*C^2*(idx M:ℝ)^2 * (log T)^4 * (quadLevel T:ℝ)^4 ≤ 2*(R:ℝ)+1 :=
    hv.trans (by linarith [show (T:ℝ) ≤ R by exact_mod_cast hr, Nat.cast_nonneg (α:=ℝ) R])
  have hm₀ := idx_pos hm
  unfold boxVolume quadError
  refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
  rw [le_div_iff₀ (by positivity : 0 < (log T)^4),le_div_iff₀ (by positivity : 0 < (idx M:ℝ))]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2*(R:ℝ)+1)^3)]

end Quartic5.Sieve

end
end

section

/-!
Uniform fourth moments of shifted large-norm prime indicators in the
power-basis box. Constants are fixed before the congruence modulus.
-/

open Finset NumberField CMGold Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field Quartic5.Supply

lemma allFour_le (f : Quad → ℝ) (v : Fin 4 → Quad) (y : Quad) :
    allFour f v y ≤ 1 := by unfold allFour; split <;> norm_num

lemma allFour_ne {f : Quad → ℝ} {v : Fin 4 → Quad} {y : Quad}
    (h : allFour f v y ≠ 0) : Function.Injective v ∧ ∀ i, f (y - v i) ≠ 0 := by
  unfold allFour at h
  split at h
  · assumption
  contradiction

lemma boxVolume_pos {M : Level} (hm : 0 < M) (R : ℕ) : 0 < boxVolume R M := by
  have hm₀ := idx_pos hm
  unfold boxVolume
  positivity

theorem allFour_upper {M : Level} {R T : ℕ} (hm : 0 < M) {A : Finset (Ideal O)}
    (hp : ∀ P ∈ A, Prime P) (ho : ∀ P ∈ A, ¬ P ∣ modulus M)
    (h8 : ∀ P ∈ A, 8 ≤ P.absNorm) (hT : ∀ P ∈ A, P.absNorm ≤ T)
    (hD : 1 ≤ quadLevel T)
    (hg : ∀ J ⊆ A, 1 / quadG J (quadLevel T) ≤ 2 * (primeDensity J)^4)
    (he : ∀ J ⊆ A, ((selPack J (quadLevel T)).card:ℝ)^2 * quadError R M (quadLevel T) ≤
      boxVolume R M / (log T)^4)
    (x r : O) (f : Quad → ℝ) (v : Fin 4 → Quad)
    (hf : ∀ y, f y ≠ 0 → ofQuad y - x ∈ modulus M ∧ good y ∧ T < nval y)
    (hv : ∀ i, ofQuad (v i) - r ∈ modulus M) :
    (∑ y ∈ box4 R, allFour f v y) ≤
      boxVolume R M * (2 * (primeDensity A)^4) * collisionCost v A +
        boxVolume R M / (log T)^4 := by
  by_cases hi : Function.Injective v
  · let J := A.filter (separated v)
    have hs : J ⊆ A := filter_subset _ _
    have hx (y : Quad) (hy : allFour f v y ≠ 0) :
        ofQuad y - (x+r) ∈ modulus M ∧ ∀ P ∈ J, ∀ i,
          good (y-v i) ∧ P.absNorm < nval (y-v i) := by
      have h (i : Fin 4) := hf _ ((allFour_ne hy).2 i)
      constructor
      · have hu := (modulus M).add_mem (h 0).1 (hv 0)
        rw [map_sub,show ofQuad y - ofQuad (v 0) - x + (ofQuad (v 0) - r) =
          ofQuad y - (x + r) by ring] at hu
        exact hu
      exact fun P hP i => ⟨(h i).2.1,(hT P (hs hP)).trans_lt (h i).2.2⟩
    have hb := quad_sieve hm R (x+r) (A:=J) (v:=v) (fun P hP => hp P (hs hP))
      (fun P hP => ho P (hs hP)) (fun P hP => h8 P (hs hP))
      (fun P hP => (mem_filter.mp hP).2) hD (allFour f v) (allFour_le f v) hx
    refine hb.trans (add_le_add ?_ (he J hs))
    rw [collisionCost,ite_eq_left hi,div_eq_mul_one_div,mul_assoc (boxVolume R M),mul_assoc (2:ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((hg J hs).trans (mul_le_mul_of_nonneg_left (separated_density hp v) (by norm_num)))
      (boxVolume_pos hm R).le
  have hz (y) : allFour f v y = 0 := by simp [allFour,hi]
  simp only [hz,sum_const_zero,collisionCost,hi,ite_false,mul_zero,zero_add]
  exact div_nonneg (boxVolume_pos hm _).le (by positivity)

lemma fourth_box_count (R : ℕ) (U : Finset Quad) (f : Quad → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    (∑ y ∈ box4 R, (𝔼 u ∈ U, f (y-u))^4) ≤
      (2*(R:ℝ)+1)^4 * (32/(U.card:ℝ))^4 +
      2 * (𝔼 q : Draw U, ∑ y ∈ box4 R, allFour f (shifts q) y) := by
  refine (sum_le_sum (s:=box4 R) (fun y _ => fourth_distinct U f hf y)).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,cube_card,← mul_sum,expect_sum_comm]

private lemma fourth_price {V m L H N a C J : ℝ}
    (hv : 0 ≤ V) (hm : 1 ≤ m) (hh : 0 < H) (hl : H ≤ L) (hn : m*L ≤ N)
    (ha : 0 ≤ a) (hc : a ≤ C / H) (hj : 0 ≤ J) :
    V * (32/N)^4 + 2 * (V/m * (2 * a^4) * J + V/m / L^4) ≤
      (32^4 + 2 + 4 * C^4 * J) * (V/m) / H^4 := by
  have hm' := zero_lt_one.trans_le hm
  have hl' := hh.trans_le hl
  have hs := (mul_le_mul_of_nonneg_left hl hm'.le).trans hn
  have hn' := (mul_pos hm' hh).trans_le hs
  have h₁ : V * (32/N)^4 ≤ V * (32/(m*H))^4 := by
    gcongr
  have h₂ : V * (32/(m*H))^4 ≤ 32^4 * (V/m) / H^4 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hm (n:=3)) hv]
  have h₃ : V/m * (2 * a^4) * J ≤ V/m * (2 * (C/H)^4) * J := by
    gcongr
  have h₄ : V/m / L^4 ≤ V/m / H^4 := by gcongr
  refine (add_le_add (h₁.trans h₂)
    (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  ring

theorem fourth_bound {B D ζ : ℝ} (hD : 0 ≤ D) (hζ : 0 < ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : Level, 0 < M → ∀ᶠ T : ℕ in atTop,
      ∀ (R : ℕ), T ≤ R → ∀ (A F E : Finset (Ideal O)),
        (∀ P ∈ A, Prime P) → (∀ P ∈ A, ¬P ∣ modulus M) → (∀ P ∈ F, Prime P) →
        fullCover T A F E → (∑ P ∈ E, 1 / (P.absNorm:ℝ)) ≤ B →
        ∀ (U : Finset Quad) (δ : ℝ) (x r : O) (f : Quad → ℝ),
          (idx M:ℝ) * log T ≤ U.card → (∀ u ∈ U, ‖u‖ ≤ (T:ℝ)) →
          (∀ u ∈ U, ofQuad u - r ∈ modulus M) →
          0 ≤ δ → δ * (log T)^(ζ/2) ≤ 1 → FibreBound U A D ζ δ T →
          (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
          (∀ y, f y ≠ 0 → ofQuad y - x ∈ modulus M ∧ good y ∧ T < nval y) →
          (∑ y ∈ box4 R, (𝔼 u ∈ U, f (y-u))^4) ≤
            C * boxVolume R M / (primeDensity F * log T)^4 := by
  obtain ⟨θ,hθ,hθ',hr⟩ := quad_range
  obtain ⟨C,hC,hc⟩ := quad_density hθ hθ' B
  obtain ⟨J,hJ,hj⟩ := collision_cost_mean hD hζ
  refine ⟨32^4 + 2 + 4 * C^4 * J,by positivity,?_⟩
  intro M hm
  filter_upwards [hr,hc,hj,quad_error_small hm,eventually_gt_atTop 1] with T h1 h2 h3 h4 hT
  intro R hR A F E hp ho hF hcov hE U δ x r f hu hn hv hd hδ hf hb hs
  let S := quadPrimes θ T A
  have hsub := quadPrimes_sub θ T A
  have hP (P) (hP : P ∈ S) := hp P (hsub hP)
  have h8 (P) (hP : P ∈ S) := (mem_filter.mp hP).2.1
  have hcut (P) (hP : P ∈ S) := (mem_filter.mp hP).2.2
  have hl (P) (hP : P ∈ S) : P.absNorm ≤ T :=
    Nat.cast_le.mp ((hcut P hP).trans (norm_cut_le hT.le hθ'))
  have hL := log_pos (show (1:ℝ) < T by exact_mod_cast hT)
  have hU : 0 < U.card := Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr (idx_pos hm)) hL).trans_le hu)
  let _ : Nonempty U := Finset.Nonempty.coe_sort (card_pos.mp hU)
  have hS := h2 A F E hp hF hcov hE
  have hG (L : Finset (Ideal O)) (he : L ⊆ S) := h1.2 L
    (fun P hq => hP P (he hq)) (fun P hq => h8 P (he hq))
    (fun P hq => hcut P (he hq))
  have hErr (L : Finset (Ideal O)) (he : L ⊆ S) :=
    h4 R hR L (fun P hq => hP P (he hq))
  have bound (q : Draw U) := allFour_upper hm hP (fun P hq => ho P (hsub hq)) h8 hl h1.1.le
    hG hErr x r f (shifts q) hs (fun i => hv _ (q i).property)
  have hmean := expect_le_expect (s:=univ) (fun q _ => bound q)
  rw [expect_add_distrib,← mul_expect,expect_const univ_nonempty] at hmean
  have hcost := h3 S U δ hP h8 hU hn hd hδ
    (fun P hq => hf P (hsub hq))
  have hm' : (1:ℝ) ≤ idx M := by exact_mod_cast idx_pos hm
  have hρ := primeDensity_pos hF
  have hv' := (boxVolume_pos hm R).le
  have hw := hmean.trans (add_le_add
    (mul_le_mul_of_nonneg_left hcost (by positivity)) le_rfl)
  refine (fourth_box_count R U f hb).trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2))).trans ?_)
  exact fourth_price (by positivity) hm' (mul_pos hρ hL)
    (mul_le_of_le_one_left hL.le (primeDensity_le_one hF)) hu (primeDensity_pos hP).le hS hJ.le

theorem fourth_unrestricted {B D ζ : ℝ} (hD : 0 ≤ D) (hζ : 0 < ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (R : ℕ), T ≤ R → ∀ (A E : Finset (Ideal O)), (∀ P ∈ A, Prime P) →
        (∀ P : Ideal O, P.absNorm.Prime → P.absNorm ≤ T → P ∈ A ∨ P ∈ E) →
        (∑ P ∈ E, 1 / (P.absNorm:ℝ)) ≤ B →
        ∀ (U : Finset Quad) (δ : ℝ) (f : Quad → ℝ),
          log T ≤ U.card → (∀ u ∈ U, ‖u‖ ≤ (T:ℝ)) →
          0 ≤ δ → δ * (log T)^(ζ/2) ≤ 1 → FibreBound U A D ζ δ T →
          (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
          (∀ y, f y ≠ 0 → good y ∧ T < nval y) →
          (∑ y ∈ box4 R, (𝔼 u ∈ U, f (y-u))^4) ≤
            C * (2*(R:ℝ)+1)^4 / (log T)^4 := by
  obtain ⟨C,hC,h⟩ := fourth_bound (B:=B) hD hζ
  refine ⟨C,hC,?_⟩
  filter_upwards [h 1 Supply.one_pos] with T hT
  intro R hr A E hp hcov hE U δ f hu hn hd hδ hf hb hs
  have he : modulus 1 = ⊤ := by simp [modulus]
  have ho (P) (hP : P ∈ A) : ¬P ∣ modulus 1 := by
    rw [he,← Ideal.one_eq_top]
    exact (hp P hP).not_dvd_one
  have hc : fullCover T A ∅ E := by
    intro P hP hl
    simpa using hcov P hP hl
  have hx := hT R hr A ∅ E hp ho (by simp) hc hE U δ 0 0 f
    (by simpa using hu) hn (by simp [he]) hd hδ hf hb
    (fun y hy => ⟨by simp [he],hs y hy⟩)
  simpa [boxVolume,primeDensity] using hx

end Quartic5.Sieve

end
end

section

/-!
The primes used by the analytic estimates. The same cutoff applies to
the residue averages and to all levels of the Selberg weights.
-/

open Finset NumberField CMGold Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field Quartic5.Supply Quartic5.Orders

def goodAt (R : ℕ) (ζ : ℝ) (P : Ideal O) : Prop :=
  P.absNorm.Prime ∧ P ∉ primesAbove (mainModulus R) ∧
    (P.absNorm:ℝ)^ζ ≤ poweredOrder (exponent R) P

def sharpPrimes (R : ℕ) (ζ : ℝ) (D : ℕ) : Finset (Ideal O) :=
  (idealBall K D).filter (goodAt R ζ)

def roughPrimes (R : ℕ) (ζ : ℝ) (Y D : ℕ) : Finset (Ideal O) :=
  sharpPrimes R ζ D \ sharpPrimes R ζ Y

def orderLoss (R : ℕ) (ζ B : ℝ) : Prop :=
  ∀ A : Finset (Ideal O), (∀ P ∈ A, P.absNorm.Prime ∧
    P ∉ primesAbove (mainModulus R) ∧ (poweredOrder (exponent R) P:ℝ) < (P.absNorm:ℝ)^ζ) →
    (∑ P ∈ A, 1 / (P.absNorm:ℝ)) ≤ B

lemma goodAt.prime {R : ℕ} {ζ : ℝ} {P : Ideal O} (hp : goodAt R ζ P) :
    Prime P := Seven.prime_of_prime_norm K hp.1

lemma goodAt.outside {R : ℕ} {ζ : ℝ} {P : Ideal O} (hp : goodAt R ζ P) :
    ¬P ∣ modulus (mainModulus R) := by
  intro h
  apply hp.2.1
  exact (mem_idealPrimeFactors (modulus_ne (mainModulus_pos R))).mpr
    ⟨Ideal.isPrime_of_prime hp.prime,Ideal.dvd_iff_le.mp h⟩

lemma goodAt.large {R : ℕ} {ζ : ℝ} {P : Ideal O} (hp : goodAt R ζ P) :
    R + 1 < P.absNorm :=
  lt_of_not_ge fun h => hp.2.1 (small_mem_primesAbove_mainModulus
    (Ideal.isPrime_of_prime hp.prime) hp.prime.ne_zero h)

lemma goodAt.fixed_avoid {z : Quad} (hz : z ≠ 0) :
    ∀ᶠ R : ℕ in atTop, ∀ (ζ : ℝ) (P : Ideal O), goodAt R ζ P → ofQuad z ∉ P := by
  have hz' : ofQuad z ≠ 0 := fun h => hz (ofQuad_inj (h.trans (map_zero ofQuad).symm))
  filter_upwards [eventually_ge_atTop (nval z)] with R hR
  intro ζ P hp h
  apply hp.2.1
  refine fixed_prime_divisor_mem_mainModulus hz' ?_ ((mem_primeDivisors hz').mpr
    ⟨Ideal.isPrime_of_prime hp.prime,h⟩)
  rw [norm_eq]
  exact hR.trans (Nat.le_succ R)

lemma mem_sharpPrimes {R D : ℕ} {ζ : ℝ} {P : Ideal O} :
    P ∈ sharpPrimes R ζ D ↔ goodAt R ζ P ∧ P.absNorm ≤ D := by
  simp only [sharpPrimes,mem_filter,mem_idealBall]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.prime.ne_zero,h.2⟩,h.1⟩⟩

lemma mem_roughPrimes {R Y D : ℕ} {ζ : ℝ} {P : Ideal O} :
    P ∈ roughPrimes R ζ Y D ↔ goodAt R ζ P ∧ Y < P.absNorm ∧ P.absNorm ≤ D := by
  rw [roughPrimes,Finset.mem_sdiff,mem_sharpPrimes,mem_sharpPrimes,← not_le]
  tauto

def excluded (R : ℕ) (ζ : ℝ) (D : ℕ) :=
  (idealBall K D).filter fun P => Prime P ∧
    P ∉ primesAbove (mainModulus R) ∧ ¬goodAt R ζ P

lemma excluded_mem {R D : ℕ} {ζ : ℝ} {P : Ideal O} (h : P ∈ excluded R ζ D) :
    Prime P ∧ P ∉ primesAbove (mainModulus R) ∧ ¬goodAt R ζ P := (mem_filter.mp h).2

lemma excluded_low {R D : ℕ} {ζ B : ℝ} (h : orderLoss R ζ B) :
    (∑ P ∈ (excluded R ζ D).filter (fun P => P.absNorm.Prime), 1 / (P.absNorm:ℝ)) ≤ B := by
  apply h
  intro P hP
  obtain ⟨hP,hp⟩ := mem_filter.mp hP
  obtain ⟨_,ho,hg⟩ := excluded_mem hP
  exact ⟨hp,ho,lt_of_not_ge fun he => hg ⟨hp,ho,he⟩⟩

lemma excluded_small {β : ℝ} (hb : 0 < β) :
    ∀ᶠ R : ℕ in atTop, ∀ ζ : ℝ, orderLoss R ζ (β/2) → ∀ D : ℕ,
      (∑ P ∈ excluded R ζ D, 1 / (P.absNorm:ℝ)) ≤ β := by
  filter_upwards [higher_degree_tail (half_pos hb)] with R hR
  intro ζ h D
  rw [← sum_filter_add_sum_filter_not (excluded R ζ D) (fun P => P.absNorm.Prime)]
  refine (add_le_add (excluded_low h) (hR _ ?_)).trans_eq (add_halves β)
  intro P hP
  obtain ⟨hP,hn⟩ := mem_filter.mp hP
  obtain ⟨hp,ho,_⟩ := excluded_mem hP
  exact ⟨hp,hn,lt_of_not_ge fun hle => ho (small_mem_primesAbove_mainModulus
    (Ideal.isPrime_of_prime hp) hp.ne_zero (hle.trans (Nat.le_succ R)))⟩

lemma actual_cover (R : ℕ) (ζ : ℝ) (T : ℕ) :
    fullCover T (sharpPrimes R ζ T) (primesAbove (mainModulus R))
      ((excluded R ζ T).filter fun P => P.absNorm.Prime) := by
  intro P hp hT
  by_cases h : goodAt R ζ P
  · exact Or.inl (mem_sharpPrimes.mpr ⟨h,hT⟩)
  refine Or.inr (or_iff_not_imp_left.mpr (fun ho => ?_))
  have hP := Seven.prime_of_prime_norm K hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_idealBall.mpr ⟨hP.ne_zero,hT⟩,hP,ho,h⟩,hp⟩

lemma actual_density {M : Level} (hm : 0 < M) : primeDensity (primesAbove M) = proportion M :=
  (Covers.phi_product hm).symm

lemma rough_cover {R Y D N : ℕ} {ζ : ℝ} (hD : D ≤ N)
    {P : Ideal O} (hp : Prime P) (hn : P.absNorm ≤ D) :
    P ∈ roughPrimes R ζ Y N ∨ P ∈ primesAbove (mainModulus R) ∨
      P ∈ sharpPrimes R ζ Y ∨ P ∈ excluded R ζ D := by
  by_cases h : goodAt R ζ P
  · rcases le_or_gt P.absNorm Y with hs|hs
    · exact Or.inr (Or.inr (Or.inl (mem_sharpPrimes.mpr ⟨h,hs⟩)))
    exact Or.inl (mem_roughPrimes.mpr ⟨h,hs,hn.trans hD⟩)
  by_cases hM : P ∈ primesAbove (mainModulus R)
  · exact Or.inr (Or.inl hM)
  exact Or.inr (Or.inr (Or.inr (mem_filter.mpr
    ⟨mem_idealBall.mpr ⟨hp.ne_zero,hn⟩,hp,hM,h⟩)))

def selLevel (a : ℝ) (T : ℕ) := ⌊exp (a * (4 * log T) / 2)⌋₊

lemma selLevel_bound {a : ℝ} (ha : a ≤ 1) {T : ℕ} (hT : 1 ≤ T) :
    selLevel a T ≤ T^2 := by
  have ht : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hl := log_nonneg ht
  have hh : exp (a * (4 * log T) / 2) ≤ (T:ℝ)^2 := by
    rw [← le_log_iff_exp_le (by positivity),log_pow]
    push_cast
    nlinarith
  exact Nat.floor_le_of_le (by simpa using hh)

theorem sharp_diagonal {ε : ℝ} (he : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ R : ℕ in atTop, ∀ ζ : ℝ, orderLoss R ζ β →
      ∀ a : ℝ, 0 < a → ∀ᶠ T : ℕ in atTop, ∀ Y N : ℕ, selLevel a T ≤ N →
        a * selCov (roughPrimes R ζ Y N) (selLevel a T) (selLevel a T) *
          primeDensity (sharpPrimes R ζ Y) ≤ (2+ε) * rate (mainModulus R) T := by
  obtain ⟨β,hβ,h⟩ := selCov_sharp he
  refine ⟨β/2,half_pos hβ,?_⟩
  filter_upwards [excluded_small hβ] with R hx
  intro ζ ho a ha
  have ht : Tendsto (fun T : ℕ => 4 * log T) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually (h a ha)] with T hT
  intro Y N hN
  have hm := mainModulus_pos R
  have hb := hT (roughPrimes R ζ Y N) (primesAbove (mainModulus R)) (sharpPrimes R ζ Y)
    (excluded R ζ (selLevel a T))
    (fun P hP => (mem_roughPrimes.mp hP).1.prime) (fun _ => Covers.above_prime hm)
    (fun P hP => (mem_sharpPrimes.mp hP).1.prime) (fun _ hP => (excluded_mem hP).1)
    (fun _ hp hP => rough_cover hN hp hP) (hx ζ ho _)
  rw [actual_density hm] at hb
  refine hb.trans_eq ?_
  unfold rate constant
  ring

end Quartic5.Sieve

end
end

section

/-!
Application to the actual unit packets. The constant in the fourth
moment is independent of the chosen level and residue class.
-/

open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field Quartic5.Supply Quartic5.Orders Quartic5.Fejer

lemma share_rate_cost {M : Level} {T : ℕ} (hm : 0 < M) (ht : 1 < T) (C : ℝ) (J : ℕ) :
    C * boxVolume J M / (primeDensity (primesAbove M) * log T)^4 =
      (C * (4 * dedekindZeta_residue K)^4) * (rate M T)^4 * share M J := by
  have hl := log_pos (show 1 < (T:ℝ) by exact_mod_cast ht)
  have hp := proportion_pos hm
  have hk := dedekindZeta_residue_pos K
  rw [actual_density hm]
  change C * share M J / (proportion M * log T)^4 = _
  unfold rate constant
  field_simp

lemma cell_support {T : ℕ} {M : Level} [DecidableEq (Residue.Ring M)]
    (x : O) (y : Quad)
    (hy : (if y ∈ Cell.part (Residue.res M) (primeBox T) (Ideal.Quotient.mk (modulus M) x)
      then (1:ℝ) else 0) ≠ 0) :
    ofQuad y - x ∈ modulus M ∧ good y ∧ T < nval y := by
  split at hy
  · rename_i h
    obtain ⟨h,hx⟩ := mem_filter.mp h
    obtain ⟨_,hg,hn⟩ := primeBox_mem.mp h
    refine ⟨Ideal.Quotient.eq.mp hx,hg,?_⟩
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) T).trans_lt hn
  contradiction

theorem satellites_fourth {t η ζ : ℝ} (r : Root t) (hη : regular η)
    {z : Quad} (hz : z ≠ 0) (hζ : 0 < ζ) (hζ' : ζ < 4) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, orderLoss R ζ B →
      ∀ᶠ T : ℕ in atTop, ∀ [DecidableEq (Residue.Ring (mainModulus R))]
        (J : ℕ), T ≤ J → ∀ (a : Label (exponent R)) (x : Residue.Ring (mainModulus R)),
        (∑ y ∈ box4 J, (𝔼 u ∈ satellites t η T (exponent R) a z,
          if y-u ∈ Cell.part (Residue.res (mainModulus R)) (primeBox T) x
          then (1:ℝ) else 0)^4) ≤
            C * (rate (mainModulus R) T)^4 * share (mainModulus R) J := by
  obtain ⟨D,hD,hf⟩ := r.satellites_uniform hη
  obtain ⟨C,hC,h⟩ := fourth_bound (B:=B) hD.le (half_pos hζ)
  have hk := dedekindZeta_residue_pos K
  refine ⟨C * (4 * dedekindZeta_residue K)^4,by positivity,?_⟩
  filter_upwards [goodAt.fixed_avoid hz] with R hz'
  intro hbud
  have hm := mainModulus_pos R
  let _ : NeZero (exponent R) := ⟨(exponent_pos R).ne'⟩
  filter_upwards [hf (exponent R) (exponent_even R) ζ hζ' z hz (idx (mainModulus R)),
    h _ hm,eventually_gt_atTop 1] with T hT hb ht
  intro _ J hJ a x
  obtain ⟨δ,hd,hδ,hu⟩ := hT
  obtain ⟨hmany,hshort,hbound⟩ := hu a
  obtain ⟨w,hw⟩ := satellites_class t η T _ (exponent_even R) a z _
    ((poweredOrder_eq_one_iff _ _).mp (poweredOrder_mainModulus R))
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  let f (y : Quad) : ℝ := if y ∈ Cell.part (Residue.res (mainModulus R)) (primeBox T)
      (Ideal.Quotient.mk (modulus (mainModulus R)) x) then 1 else 0
  rw [← share_rate_cost hm ht]
  refine hb J hJ (sharpPrimes R ζ T) _ _
    (fun P hP => (mem_sharpPrimes.mp hP).1.prime) (fun P hP => (mem_sharpPrimes.mp hP).1.outside)
    (fun _ => Covers.above_prime hm) (actual_cover R ζ T) (excluded_low hbud)
    _ δ x w f hmany hshort (fun u hu => Ideal.Quotient.eq.mp (hw u hu)) hd hδ ?_
    (fun y => by unfold f; split <;> norm_num) (cell_support x)
  intro P hP _ _
  have hp := (mem_sharpPrimes.mp hP).1
  exact hbound P (Ideal.isPrime_of_prime hp.prime) hp.prime.ne_zero
    (hz' ζ P hp) hp.2.2

end Quartic5.Sieve

end
end

section

/-!
The normalized sifting function and its centered local factors.
-/
open Finset NumberField
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve

variable {P Q : Finset (Ideal O)} {p : Ideal O}

def sigma (P : Finset (Ideal O)) (y : O) : ℝ :=
  if ∀ p ∈ P, y ∉ p then (primeDensity P)⁻¹ else 0

lemma sigma_eq (P : Finset (Ideal O)) (y : O) :
    sigma P y = (if ∀ p ∈ P, y ∉ p then 1 else 0) / primeDensity P := by
  simp only [sigma,ite_div,one_div,zero_div]

lemma sigma_empty (y : O) : sigma ∅ y = 1 := by simp [sigma,primeDensity]

lemma sigma_nonneg (hp : ∀ p ∈ P, Prime p) (y : O) : 0 ≤ sigma P y := by
  unfold sigma
  split
  · exact (inv_pos.mpr (primeDensity_pos hp)).le
  exact le_rfl

lemma sigma_union (hd : Disjoint P Q) (y : O) :
    sigma (P ∪ Q) y = sigma P y * sigma Q y := by
  simp only [sigma,mem_union,or_imp,forall_and,primeDensity,prod_union hd,mul_inv]
  split_ifs <;> first | rfl | tauto | simp

lemma density_inv_cost (hp : ∀ p ∈ P, Prime p) :
    (primeDensity P)⁻¹ = ∏ p ∈ P, (1 + selCost p) := by
  rw [primeDensity,← prod_inv_distrib]
  refine prod_congr rfl fun p h => ?_
  have h₁ := Sieve.norm_pos (hp p h)
  have h₂ := sub_pos.mpr (Sieve.norm_one (hp p h))
  rw [selCost,one_sub_div h₁.ne',inv_div]
  field_simp
  ring

lemma sigma_le (hp : ∀ p ∈ P, Prime p) (y : O) :
    sigma P y ≤ ∏ p ∈ P, (1 + 2/(p.absNorm:ℝ)) := by
  rw [sigma,density_inv_cost hp]
  split
  · refine prod_le_prod₀ (fun p h => add_nonneg zero_le_one (selCost_pos (hp p h)).le)
      (fun p h => add_le_add_right (cost_le_twice (hp p h)) _)
  exact prod_nonneg (fun _ _ => by positivity)

def atom (y : O) (p : Ideal O) : ℝ :=
  -selCost p * ((if y ∈ p then (p.absNorm:ℝ) else 0) - 1)

lemma atom_hit (hp : Prime p) {y : O} (h : y ∈ p) : atom y p = -1 := by
  rw [atom,ite_eq_left h,selCost,neg_mul,one_div,inv_mul_cancel₀
    (sub_pos.mpr (Sieve.norm_one hp)).ne']

lemma atom_miss {y : O} (h : y ∉ p) : atom y p = selCost p := by
  simp [atom,h]

lemma sigma_prod (hp : ∀ p ∈ P, Prime p) (y : O) :
    sigma P y = ∏ p ∈ P, (1 + atom y p) := by
  rw [sigma,density_inv_cost hp]
  split
  · rename_i h
    exact prod_congr rfl fun p h' => by rw [atom_miss (h p h')]
  rename_i h
  push Not at h
  obtain ⟨p,hp',hy⟩ := h
  exact (prod_eq_zero hp' (by rw [atom_hit (hp p hp') hy, add_neg_cancel])).symm

end Quartic5.Desieve

end
end
