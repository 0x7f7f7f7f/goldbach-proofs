import Mathlib
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1Frobenius
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1bCauchy
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1cEigen
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1dEq65
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1eChain
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P2Simplex
noncomputable section

open Equiv TothP1 TothP1B TothP1C TothP2
open scoped Classical BigOperators

namespace TothP1D

/-! ### Part 5: Combining §17.2 bound with `p2_simplex` Riemann sum limsup -/

/-- Two shapes with the same Frobenius sets `U_set` and `V_set` are equal. -/
lemma shape_eq_of_UV_eq {n : ℕ} {a b : Shape n n}
    (hU : U_set a = U_set b) (hV : V_set a = V_set b) : a = b := by
  have hS_eq : S_set a = S_set b := by
    ext z
    by_cases hzn : n ≤ z
    · have ha : z ∈ S_set a ↔ z ∈ U_set a := by simp [U_set, hzn]
      have hb : z ∈ S_set b ↔ z ∈ U_set b := by simp [U_set, hzn]
      rw [ha, hb, hU]
    · have hlt : z < n := by omega
      have ha : z ∈ S_set a ↔ z ∉ V_set a := by simp [V_set, Finset.mem_range.mpr hlt]
      have hb : z ∈ S_set b ↔ z ∉ V_set b := by simp [V_set, Finset.mem_range.mpr hlt]
      rw [ha, hb, hV]
  have hrev1 : StrictMono (mExp a ∘ Fin.rev) := fun i j hij => mExp_strictAnti a (Fin.rev_lt_rev.mpr hij)
  have hrev2 : StrictMono (mExp b ∘ Fin.rev) := fun i j hij => mExp_strictAnti b (Fin.rev_lt_rev.mpr hij)
  have himg1 : Finset.univ.image (mExp a ∘ Fin.rev) = S_set a := by
    ext z; simp only [S_set, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, h⟩ => ⟨i.rev, h⟩, fun ⟨i, h⟩ => ⟨i.rev, by simpa using h⟩⟩
  have himg2 : Finset.univ.image (mExp b ∘ Fin.rev) = S_set a := by
    rw [hS_eq]
    ext z; simp only [S_set, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, h⟩ => ⟨i.rev, h⟩, fun ⟨i, h⟩ => ⟨i.rev, by simpa using h⟩⟩
  have he1 := Finset.orderEmbOfFin_unique (card_S_set a)
    (fun i => by rw [← himg1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) hrev1
  have he2 := Finset.orderEmbOfFin_unique (card_S_set a)
    (fun i => by rw [← himg2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) hrev2
  apply mExp_eq_iff.mp
  funext i
  have := congrFun (he1.trans he2.symm) i.rev
  simpa using this

/-- The number of shapes `a : Shape n n` with `(U_set a).card = r` (`r ≥ 1`) is at most `(n + 1)^(2r - 1)`. -/
lemma card_shapes_with_U_card_le {n r : ℕ} (hr : 1 ≤ r) :
    ((Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r)).card ≤
      (n + 1) ^ (2 * r - 1) := by
  let S := (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r)
  let enc : { a : Shape n n // a ∈ S } → (Fin (2 * r - 1) → Fin (n + 1)) := fun a i =>
    have hUr : (U_set a.1).card = r := (Finset.mem_filter.mp a.2).2
    have hVr : (V_set a.1).card = r := (card_V_set_eq_U_set a.1).trans hUr
    let embU : Fin r ↪o ℕ := (U_set a.1).orderEmbOfFin hUr
    let embV : Fin r ↪o ℕ := (V_set a.1).orderEmbOfFin hVr
    if hi : i.1 < r - 1 then
      ⟨embU ⟨i.1, by omega⟩ - n, by
        have hmem : embU ⟨i.1, by omega⟩ ∈ U_set a.1 := Finset.orderEmbOfFin_mem (U_set a.1) hUr _
        have hle := Finset.single_le_sum (f := fun x => x - n) (fun _ _ => Nat.zero_le _) hmem
        have hfrob := sum_frobenius_nat a.1
        omega⟩
    else
      ⟨n - 1 - embV ⟨i.1 - (r - 1), by omega⟩, by
        have hmem : embV ⟨i.1 - (r - 1), by omega⟩ ∈ V_set a.1 := Finset.orderEmbOfFin_mem (V_set a.1) hVr _
        have hlt : embV ⟨i.1 - (r - 1), by omega⟩ < n := Finset.mem_range.mp (Finset.mem_sdiff.mp hmem).1
        omega⟩
  have henc_inj : Function.Injective enc := by
    intro a b hab
    apply Subtype.ext
    have hUa : (U_set a.1).card = r := (Finset.mem_filter.mp a.2).2
    have hUb : (U_set b.1).card = r := (Finset.mem_filter.mp b.2).2
    have hVa : (V_set a.1).card = r := (card_V_set_eq_U_set a.1).trans hUa
    have hVb : (V_set b.1).card = r := (card_V_set_eq_U_set b.1).trans hUb
    let embUa := (U_set a.1).orderEmbOfFin hUa
    let embUb := (U_set b.1).orderEmbOfFin hUb
    let embVa := (V_set a.1).orderEmbOfFin hVa
    let embVb := (V_set b.1).orderEmbOfFin hVb
    have hV_emb : ∀ j : Fin r, embVa j = embVb j := by
      intro j
      have hidx : r - 1 + j.1 < 2 * r - 1 := by omega
      have h1 := congrArg Fin.val (congrFun hab ⟨r - 1 + j.1, hidx⟩)
      dsimp only [enc] at h1
      have hnot : ¬ (r - 1 + j.1 < r - 1) := by omega
      rw [dite_eq_right hnot, dite_eq_right hnot] at h1
      have hfin : (⟨r - 1 + j.1 - (r - 1), by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
      change n - 1 - embVa ⟨r - 1 + j.1 - (r - 1), by omega⟩ =
        n - 1 - embVb ⟨r - 1 + j.1 - (r - 1), by omega⟩ at h1
      rw [hfin] at h1
      have hma : embVa j ∈ V_set a.1 := Finset.orderEmbOfFin_mem (V_set a.1) hVa j
      have hmb : embVb j ∈ V_set b.1 := Finset.orderEmbOfFin_mem (V_set b.1) hVb j
      have hlta : embVa j < n := Finset.mem_range.mp (Finset.mem_sdiff.mp hma).1
      have hltb : embVb j < n := Finset.mem_range.mp (Finset.mem_sdiff.mp hmb).1
      omega
    have hV_eq : V_set a.1 = V_set b.1 := by
      ext y
      rw [← Finset.mem_coe, ← Finset.mem_coe,
        ← Finset.range_orderEmbOfFin (V_set a.1) hVa, ← Finset.range_orderEmbOfFin (V_set b.1) hVb]
      simp only [Set.mem_range]
      exact ⟨fun ⟨j, hj⟩ => ⟨j, (hV_emb j).symm.trans hj⟩, fun ⟨j, hj⟩ => ⟨j, (hV_emb j).trans hj⟩⟩
    have hU_init : ∀ i : Fin r, i.1 < r - 1 → embUa i = embUb i := by
      intro i hi
      have h1 := congrArg Fin.val (congrFun hab ⟨i.1, by omega⟩)
      dsimp only [enc] at h1
      rw [dite_eq_left hi, dite_eq_left hi] at h1
      have hma : embUa i ∈ U_set a.1 := Finset.orderEmbOfFin_mem (U_set a.1) hUa i
      have hmb : embUb i ∈ U_set b.1 := Finset.orderEmbOfFin_mem (U_set b.1) hUb i
      have hgea : n ≤ embUa i := (Finset.mem_filter.mp hma).2
      have hgeb : n ≤ embUb i := (Finset.mem_filter.mp hmb).2
      change embUa i - n = embUb i - n at h1
      omega
    have hU_sum_eq : ∑ i : Fin r, (embUa i - n) = ∑ i : Fin r, (embUb i - n) := by
      have ha_s : ∑ x ∈ U_set a.1, (x - n) = ∑ i : Fin r, (embUa i - n) := by
        have hrg : Finset.univ.image embUa = U_set a.1 := by
          ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (U_set a.1) hUa]; rfl
        rw [← hrg, Finset.sum_image (fun _ _ _ _ h => embUa.injective h)]
      have hb_s : ∑ x ∈ U_set b.1, (x - n) = ∑ i : Fin r, (embUb i - n) := by
        have hrg : Finset.univ.image embUb = U_set b.1 := by
          ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (U_set b.1) hUb]; rfl
        rw [← hrg, Finset.sum_image (fun _ _ _ _ h => embUb.injective h)]
      have hfa := sum_frobenius_nat a.1
      have hfb := sum_frobenius_nat b.1
      rw [ha_s, hUa, hV_eq] at hfa
      rw [hb_s, hUb] at hfb
      omega
    let ilast : Fin r := ⟨r - 1, by omega⟩
    have hU_last : embUa ilast = embUb ilast := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ilast),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ ilast)] at hU_sum_eq
      have hrest : ∑ i ∈ Finset.univ.erase ilast, (embUa i - n) =
          ∑ i ∈ Finset.univ.erase ilast, (embUb i - n) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ ilast := (Finset.mem_erase.mp hi).1
        have hlt : i.1 < r - 1 := by
          have : i.1 ≠ r - 1 := fun h => hne (Fin.ext h)
          omega
        rw [hU_init i hlt]
      have hma : embUa ilast ∈ U_set a.1 := Finset.orderEmbOfFin_mem (U_set a.1) hUa ilast
      have hmb : embUb ilast ∈ U_set b.1 := Finset.orderEmbOfFin_mem (U_set b.1) hUb ilast
      have hgea : n ≤ embUa ilast := (Finset.mem_filter.mp hma).2
      have hgeb : n ≤ embUb ilast := (Finset.mem_filter.mp hmb).2
      omega
    have hU_emb : ∀ i : Fin r, embUa i = embUb i := fun i => by
      by_cases hi : i.1 < r - 1
      · exact hU_init i hi
      · have hval : i.1 = r - 1 := by omega
        have : i = ilast := Fin.ext hval
        rw [this]; exact hU_last
    have hU_eq : U_set a.1 = U_set b.1 := by
      ext z
      rw [← Finset.mem_coe, ← Finset.mem_coe,
        ← Finset.range_orderEmbOfFin (U_set a.1) hUa, ← Finset.range_orderEmbOfFin (U_set b.1) hUb]
      simp only [Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, (hU_emb i).symm.trans hi⟩, fun ⟨i, hi⟩ => ⟨i, (hU_emb i).trans hi⟩⟩
    exact shape_eq_of_UV_eq hU_eq hV_eq
  have hle := Fintype.card_le_of_injective enc henc_inj
  simpa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hle

/-- Every lattice point in `simpLattice r n` (for `2 ≤ r` and `r ≤ n`) has `latEv r n p ∈ [0, 2]`. -/
lemma latEv_mem_Icc {r n : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) {p : Fin (2 * r - 2) → ℕ}
    (hp : p ∈ simpLattice r n) : latEv r n p ∈ Set.Icc (0 : ℝ) 2 := by
  have hp_sum : ∑ i, p i + r ≤ n := (Finset.mem_filter.mp hp).2
  have hn2 : 2 ≤ n := le_trans hr hrn
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith
  let aLast : ℕ := n - r - ∑ i, p i
  let sumA : ℝ := (∑ i : Fin (r - 1), (p ⟨i.1, by omega⟩ : ℝ) * ((p ⟨i.1, by omega⟩ : ℝ) + 1)) +
    (aLast : ℝ) * ((aLast : ℝ) + 1)
  let sumB : ℝ := ∑ j : Fin (r - 1), (p ⟨r - 1 + j.1, by omega⟩ : ℝ) *
    ((p ⟨r - 1 + j.1, by omega⟩ : ℝ) + 1)
  have hA0 : 0 ≤ sumA := add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have hB0 : 0 ≤ sumB := Finset.sum_nonneg fun _ _ => by positivity
  let linA : ℝ := (∑ i : Fin (r - 1), (p ⟨i.1, by omega⟩ : ℝ)) + (aLast : ℝ)
  let linB : ℝ := ∑ j : Fin (r - 1), (p ⟨r - 1 + j.1, by omega⟩ : ℝ)
  have hlinA0 : 0 ≤ linA := add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have hlinB0 : 0 ≤ linB := Finset.sum_nonneg fun _ _ => by positivity
  have hsum_split : ∑ i : Fin (2 * r - 2), (p i : ℝ) =
      (∑ i : Fin (r - 1), (p ⟨i.1, by omega⟩ : ℝ)) +
      (∑ j : Fin (r - 1), (p ⟨r - 1 + j.1, by omega⟩ : ℝ)) := by
    have h2r : 2 * r - 2 = (r - 1) + (r - 1) := by omega
    have h := Equiv.sum_comp (finCongr h2r).symm (fun i => (p i : ℝ))
    rw [← h, Fin.sum_univ_add]; congr 1
  have hlin_sum : linA + linB = (n : ℝ) - (r : ℝ) := by
    have haLast_cast : (aLast : ℝ) = (n : ℝ) - (r : ℝ) - ∑ i, (p i : ℝ) := by
      dsimp [aLast]
      rw [Nat.cast_sub (by omega : ∑ i, p i ≤ n - r), Nat.cast_sub hrn, Nat.cast_sum]
    dsimp [linA, linB]; linarith [hsum_split, haLast_cast]
  have hsum_sq_le : ∀ (m : ℕ) (f : Fin m → ℝ), (∀ i, 0 ≤ f i) →
      ∑ i : Fin m, f i * (f i + 1) ≤ (∑ i : Fin m, f i) * ((∑ i : Fin m, f i) + 1) := by
    intro m f hf
    have hsq : ∑ i : Fin m, (f i) ^ 2 ≤ (∑ i : Fin m, f i) ^ 2 := by
      calc ∑ i : Fin m, (f i) ^ 2
          ≤ ∑ i : Fin m, f i * (∑ j : Fin m, f j) :=
            Finset.sum_le_sum fun i _ => by
              rw [sq]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)) (hf i)
        _ = (∑ i : Fin m, f i) ^ 2 := by rw [← Finset.sum_mul, sq]
    have hrew : ∑ i : Fin m, f i * (f i + 1) = (∑ i : Fin m, (f i) ^ 2) + ∑ i : Fin m, f i := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]; nlinarith
  have hsumA_le : sumA ≤ linA * (linA + 1) := by
    have h1 := hsum_sq_le (r - 1) (fun i : Fin (r - 1) => (p ⟨i.1, by omega⟩ : ℝ))
      (fun i => Nat.cast_nonneg (p ⟨i.1, by omega⟩))
    have h2 : 0 ≤ ∑ i : Fin (r - 1), (p ⟨i.1, by omega⟩ : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    dsimp [sumA, linA]
    nlinarith [Nat.cast_nonneg (α := ℝ) aLast]
  have hsumB_le : sumB ≤ linB * (linB + 1) := by
    dsimp [sumB, linB]
    exact hsum_sq_le (r - 1) (fun j : Fin (r - 1) => (p ⟨r - 1 + j.1, by omega⟩ : ℝ))
      (fun j => Nat.cast_nonneg (p ⟨r - 1 + j.1, by omega⟩))
  have hnr : (n : ℝ) - (r : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hlinA_le : linA ≤ (n : ℝ) - 2 := by linarith
  have hlinB_le : linB ≤ (n : ℝ) - 2 := by linarith
  have hA_le_den : sumA ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hB_le_den : sumB ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  change 1 - (sumA - sumB) / ((n : ℝ) * ((n : ℝ) - 1)) ∈ Set.Icc (0 : ℝ) 2
  have hdiv_le : (sumA - sumB) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 :=
    (div_le_one hden).mpr (by linarith)
  have hdiv_ge : -1 ≤ (sumA - sumB) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [le_div_iff₀ hden]; linarith
  exact ⟨by linarith, by linarith⟩

private def latOf (n r : ℕ) (a : Shape n n) : Fin (2 * r - 2) → ℕ :=
  if h : (U_set a).card = r ∧ n - 1 ∈ V_set a then
    let embU : Fin r ↪o ℕ := (U_set a).orderEmbOfFin h.1
    have hV'card : ((V_set a).erase (n - 1)).card = r - 1 := by
      rw [Finset.card_erase_of_mem h.2, card_V_set_eq_U_set, h.1]
    let embV' : Fin (r - 1) ↪o ℕ := ((V_set a).erase (n - 1)).orderEmbOfFin hV'card
    fun i =>
      if hi : i.1 < r - 1 then embU ⟨i.1, by omega⟩ - n
      else n - 1 - embV' ⟨i.1 - (r - 1), by omega⟩
  else fun _ => 0

private lemma latOf_props {n r : ℕ} (hr : 2 ≤ r) (a : Shape n n)
    (hcond : (U_set a).card = r ∧ n - 1 ∈ V_set a) :
    latOf n r a ∈ simpLattice r n ∧ 1 - eigVal n a = latEv r n (latOf n r a) := by
  have hV'card : ((V_set a).erase (n - 1)).card = r - 1 := by
    rw [Finset.card_erase_of_mem hcond.2, card_V_set_eq_U_set, hcond.1]
  let embU : Fin r ↪o ℕ := (U_set a).orderEmbOfFin hcond.1
  let embV' : Fin (r - 1) ↪o ℕ := ((V_set a).erase (n - 1)).orderEmbOfFin hV'card
  have hlat_lt : ∀ i : Fin (r - 1), latOf n r a ⟨i.1, by omega⟩ = embU ⟨i.1, by omega⟩ - n := fun i => by
    unfold latOf; rw [dite_eq_left hcond]; dsimp only; rw [dite_eq_left i.2]
  have hlat_ge : ∀ j : Fin (r - 1), latOf n r a ⟨r - 1 + j.1, by omega⟩ = n - 1 - embV' j := fun j => by
    unfold latOf
    rw [dite_eq_left hcond]; dsimp only
    rw [dite_eq_right (show ¬ (r - 1 + j.1 < r - 1) by omega)]
    have hfin : (⟨r - 1 + j.1 - (r - 1), by omega⟩ : Fin (r - 1)) = j := Fin.ext (by dsimp; omega)
    exact congrArg (fun k => n - 1 - embV' k) hfin
  have hU_rg : Finset.univ.image embU = U_set a := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (U_set a) hcond.1]; rfl
  have hV'_rg : Finset.univ.image embV' = (V_set a).erase (n - 1) := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin ((V_set a).erase (n - 1)) hV'card]; rfl
  have hU_sum : ∑ x ∈ U_set a, (x - n) =
      (∑ i : Fin (r - 1), (embU ⟨i.1, by omega⟩ - n)) + (embU ⟨r - 1, by omega⟩ - n) := by
    rw [← hU_rg, Finset.sum_image (fun _ _ _ _ h => embU.injective h)]
    have hr1 : r = (r - 1) + 1 := by omega
    have h := Equiv.sum_comp (finCongr hr1).symm (fun i : Fin r => embU i - n)
    rw [← h, Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hidx : (finCongr hr1).symm i.castSucc = ⟨i.1, by omega⟩ := Fin.ext (by simp)
      rw [hidx]
    · have hidx : (finCongr hr1).symm (Fin.last (r - 1)) = ⟨r - 1, by omega⟩ := Fin.ext (by simp)
      rw [hidx]
  have hV_sum : ∑ y ∈ V_set a, (n - 1 - y) = ∑ j : Fin (r - 1), (n - 1 - embV' j) := by
    rw [← Finset.add_sum_erase _ _ hcond.2, Nat.sub_self, zero_add,
      ← hV'_rg, Finset.sum_image (fun _ _ _ _ h => embV'.injective h)]
  have hsum_lat : ∑ i : Fin (2 * r - 2), latOf n r a i =
      (∑ i : Fin (r - 1), (embU ⟨i.1, by omega⟩ - n)) + ∑ j : Fin (r - 1), (n - 1 - embV' j) := by
    have h2r : 2 * r - 2 = (r - 1) + (r - 1) := by omega
    have h := Equiv.sum_comp (finCongr h2r).symm (latOf n r a)
    rw [← h, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by
        have : (finCongr h2r).symm (Fin.castAdd (r - 1) i) = ⟨i.1, by omega⟩ := Fin.ext (by simp)
        rw [this, hlat_lt i]
    · refine Finset.sum_congr rfl fun j _ => by
        have : (finCongr h2r).symm (Fin.natAdd (r - 1) j) = ⟨r - 1 + j.1, by omega⟩ :=
          Fin.ext (by simp [Fin.natAdd])
        rw [this, hlat_ge j]
  have hfrob := sum_frobenius_nat a
  rw [hU_sum, hV_sum, hcond.1] at hfrob
  have hlat_sum_le : ∑ i : Fin (2 * r - 2), latOf n r a i + r ≤ n := by omega
  have haLast_eq : n - r - ∑ i : Fin (2 * r - 2), latOf n r a i = embU ⟨r - 1, by omega⟩ - n := by omega
  refine ⟨?_, ?_⟩
  · rw [simpLattice, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Finset.mem_range.mpr ?_, hlat_sum_le⟩
    have hsingle : latOf n r a i ≤ ∑ j : Fin (2 * r - 2), latOf n r a j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · unfold eigVal latEv
    rw [eigNum_frobenius, haLast_eq]
    congr 2
    congr 1
    · rw [← hU_rg, Finset.sum_image (fun _ _ _ _ h => embU.injective h)]
      have hr1 : r = (r - 1) + 1 := by omega
      have h := Equiv.sum_comp (finCongr hr1).symm
        (fun i : Fin r => ((embU i - n : ℕ) : ℝ) * (((embU i - n : ℕ) : ℝ) + 1))
      rw [← h, Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hidx : (finCongr hr1).symm i.castSucc = ⟨i.1, by omega⟩ := Fin.ext (by simp)
        rw [hidx, hlat_lt i]
      · have heq : (finCongr hr1).symm (Fin.last (r - 1)) = ⟨r - 1, by omega⟩ := Fin.ext (by simp)
        rw [heq]
    · rw [← Finset.add_sum_erase _ _ hcond.2, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add,
        ← hV'_rg, Finset.sum_image (fun _ _ _ _ h => embV'.injective h)]
      refine Finset.sum_congr rfl fun j _ => by rw [hlat_ge j]

private lemma latOf_inj {n r : ℕ} (hr : 2 ≤ r) {a b : Shape n n}
    (hca : (U_set a).card = r ∧ n - 1 ∈ V_set a)
    (hcb : (U_set b).card = r ∧ n - 1 ∈ V_set b)
    (hab : latOf n r a = latOf n r b) : a = b := by
  have hV'a : ((V_set a).erase (n - 1)).card = r - 1 := by
    rw [Finset.card_erase_of_mem hca.2, card_V_set_eq_U_set, hca.1]
  have hV'b : ((V_set b).erase (n - 1)).card = r - 1 := by
    rw [Finset.card_erase_of_mem hcb.2, card_V_set_eq_U_set, hcb.1]
  let embUa := (U_set a).orderEmbOfFin hca.1
  let embUb := (U_set b).orderEmbOfFin hcb.1
  let embV'a := ((V_set a).erase (n - 1)).orderEmbOfFin hV'a
  let embV'b := ((V_set b).erase (n - 1)).orderEmbOfFin hV'b
  have hV'_eq : ∀ j : Fin (r - 1), embV'a j = embV'b j := by
    intro j
    have h1 := congrFun hab ⟨r - 1 + j.1, by omega⟩
    unfold latOf at h1
    have hnot : ¬ (r - 1 + j.1 < r - 1) := by omega
    rw [dite_eq_left hca, dite_eq_left hcb] at h1
    dsimp only at h1
    rw [dite_eq_right hnot, dite_eq_right hnot] at h1
    have hfin : (⟨r - 1 + j.1 - (r - 1), by omega⟩ : Fin (r - 1)) = j := Fin.ext (by dsimp; omega)
    change n - 1 - embV'a ⟨r - 1 + j.1 - (r - 1), by omega⟩ =
      n - 1 - embV'b ⟨r - 1 + j.1 - (r - 1), by omega⟩ at h1
    rw [hfin] at h1
    have hma : embV'a j ∈ V_set a := Finset.mem_of_mem_erase (Finset.orderEmbOfFin_mem _ hV'a j)
    have hmb : embV'b j ∈ V_set b := Finset.mem_of_mem_erase (Finset.orderEmbOfFin_mem _ hV'b j)
    have hlta : embV'a j < n := Finset.mem_range.mp (Finset.mem_sdiff.mp hma).1
    have hltb : embV'b j < n := Finset.mem_range.mp (Finset.mem_sdiff.mp hmb).1
    omega
  have hV_eq : V_set a = V_set b := by
    ext y
    by_cases hy : y = n - 1
    · subst hy; exact ⟨fun _ => hcb.2, fun _ => hca.2⟩
    · have ha' : y ∈ V_set a ↔ y ∈ (V_set a).erase (n - 1) := by simp [hy]
      have hb' : y ∈ V_set b ↔ y ∈ (V_set b).erase (n - 1) := by simp [hy]
      rw [ha', hb', ← Finset.mem_coe, ← Finset.mem_coe,
        ← Finset.range_orderEmbOfFin _ hV'a, ← Finset.range_orderEmbOfFin _ hV'b]
      simp only [Set.mem_range]
      exact ⟨fun ⟨j, hj⟩ => ⟨j, (hV'_eq j).symm.trans hj⟩, fun ⟨j, hj⟩ => ⟨j, (hV'_eq j).trans hj⟩⟩
  have hU_init : ∀ i : Fin r, i.1 < r - 1 → embUa i = embUb i := by
    intro i hi
    have h1 := congrFun hab ⟨i.1, by omega⟩
    unfold latOf at h1
    rw [dite_eq_left hca, dite_eq_left hcb] at h1
    dsimp only at h1
    rw [dite_eq_left hi, dite_eq_left hi] at h1
    have hfin : (⟨i.1, by omega⟩ : Fin r) = i := Fin.ext rfl
    change embUa ⟨i.1, by omega⟩ - n = embUb ⟨i.1, by omega⟩ - n at h1
    rw [hfin] at h1
    have hma : embUa i ∈ U_set a := Finset.orderEmbOfFin_mem _ hca.1 i
    have hmb : embUb i ∈ U_set b := Finset.orderEmbOfFin_mem _ hcb.1 i
    have hgea : n ≤ embUa i := (Finset.mem_filter.mp hma).2
    have hgeb : n ≤ embUb i := (Finset.mem_filter.mp hmb).2
    omega
  have hU_sum_eq : ∑ i : Fin r, (embUa i - n) = ∑ i : Fin r, (embUb i - n) := by
    have ha_s : ∑ x ∈ U_set a, (x - n) = ∑ i : Fin r, (embUa i - n) := by
      have hrg : Finset.univ.image embUa = U_set a := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ hca.1]; rfl
      rw [← hrg, Finset.sum_image (fun _ _ _ _ h => embUa.injective h)]
    have hb_s : ∑ x ∈ U_set b, (x - n) = ∑ i : Fin r, (embUb i - n) := by
      have hrg : Finset.univ.image embUb = U_set b := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ hcb.1]; rfl
      rw [← hrg, Finset.sum_image (fun _ _ _ _ h => embUb.injective h)]
    have hfa := sum_frobenius_nat a
    have hfb := sum_frobenius_nat b
    rw [ha_s, hca.1, hV_eq] at hfa
    rw [hb_s, hcb.1] at hfb
    omega
  let ilast : Fin r := ⟨r - 1, by omega⟩
  have hU_last : embUa ilast = embUb ilast := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ilast),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ ilast)] at hU_sum_eq
    have hrest : ∑ i ∈ Finset.univ.erase ilast, (embUa i - n) =
        ∑ i ∈ Finset.univ.erase ilast, (embUb i - n) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : i.1 < r - 1 := by
        have : i.1 ≠ r - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h); omega
      rw [hU_init i hlt]
    have hma : embUa ilast ∈ U_set a := Finset.orderEmbOfFin_mem _ hca.1 ilast
    have hmb : embUb ilast ∈ U_set b := Finset.orderEmbOfFin_mem _ hcb.1 ilast
    have hgea : n ≤ embUa ilast := (Finset.mem_filter.mp hma).2
    have hgeb : n ≤ embUb ilast := (Finset.mem_filter.mp hmb).2
    omega
  have hU_eq : U_set a = U_set b := by
    ext z
    rw [← Finset.mem_coe, ← Finset.mem_coe,
      ← Finset.range_orderEmbOfFin _ hca.1, ← Finset.range_orderEmbOfFin _ hcb.1]
    simp only [Set.mem_range]
    have hU_all : ∀ i : Fin r, embUa i = embUb i := fun i => by
      by_cases hi : i.1 < r - 1
      · exact hU_init i hi
      · have hval : i.1 = r - 1 := by omega
        have : i = ilast := Fin.ext hval
        rw [this]; exact hU_last
    exact ⟨fun ⟨i, hi⟩ => ⟨i, (hU_all i).symm.trans hi⟩, fun ⟨i, hi⟩ => ⟨i, (hU_all i).trans hi⟩⟩
  exact shape_eq_of_UV_eq hU_eq hV_eq

/-- For `r ≥ 2`, `n ≥ 2`, map shapes with `(U_set a).card = r` and `n - 1 ∈ V_set a` injectively into
    `simpLattice r n`, preserving `1 - eigVal n a = latEv r n p`. -/
lemma sum_shapes_eps1_le_simpLattice {n r : ℕ} (_hn : 2 ≤ n) (hr : 2 ≤ r)
    (φ : ℝ → ℝ) (hφnn : ∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ φ s) :
    ∑ a ∈ (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r ∧ n - 1 ∈ V_set a),
      φ (1 - eigVal n a) ≤
    ∑ p ∈ simpLattice r n, φ (latEv r n p) := by
  let E := (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r ∧ n - 1 ∈ V_set a)
  change ∑ a ∈ E, φ (1 - eigVal n a) ≤ _
  by_cases hE : E = ∅
  · rw [hE, Finset.sum_empty]
    by_cases hrn : r ≤ n
    · exact Finset.sum_nonneg fun p hp => hφnn _ (latEv_mem_Icc hr hrn hp)
    · have hempty : simpLattice r n = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
        have hle := (Finset.mem_filter.mp hp).2
        omega
      rw [hempty, Finset.sum_empty]
  obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
  have hrn : r ≤ n := by
    have hUr : (U_set a₀).card = r := (Finset.mem_filter.mp ha₀).2.1
    have hVr : (V_set a₀).card = r := (card_V_set_eq_U_set a₀).trans hUr
    have hsub : V_set a₀ ⊆ Finset.range n := Finset.sdiff_subset
    have := Finset.card_le_card hsub
    rw [Finset.card_range, hVr] at this; exact this
  have hlat_inj : Set.InjOn (latOf n r) E := fun a ha b hb hab =>
    latOf_inj hr (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
  let Im := (simpLattice r n).filter (fun p => ∃ a ∈ E, latOf n r a = p)
  have hsum_bij : ∑ a ∈ E, φ (1 - eigVal n a) = ∑ p ∈ Im, φ (latEv r n p) := by
    refine Finset.sum_bij (fun a _ => latOf n r a)
      (fun a ha => Finset.mem_filter.mpr ⟨(latOf_props hr a (Finset.mem_filter.mp ha).2).1, a, ha, rfl⟩)
      (fun a₁ ha₁ a₂ ha₂ h => hlat_inj ha₁ ha₂ h)
      (fun p hp => by
        obtain ⟨_, a, ha, rfl⟩ := Finset.mem_filter.mp hp
        exact ⟨a, ha, rfl⟩)
      (fun a ha => by rw [(latOf_props hr a (Finset.mem_filter.mp ha).2).2])
  rw [hsum_bij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p hp _ => hφnn _ (latEv_mem_Icc hr hrn hp))

/-- §17.2 spectral density domination for a single `distinctCycleSum n k d`. -/
lemma distinctCycleSum_limsup_density (k : ℕ) (d : Fin k → ℕ) (hd : ∀ l, 1 ≤ d l) :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ s, 0 ≤ h s) ∧ MeasureTheory.IntegrableOn h (Set.Icc (0 : ℝ) 2) ∧
      ∀ φ : ℝ → ℝ, Continuous φ → (∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ φ s) →
        ∀ ε > 0, ∃ N : ℕ, ∀ n (hn : N ≤ n) (hn2 : 2 ≤ n),
          ∑ a ∈ (Finset.univ : Finset (Shape n n)).erase (trivShape n (by omega)),
            (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a) ≤
          (∫ s in Set.Icc (0 : ℝ) 2, φ s * h s) + ε := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨fun _ => 0, measurable_const, fun _ => le_rfl, MeasureTheory.integrableOn_zero, ?_⟩
    intro φ _ _ ε hε
    refine ⟨2, fun n hn hn2 => ?_⟩
    have hzero : ∑ a ∈ (Finset.univ : Finset (Shape n n)).erase (trivShape n (by omega)),
        (ipPerm n (distinctCycleSum n 0 d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hne : a ≠ trivShape n (by omega) := (Finset.mem_erase.mp ha).1
      have hfun : distinctCycleSum n 0 d = fun _ => 1 := funext (distinctCycleSum_zero n d)
      rw [hfun, ipPerm_one_schurChar n (by omega) a, ite_eq_right hne]
      ring
    rw [hzero]
    simp only [mul_zero, MeasureTheory.integral_zero, zero_add]
    exact hε.le
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
  -- Choose simplex pushforward densities h_r for r ∈ Icc 2 (k + 1)
  have hdens : ∀ r : ℕ, 2 ≤ r →
      ∃ hr : ℝ → ℝ, Measurable hr ∧ (∀ s, 0 ≤ hr s) ∧ MeasureTheory.IntegrableOn hr (Set.Icc (0 : ℝ) 2) ∧
        ∀ φ : ℝ → ℝ, Continuous φ → (∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ φ s) →
          ∫ x in simpSet r, φ (simpPsi r x) = ∫ s in Set.Icc (0 : ℝ) 2, φ s * hr s :=
    fun r hr => simplex_pushforward_density r hr
  let hrFun : ℕ → ℝ → ℝ := fun r =>
    if hr : 2 ≤ r then (hdens r hr).choose else fun _ => 0
  have hr_meas : ∀ r ∈ Finset.Icc 2 (k + 1), Measurable (hrFun r) := fun r hr => by
    have h2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    dsimp [hrFun]; rw [dite_eq_left h2]; exact (hdens r h2).choose_spec.1
  have hr_nn : ∀ r ∈ Finset.Icc 2 (k + 1), ∀ s, 0 ≤ hrFun r s := fun r hr s => by
    have h2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    dsimp [hrFun]; rw [dite_eq_left h2]; exact (hdens r h2).choose_spec.2.1 s
  have hr_int : ∀ r ∈ Finset.Icc 2 (k + 1), MeasureTheory.IntegrableOn (hrFun r) (Set.Icc (0 : ℝ) 2) := fun r hr => by
    have h2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    dsimp [hrFun]; rw [dite_eq_left h2]; exact (hdens r h2).choose_spec.2.2.1
  have hr_eq : ∀ r ∈ Finset.Icc 2 (k + 1), ∀ φ : ℝ → ℝ, Continuous φ →
      (∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ φ s) →
      ∫ x in simpSet r, φ (simpPsi r x) = ∫ s in Set.Icc (0 : ℝ) 2, φ s * hrFun r s := fun r hr => by
    have h2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    dsimp [hrFun]; rw [dite_eq_left h2]; exact (hdens r h2).choose_spec.2.2.2
  let h : ℝ → ℝ := fun s => (C_chain k) ^ 2 * ∑ r ∈ Finset.Icc 2 (k + 1), hrFun r s
  have hh_meas : Measurable h :=
    measurable_const.mul (Finset.measurable_sum _ fun r hr => hr_meas r hr)
  have hh_nn : ∀ s, 0 ≤ h s := fun s =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun r hr => hr_nn r hr s)
  have hh_int : MeasureTheory.IntegrableOn h (Set.Icc (0 : ℝ) 2) :=
    (MeasureTheory.integrable_finsetSum _ fun r hr => hr_int r hr).const_mul _
  refine ⟨h, hh_meas, hh_nn, hh_int, ?_⟩
  intro φ hφc hφnn ε hε
  -- Bound φ on [0, 2] by Mφ ≥ 0
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2)) hφc.continuousOn
  set Mφ := φ s₀
  have hMφ_nn : 0 ≤ Mφ := hφnn s₀ hs₀
  -- For each r ∈ Icc 2 (k + 1), choose N_r from riemann_sum_simplex_limsup
  have hCpos : 0 < (C_chain k) ^ 2 + 1 := by positivity
  let δ : ℝ := ε / (2 * ((k : ℝ) + 1) * ((C_chain k) ^ 2 + 1))
  have hδ : 0 < δ := by positivity
  have hNr : ∀ r ∈ Finset.Icc 2 (k + 1), ∃ Nr : ℕ, ∀ n ≥ Nr,
      (1 / (n : ℝ) ^ (2 * r - 2)) * ∑ p ∈ simpLattice r n, φ (latEv r n p) ≤
        (∫ s in Set.Icc (0 : ℝ) 2, φ s * hrFun r s) + δ := by
    intro r hr
    obtain ⟨Nr, hNr⟩ := riemann_sum_simplex_limsup r (Finset.mem_Icc.mp hr).1 φ hφc hφnn δ hδ
    exact ⟨Nr, fun n hn => by rw [← hr_eq r hr φ hφc hφnn]; exact hNr n hn⟩
  let Nmax_r : ℕ := (Finset.Icc 2 (k + 1)).sup fun r => if hr : r ∈ Finset.Icc 2 (k + 1) then (hNr r hr).choose else 0
  -- Choose N_eps0 large enough so the eps=0 contribution is ≤ ε / 2
  let K_eps0 : ℝ := ((k : ℝ) + 1) * (Mφ * (C_chain k) ^ 2 * (2 : ℝ) ^ (2 * k + 1))
  have hK_eps0_nn : 0 ≤ K_eps0 := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * K_eps0 / ε)
  refine ⟨max 2 (max Nmax_r N0), fun n hn hn2 => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let E_all := (Finset.univ : Finset (Shape n n)).erase (trivShape n (by omega))
  -- Filter to shapes with nonzero coefficient (hence 1 ≤ (U_set a).card ≤ k + 1)
  have hsum_filt : ∑ a ∈ E_all, (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a) =
      ∑ a ∈ E_all.filter (fun a => (U_set a).card ∈ Finset.Icc 1 (k + 1)),
        (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a) := by
    rw [← Finset.sum_filter_add_sum_filter_not E_all (fun a => (U_set a).card ∈ Finset.Icc 1 (k + 1))]
    have hzero : ∑ a ∈ E_all.filter (fun a => ¬ (U_set a).card ∈ Finset.Icc 1 (k + 1)),
        (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hnot := (Finset.mem_filter.mp ha).2
      have hpos := card_U_set_pos (by omega : 1 ≤ n) a
      have hgt : ¬ (U_set a).card ≤ k + 1 := fun hle => hnot (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
      have hc0 : ipPerm n (distinctCycleSum n k d) (schurChar n n a) = 0 := by
        by_contra hne
        exact hgt ((ipPerm_distinctCycleSum_bound hn2 k hk1 d hd a).1 hne)
      rw [hc0]; ring
    rw [hzero, add_zero]
  rw [hsum_filt]
  -- Split by n - 1 ∈ V_set a (eps = 1) vs n - 1 ∉ V_set a (eps = 0)
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun a => n - 1 ∈ V_set a)]
  -- Bound the eps = 1 part (r ∈ Icc 2 (k + 1))
  have hpart1 : ∑ a ∈ (E_all.filter (fun a => (U_set a).card ∈ Finset.Icc 1 (k + 1))).filter
      (fun a => n - 1 ∈ V_set a),
      (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a) ≤
      (∫ s in Set.Icc (0 : ℝ) 2, φ s * h s) + ε / 2 := by
    -- Partition by r = (U_set a).card ∈ Icc 2 (k + 1) (since r = 1 with n - 1 ∈ V_set a is trivShape!)
    have hbiUnion : (E_all.filter (fun a => (U_set a).card ∈ Finset.Icc 1 (k + 1))).filter
        (fun a => n - 1 ∈ V_set a) =
        (Finset.Icc 2 (k + 1)).biUnion fun r =>
          (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r ∧ n - 1 ∈ V_set a) := by
      ext a
      simp only [E_all, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
        Finset.mem_Icc, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨hne, h1, hle⟩, heps⟩
        have hne1 : (U_set a).card ≠ 1 := fun h1' =>
          hne (eq_trivShape_of_card_U_one_mem_V (by omega) a h1' heps)
        exact ⟨(U_set a).card, ⟨by omega, hle⟩, rfl, heps⟩
      · rintro ⟨r, ⟨hr2, hrle⟩, hUr, heps⟩
        refine ⟨⟨?_, by omega, by omega⟩, heps⟩
        intro htriv
        -- trivShape has (U_set (trivShape n _)).card = 1
        have h1 : (U_set (trivShape n (by omega))).card = 1 := by
          have hU_triv : U_set (trivShape n (by omega)) = {2 * n - 1} := by
            ext z
            simp only [U_set, S_set, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · rintro ⟨⟨i, rfl⟩, hge⟩
              dsimp [mExp, trivShape] at hge ⊢
              split_ifs at hge ⊢ with hi0 <;> omega
            · rintro rfl
              refine ⟨⟨⟨0, by omega⟩, ?_⟩, by omega⟩
              dsimp [mExp, trivShape]; omega
          rw [hU_triv, Finset.card_singleton]
        rw [htriv, h1] at hUr; omega
    have hdisj : (Finset.Icc 2 (k + 1) : Set ℕ).PairwiseDisjoint
        (fun r => (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r ∧ n - 1 ∈ V_set a)) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [hbiUnion, Finset.sum_biUnion hdisj]
    have hper_r : ∀ r ∈ Finset.Icc 2 (k + 1),
        ∑ a ∈ (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r ∧ n - 1 ∈ V_set a),
          (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a) ≤
        (C_chain k) ^ 2 * (∫ s in Set.Icc (0 : ℝ) 2, φ s * hrFun r s) + (C_chain k) ^ 2 * δ := by
      intro r hr
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      have hterm_le : ∀ a ∈ (Finset.univ : Finset (Shape n n)).filter
          (fun a => (U_set a).card = r ∧ n - 1 ∈ V_set a),
          (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a) ≤
          ((C_chain k) ^ 2 * (1 / (n : ℝ) ^ (2 * r - 2))) * φ (1 - eigVal n a) := by
        intro a ha
        have hUr : (U_set a).card = r := (Finset.mem_filter.mp ha).2.1
        have heps : n - 1 ∈ V_set a := (Finset.mem_filter.mp ha).2.2
        have hbd := (ipPerm_distinctCycleSum_bound hn2 k hk1 d hd a).2
        simp only [hUr, heps, ↓reduceIte] at hbd
        have hsq : (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 ≤
            (C_chain k) ^ 2 * (1 / (n : ℝ) ^ (2 * r - 2)) := by
          have h1 : (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 ≤
              (C_chain k / (n : ℝ) ^ (r - 1)) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
          refine h1.trans_eq ?_
          rw [div_pow, ← pow_mul, show (r - 1) * 2 = 2 * r - 2 by omega]
          ring
        exact mul_le_mul_of_nonneg_right hsq (hφnn _ (one_sub_eigVal_mem_Icc hn2 a))
      have hNr_le : (hNr r hr).choose ≤ n := by
        have hle_sup : (hNr r hr).choose ≤ Nmax_r := by
          have h := Finset.le_sup (f := fun r => if hr' : r ∈ Finset.Icc 2 (k + 1) then (hNr r hr').choose else 0) hr
          rw [dite_eq_left hr] at h
          exact h
        exact le_trans hle_sup (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
      have hriem := (hNr r hr).choose_spec n hNr_le
      calc ∑ a ∈ (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r ∧ n - 1 ∈ V_set a),
              (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a)
          ≤ ∑ a ∈ (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r ∧ n - 1 ∈ V_set a),
              ((C_chain k) ^ 2 * (1 / (n : ℝ) ^ (2 * r - 2))) * φ (1 - eigVal n a) :=
            Finset.sum_le_sum hterm_le
        _ = (C_chain k) ^ 2 * ((1 / (n : ℝ) ^ (2 * r - 2)) *
              ∑ a ∈ (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r ∧ n - 1 ∈ V_set a),
                φ (1 - eigVal n a)) := by
            rw [← Finset.mul_sum, mul_assoc]
        _ ≤ (C_chain k) ^ 2 * ((1 / (n : ℝ) ^ (2 * r - 2)) * ∑ p ∈ simpLattice r n, φ (latEv r n p)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sum_shapes_eps1_le_simpLattice hn2 hr2 φ hφnn) (by positivity))
              (sq_nonneg _)
        _ ≤ (C_chain k) ^ 2 * ((∫ s in Set.Icc (0 : ℝ) 2, φ s * hrFun r s) + δ) :=
            mul_le_mul_of_nonneg_left hriem (sq_nonneg _)
        _ = (C_chain k) ^ 2 * (∫ s in Set.Icc (0 : ℝ) 2, φ s * hrFun r s) + (C_chain k) ^ 2 * δ := by ring
    have hint_sum : ∫ s in Set.Icc (0 : ℝ) 2, φ s * h s =
        ∑ r ∈ Finset.Icc 2 (k + 1), (C_chain k) ^ 2 * ∫ s in Set.Icc (0 : ℝ) 2, φ s * hrFun r s := by
      have hrew : ∀ s, φ s * h s = ∑ r ∈ Finset.Icc 2 (k + 1), (C_chain k) ^ 2 * (φ s * hrFun r s) := by
        intro s; dsimp [h]; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hrew]
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun r _ => MeasureTheory.integral_const_mul _ _
      · intro r hr
        have hbd : MeasureTheory.IntegrableOn (fun s => φ s * hrFun r s) (Set.Icc (0 : ℝ) 2) := by
          refine (hr_int r hr).bdd_mul (c := Mφ) hφc.aestronglyMeasurable ?_
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (hφnn s hs)]
          exact hmax hs
        exact hbd.const_mul _
    calc ∑ r ∈ Finset.Icc 2 (k + 1), _
        ≤ ∑ r ∈ Finset.Icc 2 (k + 1),
            ((C_chain k) ^ 2 * (∫ s in Set.Icc (0 : ℝ) 2, φ s * hrFun r s) + (C_chain k) ^ 2 * δ) :=
          Finset.sum_le_sum hper_r
      _ = (∫ s in Set.Icc (0 : ℝ) 2, φ s * h s) +
            ((Finset.Icc 2 (k + 1)).card : ℝ) * ((C_chain k) ^ 2 * δ) := by
          rw [Finset.sum_add_distrib, ← hint_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∫ s in Set.Icc (0 : ℝ) 2, φ s * h s) + ε / 2 := by
          gcongr
          have hcard : ((Finset.Icc 2 (k + 1)).card : ℝ) ≤ (k : ℝ) + 1 := by
            rw [Nat.card_Icc]; exact_mod_cast (show k + 1 + 1 - 2 ≤ k + 1 by omega)
          have hC_le : (C_chain k) ^ 2 ≤ (C_chain k) ^ 2 + 1 := by linarith
          calc ((Finset.Icc 2 (k + 1)).card : ℝ) * ((C_chain k) ^ 2 * δ)
              ≤ ((k : ℝ) + 1) * (((C_chain k) ^ 2 + 1) * δ) :=
                mul_le_mul hcard (mul_le_mul_of_nonneg_right hC_le hδ.le) (by positivity) (by positivity)
            _ = ε / 2 := by dsimp [δ]; field_simp
  -- Bound the eps = 0 part (r ∈ Icc 1 (k + 1), n - 1 ∉ V_set a) by ε / 2
  have hpart0 : ∑ a ∈ (E_all.filter (fun a => (U_set a).card ∈ Finset.Icc 1 (k + 1))).filter
      (fun a => ¬ n - 1 ∈ V_set a),
      (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a) ≤ ε / 2 := by
    have hsub : (E_all.filter (fun a => (U_set a).card ∈ Finset.Icc 1 (k + 1))).filter
        (fun a => ¬ n - 1 ∈ V_set a) ⊆
        (Finset.Icc 1 (k + 1)).biUnion fun r =>
          (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r ∧ ¬ n - 1 ∈ V_set a) := by
      intro a ha
      obtain ⟨h1, hneps⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, hr⟩ := Finset.mem_filter.mp h1
      exact Finset.mem_biUnion.mpr ⟨(U_set a).card, hr, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl, hneps⟩⟩
    have hdisj : (Finset.Icc 1 (k + 1) : Set ℕ).PairwiseDisjoint
        (fun r => (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r ∧ ¬ n - 1 ∈ V_set a)) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    have hnn_term : ∀ a : Shape n n,
        0 ≤ (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a) := fun a =>
      mul_nonneg (sq_nonneg _) (hφnn _ (one_sub_eigVal_mem_Icc hn2 a))
    calc ∑ a ∈ (E_all.filter (fun a => (U_set a).card ∈ Finset.Icc 1 (k + 1))).filter
            (fun a => ¬ n - 1 ∈ V_set a),
            (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a)
        ≤ ∑ a ∈ (Finset.Icc 1 (k + 1)).biUnion (fun r =>
            (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r ∧ ¬ n - 1 ∈ V_set a)),
            (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hnn_term a
      _ = ∑ r ∈ Finset.Icc 1 (k + 1),
            ∑ a ∈ (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r ∧ ¬ n - 1 ∈ V_set a),
              (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a) :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ r ∈ Finset.Icc 1 (k + 1), (Mφ * (C_chain k) ^ 2 * (2 : ℝ) ^ (2 * k + 1)) / (n : ℝ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hrk : r ≤ k + 1 := (Finset.mem_Icc.mp hr).2
          have hterm : ∀ a ∈ (Finset.univ : Finset (Shape n n)).filter
              (fun a => (U_set a).card = r ∧ ¬ n - 1 ∈ V_set a),
              (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a) ≤
              Mφ * ((C_chain k) ^ 2 / (n : ℝ) ^ (2 * r)) := by
            intro a ha
            have hUr : (U_set a).card = r := (Finset.mem_filter.mp ha).2.1
            have hneps : ¬ n - 1 ∈ V_set a := (Finset.mem_filter.mp ha).2.2
            have hbd := (ipPerm_distinctCycleSum_bound hn2 k hk1 d hd a).2
            simp only [hUr, hneps, ↓reduceIte, Nat.sub_zero] at hbd
            have hsq : (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 ≤
                (C_chain k) ^ 2 / (n : ℝ) ^ (2 * r) := by
              rw [← sq_abs]
              calc |ipPerm n (distinctCycleSum n k d) (schurChar n n a)| ^ 2
                  ≤ (C_chain k / (n : ℝ) ^ r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbd 2
                _ = (C_chain k) ^ 2 / (n : ℝ) ^ (2 * r) := by rw [div_pow, ← pow_mul, mul_comm r 2]
            have hφ_le : φ (1 - eigVal n a) ≤ Mφ := hmax (one_sub_eigVal_mem_Icc hn2 a)
            calc (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a)
                ≤ ((C_chain k) ^ 2 / (n : ℝ) ^ (2 * r)) * Mφ :=
                  mul_le_mul hsq hφ_le (hφnn _ (one_sub_eigVal_mem_Icc hn2 a)) (by positivity)
              _ = Mφ * ((C_chain k) ^ 2 / (n : ℝ) ^ (2 * r)) := mul_comm _ _
          have hcard : (((Finset.univ : Finset (Shape n n)).filter
              (fun a => (U_set a).card = r ∧ ¬ n - 1 ∈ V_set a)).card : ℝ) ≤
              ((n : ℝ) + 1) ^ (2 * r - 1) := by
            have hsub' : (Finset.univ : Finset (Shape n n)).filter
                (fun a => (U_set a).card = r ∧ ¬ n - 1 ∈ V_set a) ⊆
                (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r) :=
              fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2.1⟩
            have hle := (Finset.card_le_card hsub').trans (card_shapes_with_U_card_le hr1)
            exact_mod_cast hle
          have hn1_le : ((n : ℝ) + 1) ^ (2 * r - 1) ≤ (2 : ℝ) ^ (2 * k + 1) * (n : ℝ) ^ (2 * r - 1) := by
            have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
              have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
              linarith
            calc ((n : ℝ) + 1) ^ (2 * r - 1)
                ≤ (2 * (n : ℝ)) ^ (2 * r - 1) := pow_le_pow_left₀ (by positivity) h2n _
              _ = (2 : ℝ) ^ (2 * r - 1) * (n : ℝ) ^ (2 * r - 1) := mul_pow _ _ _
              _ ≤ (2 : ℝ) ^ (2 * k + 1) * (n : ℝ) ^ (2 * r - 1) :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_right₀ (by norm_num) (by omega : 2 * r - 1 ≤ 2 * k + 1)) (by positivity)
          calc ∑ a ∈ (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r ∧ ¬ n - 1 ∈ V_set a),
                  (ipPerm n (distinctCycleSum n k d) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a)
              ≤ ∑ _a ∈ (Finset.univ : Finset (Shape n n)).filter (fun a => (U_set a).card = r ∧ ¬ n - 1 ∈ V_set a),
                  Mφ * ((C_chain k) ^ 2 / (n : ℝ) ^ (2 * r)) := Finset.sum_le_sum hterm
            _ = (((Finset.univ : Finset (Shape n n)).filter
                  (fun a => (U_set a).card = r ∧ ¬ n - 1 ∈ V_set a)).card : ℝ) *
                  (Mφ * ((C_chain k) ^ 2 / (n : ℝ) ^ (2 * r))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((2 : ℝ) ^ (2 * k + 1) * (n : ℝ) ^ (2 * r - 1)) *
                  (Mφ * ((C_chain k) ^ 2 / (n : ℝ) ^ (2 * r))) :=
                mul_le_mul_of_nonneg_right (hcard.trans hn1_le) (by positivity)
            _ = (Mφ * (C_chain k) ^ 2 * (2 : ℝ) ^ (2 * k + 1)) / (n : ℝ) := by
                have hpow : (n : ℝ) ^ (2 * r) = (n : ℝ) ^ (2 * r - 1) * (n : ℝ) := by
                  rw [← pow_succ, show 2 * r - 1 + 1 = 2 * r by omega]
                rw [hpow]
                have hne1 : (n : ℝ) ^ (2 * r - 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
                field_simp [hne1, hn_pos.ne']
      _ = K_eps0 / (n : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, show k + 1 + 1 - 1 = k + 1 by omega, nsmul_eq_mul]
          dsimp [K_eps0]; push_cast; ring
      _ ≤ ε / 2 := by
          have hnN0 : (N0 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
          have hgt : 2 * K_eps0 / ε < (n : ℝ) := lt_of_lt_of_le hN0 hnN0
          rw [div_le_iff₀ hn_pos]
          rw [div_lt_iff₀ hε] at hgt
          linarith
  linarith [hpart1, hpart0]

/-- §17.2 final domination theorem for ANY finite linear combination of products of power sums
    `∑ t : Fin M, c t * powSumMonPerm n (b t)` (`∀ t j, 2 ≤ b t j`). -/
theorem powSumPolyComb_spectral_density_domination
    (M : ℕ) (c : Fin M → ℝ) (m : Fin M → ℕ)
    (b : (t : Fin M) → Fin (m t) → ℕ) (hb : ∀ t j, 2 ≤ b t j) :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ s, 0 ≤ h s) ∧ MeasureTheory.IntegrableOn h (Set.Icc (0 : ℝ) 2) ∧
      ∀ φ : ℝ → ℝ, Continuous φ → (∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ φ s) →
        ∀ ε > 0, ∃ N : ℕ, ∀ n (hn : N ≤ n) (hn2 : 2 ≤ n),
          ∑ a ∈ (Finset.univ : Finset (Shape n n)).erase (trivShape n (by omega)),
            (ipPerm n (fun σ => ∑ t : Fin M, c t * powSumMonPerm n (b t) σ) (schurChar n n a)) ^ 2 *
              φ (1 - eigVal n a) ≤
          (∫ s in Set.Icc (0 : ℝ) 2, φ s * h s) + ε := by
  have hexp : ∀ t : Fin M, ∃ (N : ℕ) (k : Fin N → ℕ) (d : Fin N → ℕ → ℕ),
      (∀ i (l : Fin (k i)), 1 ≤ d i l.1) ∧
      ∀ (n : ℕ) (σ : G n),
        powSumMonPerm n (b t) σ = ∑ i : Fin N, distinctCycleSum n (k i) (fun l => d i l.1) σ :=
    fun t => powSumMonPerm_eq_sum_distinctCycleSum (m t) (b t) (fun j => by have := hb t j; omega)
  let N_t : Fin M → ℕ := fun t => (hexp t).choose
  let k_t : (t : Fin M) → Fin (N_t t) → ℕ := fun t => (hexp t).choose_spec.choose
  let d_t : (t : Fin M) → Fin (N_t t) → ℕ → ℕ :=
    fun t => (hexp t).choose_spec.choose_spec.choose
  have hd_t : ∀ t i (l : Fin (k_t t i)), 1 ≤ d_t t i l.1 :=
    fun t => (hexp t).choose_spec.choose_spec.choose_spec.1
  have heq_t : ∀ t n σ, powSumMonPerm n (b t) σ =
      ∑ i : Fin (N_t t), distinctCycleSum n (k_t t i) (fun l => d_t t i l.1) σ :=
    fun t => (hexp t).choose_spec.choose_spec.choose_spec.2
  let Idx := Σ t : Fin M, Fin (N_t t)
  have hdens : ∀ p : Idx, ∃ hp : ℝ → ℝ, Measurable hp ∧ (∀ s, 0 ≤ hp s) ∧
      MeasureTheory.IntegrableOn hp (Set.Icc (0 : ℝ) 2) ∧
      ∀ φ : ℝ → ℝ, Continuous φ → (∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ φ s) →
        ∀ ε > 0, ∃ N : ℕ, ∀ n (hn : N ≤ n) (hn2 : 2 ≤ n),
          ∑ a ∈ (Finset.univ : Finset (Shape n n)).erase (trivShape n (by omega)),
            (ipPerm n (distinctCycleSum n (k_t p.1 p.2) (fun l => d_t p.1 p.2 l.1)) (schurChar n n a)) ^ 2 *
              φ (1 - eigVal n a) ≤
          (∫ s in Set.Icc (0 : ℝ) 2, φ s * hp s) + ε :=
    fun p => distinctCycleSum_limsup_density (k_t p.1 p.2) (fun l => d_t p.1 p.2 l.1) (hd_t p.1 p.2)
  let hpFun : Idx → ℝ → ℝ := fun p => (hdens p).choose
  let Csq : ℝ := ∑ p : Idx, (c p.1) ^ 2
  have hCsq_nn : 0 ≤ Csq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let h : ℝ → ℝ := fun s => Csq * ∑ p : Idx, hpFun p s
  have hh_meas : Measurable h :=
    measurable_const.mul (Finset.measurable_sum _ fun p _ => (hdens p).choose_spec.1)
  have hh_nn : ∀ s, 0 ≤ h s := fun s =>
    mul_nonneg hCsq_nn (Finset.sum_nonneg fun p _ => (hdens p).choose_spec.2.1 s)
  have hh_int : MeasureTheory.IntegrableOn h (Set.Icc (0 : ℝ) 2) :=
    (MeasureTheory.integrable_finsetSum _ fun p _ => (hdens p).choose_spec.2.2.1).const_mul _
  refine ⟨h, hh_meas, hh_nn, hh_int, ?_⟩
  intro φ hφc hφnn ε hε
  by_cases hIdx : IsEmpty Idx
  · refine ⟨2, fun n hn hn2 => ?_⟩
    have hzero : (fun σ : G n => ∑ t : Fin M, c t * powSumMonPerm n (b t) σ) = fun _ => 0 := by
      funext σ
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [heq_t t n σ]
      have h0 : ∑ i : Fin (N_t t), distinctCycleSum n (k_t t i) (fun l => d_t t i l.1) σ = 0 :=
        Finset.sum_eq_zero fun i _ => False.elim (hIdx.false ⟨t, i⟩)
      rw [h0, mul_zero]
    rw [hzero]
    have hlhs0 : ∑ a ∈ (Finset.univ : Finset (Shape n n)).erase (trivShape n (by omega)),
        (ipPerm n (fun _ => 0) (schurChar n n a)) ^ 2 * φ (1 - eigVal n a) = 0 := by
      refine Finset.sum_eq_zero fun a _ => by simp [ipPerm]
    rw [hlhs0]
    have h0_le : 0 ≤ ∫ s in Set.Icc (0 : ℝ) 2, φ s * h s :=
      MeasureTheory.setIntegral_nonneg measurableSet_Icc fun s hs => mul_nonneg (hφnn s hs) (hh_nn s)
    linarith
  have : Nonempty Idx := not_isEmpty_iff.mp hIdx
  let δ : ℝ := ε / (((Fintype.card Idx : ℝ) + 1) * (Csq + 1))
  have hδ : 0 < δ := by positivity
  have hNp : ∀ p : Idx, ∃ Np : ℕ, ∀ n (hn : Np ≤ n) (hn2 : 2 ≤ n),
      ∑ a ∈ (Finset.univ : Finset (Shape n n)).erase (trivShape n (by omega)),
        (ipPerm n (distinctCycleSum n (k_t p.1 p.2) (fun l => d_t p.1 p.2 l.1)) (schurChar n n a)) ^ 2 *
          φ (1 - eigVal n a) ≤
      (∫ s in Set.Icc (0 : ℝ) 2, φ s * hpFun p s) + δ :=
    fun p => (hdens p).choose_spec.2.2.2 φ hφc hφnn δ hδ
  let Nmax : ℕ := max 2 ((Finset.univ : Finset Idx).sup fun p => (hNp p).choose)
  refine ⟨Nmax, fun n hn hn2 => ?_⟩
  have hlin_ip : ∀ a : Shape n n,
      ipPerm n (fun σ => ∑ t : Fin M, c t * powSumMonPerm n (b t) σ) (schurChar n n a) =
      ∑ p : Idx, c p.1 * ipPerm n (distinctCycleSum n (k_t p.1 p.2) (fun l => d_t p.1 p.2 l.1)) (schurChar n n a) := by
    intro a
    have hfun : (fun σ : G n => ∑ t : Fin M, c t * powSumMonPerm n (b t) σ) =
        fun σ : G n => ∑ p : Idx, c p.1 * distinctCycleSum n (k_t p.1 p.2) (fun l => d_t p.1 p.2 l.1) σ := by
      funext σ
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [heq_t t n σ, Finset.mul_sum]
    rw [hfun]
    unfold ipPerm
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  have hcs : ∀ a : Shape n n,
      (ipPerm n (fun σ => ∑ t : Fin M, c t * powSumMonPerm n (b t) σ) (schurChar n n a)) ^ 2 ≤
      Csq * ∑ p : Idx, (ipPerm n (distinctCycleSum n (k_t p.1 p.2) (fun l => d_t p.1 p.2 l.1)) (schurChar n n a)) ^ 2 := by
    intro a
    rw [hlin_ip a]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Idx => c p.1)
      (fun p : Idx => ipPerm n (distinctCycleSum n (k_t p.1 p.2) (fun l => d_t p.1 p.2 l.1)) (schurChar n n a))
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2)) hφc.continuousOn
  have hint_eq : ∫ s in Set.Icc (0 : ℝ) 2, φ s * h s =
      Csq * ∑ p : Idx, ∫ s in Set.Icc (0 : ℝ) 2, φ s * hpFun p s := by
    have hrew : ∀ s, φ s * h s = Csq * ∑ p : Idx, (φ s * hpFun p s) := fun s => by
      dsimp [h]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    simp_rw [hrew]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum]
    intro p _
    refine (hdens p).choose_spec.2.2.1.bdd_mul (c := φ s₀) hφc.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (hφnn s hs)]
    exact hmax hs
  calc ∑ a ∈ (Finset.univ : Finset (Shape n n)).erase (trivShape n (by omega)),
          (ipPerm n (fun σ => ∑ t : Fin M, c t * powSumMonPerm n (b t) σ) (schurChar n n a)) ^ 2 *
            φ (1 - eigVal n a)
      ≤ ∑ a ∈ (Finset.univ : Finset (Shape n n)).erase (trivShape n (by omega)),
          (Csq * ∑ p : Idx,
            (ipPerm n (distinctCycleSum n (k_t p.1 p.2) (fun l => d_t p.1 p.2 l.1)) (schurChar n n a)) ^ 2) *
            φ (1 - eigVal n a) :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_right (hcs a) (hφnn _ (one_sub_eigVal_mem_Icc hn2 a))
    _ = Csq * ∑ p : Idx,
          ∑ a ∈ (Finset.univ : Finset (Shape n n)).erase (trivShape n (by omega)),
            (ipPerm n (distinctCycleSum n (k_t p.1 p.2) (fun l => d_t p.1 p.2 l.1)) (schurChar n n a)) ^ 2 *
              φ (1 - eigVal n a) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
        congr 1; exact Finset.sum_comm
    _ ≤ Csq * ∑ p : Idx, ((∫ s in Set.Icc (0 : ℝ) 2, φ s * hpFun p s) + δ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) hCsq_nn
        have hle_p : (hNp p).choose ≤ n :=
          le_trans (Finset.le_sup (f := fun p : Idx => (hNp p).choose) (Finset.mem_univ p))
            (le_trans (le_max_right _ _) hn)
        exact (hNp p).choose_spec n hle_p hn2
    _ = (∫ s in Set.Icc (0 : ℝ) 2, φ s * h s) + Csq * ((Fintype.card Idx : ℝ) * δ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add, hint_eq]
    _ ≤ (∫ s in Set.Icc (0 : ℝ) 2, φ s * h s) + ε := by
        gcongr
        have h1 : Csq ≤ Csq + 1 := by linarith
        have h2 : (Fintype.card Idx : ℝ) ≤ (Fintype.card Idx : ℝ) + 1 := by linarith
        calc Csq * ((Fintype.card Idx : ℝ) * δ)
            ≤ (Csq + 1) * (((Fintype.card Idx : ℝ) + 1) * δ) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hδ.le) (by positivity) (by positivity)
          _ = ε := by dsimp [δ]; field_simp

end TothP1D

