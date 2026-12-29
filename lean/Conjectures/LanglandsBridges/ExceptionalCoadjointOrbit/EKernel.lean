import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Data
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EBlocks
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.ETangent

noncomputable section
open scoped Classical
open Matrix
namespace ECO

def ekRoots : Fin 7 → Vec 8 :=
  ![![1,0,1,0,1,1,1,1], ![1,0,1,1,1,1,1,0], ![1,1,0,0,1,1,1,1],
    ![1,1,1,0,1,1,1,0], ![1,1,1,1,1,1,0,0], ![2,1,1,0,1,1,0,0],
    ![2,1,1,1,1,0,0,0]]

def ekVals : Fin 7 → ℤ := ![1,-2,-1,1,2,2,-2]

def ek (a : Fin 120 → Vec 8) (S : Type) [CommRing S] (i : Fin 120) : S :=
  ∑ t : Fin 7, if i = idx a (ekRoots t) then (ekVals t : S) else 0

def eq8 (a : Fin 120 → Vec 8) : Fin 120 := idx a ![1,0,1,0,1,1,1,1]

def ej8 (a : Fin 120 → Vec 8) : Slot 8 120 :=
  .inr (false, idx a ![6,3,4,2,5,4,3,2])

def ew8 (a : Fin 120 → Vec 8) (S : Type) [CommRing S] (j : Slot 8 120) : S :=
  if j = .inr (false, idx a ![1,1,1,0,1,1,0,0]) then -1 else 0

theorem combo_ek (a : Fin 120 → Vec 8) (S : Type) [CommRing S] :
    combo a 5 (ek a S) = ∑ t : Fin 7, (ekVals t : S) • gen a S 5 (idx a (ekRoots t)) := by
  unfold combo ek
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {a : Fin 120 → Vec 8}

theorem ekRoots_idx (ha : Good 5 a) (t : Fin 7) : a (idx a (ekRoots t)) = ekRoots t := by
  apply idx_eq ha
  rw [B_eight]
  have h : ∀ i, (∀ j, 0 ≤ ekRoots i j) ∧ EIC.D (ekRoots i) (ekRoots i) = 1 := by
    decide +kernel
  exact h t

theorem ekRoots_height (t : Fin 7) : ht (ekRoots t) = 6 := by
  have h : ∀ i, ht (ekRoots i) = 6 := by decide +kernel
  exact h t

theorem ekRoots_wt (ha : Good 5 a) (t : Fin 7) : wt a (idx a (ekRoots t)) = 6 := by
  rw [wt, ekRoots_idx ha, ekRoots_height]
  rfl

theorem eq8_wt (ha : Good 5 a) : wt a (eq8 a) = 6 :=
  ekRoots_wt ha 0

theorem ek_supp (ha : Good 5 a) (S : Type) [CommRing S] :
    Supported a 6 (ek a S) := by
  intro i hi
  unfold ek
  refine Finset.sum_eq_zero fun t _ => ?_
  exact ite_eq_right (fun h : i = idx a (ekRoots t) => hi (h.symm ▸ ekRoots_wt ha t))

theorem ek_q (ha : Good 5 a) (S : Type) [CommRing S] : ek a S (eq8 a) = 1 := by
  have hinj : ∀ t : Fin 7, ekRoots 0 = ekRoots t → 0 = t := by decide +kernel
  have he (t : Fin 7) : eq8 a = idx a (ekRoots t) ↔ 0 = t := by
    constructor
    · intro h
      apply hinj
      rw [← ekRoots_idx ha 0, ← ekRoots_idx ha t]
      exact congrArg a h
    · rintro rfl
      rfl
  simp only [ek, he, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change ((1 : ℤ) : S) = 1
  exact Int.cast_one

private def ekEntry (v : Vec 8) : ℤ :=
  ∑ t : Fin 7, ekVals t *
    (if ∃ q : Fin 8, ekRoots t - v = e q then EIC.sign ℤ (ekRoots t) v else 0)

private def ekOut : Vec 8 := ![1,1,1,0,1,1,0,0]

set_option maxHeartbeats 3000000 in
private theorem ekEntry_table :
    ∀ v ∈ eBlock 5, ekEntry v = if v = ekOut then -5 else 0 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem ekEntry_possible :
    ∀ (t : Fin 7) (j : Fin 8), EIC.Rt (ekRoots t - e j) → ekRoots t - e j ∈ eBlock 5 := by
  decide +kernel

private theorem ekEntry_value (ha : Good 5 a) (i : Fin 120) :
    ekEntry (a i) = if a i = ekOut then -5 else 0 := by
  by_cases hi : a i ∈ eBlock 5
  · exact ekEntry_table _ hi
  have hn : a i ≠ ekOut := fun h => hi (h.symm ▸ (show ekOut ∈ eBlock 5 by decide +kernel))
  rw [ite_eq_right hn, ekEntry]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hne : ¬ ∃ q : Fin 8, ekRoots t - a i = e q := by
    rintro ⟨q, hq⟩
    have he : ekRoots t - e q = a i := by rw [← hq]; abel
    have hu := rt_eight ha i
    rw [← he] at hu hi
    exact hi (ekEntry_possible t q hu)
  rw [ite_eq_right hne, mul_zero]

private theorem ek_negative (ha : Good 5 a) (S : Type) [CommRing S] (i : Fin 120) :
    (∑ t : Fin 7, (ekVals t : S) * tangent a S 5 (idx a (ekRoots t)) (.inr (false, i))) =
      (5 : S) * ew8 a S (.inr (false, i)) := by
  have hidx : a (idx a ekOut) = ekOut := by
    apply idx_eq ha
    rw [B_eight]
    decide +kernel
  have he : a i = ekOut ↔ i = idx a ekOut := by
    rw [← ha.1.eq_iff, hidx]
  calc
    _ = (ekEntry (a i) : S) := by
      simp only [ekEntry, Int.cast_sum, Int.cast_mul, Int.cast_ite, e8_tangent_neg S ha,
        ekRoots_idx ha, EIC.sign, Int.cast_neg, Int.cast_one, Int.cast_zero]
    _ = _ := by
      simp only [ekEntry_value ha, he]
      by_cases h : i = idx a ekOut
      · rw [ite_eq_left h]
        simp [ew8, h, ekOut]
      · rw [ite_eq_right h]
        unfold ekOut at h
        simp [ew8, h]

theorem ek_xi (ha : Good 5 a) (S : Type) [CommRing S] :
    xi a S ᵥ* combo a 5 (ek a S) = (5 : S) • ew8 a S := by
  rw [combo_ek, Matrix.vecMul_sum]
  funext j
  simp only [Matrix.vecMul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ t : Fin 7, (ekVals t : S) * tangent a S 5 (idx a (ekRoots t)) j) = _
  rcases j with q | ⟨b, i⟩
  · simp [e8_tangent_cart S ha, ekRoots_idx ha, ekRoots_height, ew8]
  · cases b
    · exact ek_negative ha S i
    · simp [e8_tangent_pos S ha, ew8]

end ECO
