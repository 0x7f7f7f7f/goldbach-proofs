import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BoundaryCM
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.RealWindows

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from RealWindows in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

open Finset
open scoped Classical
noncomputable section
namespace NineCM.Fock
open Supply
lemma box_card_nat (D : ℕ) : ((box3 D).card:ℝ) = (2*(D:ℝ)+1)^6 := by
  rw [box_card (Nat.cast_nonneg _),Int.floor_natCast,Int.cast_natCast]

lemma box_nonempty (D : ℕ) : (box3 D).Nonempty :=
  ⟨0,box_mem.mpr (by rw [norm_zero]; positivity)⟩

def overlap (W : Finset Triple) (d : Triple) := W.filter fun x => x+d ∈ W

lemma overlap_le (D : ℕ) {d : Triple} {R : ℝ} (hd : ‖d‖ ≤ R) :
    (box3 D).card - ((overlap (box3 D) d).card:ℝ) ≤ 12*R*(2*D+1)^5 := by
  obtain ⟨x,hx⟩ := Cubic81.Fock.triple_nat_norm d.1
  obtain ⟨y,hy⟩ := Cubic81.Fock.triple_nat_norm d.2
  have he : ‖d‖ = ((max x y:ℕ):ℝ) := by rw [Prod.norm_def,hx,hy,Nat.cast_max]
  have hh := box_escape D (max x y) d he.le
  have hcard : ((overlap (box3 D) d).card:ℝ) +
      (((box3 D).filter fun v => v+d ∉ box3 D).card:ℝ) = (box3 D).card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=box3 D) (p:=fun v => v+d ∈ box3 D)
  have hu := mul_le_mul_of_nonneg_right (he.symm.le.trans hd)
    (show 0 ≤ 12*(2*(D:ℝ)+1)^5 by positivity)
  linarith only [hh,hcard,hu]

lemma sum_trim {X : Type*} {S T : Finset X} (h : S ⊆ T)
    {g : X → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖(∑ x ∈ T, g x) - ∑ x ∈ S, g x‖ ≤ (T.card:ℝ)-S.card := by
  rw [← sum_sdiff_eq_sub h]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun x _ => hg x).trans_eq
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]

lemma sum_shift (W : Finset Triple) (d : Triple)
    {g : Triple → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖(∑ x ∈ W, g (x+d)) - ∑ x ∈ W, g x‖ ≤
      2 * ((W.card:ℝ)-(overlap W d).card) := by
  let S := overlap W d
  let e := (Equiv.addRight d).toEmbedding
  have hs : S.map e ⊆ W := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hy).2
  have h1 := sum_trim hs hg
  rw [sum_map,card_map] at h1
  have h2 := sum_trim (show S ⊆ W from filter_subset _ _) (fun x => hg (x+d))
  rw [← sub_sub_sub_cancel_right _ _ (∑ x ∈ S, g (x+d)),two_mul]
  exact (norm_sub_le _ _).trans (add_le_add h2 h1)

end NineCM.Fock
end
