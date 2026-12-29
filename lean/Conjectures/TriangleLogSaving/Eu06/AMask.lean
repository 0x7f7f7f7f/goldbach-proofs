import Conjectures.TriangleLogSaving.Ek04.FreqCenter
import Mathlib.NumberTheory.Harmonic.Bounds

/- The interval in one residue class has a logarithmic Fourier norm.
   We use the character and chord normalization of EK04.FreqWave. -/
noncomputable section
open Finset EK04 EK04.Freq
open scoped Classical
namespace EU6.Mix

variable {P : ℕ} [Fact P.Prime]
def ind (S : Finset (ZMod P)) (x : ZMod P) : ℝ := if x ∈ S then 1 else 0

def block (P X Q : ℕ) [NeZero P] : Finset (ZMod P) :=
  univ.filter fun x => X ≤ x.val ∧ x.val ≤ 2*X ∧ x.val % Q = 1

lemma ind_coeff (S : Finset (ZMod P)) (i : ZMod P) :
    coeff (ind S) i = (∑ x ∈ S, ZMod.stdAddChar (-(x*i))) / (P:ℂ) := by
  rw [coeff, Fintype.expect_eq_sum_div_card, ZMod.card]
  simp [ind, apply_ite Complex.ofReal, ite_mul]

lemma ind_bound (S : Finset (ZMod P)) (i : ZMod P) :
    ‖coeff (ind S) i‖ ≤ (S.card:ℝ)/P := by
  rw [ind_coeff, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sum_le _ _).trans (by simp [ZMod.stdAddChar_apply])

private lemma shifted_bounds (X Q : ℕ) (hp : 2*X+Q < P) :
    let A := block P X Q
    let B := A.image (fun x : ZMod P => x + Q)
    (B \ A).card ≤ Q ∧ (A \ B).card ≤ Q := by
  intro A B
  have hq : Q < P := by omega
  have hshift (x : ZMod P) (hx : x ∈ A) : (x+Q).val = x.val + Q := by
    have h := (mem_filter.mp hx).2.2.1
    have h' : x.val + (Q : ZMod P).val < P := by
      rw [ZMod.val_natCast_of_lt hq]; omega
    rw [ZMod.val_add_of_lt h', ZMod.val_natCast_of_lt hq]
  constructor
  · have hs : (B \ A).image ZMod.val ⊆ Ioc (2*X) (2*X+Q) := by
      intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      obtain ⟨hx,hnot⟩ := mem_sdiff.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hy).2
      rw [mem_Ioc, hshift _ hy]
      refine ⟨lt_of_not_ge fun h => hnot ?_, by omega⟩
      exact mem_filter.mpr ⟨mem_univ _, by rw [hshift _ hy, Nat.add_mod_right]; exact ⟨by omega,h,h₃⟩⟩
    have h := card_le_card hs
    rwa [card_image_of_injective _ (ZMod.val_injective P), Nat.card_Ioc, Nat.add_sub_cancel_left] at h
  · have hs : (A \ B).image ZMod.val ⊆ Ico X (X+Q) := by
      intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      obtain ⟨hx,hnot⟩ := mem_sdiff.mp hx
      obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hx).2
      refine mem_Ico.mpr ⟨h₁, lt_of_not_ge fun h => hnot ?_⟩
      have e : x.val-Q+Q=x.val := by omega
      refine mem_image.mpr ⟨((x.val-Q:ℕ):ZMod P), ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt (by omega : x.val-Q<P)]
        exact ⟨by omega,by omega, by rwa [← Nat.add_mod_right (x.val-Q) Q,e]⟩
      · rw [← Nat.cast_add,e,ZMod.natCast_zmod_val]
    have h := card_le_card hs
    rwa [card_image_of_injective _ (ZMod.val_injective P), Nat.card_Ico, Nat.add_sub_cancel_left] at h

private lemma shift_wave {X Q : ℕ} (hp : 2*X+Q < P) (i : ZMod P) :
    ‖coeff (ind (block P X Q)) i‖ *
      ‖ZMod.stdAddChar (-((Q:ZMod P)*i)) - 1‖ ≤ 2*(Q:ℝ)/P := by
  let A := block P X Q
  let B := A.image (fun x : ZMod P => x + Q)
  let f (x : ZMod P) := ZMod.stdAddChar (-(x*i))
  have he : (∑ x ∈ A, f x) * (ZMod.stdAddChar (-((Q:ZMod P)*i)) - 1) =
      (∑ x ∈ B \ A, f x) - ∑ x ∈ A \ B, f x := by
    have hb : (∑ x ∈ A, f x) * ZMod.stdAddChar (-((Q:ZMod P)*i)) = ∑ x ∈ B, f x := by
      rw [Finset.sum_mul, show B = A.image (fun x : ZMod P => x + Q) from rfl,
        sum_image (Function.Injective.injOn (add_left_injective _))]
      apply sum_congr rfl
      intro x _
      simp only [f, add_mul, neg_add, AddChar.map_add_eq_mul]
    rw [mul_sub, hb, mul_one]
    have h₁ := sum_sdiff (f:=f) (inter_subset_left (s₁ := B) (s₂ := A))
    have h₂ := sum_sdiff (f:=f) (inter_subset_left (s₁ := A) (s₂ := B))
    rw [sdiff_inter_self_left] at h₁ h₂
    rw [inter_comm A B] at h₂
    rw [← h₁,← h₂,add_sub_add_right_eq_sub]
  have hd := shifted_bounds (P:=P) X Q hp
  have hb (S : Finset (ZMod P)) (hs : S.card ≤ Q) : ‖∑ x ∈ S, f x‖ ≤ (Q : ℝ) :=
    (norm_sum_le _ _).trans (by simpa [f,ZMod.stdAddChar_apply] using hs)
  rw [ind_coeff, norm_div, Complex.norm_natCast, div_mul_eq_mul_div, ← norm_mul, he]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    ((add_le_add (hb _ hd.1) (hb _ hd.2)).trans_eq (two_mul _).symm)) (by positivity)

private def maj (x : ZMod P) : ℝ := if x = 0 then 1 else (x.val:ℝ)⁻¹

private lemma maj_pos (x : ZMod P) : 0 ≤ maj x := by
  unfold maj
  split <;> positivity

private lemma maj_sum : ∑ x : ZMod P, maj x ≤ 2 + Real.log P := by
  let S := (univ : Finset (ZMod P)).erase 0
  have h : S.image ZMod.val ⊆ Icc 1 P := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    have hx' : x.val ≠ 0 := fun h => (mem_erase.mp hx).1
      (ZMod.val_injective P (h.trans ZMod.val_zero.symm))
    exact mem_Icc.mpr ⟨by omega, x.val_lt.le⟩
  have hs : (∑ x ∈ S, maj x) = ∑ n ∈ S.image ZMod.val, (n:ℝ)⁻¹ := by
    rw [sum_image (ZMod.val_injective P).injOn]
    exact sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
  have hh := harmonic_le_one_add_log P
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  have hle := sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => (n:ℝ)⁻¹) h
    (fun _ _ _ => by positivity)
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod P)), show maj (0:ZMod P) = 1 by simp [maj]]
  change (∑ x ∈ S, maj x) + 1 ≤ _
  linarith

private lemma block_lim {X Q : ℕ} (hp : 2*X+Q < P) (hq : 1 ≤ Q) (i : ZMod P) :
    let z := -((Q:ZMod P)*i)
    ‖coeff (ind (block P X Q)) i‖ ≤ (Q:ℝ) * (maj z + maj (-z)) := by
  intro z
  have hpp : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  by_cases hz : z = 0
  · refine (ind_bound _ _).trans (le_trans (b:=1) ?_ ?_)
    · rw [div_le_iff₀ hpp, one_mul]
      exact_mod_cast (card_le_univ (block P X Q)).trans_eq (ZMod.card P)
    · rw [hz, neg_zero, show maj (0:ZMod P) = 1 by simp [maj]]
      have hq' : 1 ≤ (Q:ℝ) := by exact_mod_cast hq
      linarith
  let b := z.valMinAbs.natAbs
  have hb : 0 < b := Int.natAbs_pos.mpr (mt (ZMod.valMinAbs_eq_zero z).mp hz)
  have h2 : b ≤ P / 2 := z.natAbs_valMinAbs_le
  have hm : (b:ℝ)⁻¹ ≤ maj z + maj (-z) := by
    have he := congrArg ZMod.val z.natCast_natAbs_valMinAbs
    rw [ZMod.val_natCast_of_lt (by omega)] at he
    change b = _ at he
    split at he
    · exact le_add_of_le_of_nonneg (by rw [he,maj,ite_eq_right hz]) (maj_pos _)
    · exact le_add_of_nonneg_of_le (maj_pos _) (by rw [he,maj,ite_eq_right (neg_ne_zero.mpr hz)])
  have hc : 4 * (b:ℝ) / P ≤ ‖ZMod.stdAddChar z - 1‖ := by
    have hs := chord_lower (P:=P) z.valMinAbs (by rw [← Int.natCast_natAbs]; unfold b at h2; omega)
    rw [ZMod.coe_valMinAbs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hs
    exact hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  have hh := (mul_le_mul_of_nonneg_left hc (norm_nonneg (coeff (ind (block P X Q)) i))).trans
    (shift_wave hp i)
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hpp] at hh
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (b:ℝ))]
  linarith

theorem block_l1 {X Q : ℕ} (hp : 2*X+Q < P) (hq : 1 ≤ Q) :
    ∑ i : ZMod P, ‖coeff (ind (block P X Q)) i‖ ≤ 2*(Q:ℝ)*(2 + Real.log P) := by
  have hqn : (Q:ZMod P) ≠ 0 := fun h => by
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at he
    omega
  have he (u : ZMod P → ZMod P) (hu : Function.Injective u) :
      (∑ i : ZMod P, maj (u i)) = ∑ x : ZMod P, maj x :=
    Equiv.sum_comp (Equiv.ofBijective u ((Finite.injective_iff_bijective.mp hu))) maj
  refine (sum_le_sum (s:=univ) (fun i _ => block_lim hp hq i) |>.trans ?_)
  rw [← mul_sum, sum_add_distrib, he _ (fun _ _ h => mul_left_cancel₀ hqn (neg_inj.mp h)),
    he _ (fun _ _ h => mul_left_cancel₀ hqn (neg_inj.mp (neg_inj.mp h)))]
  have hs := mul_le_mul_of_nonneg_left (maj_sum (P:=P)) (Nat.cast_nonneg Q : (0:ℝ) ≤ _)
  linarith

end EU6.Mix
