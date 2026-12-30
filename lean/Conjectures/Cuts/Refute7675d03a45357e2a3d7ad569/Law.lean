import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.ParametersLog

/-!
A counting lemma for half-size samples.  A location y is usable when the
sample avoids F y. We assume uniform bounds on both incidence degrees.
-/

namespace GS03
noncomputable section
open Finset
open scoped Classical

abbrev Locations := ℕ → Finset ℕ

structure Degrees (F : Locations) (a : ℕ) : Prop where
  row : ∀ y, (F y).card ≤ a
  col : ∀ k (Y : Finset ℕ), (Y.filter fun y => k ∈ F y).card ≤ a

def blocked (F : Locations) (X Y : Finset ℕ) :=
  X.powerset.filter fun U => ∀ y ∈ Y, ¬Disjoint U (F y)

variable {F : Locations} {a : ℕ}

private lemma trim (h : Degrees F a) (Y : Finset ℕ) (y : ℕ) :
    ∃ Z : Finset ℕ, Z ⊆ Y ∧ Y.card ≤ Z.card + a*a ∧
      ∀ z ∈ Z, Disjoint (F z) (F y) := by
  let L := (F y).biUnion fun k => Y.filter fun z => k ∈ F z
  have hl : L.card ≤ a*a := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum (s := F y) (fun k _ => h.col k Y)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (h.row _)
  refine ⟨Y \ L,sdiff_subset,card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hl _),?_⟩
  intro z hz
  exact disjoint_left.mpr fun k hk hy =>
    (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨k,hy,mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hk⟩⟩)

private lemma split_count {X Y Z : Finset ℕ} {y : ℕ} (hy : y ∈ Y)
    (hz : Z ⊆ Y) (hd : ∀ z ∈ Z, Disjoint (F z) (F y)) :
    (blocked F X Y).card ≤ (2^(X ∩ F y).card - 1) * (blocked F (X \ F y) Z).card := by
  let V := (X ∩ F y).powerset.erase ∅
  have hv : V.card = 2^(X ∩ F y).card - 1 := by
    rw [show V = _ from rfl,card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset]
  rw [← hv,← card_product]
  refine card_le_card_of_injOn (fun U => (U ∩ F y, U \ F y)) ?_ ?_
  · intro U hu
    obtain ⟨hux,hu⟩ := mem_filter.mp hu
    have hs := mem_powerset.mp hux
    refine mem_product.mpr ⟨mem_erase.mpr ⟨?_,mem_powerset.mpr ?_⟩,
      mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩⟩
    · intro he
      apply hu y hy
      refine disjoint_left.mpr fun k hk hky => ?_
      have hh : k ∈ U ∩ F y := mem_inter.mpr ⟨hk,hky⟩
      change U ∩ F y = ∅ at he
      rw [he] at hh
      exact notMem_empty k hh
    · exact fun k hk => mem_inter.mpr ⟨hs (mem_inter.mp hk).1,(mem_inter.mp hk).2⟩
    · exact fun k hk => mem_sdiff.mpr ⟨hs (mem_sdiff.mp hk).1,(mem_sdiff.mp hk).2⟩
    · intro z hz' hdis
      apply hu z (hz hz')
      exact disjoint_left.mpr fun k hk hkz =>
        disjoint_left.mp hdis (mem_sdiff.mpr ⟨hk,disjoint_left.mp (hd z hz') hkz⟩) hkz
  · intro U _ V _ he
    have h₁ : U ∩ F y = V ∩ F y := congrArg Prod.fst he
    have h₂ : U \ F y = V \ F y := congrArg Prod.snd he
    exact (sdiff_union_inter U (F y)).symm.trans <|
      (congrArg₂ (· ∪ ·) h₂ h₁).trans (sdiff_union_inter V (F y))

private def rate (a : ℕ) := 1 - 1 / (2:ℝ)^a

private lemma rate_nonneg (a : ℕ) : 0 ≤ rate a := by
  have h : 1 / (2:ℝ)^a ≤ 1 := (div_le_iff₀ (by positivity)).mpr
    (by rw [one_mul]; exact one_le_pow₀ (by norm_num))
  exact sub_nonneg.mpr h

private lemma one_step {b : ℕ} (hb : b ≤ a) :
    (↑(2^b - 1 : ℕ) : ℝ) ≤ rate a * 2^b := by
  rw [Nat.cast_sub (one_le_pow₀ (by decide)),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
    rate,sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  exact sub_le_sub_left ((div_le_iff₀ (by positivity)).mpr (by
    rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) hb)) _

lemma blocked_bound (h : Degrees F a) (n : ℕ) (X Y : Finset ℕ)
    (hn : n*(a*a+1) ≤ Y.card) :
    ((blocked F X Y).card:ℝ) ≤ rate a ^ n * 2^X.card := by
  induction n generalizing X Y with
  | zero =>
    rw [pow_zero,one_mul]
    exact_mod_cast (card_filter_le X.powerset _).trans_eq (card_powerset X)
  | succ n ih =>
    rw [Nat.succ_mul] at hn
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Y.card by omega)
    obtain ⟨Z,hz,hc,hd⟩ := trim h Y y
    have hh := ih (X \ F y) Z (by omega)
    have hy' := one_step ((card_le_card inter_subset_right).trans (h.row y) :
      (X ∩ F y).card ≤ a)
    have hsplit := Nat.cast_le (α := ℝ) |>.mpr (split_count (X := X) hy hz hd)
    rw [Nat.cast_mul] at hsplit
    refine hsplit.trans ((mul_le_mul hy' hh (by positivity)
      (mul_nonneg (rate_nonneg a) (by positivity))).trans_eq ?_)
    rw [pow_succ,← card_inter_add_card_sdiff X (F y),pow_add]
    ring

private lemma rate_pow (a : ℕ) : rate a ^ (2^a) ≤ 1/(2:ℝ) := by
  let b := 1/(2:ℝ)^a
  have hp : 0 ≤ b := by unfold b; positivity
  have hb : (2:ℝ) ≤ (1+b)^(2^a:ℕ) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ b) (2^a))
    unfold b
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_one_div,div_self (by positivity)]
    norm_num
  have hc : rate a * (1+b) ≤ 1 := by
    change (1-b)*(1+b) ≤ 1
    nlinarith [sq_nonneg b]
  have hd := pow_le_pow_left₀ (mul_nonneg (rate_nonneg a) (by positivity : 0 ≤ 1+b)) hc (2^a)
  rw [mul_pow,one_pow] at hd
  exact (le_div_iff₀ (by norm_num)).mpr
    ((mul_le_mul_of_nonneg_left hb (pow_nonneg (rate_nonneg a) _)).trans hd)

def countFactor (a : ℕ) : ℕ := 2^a * 20 * (a*a+1)

lemma blocked_small (h : Degrees F a) (q : ℕ) (X Y : Finset ℕ)
    (hy : countFactor a * q ≤ Y.card) :
    ((blocked F X Y).card:ℝ) ≤ (1/2:ℝ)^(20*q) * 2^X.card := by
  have h₁ : (2^a*(20*q))*(a*a+1) ≤ Y.card := by
    rw [show 2^a*(20*q)*(a*a+1) = countFactor a * q by unfold countFactor; ring]
    exact hy
  refine (blocked_bound h _ X Y h₁).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (rate_nonneg a) _) (rate_pow a) _

end
end GS03
