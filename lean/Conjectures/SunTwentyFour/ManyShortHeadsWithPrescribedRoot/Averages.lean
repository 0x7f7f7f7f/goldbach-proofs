import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Moments
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Border
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Spectrum

open Finset
noncomputable section
namespace Heads

lemma many_sets {ι : Type} (s : Finset ι) (F : ι → Finset ℕ) (C : ℝ)
    (h : ∀ i ∈ s, ((F i).card:ℝ) ≤ C) :
    ((s.biUnion F).card:ℝ) ≤ (s.card:ℝ)*C := by
  have h' := card_biUnion_le (s:=s) (t:=F)
  calc
    _ ≤ ((∑ i ∈ s, (F i).card : ℕ):ℝ) := by exact_mod_cast h'
    _ = ∑ i ∈ s, ((F i).card:ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _i ∈ s, C := sum_le_sum h
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private lemma mark (X : ℕ) (f : ℕ → ℝ) (y : ℝ)
    (hf : ∀ n, 0 ≤ f n) :
    (((Icc 1 X).filter (fun n => y < f n)).card:ℝ)*y ≤ ∑ n ∈ Icc 1 X, f n := by
  let A := (Icc 1 X).filter (fun n => y < f n)
  calc
    _ = ∑ _n ∈ A, y := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ n ∈ A, f n := sum_le_sum fun _ hn => (mem_filter.mp hn).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hf n)

def fringe (P : ℕ → ℕ) (v X H k T : ℕ) :=
  (Icc 1 X).filter (fun n => (T:ℝ)/(2*H) < ∑ j ∈ range T, border k v (P j) n)

def dense (P : ℕ → ℕ) (X A H T : ℕ) :=
  (Icc 1 X).filter (fun n => (T:ℝ)*H^(A+3) < ∑ j ∈ range T, W (n-P j)^2)

lemma dense_le (P : ℕ → ℕ) (X A H T : ℕ) (ht : 1 ≤ T) (hH : 1 ≤ H)
    (hx : 1 ≤ X) (hh : 1+Real.log X ≤ (H:ℝ)) :
    ((dense P X A H T).card:ℝ) ≤ (X:ℝ)/H^A := by
  apply le_of_mul_le_mul_right _ (show 0 < (T:ℝ)*H^(A+3) by positivity)
  calc
    _ ≤ _ := mark X (fun n => ∑ j ∈ range T, W (n-P j)^2) _
      (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := sq_total P T X H hx hh
    _ = _ := by rw [pow_add]; field_simp

lemma fringe_le (P : ℕ → ℕ) (v X A H k T : ℕ) (ht : 1 ≤ T) (hH : 1 ≤ H)
    (hv : v ∈ Icc 1 8) (hk : 1 ≤ k) (hk' : k * H^(A+5) ≤ Nat.sqrt X) :
    ((fringe P v X H k T).card:ℝ) ≤ 140 * (X:ℝ)/H^A := by
  have hx : (Nat.sqrt X:ℝ)^2 ≤ X := by rw [sq]; exact_mod_cast (Nat.le_sqrt.mp (le_refl (Nat.sqrt X)))
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have h1 : (k:ℝ) * H^(A+1) ≤ Nat.sqrt X := by
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (show A+1 ≤ A+5 by omega)) (Nat.cast_nonneg (α:=ℝ) k)
    exact h2.trans (by exact_mod_cast hk')
  have h2 : (Nat.sqrt X:ℝ) * (k * (H:ℝ)^(A+1)) ≤ X :=
    (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans (by rwa [←sq])
  apply le_of_mul_le_mul_right _ (show 0 < (T:ℝ)/(2*H) by positivity)
  calc
    _ ≤ _ := mark X (fun n => ∑ j ∈ range T, border k v (P j) n) _
      (fun _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)
    _ = _ := sum_comm
    _ ≤ ∑ _j ∈ range T, 70 * (Nat.sqrt X:ℝ) * k := sum_le_sum fun j _ =>
      border_total X k v (P j) hk (mem_Icc.mp hv).1 (mem_Icc.mp hv).2
    _ = 140 * ((Nat.sqrt X:ℝ) * (k * (H:ℝ)^(A+1))) / H^A * (T/(2*(H:ℝ))) := by
      rw [sum_const,nsmul_eq_mul,card_range,pow_succ]; field_simp; ring
    _ ≤ _ := by gcongr
