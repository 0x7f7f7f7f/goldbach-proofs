import Conjectures.TriangleLogSaving.Hd03.WalkSetup
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Conjectures.TriangleLogSaving.Hd03.Spectral
import Conjectures.TriangleLogSaving.Hd03.Arcs

-- ArcPairs
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Arc

variable {S : Finset ℕ} {Y X h d : ℕ}

def pairs (S : Finset ℕ) (d : ℕ) := (S ×ˢ S).filter fun v => Nat.dist v.1 v.2 = d

theorem pairs_bound (hs : ∀ a ∈ S, 1 ≤ a ∧ a ≤ 4*X ∧ h ∣ a)
    (d : ℕ) : (pairs S d).card * h ≤ 8*X := by
  let tag := fun v : ℕ × ℕ => (v.1/h,if v.1 ≤ v.2 then (0:ℕ) else 1)
  have obs (z) (hz : z ∈ pairs S d) :
      z.1/h*h = z.1 ∧ 1 ≤ z.1 ∧ z.1 ≤ 4*X ∧ Nat.dist z.1 z.2 = d := by
    have k := hs _ (mem_product.mp (mem_filter.mp hz).1).1
    exact ⟨Nat.div_mul_cancel k.2.2,k.1,k.2.1,(mem_filter.mp hz).2⟩
  have hc : (pairs S d).card ≤ (Icc 1 (4*X/h) ×ˢ range 2).card := by
    apply card_le_card_of_injOn tag
    · intro z hz
      obtain ⟨he,h1,h2,_⟩ := obs z hz
      have hp : 1 ≤ z.1/h := by
        by_contra! he'
        rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ he'),zero_mul] at he
        omega
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp,Nat.div_le_div_right h2⟩,
        mem_range.mpr (by unfold tag; dsimp; split <;> decide)⟩
    · intro z hz u hu he
      obtain ⟨ha,_,_,hh⟩ := obs z hz
      obtain ⟨hb,_,_,hg⟩ := obs u hu
      obtain ⟨hc,hd⟩ := Prod.mk.inj he
      have hj : z.1 = u.1 := ha.symm.trans ((congrArg (·*h) hc).trans hb)
      unfold Nat.dist at hh hg
      exact Prod.ext hj (by split_ifs at hd <;> omega)
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range] at hc
  calc
    _ ≤ 4*X/h*2*h := Nat.mul_le_mul_right _ hc
    _ = 2*(4*X/h*h) := by ring
    _ ≤ 2*(4*X) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = _ := by ring

theorem pairs_dvd (hs : ∀ a ∈ S, h ∣ a) (hn : (pairs S d).Nonempty) : h ∣ d := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨hm,rfl⟩ := mem_filter.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  exact dvd_add (Nat.dvd_sub (hs _ ha) (hs _ hb)) (Nat.dvd_sub (hs _ hb) (hs _ ha))

theorem gather (f : ℕ → ℕ) (S : Finset ℕ) (Z X d : ℕ)
    (hs : ∀ a ∈ S, 1 ≤ a ∧ a ≤ 4*X ∧ f a ∣ a) :
    (∑ h ∈ Icc 1 Z, (h:ℝ)*((pairs (S.filter fun a => f a = h) d).card:ℝ)) ≤
      8*X*(if d = 0 then (Z:ℝ) else d.divisors.card) := by
  let g := fun h : ℕ => (h:ℝ)*((pairs (S.filter fun a => f a = h) d).card:ℝ)
  have hh (h : ℕ) (a) (ha : a ∈ S.filter fun a => f a = h) :
      1 ≤ a ∧ a ≤ 4*X ∧ h ∣ a := by
    obtain ⟨ha₀,rfl⟩ := mem_filter.mp ha
    exact hs a ha₀
  have hu (h : ℕ) : g h ≤ 8*X := by
    unfold g
    rw [mul_comm]
    exact_mod_cast pairs_bound (hh h) d
  by_cases hd : d = 0
  · refine (sum_le_sum (s := Icc 1 Z) (fun h _ => hu h)).trans ?_
    simp [hd,Nat.card_Icc,mul_comm]
  let T := (Icc 1 Z) ∩ d.divisors
  have he : (∑ h ∈ Icc 1 Z, g h) = ∑ h ∈ T, g h := by
    symm
    refine sum_subset inter_subset_left (fun i hi hn => ?_)
    have hz : ¬(pairs (S.filter fun a => f a = i) d).Nonempty :=
      fun hm => hn (mem_inter.mpr ⟨hi,Nat.mem_divisors.mpr
        ⟨pairs_dvd (fun a ha => (hh i a ha).2.2) hm,hd⟩⟩)
    simp [g,not_nonempty_iff_eq_empty.mp hz]
  refine he.le.trans ((sum_le_sum fun h _ => hu h).trans ?_)
  rw [ite_eq_right hd,sum_const,nsmul_eq_mul,mul_comm]
  have ht : (T.card:ℝ) ≤ d.divisors.card := by
    exact_mod_cast card_le_card (show T ⊆ d.divisors from inter_subset_right)
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end HD03.Arc
end
end

-- ArcMass
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Arc

open scoped ComplexConjugate

variable {P : ℕ} [Fact P.Prime]

variable {X R B : ℕ} {i : ZMod P}

theorem total_kern {L : ℕ} (hX : 0 < X) (hR : 0 < R) (hr : R ≤ X)
    (hb : R^3 ≤ B) (hp : 32*X^3 ≤ P) (hu : P ≤ 64*X^3) (hn : ¬ Major B i) :
    (∑ d ∈ Icc 1 (4*X), kern i L d)*R ≤ 5*X*L + 4*X*(64*(X:ℝ)^2) := by
  let A := Icc 1 (4*X)
  have h (d : ℕ) : kern i L d * (R:ℝ) ≤
      (if Close X R i d then (L:ℝ)*R else 0) + 64*(X:ℝ)^2 := by
    split
    · exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (kern_le _ _ _) (by positivity)) (by positivity)
    next he => rw [zero_add]; exact geom hX hu i d L he
  rw [sum_mul]
  refine (sum_le_sum (fun d (_ : d ∈ A) => h d)).trans ?_
  rw [sum_add_distrib, ← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hh : ((hits X R i).card:ℝ)*R ≤ 5*(X:ℝ) := by exact_mod_cast hits_bound hX hR hr hb hp hn
  have hc : (A.card:ℝ) = 4*X := by simp [A,Nat.card_Icc]
  rw [hc]
  refine add_le_add ?_ le_rfl
  change ((hits X R i).card:ℝ)*((L:ℝ)*R) ≤ _
  linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg L)]

theorem fib (S : Finset ℕ) (hs : ∀ a ∈ S, a ≤ 4*X) (f : ℕ → ℝ) :
    (∑ z ∈ S ×ˢ S, f (Nat.dist z.1 z.2)) =
      ∑ d ∈ Icc 0 (4*X), ((pairs S d).card:ℝ)*f d := by
  let D := fun z : ℕ × ℕ => Nat.dist z.1 z.2
  have hd : (↑(S ×ˢ S) : Set (ℕ × ℕ)).MapsTo D ↑(Icc 0 (4*X)) := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    have h1 := hs _ ha
    have h2 := hs _ hb
    exact mem_Icc.mpr ⟨Nat.zero_le _, by unfold D Nat.dist; omega⟩
  rw [← sum_fiberwise_of_maps_to hd]
  apply sum_congr rfl
  intro d _
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl (fun z hz => congrArg f (mem_filter.mp hz).2)

def part (S : Finset ℕ) (f : ℕ → ℕ) (h : ℕ) := S.filter fun a => f a = h

theorem slice {S : Finset ℕ} {f : ℕ → ℕ} {w : ℕ → ℝ} (i : ZMod P) (Z L : ℕ)
    (hs : ∀ a ∈ S, 1 ≤ a ∧ a ≤ 4*X ∧ f a ∣ a) (hw : ∀ a ∈ S, |w a| ≤ 1) :
    (∑ h ∈ Icc 1 Z, (h:ℝ)*∑ p ∈ range L, ‖amp (part S f h) (p*·) w i‖^2) ≤
    ∑ d ∈ Icc 0 (4*X), (8*(X:ℝ)*(if d = 0 then (Z:ℝ) else d.divisors.card))*kern i L d := by
  have hh (h : ℕ) :
      (h:ℝ)*(∑ p ∈ range L, ‖amp (part S f h) (p*·) w i‖^2) ≤
      ∑ d ∈ Icc 0 (4*X), (h:ℝ)*((pairs (part S f h) d).card:ℝ)*kern i L d := by
    have h0 (a) (ha : a ∈ part S f h) : a ∈ S := (mem_filter.mp ha).1
    have h1 := local_square (part S f h) w (fun a ha => hw a (h0 a ha)) i L
    rw [fib _ (fun a ha => (hs a (h0 a ha)).2.1)] at h1
    simp_rw [mul_assoc]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine (sum_le_sum fun h _ => hh h).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (gather f S Z X d hs) (norm_nonneg _)

end HD03.Arc
end
end

-- ArcMinor
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Arc

open scoped ComplexConjugate

variable {P : ℕ} [Fact P.Prime]

variable {X R B : ℕ} {i : ZMod P}
variable {L Y Z : ℕ}

private theorem mass_est (X Y Z R L : ℝ) (x : 0 ≤ X) (y : 100 ≤ Y) (_z : 0 ≤ Z)
    (_r : 0 ≤ R) (l : 0 ≤ L) (L' : L ≤ 2*X^2*Y^6) (z' : Z*R ≤ X) :
    8*X*Z*L*R + 8*X*Y*(5*X*L+4*X*(64*X^2)) ≤ X^4 * Y^10 := by
  have y0 : 1 ≤ Y := by linarith
  have yn := zero_le_one.trans y0
  have y3 : (3000:ℝ) ≤ Y^3 := by
    have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) y 3
    norm_num at hl
    linarith
  calc
    _ = 8*X*(Z*R)*L + 8*X*Y*(5*X*L+4*X*(64*X^2)) := by ring
    _ ≤ 8*X*X*(2*X^2*Y^6) + 8*X*Y*(5*X*(2*X^2*Y^6)+4*X*(64*X^2)) := by gcongr
    _ = 16*X^4*Y^6+80*X^4*Y^7+2048*X^4*Y := by ring
    _ ≤ 16*X^4*Y^7+80*X^4*Y^7+2048*X^4*Y^7 := by
      have hy : Y ≤ Y^7 := le_self_pow₀ y0 (by decide)
      have hv : Y^6 ≤ Y^7 := pow_le_pow_right₀ y0 (by decide)
      gcongr
    _ ≤ X^4*Y^7*Y^3 := by
      have hu := mul_le_mul_of_nonneg_left y3 (show 0 ≤ X^4*Y^7 by positivity)
      linarith [show 0 ≤ X^4*Y^7 by positivity]
    _ = _ := by ring

theorem minor {S : Finset ℕ} {f : ℕ → ℕ} {w : ℕ → ℝ}
    (hX : 0 < X) (hy : 100 ≤ Y) (hR : 0 < R) (hr : R ≤ X) (hz : Z*R ≤ X)
    (hb : R^3 ≤ B) (hp : 32*X^3 ≤ P) (hu : P ≤ 64*X^3) (hn : ¬ Major B i)
    (hl : L ≤ 2*X^2*Y^6)
    (ht : ∀ d ≤ 4*X, d.divisors.card ≤ Y)
    (hs : ∀ a ∈ S, 1 ≤ a ∧ a ≤ 4*X ∧ f a ∣ a) (hw : ∀ a ∈ S, |w a| ≤ 1) :
    (∑ h ∈ Icc 1 Z, (h:ℝ)*∑ p ∈ range L, ‖amp (part S f h) (p*·) w i‖^2)*R ≤
      (X:ℝ)^4 * (Y:ℝ)^10 := by
  have hc : Icc 0 (4*X) = insert 0 (Icc 1 (4*X)) := by
    ext a
    simp only [mem_Icc,mem_insert]
    omega
  have hh := slice i Z L hs hw
  rw [hc,sum_insert (by simp),ite_eq_left rfl] at hh
  have hd (d) (hd : d ∈ Icc 1 (4*X)) :
      8*(X:ℝ)*(if d = 0 then (Z:ℝ) else d.divisors.card)*kern i L d ≤
      8*(X:ℝ)*Y*kern i L d := by
    rw [ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hd).1)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ht d (mem_Icc.mp hd).2)
        (by positivity)) (norm_nonneg _)
  have hsum := sum_le_sum hd
  rw [← mul_sum] at hsum
  have hs' := hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (kern_le _ _ _) (by positivity)) hsum)
  refine (mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg R)).trans ?_
  rw [add_mul,mul_assoc (8*(X:ℝ)*Y)]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (total_kern hX hR hr hb hp hu hn) (show (0:ℝ) ≤ 8*(X:ℝ)*Y by positivity))).trans ?_
  exact mass_est X Y Z R L (by positivity) (by exact_mod_cast hy) (by positivity)
    (by positivity) (by positivity) (by exact_mod_cast hl) (by exact_mod_cast hz)

end HD03.Arc
end
end
