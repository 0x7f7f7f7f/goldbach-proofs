import Conjectures.TriangleLogSaving.Hd01.Kernel
import Mathlib.Tactic.LinearCombination
import Conjectures.TriangleLogSaving.Hd01.Selection
import Conjectures.TriangleLogSaving.Hd01.Factors
import Mathlib.Tactic.Ring

-- FreqException
section
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

namespace Freq
open scoped Classical

def loc (z : ℕ) (u : ZMod P × ZMod P) : ZMod P :=
  ((z : ZMod P) + 2) * (((z : ZMod P) - 1)*u.1 + (z : ZMod P)*u.2)

theorem necessary (Z z : ℕ) (hz : 1 ≤ z) (hz' : z ≤ 2*Z) (i j : ZMod P)
    (h : (hit Z z i j).Nonempty) : Short (10*Z^2) (loc z (i,j)) := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨hl,hr⟩ := (mem_filter.mp hm).2
  unfold left at hl
  unfold right at hr
  have he := (hr.scale z).sub (hl.scale (z-1))
  rw [Nat.cast_sub hz, Nat.cast_one] at he
  have hle : z*(3*Z)+(z-1)*(2*Z) ≤ 10*Z^2 := by
    have h1 := Nat.mul_le_mul_right (3*Z) hz'
    have h2 := Nat.mul_le_mul_right (2*Z) ((Nat.sub_le z 1).trans hz')
    nlinarith
  have h := he.mono hle
  convert h using 1
  unfold loc
  dsimp
  ring

private theorem cast_distinct (z z' : ℕ) (hz : z < P) (hz' : z' < P) (hne : z ≠ z') :
    (z : ZMod P) ≠ (z' : ZMod P) := by
  rw [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hz']
  exact hne

private theorem pair_inj (z z' : ℕ) (hz : z+2 < P) (hz' : z'+2 < P) (hn : z ≠ z') :
    Function.Injective (fun u : ZMod P × ZMod P => (loc z u,loc z' u)) := by
  have hz0 : (z : ZMod P)+2 ≠ 0 := by
    simpa using cast_distinct (z+2) 0 hz (by omega) (by omega)
  have hz0' : (z' : ZMod P)+2 ≠ 0 := by
    simpa using cast_distinct (z'+2) 0 hz' (by omega) (by omega)
  have hd : (z : ZMod P) - (z' : ZMod P) ≠ 0 :=
    sub_ne_zero.mpr (cast_distinct z z' (by omega) (by omega) hn)
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [Prod.mk.injEq, loc] at h
  have h1 := mul_left_cancel₀ hz0 h.1
  have h2 := mul_left_cancel₀ hz0' h.2
  have hsum : a+b=c+d := by
    apply mul_left_cancel₀ hd
    linear_combination h1 - h2
  have ha : a=c := by
    linear_combination (z : ZMod P) * hsum - h1
  have hb : b=d := by rw [ha] at hsum; exact add_left_cancel hsum
  exact Prod.ext ha hb

def excPart (Z : ℕ) (p : ℕ × ℕ) : Finset (ZMod P × ZMod P) :=
  univ.filter fun u => p.1 ≠ p.2 ∧ Short (10*Z^2) (loc p.1 u) ∧ Short (10*Z^2) (loc p.2 u)

def exceptional (Z : ℕ) (S : Finset ℕ) : Finset (ZMod P × ZMod P) :=
  (S ×ˢ S).biUnion (excPart Z)

private theorem card_excPart (Z z z' : ℕ) (hz : z+2 < P) (hz' : z'+2 < P) :
    (excPart (P := P) Z (z,z')).card ≤ (20*Z^2+1)^2 := by
  by_cases hn : z = z'
  · simp [excPart, hn]
  let A := Icc (-((10*Z^2 : ℕ) : ℤ)) ((10*Z^2 : ℕ) : ℤ)
  let B := A.image (fun t : ℤ => (t : ZMod P))
  have hB : B.card ≤ 20*Z^2+1 := by
    refine card_image_le.trans ?_
    rw [Int.card_Icc]
    omega
  have hm (u : ZMod P) (hu : Short (10*Z^2) u) : u ∈ B := by
    obtain ⟨t,ht,he⟩ := hu
    exact mem_image.mpr ⟨t, mem_Icc.mpr (abs_le.mp ht), he⟩
  have hcard : (excPart (P := P) Z (z,z')).card ≤ (B ×ˢ B : Finset (ZMod P × ZMod P)).card := by
    refine card_le_card_of_injOn _ ?_ (pair_inj z z' hz hz' hn).injOn
    intro u hu
    obtain ⟨_,h1,h2⟩ := (mem_filter.mp hu).2
    exact mem_product.mpr ⟨hm _ h1,hm _ h2⟩
  refine hcard.trans ?_
  rw [card_product, sq (20*Z^2+1)]
  exact Nat.mul_le_mul hB hB

theorem exceptional_card (Z : ℕ) (S : Finset ℕ) (hZ : 1 ≤ Z) (hP : 40*Z^2 < P)
    (hs : ∀ z ∈ S, Z ≤ z ∧ z ≤ 2*Z) :
    (exceptional (P := P) Z S).card ≤ S.card^2 * (20*Z^2+1)^2 := by
  have hp (z : ℕ) (hz : z ∈ S) : z + 2 < P := by
    have := (hs z hz).2
    nlinarith
  rw [sq S.card, ← card_product]
  apply card_biUnion_le_card_mul
  rintro ⟨z,z'⟩ h
  exact card_excPart Z z z' (hp _ (mem_product.mp h).1) (hp _ (mem_product.mp h).2)

theorem sum_card_hit (Z : ℕ) (S : Finset ℕ) (hZ : 1 ≤ Z) (hP : 40*Z^2 < P)
    (hs : ∀ z ∈ S, Z ≤ z ∧ z ≤ 2*Z) (i j : ZMod P) :
    (∑ z ∈ S, ((hit Z z i j).card : ℝ)) ≤
      10 + if (i,j) ∈ exceptional Z S then (S.card : ℝ)*10 else 0 := by
  have hc (z : ℕ) (hz : z ∈ S) : ((hit Z z i j).card : ℝ) ≤ 10 := by
    exact_mod_cast card_hit Z z hZ hP (hs z hz) i j
  by_cases he : (i,j) ∈ exceptional Z S
  · rw [ite_eq_left he]
    refine (sum_le_sum hc).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact le_add_of_nonneg_left (by norm_num)
  rw [ite_eq_right he, add_zero]
  by_cases hv : ∃ z ∈ S, (hit Z z i j).Nonempty
  · obtain ⟨z,hz,hv⟩ := hv
    rw [sum_eq_single_of_mem z hz]
    · exact hc z hz
    intro z' hz' hne
    have hemp : hit Z z' i j = ∅ := by
      by_contra! hu
      apply he
      refine mem_biUnion.mpr ⟨(z',z),mem_product.mpr ⟨hz',hz⟩,mem_filter.mpr ⟨mem_univ _,hne,?_,?_⟩⟩
      · exact necessary Z z' (hZ.trans (hs z' hz').1) (hs z' hz').2 i j hu
      · exact necessary Z z (hZ.trans (hs z hz).1) (hs z hz).2 i j hv
    simp [hemp]
  · have hzero (z : ℕ) (hz : z ∈ S) : hit Z z i j = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun hm => hv ⟨z,hz,hm⟩)
    rw [sum_eq_zero (fun z hz => by simp [hzero z hz])]
    norm_num

end Freq

end HD01
end
end

-- FreqCollect
section
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

namespace Freq
open scoped Classical

theorem sum_energies (Z : ℕ) (S : Finset ℕ) (hZ : 1 ≤ Z) (hP : 40*Z^2 < P)
    (hs : ∀ z ∈ S, Z ≤ z ∧ z ≤ 2*Z) (A B : ZMod P → ℝ)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ j, 0 ≤ B j)
    (hA : (∑ i, A i) ≤ 1) (hB : (∑ j, B j) ≤ 1) :
    (∑ z ∈ S, ∑ i, ∑ j, ((hit Z z i j).card : ℝ) * (A i * B j)) ≤
      10 + (S.card : ℝ)*10 * ∑ u ∈ exceptional Z S, A u.1 * B u.2 := by
  let W (u : ZMod P × ZMod P) := A u.1 * B u.2
  have hw (u : ZMod P × ZMod P) : 0 ≤ W u := mul_nonneg (ha _) (hb _)
  have hsum : (∑ u, W u) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp only [W, ← Finset.mul_sum, ← Finset.sum_mul]
    exact (mul_le_mul hA hB (sum_nonneg fun j _ => hb j) zero_le_one).trans_eq (one_mul _)
  have ht (z : ℕ) :
      (∑ i, ∑ j, ((hit Z z i j).card : ℝ) * (A i * B j)) =
      ∑ u, ((hit Z z u.1 u.2).card : ℝ) * W u := by
    rw [Fintype.sum_prod_type]
  simp_rw [ht]
  rw [sum_comm]
  calc
    _ ≤ ∑ u, (10 + if u ∈ exceptional Z S then (S.card : ℝ)*10 else 0) * W u := by
      refine sum_le_sum fun u _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_card_hit Z S hZ hP hs u.1 u.2) (hw u)
    _ = 10 * (∑ u, W u) + (S.card : ℝ)*10 * ∑ u ∈ exceptional Z S, W u := by
      simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter]
      rw [Finset.mul_sum]
    _ ≤ _ := add_le_add_left (mul_le_of_le_one_right (by norm_num) hsum) _

def amp (H : ZMod P → ℝ) (a d i : ZMod P) : ℝ :=
  ‖coeff (delta H (a*d)) i‖ ^ 2

theorem amp_nonneg (H : ZMod P → ℝ) (a d i : ZMod P) : 0 ≤ amp H a d i :=
  sq_nonneg _

theorem amp_le_one (H : ZMod P → ℝ) (hH : ∀ x, |H x| ≤ 1) (a d i : ZMod P) :
    amp H a d i ≤ 1 := by
  exact (single_le_sum (f := amp H a d) (fun j _ => amp_nonneg _ _ _ j) (mem_univ i)).trans
    (delta_energy H hH (a*d))

theorem amp_pair_le (H K : ZMod P → ℝ)
    (hH : ∀ x, |H x| ≤ 1) (hK : ∀ x, |K x| ≤ 1)
    (η : ℝ) (hη : (∀ i, ‖coeff H i‖ ≤ η) ∨ (∀ i, ‖coeff K i‖ ≤ η))
    (h2 : (2 : ZMod P) ≠ 0) (h3 : (3 : ZMod P) ≠ 0) (i j : ZMod P) :
    (𝔼 d, amp H 3 d i * amp K 2 d j) ≤ η^2 := by
  rcases hη with he | he
  · refine le_trans ?_ (coeff_delta_small H hH η he 3 i h3)
    exact expect_le_expect fun d _ => mul_le_of_le_one_right (amp_nonneg H 3 d i)
      (amp_le_one K hK 2 d j)
  · refine le_trans ?_ (coeff_delta_small K hK η he 2 j h2)
    exact expect_le_expect fun d _ => mul_le_of_le_one_left (amp_nonneg K 2 d j)
      (amp_le_one H hH 3 d i)

end Freq

end HD01
end
end

-- FreqPurity
section
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

open Freq

theorem purity_sum_le (Z : ℕ) (S : Finset ℕ) (hZ : 1 ≤ Z) (hP : 40 * Z^2 < P)
    (hs : ∀ z ∈ S, Z ≤ z ∧ z ≤ 2*Z) (H K : ZMod P → ℝ)
    (hH : ∀ x, |H x| ≤ 1) (hK : ∀ x, |K x| ≤ 1) (η : ℝ)
    (hη : (∀ i, ‖coeff H i‖ ≤ η) ∨ (∀ i, ‖coeff K i‖ ≤ η)) :
    (∑ z ∈ S, box (kernel Z) (form H K z)) ≤
      10 + (S.card : ℝ)*10*(S.card : ℝ)^2*(20*(Z : ℝ)^2+1)^2*η^2 := by
  have hp : 3 < P := by nlinarith
  have hpz : Z ≤ P := by nlinarith
  have h2 : (2 : ZMod P) ≠ 0 := by
    have hx : ((2 : ℕ) : ZMod P) ≠ 0 := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
      omega
    simpa using hx
  have h3 : (3 : ZMod P) ≠ 0 := by
    have hx : ((3 : ℕ) : ZMod P) ≠ 0 := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hp, ZMod.val_zero] at this
      omega
    simpa using hx
  let E : Finset (ZMod P × ZMod P) := exceptional Z S
  have hsum (d : ZMod P) :
      (∑ z ∈ S, ∑ m, ‖coeff (mix Z z (delta H (3*d)) (delta K (2*d))) m‖^2) ≤
      10 + (S.card : ℝ)*10 * ∑ u ∈ E, amp H 3 d u.1 * amp K 2 d u.2 := by
    refine (sum_le_sum fun z _ => proj_energy Z z hZ hpz h2 h3
      (delta H (3*d)) (delta K (2*d))).trans ?_
    exact sum_energies Z S hZ hP hs (amp H 3 d) (amp K 2 d)
      (amp_nonneg H 3 d) (amp_nonneg K 2 d) (delta_energy H hH _) (delta_energy K hK _)
  have havg :
      (𝔼 d : ZMod P, ∑ u ∈ E, amp H 3 d u.1 * amp K 2 d u.2) ≤
        (E.card : ℝ)*η^2 := by
    rw [expect_sum_comm]
    refine (sum_le_sum fun u _ => amp_pair_le H K hH hK η hη h2 h3 u.1 u.2).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
  have hcard : (E.card : ℝ) ≤ (S.card : ℝ)^2 * (20*(Z : ℝ)^2+1)^2 := by
    exact_mod_cast exceptional_card Z S hZ hP hs
  simp_rw [box_eq_mix]
  rw [← expect_sum_comm]
  refine (expect_le_expect fun d _ => hsum d).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
  have hle := mul_le_mul_of_nonneg_left
    (havg.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)))
    (show 0 ≤ (S.card : ℝ)*10 by positivity)
  exact (add_le_add_right hle 10).trans_eq (by ring)

end HD01
end
end

-- TransferMixing
section
/-!
The main term and the two centered terms. The progression is fixed first,
then the two summed errors become small as the scale tends to infinity.
-/

open Filter Finset
open scoped BigOperators

noncomputable section
namespace HD01

open Transfer

theorem mixing (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ᶠ Y : ℕ in atTop,
    let Z := k ^ 16
    ∀ (P : ℕ) [Fact P.Prime], 100 * Y ^ 2000 < P →
    ∀ (F G H K ν : ZMod P → ℝ),
      (∀ x, 0 ≤ F x ∧ F x ≤ 4 * ν x) →
      (∀ x, 0 ≤ G x ∧ G x ≤ 4 * (kernel Z x * ν x)) →
      (∀ x, 0 ≤ H x ∧ H x ≤ 1) →
      (∀ x, 0 ≤ K x ∧ K x ≤ 1) →
      (∀ x, 0 ≤ ν x ∧ ν x ≤ 10 ^ 14 * Real.log Y) →
      c ≤ (𝔼 x, F x) → (𝔼 x, F x) ≤ 4 →
      c ≤ (𝔼 x, G x) → (𝔼 x, G x) ≤ 4 →
      c ≤ (𝔼 x, H x) → c ≤ (𝔼 x, K x) →
      (∀ i, ‖coeff (fun x => H x - (𝔼 t, H t)) i‖ ≤ 1000 / (Y : ℝ)) →
      (∀ i, ‖coeff (fun x => K x - (𝔼 t, K t)) i‖ ≤ 1000 / (Y : ℝ)) →
      cube (fun x => ν x - 1) ≤ (1 / (Y : ℝ) ^ 4) ^ 8 →
      cube (fun x => kernel Z x * (ν x - 1)) ≤ (1 / (Y : ℝ) ^ 4) ^ 8 →
      ∃ z : ℕ, Z ≤ z ∧ z ≤ 2 * Z ∧ z % 4 = 1 ∧ c ^ 4 / 2 ≤ count4 F G (form H K z) := by
  obtain ⟨k, hk, S, hs, hsize⟩ := many_slopes c hc
  let Z := k ^ 16
  have hZ : 2 ≤ Z := hk.trans (Nat.le_self_pow (by decide) _)
  have hz₁ : 1 ≤ Z := le_trans (by decide) hZ
  have hS (z : ℕ) (hz : z ∈ S) : Z ≤ z ∧ z ≤ 2 * Z := ⟨(hs z hz).1, (hs z hz).2.1⟩
  refine ⟨k, hk, ?_⟩
  filter_upwards [ample_scale S.card Z] with Y hscale
  obtain ⟨hbound, hB, ht, hf⟩ := hscale
  intro Z' P inst hp F G H K ν hF hG hH hK hν hcF heF hcG heG hcH hcK hcoeffH hcoeffK hu hv
  have hP : 40 * Z ^ 2 < P := lt_of_le_of_lt hbound hp
  have he : 0 ≤ 1 / (Y : ℝ) ^ 4 := div_nonneg (hc.le.trans hc') (by positivity)
  have hm := moment_bound Z S hZ hP hS hB he hF hG heF heG hν hu hv ht
  have hbox (A B : ZMod P → ℝ) (hA : ∀ x, |A x| ≤ 1) (hB' : ∀ x, |B x| ≤ 1)
      (hsmall : (∀ i, ‖coeff A i‖ ≤ 1000 / (Y : ℝ)) ∨
        (∀ i, ‖coeff B i‖ ≤ 1000 / (Y : ℝ))) :
      (∑ z ∈ S, box (kernel Z) (form A B z)) ≤ 11 := by
    refine (purity_sum_le Z S hz₁ hP hS A B hA hB' _ hsmall).trans ?_
    exact (add_le_add le_rfl hf).trans (by norm_num : (10 : ℝ) + 1 ≤ 11)
  have h₁ := center_unit hH
  have h₂ (x : ZMod P) : |K x| ≤ 1 := (abs_of_nonneg (hK x).1).trans_le (hK x).2
  have h₃ (_ : ZMod P) : |𝔼 x, H x| ≤ 1 :=
    (abs_of_nonneg (mean_unit hH).1).trans_le (mean_unit hH).2
  have h₄ := center_unit hK
  have hleft := hm (centered H) K h₁ h₂ (hbox _ _ h₁ h₂ (Or.inl hcoeffH))
  have hright := hm (fun _ => 𝔼 x, H x) (centered K) h₃ h₄ (hbox _ _ h₃ h₄ (Or.inr hcoeffK))
  obtain ⟨z, hz, hcount⟩ := select_count F G H K hc hcF hcG hcH hcK S hsize hleft hright
  exact ⟨z, (hs z hz).1, (hs z hz).2.1, (hs z hz).2.2, hcount⟩

end HD01
end
end

-- TransferSupport
section
/-!
Recover the number of positive-weight pairs from the normalized average.
The two sparse weights cost at most one inverse mass each.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace HD01

def survivors {P : ℕ} [Fact P.Prime] (F G H K : ZMod P → ℝ) (z : ZMod P) :
    Finset (ZMod P × ZMod P) :=
  univ.filter fun v => 0 < F v.1 ∧ 0 < G v.2 ∧
    0 < H (3 * v.1 + (z - 1) * v.2) ∧ 0 < K (2 * v.1 + z * v.2)

variable {P : ℕ} [Fact P.Prime]

private theorem total_count (F G : ZMod P → ℝ) (A : ZMod P → ZMod P → ℝ) :
    (P : ℝ) ^ 2 * count4 F G A =
      ∑ v : ZMod P × ZMod P, F v.1 * G v.2 * A v.1 v.2 := by
  let w (v : ZMod P × ZMod P) := F v.1 * G v.2 * A v.1 v.2
  have hav : count4 F G A = 𝔼 v, w v := by
    rw [← univ_product_univ, expect_product]
    rfl
  have h := Fintype.card_mul_expect w
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, ← sq] at h
  rw [hav]
  exact h

private theorem support_term {a b d e L Z : ℝ} (ha : 0 ≤ a ∧ a ≤ L) (hb : 0 ≤ b ∧ b ≤ Z * L)
    (hd : 0 ≤ d ∧ d ≤ 1) (he : 0 ≤ e ∧ e ≤ 1) :
    a * b * (d * e) ≤ if 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < e then L * (Z * L) else 0 := by
  split
  · have hde : d * e ≤ 1 := (mul_le_mul hd.2 he.2 he.1 zero_le_one).trans_eq (one_mul _)
    exact (mul_le_of_le_one_right (mul_nonneg ha.1 hb.1) hde).trans
      (mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2))
  · rename_i h
    rcases ha.1.eq_or_lt with ha' | ha'
    · simp [← ha']
    rcases hb.1.eq_or_lt with hb' | hb'
    · simp [← hb']
    rcases hd.1.eq_or_lt with hd' | hd'
    · simp [← hd']
    rcases he.1.eq_or_lt with he' | he'
    · simp [← he']
    exact (h ⟨ha', hb', hd', he'⟩).elim

theorem survivors_many (F G H K : ZMod P → ℝ) (z : ZMod P) (X Z : ℕ) (M l c : ℝ)
    (hp : X ≤ P) (hl : 0 < l) (hc : 0 < c) (hm : 1 / (200000000 * l) ≤ M)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ (1 : ℝ) * M⁻¹)
    (hG : ∀ x, 0 ≤ G x ∧ G x ≤ (Z : ℝ) * M⁻¹)
    (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (hK : ∀ x, 0 ≤ K x ∧ K x ≤ 1)
    (hs : c ^ 4 / 2 ≤ count4 F G (form H K z)) :
    (c ^ 4 / (2 * 200000000 ^ 2)) * (X : ℝ) ^ 2 ≤
      (Z : ℝ) * ((survivors F G H K z).card : ℝ) * l ^ 2 := by
  let L := 200000000 * l
  have hM : M⁻¹ ≤ L := by
    simpa only [L, one_div, inv_inv] using one_div_le_one_div_of_le (by positivity) hm
  have hF' (x : ZMod P) : 0 ≤ F x ∧ F x ≤ L :=
    ⟨(hF x).1, (hF x).2.trans ((one_mul _).trans_le hM)⟩
  have hG' (x : ZMod P) : 0 ≤ G x ∧ G x ≤ (Z : ℝ) * L :=
    ⟨(hG x).1, (hG x).2.trans (mul_le_mul_of_nonneg_left hM (by positivity))⟩
  have hsum : (P : ℝ) ^ 2 * count4 F G (form H K z) ≤
      ((survivors F G H K z).card : ℝ) * (L * ((Z : ℝ) * L)) := by
    rw [total_count, ← nsmul_eq_mul, ← sum_const, survivors, sum_filter]
    exact sum_le_sum fun v _ => support_term (hF' _) (hG' _) (hH _) (hK _)
  have hp' : (X : ℝ) ≤ (P : ℝ) := by exact_mod_cast hp
  have hx := mul_le_mul (pow_le_pow_left₀ (by positivity) hp' 2) hs (by positivity) (sq_nonneg _)
  calc
    _ = ((X : ℝ) ^ 2 * (c ^ 4 / 2)) / 200000000 ^ 2 := by ring
    _ ≤ (((survivors F G H K z).card : ℝ) * (L * ((Z : ℝ) * L))) / 200000000 ^ 2 :=
      div_le_div_of_nonneg_right (hx.trans hsum) (by positivity)
    _ = _ := by unfold L; ring

end HD01
end
end
