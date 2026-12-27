import Conjectures.Erdos.P787.Interface
import Conjectures.Erdos.P787.Ball
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A finite version of the projection argument in §2 of Samuel Korsky,
*Sum-Avoiding Subsets and a Problem of Erdős and Moser* (2026).
Here we average over a prime field and take the target modulus 4|T|+1. -/
namespace AV787.Proj
open Finset

def raw (m : ℕ) {q : ℕ} (a : ZMod q) (x : ℤ) : ℤ := m * (a.val:ℤ) * x / q
def proj (m : ℕ) {q : ℕ} (a : ZMod q) (x : ℤ) : ZMod m := raw m a x
def colour (m : ℕ) {q : ℕ} (a : ZMod q) (x : ℤ) : Fin 2 :=
  ⟨(raw m a x % 2).toNat, by omega⟩

lemma bounds (m : ℕ) {q : ℕ} (hq : 0<q) (a : ZMod q) (x : ℤ) :
    (q:ℤ) * raw m a x ≤ m * (a.val:ℤ) * x ∧
    m * (a.val:ℤ) * x < (q:ℤ) * raw m a x + q := by
  let v : ℤ := m * (a.val:ℤ) * x
  have h := Int.mul_ediv_add_emod v q
  have hr := Int.emod_lt_of_pos v (show 0 < (q:ℤ) by omega)
  have hn := Int.emod_nonneg v (show (q:ℤ) ≠ 0 by omega)
  change (q:ℤ)*(v/q) ≤ v ∧ v < (q:ℤ)*(v/q)+q
  omega

lemma midpoint (m : ℕ) {q : ℕ} (hq : 0<q) (a : ZMod q) {u v w : ℤ}
    (hc : colour m a u = colour m a v) (he : u+v = w+w) :
    proj m a u + proj m a v = proj m a w + proj m a w := by
  have hh := congrArg Fin.val hc
  simp only [colour] at hh
  obtain ⟨hu,hu'⟩ := bounds m hq a u
  obtain ⟨hv,hv'⟩ := bounds m hq a v
  obtain ⟨hw,hw'⟩ := bounds m hq a w
  have hmul := congrArg (fun z => (m:ℤ)*(a.val:ℤ)*z) he
  have hqp : 0 < (q:ℤ) := by omega
  have h₁ : raw m a u + raw m a v < raw m a w + raw m a w + 2 := by
    apply lt_of_mul_lt_mul_left _ hqp.le
    linarith only [hu,hv,hw',hmul]
  have h₂ : raw m a w + raw m a w < raw m a u + raw m a v + 2 := by
    apply lt_of_mul_lt_mul_left _ hqp.le
    linarith only [hu',hv',hw,hmul]
  have h : raw m a u + raw m a v = raw m a w + raw m a w := by omega
  unfold proj
  rw [← Int.cast_add, ← Int.cast_add, h]

lemma collision {m q : ℕ} [NeZero q] (hm : 0<m) (a : ZMod q) {u v : ℤ}
    (hc : proj m a u = proj m a v) :
    a * ((u-v:ℤ) : ZMod q) ∈ (Icc (-((q/m:ℕ):ℤ)) (q/m:ℕ)).image (fun z : ℤ => (z : ZMod q)) := by
  have hq : 0 < q := NeZero.pos q
  obtain ⟨hu,hu'⟩ := bounds m hq a u
  obtain ⟨hv,hv'⟩ := bounds m hq a v
  have hz : ((raw m a u - raw m a v : ℤ) : ZMod m) = 0 := by
    rw [Int.cast_sub,sub_eq_zero]; exact hc
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hz
  let y : ℤ := (a.val:ℤ) * (u-v) - q*z
  have hy : ((m:ℤ)*y).natAbs ≤ q := by
    have he : (m:ℤ)*y = (m:ℤ)*(a.val:ℤ)*u - m*(a.val:ℤ)*v -
        q*(raw m a u - raw m a v) := by
      rw [hz]; unfold y; ring
    rw [he,mul_sub]; omega
  rw [Int.natAbs_mul,Int.natAbs_natCast, Nat.mul_comm] at hy
  have hb := (Nat.le_div_iff_mul_le hm).mpr hy
  refine mem_image.mpr ⟨y,mem_Icc.mpr (by omega),?_⟩
  simp only [y, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    ZMod.natCast_self,zero_mul,sub_zero]

end AV787.Proj

namespace AV787
namespace Proj
open Finset

lemma single {q m : ℕ} [Fact q.Prime] (hm : 0<m) {u v : ℤ}
    (hne : u ≠ v) (hsmall : (u-v).natAbs < q) :
    (univ.filter (fun a : ZMod q => proj m a u = proj m a v)).card ≤ 2*(q/m)+1 := by
  have hz : ((u-v:ℤ) : ZMod q) ≠ 0 := by
    intro h
    have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    rw [Int.natAbs_natCast] at hd
    exact hsmall.not_ge (Nat.le_of_dvd (by omega) hd)
  let s := Icc (-((q/m:ℕ):ℤ)) ((q/m:ℕ):ℤ)
  let t := s.image (fun z : ℤ => (z:ZMod q))
  refine le_trans (b := t.card) ?_ ?_
  · apply card_le_card_of_injOn (fun a : ZMod q => a * ((u-v:ℤ):ZMod q))
    · exact fun a ha => collision hm a (mem_filter.mp ha).2
    · exact fun _ _ _ _ he => mul_right_cancel₀ hz he
  · refine card_image_le.trans ?_
    rw [show s = _ from rfl,Int.card_Icc]
    omega

def bad (q m : ℕ) [Fact q.Prime] (T : Finset ℤ) (u : ℤ) : Finset (ZMod q) :=
  (T.erase u).biUnion fun v => univ.filter fun a => proj m a u = proj m a v

lemma row {q m : ℕ} [Fact q.Prime] {T : Finset ℤ}
    (hm : m=4*T.card+1) (hbig : m*m ≤ q) (hT : ∀ u ∈ T, ∀ v ∈ T, (u-v).natAbs<q)
    {u : ℤ} (hu : u ∈ T) : 2*(bad q m T u).card ≤ q := by
  have hmp : 0<m := by omega
  have hq : m ≤ q/m := (Nat.le_div_iff_mul_le hmp).mpr hbig
  have h₁ : (bad q m T u).card ≤ T.card * (2*(q/m)+1) := by
    apply card_biUnion_le.trans
    refine (sum_le_sum (g := fun _ => 2*(q/m)+1) ?_).trans ?_
    · intro v hv
      obtain ⟨hv,ht⟩ := mem_erase.mp hv
      exact single hmp (Ne.symm hv) (hT _ hu v ht)
    · rw [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_erase_le)
  have h₂ : 2*(T.card*(2*(q/m)+1)) ≤ m*(q/m) := by
    rw [hm] at hq ⊢
    nlinarith
  exact (Nat.mul_le_mul_left 2 h₁).trans (h₂.trans (Nat.mul_div_le q m))

lemma choose_multiplier {q : ℕ} [Fact q.Prime] (T : Finset ℤ) (C : ℤ → Finset (ZMod q))
    (h : ∀ u ∈ T, 2*(C u).card ≤ q) :
    ∃ a : ZMod q, T.card ≤ 2*(T.filter fun u => a ∉ C u).card := by
  classical
  have he : (∑ a : ZMod q, 2*(T.filter fun u => a ∈ C u).card) =
      ∑ u ∈ T, 2*(C u).card := by
    rw [← mul_sum,← mul_sum]
    congr 1
    simp_rw [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [← sum_filter]
    simp
  by_contra! he'
  have ht : (∑ _a : ZMod q, T.card) <
      ∑ a : ZMod q, 2*(T.filter fun u => a ∈ C u).card := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro a _
    have hb := card_filter_add_card_filter_not (s:=T) (fun u => a ∈ C u)
    have := he' a
    omega
  have hu := ht.trans_le (he.le.trans (sum_le_sum h))
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hu
  exact (Nat.lt_irrefl _) (hu.trans_eq (Nat.mul_comm _ _))

end Proj
open Finset Proj

theorem project : Projection := by
  intro T hT
  let m := 4*T.card+1
  let B := T.sup Int.natAbs
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (m*m+2*B+1)
  let : Fact q.Prime := ⟨hp⟩
  have hd : ∀ u ∈ T, ∀ v ∈ T, (u-v).natAbs<q := by
    intro u hu v hv
    have h₁ : u.natAbs ≤ B := Finset.le_sup hu
    have h₂ : v.natAbs ≤ B := Finset.le_sup hv
    omega
  obtain ⟨a,ha⟩ := choose_multiplier T (bad q m T)
    (fun u hu => row (T:=T) (q:=q) (m:=m) rfl (by omega) hd hu)
  have hcard : (T.filter fun u => a ∉ bad q m T u).card ≤ (T.image (proj m a)).card := by
    apply card_le_card_of_injOn (proj m a)
    · exact fun u hu => mem_image_of_mem _ (mem_filter.mp hu).1
    · intro u hu v hv he
      by_contra hn
      exact (mem_filter.mp hu).2 (mem_biUnion.mpr
        ⟨v,mem_erase.mpr ⟨Ne.symm hn,(mem_filter.mp hv).1⟩,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  have ht := card_pos.mpr hT
  refine ⟨m,by unfold m; omega,⟨2*T.card,by unfold m;omega⟩,by unfold m;omega,
    proj m a,colour m a,by have : m=4*T.card+1 := rfl; omega,?_⟩
  intro u _ v _ w _ hc he
  exact midpoint m hp.pos a hc he

end AV787

/-! A direct tangent-line proof of the descent behind Samuel Korsky,
*Sum-Avoiding Subsets and a Problem of Erdős and Moser*, §4.
We compare with the current densities, avoiding a change of probability law.
-/
noncomputable section
namespace AV787.Level
open Finset

lemma tilted {p q c : ℝ} (hp : 0<p) (hq : 0<q)
    (hc : -(1/1000000) ≤ c) (hc' : c ≤ 1/1000000) :
    p * Real.log (q/p) ≤ q-p + c*(q-p) + p/500000000000 := by
  have h : 0 < 1+c := by linarith
  have ht := Real.log_le_sub_one_of_pos (show 0<(1+c)*(q/p) by positivity)
  rw [Real.log_mul h.ne' (by positivity)] at ht
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hu
  have hv : (1+c)⁻¹ ≤ 1-c+1/500000000000 := by
    apply (inv_le_iff_one_le_mul₀ h).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hc)]
  have hz : p*((1+c)*(q/p)) = (1+c)*q := by field_simp
  linarith only [mul_le_mul_of_nonneg_left ht hp.le,
    mul_le_mul_of_nonneg_left (show -Real.log (1+c) ≤ -c+1/500000000000 by linarith only [hu,hv]) hp.le,hz]

lemma loss {p q : ℝ} (hp : 0<p) (hq : 0<q) :
    p*Real.log (q/p) ≤ q-p-|q-p|/1000000+p/500000000000 := by
  rcases le_total p q with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [tilted (c:= -(1/1000000)) hp hq le_rfl (by norm_num)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [tilted (c:=1/1000000) hp hq (by norm_num) le_rfl]

lemma loss_zero {p q : ℝ} (hp : p=0) (hq : 0≤q) (a b : ℝ) :
    p*a ≤ p*b + (q-p) - |q-p|/1000000+p/500000000000 := by
  rw [hp,sub_zero,abs_of_nonneg hq]
  linarith

def mark (δ x v : ℝ) := Real.log (1+v/(δ*x))
def ratio (δ x y v w : ℝ) := (δ*y+w)/(δ*x+v)

lemma log_mark {δ x y v w : ℝ} (hd : 0<δ) (hx : 0<x) (hy : 0≤y)
    (hv : 0≤v) (hw : 0≤w) :
    (y/x)*mark δ y w ≤ (y/x)*mark δ x v + (ratio δ x y v w-y/x)
      - |ratio δ x y v w-y/x|/1000000+(y/x)/500000000000 := by
  rcases hy.eq_or_lt with eq|hy
  · exact loss_zero (by rw [← eq,zero_div]) (by unfold ratio; positivity) _ _
  have h : 0 < ratio δ x y v w := by unfold ratio; positivity
  have he : (1+w/(δ*y))/(1+v/(δ*x)) = ratio δ x y v w/(y/x) := by
    unfold ratio
    have h1 : 0 < δ*x+v := by positivity
    have h2 : 0 < 1+v/(δ*x) := by positivity
    field_simp
  have ht := loss (show 0<y/x by positivity) h
  rw [← he,Real.log_div (by positivity) (by positivity)] at ht
  unfold mark
  linarith only [ht]

lemma log_base {x y : ℝ} (hx : 0<x) (hy : 0≤y) :
    (y/x)*Real.log (1/y) ≤ (y/x)*Real.log (1/x) + (1-y/x)
      - |1-y/x|/1000000+(y/x)/500000000000 := by
  rcases hy.eq_or_lt with eq|hy
  · exact loss_zero (by rw [← eq,zero_div]) (by norm_num) _ _
  have ht := loss (show 0<y/x by positivity) (show (0:ℝ)<1 by norm_num)
  rw [show (1:ℝ)/(y/x)=(1/y)/(1/x) by field_simp,Real.log_div (by positivity) (by positivity)] at ht
  linarith only [ht]

lemma gain {δ x y v w : ℝ} (hd : 0<δ) (hx : 0<x)
    (hv : δ*x≤v) :
    |w-v|/v/2000000 ≤ |1-y/x|/1000000+|ratio δ x y v w-y/x|/1000000 := by
  have h : 0 < v := lt_of_lt_of_le (by positivity) hv
  have he : w-v=(δ*x+v)*(ratio δ x y v w-y/x)-v*(1-y/x) := by
    unfold ratio
    have h1 : 0 < δ*x+v := by positivity
    field_simp
    ring
  have ht := abs_sub ((δ*x+v)*(ratio δ x y v w-y/x)) (v*(1-y/x))
  rw [← he,abs_mul,abs_mul v,abs_of_pos h,abs_of_pos (show 0<δ*x+v by positivity)] at ht
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2000000)).mpr
  apply (div_le_iff₀ h).mpr
  nlinarith only [ht,mul_le_mul_of_nonneg_right hv (abs_nonneg (ratio δ x y v w-y/x)),
    mul_nonneg h.le (abs_nonneg (1-y/x))]

end AV787.Level
end

noncomputable section
namespace AV787.Level
open Finset

variable {n : ℕ} {δ x y ξ ζ : ℝ} {v w : Fin n → ℝ}

def energy (δ x ξ : ℝ) (v : Fin n → ℝ) :=
  n*(Real.log (1/x)+ξ/(δ*x)) + ∑ i, mark δ x (v i)

lemma marks_step (hd : 0<δ) (hx : 0<x) (hy : 0≤y)
    (hv : ∀ i, 0≤v i) (hw : ∀ i, 0≤w i) (j : Fin n) :
    (y/x)*(∑ i, mark δ y (w i)) ≤ (y/x)*(∑ i, mark δ x (v i)) +
      (∑ i, (ratio δ x y (v i) (w i)-1)) + n*(1-y/x)
      - |ratio δ x y (v j) (w j)-y/x|/1000000+(y/x)/500000000000 := by
  let cost (i : Fin n) :=
    (y/x)*mark δ y (w i) - (y/x)*mark δ x (v i) - (ratio δ x y (v i) (w i)-1) - (1-y/x)
  have hs : ∑ i, cost i ≤ cost j := by
    rw [← sum_erase_add _ _ (mem_univ j)]
    apply add_le_of_nonpos_left
    apply sum_nonpos
    intro i _
    rcases hy.eq_or_lt with e|e
    · have hq : 0 ≤ ratio δ x y (v i) (w i) := by
        have := hw i; have := hv i; unfold ratio; positivity
      unfold cost
      rw [← e] at *
      simp only [zero_div,zero_mul]
      linarith
    · have hv' := hv i
      have hw' := hw i
      have hq : 0 < ratio δ x y (v i) (w i) := by unfold ratio; positivity
      have he : (1+w i/(δ*y))/(1+v i/(δ*x)) = ratio δ x y (v i) (w i)/(y/x) := by
        unfold ratio
        have h1 : 0 < δ*x+v i := by positivity
        have h2 : 0 < 1+v i/(δ*x) := by positivity
        field_simp
      have hp : 0 < y/x := by positivity
      have ht := Real.log_le_sub_one_of_pos (div_pos hq hp)
      have ht' := mul_le_mul_of_nonneg_left ht hp.le
      rw [mul_sub, mul_div_cancel₀ _ hp.ne', ← he,
        Real.log_div (by positivity) (by positivity)] at ht'
      unfold cost mark
      linarith only [ht']
  unfold cost at hs
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib, ← mul_sum,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  linarith only [hs,log_mark hd hx hy (hv j) (hw j)]

lemma base_step (hn : 1≤n) (hx : 0<x) (hy : 0≤y) :
    n*((y/x)*Real.log (1/y)) ≤ n*((y/x)*Real.log (1/x)) + n*(1-y/x)
      - |1-y/x|/1000000+(y/x)/500000000000 := by
  have ht : (y/x)*Real.log (1/y) ≤ (y/x)*Real.log (1/x)+(1-y/x) := by
    rcases hy.eq_or_lt with h|h
    · simp [← h]
    have he := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < 1/(y/x) by positivity)) (show 0≤y/x by positivity)
    rw [mul_sub,mul_div_cancel₀ _ (show y/x≠0 by positivity),
      show (1:ℝ)/(y/x)=(1/y)/(1/x) by field_simp,Real.log_div (by positivity) (by positivity)] at he
    linarith only [he]
  have hn' : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
  linarith only [log_base hx hy, mul_le_mul_of_nonneg_left ht hn']

lemma step (hn : 1≤n) (hd : 0<δ) (hx : 0<x) (hy : 0≤y)
    (hζ : 0≤ζ) (hv : ∀ i, 0≤v i) (hw : ∀ i, 0≤w i)
    (j : Fin n) (hj : δ*x≤v j)
    (hbad : 0 < y → energy δ x ξ v - 1/1000000000000 ≤ energy δ y ζ w) :
    |w j-v j|/v j/2000000 ≤
      (2+ξ/(δ*x)) * n * (1-y/x) + n*((ζ-ξ)/(δ*x)) +
      (∑ i, (ratio δ x y (v i) (w i)-1)) + (y/x)/200000000000 := by
  have h1 : (y/x)*(energy δ x ξ v-1/1000000000000) ≤ (y/x)*energy δ y ζ w := by
    rcases hy.eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (hbad h) (by positivity)
  have h2 : (y/x)*(ζ/(δ*y)) ≤ ζ/(δ*x) := by
    rcases hy.eq_or_lt with h|h
    · rw [← h, zero_div,zero_mul]; positivity
    exact le_of_eq (by field_simp)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n)
  unfold energy at h1
  rw [sub_div ζ ξ]
  linarith only [h1,h3,marks_step hd hx hy hv hw j,base_step hn hx hy,gain (y:=y) (w:=w j) hd hx hj]

end AV787.Level
end

noncomputable section
namespace AV787.Level
open Finset

variable {ι : Type} [Fintype ι] [Nonempty ι]
omit [Nonempty ι] in
def mean (f : ι → ℝ) : ℝ := (∑ i, f i)/(Fintype.card ι : ℝ)
lemma mean_c (a : ℝ) : mean (fun _ : ι => a) = a := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean,sum_const,card_univ,nsmul_eq_mul]
  field_simp
omit [Nonempty ι] in
lemma mean_add (x y : ι → ℝ) : mean (fun i => x i+y i) = mean x+mean y := by
  simp only [mean,sum_add_distrib,add_div]
omit [Nonempty ι] in
lemma mean_sub (x y : ι → ℝ) : mean (fun i => x i-y i) = mean x-mean y := by
  simp only [mean,sum_sub_distrib,sub_div]
omit [Nonempty ι] in
lemma mean_mul (a : ℝ) (x : ι → ℝ) : mean (fun i => a*x i) = a*mean x := by
  simp only [mean,← mul_sum,mul_div_assoc]
omit [Nonempty ι] in
lemma mean_div (x : ι → ℝ) (a : ℝ) : mean (fun i => x i/a) = mean x/a := by
  simp only [mean,div_eq_mul_inv,← sum_mul]
  exact mul_right_comm _ _ _
omit [Nonempty ι] in
lemma mean_sum {n : ℕ} (x : ι → Fin n → ℝ) :
    mean (fun l => ∑ i, x l i) = ∑ i, mean (fun l => x l i) := by
  unfold mean
  rw [sum_comm]
  simp only [div_eq_mul_inv,← sum_mul]
omit [Nonempty ι] in
lemma mean_le {x y : ι → ℝ} (h : ∀ i, x i ≤ y i) : mean x ≤ mean y := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

variable {δ x ε K ξ v : ℝ} {y w : ι → ℝ}

lemma mean_ratio (hd : 0<δ) (hu : δ≤1) (hx : 0<x) (hv : 0≤v) (he : 0≤ε)
    (hy : |mean y - x| ≤ 10*ε) (hw : |mean w - v| ≤ 10*ε) :
    mean (fun i => ratio δ x (y i) v (w i) - 1) ≤ 2*(10*ε/(δ*x)) := by
  unfold ratio
  rw [mean_sub,mean_c,mean_div,mean_add,mean_mul]
  have he' : 0 ≤ 10*ε/(δ*x) := by positivity
  have hs : 10*ε/(δ*x) * (δ*x)=10*ε := div_mul_cancel₀ _ (by positivity)
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith only [hs, mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hd.le,
    (abs_le.mp hw).2,mul_le_mul_of_nonneg_right hu he,mul_nonneg he' hv]

lemma compact_budget {N T R p a : ℝ}
    (hK : 100000000000000 ≤ K) (hn : N≤K) (hn' : 0≤N)
    (hr : 0≤R) (hsmall : K^3*R≤1)
    (ht : 0≤T) (ht' : T≤K)
    (hp : 1-p≤R) (hp' : p≤1+R) (ha : a≤R) :
    (2+T)*N*(1-p)+N*a+N*(2*R)+p/200000000000 ≤ 1/20000000000 := by
  have hk : 1≤K := by linarith
  have hk' : 0≤K := by linarith
  have hkr : K^2*R ≤ 1/100000000000000 := by
    have := mul_le_mul_of_nonneg_right hK (mul_nonneg (sq_nonneg K) hr)
    linarith only [this,hsmall]
  have hr1 : R≤1 := by nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hk (n:=2)) hr]
  have hc : (2+T)*N*(1-p)+N*a+N*(2*R) ≤ 2*K^2*R := by
    calc
      _ ≤ (2+T)*N*R+N*R+N*(2*R) := by
        exact add_le_add_left (add_le_add
          (mul_le_mul_of_nonneg_left hp (by positivity)) (mul_le_mul_of_nonneg_left ha hn')) _
      _ = (5+T)*N*R := by ring
      _ ≤ (2*K)*K*R := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) hn hn' (by positivity)) hr
      _ = _ := by ring
  linarith only [hc,hkr,hr1,hp']

lemma small_oscillation {n : ℕ} {v : Fin n → ℝ} {w : ι → Fin n → ℝ} {ζ : ι → ℝ}
    (hK : 100000000000000 ≤ K) (hn : 1≤n) (hn' : (n:ℝ)≤K)
    (hd : 0<δ) (hu : δ≤1) (hx : 0<x) (he : 0≤ε)
    (hsmall : K^3*(10*ε/(δ*x))≤1)
    (hξ : 0≤ξ) (hcost : ξ≤K*δ*x) (hv : ∀ j, 0≤v j)
    (hy : ∀ i, 0≤y i) (hζ : ∀ i, 0≤ζ i) (hw : ∀ i j, 0≤w i j)
    (hm : |mean y - x| ≤ 10*ε) (hm' : |mean ζ - ξ| ≤ 10*ε)
    (hmw : ∀ j, |mean (fun i => w i j) - v j| ≤ 10*ε)
    (j : Fin n) (hj : δ*x ≤ v j)
    (hbad : ∀ i, 0<y i → energy δ x ξ v - 1/1000000000000 ≤ energy δ (y i) (ζ i) (w i)) :
    mean (fun i => |w i j-v j|) ≤ v j / 10000 := by
  let R := 10*ε/(δ*x)
  have hr : 0≤R := by unfold R; positivity
  have ht := mean_le (fun i => step hn hd hx (hy i) (hζ i) hv (hw i) j hj (hbad i))
  rw [mean_div, mean_div, mean_add, mean_add, mean_add, mean_mul, mean_sub, mean_c,
    mean_div, mean_mul, mean_div, mean_sub, mean_c, mean_sum, mean_div, mean_div] at ht
  have hs : (∑ k, mean fun i => ratio δ x (y i) (v k) (w i k)-1) ≤ n*(2*R) := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) fun k _ => mean_ratio hd hu hx (hv k) he hm (hmw k))
  have hm₁ : 1 - mean y/x ≤ R := by
    rw [← div_self hx.ne', ← sub_div]
    exact div_le_div₀ (by positivity) (by linarith only [(abs_le.mp hm).1])
      (by positivity) (by nlinarith)
  have hm₂ : mean y/x ≤ 1+R := by
    rw [← sub_le_iff_le_add', ← div_self hx.ne', ← sub_div]
    exact div_le_div₀ (by positivity) (abs_le.mp hm).2 (by positivity) (by nlinarith)
  have hm₃ : (mean ζ-ξ)/(δ*x) ≤ R :=
    div_le_div_of_nonneg_right (abs_le.mp hm').2 (by positivity)
  have he₁ := compact_budget hK hn' (by positivity) hr hsmall
    (show 0≤ξ/(δ*x) by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))
    hm₁ hm₂ hm₃
  have he₂ : mean (fun i => |w i j-v j|)/v j/2000000 ≤ 1/20000000000 :=
    ht.trans ((add_le_add_left (add_le_add_right hs _) _).trans he₁)
  have hp : 0 < v j := lt_of_lt_of_le (by positivity) hj
  have he₃ := (div_le_iff₀ hp).mp ((div_le_iff₀ (by norm_num : (0:ℝ)<2000000)).mp he₂)
  linarith only [he₃]

end AV787.Level
end

noncomputable section
namespace AV787.Level
open Finset

variable {n : ℕ} {δ x ξ K ε : ℝ} {v : Fin n → ℝ}

lemma initial (hd : 0<δ) (hd1 : δ≤1) (hl : 2 ≤ Real.log (1/δ))
    (hx : δ^3 ≤ x) (hξ : ξ ≤ δ*x)
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, v i ≤ x) :
    energy δ x ξ v ≤ 5*n*Real.log (1/δ) := by
  have hx0 : 0<x := lt_of_lt_of_le (by positivity) hx
  have ht : Real.log (1/x) ≤ 3*Real.log (1/δ) := by
    have he : 1/x ≤ (1/δ)^3 := by
      rw [div_pow,one_pow]
      exact one_div_le_one_div_of_le (by positivity) hx
    have h := Real.log_le_log (by positivity) he
    rw [Real.log_pow] at h
    norm_num at h ⊢
    exact h
  have hs : ξ/(δ*x) ≤ 1 := (div_le_one (by positivity)).mpr hξ
  have hj : ∀ i, mark δ x (v i) ≤ 1+Real.log (1/δ) := by
    intro i
    have hvi := hv i
    have hy : 1+v i/(δ*x) ≤ 2*(1/δ) := by
      have ha : v i/(δ*x) ≤ 1/δ := by
        apply (div_le_iff₀ (by positivity)).mpr
        rw [← mul_assoc,one_div,inv_mul_cancel₀ hd.ne',one_mul]
        exact hv' i
      linarith only [ha,(one_le_div hd).mpr hd1]
    have hc := Real.log_le_log (by positivity) hy
    rw [Real.log_mul (by norm_num) (by positivity)] at hc
    unfold mark
    linarith only [hc,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hj' := sum_le_sum (s:=univ) fun i _ => hj i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hj'
  unfold energy
  linarith only [hj',mul_le_mul_of_nonneg_left (add_le_add ht hs) (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n)]

lemma barriers (hn : 1≤n) (hd : 0<δ) (hx : 0<x) (hx' : x≤1)
    (hξ : 0≤ξ) (hv : ∀ i, 0≤v i) :
    0 ≤ energy δ x ξ v ∧ n*Real.log (1/x) ≤ energy δ x ξ v ∧
    n*(ξ/(δ*x)) ≤ energy δ x ξ v := by
  have h1 := Real.log_nonneg ((one_le_div hx).mpr hx')
  have h2 : 0 ≤ ξ/(δ*x) := by positivity
  have h3 : 0 ≤ ∑ i, mark δ x (v i) := by
    apply sum_nonneg
    intro i _
    have := hv i
    exact Real.log_nonneg (by exact le_add_of_nonneg_right (by positivity))
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold energy
  rw [mul_add]
  have h4 := mul_nonneg hp'.le h1
  have h5 := mul_nonneg hp'.le h2
  exact ⟨by linarith,by linarith,by linarith⟩

lemma maintain (hn : 1≤n) (hd : 0<δ) (hx : 0<x) (hx' : x≤1)
    (hξ : 0≤ξ) (hv : ∀ i, 0≤v i)
    (hlog : 5*Real.log (1/δ) ≤ K) (hu : energy δ x ξ v ≤ 5*n*Real.log (1/δ)) :
    δ^5 ≤ x ∧ ξ ≤ K*δ*x := by
  obtain ⟨_,h₁,h₂⟩ := barriers hn hd hx hx' hξ hv
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : Real.log (1/x) ≤ 5*Real.log (1/δ) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₁,hu]
  have hb : ξ/(δ*x) ≤ 5*Real.log (1/δ) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₂,hu]
  constructor
  · rw [one_div,one_div,Real.log_inv,Real.log_inv] at ha
    apply (Real.log_le_log_iff (by positivity) hx).mp
    rw [Real.log_pow]
    norm_num
    linarith only [ha]
  · rw [mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp (hb.trans hlog)

lemma tiny_error {r : ℕ} (hK : 10≤K) (hr : 10≤r)
    (hd : 1/K^r ≤ δ) (hx : δ^5 ≤ x) :
    K^3*(10*(1/K^(r^2))/(δ*x))≤1 := by
  have hp : 0<K := by linarith
  have hd' : 0<δ := lt_of_lt_of_le (by positivity) hd
  have hx' : 0<x := lt_of_lt_of_le (by positivity) hx
  have he : (1/K^r)^6 ≤ δ*x := calc
    _ ≤ δ^6 := pow_le_pow_left₀ (by positivity) hd _
    _ = δ*δ^5 := pow_succ' _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hx hd'.le
  rw [← mul_div_assoc,div_le_one (by positivity)]
  refine le_trans ?_ he
  rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [one_mul,mul_one]
  calc
    _ ≤ (K^3*K)*K^(r*6) := by gcongr
    _ = K^(4+r*6) := by rw [pow_add,show K^3*K=K^4 from (pow_succ _ _).symm]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by nlinarith)

end AV787.Level
end

noncomputable section
namespace AV787.Level
open Finset

lemma cube_le {r : ℕ} (hr : 10 ≤ r) : (r:ℝ)^3 ≤ (2:ℝ)^r := by
  induction r,hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have h : (10:ℝ) ≤ r := by exact_mod_cast hr
    have h₁ : (r:ℝ)+1 ≤ 11/10*r := by linarith
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 3
    rw [pow_succ (2:ℝ),Nat.cast_succ]
    nlinarith only [ih,h₂,show 0≤(r:ℝ)^3 by positivity]

structure Budget (r n : ℕ) (K ε δ : ℝ) : Prop where
  large : 100000000000000 ≤ K
  size : (n:ℝ) ≤ K
  dp : 0<δ
  du : δ≤1
  ep : 0≤ε
  el : 2 ≤ Real.log (1/δ)
  cl : 5*Real.log (1/δ) ≤ K
  fuel : 5*n*Real.log (1/δ) < (r:ℝ)^4/1000000000000
  tiny : ∀ x : ℝ, δ^5≤x → K^3*(10*ε/(δ*x)) ≤ 1

lemma budget {r n : ℕ} {δ : ℝ} (hr : 100000000000000 ≤ r) (hn : n ≤ 2*r)
    (hd : 1/((2:ℝ)^r)^r ≤ δ) (hu : δ ≤ 1/(2:ℝ)^r) :
    Budget r n ((2:ℝ)^r) (1/((2:ℝ)^r)^(r^2)) δ := by
  let K := (2:ℝ)^r
  have hr' : (100000000000000 : ℝ) ≤ r := by exact_mod_cast hr
  have h₁ : 2*(r:ℝ)^2 ≤ (r:ℝ)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right
      (show (2:ℝ)≤r by linarith) (sq_nonneg (r:ℝ))]
  have h₂ : (r:ℝ)^3 ≤ K := cube_le (by omega)
  have h₃ : (2:ℝ)*r ≤ K := by nlinarith
  have hk : 100000000000000 ≤ K := by linarith
  have hk' : 0<K := by linarith
  have hn' : (n:ℝ) ≤ 2*r := by exact_mod_cast hn
  have hdp : 0<δ := lt_of_lt_of_le (by positivity) hd
  have hl : Real.log (1/δ) ≤ (r:ℝ)^2 := by
    have hs : 1/δ ≤ K^r := (div_le_iff₀ hdp).mpr (by
      rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp hd)
    have h := Real.log_le_log (by positivity) hs
    rw [Real.log_pow,show K=(2:ℝ)^r from rfl,Real.log_pow] at h
    have ha : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [h,mul_le_mul_of_nonneg_left ha (sq_nonneg (r:ℝ))]
  have hu' : (2:ℝ)^4 ≤ 1/δ := by
    have hw : K ≤ 1/δ := (le_div_iff₀ hdp).mpr (by
      rw [mul_comm]; exact (le_div_iff₀ hk').mp hu)
    exact le_trans (by linarith : (2:ℝ)^4≤K) hw
  refine ⟨hk,hn'.trans h₃,hdp,hu.trans ((div_le_one hk').mpr (by linarith)),by positivity,?_,?_,?_,
    fun x hx => tiny_error (show 10≤K by linarith) (by omega : 10≤r) hd hx⟩
  · have hc := Real.log_le_log (by norm_num) hu'
    have hv := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
    rw [Real.log_inv] at hv
    rw [Real.log_pow] at hc
    norm_num at hc
    simp only [one_div,Real.log_inv]
    linarith only [hv,hc]
  · have hh := mul_le_mul_of_nonneg_right (show (5:ℝ)≤r by linarith) (sq_nonneg (r:ℝ))
    change _ ≤ K
    linarith only [hh,h₂,hl]
  · have ha := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n)
    have hb := mul_le_mul_of_nonneg_right hn' (sq_nonneg (r:ℝ))
    have hc := mul_lt_mul_of_pos_right (show (10000000000000:ℝ)<r by linarith)
      (show 0<(r:ℝ)^3 by positivity)
    linarith only [ha,hb,hc]

end AV787.Level
end

noncomputable section
namespace AV787.Level
open Finset

variable {m n r : ℕ} {K ε δ : ℝ}
lemma den_nonneg (P H : Finset (ZMod m)) : 0 ≤ den P H := by unfold den; positivity
lemma den_below_one (P H : Finset (ZMod m)) : den P H ≤ 1 := by
  unfold den
  by_cases h : P.card=0
  · simp [h]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast card_le_card (show P ∩ H ⊆ P from inter_subset_left))
lemma den_sub (P : Finset (ZMod m)) {A H : Finset (ZMod m)} (h : A ⊆ H) :
    den P A ≤ den P H := by
  unfold den
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (show P ∩ A ⊆ P ∩ H from inter_subset_inter_left h)) (by positivity)

def cost (δ : ℝ) (H E : Finset (ZMod m)) (A : Fin n → Finset (ZMod m)) (P : Finset (ZMod m)) :=
  energy δ (den P H) (den P E) (fun j => den P (A j))

theorem descending (B : Budget r n K ε δ) (hn : 1≤n)
    (reg : Finset (ZMod m) → ℝ → Prop)
    {P H E : Finset (ZMod m)} {l : ℝ}
    (hp : reg P l) (hx : δ^3 ≤ den P H) (hξ : den P E ≤ δ*den P H)
    (A : Fin n → Finset (ZMod m)) (hA : ∀ j, A j ⊆ H) :
    ∃ Q l', reg Q l' ∧ l' ≤ l + (r:ℝ)^16 ∧ δ^5 ≤ den Q H ∧
      den Q E ≤ K * δ * den Q H ∧
      ∀ j, δ * den Q H ≤ den Q (A j) → Stable r ε reg Q l' (A j) := by
  by_contra hgoal
  have hd := B.dp
  let F := cost δ H E A
  have run (t : ℕ) (ht : t ≤ r^4) :
      ∃ Q l', reg Q l' ∧ l' ≤ l + (t:ℝ)*(r:ℝ)^12 ∧ 0 < den Q H ∧
        F Q ≤ 5*n*Real.log (1/δ) - (t:ℝ)/1000000000000 := by
    induction t with
    | zero =>
      refine ⟨P,l,hp,by simp,lt_of_lt_of_le (by positivity) hx,?_⟩
      simp only [Nat.cast_zero,zero_div,sub_zero]
      exact initial hd B.du B.el hx hξ (fun j => den_nonneg P (A j)) (fun j => den_sub P (hA j))
    | succ t ih =>
      obtain ⟨Q,z,hQ,hz,hpos,hf⟩ := ih (by omega)
      have ub : F Q ≤ 5*n*Real.log (1/δ) :=
        hf.trans (sub_le_self _ (by positivity))
      obtain ⟨hdq,heq⟩ := maintain hn hd hpos (den_below_one Q H)
        (den_nonneg Q E) (fun j => den_nonneg Q (A j)) B.cl ub
      have hl : z ≤ l + (r:ℝ)^16 := by
        have h₁ : (t:ℝ) ≤ (r:ℝ)^4 := by exact_mod_cast (show t ≤ r^4 by omega)
        apply hz.trans
        rw [show (r:ℝ)^16=(r:ℝ)^4*(r:ℝ)^12 from pow_add _ 4 12]
        exact add_le_add_right (mul_le_mul_of_nonneg_right h₁ (by positivity)) _
      by_contra hnxt
      refine hgoal ⟨Q,z,hQ,hl,hdq,heq,?_⟩
      intro j hj ι fI nI R hR hmean
      refine small_oscillation (v:=fun i => den Q (A i)) (w:=fun t i => den (R t) (A i))
        (x:=den Q H) (y:=fun t => den (R t) H) (ξ:=den Q E) (ζ:=fun t => den (R t) E)
        B.large hn B.size hd B.du hpos B.ep (B.tiny _ hdq)
        (den_nonneg Q E) heq (fun i => den_nonneg Q (A i)) (fun t => den_nonneg (R t) H)
        (fun t => den_nonneg (R t) E) (fun t i => den_nonneg (R t) (A i))
        (hmean H) (hmean E) (fun i => hmean (A i)) j hj ?_
      intro i hi
      obtain ⟨z',hR',hz'⟩ := hR i
      change F Q - 1/1000000000000 ≤ F (R i)
      apply le_of_not_gt
      intro h
      refine hnxt ⟨R i,z',hR',?_,hi,?_⟩
      · rw [Nat.cast_succ]
        linarith only [hz,hz']
      · rw [Nat.cast_succ]
        linarith only [hf,h]
  obtain ⟨Q,z,_,_,hpos,hf⟩ := run (r^4) le_rfl
  have h0 : 0≤F Q := (barriers hn hd hpos (den_below_one Q H)
    (den_nonneg Q E) (fun i => den_nonneg Q (A i))).1
  rw [Nat.cast_pow] at hf
  linarith only [h0,hf,B.fuel]

end AV787.Level

namespace AV787
theorem stabilizer : CanStabilize := by
  refine Filter.eventually_atTop.2 ⟨100000000000000,?_⟩
  intro r hr m _ reg _ _ K ε P l H E δ n hp _ hd hu hx hξ hn hn' A hA
  exact Level.descending (Level.budget hr hn' hd hu) hn reg hp hx hξ A hA
end AV787
end

noncomputable section
namespace AV787.Scale

lemma log_two : Real.log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma exp_one : Real.exp 1 ≤ 4 := by
  have hv := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
  rw [Real.log_inv] at hv
  have h : 1 ≤ Real.log 4 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
    linarith
  simpa only [Real.exp_log (show (0:ℝ)<4 by norm_num)] using Real.exp_le_exp.mpr h

lemma clog {r : ℕ} {b c : ℝ} (hr : 1 ≤ (r:ℝ))
    (hb : 0<b) (hc : 0<c) (hs : b ≤ 2*((2:ℝ)^r)^(220*r)*c) :
    ⌈1 + Real.log (min 1 (c / b))⁻¹⌉₊ ≤ 223 * r^2 := by
  have hv : (min 1 (c/b))⁻¹ ≤ 2*((2:ℝ)^r)^(220*r) := by
    have hp : 0 < min 1 (c/b) := lt_min one_pos (by positivity)
    apply (inv_le_iff_one_le_mul₀ hp).mpr
    rcases le_total 1 (c/b) with h | h
    · rw [min_eq_left h,mul_one]
      have hu := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=r)
      linarith only [one_le_pow₀ hu (n:=220*r)]
    · rw [min_eq_right h, ← mul_div_assoc, le_div_iff₀ hb, one_mul]
      exact hs
  have hp : 0 < min 1 (c/b) := lt_min one_pos (by positivity)
  have hl := Real.log_le_log (inv_pos.mpr hp) hv
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at hl
  apply Nat.ceil_le.mpr
  push_cast at hl ⊢
  linarith only [hl,log_two,mul_le_mul_of_nonneg_left log_two (sq_nonneg (r:ℝ)),
    one_le_pow₀ hr (n:=2)]

lemma smp {r : ℕ} {b c : ℝ} (hr : 1 ≤ (r:ℝ))
    (hb : 0<b) (hc : 0<c) (hs : b ≤ 2*((2:ℝ)^r)^(220*r)*c) :
    (Smp b c r : ℝ) ≤ 300000000000000 * (r:ℝ)^6 := by
  have hp : 0 < (r:ℝ) := by linarith
  let t := ⌈1 + Real.log (min 1 (c/b))⁻¹⌉₊
  have ht : (t:ℝ) ≤ 223*(r:ℝ)^2 := by exact_mod_cast clog hr hb hc hs
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one 2
  have hf : 64*(t:ℝ) / ((1/16 / (1000*(r:ℝ)^2) / Real.exp 1) / 2)^2 ≤
      300000000000000 * (r:ℝ)^6 := by
    rw [show 64*(t:ℝ) / ((1/16 / (1000*(r:ℝ)^2) / Real.exp 1) / 2)^2 =
      64 * (t:ℝ) * (32000^2 * (r:ℝ)^4) * Real.exp 1 ^ 2 by field_simp; ring]
    calc
      _ ≤ 64 * (223*(r:ℝ)^2) * (32000^2 * (r:ℝ)^4) * (4:ℝ)^2 := by
        gcongr
      _ ≤ _ := by linarith only [show 0 ≤ (r:ℝ)^6 by positivity]
  have hu : Smp b c r ≤ 300000000000000 * r^6 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact hf
  exact_mod_cast hu

lemma dim {r : ℕ} {b c : ℝ} (hr : 1000000000000000000 ≤ (r:ℝ))
    (hb : 0<b) (hc : 0<c) (hs : b ≤ 2*((2:ℝ)^r)^(220*r)*c) :
    (Dim b c r : ℝ) ≤ (r:ℝ)^9 := by
  have hr' : 1 ≤ (r:ℝ) := by linarith
  have hr9 := mul_le_mul_of_nonneg_right hr (show 0≤(r:ℝ)^8 by positivity)
  have hz : Real.log (((2:ℝ)^r)^(250*r)) ≤ 250*(r:ℝ)^2 := by
    rw [Real.log_pow,Real.log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left log_two (sq_nonneg (r:ℝ))]
  have hw := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) (Smp b c r))
  have hs' := mul_le_mul_of_nonneg_right (smp hr' hb hc hs) (show 0≤250*(r:ℝ)^2 by positivity)
  have h : 8 * (1 + Real.log 4 + Smp b c r * Real.log (((2 : ℝ)^r)^(250*r))) ≤
      700000000000000000 * (r:ℝ)^8 := by
    linarith only [hw,hs',Real.log_le_sub_one_of_pos (show 0<(4:ℝ) by norm_num),
      one_le_pow₀ hr' (n:=8)]
  have ht : Dim b c r ≤ 700000000000000000 * r^8 + 1 := by
    apply Nat.add_le_add_right
    apply Nat.ceil_le.mpr
    push_cast
    exact h
  have ht' : (Dim b c r : ℝ) ≤ 700000000000000000 * (r:ℝ)^8 + 1 := by exact_mod_cast ht
  linarith only [ht',hr9,one_le_pow₀ hr' (n:=8)]

end AV787.Scale
end

noncomputable section
namespace AV787

private lemma scale_tail {a b : ℝ} (hb : 0<b) (hu : 48*a≤b) :
    (6*a)/b ≤ 1/8 := (div_le_iff₀ hb).mpr (by linarith only [hu])

set_option maxRecDepth 4096 in
private lemma scale_error {z b c : ℝ} (hz : 2 ≤ z) (hc : 0<c)
    (hs : b ≤ 2*z^220*c) :
    (1/z^300 + 2 * (1/z^1000)) * Real.sqrt (b/c) ≤ 1/8 := by
  have hz' : 1≤z := by linarith
  have hz0 : 0<z := by linarith
  have hq : Real.sqrt (b/c) ≤ 2*z^220 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ((div_le_iff₀ hc).mpr hs).trans ?_⟩
    exact le_self_pow₀ (by linarith only [one_le_pow₀ hz' (n:=220)]) (by decide)
  have hm : ∀ i j : ℕ, i ≤ j → 1/z^j ≤ 1/z^i :=
    fun i _ hij => one_div_le_one_div_of_le (pow_pos hz0 i) (pow_le_pow_right₀ hz' hij)
  have ha := hm 300 1000 (by decide)
  have hu : (48:ℝ)*z^220 ≤ z^300 := by
    rw [show (300:ℕ)=80+220 by decide,pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh := pow_le_pow_left₀ (by norm_num) hz 6
    exact le_trans (by linarith only [hh] : (48:ℝ) ≤ z^6) (pow_le_pow_right₀ hz' (by decide))
  calc
    _ ≤ (1/z^300 + 2 * (1/z^300)) * (2*z^220) := mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by norm_num))) hq (Real.sqrt_nonneg _) (by positivity)
    _ = (6*z^220)/z^300 := by ring
    _ ≤ _ := scale_tail (pow_pos hz0 300) hu

theorem scales : HasScales := by
  refine Filter.eventually_atTop.mpr ⟨1000000000000000000, fun r hr => ?_⟩
  dsimp only
  intro b c hb hc hs
  refine ⟨Scale.dim (by exact_mod_cast hr) hb hc hs, ?_⟩
  have hr' : 1≤r^2 := one_le_pow₀ (by omega : 1≤r)
  have hz : 2 ≤ (2:ℝ)^(r^2) := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hr'
  rw [← pow_mul,show r*(220*r) = r^2*220 by ring,pow_mul] at hs
  rw [← pow_mul,show r*(300*r) = r^2*300 by ring,pow_mul,
    one_div (2:ℝ),inv_pow,show 1000*r^2=r^2*1000 by ring,pow_mul,← one_div]
  exact scale_error hz hc hs

end AV787
end

noncomputable section
namespace AV787
open Erdos787Beker Finset
open scoped Pointwise NNReal
variable {m : ℕ} [NeZero m]

theorem Ball.initial : Ball (univ : Finset (ZMod m)) 1 := by
  let B : BohrSet (ZMod m) := ⟨∅,fun _ => 1⟩
  have hall (s : ℝ≥0) : (B.dilate s).carrier = univ := by
    ext x
    simp [B]
  have hB : B.carrier = univ := by simpa using hall 1
  refine ⟨B,1,hB.symm,?_,by simp [B,BohrSet.rank],by norm_num,le_rfl,by simp,fun _ => rfl⟩
  intro τ _
  simp only [hB,hall]
  constructor
  · exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
  · exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))

theorem Ball.level {D : Finset (ZMod m)} {l} (h : Ball D l) : 0 ≤ l := by
  obtain ⟨B,ρ,_,hf⟩ := h
  exact le_trans (Nat.cast_nonneg B.rank) hf.2.1

theorem Ball.nonempty {D : Finset (ZMod m)} {l} (h : Ball D l) : D.Nonempty := by
  obtain ⟨B,ρ,rfl,_⟩ := h
  exact B.carrier_nonempty

theorem Ball.symmetric {D : Finset (ZMod m)} {l} (h : Ball D l) :
    ∀ x ∈ D, -x ∈ D := by
  obtain ⟨B,ρ,rfl,_⟩ := h
  exact fun _ hx => BohrSet.neg_mem_iff.mpr hx

theorem Ball.double (ho : Odd m) {D : Finset (ZMod m)} {l} (h : Ball D l) :
    Ball (D.image fun x => x+x) l := by
  obtain ⟨B,ρ,rfl,hreg,hr,hρ,hρ1,hl,hw⟩ := h
  let e := BohrSet.doublingEquiv m ho
  refine ⟨B.map e,ρ,?_,B.regular_map e hreg,by simpa using hr,hρ,hρ1,hl,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (B.map_mem_carrier e y).mpr hy
    · intro hx
      obtain ⟨y,rfl⟩ := e.surjective x
      exact mem_image.mpr ⟨y,(B.map_mem_carrier e y).mp hx,rfl⟩
  · intro γ
    rw [BohrSet.map_width,hw]

lemma av_uniform (S : Finset (ZMod m)) (f : ZMod m → ℝ) :
    av S f = ∑ x, uniformMass S x * f x := by
  simp only [uniformMass,ite_mul,zero_mul,sum_ite_mem,univ_inter,← mul_sum,av,div_eq_mul_inv]
  ring

lemma av_translate (S : Finset (ZMod m)) (f : ZMod m → ℝ) (v : ZMod m) :
    av S (fun x => f (x+v)) = ∑ x, uniformMass S (x-v) * f x := by
  rw [av_uniform]
  apply Fintype.sum_equiv (Equiv.addRight v)
  intro x
  simp

lemma smallShift_dilate {B : BohrSet (ZMod m)} (hB : B.Regular) {τ : ℝ≥0}
    (ht : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0)) {ε : ℝ}
    (he : 200 * ((max B.rank 1 : ℕ) : ℝ) * τ ≤ ε/10) :
    smallShift ε B.carrier (B.dilate τ).carrier := by
  have ht1 : τ ≤ 1 := ht.trans ((div_le_one (by positivity)).mpr
    (by exact_mod_cast (show 1 ≤ 100 * max B.rank 1 by omega)))
  refine ⟨by simpa using (BohrSet.carrier_mono (B:=B) ht1), ?_⟩
  intro v hv f hf hu
  rw [av_translate,av_uniform,← sum_sub_distrib]
  simp_rw [← sub_mul]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    ((BohrSet.regular_translate_variation hB ht hv).trans he))
  exact sum_le_sum fun x _ => by
    rw [abs_mul,abs_of_nonneg (hf x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu x)

lemma widen_dilate {B : BohrSet (ZMod m)} (hB : B.Regular) {τ : ℝ≥0}
    (ht : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0)) :
    ((B.carrier+(B.dilate τ).carrier).card : ℝ) ≤ 2 * B.carrier.card := by
  refine le_trans ?_ (B.card_widen_le_two hB ht)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro u hu
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hu
  exact BohrSet.add_mem_dilate (s:=1) (by simpa using hx) hy

end AV787
end

noncomputable section
namespace AV787
open Erdos787Beker Finset
open scoped Pointwise NNReal
variable {m : ℕ} [NeZero m]

theorem Ball.large {r : ℕ} (hr : 10 ≤ (r:ℝ))
    (hm : (r:ℝ)^100 ≤ Real.log (m:ℝ)) {D : Finset (ZMod m)} {l}
    (h : Ball D l) (hl : l ≤ (r:ℝ)^20) :
    1 / (1 / ((2:ℝ)^r)^(r^2)) ≤ (D.card : ℝ) := by
  obtain ⟨B,ρ,rfl,_,hd,hρ,hρ1,hw,hw'⟩ := h
  have hcard := B.size_lower_bound ρ hρ hρ1 (fun γ _ => (hw' γ).symm.le)
  rw [ZMod.card] at hcard
  have hρr : 0 < (ρ:ℝ) := by exact_mod_cast hρ
  have hm' : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  simp only [one_div, inv_inv]
  refine le_trans ?_ hcard
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow,Real.log_mul (by positivity) hm'.ne',
    Real.log_pow,Real.log_div hρr.ne' (by norm_num)]
  push_cast
  have hr' : 1 ≤ (r:ℝ) := by linarith
  have hk : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)]
  have h6 : Real.log 6 ≤ 5 := by
    linarith only [Real.log_le_sub_one_of_pos (show 0<(6:ℝ) by norm_num)]
  have hv : Real.log 6 - Real.log (ρ:ℝ) ≤ 6*(r:ℝ)^20 := by
    linarith only [hw,hl,h6,one_le_pow₀ hr' (n:=20)]
  have hv' : (B.rank:ℝ) * (Real.log 6 - Real.log (ρ:ℝ)) ≤ 6*(r:ℝ)^40 := by
    calc
      _ ≤ (B.rank:ℝ) * (6*(r:ℝ)^20) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ ≤ (r:ℝ)^20 * (6*(r:ℝ)^20) := mul_le_mul_of_nonneg_right (hd.trans hl) (by positivity)
      _ = _ := by ring
  have h3 := mul_le_mul_of_nonneg_left hk (show 0 ≤ (r:ℝ)^3 by positivity)
  have h340 := pow_le_pow_right₀ hr' (by decide : (3:ℕ) ≤ 40)
  have h401 := mul_le_mul_of_nonneg_right hr (show 0≤(r:ℝ)^40 by positivity)
  have h4100 := pow_le_pow_right₀ hr' (by decide : (41:ℕ) ≤ 100)
  linarith only [hv',hm,h3,h340,h401,h4100,show 0≤(r:ℝ)^40 by positivity]

end AV787
end

noncomputable section
namespace AV787
open Erdos787Beker Finset
open scoped Pointwise NNReal

lemma shrink_scale {r d : ℕ} (hr : 10000 ≤ (r:ℝ)) (hd : 1 ≤ d)
    (hl : (d:ℝ) ≤ (r:ℝ)^20) :
    ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ 1 / (100 * (d : ℝ≥0)) ∧
      200 * (d:ℝ) * τ ≤ (1 / ((2:ℝ)^r)^(r^2))/10 ∧
      -Real.log (τ:ℝ) + 1 ≤ (r:ℝ)^4 := by
  let K := ((2:ℝ)^r)^(r^2)
  have hk : 1 ≤ K := one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  have hkp : 0 < K := one_pos.trans_le hk
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : 0 < (d:ℝ) := one_pos.trans_le hd'
  let τ : ℝ≥0 := ⟨1/(2000*(d:ℝ)*K),by positivity⟩
  have he : (τ:ℝ) = 1/(2000*(d:ℝ)*K) := rfl
  have hp : 0 < (τ:ℝ) := by rw [he]; positivity
  refine ⟨τ,by exact_mod_cast hp,?_,?_,?_⟩
  · have ht : (τ:ℝ) ≤ 1/(100*(d:ℝ)) := by
      rw [he]
      apply one_div_le_one_div_of_le (by positivity)
      linarith only [hd',mul_le_mul_of_nonneg_left hk hdp.le]
    exact_mod_cast ht
  · rw [he]
    change _ ≤ (1/K)/10
    exact le_of_eq (by field_simp; ring)
  · have hr' : 1 ≤ (r:ℝ) := by linarith
    have hrp : 0 < (r:ℝ) := one_pos.trans_le hr'
    have hk' : Real.log K ≤ (r:ℝ)^3 := by
      have ht : Real.log 2 ≤ 1 := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
      unfold K
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right ht (show 0≤(r:ℝ)^3 by positivity)]
    have hlog := Real.log_le_log hdp hl
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have h3 : (r:ℝ) ≤ (r:ℝ)^3 := le_self_pow₀ hr' (by decide)
    rw [he,one_div,Real.log_inv,neg_neg,Real.log_mul (by positivity) hkp.ne',
      Real.log_mul (by norm_num) hdp.ne']
    linarith only [hr,h3,hk',hlog,Real.log_le_sub_one_of_pos hrp,
      Real.log_le_sub_one_of_pos (by norm_num : 0<(2000:ℝ)),
      mul_le_mul_of_nonneg_right hr (show 0≤(r:ℝ)^3 by positivity)]

lemma fine_scale {r d : ℕ} (hr : 10000 ≤ (r:ℝ)) (hd : 1 ≤ d)
    (hl : (d:ℝ) ≤ (r:ℝ)^20) :
    ∃ τ : ℝ≥0, ∀ s : ℝ≥0, 1 / 2 ≤ s → s ≤ 1 →
      0 < s*τ ∧ s*τ ≤ 1 / (100 * (d : ℝ≥0)) ∧ s*τ ≤ 1 ∧
      200 * (d:ℝ) * ↑(s*τ) ≤ (1 / ((2:ℝ)^r)^(r^2))/10 ∧
      -Real.log (↑(s*τ) : ℝ) ≤ (r:ℝ)^4 := by
  obtain ⟨τ,hτ,ht,he,hlog⟩ := shrink_scale hr hd hl
  refine ⟨τ,fun s hs hu => ?_⟩
  have hs' : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hh : s*τ ≤ τ := mul_le_of_le_one_left (by positivity) hu
  have hτ1 : τ ≤ 1 := ht.trans ((div_le_one (by positivity)).mpr
    (by exact_mod_cast (show 1 ≤ 100*d by omega)))
  refine ⟨mul_pos hs' hτ,hh.trans ht,hh.trans hτ1,?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by positivity)) he
  · have h1 : (1:ℝ)/2 ≤ (s:ℝ) := by exact_mod_cast hs
    have h2 := Real.log_le_log (by norm_num) h1
    rw [one_div,Real.log_inv] at h2
    rw [NNReal.coe_mul,Real.log_mul (by positivity) (by positivity)]
    linarith only [hlog,h2,Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]

end AV787
end

noncomputable section
namespace AV787
open Erdos787Beker Finset
open scoped Pointwise NNReal
variable {m : ℕ} [NeZero m]

lemma Fits.dilate {B : BohrSet (ZMod m)} {ρ : ℝ≥0} {l : ℝ} (h : Fits B ρ l)
    {s : ℝ≥0} (hs : 0<s) (hu : s≤1) {a : ℝ} (hl : -Real.log (s:ℝ) ≤ a)
    (hreg : (B.dilate s).Regular) : Fits (B.dilate s) (s*ρ) (l+a) := by
  obtain ⟨_,hr,hρ,hρ1,hw,hw'⟩ := h
  have hsp : 0 < (s:ℝ) := by exact_mod_cast hs
  have hρp : 0 < (ρ:ℝ) := by exact_mod_cast hρ
  refine ⟨hreg,?_,mul_pos hs hρ,(mul_le_of_le_one_left hρ.le hu).trans hρ1,?_,?_⟩
  · rw [BohrSet.dilate_rank]
    have hsl : Real.log (s:ℝ) ≤ 0 := Real.log_nonpos hsp.le (by exact_mod_cast hu)
    linarith only [hr,hl,hsl]
  · rw [NNReal.coe_mul, Real.log_mul hsp.ne' hρp.ne']
    linarith only [hw,hl]
  · intro γ
    rw [BohrSet.dilate_width,hw']

theorem Ball.shrink {r : ℕ} (hr : 10000 ≤ (r:ℝ))
    {D : Finset (ZMod m)} {l} (h : Ball D l) (hl : l ≤ (r:ℝ)^20) :
    ∃ C l', Ball C l' ∧ l' ≤ l + (r:ℝ)^4 ∧
      smallShift (1 / ((2:ℝ)^r)^(r^2)) D C ∧
      ((D+C).card : ℝ) ≤ 2 * D.card := by
  obtain ⟨B,ρ,rfl,hf⟩ := h
  have hu : ((max B.rank 1 : ℕ) : ℝ) ≤ (r:ℝ)^20 := by
    push_cast
    exact max_le (hf.2.1.trans hl) (one_le_pow₀ (by linarith))
  obtain ⟨τ,ht⟩ := fine_scale hr (le_max_right B.rank 1) hu
  obtain ⟨s,hs,hs1,hreg⟩ := (B.dilate τ).exists_regular_dilate
  rw [BohrSet.dilate_dilate] at hreg
  obtain ⟨hp,ht',hu',he,hlog⟩ := ht s hs hs1
  exact ⟨(B.dilate (s*τ)).carrier,l+(r:ℝ)^4,
    ⟨_,_,rfl,hf.dilate hp hu' hlog hreg⟩,le_rfl,
    smallShift_dilate hf.1 ht' he,widen_dilate hf.1 ht'⟩

theorem balls : CanMakeBalls := by
  refine Filter.eventually_atTop.mpr ⟨10000,fun r hr m _ ho hm => ?_⟩
  have hr' : 10000 ≤ (r:ℝ) := by exact_mod_cast hr
  exact ⟨Ball.initial,Ball.level,Ball.nonempty,Ball.symmetric,
    Ball.large (by linarith only [hr']) hm,Ball.double ho,Ball.shrink hr'⟩

end AV787
end
