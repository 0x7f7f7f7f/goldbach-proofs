import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.ExistentialPredicates
import Conjectures.CenterManuscripts.HqqDenominatorGuard.IntegerWitnesses
import Conjectures.CenterManuscripts.CuspDegreeBoundary.DprmCore.BrFinal
import Conjectures.CenterManuscripts.HqqDenominatorGuard.IntegerDefinition

-- SPDX-License-Identifier: Apache-2.0

/-! Diophantine tests for equations over ℚ(√13) in rational coordinates,
using HqqDSL from the public denominator guard proof by xiao-qiu-qiu. -/

namespace Narrow13
open HqqDSL

noncomputable def val (a b : ℚ) : ℝ := a + b * Real.sqrt 13

theorem val_zero (a b : ℚ) : val a b = 0 ↔ a = 0 ∧ b = 0 := by
  by_cases h : b = 0
  · simp [h, val]
  have hI : Irrational (Real.sqrt 13) := by
    norm_num
  refine iff_of_false (fun ha => hI.ne_rat (-a / b) ?_) (fun h' => h h'.2)
  rw [Rat.cast_div, Rat.cast_neg, eq_div_iff (by exact_mod_cast h)]
  unfold val at ha
  rw [mul_comm]
  exact eq_neg_of_add_eq_zero_right ha

theorem val_sub (a b c e : ℚ) : val (a-c) (b-e) = val a b - val c e := by
  simp only [val, Rat.cast_sub]
  ring

theorem val_mul (a b c e : ℚ) :
    val (a*c+13*b*e) (a*e+b*c) = val a b * val c e := by
  unfold val
  push_cast
  linear_combination -(b:ℝ) * (e:ℝ) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)

theorem val_inv (a b : ℚ) :
    val (a / (a^2-13*b^2)) (-b / (a^2-13*b^2)) = (val a b)⁻¹ := by
  by_cases hz : val a b = 0
  · obtain ⟨rfl,rfl⟩ := (val_zero _ _).mp hz
    simp [val]
  have he : a^2-13*b^2 ≠ 0 := by
    intro h
    have hc : val a (-b) ≠ 0 := by simpa only [ne_eq, val_zero, neg_eq_zero] using hz
    apply mul_ne_zero hz hc
    rw [← val_mul, val_zero]
    constructor
    · linear_combination h
    · ring
  apply eq_inv_of_mul_eq_one_left
  rw [← val_mul]
  have h1 : a / (a^2-13*b^2) * a + 13 * (-b / (a^2-13*b^2)) * b = 1 := by
    field_simp
    ring
  have h2 : a / (a^2-13*b^2) * b + -b / (a^2-13*b^2) * a = 0 := by
    field_simp
    ring
  simp [h1, h2, val]

variable {X : Type} [Chart X]

def Express (f : X → ℝ) : Prop :=
  ∃ a b : X → ℚ, DF a ∧ DF b ∧ ∀ x, val (a x) (b x) = f x

namespace Express
variable {f g : X → ℝ}

theorem ofPair {a b : X → ℚ} (ha : DF a) (hb : DF b) :
    Express (fun x => (a x:ℝ) + b x * Real.sqrt 13) :=
  ⟨a,b,ha,hb,fun _ => rfl⟩

theorem nat (n : ℕ) : Express (fun _ : X => (n:ℝ)) :=
  ⟨_, _, DF.const (n:ℚ), DF.const (0:ℚ), by simp [val]⟩

theorem curveD : Express (fun _ : X => (1 + Real.sqrt 13) / 2) :=
  ⟨_, _, DF.const (1/2:ℚ), DF.const (1/2:ℚ), by intro; unfold val; push_cast; ring⟩

theorem sub (hf : Express f) (hg : Express g) : Express (fun x => f x - g x) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,e,hc,he,k⟩ := hg
  exact ⟨_,_,ha.sub hc,hb.sub he,fun x => by simp only [val_sub, h, k]⟩

theorem mul (hf : Express f) (hg : Express g) : Express (fun x => f x * g x) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,e,hc,he,k⟩ := hg
  exact ⟨_,_,(ha.mul hc).add (((DF.const (13:ℚ)).mul hb).mul he),
    (ha.mul he).add (hb.mul hc),fun x => by simp only [val_mul,h,k]⟩

theorem inv (hf : Express f) : Express (fun x => (f x)⁻¹) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  have hn := (ha.pow 2).sub ((DF.const (13:ℚ)).mul (hb.pow 2))
  exact ⟨_,_,ha.div hn,hb.neg.div hn,fun x => by simp only [val_inv,h]⟩

theorem div (hf : Express f) (hg : Express g) : Express (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem pow (hf : Express f) (n : ℕ) : Express (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using (nat (X := X) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem eq (hf : Express f) (hg : Express g) : DP (fun x => f x = g x) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf.sub hg
  refine ((ha.eq (DF.const 0)).and (hb.eq (DF.const 0))).congr ?_
  intro x
  rw [← val_zero, h, sub_eq_zero]

theorem nz (hf : Express f) : DP (fun x => f x ≠ 0) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  refine ((ha.ne (DF.const 0)).or (hb.ne (DF.const 0))).congr ?_
  intro x
  simp only [← h, ne_eq, val_zero]
  tauto
end Express

def dbl (a b c e : ℚ) : Prop :=
  let d : ℝ := (1+Real.sqrt 13)/2
  ∃ i j k l : ℚ, let x : ℝ := i+j*Real.sqrt 13
                  let y : ℝ := k+l*Real.sqrt 13
                  let r := (3*x^2-d^2)/(2*y)
                  let X := r^2-2*x
                  y ≠ 0 ∧ y^2=x^3-d^2*x ∧ X=(a:ℝ)+b*Real.sqrt 13 ∧
                    r*(x-X)-y=(c:ℝ)+e*Real.sqrt 13

theorem dbl_dp {a b c e : X → ℚ} (ha : DF a) (hb : DF b) (hc : DF c) (he : DF e) :
    DP (fun t => dbl (a t) (b t) (c t) (e t)) := by
  unfold dbl
  refine DP.ex (DP.ex (DP.ex (DP.ex ?_)))
  have h := DF.id (X := (((X × ℚ) × ℚ) × ℚ) × ℚ)
  have hbase := h.fst.fst.fst.fst
  have hx := Express.ofPair h.fst.fst.fst.snd h.fst.fst.snd
  have hy := Express.ofPair h.fst.snd h.snd
  have hd := Express.curveD (X := (((X × ℚ) × ℚ) × ℚ) × ℚ)
  have h2 : Express (fun _ : (((X × ℚ) × ℚ) × ℚ) × ℚ => (2:ℝ)) := by
    simpa using Express.nat 2
  have h3 : Express (fun _ : (((X × ℚ) × ℚ) × ℚ) × ℚ => (3:ℝ)) := by
    simpa using Express.nat 3
  have hr := ((h3.mul (hx.pow 2)).sub (hd.pow 2)).div (h2.mul hy)
  have ht := (hr.pow 2).sub (h2.mul hx)
  exact hy.nz.and (((hy.pow 2).eq ((hx.pow 3).sub ((hd.pow 2).mul hx))).and
    ((ht.eq (Express.ofPair (ha.comp hbase) (hb.comp hbase))).and
      (((hr.mul (hx.sub ht)).sub hy).eq (Express.ofPair (hc.comp hbase) (he.comp hbase)))))

end Narrow13

/-! Compile the two natural inputs of an exponential graph after squaring
the two integer witnesses. We use the public DPRM theorem and the witness
restriction of the denominator guard proof. -/

namespace Narrow13
open HqqDSL HqqWitness MvPolynomial

def signed (B : ℕ) (x y : ℚ) : Prop :=
  ∃ i j : ℤ, x = (i:ℚ) ∧ y = (j:ℚ) ∧ j.natAbs ^ 2 = (B ^ ((i.natAbs ^ 2) ^ 12)) ^ 2

theorem signed_dp (hZ : IntegerTest) (B : ℕ) :
    DP (fun x : ℚ × ℚ => signed B x.1 x.2) := by
  let V := fun v : Fin 2 → ℕ => v 1 = (B ^ ((v 0) ^ 12)) ^ 2
  have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hv : PrimrecPred V :=
    Primrec.eq.comp (Primrec.fin_app.comp Primrec.id (Primrec.const (1 : Fin 2)))
      (hp.comp (hp.comp (Primrec.const B) (hp.comp
        (Primrec.fin_app.comp Primrec.id (Primrec.const (0 : Fin 2))) (Primrec.const 12)))
        (Primrec.const 2))
  obtain ⟨m, Q, hq⟩ := DprmCore.dprm_int' 2 V hv.computablePred.to_re
  let σ := (Unit ⊕ Unit) ⊕ (Fin 2 ⊕ Fin m)
  let Z : Fin 2 → MvPolynomial σ ℤ := fun i => X (Sum.inr (Sum.inl i))
  let sub : Fin 2 ⊕ Fin m → MvPolynomial σ ℤ :=
    Sum.elim (fun j => (Z j)^2) (fun j => X (Sum.inr (Sum.inr j)))
  let F : MvPolynomial σ ℤ := (X (Sum.inl (Sum.inl ())) - Z 0)^2 +
    ((X (Sum.inl (Sum.inr ())) - Z 1)^2 + (bind₁ sub Q)^2)
  have key (x : ℚ × ℚ) (z : Fin 2 ⊕ Fin m → ℤ) :
      aeval (Sum.elim (Chart.rep x) (fun i => (z i : ℚ))) F = 0 ↔
        x.1 = (z (Sum.inl 0) : ℚ) ∧ x.2 = (z (Sum.inl 1) : ℚ) ∧
          eval (Sum.elim (fun i => (((z (Sum.inl i)).natAbs ^ 2 : ℕ) : ℤ))
            (fun j => z (Sum.inr j))) Q = 0 := by
    let v : σ → ℚ := Sum.elim (Chart.rep x) (fun i => (z i : ℚ))
    let y := Sum.elim (fun i => (((z (Sum.inl i)).natAbs ^ 2 : ℕ) : ℤ))
      (fun j => z (Sum.inr j))
    have hy : (fun i => aeval v (sub i)) = (fun i => (y i : ℚ)) := by
      funext i
      cases i <;> simp [sub, v, y, Z, sq_abs]
    change aeval v F = 0 ↔ _ ∧ _ ∧ eval y Q = 0
    unfold F Z
    rw [map_add, map_pow, map_add, map_pow, map_pow, add_eq_zero_iff_of_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      sq_eq_zero_iff,
      sq_add_sq_eq_zero, map_sub, map_sub, sub_eq_zero, sub_eq_zero,
      aeval_X, aeval_X, aeval_X, aeval_X, aeval_bind₁, hy, eval_cast, Int.cast_eq_zero]
    rfl
  obtain ⟨β, hβ, R, hR⟩ := restrict hZ F
  refine ⟨β,hβ,R,fun x => ?_⟩
  rw [hR]
  constructor
  · rintro ⟨i,j,hi,hj,h⟩
    obtain ⟨w, hw⟩ := (hq (![i.natAbs^2,j.natAbs^2])).mp h
    refine ⟨Sum.elim (![i,j] : Fin 2 → ℤ) w, (key _ _).mpr ⟨hi,hj,?_⟩⟩
    have eqv : (fun a : Fin 2 => ((![i,j] : Fin 2 → ℤ) a).natAbs ^ 2) =
        ![i.natAbs^2,j.natAbs^2] := by funext a; fin_cases a <;> rfl
    rw [← eqv] at hw
    exact hw
  · rintro ⟨z,hz⟩
    obtain ⟨hi,hj,ht⟩ := (key x z).mp hz
    exact ⟨_,_,hi,hj,(hq (fun i => (z (Sum.inl i)).natAbs ^ 2)).mpr
      ⟨fun j => z (Sum.inr j),ht⟩⟩

theorem integral_dp (hZ : IntegerTest) : DP (fun x : ℚ => ∃ i : ℤ, (i:ℚ) = x) := by
  obtain ⟨m,P,hp⟩ := hZ
  let f : Fin (m+1) → Unit ⊕ Fin m := Fin.cons (Sum.inl ()) Sum.inr
  refine ⟨Fin m, inferInstance, rename f P, fun x => ?_⟩
  dsimp only
  rw [← hp]
  apply exists_congr
  intro w
  rw [aeval_rename]
  have he : (Sum.elim (Chart.rep x) w) ∘ f = (Fin.cons x w : Fin (m+1) → ℚ) := by
    funext i
    cases i using Fin.cases <;> simp [f]
  rw [he]

end Narrow13

/-! Rational order as a Diophantine relation. The four-square scaling is
also used by the community theorem HqqIntervalProjection. -/
namespace Narrow13
open HqqDSL
variable {X : Type} [Chart X]

lemma positiveSquares (r : ℚ) : 0 ≤ r ↔
    ∃ a b c d : ℚ, a^2 + b^2 + c^2 + d^2 = r := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,e⟩ := Nat.sum_four_squares (r.num.natAbs * r.den)
    have he : (a : ℚ)^2 + (b : ℚ)^2 + (c : ℚ)^2 + (d : ℚ)^2 =
        (r.num.natAbs:ℚ) * r.den := by exact_mod_cast e
    have hnum : (r.num.natAbs:ℚ) = (r.num:ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h)]
    have hd : (r.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
    refine ⟨a / (r.den:ℚ), b / (r.den:ℚ), c / (r.den:ℚ), d / (r.den:ℚ), ?_⟩
    rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← add_div,
      he, hnum, ← Rat.mul_den_eq_num, mul_assoc, ← sq, mul_div_cancel_right₀ _ (pow_ne_zero _ hd)]
  · rintro ⟨a,b,c,d,rfl⟩
    positivity

theorem nonneg_dp {f : X → ℚ} (hf : DF f) : DP (fun x => 0 ≤ f x) := by
  simp_rw [positiveSquares]
  refine DP.ex (DP.ex (DP.ex (DP.ex ?_)))
  have h := DF.id (X := (((X × ℚ) × ℚ) × ℚ) × ℚ)
  exact ((((h.fst.fst.fst.snd.pow 2).add (h.fst.fst.snd.pow 2)).add
    (h.fst.snd.pow 2)).add (h.snd.pow 2)).eq (hf.comp h.fst.fst.fst.fst)

theorem le_dp {f g : X → ℚ} (hf : DF f) (hg : DF g) : DP (fun x => f x ≤ g x) :=
  (nonneg_dp (hg.sub hf)).congr (fun _ => sub_nonneg)

theorem lt_dp {f g : X → ℚ} (hf : DF f) (hg : DF g) : DP (fun x => f x < g x) :=
  ((le_dp hf hg).and (hf.ne hg)).congr (fun _ => lt_iff_le_and_ne.symm)

end Narrow13

/-! A nonzero integer clearing the denominator is enough. The reduced
numerator has the least absolute value among all the resulting numerators,
so it gives the weakest width bound. -/

namespace Narrow13
open HqqDSL HqqWitness

def certificate (B : ℕ) (u a b : ℚ) : Prop :=
  ∃ v w : ℚ, (∃ i : ℤ, (i:ℚ) = v) ∧ v ≠ 0 ∧ signed B (u*v) w ∧ 0 ≤ w ∧ b-a < w⁻¹

lemma width_iff (B : ℕ) (hB : 1 < B) (u a b : ℚ) :
    certificate B u a b ↔ b-a < ((B:ℚ)^(u.num.natAbs^24))⁻¹ := by
  constructor
  · rintro ⟨v,w,⟨d,rfl⟩,hd,⟨i,j,hi,hj,he⟩,hw,hlt⟩
    have hj' : 0 ≤ j := by rw [hj] at hw; exact_mod_cast hw
    have hpow : j.natAbs = B^(i.natAbs^24) := by
      rw [← pow_mul i.natAbs 2 12] at he
      norm_num at he
      nlinarith
    have hw' : w = (B:ℚ)^(i.natAbs^24) := by
      rw [hj, ← Int.natAbs_of_nonneg hj', Int.cast_natCast, hpow, Nat.cast_pow]
    have hu : u = Rat.divInt i d := by
      rw [Rat.divInt_eq_div]
      exact (eq_div_iff hd).mpr hi
    have hm : u.num.natAbs ≤ i.natAbs := by
      by_cases hi0 : i = 0
      · have hzero : u = 0 := by rw [hu,hi0,Rat.divInt_eq_div]; simp
        simp [hi0,hzero]
      · have hdd : d ≠ 0 := by exact_mod_cast hd
        rw [hu]
        exact Nat.le_of_dvd (Int.natAbs_pos.mpr hi0)
          (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd i hdd))
    rw [hw'] at hlt
    have hb : (1:ℚ) ≤ B := by exact_mod_cast hB.le
    apply lt_of_lt_of_le hlt
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (pow_pos (lt_of_lt_of_le zero_lt_one hb) _)
      (pow_le_pow_right₀ hb (Nat.pow_le_pow_left hm _))
  · intro h
    let t := B^(u.num.natAbs^24)
    refine ⟨u.den,(B:ℚ)^(u.num.natAbs^24),⟨u.den,by simp⟩,
      Nat.cast_ne_zero.mpr u.den_ne_zero,⟨u.num,(t:ℤ),Rat.mul_den_eq_num u,?_,?_⟩,
      by positivity,h⟩
    · simp [t]
    · rw [Int.natAbs_natCast, ← pow_mul u.num.natAbs 2 12]

variable {X : Type} [Chart X]
theorem width_dp (hZ : IntegerTest) (B : ℕ) (hB : 1 < B)
    {u a b : X → ℚ} (hu : DF u) (ha : DF a) (hb : DF b) :
    DP (fun x => b x - a x < ((B:ℚ)^((u x).num.natAbs^24))⁻¹) := by
  simp_rw [← width_iff B hB]
  unfold certificate
  refine DP.ex (DP.ex ?_)
  have h := DF.id (X := (X × ℚ) × ℚ)
  have hv := h.fst.snd
  have hw := h.snd
  have ht := h.fst.fst
  exact ((integral_dp hZ).comp hv).and ((hv.ne (DF.const 0)).and
    (((signed_dp hZ B).comp (((hu.comp ht).mul hv).pair hw)).and
      ((nonneg_dp hw).and (lt_dp ((hb.sub ha).comp ht) hw.inv))))

theorem between_dp (hZ : IntegerTest) {a b : X → ℚ} (ha : DF a) (hb : DF b) :
    DP (fun x => ∃ z : ℤ, a x ≤ (z:ℚ) ∧ (z:ℚ) ≤ b x) := by
  have h := DF.id (X := X × ℚ)
  have hs : DP (fun x => ∃ t : ℚ, (∃ z : ℤ, (z:ℚ) = t) ∧ a x ≤ t ∧ t ≤ b x) :=
    DP.ex (((integral_dp hZ).comp h.snd).and
      ((le_dp (ha.comp h.fst) h.snd).and (le_dp h.snd (hb.comp h.fst))))
  apply hs.congr
  intro x
  constructor
  · rintro ⟨t,⟨z,rfl⟩,ha',hb'⟩
    exact ⟨z,ha',hb'⟩
  · rintro ⟨z,ha',hb'⟩
    exact ⟨z,⟨z,rfl⟩,ha',hb'⟩
end Narrow13

/-! Assemble the two doubling tests and the arithmetic conditions. -/
namespace Narrow13
open HqqDSL HqqWitness MvPolynomial

def InvNorm (u : ℚ) : Prop :=
  ∃ a b c e : ℚ, dbl a b c e ∧ u*(a^2-13*b^2)=1

def Ordinate (c e : ℚ) : Prop := ∃ a b : ℚ, dbl a b c e

def narrow (B : ℕ) (u a b : ℚ) : Prop :=
  InvNorm u ∧ Ordinate a b ∧ (∃ z : ℤ, a ≤ (z:ℚ) ∧ (z:ℚ) ≤ b) ∧
    b-a < ((B:ℚ)^(u.num.natAbs^24))⁻¹

theorem invNorm_dp : DP InvNorm := by
  change DP (fun u : ℚ => ∃ a b c e : ℚ, dbl a b c e ∧ u*(a^2-13*b^2) = 1)
  refine DP.ex (DP.ex (DP.ex (DP.ex ?_)))
  have h := DF.id (X := (((ℚ × ℚ) × ℚ) × ℚ) × ℚ)
  have hu := h.fst.fst.fst.fst
  have ha := h.fst.fst.fst.snd
  have hb := h.fst.fst.snd
  exact (dbl_dp ha hb h.fst.snd h.snd).and
    ((hu.mul ((ha.pow 2).sub ((DF.const (13:ℚ)).mul (hb.pow 2)))).eq (DF.const 1))

theorem ordinate_dp : DP (fun x : ℚ × ℚ => Ordinate x.1 x.2) := by
  unfold Ordinate
  refine DP.ex (DP.ex ?_)
  have h := DF.id (X := ((ℚ × ℚ) × ℚ) × ℚ)
  exact dbl_dp h.fst.snd h.snd h.fst.fst.fst h.fst.fst.snd

theorem narrow_dp (hZ : IntegerTest) (B : ℕ) (hB : 1 < B) :
    DP (fun x : ℚ × ℚ × ℚ => narrow B x.1 x.2.1 x.2.2) := by
  have h := DF.id (X := ℚ × ℚ × ℚ)
  exact (invNorm_dp.comp h.fst).and ((ordinate_dp.comp h.snd).and
    ((between_dp hZ h.snd.fst h.snd.snd).and
      (width_dp hZ B hB h.fst h.snd.fst h.snd.snd)))

theorem project (hZ : IntegerTest) (B : ℕ) (hB : 1 < B) :
    ∃ m : ℕ, ∃ P : MvPolynomial (Fin 3 ⊕ Fin m) ℤ, ∀ u a b : ℚ,
      narrow B u a b ↔ ∃ w : Fin m → ℚ,
        aeval (Sum.elim (![u,a,b] : Fin 3 → ℚ) w) P = 0 := by
  obtain ⟨β,hβ,P,hP⟩ := narrow_dp hZ B hB
  let := Fintype.ofFinite β
  let m := Fintype.card β
  let e : β ≃ Fin m := Fintype.equivFin β
  let idx : (Unit ⊕ Unit ⊕ Unit) → Fin 3 :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))
  let σ : (Unit ⊕ Unit ⊕ Unit) ⊕ β → Fin 3 ⊕ Fin m := Sum.map idx e
  refine ⟨m,rename σ P, fun u a b => ?_⟩
  have he (w : Fin m → ℚ) :
      aeval (Sum.elim (![u,a,b] : Fin 3 → ℚ) w) (rename σ P) =
        aeval (Sum.elim (Chart.rep (u,a,b)) (w ∘ e)) P := by
    rw [aeval_rename]
    congr 2
    funext i
    rcases i with (i|i|i)|j <;> rfl
  refine (hP (u,a,b)).trans ?_
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v ∘ e.symm,?_⟩
    rw [he, show (v ∘ e.symm) ∘ e = v by funext i; simp]
    exact hv
  · rintro ⟨w,hw⟩
    exact ⟨w ∘ e, (he w).symm.trans hw⟩

end Narrow13

theorem Conjectures.CenterManuscripts.HqqIntervalDefinition : (by
  classical
  exact let d : ℝ := (1+Real.sqrt 13)/2; let dbl := fun (a b c e : ℚ) => ∃ i j k l : ℚ, let x : ℝ := i+j*Real.sqrt 13; let y : ℝ := k+l*Real.sqrt 13; let r := (3*x^2-d^2)/(2*y); let X := r^2-2*x; y ≠ 0 ∧ y^2=x^3-d^2*x ∧ X=(a:ℝ)+b*Real.sqrt 13 ∧ r*(x-X)-y=(c:ℝ)+e*Real.sqrt 13; let U := fun u : ℚ => ∃ a b c e : ℚ, dbl a b c e ∧ u*(a^2-13*b^2)=1; let Y := fun c e : ℚ => ∃ a b : ℚ, dbl a b c e; let narrow := fun (B : ℕ) (u a b : ℚ) => U u ∧ Y a b ∧ (∃ z : ℤ, a ≤ (z:ℚ) ∧ (z:ℚ) ≤ b) ∧ b-a < ((B:ℚ)^(u.num.natAbs^24))⁻¹; (∀ B : ℕ, 1 < B → ∃ m : ℕ, ∃ P : MvPolynomial (Fin 3 ⊕ Fin m) ℤ, ∀ u a b : ℚ, (narrow B u a b ↔ ∃ w : (Fin m → ℚ), MvPolynomial.aeval (Sum.elim (![u,a,b] : Fin 3 → ℚ) w) P = 0))) := by
  exact Narrow13.project HqqTwin.integer
