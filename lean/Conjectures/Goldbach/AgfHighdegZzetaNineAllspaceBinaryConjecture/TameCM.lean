import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.SpectralCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SampleSpread, ChannelTest and BoundedSupport in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


section
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace NineCM.Fejer

export Cubic81.Fejer (synth anorm anorm_nonneg anorm_conj synth_wave wave_synth synth_one synth_mul
   synth_mul_ne synth_conj anorm_one anorm_mul_le anorm_circle_le synth_circle_support
   circle synth_circle_mul Envelope discounted)
open Cubic81.Fejer (Envelope)

open Edge Residue

variable {M N : ℕ} {R D A B C : ℝ}

def tiny (M : ℕ) (R : ℝ) (x : Grid N) : Prop :=
  ∃ v : Triple, reduce N v = x ∧ ‖v‖ ≤ R ∧ res M v = 0

theorem tiny.mono {x : Grid N} (h : tiny M R x) (hd : R ≤ D) : tiny M D x := by
  obtain ⟨v,hv,hb,hr⟩ := h
  exact ⟨v,hv,hb.trans hd,hr⟩

theorem tiny.add {x y : Grid N} (h : tiny M R x) (h' : tiny M D y) : tiny M (R + D) (x+y) := by
  obtain ⟨v,rfl,hv,hv'⟩ := h
  obtain ⟨w,rfl,hw,hw'⟩ := h'
  exact ⟨v+w,by rw [map_add], (norm_add_le _ _).trans (add_le_add hv hw),
    by rw [map_add,hv',hw',add_zero]⟩

theorem tiny.neg {x : Grid N} (h : tiny M R x) : tiny M R (-x) := by
  obtain ⟨v,rfl,hv,hv'⟩ := h
  exact ⟨-v,by simp,by simpa using hv,by simp [hv']⟩

theorem tiny.zero (M N : ℕ) (hR : 0 ≤ R) : tiny M R (0 : Grid N) :=
  ⟨0, by simp, by simpa, by simp⟩

variable [NeZero N] {F G : Freq N → ℂ}

/-- Bounded physical coefficients in a specified congruence neighbourhood of the origin. -/
structure Tame (M : ℕ) (R B : ℝ) (F : Freq N → ℂ) : Prop where
  mass : anorm F ≤ B
  loc : ∀ x, synth F x ≠ 0 → tiny M R x

theorem Tame.pos (h : Tame M R B F) : 0 ≤ B := (anorm_nonneg _).trans h.mass

theorem Tame.mono (h : Tame M R B F) (hd : R ≤ D) (hc : B ≤ C) : Tame M D C F :=
  ⟨h.mass.trans hc,fun x hx => (h.loc x hx).mono hd⟩

theorem Tame.mul (h : Tame M R B F) (h' : Tame M D C G) :
    Tame M (R+D) (B*C) (F*G) := by
  refine ⟨(anorm_mul_le _ _).trans (mul_le_mul h.mass h'.mass (anorm_nonneg _) h.pos),?_⟩
  intro x hx
  obtain ⟨y,z,hy,hz,rfl⟩ := synth_mul_ne hx
  exact (h.loc y hy).add (h'.loc z hz)

/-- A single physical average with at least A distinct shifts, followed by a tame factor. -/
def SpreadAtom (M : ℕ) (R A B : ℝ) (F : Freq N → ℂ) : Prop :=
  ∃ (s : Finset (Grid N)) (β : Grid N → ℂ) (P : Freq N → ℂ),
    A ≤ s.card ∧ (∀ i ∈ s, tiny M R i) ∧ (∀ i, ‖β i‖ = 1) ∧
      Tame M R B P ∧ F = circle s id β * P

abbrev Spread (M : ℕ) (R A B : ℝ) (F : Freq N → ℂ) := Envelope (SpreadAtom M R A) B F

theorem Spread.nonneg (h : Spread M R A B F) : 0 ≤ B := by
  refine Cubic81.Fejer.Envelope.nonneg h ?_
  rintro a f ⟨_,_,_,_,_,_,hh,_⟩
  exact hh.pos

theorem Spread.mul (h : Spread M R A B F) (h' : Tame M D C G) (hd : 0 ≤ D) :
    Spread M (R+D) A (B*C) (F*G) := by
  refine Cubic81.Fejer.Envelope.map h (LinearMap.mulRight ℂ G) h'.pos ?_
  rintro c z ⟨s,β,P,hs,hm,hβ,hp,rfl⟩
  exact .atom ⟨s,β,P*G,hs, fun i hi => (hm i hi).mono (le_add_of_nonneg_right hd),
    hβ,hp.mul h',mul_assoc _ _ _⟩


theorem Tame.zero : Tame M R 0 (0 : Freq N → ℂ) := by
  constructor <;> simp [anorm,synth]

theorem Tame.one : Tame M 0 1 (1 : Freq N → ℂ) := by
  refine ⟨anorm_one.le,?_⟩
  intro y hy
  rw [synth_one] at hy
  by_cases he : y = 0
  · exact he.symm ▸ tiny.zero M N le_rfl
  simp [he] at hy

theorem Tame.add (h : Tame M R B F) (h' : Tame M R C G) : Tame M R (B+C) (F+G) := by
  have hs (x : Grid N) : synth (F+G) x = synth F x + synth G x := by
    simp [synth,add_mul,expect_add_distrib]
  constructor
  · refine le_trans ?_ (add_le_add h.mass h'.mass)
    simp only [anorm,hs,←sum_add_distrib]
    exact sum_le_sum fun _ _ => norm_add_le _ _
  · intro x hx
    by_cases hy : synth F x = 0
    · exact h'.loc _ (by simpa [hs,hy] using hx)
    exact h.loc _ hy

theorem Tame.scale (h : Tame M R B F) (c : ℂ) : Tame M R (‖c‖ * B) (c • F) := by
  have hs (x : Grid N) : synth (c • F) x = c * synth F x := by
    simp only [synth,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_expect]
  constructor
  · simp only [anorm,hs,norm_mul,←mul_sum]
    exact mul_le_mul_of_nonneg_left h.mass (norm_nonneg _)
  · intro x hx
    exact h.loc _ (right_ne_zero_of_mul ((hs x) ▸ hx))

theorem Tame.sum {ι : Type*} {f : ι → Freq N → ℂ} {c : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Tame M R (c i) (f i)) :
    Tame M R (∑ i ∈ s, c i) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Tame.pow (h : Tame M R B F) (n : ℕ) :
    Tame M (n * R) (B ^ n) (F ^ n) := by
  induction n with
  | zero => simpa using (one (M := M) (N := N))
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem Tame.average {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {u : ι → Grid N}
    {β : ι → ℂ} (hu : ∀ i ∈ s, tiny M R (u i)) (hb : ∀ i ∈ s, ‖β i‖ = 1) :
    Tame M R 1 (circle s u β) := by
  refine ⟨anorm_circle_le hs u hb,?_⟩
  intro x hx
  by_contra h
  exact hx (synth_circle_support s u β fun i hi he => h (he ▸ hu i hi))

theorem Spread.tame (h : Spread M R A B F) (ha : 0 < A) :
    Tame M (2*R) B F := by
  induction h with
  | atom h =>
    obtain ⟨s,β,P,hs,hm,hβ,hp,rfl⟩ := h
    have hs₀ : s.Nonempty := card_pos.mp (by exact_mod_cast (ha.trans_le hs))
    rw [two_mul]
    simpa only [one_mul] using
      (Tame.average (u := id) hs₀ hm (fun i _ => hβ i)).mul hp
  | zero => exact .zero
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale c _ h₁ => exact h₁.scale c
  | mono _ h h₁ => exact h₁.mono le_rfl h

theorem Spread.enlarge (h : Spread M R A B F) {U : ℝ} (hd : R ≤ D) (hu : U ≤ A) :
    Spread M D U B F := by
  induction h with
  | atom h =>
    obtain ⟨s,β,P,hs,hm,hβ,hp,rfl⟩ := h
    exact .atom ⟨s,β,P,hu.trans hs,fun i hi => (hm i hi).mono hd,hβ,hp.mono hd le_rfl,rfl⟩
  | zero => exact .zero
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale c _ h₁ => exact h₁.scale c
  | mono _ h h₁ => exact h₁.mono h

end NineCM.Fejer

end
end
section

/-! A degree bound simultaneously controls support and the logarithm of the Fourier norm. -/

noncomputable section
open Finset Filter Cubic81.Rank
open scoped Classical BigOperators Topology
namespace NineCM.Fejer

open Edge
open scoped ComplexConjugate

variable {M N : ℕ} [NeZero N] {R B C : ℝ} {F : Freq N → ℂ}

theorem Tame.comp_conj (h : Tame M R B F) :
    Tame M R B (fun ξ => conj (F ξ)) := by
  refine ⟨(anorm_conj F).le.trans h.mass,?_⟩
  intro x hx
  rw [synth_conj] at hx
  have hh := h.loc (-x) (fun he => hx (by rw [he,map_zero]))
  simpa only [neg_neg] using hh.neg

theorem Tame.real (h : Tame M R B F) : Tame M R B (fun ξ => ((F ξ).re:ℂ)) := by
  have he : (fun ξ => ((F ξ).re:ℂ)) =
      ((2:ℂ)⁻¹) • (F + (fun ξ => conj (F ξ))) := by
    funext ξ
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    apply Complex.ext <;> norm_num
    ring
  rw [he]
  refine ((h.add h.comp_conj).scale _).mono le_rfl ?_
  rw [norm_inv,Complex.norm_ofNat]
  linarith

theorem Tame.imag (h : Tame M R B F) : Tame M R B (fun ξ => ((F ξ).im:ℂ)) := by
  have he : (fun ξ => ((F ξ).im:ℂ)) =
      (fun ξ => (((-Complex.I • F) ξ).re:ℂ)) := by
    funext ξ
    simp [Complex.mul_re]
  rw [he]
  have hr := (h.scale (-Complex.I)).real
  rwa [Cubic81.metric_neg,Complex.norm_I,one_mul] at hr

def TameReal (M : ℕ) (R B : ℝ) (f : Freq N → ℝ) : Prop :=
  Tame M (B*R) (Real.exp B) (fun ξ => (f ξ : ℂ))

variable {f g : Freq N → ℝ}

theorem TameReal.tame (h : TameReal M R B f) :
    Tame M (B*R) (Real.exp B) (fun ξ => (f ξ:ℂ)) := h

theorem TameReal.mono (h : TameReal M R B f) (hR : 0 ≤ R) (hc : B ≤ C) :
    TameReal M R C f :=
  h.tame.mono (mul_le_mul_of_nonneg_right hc hR) (Real.exp_le_exp.mpr hc)

theorem TameReal.cst (M : ℕ) (hR : 0 ≤ R) (hB : 0 ≤ B) (x : ℝ) (hx : |x| ≤ Real.exp B) :
    TameReal M R B (fun _ : Freq N => x) := by
  have he := Tame.one (M := M) (N := N)
  have hc := (he.scale (x:ℂ)).mono (C := Real.exp B) (mul_nonneg hB hR)
  simp only [Complex.norm_real,Real.norm_eq_abs,mul_one] at hc
  exact (by simpa only [TameReal,Pi.smul_def,Pi.one_def,smul_eq_mul,mul_one] using hc hx)

theorem TameReal.zero : TameReal M R B (fun _ : Freq N => 0) := by
  unfold TameReal
  simp only [Complex.ofReal_zero]
  exact (Tame.zero (M := M) (R := B*R) (N := N)).mono le_rfl (Real.exp_pos _).le

theorem TameReal.one : TameReal M R 0 (fun _ : Freq N => 1) := by
  simpa only [TameReal,zero_mul,Real.exp_zero,Complex.ofReal_one,Pi.one_def] using
    (Tame.one (M := M) (N := N))

theorem TameReal.mul (h : TameReal M R B f) (h' : TameReal M R C g) :
    TameReal M R (B+C) (fun ξ => f ξ * g ξ) := by
  simp only [TameReal,add_mul,Real.exp_add,Complex.ofReal_mul]
  exact h.tame.mul h'.tame

theorem TameReal.neg (h : TameReal M R B f) : TameReal M R B (fun ξ => -f ξ) := by
  have ho : ‖(1:ℂ)‖ = 1 := by simp
  simpa only [TameReal,Complex.ofReal_neg,Cubic81.metric_neg,ho,one_mul,Pi.smul_def,smul_eq_mul,
    neg_mul] using h.tame.scale (-1)

theorem TameReal.add (h : TameReal M R B f) (h' : TameReal M R B g) (hR : 0 ≤ R) :
    TameReal M R (B+1) (fun ξ => f ξ + g ξ) := by
  simp only [TameReal,Complex.ofReal_add]
  refine (h.tame.add h'.tame).mono (by linarith) ?_
  rw [Real.exp_add,←mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le

theorem TameReal.flip (h : TameReal M R B f) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    TameReal M R (B+1) (fun ξ => 1 - f ξ) := by
  simpa only [sub_eq_add_neg] using (TameReal.one.mono hR hB).add h.neg hR

theorem TameReal.prod {I : Type} (s : Finset I) {f : I → Freq N → ℝ}
    (h : ∀ i ∈ s, TameReal M R B (f i)) :
    TameReal M R (s.card*B) (fun ξ => ∏ i ∈ s, f i ξ) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,card_empty,Nat.cast_zero,zero_mul]; exact TameReal.one
  | insert i s hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,
      one_mul,add_comm (_*B) B]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem TameReal.pow (h : TameReal M R B f) (n : ℕ) :
    TameReal M R (n*B) (fun ξ => f ξ ^ n) := by
  simpa only [prod_const,card_range] using
    (TameReal.prod (range n) (f := fun _ => f) (fun _ _ => h))

theorem TameReal.sum {I : Type} (s : Finset I) {f : I → Freq N → ℝ}
    (h : ∀ i ∈ s, TameReal M R B (f i)) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hs : s.card ≤ Real.exp C) :
    TameReal M R (B+C) (fun ξ => ∑ i ∈ s, f i ξ) := by
  have he : (fun ξ => ((∑ i ∈ s, f i ξ) : ℂ)) =
      ∑ i ∈ s, (fun ξ => (f i ξ : ℂ)) := by
    funext ξ
    rw [Finset.sum_apply]
  unfold TameReal
  simp only [Complex.ofReal_sum]
  rw [he]
  refine (Tame.sum (c := fun _ => Real.exp B) s (fun i hi => (h i hi).tame)).mono
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) hR) ?_
  rw [sum_const,nsmul_eq_mul,add_comm,Real.exp_add]
  exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le

end NineCM.Fejer

end
end

section

/-! Exact support and Fourier-norm bounds for the smooth layer polynomials. -/

noncomputable section
open Finset Filter Cubic81.Rank
open scoped Classical BigOperators Topology
namespace NineCM.Fejer

open Edge Cubic81.Fejer.Trials

variable {M N : ℕ} [NeZero N] {r B : ℝ} {f : Freq N → ℝ}

theorem TameReal.coin (h : TameReal M r B f) (hr : 0 ≤ r) (hB : 0 ≤ B) (b : Bool) :
    TameReal M r (B+1) (fun ξ => Cubic81.Fejer.Trials.coin (f ξ) b) := by
  cases b
  · exact h.flip hr hB
  · exact h.mono hr (le_add_of_nonneg_right zero_le_one)

theorem TameReal.test (h : TameReal M r B f) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (I : Type) [Fintype I] (a : ℝ) :
    TameReal M r (Fintype.card I * (B+2)) (fun ξ => Cubic81.Fejer.Trials.test I a (f ξ)) := by
  let p (v : I → Bool) (ξ : Freq N) :=
    if (Fintype.card I:ℝ)*a ≤ ∑ i, bit (v i) then ∏ i, Cubic81.Fejer.Trials.coin (f ξ) (v i) else 0
  have hp (v : I → Bool) : TameReal M r (Fintype.card I * (B+1)) (p v) := by
    unfold p
    split
    · simpa only [card_univ] using TameReal.prod univ (f := fun i ξ => Cubic81.Fejer.Trials.coin (f ξ) (v i))
        (fun _ _ => h.coin hr hB _)
    exact TameReal.zero
  have ht : ((univ : Finset (I → Bool)).card : ℝ) ≤ Real.exp (Fintype.card I) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
      show (Fintype.card I:ℝ) = Fintype.card I * (1:ℝ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  have hv := TameReal.sum univ (fun v _ => hp v) hr (Nat.cast_nonneg _) ht
  rwa [show Fintype.card I * (B+1) + Fintype.card I = Fintype.card I * (B+2) by ring] at hv

theorem TameReal.smooth (h : TameReal M r B f) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (R n : ℕ) (u a : ℝ) :
    TameReal M r ((R:ℝ)*(B+2)*(n:ℝ)^7) (fun ξ => Cubic81.Fejer.Trials.smooth R n u a (f ξ)) := by
  have he (j : ℕ) (hj : j ∈ range n) : TameReal M r ((R:ℝ)*(B+2)*(n:ℝ)^6)
      (fun ξ => stage R (j+1) u a (f ξ)) := by
    have hx := h.test hr hB (Fin (Cubic81.Fejer.Trials.width R (j+1))) (target a u (j+1))
    rw [Fintype.card_fin,Cubic81.Fejer.Trials.width,Nat.cast_mul,Nat.cast_pow,mul_right_comm] at hx
    exact hx.mono hr (by gcongr; exact mem_range.mp hj)
  have hv := TameReal.prod (range n) (fun j hj => he j hj)
  rwa [card_range,show (n:ℝ)*(R*(B+2)*(n:ℝ)^6) = (R:ℝ)*(B+2)*(n:ℝ)^7 by ring] at hv

def bandCost (R n : ℕ) (u B : ℝ) :=
  ((levels u).card + 1 : ℝ) * ((R:ℝ)*(B+2)*(n:ℝ)^7+1)

theorem TameReal.band (h : TameReal M r B f) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (R n : ℕ) (u : ℝ) (i : ℕ) :
    TameReal M r (bandCost R n u B) (fun ξ => Cubic81.Fejer.Trials.band R n u (f ξ) i) := by
  let s := (levels u).filter (i < ·)
  let D := (R:ℝ)*(B+2)*(n:ℝ)^7
  have hD : 0 ≤ D := by unfold D; positivity
  have hb (j : ℕ) := h.smooth hr hB R n u (height u j)
  have ha := TameReal.prod s (fun j _ => (hb j).flip hr hD)
  apply ((hb i).mul ha).mono hr
  change D + (s.card:ℝ)*(D+1) ≤ ((levels u).card+1:ℝ)*(D+1)
  rw [add_mul,one_mul,add_comm (_*_) (D+1)]
  exact add_le_add (le_add_of_nonneg_right zero_le_one)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity))

theorem TameReal.pad (h : TameReal M r B f) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (k : ℕ) : TameReal M r ((k:ℝ)*(B+2)) (fun ξ => Cubic81.Fejer.Trials.pad k (f ξ)) := by
  have he (j) (hj : j ∈ range k) : TameReal M r ((k:ℝ)*(B+1)) (fun ξ => (1 - f ξ)^j) :=
    ((h.flip hr hB).pow j).mono hr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hj).le) (by positivity))
  have hs : ((range k).card:ℝ) ≤ Real.exp (k:ℝ) := by
    rw [card_range]; linarith [Real.add_one_le_exp (k:ℝ)]
  have hv := TameReal.sum _ he hr (Nat.cast_nonneg k) hs
  rwa [show (k:ℝ)*(B+1)+k = (k:ℝ)*(B+2) by ring] at hv

end NineCM.Fejer

end
end

section
noncomputable section
open scoped Classical
namespace NineCM.Fejer
open Edge
variable {N : ℕ} [NeZero N]

structure PolynomialInput (r B u : ℝ) (b p f : Freq N → ℝ) : Prop where
  radius : 0 ≤ r
  budget : 0 ≤ B
  amplitude : Tame 1 r 1 (fun ξ => (b ξ:ℂ))
  bound : ∀ ξ, b ξ ∈ Set.Icc (0:ℝ) 1
  level : TameReal 1 r B p
  range : ∀ ξ, p ξ ∈ Set.Icc (0:ℝ) 1
  accuracy : ∀ ξ, |p ξ-f ξ| ≤ u

/-- The experiment returns a multiplier between zero and one, with a lower
tail estimate whenever the observed cost is above the requested threshold. -/
structure Captured [NeZero N] (M : ℕ) (R H a κ d V : ℝ) (f J : Freq N → ℝ) : Prop where
  range : ∀ ξ, 0 ≤ J ξ ∧ J ξ ≤ 1
  upper : ∀ ξ, a + 3*d ≤ f ξ → 1 - J ξ ≤ 4 * Real.exp (-(d^2/(2*V))*H)
  spread : Spread M (2*R) (Real.exp (a*H)) (Real.exp (2*(κ*H))) (fun ξ => (J ξ:ℂ))


end NineCM.Fejer
end
end
