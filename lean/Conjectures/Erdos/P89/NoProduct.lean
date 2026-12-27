import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- NoProduct -/
section
noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem leading_nonneg {P : ℝ[X]} (hd : 0 < P.natDegree)
    (h : ∀ n : ℕ, 0 ≤ P.eval (n:ℝ)) : 0 ≤ P.leadingCoeff := by
  by_contra! hn
  have ht := (-P).tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp (by simpa))
    (by rw [leadingCoeff_neg]; exact neg_nonneg.mpr hn.le)
  obtain ⟨n,hn⟩ := ((ht.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_gt_atTop 0)).exists
  simp only [Function.comp_apply,eval_neg] at hn
  linarith [h n]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem degree_comparison {P Q : ℝ[X]} (h : ∀ n : ℕ, 0 ≤ P.eval (n:ℝ))
    (he : ∀ n : ℕ, P.eval (n:ℝ) ≤ Q.eval (n:ℝ)) : P.natDegree ≤ Q.natDegree := by
  by_contra! hd
  have hp := lt_of_le_of_lt (Nat.zero_le _) hd
  have h₁ := leading_nonneg hp h
  have h₂ := leading_nonneg (P:= -(P-Q)) (by
      rw [natDegree_neg,natDegree_sub_eq_left_of_natDegree_lt hd]
      exact hp) (by intro n; simpa using he n)
  rw [leadingCoeff_neg,leadingCoeff_sub_of_degree_lt (degree_lt_degree hd)] at h₂
  have h₀ := leadingCoeff_eq_zero.mp (le_antisymm (neg_nonneg.mp h₂) h₁)
  simp [h₀] at hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem even_start {P : ℝ[X]} (h : ∀ n : ℤ, 0 < P.eval (n:ℝ))
    (h₀ : ∃ n : ℤ, P.eval (n:ℝ) ≠ P.eval 0) : 2 ≤ P.natDegree := by
  by_contra! hd
  have ht := eq_X_add_C_of_natDegree_le_one (p:=P) (by omega)
  have hv (n : ℤ) : 0 < P.coeff 1 * n + P.coeff 0 := by
    simpa using (show 0 < eval (n:ℝ) (C (P.coeff 1) * X + C (P.coeff 0)) from
      ht ▸ h n)
  have hz : P.coeff 1 = 0 := by
    rcases lt_trichotomy 0 (P.coeff 1) with ha|ha|ha
    · obtain ⟨n,hn⟩ := exists_int_gt (P.coeff 0 / P.coeff 1)
      have hu := (div_lt_iff₀ ha).mp hn
      have hw := hv (-n)
      push_cast at hw
      nlinarith
    · exact ha.symm
    obtain ⟨n,hn⟩ := exists_int_gt (P.coeff 0 / (-P.coeff 1))
    have hu := (div_lt_iff₀ (by linarith : 0 < - P.coeff 1)).mp hn
    nlinarith [hv n]
  obtain ⟨n,hn⟩ := h₀
  apply hn
  conv_lhs => rw [ht]
  conv_rhs => rw [ht]
  simp [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem incompatible_degrees {P Q S : ℝ[X]}
    (hp : ∀ n : ℤ, 0 < P.eval (n:ℝ)) (hq : ∀ n : ℤ, 0 < Q.eval (n:ℝ))
    (hp' : ∃ n : ℤ, P.eval (n:ℝ) ≠ P.eval 0)
    (hq' : ∃ n : ℤ, Q.eval (n:ℝ) ≠ Q.eval 0)
    (hs : S.natDegree ≤ 3) (he : ∀ n : ℤ, P.eval (n:ℝ)*Q.eval (n:ℝ) ≤ S.eval (n:ℝ)) :
    False := by
  have hm := degree_comparison (P:=P*Q) (Q:=S)
    (by intro n; simpa using (mul_pos (hp n) (hq n)).le)
    (by intro n; simpa using he n)
  rw [natDegree_mul (by intro e; simpa [e] using hp 0) (by intro e; simpa [e] using hq 0)] at hm
  have hl := even_start hp hp'
  have hr := even_start hq hq'
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def d4 (f : ℤ → ℝ) (i : ℤ) :=
  f (i+4) - 4*f (i+3) + 6*f (i+2) - 4*f (i+1) + f i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem four_zero {f : ℤ → ℝ} (h : ∀ i, d4 f i = 0)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0) (h₂ : f 2 = 0) (h₃ : f 3 = 0) : ∀ i, f i = 0 := by
  have ht (i : ℤ) : f i = 0 ∧ f (i+1) = 0 ∧ f (i+2) = 0 ∧ f (i+3) = 0 := by
    induction i using Int.induction_on with
    | zero => exact ⟨h₀,h₁,h₂,h₃⟩
    | succ i ih =>
      simp only [add_assoc]
      exact ⟨ih.2.1,ih.2.2.1,ih.2.2.2,by
        have he := h i
        unfold d4 at he
        change f ((i:ℤ)+4) = _
        linarith⟩
    | pred i ih =>
      have he := h (-(i:ℤ)-1)
      unfold d4 at he
      simp only [sub_add_cancel,sub_add_eq_add_sub,show ∀ a : ℤ, a+2-1 = a+1 from by omega,
        show ∀ a : ℤ, a+3-1 = a+2 from by omega,show ∀ a : ℤ, a+4-1 = a+3 from by omega] at he ⊢
      exact ⟨by linarith,ih.1,ih.2.1,ih.2.2.1⟩
  exact fun i => (ht i).1

end Erdos89.Pencil

end

noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cubic_interp (f : ℤ → ℝ) (h : ∀ i, d4 f i = 0) :
    ∃ p : ℝ[X], p.natDegree ≤ 3 ∧ ∀ i : ℤ, p.eval (i:ℝ) = f i := by
  let a := (f 3 - 3*f 2 + 3*f 1 - f 0)/6
  let b := (f 2 - 2*f 1 + f 0)/2
  let p : ℝ[X] := C (f 0) + X * (C (f 1-f 0) + (X - 1) * (C b + (X-C 2)*C a))
  have he (t : ℝ) :
      p.eval t = f 0 + t * (f 1-f 0 + (t-1) * (b + (t-2)*a)) := by
    simp only [p,eval_add,eval_mul,eval_C,eval_X,eval_sub,eval_one]
  refine ⟨p,by unfold p; compute_degree!,?_⟩
  let g := fun n : ℤ => p.eval (n:ℝ) - f n
  have hh (i : ℤ) : d4 g i = 0 := by
    have hi := h i
    simp only [d4,g,he] at hi ⊢
    push_cast
    linarith only [hi]
  have hz : ∀ i, g i = 0 := by
    apply four_zero hh <;> simp [g,he,a,b] <;> ring
  exact fun i => sub_eq_zero.mp (hz i)

variable {E : Type*} [AddCommGroup E] {f g : E → ℝ} {a b : E}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def diff (a : E) (f : E → ℝ) (z : E) := f (z+a)-f z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem diff_comm (a b : E) (f : E → ℝ) : diff a (diff b f) = diff b (diff a f) := by
  ext z
  simp only [diff,add_right_comm z a b]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def run : List E → (E → ℝ) → E → ℝ
  | [],f => f
  | a::l,f => diff a (run l f)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem run_diff (l : List E) (a : E) (f : E → ℝ) : run l (diff a f) = diff a (run l f) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [run,ih,run,diff_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem run_add (l : List E) (f g : E → ℝ) :
    run l (fun z => f z + g z) = fun z => run l f z + run l g z := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [run,ih]
    ext z
    simp only [run,diff]
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem run_smul (l : List E) (s : ℝ) (f : E → ℝ) :
    run l (fun z => s*f z) = fun z => s*run l f z := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [run,ih]
    ext z
    simp only [run,diff,mul_sub]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem run_zero (l : List E) : run l (fun _ => 0) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [run,ih,diff,funext_iff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem run_const (l : List E) (ha : a ∈ l) (h : ∀ z, f (z+a) = f z) :
    run l f = fun _ => 0 := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl|hx
    · rw [run,← run_diff,show diff a f = _ from
        (funext fun z => sub_eq_zero.mpr (h z) : diff a f = fun _ => 0),run_zero]
    rw [run,ih hx]
    ext z
    simp [diff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem run_project {D : Type*} [AddCommGroup D] (n : E →+ D) (g : D → ℝ)
    (l : List E) (z : E) : run l (g ∘ n) z = run (l.map n) g (n z) := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,run,diff,ih,map_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem run_four (a : E) (f : E → ℝ) (z : E) (i : ℤ) :
    run [a,a,a,a] f (z + i • a) = d4 (fun j => f (z + j • a)) i := by
  have e₂ : (2:ℤ) • a = a+a := by module
  have e₃ : (3:ℤ) • a = a+a+a := by module
  have e₄ : (4:ℤ) • a = a+a+a+a := by module
  simp only [d4,run,diff,add_smul,one_smul,e₂,e₃,e₄,add_assoc]
  ring

end Erdos89.Pencil

end

noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Row (K : Type) := K × K
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Mat (K : Type) := Row K × Row K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def normal (t : K) : Mat K →+ Row K where
  toFun z := z.2 - t • z.1
  map_zero' := by simp
  map_add' _ _ := by simp [smul_add]; abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem normal_apply (t : K) (z : Mat K) : normal t z = z.2 - t • z.1 := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def tangent (t : K) (x : Row K) : Mat K := (x,t • x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem normal_tangent (t u : K) (x : Row K) :
    normal t (tangent u x) = (u-t) • x := by
  simp [tangent,sub_smul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cross_step {t u : K} (h : u ≠ t) (v : Mat K) :
    ∃ a, normal u a = 0 ∧ normal t a = normal t v := by
  refine ⟨tangent u ((u-t)⁻¹ • normal t v),by simp [tangent],?_⟩
  rw [normal_tangent,smul_inv_smul₀ (sub_ne_zero.mpr h)]

structure Form (K : Type) where
  a : ℝ
  b : K
  c : ℝ

namespace Form
open RCLike

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def q (f : Form K) (t : K) : ℝ :=
  f.a + 2 * (re f.b * re t + im f.b * im t) + f.c * ‖t‖^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def det (f : Form K) := f.a*f.c - ‖f.b‖^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def scale (f : Form K) (x : ℝ) : Form K := ⟨x*f.a,x • f.b,x*f.c⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem q_scale (f : Form K) (x : ℝ) (t : K) : (f.scale x).q t = x*f.q t := by
  simp only [scale,q,smul_re,smul_im]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem det_scale (f : Form K) (x : ℝ) : (f.scale x).det = x^2 * f.det := by
  simp only [det,scale,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem extrapolate (f : Form K) (t : K) : f.q t =
    3 * f.q (t+1) + (-3) * f.q (t+2) + f.q (t+3) := by
  norm_num [q,norm_sq_eq_def]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem curvature (f : Form K) (t : K) :
    (f.q (t+1)+f.q (t+(-1))-2*f.q t)/2 = f.c := by
  norm_num [q,norm_sq_eq_def]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem along_re (f : Form K) (t : K) :
    (f.q (t+1)-f.q (t+(-1)))/4 = re f.b + f.c * re t := by
  norm_num [q,norm_sq_eq_def]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem along_im (f : Form K) (t : K) :
    (f.q (t+I)-f.q (t+(-I)))/4 = im f.b + f.c * im t := by
  simp only [q,norm_sq_eq_def,map_add,map_neg,I_re]
  linear_combination I_im f.b + f.c * (I_im t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem expansion (f : Form K) (t : K) : f.det =
    f.q t * f.c - (re f.b + f.c * re t)^2 - (im f.b + f.c * im t)^2 := by
  simp only [q,det,norm_sq_eq_def]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem det_le (f : Form K) (t : K) : f.det ≤ f.q t * f.c := by
  rw [expansion f t]
  nlinarith only [sq_nonneg (re f.b + f.c * re t),sq_nonneg (im f.b + f.c * im t)]

end Form

end Erdos89.Pencil

end

noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

scoped instance rowHaar : (volume : Measure (Row K)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure K) (volume : Measure K)

scoped instance matHaar : (volume : Measure (Mat K)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Row K)) (volume : Measure (Row K))

section Translate

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    {μ : Measure E} [μ.IsAddRightInvariant] {f g : E → ℝ} {a : E}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ae_move {p : E → Prop} (h : ∀ᵐ z ∂μ, p z) (a : E) :
    ∀ᵐ z ∂μ, p (z+a) := (measurePreserving_add_right μ a).quasiMeasurePreserving.ae h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ae_steps {p : E → Prop} (h : ∀ᵐ z ∂μ, p z) (a : E) :
    ∀ᵐ z ∂μ, ∀ i : ℤ, p (z+i • a) := ae_all_iff.mpr (fun _ => ae_move h _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem run_ae (l : List E) (h : f =ᵐ[μ] g) : run l f =ᵐ[μ] run l g := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    filter_upwards [ih,ae_move (p:=fun z => run l f z = run l g z) ih a] with z hz hz'
    exact congrArg₂ (· - ·) hz' hz

end Translate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def RidgeAt (F : Mat K → Form K) (t : K) :=
  ∃ g : Row K → ℝ, (fun z => (F z).q t) =ᵐ[volume] g ∘ normal t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def CubicAt (f : Mat K → ℝ) (a : Mat K) (z : Mat K) :=
  ∃ P : ℝ[X], P.natDegree ≤ 3 ∧ ∀ i : ℤ, P.eval (i:ℝ) = f (z+i • a)

variable {F : Mat K → Form K} {t : K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem RidgeAt.zero (h : RidgeAt F t) (l : List (Mat K))
    {a} (ha : a ∈ l) (ht : normal t a = 0) :
    run l (fun z => (F z).q t) =ᵐ[volume] fun _ => 0 := by
  obtain ⟨g,hg⟩ := h
  apply (run_ae l hg).trans
  rw [run_const l ha (f:=g ∘ normal t) (by
    intro z
    simp only [Function.comp_apply,map_add,ht,add_zero])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem RidgeAt.same (h : RidgeAt F t) {a : Mat K} (ha : normal t a = 0) :
    ∀ᵐ z ∂volume, ∀ i : ℤ, (F (z+i • a)).q t = (F z).q t := by
  obtain ⟨g,hg⟩ := h
  filter_upwards [hg,ae_steps (p:=fun z => (F z).q t = g (normal t z)) hg a]
    with z hz hz' i
  rw [hz' i,map_add,map_zsmul,ha,smul_zero,add_zero]
  exact hz.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem RidgeAt.run_vanish (h : RidgeAt F t) (h₁ : RidgeAt F (t+1))
    (h₂ : RidgeAt F (t+2)) (h₃ : RidgeAt F (t+3)) (v : Mat K) :
    run [v,v,v,v] (fun z => (F z).q t) =ᵐ[volume] fun _ => 0 := by
  obtain ⟨a,ha,ha'⟩ := cross_step (t:=t) (u:=t+1) (by simp) v
  obtain ⟨b,hb,hb'⟩ := cross_step (t:=t) (u:=t+2) (by simp) v
  obtain ⟨c,hc,hc'⟩ := cross_step (t:=t) (u:=t+3) (by simp) v
  let l := [a,b,c,a]
  let f := fun x z => (F z).q x
  have hz : run l (f t) =ᵐ[volume] fun _ => 0 := by
    have e : f t = fun z => 3 * f (t+1) z + (-3) * f (t+2) z + f (t+3) z :=
      funext fun z => (F z).extrapolate t
    rw [e,run_add,run_add,run_smul,run_smul]
    filter_upwards [h₁.zero l (by simp [l]) ha,h₂.zero l (by simp [l]) hb,
      h₃.zero l (by simp [l]) hc] with z h₁ h₂ h₃
    unfold f
    rw [h₁,h₂,h₃]
    ring
  obtain ⟨g,hg⟩ := h
  apply (run_ae [v,v,v,v] hg).trans
  have he : run [v,v,v,v] (g ∘ normal t) = run l (g ∘ normal t) := by
    ext z
    rw [run_project,run_project]
    simp only [l,List.map_cons,List.map_nil,ha',hb',hc']
  rw [he]
  exact (run_ae l hg.symm).trans hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem RidgeAt.cubic (h : RidgeAt F t) (h₁ : RidgeAt F (t+1))
    (h₂ : RidgeAt F (t+2)) (h₃ : RidgeAt F (t+3)) (v : Mat K) :
    ∀ᵐ z ∂volume, CubicAt (fun z => (F z).q t) v z := by
  let f := fun z => (F z).q t
  filter_upwards [ae_steps (p:=fun z => run [v,v,v,v] f z = 0)
    (h.run_vanish h₁ h₂ h₃ v) v] with z hz
  exact cubic_interp (fun i => f (z+i • v)) (fun i => (run_four v f z i).symm.trans (hz i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cubic_all (hf : ∀ᵐ t ∂volume, RidgeAt F t) (v : Mat K) :
    ∀ᵐ t ∂volume, ∀ᵐ z ∂volume, CubicAt (fun z => (F z).q t) v z := by
  filter_upwards [hf,ae_move hf 1,ae_move hf 2,ae_move hf 3] with t h₀ h₁ h₂ h₃
  exact h₀.cubic h₁ h₂ h₃ v

end Erdos89.Pencil

end

noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open RCLike

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def PolynomialAt (f : Mat K → ℝ) (a z : Mat K) :=
  ∃ p : ℝ[X], ∀ i : ℤ, p.eval (i:ℝ) = f (z+i • a)

variable {F : Mat K → Form K} {t : K} {v z : Mat K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem curvature_cubic
    (h : CubicAt (fun z => (F z).q t) v z)
    (h₁ : CubicAt (fun z => (F z).q (t+1)) v z)
    (h₂ : CubicAt (fun z => (F z).q (t+(-1))) v z) :
    CubicAt (fun z => (F z).c) v z := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := h₁
  obtain ⟨r,hr,er⟩ := h₂
  refine ⟨C (1/2) * (q+r+ C (-2) * p),?_,?_⟩
  · apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_add_le ..).trans
    exact max_le ((natDegree_add_le ..).trans (max_le hq hr))
      ((natDegree_C_mul_le ..).trans hp)
  intro i
  simp only [eval_mul,eval_C,eval_add,ep,eq,er]
  linarith only [(F (z+i • v)).curvature t]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem polynomial_det
    (h : CubicAt (fun z => (F z).q t) v z)
    (h₁ : CubicAt (fun z => (F z).q (t+1)) v z)
    (h₂ : CubicAt (fun z => (F z).q (t+(-1))) v z)
    (h₃ : CubicAt (fun z => (F z).q (t+I)) v z)
    (h₄ : CubicAt (fun z => (F z).q (t+(-I))) v z) :
    PolynomialAt (fun z => (F z).det) v z := by
  obtain ⟨r,-,er⟩ := curvature_cubic h h₁ h₂
  obtain ⟨p,-,ep⟩ := h
  obtain ⟨p₁,-,e₁⟩ := h₁
  obtain ⟨p₂,-,e₂⟩ := h₂
  obtain ⟨p₃,-,e₃⟩ := h₃
  obtain ⟨p₄,-,e₄⟩ := h₄
  refine ⟨p*r - (C (1/4)*(p₁-p₂))^2 - (C (1/4)*(p₃-p₄))^2,?_⟩
  intro i
  simp only [eval_pow,eval_mul,eval_C,eval_sub,ep,er,e₁,e₂,e₃,e₄]
  rw [(F (z+i • v)).expansion t,← Form.along_re,← Form.along_im]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem degree_data (hf : ∀ᵐ t ∂volume, RidgeAt F t) (v : Mat K) :
    ∀ᵐ z ∂volume, CubicAt (fun z => (F z).c) v z ∧
      PolynomialAt (fun z => (F z).det) v z := by
  have h := cubic_all hf v
  obtain ⟨t,ha,hb,hc,hd,he⟩ :=
    (h.and ((ae_move h 1).and ((ae_move h (-1)).and
      ((ae_move h I).and (ae_move h (-I)))))).exists
  filter_upwards [ha,hb,hc,hd,he] with z a b c d e
  exact ⟨curvature_cubic a b c,polynomial_det a b c d e⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem degree_drop (hf : ∀ᵐ t ∂volume, RidgeAt F t) (h : RidgeAt F t)
    (hv : normal t v = 0) :
    ∀ᵐ z ∂volume, ∃ P : ℝ[X], P.natDegree ≤ 3 ∧
      ∀ i : ℤ, (F (z+i • v)).det ≤ P.eval (i:ℝ) := by
  filter_upwards [degree_data hf v,h.same hv] with z hz he
  obtain ⟨p,hp,e⟩ := hz.1
  refine ⟨C ((F z).q t)*p,(natDegree_C_mul_le ..).trans hp,?_⟩
  intro i
  rw [eval_mul,eval_C,e,← he i]
  exact Form.det_le _ _

end Erdos89.Pencil

end

noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddRightInvariant] {f : E → ℝ} {a b : E}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def window (x : E) := (1+‖x‖)⁻¹

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_pos (x : E) : 0 < window x := by unfold window; positivity

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_bound (x : E) : window x ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])

omit [μ.IsAddRightInvariant] [NormedSpace ℝ E] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_meas (a : E) : AEStronglyMeasurable (fun z => window (z-a)) μ := by
  apply Continuous.aestronglyMeasurable
  exact (continuous_const.add (continuous_id.sub continuous_const).norm).inv₀
    (fun z => (window_pos (z-a) |> inv_pos.mp).ne')

omit [μ.IsAddRightInvariant] [NormedSpace ℝ E] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_integrable (hf : Integrable f μ) :
    Integrable (fun z => f z * window z) μ := by
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul (by simpa using window_meas (μ:=μ) (0:E)))
  filter_upwards with z
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (window_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg _) (window_bound _)

omit [MeasurableSpace E] [BorelSpace E] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_escape (ha : a ≠ 0) (z : E) :
    Tendsto (fun n : ℕ => window (z-n • a)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ‖z-n • a‖) atTop atTop := by
    apply tendsto_atTop_mono _
      (tendsto_atTop_add_const_right atTop (-‖z‖)
        ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (norm_pos_iff.mpr ha)))
    intro n
    rw [norm_sub_rev,← sub_eq_add_neg]
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast]
  exact (tendsto_atTop_add_const_left atTop 1 h).inv_tendsto_atTop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shifted_integral (hf : Integrable f μ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => ∫ z, f (z+n • a) * window z ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ∫ z, f z * window (z-n • a) ∂μ) atTop
      (𝓝 (∫ _ : E, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      (fun _ => hf.aestronglyMeasurable.mul (window_meas _)) hf.norm
    · intro n
      filter_upwards with z
      rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (window_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (window_bound _)
    filter_upwards with z
    simpa using (window_escape ha z).const_mul (f z)
  rw [integral_zero] at h
  apply h.congr
  intro n
  rw [← integral_add_right_eq_self (μ:=μ) (fun z => f z * window (z-n • a)) (n • a)]
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem no_two_periods [NeZero μ] (hf : Integrable f μ) (hp : ∀ᵐ z ∂μ, 0 < f z)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ᵐ z ∂μ, (∀ i : ℤ, f (z+i • a) = f z) ∨ (∀ i : ℤ, f (z+i • b) = f z)) :
    False := by
  have hw := window_integrable hf
  have hv := (shifted_integral hf ha).add (shifted_integral hf hb)
  have ht : (∫ z, f z*window z ∂μ) ≤ 0+0 := by
    apply ge_of_tendsto hv
    filter_upwards with n
    have h₁ := window_integrable (hf.comp_add_right (n • a))
    have h₂ := window_integrable (hf.comp_add_right (n • b))
    rw [← integral_add h₁ h₂]
    apply integral_mono_ae hw (h₁.add h₂)
    filter_upwards [h,ae_move hp (n • a),ae_move hp (n • b)] with z hz h₁ h₂
    rw [Pi.add_apply,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (window_pos z).le
    rcases hz with h|h
    · simpa only [natCast_zsmul] using (h n).symm.le.trans (le_add_of_nonneg_right h₂.le)
    simpa only [natCast_zsmul] using (h n).symm.le.trans (le_add_of_nonneg_left h₁.le)
  have hn : 0 ≤ᵐ[μ] fun z => f z * window z :=
    hp.mono fun z hz => (mul_pos hz (window_pos _)).le
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hw).mp
    (le_antisymm (by simpa using ht) (integral_nonneg_of_ae hn))
  obtain ⟨z,hz,he⟩ := (hp.and he).exists
  exact (mul_pos hz (window_pos _)).ne' he

end Erdos89.Pencil

end

noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {F : Mat K → Form K} {t : K} {u v : Mat K} {f : Mat K → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem period_dichotomy (hf : ∀ᵐ t ∂volume, RidgeAt F t)
    (hp : ∀ᵐ z ∂volume, 0 < (F z).det)
    (h : RidgeAt F t) (hv : normal t (u+v) = 0)
    (hm : ∀ i : ℤ, ∀ᵐ z ∂volume,
      (F (z+i • u)).det * (F (z+i • v)).det =
        (F z).det * (F (z+i • (u+v))).det) :
    ∀ᵐ z ∂volume, (∀ i : ℤ, (F (z+i • u)).det = (F z).det) ∨
      (∀ i : ℤ, (F (z+i • v)).det = (F z).det) := by
  filter_upwards [ae_all_iff.mpr hm,hp,ae_steps hp u,ae_steps hp v,
    degree_data hf u,degree_data hf v,degree_drop hf h hv] with z he hz hu hv' h₁ h₂ h₃
  obtain ⟨P,hP⟩ := h₁.2
  obtain ⟨Q,hQ⟩ := h₂.2
  obtain ⟨S,hs,hS⟩ := h₃
  by_contra! e
  obtain ⟨⟨i,hi⟩,j,hj⟩ := e
  apply incompatible_degrees (P:=P) (Q:=Q) (S:=C (F z).det*S)
  · intro n
    rw [hP]
    exact hu n
  · intro n
    rw [hQ]
    exact hv' n
  · refine ⟨i,?_⟩
    rw [hP,← Int.cast_zero (R:=ℝ),hP,zero_smul,add_zero]
    exact hi
  · refine ⟨j,?_⟩
    rw [hQ,← Int.cast_zero (R:=ℝ),hQ,zero_smul,add_zero]
    exact hj
  · exact (natDegree_C_mul_le ..).trans hs
  intro n
  rw [eval_mul,eval_C,hP,hQ,he]
  exact mul_le_mul_of_nonneg_left (hS n) hz.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem obstruction (hf : ∀ᵐ t ∂volume, RidgeAt F t)
    (hp : ∀ᵐ z ∂volume, 0 < (F z).det) (hf' : Integrable f volume)
    (hp' : ∀ᵐ z ∂volume, 0 < f z) {G : ℝ → ℝ} (hg : ∀ᵐ z ∂volume, f z = G (F z).det)
    (h : RidgeAt F t) (hu : u ≠ 0) (hv : v ≠ 0) (ht : normal t (u+v) = 0)
    (hm : ∀ i : ℤ, ∀ᵐ z ∂volume,
      (F (z+i • u)).det * (F (z+i • v)).det =
        (F z).det * (F (z+i • (u+v))).det) : False := by
  apply no_two_periods hf' hp' hu hv
  filter_upwards [period_dichotomy hf hp h ht hm,hg,ae_steps hg u,ae_steps hg v]
    with z hz he hu hv
  rcases hz with h|h
  · exact Or.inl fun i => by rw [hu i,h i,he]
  exact Or.inr fun i => by rw [hv i,h i,he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tangent_span (A : Mat K →+ Mat K) {s t : K} (he : s ≠ t)
    (hs : ∀ x, A (tangent s x) = 0)
    (ht : ∀ x, A (tangent t x) = 0) : A = 0 := by
  ext1 z
  let x := (s-t)⁻¹ • normal t z
  have hh : normal t (tangent s x) = normal t z := by
    rw [normal_tangent,show x = _ from rfl,smul_inv_smul₀ (sub_ne_zero.mpr he)]
  have eq : z = tangent s x + tangent t (z.1-x) := by
    change s • x - t • x = z.2 - t • z.1 at hh
    apply Prod.ext
    · simp [tangent]
    simp only [tangent,Prod.snd_add,smul_sub]
    linear_combination (norm:=abel) -hh
  rw [eq,map_add,hs,ht,add_zero]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem many_tangent {A : Mat K →+ Mat K} (ha : A ≠ 0) :
    ∀ᵐ t ∂volume, ∃ x, A (tangent t x) ≠ 0 := by
  by_cases h : ∃ s, ∀ x, A (tangent s x) = 0
  · obtain ⟨s,hs⟩ := h
    have hu : ∀ᵐ t ∂volume, t ≠ s := by simp [ae_iff]
    filter_upwards [hu] with t ht
    by_contra! he
    exact ha (tangent_span _ ht he hs)
  push Not at h
  exact Eventually.of_forall h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem split_tangent {A B : Mat K →+ Mat K} (ha : A ≠ 0) (hb : B ≠ 0) :
    ∀ᵐ t ∂volume, ∃ z, normal t z = 0 ∧ A z ≠ 0 ∧ B z ≠ 0 := by
  filter_upwards [many_tangent ha,many_tangent hb] with t hx hy
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  have h (x) : normal t (tangent t x) = 0 := by rw [normal_tangent,sub_self,zero_smul]
  by_cases he : B (tangent t x) = 0
  · by_cases he' : A (tangent t y) = 0
    · refine ⟨tangent t x+tangent t y,?_,?_,?_⟩ <;> simp only [map_add,h,he,he',add_zero,zero_add]
      · exact hx
      exact hy
    exact ⟨_,h y,he',hy⟩
  exact ⟨_,h x,hx,he⟩

end Erdos89.Pencil

end

noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Nontrivial U] [Nontrivial W]
    {F : Mat K → Form K} {t : K} {u v : Mat K} {f : Mat K → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tangent_components (A : Mat K ≃+ U × W) :
    ∀ᵐ t ∂volume, ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ normal t (u+v) = 0 ∧
      (A u).2 = 0 ∧ (A v).1 = 0 := by
  let X : Mat K →+ Mat K := A.symm.toAddMonoidHom.comp
    (((AddMonoidHom.fst U W).prod (0 : U × W →+ W)).comp A.toAddMonoidHom)
  let Y : Mat K →+ Mat K := A.symm.toAddMonoidHom.comp
    (((0 : U × W →+ U).prod (AddMonoidHom.snd U W)).comp A.toAddMonoidHom)
  have hx (z) : A (X z) = ((A z).1,0) := A.apply_symm_apply _
  have hy (z) : A (Y z) = (0,(A z).2) := A.apply_symm_apply _
  have h₁ : X ≠ 0 := by
    obtain ⟨x,hx'⟩ := exists_ne (0:U)
    intro he
    have h := hx (A.symm (x,0))
    apply hx'
    simpa [he] using congrArg Prod.fst h.symm
  have h₂ : Y ≠ 0 := by
    obtain ⟨y,hy'⟩ := exists_ne (0:W)
    intro he
    have h := hy (A.symm (0,y))
    apply hy'
    simpa [he] using congrArg Prod.snd h.symm
  filter_upwards [split_tangent h₁ h₂] with t ht
  obtain ⟨z,hz,hx',hy'⟩ := ht
  have he : X z + Y z = z := A.injective (by simp [hx,hy])
  exact ⟨_,_,hx',hy',he.symm ▸ hz,congrArg Prod.snd (hx z),congrArg Prod.fst (hy z)⟩

omit [Nontrivial U] [Nontrivial W] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem product_shift (A : Mat K ≃+ U × W) {l : U → ℝ} {r : W → ℝ}
    (h : ∀ᵐ z ∂volume, f z = l (A z).1 * r (A z).2)
    (hu : (A u).2 = 0) (hv : (A v).1 = 0) (i : ℤ) :
    ∀ᵐ z ∂volume, f (z+i • u) * f (z+i • v) = f z * f (z+i • (u+v)) := by
  filter_upwards [h,ae_move h (i • u),ae_move h (i • v),ae_move h (i • (u+v))]
    with z hz hx hy hw
  rw [hz,hx,hy,hw]
  simp only [map_add,map_zsmul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,hu,hv,
    smul_zero,zero_add,add_zero]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem density_shift {n : ℕ} {c : ℝ} (hn : n ≠ 0) (hc : 0 < c)
    (hd : ∀ᵐ z ∂volume, 0 < (F z).det)
    (he : ∀ᵐ z ∂volume, f z = c / (F z).det^n)
    (h : ∀ᵐ z ∂volume, f (z+u) * f (z+v) = f z * f (z+(u+v))) :
    ∀ᵐ z ∂volume, (F (z+u)).det * (F (z+v)).det = (F z).det * (F (z+(u+v))).det := by
  filter_upwards [hd,ae_move hd u,ae_move hd v,ae_move hd (u+v),
    he,ae_move he u,ae_move he v,ae_move he (u+v),h]
    with z hz hu hv hw ez eu ev ew h
  rw [ez,eu,ev,ew,div_mul_div_comm,div_mul_div_comm] at h
  apply (pow_left_inj₀ (mul_pos hu hv).le (mul_pos hz hw).le hn).mp
  rw [mul_pow,mul_pow]
  exact (mul_left_cancel₀ (mul_pos hc hc).ne'
    ((div_eq_div_iff (by positivity) (by positivity)).mp h)).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem no_product {n : ℕ} {c : ℝ} (hn : n ≠ 0) (hc : 0 < c)
    (hf : ∀ᵐ t ∂volume, RidgeAt F t) (hd : ∀ᵐ z ∂volume, 0 < (F z).det)
    (hi : Integrable f volume) (he : ∀ᵐ z ∂volume, f z = c / (F z).det^n)
    (A : Mat K ≃+ U × W) {l : U → ℝ} {r : W → ℝ}
    (h : ∀ᵐ z ∂volume, f z = l (A z).1 * r (A z).2) : False := by
  obtain ⟨t,ht,u,v,hu,hv,ht',hx,hy⟩ := (hf.and (tangent_components A)).exists
  have hp : ∀ᵐ z ∂volume, 0 < f z := by
    filter_upwards [he,hd] with z hz hd
    rw [hz]
    exact div_pos hc (pow_pos hd _)
  apply obstruction (G:=fun x => c/x^n) hf hd hi hp he ht hu hv ht'
  intro i
  rw [smul_add]
  exact density_shift hn hc hd he (by simpa only [smul_add] using product_shift A h hx hy i)

end Erdos89.Pencil

end
end


/- OffsetDensity -/
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} {κ : Measure W}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem measurableSet_ae_prod [SFinite ν] {p : X × Y → Prop}
    (hp : MeasurableSet {x | p x}) : MeasurableSet {x | ∀ᵐ y ∂ν, p (x,y)} := by
  simp only [ae_iff]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν:=ν) hp.compl) measurable_const

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Represents (μ : Measure X) (f : X → Y) (ν : Measure Y) :=
  ∀ p : Y → Prop, MeasurableSet {y | p y} → ((∀ᵐ x ∂μ, p (f x)) ↔ ∀ᵐ y ∂ν, p y)

namespace Represents

variable {f : X → Y} {g : Y → Z}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem of_preserving (h : MeasurePreserving f μ ν) : Represents μ f ν := by
  intro p hp
  rw [ae_iff,ae_iff]
  change μ (f ⁻¹' ({y | p y})ᶜ) = 0 ↔ _
  rw [h.measure_preimage hp.compl.nullMeasurableSet]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem comp (h : Represents μ f ν) (k : Represents ν g ρ) (hg : Measurable g) :
    Represents μ (g ∘ f) ρ := by
  intro p hp
  exact (h (p ∘ g) (hg hp)).trans (k p hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem congr (h : Represents μ f ν) {f' : X → Y} (he : ∀ᵐ x ∂μ, f x = f' x) :
    Represents μ f' ν := by
  intro p hp
  rw [← h p hp]
  apply eventually_congr
  filter_upwards [he] with x hx
  rw [hx]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem inverse (h : Represents μ f ν) (r : Y → X) (hr : Measurable r)
    (he : Function.LeftInverse r f) : Represents ν r μ := by
  intro p hp
  rw [← h (fun y => p (r y)) (hr hp)]
  simp only [he _]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prod [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite κ] {g : Z → W}
    (h : Represents μ f ν) (k : Represents ρ g κ) (hf : Measurable f) (hg : Measurable g) :
    Represents (μ.prod ρ) (Prod.map f g) (ν.prod κ) := by
  intro p hp
  have hfg : Measurable (Prod.map f g) := hf.prodMap hg
  rw [Measure.ae_prod_iff_ae_ae (p:=fun x => p (Prod.map f g x)) (hfg hp),Measure.ae_prod_iff_ae_ae hp]
  refine Iff.trans ?_ (h (fun y => ∀ᵐ w ∂κ, p (y,w)) (measurableSet_ae_prod hp))
  apply eventually_congr
  filter_upwards with x
  exact k (fun w => p (f x,w)) (measurable_prodMk_left hp)

end Represents

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} {κ : Measure W}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem measurable_imp {p q : X → Prop} (hp : MeasurableSet {x | p x})
    (hq : MeasurableSet {x | q x}) : MeasurableSet {x | p x → q x} := by
  simp only [imp_iff_not_or]
  exact hp.compl.union hq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ae_iff_and_imp {p q : X → Prop} (hp : MeasurableSet {x | p x})
    (hq : MeasurableSet {x | q x}) : MeasurableSet {x | p x ↔ q x} := by
  simp only [iff_iff_implies_and_implies,ofPred_and]
  exact (measurable_imp hp hq).inter (measurable_imp hq hp)

namespace Represents

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem refl (μ : Measure X) : Represents μ id μ := by intro _ _; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem map {f : X → Y} (hf : Measurable f) :
    Represents μ f (μ.map f) := of_preserving ⟨hf,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cancel {f : X → Y} {g : Y → Z} (h : Represents μ f ν)
    (k : Represents μ (g ∘ f) ρ) (hg : Measurable g) : Represents ν g ρ := by
  intro p hp
  exact (h (p ∘ g) (hg hp)).symm.trans (k p hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fiber_imp [SFinite ν] [SFinite ρ] {f : X → Y → Z}
    (h : Represents (μ.prod ν) (fun z => (z.1,f z.1 z.2)) (μ.prod ρ))
    (hf : Measurable (fun z : X × Y => f z.1 z.2)) {p : X × Z → Prop}
    (hp : MeasurableSet {z | p z}) :
    ∀ᵐ x ∂μ, (∀ᵐ y ∂ν, p (x,f x y)) ↔ (∀ᵐ z ∂ρ, p (x,z)) := by
  let l := fun x => ∀ᵐ y ∂ν, p (x,f x y)
  let r := fun x => ∀ᵐ z ∂ρ, p (x,z)
  have hp' : MeasurableSet {z : X × Y | p (z.1,f z.1 z.2)} :=
    (measurable_fst.prodMk hf) hp
  have hl : MeasurableSet {x | l x} :=
    measurableSet_ae_prod (p:=fun z => p (z.1,f z.1 z.2)) hp'
  have hr : MeasurableSet {x | r x} := measurableSet_ae_prod hp
  have he (q : X → Prop) (hq : MeasurableSet {x | q x}) :
      (∀ᵐ x ∂μ, q x → l x) ↔ ∀ᵐ x ∂μ, q x → r x := by
    have h₁ := measurable_imp (p:=fun z : X × Y => q z.1) (measurable_fst hq) hp'
    have h₂ := measurable_imp (p:=fun z : X × Z => q z.1) (measurable_fst hq) hp
    have hw := h (fun z => q z.1 → p z) h₂
    rw [Measure.ae_prod_iff_ae_ae h₁,Measure.ae_prod_iff_ae_ae h₂] at hw
    simp only [eventually_imp_distrib_left] at hw
    exact hw
  filter_upwards [(he l hl).mp (by simp),(he r hr).mpr (by simp)] with x hx hy
  exact ⟨hx,hy⟩

end Represents

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {μ ν : Measure (Row K)} {r s : K}
    {p : Row K → Prop}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Shear (μ ν : Measure (Row K)) (r : K) : Prop :=
  ∃ ρ : Measure (Row K), SFinite ρ ∧
    Represents (μ.prod ν) (fun z => (z.1,z.2+r • z.1)) (μ.prod ρ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Pair (K : Type) := Row K × Row K
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def delta (x : Pair K) := x.1 - x.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem delta_cont : Continuous (delta (K:=K)) := continuous_fst.sub continuous_snd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Shear.translate [SFinite ν] (h : Shear μ ν r)
    (hp : MeasurableSet {b | p b}) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (b + r • (y-x))) := by
  obtain ⟨ρ,hρ,h⟩ := h
  have hm : Measurable (fun z : Pair K => z.2+r • z.1) := by fun_prop
  have hi := h.fiber_imp (f:=fun a b => b+r • a) hm (p:=fun z => p (z.2-r • z.1))
    ((show Measurable (fun z : Pair K => z.2-r • z.1) by fun_prop) hp)
  filter_upwards [hi] with x hx
  have hu := h.fiber_imp (f:=fun a b => b+r • a) hm (p:=fun z => p (z.2-r • x))
    ((show Measurable (fun z : Pair K => z.2-r • x) by fun_prop) hp)
  filter_upwards [hu] with y hy
  simp only [add_sub_cancel_right] at hx
  rw [hx,← hy]
  simp only [smul_sub,add_sub_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Shear.single [SFinite μ] [SFinite ν] (h : Shear μ ν r)
    (hp : MeasurableSet {b | p b}) :
    ∀ᵐ x ∂μ.prod μ, (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (b+r • delta x)) := by
  have hm : MeasurableSet {x : Pair K | (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (b+r • delta x))} := by
    refine ae_iff_and_imp (MeasurableSet.const _) ?_
    apply measurableSet_ae_prod (p:=fun z : Pair K × Row K => p (z.2+r • delta z.1))
    exact (show Measurable (fun z : Pair K × Row K => z.2+r • delta z.1) by fun_prop [delta]) hp
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  exact (Measure.ae_ae_comm hm).mpr (h.translate hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Quad (K : Type) := Pair K × Pair K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def shift (a : Row K) (d : Quad K) (b : Row K) :=
  b + a.2 • delta d.2 + a.1 • delta d.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Shear.double [SFinite μ] [SFinite ν] (h : Shear μ ν r) (k : Shear μ ν s)
    (hp : MeasurableSet {b | p b}) :
    ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ),
      (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (shift (r,s) d b)) := by
  have hm : MeasurableSet {d : Quad K |
      (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (shift (r,s) d b))} := by
    refine ae_iff_and_imp (MeasurableSet.const _) ?_
    apply measurableSet_ae_prod (p:=fun z : Quad K × Row K => p (shift (r,s) z.1 z.2))
    exact (show Measurable (fun z : Quad K × Row K => shift (r,s) z.1 z.2) by
      unfold shift delta; fun_prop) hp
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [h.single hp] with x hx
  filter_upwards [k.single (p:=fun b => p (b+r • delta x))
    ((show Measurable (fun b => b+r • delta x) by fun_prop) hp)] with y hy
  exact hx.trans hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem all_shifts [SFinite μ] [SFinite ν] (h : ∀ᵐ r ∂volume, Shear μ ν r)
    (hp : MeasurableSet {b | p b}) :
    ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ), (∀ᵐ b ∂ν, p b) ↔
      (∀ᵐ a ∂(volume : Measure (Row K)), ∀ᵐ b ∂ν, p (shift a d b)) := by
  have hm : MeasurableSet {z : Row K × Quad K |
      (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (shift z.1 z.2 b))} := by
    refine ae_iff_and_imp (MeasurableSet.const _) ?_
    apply measurableSet_ae_prod (p:=fun z : (Row K × Quad K) × Row K => p (shift z.1.1 z.1.2 z.2))
    exact (show Measurable (fun z : (Row K × Quad K) × Row K => shift z.1.1 z.1.2 z.2) by
      unfold shift delta; fun_prop) hp
  have hh : ∀ᵐ a ∂(volume : Measure (Row K)), ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ),
      (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (shift a d b)) := by
    have hh' : MeasurableSet {a : Row K | ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ),
        (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (shift a d b))} := measurableSet_ae_prod hm
    apply (Measure.ae_prod_iff_ae_ae hh').mpr
    filter_upwards [h] with r hr
    filter_upwards [h] with s hs
    exact hr.double hs hp
  filter_upwards [(Measure.ae_ae_comm (p:=fun a d => (∀ᵐ b ∂ν, p b) ↔
    (∀ᵐ b ∂ν, p (shift a d b))) hm).mp hh] with d hd
  exact eventually_const.symm.trans (eventually_congr hd)

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {μ ν : Measure (Row K)} {r s : K}
    {p : Row K → Prop}

section Haar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {m₀ : Measure E} [m₀.IsAddHaarMeasure]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem linear_ae (e : E ≃ₗ[ℝ] E) {p : E → Prop} :
    (∀ᵐ x ∂m₀, p (e x)) ↔ ∀ᵐ x ∂m₀, p x := by
  rw [ae_iff,ae_iff]
  change m₀ (e ⁻¹' {x | ¬p x}) = 0 ↔ _
  rw [Measure.addHaar_preimage_linearEquiv,← LinearEquiv.coe_det,mul_eq_zero,
    or_iff_right (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (Units.ne_zero _)))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Represents.linear (e : E ≃ₗ[ℝ] E) : Represents m₀ e m₀ :=
  fun _ _ => linear_ae e

end Haar

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Full (μ : Measure (Row K)) :=
  ∀ f : Row K →ₗ[K] K, f ≠ 0 → ∀ c : K, ¬∀ᵐ x ∂μ, f x = c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Full.choose [SFinite μ] [NeZero μ] (h : Full μ) {p : Pair K → Prop}
    (hp : ∀ᵐ x ∂μ.prod μ, p x) (f : Row K →ₗ[K] K) (hf : f ≠ 0) :
    ∃ x, p x ∧ f (delta x) ≠ 0 := by
  by_contra! he
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod hp).exists
  apply h f hf (f x)
  filter_upwards [hx] with y hy
  exact (sub_eq_zero.mp ((map_sub f x y).symm.trans (he _ hy))).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def area (x : Row K) : Row K →ₗ[K] K where
  toFun y := x.1*y.2 - x.2*y.1
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem area_ne {x : Row K} (hx : x ≠ 0) : area x ≠ 0 := by
  intro he
  have h₁ := DFunLike.congr_fun he (0,1)
  have h₂ := DFunLike.congr_fun he (1,0)
  simp [area] at h₁ h₂
  exact hx (Prod.ext h₁ h₂)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Full.directions [SFinite μ] [NeZero μ] (h : Full μ) {p : Quad K → Prop}
    (hp : ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ), p d) :
    ∃ d, p d ∧ area (delta d.1) (delta d.2) ≠ 0 := by
  obtain ⟨x,hx,h₁⟩ := h.choose (Measure.ae_ae_of_ae_prod hp)
    (area (1,0)) (area_ne (by simp))
  have hn : delta x ≠ 0 := fun he => h₁ (by rw [he,map_zero])
  obtain ⟨y,hy,h₂⟩ := h.choose hx (area (delta x)) (area_ne hn)
  exact ⟨(x,y),hy,h₂⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def combine (x y : Row K) : Row K →ₗ[K] Row K where
  toFun a := a.2 • y + a.1 • x
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' := by intros; simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_eq_mul,mul_smul,RingHom.id_apply]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem combine_bij {x y : Row K} (h : area x y ≠ 0) :
    Function.Bijective (combine x y) := by
  suffices hh : Function.Injective (combine x y) from ⟨hh,LinearMap.surjective_of_injective hh⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro a ha
  have e₁ := congrArg (area y) ha
  have e₂ := congrArg (area x) ha
  change area y (a.2 • y+a.1 • x) = area y 0 at e₁
  change area x (a.2 • y+a.1 • x) = area x 0 at e₂
  have e (z : Row K) : area z z = 0 := sub_eq_zero.mpr (mul_comm ..)
  have h' : area y x ≠ 0 := by
    rw [show area y x = -(area x y) from by simp [area]; ring]
    exact neg_ne_zero.mpr h
  simp only [map_add,map_smul,map_zero,e,mul_zero,zero_add,add_zero,smul_eq_mul] at e₁ e₂
  exact Prod.ext (eq_zero_of_ne_zero_of_mul_right_eq_zero h' e₁)
    (eq_zero_of_ne_zero_of_mul_right_eq_zero h e₂)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem good_shift {d : Quad K} (hd : area (delta d.1) (delta d.2) ≠ 0)
    (b : Row K) : Represents volume (fun a => shift a d b) volume := by
  let e := (LinearEquiv.ofBijective _ (combine_bij hd)).restrictScalars ℝ
  have hh := (Represents.linear (m₀:=volume) e).comp
    (Represents.of_preserving (measurePreserving_add_left volume b))
    (measurable_const.add measurable_id)
  apply hh.congr
  filter_upwards with a
  change b + (a.2 • delta d.2 + a.1 • delta d.1) = _
  rw [shift,add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Full.volume [SFinite μ] [SFinite ν] [NeZero μ] [NeZero ν] (h : Full μ)
    (hs : ∀ᵐ r ∂volume, Shear μ ν r) : Represents ν id volume := by
  intro p hp
  obtain ⟨d,he,hd⟩ := h.directions (all_shifts hs hp)
  have hs' : MeasurableSet {z : Row K × Row K | p (shift z.1 d z.2)} :=
    (show Measurable (fun z : Row K × Row K => shift z.1 d z.2) by unfold shift delta; fun_prop) hp
  apply he.trans
  rw [Measure.ae_ae_comm hs']
  refine Iff.trans ?_ (eventually_const (f:=ae ν))
  apply eventually_congr
  filter_upwards with b
  exact good_shift hd b p hp

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {μ : Measure (Mat K)} {t u v r : K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def offsets (u v : K) (z : Mat K) := (normal u z,normal v z)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def marginal (μ : Measure (Mat K)) (u : K) := μ.map (normal u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem normal_cont (u : K) : Continuous (normal u) :=
  show Continuous (fun z : Mat K => z.2-u • z.1) by fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem offsets_cont (u v : K) : Continuous (offsets u v) :=
  (normal_cont u).prodMk (normal_cont v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
instance marginalFinite [IsFiniteMeasure μ] : IsFiniteMeasure (marginal μ u) := by
  unfold marginal
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
instance marginalNz [NeZero μ] : NeZero (marginal μ u) :=
  ⟨(Measure.map_ne_zero_iff (normal_cont u).measurable.aemeasurable).mpr (NeZero.ne _)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Decoupled (μ : Measure (Mat K)) (u v : K) :=
  Represents μ (offsets u v) ((marginal μ u).prod (marginal μ v))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Nonflat (μ : Measure (Mat K)) :=
  ∀ f : Row K →ₗ[K] K, f ≠ 0 → ∀ a b : K, ¬∀ᵐ z ∂μ, f z.1 = a ∧ f z.2 = b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Decoupled.swap [IsFiniteMeasure μ] (h : Decoupled μ u v) : Decoupled μ v u :=
  Represents.comp h (Represents.of_preserving Measure.measurePreserving_swap) measurable_swap

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem norm_combo (u v t : K) (z : Mat K) :
    (v-u) • normal t z = (v-t) • normal u z + (t-u) • normal v z := by
  simp only [normal_apply]
  module

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem units_ae (u : K) : ∀ᵐ v ∂volume, v ≠ u := by simp [ae_iff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem marginal_eq {p : Row K → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂marginal μ t, p x) ↔ ∀ᵐ z ∂μ, p (normal t z) :=
  ae_map_iff (normal_cont t).measurable.aemeasurable hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem scalar_offset (f : Row K →ₗ[K] K) (t : K) (z : Mat K) :
    f (normal t z) = f z.2 - t*f z.1 := by rw [normal_apply,map_sub,map_smul,smul_eq_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem distinct_rows (h : Nonflat μ) (f : Row K →ₗ[K] K) (hf : f ≠ 0)
    (htu : u ≠ t) {a b : K} (ha : ∀ᵐ z ∂μ, f (normal t z) = a)
    (hb : ∀ᵐ z ∂μ, f (normal u z) = b) : False := by
  apply h f hf ((a-b)/(u-t)) (a+t*((a-b)/(u-t)))
  filter_upwards [ha,hb] with z ha hb
  rw [scalar_offset] at ha hb
  have he : f z.1 = (a-b)/(u-t) := by
    rw [eq_div_iff (sub_ne_zero.mpr htu)]
    linear_combination ha - hb
  exact ⟨he,by rw [← he]; linear_combination ha⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem full_offset [IsFiniteMeasure μ] [NeZero μ]
    (h : Nonflat μ) (ht : ∀ᵐ u ∂volume, ∀ᵐ v ∂volume, Decoupled μ u v) (t : K) :
    Full (marginal μ t) := by
  obtain ⟨u,hu,htu⟩ := (ht.and (units_ae t)).exists
  obtain ⟨v,hv,htv⟩ := (hu.and (units_ae t)).exists
  intro f hf c hc
  have hm := f.continuous_of_finiteDimensional.measurable
  have hh := (marginal_eq (μ:=μ) (t:=t) (p:=fun x => f x = c)
    (measurableSet_eq_fun hm measurable_const)).mp hc
  let P := fun x : Mat K => (v-u)*c = (v-t)*f x.1 + (t-u)*f x.2
  have he : ∀ᵐ x ∂(marginal μ u).prod (marginal μ v), P x := by
    apply (hv P (measurableSet_eq_fun measurable_const (by fun_prop))).mp
    filter_upwards [hh] with z hz
    have h' := congrArg f (norm_combo u v t z)
    simp only [map_add,map_smul,smul_eq_mul,hz] at h'
    exact h'
  obtain ⟨y,hy⟩ := (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)).exists
  let b := ((v-u)*c - (t-u)*f y)/(v-t)
  apply distinct_rows h f hf htu (b:=b) hh
  apply (marginal_eq (μ:=μ) (t:=u) (p:=fun x => f x = b)
    (measurableSet_eq_fun hm measurable_const)).mp
  filter_upwards [hy] with x hx
  change (v-u)*c = (v-t)*f x + (t-u)*f y at hx
  rw [show b = _ from rfl,eq_div_iff (sub_ne_zero.mpr htv),mul_comm]
  exact (eq_sub_iff_add_eq.mpr hx.symm)

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {μ : Measure (Mat K)} {t u v r : K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem affine_ae (a : K) {b : K} (hb : b ≠ 0)
    {p : K → Prop} (hp : ∀ᵐ t ∂volume, p t) : ∀ᵐ t ∂volume, p ((t+a)/b) := by
  let l := (LinearEquiv.smulOfNeZero K K b⁻¹ (inv_ne_zero hb)).restrictScalars ℝ
  have he : ∀ᵐ x ∂volume, p (l x) := (linear_ae l).mpr hp
  filter_upwards [ae_move he a] with t ht
  rw [div_eq_mul_inv,mul_comm]
  exact ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem generic_parameter (u : K) {p : K → Prop} (hp : ∀ᵐ t ∂volume, p t) :
    ∀ᵐ v ∂volume, ∀ᵐ r ∂volume, p ((v+r*u)/(1+r)) := by
  obtain ⟨S,hs,hm,he⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hu : ∀ᵐ t ∂volume, t ∉ S := by simpa [ae_iff] using he
  have hm' : MeasurableSet {x : K × K | (x.1+x.2*u)/(1+x.2) ∉ S} :=
    (show Measurable (fun x : K × K => (x.1+x.2*u)/(1+x.2)) by fun_prop) hm.compl
  suffices hw : ∀ᵐ v ∂volume, ∀ᵐ r ∂volume, (v+r*u)/(1+r) ∉ S from
    hw.mono fun _ h => h.mono fun _ hy => by_contra fun hz => hy (hs hz)
  apply (Measure.ae_ae_comm (p:=fun v r => (v+r*u)/(1+r) ∉ S) hm').mpr
  filter_upwards [units_ae (-1:K)] with r hr
  exact affine_ae _ (by simpa [add_comm] using sub_ne_zero.mpr hr) hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shear_eq (u v : K) (hr : 1+r ≠ 0) (z : Mat K) :
    normal v z + r • normal u z = (1+r) • normal ((v+r*u)/(1+r)) z := by
  simp only [normal_apply,smul_sub,smul_smul]
  rw [mul_div_cancel₀ _ hr]
  module

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shear_of_third [IsFiniteMeasure μ] (h : Decoupled μ u v)
    (hr : 1+r ≠ 0) (h' : Decoupled μ u ((v+r*u)/(1+r))) :
    Shear (marginal μ u) (marginal μ v) r := by
  let w := (v+r*u)/(1+r)
  let f := fun x : Row K => (1+r) • x
  have hf : Measurable f := by unfold f; fun_prop
  let ρ := (marginal μ w).map f
  refine ⟨ρ,by unfold ρ; infer_instance,?_⟩
  let g := fun z : Mat K => (z.1,z.2+r • z.1)
  apply Represents.cancel (g:=g) h _ (by unfold g; fun_prop)
  have ht := (Represents.refl (marginal μ u)).prod
    (Represents.map (μ:=marginal μ w) hf) measurable_id hf
  apply (Represents.comp h' ht (measurable_id.prodMap hf)).congr
  filter_upwards with z
  exact Prod.ext rfl (shear_eq u v hr z).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem offset_volume [IsFiniteMeasure μ] [NeZero μ] (h : Nonflat μ)
    (ht : ∀ᵐ u ∂volume, ∀ᵐ v ∂volume, Decoupled μ u v) :
    ∀ᵐ v ∂volume, Represents (marginal μ v) id volume := by
  obtain ⟨u,hu⟩ := ht.exists
  filter_upwards [hu,generic_parameter u hu] with v hv hh
  apply (full_offset h ht u).volume
  filter_upwards [hh,units_ae (-1:K)] with r hr he
  exact shear_of_third hv (by simpa [add_comm] using sub_ne_zero.mpr he) hr

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {μ : Measure (Mat K)} {t u v r : K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def pairLinear (u v : K) : Mat K →ₗ[K] Mat K where
  toFun := offsets u v
  map_add' := by intro x y; simp only [offsets,map_add];rfl
  map_smul' := by
    intro r z
    simp only [offsets,normal_apply,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd] <;> module

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pairBij (h : u ≠ v) : Function.Bijective (pairLinear u v) := by
  suffices hi : Function.Injective (pairLinear u v) from ⟨hi,LinearMap.surjective_of_injective hi⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  have hu : z.2 = u • z.1 := sub_eq_zero.mp (congrArg Prod.fst hz)
  have hv : z.2 = v • z.1 := sub_eq_zero.mp (congrArg Prod.snd hz)
  have hx : (u-v) • z.1 = 0 := by rw [sub_smul,← hu,← hv,sub_self]
  have he := (smul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr h)
  exact Prod.ext he (hu.trans (by rw [he,smul_zero];rfl))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def coordinates (h : u ≠ v) := (LinearEquiv.ofBijective _ (pairBij h)).restrictScalars ℝ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem coordinates_apply (h : u ≠ v) (x : Mat K) :
    coordinates h x = offsets u v x := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem point_class [IsFiniteMeasure μ] [NeZero μ] (h : Nonflat μ)
    (ht : ∀ᵐ u ∂volume, ∀ᵐ v ∂volume, Decoupled μ u v) :
    Represents μ id volume := by
  have hv := offset_volume h ht
  obtain ⟨u,hu,hu'⟩ := (ht.and hv).exists
  obtain ⟨v,hv,hv',he⟩ := (hu.and (hv.and (units_ae u))).exists
  let e := coordinates he.symm
  have hp : Represents μ e volume :=
    Represents.comp (f:=offsets u v) (g:=Prod.map id id) hv
      (hu'.prod hv' measurable_id measurable_id) (measurable_id.prodMap measurable_id)
  have hk := hp.comp (Represents.linear e.symm) e.symm.continuous_of_finiteDimensional.measurable
  exact hk.congr (Eventually.of_forall e.symm_apply_apply)

section Density

variable {X : Type*} [MeasurableSpace X] {m n : Measure X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Represents.ac (h : Represents m id n) : m ≪ n := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs he
  have hf := h (fun x => x ∉ s) hs.compl
  simpa [ae_iff] using hf.mpr (by simpa [ae_iff] using he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Represents.reverse (h : Represents m id n) : Represents n id m :=
  fun p hp => (h p hp).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def density (m n : Measure X) (x : X) := (m.rnDeriv n x).toReal

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem density_meas (m n : Measure X) : Measurable (density m n) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Represents.density_pos [SigmaFinite m] [SigmaFinite n] (h : Represents m id n) :
    ∀ᵐ z ∂n, 0 < density m n z := by
  filter_upwards [h.reverse.ac.ae_le (Measure.rnDeriv_pos h.ac),Measure.rnDeriv_lt_top m n]
    with z hz ht
  exact ENNReal.toReal_pos hz.ne' ht.ne

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem density_integrable [IsFiniteMeasure m] : Integrable (density m n) n :=
  Measure.integrable_toReal_rnDeriv

end Density

end Erdos89.Pencil

end
end
