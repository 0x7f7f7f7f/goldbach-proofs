import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.FourierTools
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.Separation
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.MarkTheory

section

/-! Two-stage lower tails for a random choice of physical averaging blocks. -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

variable {ι : Type*} [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)]

def law (p : ∀ i, J i → ℝ) (v : ∀ i, J i) := ∏ i, p i (v i)

omit [∀ i, Fintype (J i)] in
theorem law_nonneg {p : ∀ i, J i → ℝ} (hp : ∀ i j, 0 ≤ p i j) (v : ∀ i, J i) :
    0 ≤ law p v := prod_nonneg fun _ _ => hp _ _

theorem law_sum {p : ∀ i, J i → ℝ} (ht : ∀ i, ∑ j, p i j = 1) :
    ∑ v, law p v = 1 := by
  unfold law
  rw [← Fintype.prod_sum p]
  exact prod_eq_one fun i _ => ht i

def tail (d V L : ℝ) := 2 * Real.exp (-(d^2/(2*V))*L)

theorem tail_pos (d V L : ℝ) : 0 < tail d V L := by unfold tail; positivity

theorem tail_mass {p x : ∀ i, J i → ℝ} (hp : ∀ i j, 0 ≤ p i j) (ht : ∀ i, ∑ j, p i j = 1)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ r i)
    {V L d a : ℝ} (hV : 0 < V) (hL : 0 < L) (hd : 0 ≤ d)
    (hu : ∀ i, r i ≤ V) (hv : ∑ i, r i ≤ L)
    (ha : a+d*L ≤ ∑ i, ∑ j, p i j * x i j) :
    ∑ v : ∀ i, J i, (if (∑ i, x i (v i)) < a then law p v else 0) ≤ tail d V L := by
  have h' : ∑ i, r i ^ 2 ≤ V*L := by
    refine (sum_le_sum (fun i _ =>
      show r i ^ 2 ≤ V * r i by rw [sq]; exact mul_le_mul_of_nonneg_right (hu i) (hr i))).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hv hV.le
  apply le_trans _ ((concentration hp ht hr hx (mul_pos hV hL) h' (mul_nonneg hd hL.le)).trans
    (le_of_eq (show _ = tail d V L by unfold tail; congr 2; field_simp)))
  apply sum_le_sum
  intro v _
  by_cases h : (∑ i, x i (v i)) < a
  · have hd' : d*L ≤ |(∑ i, x i (v i)) - ∑ i, ∑ j, p i j * x i j| := by
      refine le_trans ?_ (neg_le_abs _)
      linarith
    rw [ite_eq_left h,ite_eq_left hd']
    exact le_rfl
  rw [ite_eq_right h]
  split
  · exact law_nonneg hp v
  · exact le_rfl

theorem mix_range {I : Type*} [Fintype I] {p J : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (hJ : ∀ i, 0 ≤ J i ∧ J i ≤ 1) :
    0 ≤ ∑ i, p i * J i ∧ ∑ i, p i * J i ≤ 1 := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hp i) (hJ i).1,
    le_trans (sum_le_sum fun i _ => mul_le_of_le_one_right (hp i) (hJ i).2) ht.le⟩

/-- First choose a strategy by independent experiments. For each strategy a second,
conditionally independent round of choices can incur its own lower-tail error. -/
theorem mix_tail {p x : ∀ i, J i → ℝ} (hp : ∀ i j, 0 ≤ p i j) (ht : ∀ i, ∑ j, p i j = 1)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ r i)
    {V L d a : ℝ} (hV : 0 < V) (hL : 0 < L) (hd : 0 ≤ d)
    (hu : ∀ i, r i ≤ V) (hv : ∑ i, r i ≤ L)
    (ha : a+2*d*L ≤ ∑ i, ∑ j, p i j * x i j)
    {F : (∀ i, J i) → ℝ} (hF : ∀ v, 0 ≤ F v)
    (hgood : ∀ v, a + d*L ≤ ∑ i, x i (v i) → 1 - F v ≤ tail d V L) :
    1 - ∑ v, law p v * F v ≤ 2 * tail d V L := by
  have hmain := tail_mass hp ht hr hx hV hL hd hu hv (a := a+d*L) (by linarith)
  rw [← law_sum ht, ← sum_sub_distrib, two_mul]
  have he : ∑ v, law p v * tail d V L = tail d V L := by
    rw [← sum_mul,law_sum ht,one_mul]
  apply le_trans _ (add_le_add hmain he.le)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro v _
  have hv₀ := law_nonneg hp v
  split
  · exact le_trans (sub_le_self _ (mul_nonneg hv₀ (hF v))) (le_add_of_nonneg_right
      (mul_nonneg hv₀ (tail_pos _ _ _).le))
  · rename_i hh
    rw [zero_add,←mul_one_sub]
    exact mul_le_mul_of_nonneg_left (hgood _ (not_lt.mp hh)) hv₀

end Cubic169.Fejer

end
end

section

/-! A label cutoff measured by the cardinality of its physical averaging set. -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

variable {Γ ι : Type} [AddCommGroup Γ] [Fintype ι] {A J : ι → Type}
  [∀ i, Fintype (A i)] [∀ i, Fintype (J i)]
  {w : ∀ i, A i → Γ} {b : ∀ i, J i → A i → ℂ} {ξ : AddChar Γ ℂ}

def logCard (A : ι → Type) [∀ i, Fintype (A i)] (i : ι) :=
  Real.log (Fintype.card (A i) : ℝ)

def keepAbove (A : ι → Type) [∀ i, Fintype (A i)] (J : ι → Type) [∀ i, Fintype (J i)]
    (a : ℝ) : Finset (Label J) := univ.filter (fun l => a ≤ score (logCard A) l)

def trigger (w : ∀ i, A i → Γ) (b : ∀ i, J i → A i → ℂ) (a : ℝ) (ξ : AddChar Γ ℂ) : ℝ :=
  ∑ l ∈ keepAbove A J a, phi w b l ξ

omit [Fintype ι] [∀ i, Fintype (J i)] in
theorem logCard_nonneg [∀ i, Zero (A i)] (i : ι) : 0 ≤ logCard A i :=
  Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := A i)))

theorem trigger_range (hd : ∀ i, detect (w i) (b i) ξ ≤ 1) (a : ℝ) :
    0 ≤ trigger w b a ξ ∧ trigger w b a ξ ≤ 1 :=
  ⟨sum_nonneg fun l _ => phi_nonneg hd l,
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => phi_nonneg hd l)).trans
      (phi_sum w b ξ).le⟩

theorem trigger_compl (w : ∀ i, A i → Γ) (b : ∀ i, J i → A i → ℂ) (a : ℝ)
    (ξ : AddChar Γ ℂ) :
    1 - trigger w b a ξ =
    ∑ l : Label J, if score (logCard A) l < a then phi w b l ξ else 0 := by
  rw [←phi_sum w b ξ,trigger,keepAbove,sum_filter,←sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  by_cases h : a ≤ score (logCard A) l
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),sub_self]
  rw [ite_eq_right h,ite_eq_left (not_le.mp h),sub_zero]

omit [Fintype ι] [∀ i, Fintype (J i)] in
theorem score_option (w : ∀ i, A i → Γ) (b : ∀ i, J i → A i → ℂ)
    (r : ι → ℝ) (ξ : AddChar Γ ℂ) (i : ι) [Fintype (J i)] :
    (∑ j, weight (w i) (b i) j ξ * (if j = none then 0 else r i)) =
    r i * detect (w i) (b i) ξ := by
  rw [Fintype.sum_option]
  simp [weight, detect, mul_sum, mul_comm]

theorem trigger_tail [∀ i, Zero (A i)] (hdet : ∀ i, detect (w i) (b i) ξ ≤ 1)
    {V L d a : ℝ} (hV : 0 < V) (hL : 0 < L) (hd : 0 ≤ d)
    (hu : ∀ i, logCard A i ≤ V) (hv : ∑ i, logCard A i ≤ L)
    (ha : a+d*L ≤ ∑ i, logCard A i * detect (w i) (b i) ξ) :
    1 - trigger w b a ξ ≤ tail d V L := by
  rw [trigger_compl]
  refine tail_mass (p := fun i j => weight (w i) (b i) j ξ)
    (x := fun i j => if j = none then 0 else logCard A i)
    (fun i => weight_nonneg (hdet i)) (fun i => weight_sum _ _ _)
    logCard_nonneg ?_ hV hL hd hu hv ?_
  · intro i j
    split <;> simp [logCard_nonneg]
  · simp only [score_option]
    exact ha

end Cubic169.Fejer

end
end

section

/-! Finite linear combinations of separated averages with controlled Fourier coefficients. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

section Envelope

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A finite linear combination with a bound for the sum of the costs.
An atom may be supplied together with its own (unnormalized) cost. -/
inductive Envelope (P : ℝ → V → Prop) : ℝ → V → Prop where
  | atom {c v} : P c v → Envelope P c v
  | zero : Envelope P 0 0
  | add {a b v w} : Envelope P a v → Envelope P b w → Envelope P (a+b) (v+w)
  | scale {a v} (c : ℂ) : Envelope P a v → Envelope P (‖c‖ * a) (c • v)
  | mono {a b v} : Envelope P a v → a ≤ b → Envelope P b v

namespace Envelope

variable {P : ℝ → V → Prop} {a b : ℝ} {v : V}

theorem nonneg (h : Envelope P a v) (hp : ∀ a v, P a v → 0 ≤ a) : 0 ≤ a := by
  induction h with
  | atom h => exact hp _ _ h
  | zero => exact le_rfl
  | add _ _ ha hb => exact add_nonneg ha hb
  | scale _ _ ha => exact mul_nonneg (norm_nonneg _) ha
  | mono _ h ha => exact ha.trans h

theorem sum {ι : Type*} (s : Finset ι) {c : ι → ℝ} {f : ι → V}
    (h : ∀ j ∈ s, Envelope P (c j) (f j)) : Envelope P (∑ j ∈ s, c j) (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem mix {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) {f : ι → V} (h : ∀ i, Envelope P a (f i)) :
    Envelope P a (∑ i, (p i : ℂ) • f i) := by
  have hu : ∑ i, ‖(p i:ℂ)‖ * a = a := by
    simp_rw [Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (hp _)]
    rw [← Finset.sum_mul,ht,one_mul]
  exact (sum univ (fun i _ => scale _ (h i))).mono hu.le

theorem map {W : Type*} [AddCommGroup W] [Module ℂ W] {Q : ℝ → W → Prop}
    (h : Envelope P a v) (f : V →ₗ[ℂ] W) (hb : 0 ≤ b)
    (hm : ∀ c z, P c z → Envelope Q (c*b) (f z)) : Envelope Q (a*b) (f v) := by
  induction h with
  | atom h => exact hm _ _ h
  | zero => rw [zero_mul,map_zero]; exact zero
  | add _ _ h₁ h₂ => rw [add_mul,map_add]; exact h₁.add h₂
  | scale c _ h₁ => rw [mul_assoc,map_smul]; exact scale c h₁
  | mono _ h h₁ => exact h₁.mono (mul_le_mul_of_nonneg_right h hb)

theorem bound (h : Envelope P a v) (p : V → ℝ) (hb : 0 ≤ b)
    (h0 : p 0 = 0) (ha : ∀ x y, p (x+y) ≤ p x + p y) (hs : ∀ (c : ℂ) x, p (c • x) ≤ ‖c‖ * p x)
    (hatom : ∀ c z, P c z → p z ≤ c*b) : p v ≤ a*b := by
  induction h with
  | atom h => exact hatom _ _ h
  | zero => rw [h0,zero_mul]
  | add _ _ h₁ h₂ => rw [add_mul]; exact (ha _ _).trans (add_le_add h₁ h₂)
  | scale c _ h₁ =>
    rw [mul_assoc]
    exact (hs c _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
  | mono _ h h₁ => exact h₁.trans (mul_le_mul_of_nonneg_right h hb)

end Envelope
end Envelope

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
  refine Envelope.nonneg h ?_
  rintro a f ⟨_,_,_,_,_,_,hh,_⟩
  exact hh.pos

theorem Spread.mul (h : Spread M R A B F) (h' : Tame M D C G) (hd : 0 ≤ D) :
    Spread M (R+D) A (B*C) (F*G) := by
  refine Envelope.map h (LinearMap.mulRight ℂ G) h'.pos ?_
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

end Cubic169.Fejer

end
end

section

/-! Expanding the exact finite detector as shifted averages. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

open Edge

variable {ι : Type} [Fintype ι] {A J : ι → Type}
  [∀ i, Fintype (A i)] [∀ i, Zero (A i)] [∀ i, Fintype (J i)]
  {M N : ℕ} [NeZero N] {R a : ℝ} {w : ∀ i, A i → Grid N} {b : ∀ i, J i → A i → ℂ}

omit [∀ i, Fintype (J i)] in
theorem patch_as_map {Γ : Type} [AddCommGroup Γ] {z : ∀ i, A i → Γ}
    (hi : Function.Injective (offset z)) (l : Label J) :
    patch z l = (words A l).map ⟨offset z,hi⟩ := by rw [patch,map_eq_image]; rfl

theorem phi_atom (hR : 0 ≤ R) (hw : ∀ i, w i 0 = 0)
    (hi : Function.Injective (offset w)) (hloc : ∀ v, tiny M R (offset w v))
    (hb : ∀ i j x, ‖b i j x‖ = 1) (l : Label J) (hl : l ∈ keepAbove A J a) :
    SpreadAtom M (2*R) (Real.exp a) (Fintype.card (Label J)) (fun ξ => (phi w b l ξ : ℂ)) := by
  let β (y : Grid N) := amplitude b l (Function.invFun (offset w) y)
  refine ⟨patch w l, β, coef w b l, ?_, ?_, fun y => amplitude_norm hb _ _,
    ⟨coef_anorm w hb l,?_⟩,?_⟩
  · have hp : 0 < ((patch w l).card : ℝ) := by
      rw [patch_card hi]
      exact_mod_cast (words_nonempty l).card_pos
    rw [←Real.le_log_iff_exp_le hp, patch_log_card hi]
    exact (mem_filter.mp hl).2
  · intro i hi'
    rw [patch_as_map hi] at hi'
    obtain ⟨v,_,rfl⟩ := mem_map.mp hi'
    exact (hloc v).mono (by linarith)
  · intro x hx
    obtain ⟨y,z,rfl⟩ := coef_support hw hx
    rw [two_mul,sub_eq_add_neg]
    exact (hloc y).add (hloc z).neg
  · rw [phi_eq hw]
    congr 1
    funext ξ
    rw [circle,circle,expect_eq_sum_div_card,expect_eq_sum_div_card,patch_card hi,
      patch_as_map hi,sum_map]
    simp [β,Function.leftInverse_invFun hi _]

theorem trigger_spread (hR : 0 ≤ R) (hw : ∀ i, w i 0 = 0)
    (hi : Function.Injective (offset w)) (hloc : ∀ v, tiny M R (offset w v))
    (hb : ∀ i j x, ‖b i j x‖ = 1) (a : ℝ) {bgt : ℝ}
    (hbudget : (Fintype.card (Label J) : ℝ) ≤ Real.exp bgt) :
    Spread M (2*R) (Real.exp a) (Real.exp (2*bgt)) (fun ξ => (trigger w b a ξ : ℂ)) := by
  let c := (Fintype.card (Label J) : ℝ)
  have ht : (fun ξ => (trigger w b a ξ : ℂ)) =
      ∑ l ∈ keepAbove A J a, (fun ξ => (phi w b l ξ : ℂ)) := by
    funext ξ
    simp [trigger]
  rw [ht]
  refine (Envelope.sum (keepAbove A J a) (c := fun _ => c) (fun l hl =>
    Envelope.atom (phi_atom hR hw hi hloc hb l hl))).mono ?_
  rw [sum_const,nsmul_eq_mul,two_mul,Real.exp_add]
  exact mul_le_mul ((Nat.cast_le.mpr (card_le_univ _)).trans hbudget) hbudget (by positivity)
    (Real.exp_pos _).le

variable {t : ℝ} {G n : ℕ} {γ : ℝ}

theorem Root.grid_trigger (r : Root t) {p : ι → Site} (d : ι → Choice (Tile t) n γ)
    (hG : Safe t G) (hs : Spaced p (fun i => (d i).length) G) (hM : 0 < M)
    (hR : 0 ≤ R) (hN : 2*R < N)
    (hshort : ∀ x, ‖offset (shifts t M p (fun i => (d i).length)) x‖ ≤ R)
    (hγ : 0 ≤ γ) {L : ℝ} (hL : ∑ i, ((d i).length:ℝ) * step t ≤ L) (a : ℝ) :
    Spread M (2*R) (Real.exp a) (Real.exp (2*(γ/step t*L)))
      (fun ξ => (trigger (fun i => (d i).shift M N (shear t (p i)))
        (fun i => (d i).channel) a ξ : ℂ)) := by
  refine trigger_spread hR (fun i => (d i).shift_zero _ _ _)
    (r.gShifts_injective hG hs hM hN hshort) ?_ (fun i => (d i).channel_norm) a ?_
  · intro x
    exact ⟨_,reduce_offset _ _ _ _ _ x,hshort x,offset_residue _ _ _ _ x⟩
  · refine label_budget (div_nonneg hγ r.step_pos.le) _ hL ?_
    intro i
    rw [Fintype.card_coe,div_mul_eq_mul_div]
    have he : γ * ((d i).length * step t) / step t = γ * (d i).length := by
      rw [←mul_assoc, mul_div_cancel_right₀ _ r.step_pos.ne']
    rw [he]
    exact (Real.log_le_iff_le_exp (by positivity)).mpr (d i).size

end Cubic169.Fejer

end
end

section

/-! Equal cohorts for full-length and shorter random samples. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

/-- There are m independent groups. Each group chooses one out of B consecutive windows
of length P. The unused rows at the end of the array have relative size at most 2ε. -/
structure Schedule (R P m B : ℕ) (ℓ H c ε : ℝ) : Prop where
  groups : 0 < m
  width : 0 < B
  fit : m * B * P ≤ R
  left : (R:ℝ) - m * (B:ℝ) * P ≤ 2*ε * (m * (B:ℝ) * P)
  upper : m * (P:ℝ) * ℓ ≤ H
  lower : (c-ε)*H ≤ m * (P:ℝ) * ℓ

variable {R P m B : ℕ} {ℓ H c ε L : ℝ}

theorem schedule_exists (hP : 0 < P) (hl : 0 < ℓ) (hc' : c ≤ 1)
    (hε : 0 < ε) (he : 2*ε < c) (hH : 0 < H) (hL : 0 < L)
    (hR : (c-ε/2)*L ≤ R * ℓ) (hR' : R * ℓ ≤ L)
    (hp : 2*P*ℓ ≤ ε*c*H) (hwin : H = L ∨ H ≤ ε*L) :
    ∃ m B : ℕ, Schedule R P m B ℓ H c ε := by
  have hP' : 0 < (P:ℝ) := by exact_mod_cast hP
  have he' : ε < 1/2 := by linarith
  have hle : H ≤ L := hwin.elim (fun e => e.le)
    (fun h => h.trans (mul_le_of_le_one_left hL.le (by linarith)))
  let m := ⌊R * H / (P * L)⌋₊
  have hm₀ : m*(P:ℝ) * L ≤ R * H := by
    rw [mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < (P:ℝ) * L)).mp (Nat.floor_le (by positivity))
  have hm₁ : R * H < ((m:ℝ)+1)*P * L := by
    rw [mul_assoc]
    exact (div_lt_iff₀ (by positivity : 0 < (P:ℝ) * L)).mp (Nat.lt_floor_add_one _)
  have hu : m * (P:ℝ) * ℓ ≤ H := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [mul_le_mul_of_nonneg_right hm₀ hl.le,
      mul_le_mul_of_nonneg_right hR' hH.le]
  have hd : (c-ε)*H ≤ m * (P:ℝ) * ℓ := by
    have hp' : P*ℓ ≤ ε/2 * H := by
      have := mul_le_of_le_one_right (show 0 ≤ ε*H by positivity) hc'
      linarith
    apply le_of_mul_le_mul_right _ hL
    linarith only [mul_lt_mul_of_pos_right hm₁ hl, mul_le_mul_of_nonneg_right hR hH.le,
      mul_le_mul_of_nonneg_right hp' hL.le]
  have hm : 0 < m := by
    by_contra h
    have h₀ := mul_pos (by linarith : 0 < c-ε) hH
    simp [Nat.eq_zero_of_not_pos h] at hd
    linarith
  have hfit : m*P ≤ R := by
    have : m*(P:ℝ) ≤ R := le_of_mul_le_mul_right
      (hm₀.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))) hL
    exact_mod_cast this
  have hw (B : ℕ) (hb : 0 < B) (hf : m*B*P ≤ R)
      (hs : (R:ℝ) - m*(B:ℝ)*P ≤ ε*R) : Schedule R P m B ℓ H c ε := by
    refine ⟨hm,hb,hf,?_,hu,hd⟩
    have hr : (R:ℝ)/2 ≤ m*(B:ℝ)*P := by
      have := mul_le_mul_of_nonneg_right he'.le (Nat.cast_nonneg R)
      linarith
    linarith [mul_le_mul_of_nonneg_left hr hε.le]
  rcases hwin with h | h
  · subst H
    refine ⟨m,1,hw 1 (by decide) (by simpa) ?_⟩
    have hgap := (mul_lt_mul_iff_left₀ hL).mp hm₁
    have hR'' : c/2 * L ≤ R * ℓ := by
      linarith [mul_le_mul_of_nonneg_right he.le hL.le,mul_pos hε hL]
    push_cast
    apply le_of_mul_le_mul_right _ hl
    linarith only [hp, mul_le_mul_of_nonneg_left hR'' hε.le,mul_lt_mul_of_pos_right hgap hl]
  · let b := R / (m*P)
    have tmp := Nat.mul_pos hm hP
    have hb : 0 < b := Nat.div_pos hfit tmp
    refine ⟨m,b,hw b hb (by
      rw [mul_right_comm]
      exact Nat.mul_div_le _ _) ?_⟩
    have hx : m*(P:ℝ) ≤ ε*R := by
      apply le_of_mul_le_mul_right _ hL
      linarith only [hm₀,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg R)]
    have hy : R < m*b*P + m*P := by
      rw [mul_right_comm m b, mul_comm (m*P)]
      exact Nat.lt_div_mul_add tmp
    have hy' : (R:ℝ) ≤ m*(b:ℝ)*P + m*P := by exact_mod_cast hy.le
    linarith

theorem Root.schedules {t η : ℝ} (r : Root t) (hη : regular η) (hP : 0 < P)
    (hε : 0 < ε) (he : 2*ε < 1-5*η) :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ᶠ T : ℕ in atTop, ∀ H : ℝ, H₀ ≤ H →
    (H = logSize T ∨ H ≤ ε * logSize T) →
    ∃ m B, Schedule (rows t η T).card P m B (step t) H (1-5*η) ε := by
  have hc := sub_pos.mpr hη.2
  have hc' : 1-5*η < 1 := by linarith [hη.1]
  have hl := r.step_pos
  refine ⟨2*P*step t/(ε*(1-5*η)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,(r.rows_ratio hη).eventually
    (Ioo_mem_nhds (by linarith : (1-5*η)-ε/2 < 1-5*η) hc')] with T hT hr H hH hh
  have hL := logSize_pos hT
  have h₁ := ((lt_div_iff₀ hL).mp hr.1).le
  have h₂ := ((div_lt_iff₀ hL).mp hr.2).le
  rw [one_mul] at h₂
  exact schedule_exists hP hl hc'.le hε he (lt_of_lt_of_le (by positivity) hH)
    hL h₁ h₂ (by rw [mul_comm _ H]; exact (div_le_iff₀ (by positivity)).mp hH) hh


theorem group_sum (m B : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range m, ∑ j ∈ range B, f (i*B+j) = ∑ k ∈ range (m*B), f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.succ_mul,sum_range_add f]

theorem group_sum_fin (m B : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin m, ∑ j : Fin B, f (i.val*B+j.val) = ∑ k ∈ range (m*B), f k := by
  apply Eq.trans _ (group_sum m B f)
  rw [←Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range B, f (i*B+j)) m]
  exact sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j => f (i.val*B+j)) B

theorem sum_truncate {n k : ℕ} (hn : n ≤ k) {f : ℕ → ℝ} (hu : ∀ j, f j ≤ 1) :
    (∑ i ∈ range k, f i) - (k - (n:ℝ)) ≤ ∑ i ∈ range n, f i := by
  have hh : ∑ i ∈ range (k-n), f (n+i) ≤ (k:ℝ)-n := by
    refine (sum_le_sum fun i _ => hu (n+i)).trans ?_
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_sub hn,le_refl]
  have h := sum_range_add f n (k-n)
  rw [Nat.add_sub_of_le hn] at h
  linarith only [hh,h]

def groupMass (m B P : ℕ) (f : ℕ → ℝ) :=
  ∑ i : Fin m, 𝔼 j : Fin B, ∑ k ∈ range P, f ((i.val*B+j.val)*P+k)

theorem groupMass_eq (m B P : ℕ) (f : ℕ → ℝ) :
    groupMass m B P f = (∑ k ∈ range (m*B*P), f k) / B := by
  simp only [groupMass,expect_eq_sum_div_card,card_univ,Fintype.card_fin,←sum_div]
  rw [group_sum_fin m B (fun i => ∑ k ∈ range P, f (i*P+k)),group_sum]

theorem Schedule.recover (s : Schedule R P m B ℓ H c ε) (hl : 0 < ℓ) (hε : 0 < ε)
    {f : ℕ → ℝ} (hf : ∀ i, f i ≤ 1) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (he : (R:ℝ)*x = ∑ i ∈ range R, f i) :
    c*H*x - 3*ε*H ≤ ℓ * groupMass m B P f := by
  have hB : 0 < (B:ℝ) := Nat.cast_pos.mpr s.width
  have hfit : m * (B:ℝ) * P ≤ (R:ℝ) := by exact_mod_cast s.fit
  have ht := sum_truncate s.fit hf
  rw [← he] at ht
  push_cast at ht
  rw [groupMass_eq,←mul_div_assoc,le_div_iff₀ hB]
  have h₁ := mul_le_mul_of_nonneg_right hfit hx
  have h₂ : 0 ≤ H := le_trans (by positivity) s.upper
  have h₃ : c*H*x - ε*H ≤ m * (P:ℝ)*ℓ*x := by
    linarith only [mul_le_mul_of_nonneg_right s.lower hx,
      mul_le_of_le_one_right (mul_nonneg hε.le h₂) hx']
  linarith only [mul_le_mul_of_nonneg_right h₃ hB.le,
    mul_le_mul_of_nonneg_right s.upper (mul_nonneg hB.le hε.le),
    mul_le_mul_of_nonneg_left s.left hl.le, mul_le_mul_of_nonneg_left ht hl.le,
    mul_le_mul_of_nonneg_left h₁ hl.le]

end Cubic169.Fejer

end
end

section

/-! Integer row indexing and the payoff of a uniformly shifted micro-block grid. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

abbrev Wings (t η : ℝ) (T : ℕ) := ↥(lanes t η T ×ˢ (univ : Finset (ZMod 2)))

def rowNumber (t η : ℝ) (T k : ℕ) := -⌊2 * arm η T / step t⌋ + (k:ℤ)

def location {t η : ℝ} {T : ℕ} (v : Wings t η T) (k : ℕ) : Site := (rowNumber t η T k,v.val)

variable {t η ε ℓ : ℝ} {T k P n G d : ℕ}

theorem row_mem :
    rowNumber t η T k ∈ rows t η T ↔ k < (rows t η T).card := by
  rw [rowNumber,rows,slab,mem_Icc,Int.card_Icc]
  omega

theorem location_mem (v : Wings t η T) (h : k < (rows t η T).card) :
    shear t (location v k) ∈ pool t η T := by
  rw [pool,mem_region,Equiv.symm_apply_apply]
  exact ⟨row_mem.mpr h,(mem_product.mp v.property).1⟩

theorem wing_count (t η : ℝ) (T : ℕ) :
    Fintype.card (Wings t η T) = (lanes t η T).card * 2 := by
  unfold Wings
  rw [Fintype.card_coe,card_product,card_univ,ZMod.card]

theorem Root.wing_pos (r : Root t) (hη : regular η) (hT : 2 ≤ T) :
    0 < Fintype.card (Wings t η T) := by
  rw [wing_count]
  exact Nat.mul_pos (r.lanes_pos hη hT) (by decide)

theorem pool_row_sum (t η : ℝ) (T : ℕ) (f : Expo → ℝ) :
    ∑ k ∈ range (rows t η T).card, ∑ v : Wings t η T, f (shear t (location v k)) =
      ∑ u ∈ pool t η T, f u := by
  rw [pool, region, sum_map, sum_product]
  refine sum_bij (fun k _ => rowNumber t η T k)
    (fun i hi => row_mem.mpr (mem_range.mp hi)) ?_ ?_ ?_
  · intro i hi j hj he
    unfold rowNumber at he
    omega
  · intro y hy
    let a := ⌊2 * arm η T / step t⌋
    have h : -a ≤ y := (mem_Icc.mp hy).1
    have he : rowNumber t η T (y+a).toNat = y := by
      unfold rowNumber
      change -a + _ = y
      omega
    exact ⟨_, mem_range.mpr (row_mem.mp (by rw [he]; exact hy)), he⟩
  · intro i _
    exact (sum_subtype (lanes t η T ×ˢ (univ : Finset (ZMod 2)))
      (p := fun v => v ∈ lanes t η T ×ˢ (univ : Finset (ZMod 2))) (fun _ => Iff.rfl)
      (fun v => f (shear t (rowNumber t η T i,v)))).symm

theorem Root.pool_row_average (r : Root t) (hη : regular η) (hT : 2 ≤ T) (f : Expo → ℝ) :
    ((rows t η T).card:ℝ) * (𝔼 u ∈ pool t η T, f u) =
    ∑ k ∈ range (rows t η T).card, 𝔼 v : Wings t η T, f (shear t (location v k)) := by
  simp only [expect_eq_sum_div_card,card_univ,← sum_div,pool_row_sum,pool_card,wing_count]
  have hp : 0 < ((rows t η T).card:ℝ) := Nat.cast_pos.mpr (r.rows_pos hη hT)
  push_cast
  rw [mul_assoc (↑(rows t η T).card : ℝ), ←div_div, ←mul_div_assoc, mul_div_cancel₀ _ hp.ne']

/-- One slot for each complete stride, except the last stride which accommodates the phase. -/
def copies (P d : ℕ) : ℕ := P / d - 1

theorem copy_end (i : Fin (copies P d)) (v : Fin d) :
    i.val*d+v.val+d ≤ P := by
  have h : i.val+2 ≤ P/d := by
    have := i.isLt
    unfold copies at this
    omega
  have hm := (Nat.mul_le_mul_right d h).trans (Nat.div_mul_le_self P d)
  rw [Nat.add_mul,Nat.two_mul] at hm
  omega

theorem copy_mass (P d : ℕ) : copies P d * d ≤ P :=
  (Nat.mul_le_mul_right d (Nat.sub_le (P/d) 1)).trans (Nat.div_mul_le_self P d)

theorem copy_loss (P : ℕ) (hd : 0 < d) : P ≤ copies P d * d + 2*d := by
  have h₁ : P/d ≤ copies P d + 1 := by unfold copies;omega
  have h₂ := Nat.mul_le_mul_right d h₁
  rw [Nat.add_mul,one_mul] at h₂
  have h₃ := Nat.lt_div_mul_add (a := P) hd
  omega

theorem mesh_threshold (hl : 0 < ℓ) (hε : 0 < ε) (G : ℕ) :
    ∃ n : ℕ, ∀ k ≥ n, (1-ε)*ℓ*((k:ℝ)+G) ≤ meshScore ℓ k := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((G*ℓ + ℓ + 3 * Real.log 2)/(ε*ℓ))
  refine ⟨n, fun k hk => ?_⟩
  apply le_trans _ (meshScore_lower hl.le k)
  have hv : (n:ℝ) ≤ k := by exact_mod_cast hk
  have ht := (div_lt_iff₀ (mul_pos hε hl)).mp (hn.trans_le hv)
  linarith only [ht,mul_nonneg (mul_pos hε hl).le (Nat.cast_nonneg G)]

theorem phase_mean (hl : 0 < ℓ) (hε : 0 < ε) (hd : 0 < d)
    (hP : 2*(d:ℝ) ≤ ε*P) {e : ℝ} (he : (1-ε)*ℓ*d ≤ e)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    ℓ * ((∑ i ∈ range P, f i) - 2*ε*P) ≤
      𝔼 v : Fin d, ∑ i : Fin (copies P d), e * f (i.val*d+v.val) := by
  let s := ∑ i ∈ range (copies P d * d), f i
  have hs : 0 ≤ s := sum_nonneg fun i _ => (hf i).1
  have hs' : s ≤ (P:ℝ) := by
    refine (sum_le_sum (s := range (copies P d * d)) (fun i _ => (hf i).2)).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_one]
    exact_mod_cast copy_mass P d
  have hx : (∑ i ∈ range P, f i) - ε*P ≤ s := by
    have hh := sum_truncate (copy_mass P d) (fun i => (hf i).2)
    have ha : (P:ℝ) ≤ ↑(copies P d * d) + 2*(d:ℝ) := by exact_mod_cast copy_loss P hd
    unfold s
    linarith only [hh,ha,hP]
  have hd' := (Nat.cast_pos (α := ℝ)).mpr hd
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,sum_comm,
    group_sum_fin (copies P d) d (fun i => e*f i),←mul_sum,le_div_iff₀ hd']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hs)
  have hsmall : (∑ i ∈ range P, f i) - 2*ε*P ≤ (1-ε)*s := by
    linarith only [hx,mul_le_mul_of_nonneg_left hs' hε.le]
  linarith only [mul_le_mul_of_nonneg_right hsmall (mul_pos hl hd').le]

end Cubic169.Fejer

end
end

section

/-! Independent tickets for the longitudinal windows of the sheared sampling pool. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

open Edge

variable {t η ε γ : ℝ} {T B G n P M : ℕ} {s : Finset (Choice (Tile t) n γ)}

/-- One ticket determines the detector, window, transverse position, sign and phase. -/
abbrev Ticket (s : Finset (Choice (Tile t) n γ)) (B G : ℕ) (η : ℝ) (T : ℕ) :=
  Σ j : s, Fin B × Wings t η T × Fin (j.val.length + G)

def ticketMass (p : s → ℝ) (e : Ticket s B G η T) :=
  p e.1 / ((B:ℝ) * (Fintype.card (Wings t η T) : ℝ) * ((e.1.val.length:ℝ) + G))

theorem ticketMass_nonneg {p : s → ℝ} (hp : ∀ j, 0 ≤ p j) (e : Ticket s B G η T) :
    0 ≤ ticketMass p e := div_nonneg (hp _) (by positivity)

theorem tickets_sum (p : s → ℝ) (F : Ticket s B G η T → ℝ) :
    ∑ e, ticketMass p e * F e =
    ∑ j, p j * (𝔼 b : Fin B, 𝔼 v : Wings t η T, 𝔼 a : Fin (j.val.length + G),
      F ⟨j,b,v,a⟩) := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  simp only [ticketMass,Fintype.sum_prod_type,expect_eq_sum_div_card,
    card_univ,Fintype.card_fin,←sum_div,←mul_sum,Nat.cast_add]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem Root.ticketMass_sum (r : Root t) (hη : regular η) (hT : 2 ≤ T)
    (hB : 0 < B) (hG : 0 < G) {p : s → ℝ} (hp : ∑ j, p j = 1) :
    ∑ e : Ticket s B G η T, ticketMass p e = 1 := by
  have h := tickets_sum p (fun _ : Ticket s B G η T => 1)
  simp only [mul_one] at h
  rw [h]
  apply Eq.trans _ hp
  refine sum_congr rfl fun j _ => ?_
  have hw := r.wing_pos hη hT
  have hn : 0 < j.val.length + G := by omega
  simp only [expect_eq_sum_div_card,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  field_simp

def start (B P i b : ℕ) := (i*B+b)*P

def ticketSite (P i : ℕ) (e : Ticket s B G η T) (k : ℕ) :=
  location e.2.2.1 (start B P i e.2.1 + (k * (e.1.val.length + G) + e.2.2.2.val))

def payout (r : Root t) (M P : ℕ) (x : Torus) (i : ℕ) (e : Ticket s B G η T) :=
  ∑ k : Fin (copies P (e.1.val.length + G)),
    meshScore (step t) e.1.val.length *
      pulseAt r M e.1.val (shear t (ticketSite P i e k)) x

theorem payout_bounds (r : Root t) (M P : ℕ) (x : Torus) (i : ℕ) (e : Ticket s B G η T) :
    0 ≤ payout r M P x i e ∧ payout r M P x i e ≤ P * step t := by
  have hl := r.step_pos
  unfold payout
  constructor
  · exact sum_nonneg fun _ _ => mul_nonneg (meshScore_nonneg ..) (pulse_bounds r _ _ _ _).1
  · refine (sum_le_sum (fun _ _ => mul_le_of_le_one_right (meshScore_nonneg ..)
      (pulse_bounds r _ _ _ _).2)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (meshScore_upper hl.le _) (Nat.cast_nonneg _)).trans ?_
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hl.le
    exact_mod_cast (Nat.mul_le_mul_left (copies P (e.1.val.length + G))
      (Nat.le_add_right e.1.val.length G)).trans (copy_mass _ _)

theorem payout_mean (r : Root t) (M : ℕ) (x : Torus) (i : ℕ)
    (hG : 0 < G) (hε : 0 < ε)
    (hP : ∀ j : s, 2*((j.val.length:ℝ)+G) ≤ ε*P)
    (he : ∀ j : s, (1-ε)*step t*((j.val.length:ℝ)+G) ≤ meshScore (step t) j.val.length)
    (j : s) (b : Fin B) (v : Wings t η T) :
    step t * ((∑ k ∈ range P, pulseAt r M j.val
      (shear t (location v (start B P i b+k))) x) - 2*ε*P) ≤
      𝔼 a : Fin (j.val.length + G), payout r M P x i (⟨j,b,v,a⟩ : Ticket s B G η T) := by
  let f (k : ℕ) := pulseAt r M j.val (shear t (location v (start B P i b+k))) x
  exact phase_mean (d := j.val.length + G) (P := P) (f := f)
    (e := meshScore (step t) j.val.length) r.step_pos hε (by omega)
    (by push_cast; exact hP j) (by push_cast; exact he j) (fun _ => pulse_bounds r M j.val _ x)


variable {m : ℕ} {H : ℝ}

def payoutExpected (r : Root t) (M P B T G : ℕ) (η : ℝ) (x : Torus) (i : Fin m) (j : s) :=
  𝔼 b : Fin B, 𝔼 v : Wings t η T, 𝔼 a : Fin (j.val.length + G),
    payout r M P x i (⟨j,b,v,a⟩ : Ticket s B G η T)

theorem Root.single_pay (r : Root t) (hη : regular η) (hT : 2 ≤ T)
    (hG : 0 < G) (hε : 0 < ε)
    (hP : ∀ j : s, 2*((j.val.length:ℝ)+G) ≤ ε*P)
    (he : ∀ j : s, (1-ε)*step t*((j.val.length:ℝ)+G) ≤ meshScore (step t) j.val.length)
    (hs : Schedule (rows t η T).card P m B (step t) H (1-5*η) ε)
    (M : ℕ) (x : Torus) (j : s) :
    (1-5*η)*H * (𝔼 u ∈ pool t η T, pulseAt r M j.val u x) - 5*ε*H ≤
    ∑ i : Fin m, payoutExpected r M P B T G η x i j := by
  let f (u : Expo) := pulseAt r M j.val u x
  let F (k : ℕ) := 𝔼 v : Wings t η T, f (shear t (location v k))
  let _ : Nonempty (Wings t η T) := Fintype.card_pos_iff.mp (r.wing_pos hη hT)
  let _ : Nonempty (Fin B) := Fin.pos_iff_nonempty.mp hs.width
  have hw : (pool t η T).Nonempty := card_pos.mp (r.pool_pos hη hT)
  have hu : ∀ i, F i ≤ 1 := fun i => expect_le univ_nonempty fun v _ =>
    (pulse_bounds r _ _ _ _).2
  have hx : 0 ≤ 𝔼 u ∈ pool t η T, f u := expect_nonneg fun u _ => (pulse_bounds r _ _ _ _).1
  have hx' : 𝔼 u ∈ pool t η T, f u ≤ 1 := expect_le hw fun u _ => (pulse_bounds r _ _ _ _).2
  have hrec := hs.recover r.step_pos hε hu hx hx' (r.pool_row_average hη hT f)
  have hwin (i : Fin m) : step t * ((𝔼 b : Fin B,
      ∑ k ∈ range P, F (start B P i b + k)) - 2*ε*P) ≤
      payoutExpected r M P B T G η x i j := by
    refine le_trans ?_ (expect_le_expect (fun b _ => expect_le_expect (fun v _ =>
      payout_mean r M x i hG hε hP he j b v)))
    simp only [←mul_expect,expect_sub_distrib,Fintype.expect_const]
    apply le_of_eq
    congr 2
    apply expect_congr rfl
    intro b _
    exact (expect_sum_comm _ _ (fun v k => f (shear t (location v (start B P i b + k))))).symm
  refine le_trans ?_ (sum_le_sum fun i _ => hwin i)
  rw [←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (1-5*η)*H * (𝔼 u ∈ pool t η T, f u) - 5*ε*H ≤
    step t * (groupMass m B P F - m * (2*ε*P))
  linarith only [hrec,mul_le_mul_of_nonneg_left hs.upper hε.le]

theorem Root.payout_lower (r : Root t) (hη : regular η) (hT : 2 ≤ T)
    (hG : 0 < G) (hε : 0 < ε)
    (hP : ∀ j : s, 2*((j.val.length:ℝ)+G) ≤ ε*P)
    (he : ∀ j : s, (1-ε)*step t*((j.val.length:ℝ)+G) ≤ meshScore (step t) j.val.length)
    (hs : Schedule (rows t η T).card P m B (step t) H (1-5*η) ε)
    (M : ℕ) (x : Torus) {p : s → ℝ} (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1) :
    (1-5*η)*H * (∑ j, p j * (𝔼 u ∈ pool t η T, pulseAt r M j.val u x)) - 5*ε*H ≤
      ∑ i : Fin m, ∑ e : Ticket s B G η T, ticketMass p e * payout r M P x i e := by
  have hw := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left
    (r.single_pay hη hT hG hε hP he hs M x j) (hp j))
  simp only [mul_sub,sum_sub_distrib,←sum_mul,ht,one_mul] at hw
  apply le_trans _ (le_trans hw ?_)
  · rw [mul_sum]
    exact le_of_eq (by congr 1; exact sum_congr rfl fun _ _ => by ring)
  simp only [tickets_sum]
  apply le_of_eq
  simp only [mul_sum]
  exact sum_comm

end Cubic169.Fejer

end
end

section

/-! Every draw has a disjoint packing and a deterministic bound for the total length. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

open Edge

variable {t η ε γ H : ℝ} {T B G m n N : ℕ} {s : Finset (Choice (Tile t) n γ)}

abbrev Slots (P : ℕ) (e : Fin m → Ticket s B G η T) :=
  Σ i : Fin m, Fin (copies P ((e i).1.val.length + G))

variable (P : ℕ) (e : Fin m → Ticket s B G η T)

def slotChoice (z : Slots P e) := (e z.1).1.val

def slotSite (z : Slots P e) := ticketSite P z.1 (e z.1) z.2

def slotRow (z : Slots P e) :=
  start B P z.1 (e z.1).2.1 + (z.2.val * ((slotChoice P e z).length + G) +
    (e z.1).2.2.2.val)

theorem slot_lo (z : Slots P e) : z.1.val*B*P ≤ slotRow P e z :=
  (Nat.mul_le_mul_right P (Nat.le_add_right _ (e z.1).2.1.val)).trans (Nat.le_add_right _ _)

theorem slot_hi (z : Slots P e) :
    slotRow P e z + ((slotChoice P e z).length + G) ≤ (z.1.val+1)*B*P := by
  have hb := (e z.1).2.1.isLt
  have hx : z.1.val*B+(e z.1).2.1.val+1 ≤ (z.1.val+1)*B := by
    rw [Nat.succ_mul]
    omega
  refine le_trans ?_ (Nat.mul_le_mul_right P hx)
  rw [Nat.succ_mul,slotRow,start,add_assoc]
  exact Nat.add_le_add_left (copy_end z.2 (e z.1).2.2.2) _

theorem slot_before (z w : Slots P e) (h : z.1 < w.1) :
    slotRow P e z + ((slotChoice P e z).length + G) ≤ slotRow P e w :=
  (slot_hi P e z).trans ((Nat.mul_le_mul_right P
    (Nat.mul_le_mul_right B (show z.1.val+1 ≤ w.1.val from h))).trans (slot_lo P e w))

theorem slot_within (i : Fin m) (a b : Fin (copies P ((e i).1.val.length+G))) (h : a < b) :
    slotRow P e ⟨i,a⟩ + ((slotChoice P e ⟨i,a⟩).length + G) ≤ slotRow P e ⟨i,b⟩ := by
  have hx := Nat.mul_le_mul_right ((e i).1.val.length+G) (show a.val+1 ≤ b.val from h)
  rw [Nat.succ_mul] at hx
  simp only [slotRow,slotChoice]
  omega

theorem slot_gap (z w : Slots P e) (h : z ≠ w) :
    slotRow P e z + ((slotChoice P e z).length + G) ≤ slotRow P e w ∨
    slotRow P e w + ((slotChoice P e w).length + G) ≤ slotRow P e z := by
  rcases lt_trichotomy z.1 w.1 with hz|he|hw
  · exact Or.inl (slot_before P e z w hz)
  · obtain ⟨i,a⟩ := z
    obtain ⟨j,b⟩ := w
    change i = j at he
    subst j
    rcases lt_or_gt_of_ne (show a ≠ b from fun ha => h (by rw [ha])) with hl|hr
    · exact Or.inl (slot_within P e i a b hl)
    · exact Or.inr (slot_within P e i b a hr)
  · exact Or.inr (slot_before P e w z hw)

theorem slot_spaced (hG : 0 < G) :
    Spaced (slotSite P e) (fun z => (slotChoice P e z).length) G := by
  intro z w h hw
  change rowNumber t η T (slotRow P e z) ≤ rowNumber t η T (slotRow P e w) at hw
  change rowNumber t η T (slotRow P e z) + ((slotChoice P e z).length:ℤ) + (G:ℤ) ≤
    rowNumber t η T (slotRow P e w)
  unfold rowNumber at hw ⊢
  rcases slot_gap P e z w h with hp|hp <;> omega

theorem slot_mem (hG : 0 < G)
    (hs : Schedule (rows t η T).card P m B (step t) H (1-5*η) ε) (z : Slots P e) :
    shear t (slotSite P e z) ∈ pool t η T := by
  apply location_mem
  have he := (slot_hi P e z).trans ((Nat.mul_le_mul_right P
    (Nat.mul_le_mul_right B z.1.isLt)).trans hs.fit)
  change slotRow P e z < _
  omega

theorem slot_le (z : Slots P e) : (slotChoice P e z).length ≤ P := by
  have h := copy_end z.2 (e z.1).2.2.2
  unfold slotChoice
  omega

theorem slot_total (r : Root t)
    (hs : Schedule (rows t η T).card P m B (step t) H (1-5*η) ε) :
    ∑ z : Slots P e, ((slotChoice P e z).length:ℝ) * step t ≤ H := by
  rw [Fintype.sum_sigma]
  have he (i : Fin m) : ∑ a : Fin (copies P ((e i).1.val.length+G)),
      ((slotChoice P e ⟨i,a⟩).length:ℝ)*step t ≤ P * step t := by
    simp only [slotChoice,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ r.step_pos.le
    exact_mod_cast (Nat.mul_le_mul_left (copies P ((e i).1.val.length+G))
      (Nat.le_add_right (e i).1.val.length G)).trans (copy_mass _ _)
  refine (sum_le_sum (fun i _ => he i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  exact hs.upper

end Cubic169.Fejer

end
end

section

/-! Averages of window detectors, including both independent rounds of sampling. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

open Edge

variable {t η ε γ H a d R : ℝ} {T B G m n N P M : ℕ}
  {s : Finset (Choice (Tile t) n γ)} {p : s → ℝ}

def sampled (M P : ℕ) (e : Fin m → Ticket s B G η T) (a : ℝ) (ξ : Freq N) :=
  trigger (fun z => (slotChoice P e z).shift M N (shear t (slotSite P e z)))
    (fun z => (slotChoice P e z).channel) a ξ

def lottery (p : s → ℝ) (m B G T : ℕ) (η : ℝ)
    (e : Fin m → Ticket s B G η T) :=
  law (fun _ : Fin m => ticketMass p) e

def randomTest (p : s → ℝ) (M P m B G T : ℕ) (η a : ℝ) (ξ : Freq N) :=
  ∑ e, lottery p m B G T η e * sampled M P e a ξ

theorem lottery_nonneg (hp : ∀ j, 0 ≤ p j) (e : Fin m → Ticket s B G η T) :
    0 ≤ lottery p m B G T η e :=
  law_nonneg (fun _ e => ticketMass_nonneg hp e) e

theorem iid_sum {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {p : J → ℝ} (ht : ∑ j, p j = 1) :
    ∑ e : I → J, law (fun _ => p) e = 1 := by
  convert law_sum (p := fun _ : I => p) (fun _ => ht) using 4

theorem iid_tail {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {p : J → ℝ} {x : I → J → ℝ} (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    {V L d a : ℝ} (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ V)
    (hV : 0 < V) (hL : 0 < L) (hd : 0 ≤ d) (hv : ∑ _ : I, V ≤ L)
    (ha : a+2*d*L ≤ ∑ i, ∑ j, p j * x i j)
    {F : (I → J) → ℝ} (hF : ∀ v, 0 ≤ F v)
    (hgood : ∀ v, a + d*L ≤ ∑ i, x i (v i) → 1 - F v ≤ tail d V L) :
    1 - ∑ v, law (fun _ : I => p) v * F v ≤ 2 * tail d V L := by
  convert mix_tail (J := fun _ : I => J) (p := fun _ => p)
    (x := x) (r := fun _ => V) (fun _ => hp) (fun _ => ht) (fun _ => hV.le)
    hx hV hL hd (fun _ => le_rfl) hv ha hF hgood using 5

theorem lottery_sum (ht : ∑ e : Ticket s B G η T, ticketMass p e = 1) (m : ℕ) :
    ∑ e, lottery p m B G T η e = 1 :=
  iid_sum ht

theorem Root.sampled_range (r : Root t) [NeZero N] (M P : ℕ)
    (e : Fin m → Ticket s B G η T) (a : ℝ) (ξ : Freq N) :
    0 ≤ sampled M P e a ξ ∧ sampled M P e a ξ ≤ 1 :=
  trigger_range (fun _ => r.detect_le _ _ _ _) a

theorem Root.randomTest_range (r : Root t) [NeZero N] (hp : ∀ j, 0 ≤ p j)
    (ht : ∑ e : Ticket s B G η T, ticketMass p e = 1)
    (M P m : ℕ) (a : ℝ) (ξ : Freq N) :
    0 ≤ randomTest p M P m B G T η a ξ ∧ randomTest p M P m B G T η a ξ ≤ 1 :=
  mix_range (lottery_nonneg hp) (lottery_sum ht m) (fun e => r.sampled_range M P e a ξ)

theorem Root.sampled_tail (r : Root t) [NeZero N] (e : Fin m → Ticket s B G η T)
    (hs : Schedule (rows t η T).card P m B (step t) H (1-5*η) ε)
    (hV : 0 < (P:ℝ)*step t) (hH : 0 < H) (hd : 0 ≤ d)
    (ξ : Freq N) (ha : a+d*H ≤ ∑ i : Fin m, payout r M P (freqLift ξ) i (e i)) :
    1 - sampled M P e a ξ ≤ tail d (P*step t) H := by
  refine trigger_tail (fun _ => r.detect_le _ _ _ _) hV hH hd ?_ ?_ ?_
  · intro z
    exact (meshScore_upper r.step_pos.le _).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (slot_le P e z)) r.step_pos.le)
  · exact (sum_le_sum (fun i _ => meshScore_upper r.step_pos.le _)).trans (slot_total P e r hs)
  · simp only [logCard,tile_log,r.detect_eq,Fintype.sum_sigma]
    exact ha

theorem Root.randomTest_tail (r : Root t) [NeZero N]
    (hp : ∀ j, 0 ≤ p j) (ht : ∑ e : Ticket s B G η T, ticketMass p e = 1)
    (hs : Schedule (rows t η T).card P m B (step t) H (1-5*η) ε)
    (hV : 0 < (P:ℝ)*step t) (hH : 0 < H) (hd : 0 ≤ d) (ξ : Freq N)
    (ha : a+2*d*H ≤ ∑ i : Fin m, ∑ e : Ticket s B G η T,
      ticketMass p e * payout r M P (freqLift ξ) i e) :
    1 - randomTest p M P m B G T η a ξ ≤ 2 * tail d (P*step t) H := by
  refine iid_tail (I := Fin m) (a := a) (F := fun e : Fin m → Ticket s B G η T => sampled M P e a ξ)
    (x := fun i e => payout r M P (freqLift ξ) i e)
    (ticketMass_nonneg hp) ht (fun i e => payout_bounds _ _ _ _ i e) hV hH hd ?_ ha
    (fun e => (r.sampled_range M P e a ξ).1) (fun e hx => r.sampled_tail e hs hV hH hd ξ hx)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  exact hs.upper

theorem Root.randomTest_spread (r : Root t) [NeZero N]
    (hp : ∀ j, 0 ≤ p j) (ht : ∑ e : Ticket s B G η T, ticketMass p e = 1)
    (hs : Schedule (rows t η T).card P m B (step t) H (1-5*η) ε)
    (hG : Safe t G) (hM : 0 < M) (hR : 0 ≤ R) (hN : 2*R < N)
    (hshort : ∀ e : Fin m → Ticket s B G η T,
      ∀ x, ‖offset (shifts t M (slotSite P e) (fun z => (slotChoice P e z).length)) x‖ ≤ R)
    (hγ : 0 ≤ γ) (a : ℝ) :
    Spread M (2*R) (Real.exp a) (Real.exp (2*(γ/step t*H)))
      (fun ξ : Freq N => (randomTest p M P m B G T η a ξ:ℂ)) := by
  have he : (fun ξ : Freq N => (randomTest p M P m B G T η a ξ : ℂ)) =
      ∑ e, (lottery p m B G T η e:ℂ) • (fun ξ : Freq N => (sampled M P e a ξ : ℂ)) := by
    funext ξ
    rw [Finset.sum_apply]
    simp only [randomTest,Complex.ofReal_sum,Complex.ofReal_mul,Pi.smul_apply,smul_eq_mul]
  rw [he]
  apply Envelope.mix _ (lottery_nonneg hp) (lottery_sum ht m)
  intro e
  exact r.grid_trigger (slotChoice P e) hG (slot_spaced P e hG.1) hM hR hN (hshort e)
    hγ (slot_total P e r hs) a

end Cubic169.Fejer

end
end

section

/-! A single finite experiment works for all frequencies, thresholds and subwindows. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

open Edge

variable {t η κ d ε : ℝ} {N M : ℕ}

/-- The experiment returns a multiplier between zero and one, with a lower
tail estimate whenever the observed cost is above the requested threshold. -/
structure Captured [NeZero N] (M : ℕ) (R H a κ d V : ℝ) (f J : Freq N → ℝ) : Prop where
  range : ∀ ξ, 0 ≤ J ξ ∧ J ξ ≤ 1
  upper : ∀ ξ, a + 3*d ≤ f ξ → 1 - J ξ ≤ 4 * Real.exp (-(d^2/(2*V))*H)
  spread : Spread M (2*R) (Real.exp (a*H)) (Real.exp (2*(κ*H))) (fun ξ => (J ξ:ℂ))

theorem test_margin {w c v a H : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (he : 0 < ε)
    (hd : 9*ε ≤ d) (hH : 0 ≤ H) (ha : a+3*d ≤ w*c) (hv : c-4*ε ≤ v) :
    a*H + 2*d*H ≤ w*H*v - 5*ε*H := by
  have hx : a + 2*d ≤ w*v - 5*ε := by
    linarith only [hd,ha,mul_le_mul_of_nonneg_left hv hw,
      mul_le_mul_of_nonneg_right hw' he.le]
  convert mul_le_mul_of_nonneg_right hx hH using 1 <;> ring

theorem short_radius {T N : ℕ} (hT : 2 ≤ T) (hη : regular η) (hN : 32*T < N) :
    2*(T:ℝ)^(1-2*η) < N := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hu : (T:ℝ)^(1-2*η) ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht
      (show 1-2*η ≤ 1 by linarith [hη.1])
  have hn : (2:ℝ)*T < N := by exact_mod_cast (show 2*T < N by omega)
  linarith

variable {L : Type} [CommGroup L] [Fintype L] [TopologicalSpace L] [DiscreteTopology L]
  [MeasurableSpace L] [BorelSpace L] [DecidableEq L]

set_option maxHeartbeats 700000 in
theorem Root.harvest (r : Root t) (hη : regular η) (q : Expo →* L)
    (hq : Function.Surjective q) (hM : 0 < M) {z : Triple} (hz : z ≠ 0)
    {c : (L → ℂ) → ℝ} (hc : Marked.Cost q c) (hκ : 0 < κ) (hd : 0 < d) :
    ∃ ε V H₀ : ℝ, 0 < ε ∧ 0 < V ∧ 0 < H₀ ∧
      ∀ᶠ T : ℕ in atTop, ∀ H : ℝ, H₀ ≤ H → (H = logSize T ∨ H ≤ ε * logSize T) →
      ∀ (N : ℕ) [NeZero N], 32*T < N → ∀ a : ℝ, ∃ J : Freq N → ℝ,
        Captured M ((T:ℝ)^(1-2*η)) H a κ d V
          (fun ξ => (1-5*η)*c (Cell.adjusted z (poolLabel q) (pool3 t η T) ξ)) J := by
  let ε := min ((1-5*η)/4) (d/10)
  have hη' := hη.2
  have hη₀ := hη.1
  have he : 0 < ε := lt_min (by linarith) (by linarith)
  have he' : 2*ε < 1-5*η := by
    have : ε ≤ (1-5*η)/4 := min_le_left _ _
    linarith
  have he'' : 9*ε ≤ d := by
    have : ε ≤ d/10 := min_le_right _ _
    linarith
  have hγ := mul_pos hκ r.step_pos
  obtain ⟨G,hG⟩ := r.safe_gap
  obtain ⟨n,hn⟩ := mesh_threshold r.step_pos he G
  have hready := Marked.cost_ready r q hq hM hz hc he
  obtain ⟨s,p,hp,ht,hdet⟩ := r.finite_detection hη q z hc.cont hready n hγ he (by linarith)
  let K := s.sup (fun j => j.length)
  have hk (j : s) : j.val.length ≤ K := le_sup (f := fun j => j.length) j.property
  obtain ⟨P,hP⟩ := exists_nat_gt (2*((K:ℝ)+G)/ε)
  have hP' : 0 < P := by
    exact_mod_cast (show (0:ℝ) < P from lt_of_le_of_lt (by positivity) hP)
  have hp' (j : s) : 2*((j.val.length:ℝ)+G) ≤ ε*P := by
    rw [mul_comm ε]
    exact le_trans (by gcongr; exact hk j) ((div_lt_iff₀ he).mp hP).le
  obtain ⟨H₀,hH₀,hsch⟩ := r.schedules hη hP' he he'
  have hV := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hP') r.step_pos
  refine ⟨ε,P*step t,H₀,he,hV,hH₀,?_⟩
  filter_upwards [hdet,hsch,r.offset_short hη M K,eventually_ge_atTop 2] with T hdet hsch ho hT
  intro H hH hwin N hnz hN a
  have hpos := hH₀.trans_le hH
  obtain ⟨m,B,hs⟩ := hsch H hH hwin
  have ht' := r.ticketMass_sum hη hT hs.width hG.1 ht
  refine ⟨randomTest p M P m B G T η (a*H), r.randomTest_range hp ht' M P m (a*H), ?_, ?_⟩
  · intro ξ ha
    rw [show 4 * Real.exp (-(d^2/(2*((P:ℝ)*step t)))*H) = 2 * tail d (P*step t) H by
      unfold tail; ring]
    refine r.randomTest_tail hp ht' hs hV hpos hd.le ξ ?_
    refine le_trans ?_ (r.payout_lower hη hT hG.1 he hp'
      (fun j => hn _ j.val.length_ge) hs M (freqLift ξ) hp ht)
    exact test_margin (by linarith : 0 ≤ 1-5*η) (by linarith) he he'' hpos.le ha (hdet N ξ).le
  · have hs' (e : Fin m → Ticket s B G η T) :=
      ho (slotSite P e) (fun z => (slotChoice P e z).length) (slot_mem P e hG.1 hs)
        (fun z => hk (e z.1).1) ((slot_spaced P e hG.1).rows hG.1)
    have heq := r.randomTest_spread hp ht' hs hG hM (by positivity) (short_radius hT hη hN)
      hs' hγ.le (a*H)
    rwa [mul_div_cancel_right₀ _ r.step_pos.ne'] at heq

end Cubic169.Fejer

end
end
