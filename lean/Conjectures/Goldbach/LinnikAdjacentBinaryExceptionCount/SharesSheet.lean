import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesFan

/-! Compose independently checked simplex bounds by hyperplane cuts.
The spatial checks and the integration checks are separate so each family
of scores can supply its own exact arithmetic. -/
namespace AdjacentPair.Shares.Cone
open Finset Filter MeasureTheory
open scoped Classical Topology

variable {P H A : Type} {k : ℕ}

def RatioBound (B : (Fin k → ℝ) → Prop) (F : (Fin k → ℝ) → ℝ) (M : ℕ) (a : ℕ) : Prop :=
  ∃ g : (Fin k → ℝ) → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧
    (∫ x, g x) ≤ (a:ℝ) / M ∧
    (∀ z, B z → ∀ r : ℝ, 0 < r → kernel 2 r * F z ≤ g (r • z))

theorem RatioBound.weaken {B B' : (Fin k → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ} {M a : ℕ}
    (hb : RatioBound B F M a) (h : ∀ x, B' x → B x) : RatioBound B' F M a := by
  obtain ⟨g,hg,hn,hp,hg'⟩ := hb
  exact ⟨g,hg,hn,hp,fun z hz => hg' z (h z hz)⟩

theorem RatioBound.union {B B' : (Fin k → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ} {M a b : ℕ}
    (hb : RatioBound B F M a) (hc : RatioBound B' F M b) :
    RatioBound (fun x => B x ∨ B' x) F M (a+b) := by
  obtain ⟨f,hf,hfn,hfp,hf'⟩ := hb
  obtain ⟨g,hg,hgn,hgp,hg'⟩ := hc
  refine ⟨f+g,hf.add hg,fun x => add_nonneg (hfn x) (hgn x),?_,?_⟩
  · rw [integral_add' hf hg]
    simpa [add_div] using add_le_add hfp hgp
  · intro z hz r hr
    rcases hz with h | h
    · exact (hf' z h r hr).trans (le_add_of_nonneg_right (hgn _))
    · exact (hg' z h r hr).trans (le_add_of_nonneg_left (hfn _))

theorem RatioBound.list {B : P → (Fin k → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}
    {M : ℕ} {a : P → ℕ} {s : List P} (hb : ∀ p ∈ s, RatioBound (B p) F M (a p)) :
    RatioBound (fun x => ∃ p ∈ s, B p x) F M (s.map a).sum := by
  induction s with
  | nil => exact ⟨fun _ => 0,integrable_zero _ _ _,fun _ => le_rfl,by simp,by simp⟩
  | cons p s ih =>
    have h := (hb p (by simp)).union (ih fun q hq => hb q (by simp [hq]))
    refine h.weaken ?_
    rintro z ⟨q,hq,hz⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .inl hz
    · exact .inr ⟨q,hq,hz⟩

/-- A certificate tree. Each internal node cuts the current region along a wall.
Each final region stores a list of generating rays and a pyramid decomposition. -/
inductive Sheet (P H A : Type) where
  | cut (i : H) (l r : Sheet P H A)
  | cell (v : List P) (a : A) (b : Fan P H)

namespace Sheet
variable [DecidableEq P] [DecidableEq H]

def valid (s : H → P → ℤ) (neg : H → H) (test : List P → A → Bool)
    (good : A → List P → Bool) (k : ℕ) : List H → Sheet P H A → Bool
  | h, .cut i l r => l.valid s neg test good k (i :: h) &&
      r.valid s neg test good k (neg i :: h)
  | h, .cell v a b => test v a && b.valid s k h [] &&
      (b.leaves k).all (fun t => t.all (fun p => decide (p ∈ v)) && good a t)

def price (fee : A → List P → ℕ) (k : ℕ) : Sheet P H A → ℕ
  | .cut _ l r => l.price fee k + r.price fee k
  | .cell _ a b => ((b.leaves k).map (fee a)).sum

theorem cover {s : H → P → ℤ} {neg : H → H} {f : H → (Fin k → ℝ) →ₗ[ℝ] ℝ}
    {v : P → Fin k → ℝ} {test : List P → A → Bool} {good : A → List P → Bool}
    {fee : A → List P → ℕ} {M : ℕ} {F : (Fin k → ℝ) → ℝ} {U : (Fin k → ℝ) → Prop}
    (hv : ∀ i p, 0 < s i p → 0 < f i (v p))
    (hv' : ∀ i p, s i p ≤ 0 → f i (v p) ≤ 0)
    (hv0 : ∀ i p, s i p = 0 → f i (v p) = 0)
    (hf : ∀ i x, f (neg i) x = -f i x)
    (hp : ∀ l a t, test l a = true → (∀ p ∈ t, p ∈ l) → good a t = true →
      RatioBound (fun x => U x ∧ Fan.span v t x) F M (fee a t))
    {h : List H} {b : Sheet P H A} (hb : b.valid s neg test good k h = true) :
    RatioBound (fun x => U x ∧ ∀ i ∈ h, 0 ≤ f i x) F M (b.price fee k) := by
  induction b generalizing h with
  | cut i l r ih ih' =>
    simp only [valid,Bool.and_eq_true] at hb
    refine ((ih hb.1).union (ih' hb.2)).weaken ?_
    rintro x ⟨hx,hx'⟩
    rcases le_total 0 (f i x) with hi | hi
    · exact .inl ⟨hx, by simpa [hi] using hx'⟩
    · exact .inr ⟨hx, by simpa [hf,hi] using hx'⟩
  | cell l a b =>
    simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hb
    have h1 := RatioBound.list (s := b.leaves k)
      (B := fun t x => U x ∧ Fan.span v t x) (a := fee a)
      (fun t ht => hp l a t hb.1.1 (hb.2 t ht).1 (hb.2 t ht).2)
    refine h1.weaken ?_
    rintro x ⟨hx,hx'⟩
    obtain ⟨ps,hps,he⟩ := Fan.cover_full hv hv' hv0 hb.1.2 hx'
    exact ⟨ps,hps,hx,he⟩

end Sheet

theorem RatioBound.part {d : ℕ} {B : (Fin (d+1) → ℝ) → Prop} {F : (Fin (d+1) → ℝ) → ℝ}
    {M a : ℕ} (h : RatioBound B F M a)
    (hc : ∀ᵐ z, z ∈ domain (1/9) d → value d z ≠ 0 →
      B (complete z) ∧ |value d z| / ∏ i, complete z i ≤ F (complete z)) :
    ((d+2).factorial : ℝ) * Shares.part d ≤ (a:ℝ) / M := by
  obtain ⟨g,hg,hgn,hp,hg'⟩ := h
  have he : Shares.part d = ∫ z, integrand d z :=
    (integral_indicator (measurableSet_domain _ _)).symm
  rw [he]
  refine le_trans (radial_bound 2 (measurable_integrand d) integrand_nonneg hg ?_) hp
  filter_upwards [ae_norm hc] with x hx
  let r := (split x).2
  let z := r⁻¹ • (split x).1
  have hn : 0 ≤ g x := hgn x
  change kernel 2 r * integrand d z ≤ _
  by_cases hr : 0 < r
  swap
  · have hk : kernel 2 r = 0 := by
      rcases (le_of_not_gt hr).eq_or_lt with h | h
      · simp [kernel,h]
      · simp [kernel,h.not_ge]
    simpa only [hk,zero_mul] using hn
  by_cases hz : z ∈ domain (1/9) d
  swap
  · rw [integrand,Set.indicator_of_notMem hz,mul_zero]
    exact hn
  rw [integrand,Set.indicator_of_mem hz]
  by_cases hv : value d z = 0
  · rw [hv,abs_zero,zero_div,mul_zero]
    exact hn
  obtain ⟨hz',hF⟩ := hx hr hz hv
  refine (mul_le_mul_of_nonneg_left hF ?_).trans ?_
  · simp only [kernel,hr.le,ite_true]
    positivity
  have hxr : x = r • complete z := unsplit hr
  change kernel 2 r * F (complete z) ≤ g x
  rw [hxr]
  exact hg' _ hz' r hr

end AdjacentPair.Shares.Cone
