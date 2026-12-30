import Conjectures.Bsd.PortErStripZeroFree.L006
import Conjectures.Bsd.PortErStripZeroFree.L009

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Graphs/Boxes/BoxRules.lean
section
noncomputable section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set Function Metric
open scoped Pointwise
variable {Z : Flow}

structure Bounds (Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ) : Prop where
  zero {φ' φ : Z → ℝ} : IsProfile φ' → IsProfile φ → Λ 0 φ' φ = (∫ σ, φ' σ) * ∫ σ, φ σ
  lipschitz {ψ χ φ' φ : Z → ℝ} : IsProfile ψ → IsProfile χ → IsProfile φ' → IsProfile φ → Λ ψ φ' φ ≤ Λ χ φ' φ + (∫ σ, φ' σ) * Z.dist₁ ψ χ
  mono {ψ φ' φ χ' χ : Z → ℝ} : IsProfile ψ → IsProfile φ' → IsProfile φ → IsProfile χ' → IsProfile χ → φ' ≤ χ' → φ ≤ χ →
    Λ ψ φ' φ ≤ Λ ψ χ' χ ∧ (∫ σ, φ' σ) * (∫ σ, φ σ) - Λ ψ φ' φ ≤ (∫ σ, χ' σ) * (∫ σ, χ σ) - Λ ψ χ' χ

structure Rules (Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ) : Prop extends Bounds Λ where
  add {ψ φ χ φ' : Z → ℝ} : IsProfile ψ → IsProfile φ → IsProfile χ → IsProfile φ' → Disjoint (support φ) (support χ) →
    Λ ψ (φ + χ) φ' = Λ ψ φ φ' + Λ ψ χ φ' ∧ Λ ψ φ' (φ + χ) = Λ ψ φ' φ + Λ ψ φ' χ
  shift {ψ φ' φ : Z → ℝ} (u : Z) : IsProfile ψ → IsProfile φ' → IsProfile φ → Λ ψ (Z.shift u φ') (Z.shift u φ) = Λ ψ φ' φ
  pullback {ψ φ' φ : Z → ℝ} (u : Z) : IsProfile ψ → IsProfile φ' → IsProfile φ → Λ (Z.shift u ψ) (Z.pullback u φ') φ = Z.exp u * Λ ψ φ' φ
  anti {ψ χ φ' φ : Z → ℝ} {S : Set Z} : IsProfile ψ → IsProfile χ → IsProfile φ' → IsProfile φ → IsClosed S →
    (∀ θ ∈ support φ', ∀ ρ ∈ support φ, ρ * θ⁻¹ ∈ S) → (∀ σ ∈ S, ψ σ ≤ χ σ) → Λ χ φ' φ ≤ Λ ψ φ' φ

variable {Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ} {ψ φ' φ : Z → ℝ} {A A' B B' S : Set Z} {a a' b b' c c' δ : ℝ}

def ind (A : Set Z) (a : ℝ) : Z → ℝ := A.indicator fun _ => a

theorem Piece.ind (h : Piece A) (ha : 0 ≤ a) : IsProfile (ind A a) := .const h.1 h.2 ha
theorem Piece.integral (h : Piece A) : ∫ σ, Boxes.ind A a σ = volume.real A * a := integral_indicator_const a h.1
theorem ind_of_mem {σ} (h : σ ∈ A) : ind A a σ = a := indicator_of_mem h _
theorem ind_mono (l : a ≤ a') : ind A a ≤ ind A a' := fun _ => indicator_le_indicator l
theorem smul_ind (h : ℝ) : h • ind A a = ind A (h * a) := by ext σ; by_cases k : σ ∈ A <;> simp [ind, k]

def positionStrip (Z : Flow) (δ : ℝ) : Set Z := {z | -δ ≤ Z.pos z ∧ Z.pos z ≤ δ}

theorem Piece.piece_positionStrip (δ : ℝ) : Piece (positionStrip Z δ) := .of_compact (Z.isCompact_setOf_pos_mem_Icc ..)
theorem positionStrip_mono (l : a ≤ b) : positionStrip Z a ⊆ positionStrip Z b := fun _ h => ⟨by linarith [h.1], h.2.trans l⟩
theorem volume_positionStrip (h : 0 ≤ δ) : volume.real (positionStrip Z δ) = 2 * δ := by
  rw [Measure.real, positionStrip, Z.volume_pos_mem_Icc, ENNReal.toReal_ofReal] <;> linarith

theorem Piece.compact (h : Piece A) (h' : Piece B) : IsCompact (closure B * (closure A)⁻¹) := h'.2.isCompact_closure.mul h.2.isCompact_closure.inv

theorem mem_quotients : ∀ θ ∈ A, ∀ ρ ∈ B, ρ * θ⁻¹ ∈ closure B * (closure A)⁻¹ :=
  fun _ h _ h' => mul_mem_mul (subset_closure h') (inv_mem_inv.2 (subset_closure h))

variable (Λ) in
def flat (c a b : ℝ) (A B : Set Z) : ℝ := Λ (ind (closure B * (closure A)⁻¹) c) (ind A a) (ind B b)

namespace Rules
variable (R : Rules Λ)
include R

theorem bounds (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) : 0 ≤ Λ ψ φ' φ ∧ Λ ψ φ' φ ≤ (∫ σ, φ' σ) * ∫ σ, φ σ := by
  have z : Λ ψ 0 φ = 0 := by simpa using (R.add h .zero .zero p (by simp)).1
  simpa [z] using R.mono h .zero p p' p p'.1 le_rfl

variable (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : Piece A) (hB : Piece B)
include hc ha hb hA hB

theorem compare_flat (h : IsProfile ψ) (k : IsClosed S) (s : ∀ θ ∈ A, ∀ ρ ∈ B, ρ * θ⁻¹ ∈ S) :
    ((∀ σ ∈ S, c ≤ ψ σ) → Λ ψ (ind A a) (ind B b) ≤ flat Λ c a b A B) ∧ ((∀ σ ∈ S, ψ σ ≤ c) → flat Λ c a b A B ≤ Λ ψ (ind A a) (ind B b)) := by
  have p := (Piece.of_compact (hA.compact hB)).ind hc
  have H {ψ χ} (h : IsProfile ψ) (h' : IsProfile χ) := R.anti h h' (hA.ind ha) (hB.ind hb) (k.inter (hA.compact hB).isClosed) fun θ m ρ m' =>
    ⟨s _ (support_indicator_subset m) _ (support_indicator_subset m'), mem_quotients _ (support_indicator_subset m) _ (support_indicator_subset m')⟩
  exact ⟨fun l => H p h fun σ m => (ind_of_mem m.2).trans_le (l σ m.1), fun l => H h p fun σ m => (l σ m.1).trans (ind_of_mem m.2).ge⟩

theorem flat_eq (k : IsCompact S) (s : ∀ θ ∈ A, ∀ ρ ∈ B, ρ * θ⁻¹ ∈ S) : flat Λ c a b A B = Λ (ind S c) (ind A a) (ind B b) :=
  have := R.compare_flat hc ha hb hA hB ((Piece.of_compact k).ind hc) k.isClosed s
  (this.2 fun _ m => (ind_of_mem m).le).antisymm (this.1 fun _ m => (ind_of_mem m).ge)

theorem flat_bounds : 0 ≤ flat Λ c a b A B ∧ flat Λ c a b A B ≤ a * b * (volume.real A * volume.real B) :=
  (R.bounds ((Piece.of_compact (hA.compact hB)).ind hc) (hA.ind ha) (hB.ind hb)).imp_right fun h => h.trans_eq (by rw [hA.integral, hB.integral]; ring)

theorem flat_mono (l : a ≤ a') (l' : b ≤ b') : flat Λ c a b A B ≤ flat Λ c a' b' A B ∧
    flat Λ c a' b' A B ≤ flat Λ c a b A B + (a' * b' - a * b) * (volume.real A * volume.real B) :=
  (R.mono ((Piece.of_compact (hA.compact hB)).ind hc) (hA.ind ha) (hB.ind hb) (hA.ind (ha.trans l)) (hB.ind (hb.trans l'))
    (ind_mono l) (ind_mono l')).imp_right fun h => by simp only [hA.integral, hB.integral, flat] at h ⊢; linarith

theorem flat_right (u : Z) : flat Λ c a b ((· * u) ⁻¹' A) ((· * u) ⁻¹' B) = flat Λ c a b A B := by
  rw [R.flat_eq hc ha hb (hA.right u) (hB.right u) (hA.compact hB) fun θ m ρ m' => by simpa [mul_assoc] using mem_quotients (A := A) (B := B) (θ * u) m (ρ * u) m',
    flat, ← R.shift u⁻¹ ((Piece.of_compact (hA.compact hB)).ind hc) (hA.ind ha) (hB.ind hb)]
  unfold Flow.shift; rw [inv_inv]; rfl

theorem flat_left (u : Z) : flat Λ c a b ((u * ·) ⁻¹' A) B = Z.exp u * flat Λ c ((Z.exp u)⁻¹ * a) b A B := by
  have e := Z.exp_pos u
  rw [R.flat_eq hc ha hb (hA.left u) hB ((Homeomorph.mulRight u⁻¹).isCompact_preimage.2 (hA.compact hB))
    fun θ m ρ m' => by simpa [mul_assoc] using mem_quotients (A := A) (B := B) (u * θ) m ρ m',
    flat, ← R.pullback u ((Piece.of_compact (hA.compact hB)).ind hc) (hA.ind (by positivity)) (hB.ind hb)]
  congr 1 with σ; by_cases k : u * σ ∈ A <;> simp [Flow.pullback, ind, k, e.ne']

omit hA in
theorem content_left : Content (flat Λ c a b · B) where
  nonneg h := (R.flat_bounds hc ha hb h hB).1
  le := ⟨a * b * volume.real B, fun A h => by linarith [(R.flat_bounds hc ha hb h hB).2]⟩
  add h h' d := by
    have k := (h.union h').compact hB
    rw [R.flat_eq hc ha hb h hB k fun θ m => mem_quotients θ (.inl m), R.flat_eq hc ha hb h' hB k fun θ m => mem_quotients θ (.inr m),
      ← (R.add ((Piece.of_compact k).ind hc) (h.ind ha) (h'.ind ha) (hB.ind hb) (d.mono support_indicator_subset support_indicator_subset)).1]
    exact congrArg (Λ _ · _) (indicator_union_of_disjoint d _)

omit hB in
theorem content_right : Content (flat Λ c a b A) where
  nonneg h := (R.flat_bounds hc ha hb hA h).1
  le := ⟨a * b * volume.real A, fun B h => by linarith [(R.flat_bounds hc ha hb hA h).2]⟩
  add h h' d := by
    have k := hA.compact (h.union h')
    rw [R.flat_eq hc ha hb hA h k fun θ m ρ m' => mem_quotients θ m ρ (.inl m'), R.flat_eq hc ha hb hA h' k fun θ m ρ m' => mem_quotients θ m ρ (.inr m'),
      ← (R.add ((Piece.of_compact k).ind hc) (h.ind hb) (h'.ind hb) (hA.ind ha) (d.mono support_indicator_subset support_indicator_subset)).2]
    exact congrArg (Λ _ _) (indicator_union_of_disjoint d _)

theorem flat_compare (hA' : Piece A') (hB' : Piece B') (hδ : 0 ≤ δ) (sA : A ⊆ positionStrip Z δ) (sB : B ⊆ positionStrip Z δ) (sA' : A' ⊆ positionStrip Z δ) (sB' : B' ⊆ positionStrip Z δ) :
    flat Λ c a b A B * (volume.real A' * volume.real B') ≤
      (flat Λ c a b A' B' + (Real.exp (4 * δ) ^ 2 - 1) * (a * b) * (volume.real A' * volume.real B')) * (volume.real A * volume.real B) := by
  set E := Real.exp (4 * δ)
  have E1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have ha' : 0 ≤ E * a := by positivity
  have key := ((R.content_right hc ha hb hA).mul (c := volume.real A') (by positivity)).compare_right
    ((R.content_right hc ha' hb hA').mul (c := E * volume.real A) (by positivity)) hB hB' fun x m u m' X hX => by
      have e := R.flat_right hc ha hb (hA.right u⁻¹) hX u
      simp only [preimage_preimage, mul_inv_cancel_right, preimage_id'] at e
      have := (R.content_left hc ha hb hX).compare_left ((R.content_left hc ha' hb hX).mul (c := E) (by positivity)) (hA.right u⁻¹) hA'
        fun y n v n' Y hY => by
          have := Z.exp_pos v
          have l : Z.exp v ≤ E ∧ Z.exp v⁻¹ ≤ E := by
            have := And.intro (And.intro (sB m) (sB' m')) (And.intro (sA n) (sA' n'))
            simp only [positionStrip, mem_ofPred_eq, Flow.pos_mul, Flow.pos_inv, Flow.exp, E, Real.exp_le_exp] at this ⊢
            constructor <;> linarith
          rw [R.flat_left hc ha hb hY hX]
          exact mul_le_mul l.1 (R.flat_mono hc (by positivity) hb hY hX (by grw [← Z.exp_inv, l.2]) le_rfl).1
            (R.flat_bounds hc (by positivity) hb hY hX).1 (by positivity)
      rw [show volume.real ((· * u⁻¹) ⁻¹' A) = volume.real A by simp [Measure.real]] at this
      rw [e]; linarith
  grw [(R.flat_mono hc ha hb hA' hB' (le_mul_of_one_le_left ha E1) le_rfl).2] at key
  linarith [mul_le_mul_of_nonneg_left (R.flat_bounds hc ha hb hA' hB').2 (mul_nonneg (sub_nonneg.2 E1) (show 0 ≤ volume.real A * volume.real B by positivity))]

end Rules
end GaussianFoundations.Boxes
end
end

-- Graphs/Boxes/LimitFunction.lean
section
noncomputable section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set Function Metric
variable {Z : Flow} {Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ} {A B : Set Z} {a a' b b' c c' δ η : ℝ}

structure IsForm (ℓ : ℝ → ℝ → ℝ → ℝ) : Prop where
  clamp (c a b : ℝ) : ℓ c a b = ℓ (max c 0) (max a 0) (max b 0)
  nonneg {c a b : ℝ} : 0 ≤ c → 0 ≤ a → 0 ≤ b → 0 ≤ ℓ c a b
  zero {a b : ℝ} : 0 ≤ a → 0 ≤ b → ℓ 0 a b = a * b
  anti {c c' a b : ℝ} : 0 ≤ c → 0 ≤ a → 0 ≤ b → c ≤ c' → ℓ c' a b ≤ ℓ c a b
  lipschitz {c c' a b : ℝ} : 0 ≤ c → 0 ≤ c' → 0 ≤ a → 0 ≤ b → ℓ c a b ≤ ℓ c' a b + 2 * a * |c - c'|
  mono {c a b a' b' : ℝ} : 0 ≤ c → 0 ≤ a → 0 ≤ b → a ≤ a' → b ≤ b' → ℓ c a b ≤ ℓ c a' b'
  sub_mono {c a b a' b' : ℝ} : 0 ≤ c → 0 ≤ a → 0 ≤ b → a ≤ a' → b ≤ b' → a * b - ℓ c a b ≤ a' * b' - ℓ c a' b'

namespace IsForm
variable {ℓ : ℝ → ℝ → ℝ → ℝ} (F : IsForm ℓ)
include F

theorem le (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) : ℓ c a b ≤ a * b := F.zero ha hb ▸ F.anti le_rfl ha hb hc

theorem abs_sub_le (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc' : 0 ≤ c') (ha' : 0 ≤ a') (hb' : 0 ≤ b') :
    |ℓ c a b - ℓ c' a' b'| ≤ 2 * a * |c - c'| + |a - a'| * b + a' * |b - b'| := by
  refine (dist_triangle4 _ (ℓ c' a b) (ℓ c' a' b) _).trans (add_le_add_three ?_ ?_ ?_) <;> rw [Real.dist_eq, abs_sub_le_iff]
  · exact ⟨by linarith [F.lipschitz hc hc' ha hb], by rw [abs_sub_comm]; linarith [F.lipschitz hc' hc ha hb]⟩
  · obtain l | l := le_total a a' <;> constructor <;>
      nlinarith [F.mono hc' ‹_› hb l le_rfl, F.sub_mono hc' ‹_› hb l le_rfl, le_abs_self (a - a'), neg_abs_le (a - a')]
  · obtain l | l := le_total b b' <;> constructor <;>
      nlinarith [F.mono hc' ha' ‹_› le_rfl l, F.sub_mono hc' ha' ‹_› le_rfl l, le_abs_self (b - b'), neg_abs_le (b - b')]

theorem continuous : Continuous fun p : ℝ × ℝ × ℝ => ℓ p.1 p.2.1 p.2.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun q => ?_)
    (Continuous.tendsto' (f := fun q : ℝ × ℝ × ℝ => 2 * max q.2.1 0 * |max q.1 0 - max p.1 0| + |max q.2.1 0 - max p.2.1 0| * max q.2.2 0 +
      max p.2.1 0 * |max q.2.2 0 - max p.2.2 0|) (by fun_prop) _ _ (by simp)))
  dsimp only; rw [F.clamp, F.clamp p.1]; apply F.abs_sub_le <;> simp

theorem comp {X : Type*} [TopologicalSpace X] {c a b : X → ℝ} (hc : Continuous c) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => ℓ (c x) (a x) (b x) := F.continuous.comp (hc.prodMk (ha.prodMk hb))

end IsForm

variable (Λ) in
def density (δ c a b : ℝ) : ℝ := flat Λ c a b (positionStrip Z δ) (positionStrip Z δ) / (2 * δ * (2 * δ))

variable (Λ) in
def ell (c a b : ℝ) : ℝ := limUnder (𝓝[>] 0) fun δ => density Λ δ (max c 0) (max a 0) (max b 0)

def err (δ : ℝ) : ℝ := Real.exp (4 * δ) ^ 2 - 1

theorem continuous_err : Continuous err := by unfold err; fun_prop
@[simp] theorem err_zero : err 0 = 0 := by simp [err]

theorem eventually_lt {f : ℝ → ℝ} (c : Continuous f) {x : ℝ} (h : f 0 < x) : ∀ᶠ η in 𝓝[>] 0, 0 < η ∧ f η < x :=
  eventually_mem_nhdsWithin.and (((c.tendsto 0).eventually_lt_const h).filter_mono nhdsWithin_le_nhds)

namespace Rules
variable (R : Rules Λ)
include R

section
variable (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
include hc ha hb

theorem flat_density (hA : Piece A) (hB : Piece B) (sA : A ⊆ positionStrip Z η) (sB : B ⊆ positionStrip Z η) (h : δ ∈ Ioc 0 η) :
    |flat Λ c a b A B - density Λ δ c a b * (volume.real A * volume.real B)| ≤ err η * (a * b) * (volume.real A * volume.real B) := by
  have s := positionStrip_mono (Z := Z) h.2
  have l := R.flat_compare hc ha hb hA hB (.piece_positionStrip δ) (.piece_positionStrip δ) (h.1.le.trans h.2) sA sB s s
  have l' := R.flat_compare hc ha hb (.piece_positionStrip δ) (.piece_positionStrip δ) hA hB (h.1.le.trans h.2) s s sA sB
  have p : 0 < 2 * δ * (2 * δ) := by have := h.1; positivity
  rw [volume_positionStrip h.1.le, show flat Λ c a b (positionStrip Z δ) (positionStrip Z δ) = density Λ δ c a b * _ from (div_mul_cancel₀ _ p.ne').symm] at l l'
  rw [abs_sub_le_iff, err]
  constructor <;> refine le_of_mul_le_mul_right ?_ p <;> linarith

theorem tendsto_density : Tendsto (density Λ · c a b) (𝓝[>] 0) (𝓝 (ell Λ c a b)) := by
  simp only [ell, max_eq_left, hc, ha, hb]
  refine tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩))
  obtain ⟨η, hη, l⟩ := (eventually_lt (f := fun η => err η * (a * b)) (by (have fRule := @continuous_err; fun_prop)) (x := ε) (by simpa)).exists
  refine ⟨_, image_mem_map (Ioc_mem_nhdsGT hη), ?_⟩
  rintro _ ⟨δ, h, rfl⟩ _ ⟨δ', h', rfl⟩
  have p : 0 < 2 * δ * (2 * δ) := by have := h.1; positivity
  have := R.flat_density hc ha hb (.piece_positionStrip δ) (.piece_positionStrip δ) (positionStrip_mono h.2) (positionStrip_mono h.2) h'
  rw [volume_positionStrip h.1.le, show flat Λ c a b (positionStrip Z δ) (positionStrip Z δ) = density Λ δ c a b * _ from (div_mul_cancel₀ _ p.ne').symm,
    ← sub_mul, abs_mul, abs_of_pos p] at this
  exact (le_of_mul_le_mul_right this p).trans_lt l

theorem flat_ell (hA : Piece A) (hB : Piece B) {σ θ : Z} (hη : 0 < η) (sA : A ⊆ ball θ η) (sB : B ⊆ ball (σ * θ) η) :
    |flat Λ c a b A B - Z.exp σ * ell Λ c ((Z.exp σ)⁻¹ * a) b * (volume.real A * volume.real B)| ≤ err η * (a * b) * (volume.real A * volume.real B) := by
  have e := Z.exp_pos σ
  have ha' : 0 ≤ (Z.exp σ)⁻¹ * a := by positivity
  have s {x y : Z} (h : x ∈ ball y η) := abs_le.1 ((Z.abs_pos_sub_le ..).trans h.le)
  have := le_of_tendsto (((R.tendsto_density hc ha' hb).mul_const _).const_sub _).abs <| eventually_of_mem (Ioc_mem_nhdsGT hη) fun δ =>
    R.flat_density hc ha' hb ((hA.left σ⁻¹).right (σ * θ)) (hB.right (σ * θ)) (fun x m => by have := s (sA m); simp at this; constructor <;> linarith)
      fun x m => by simpa [positionStrip] using s (sB m)
  rw [R.flat_right hc ha' hb (hA.left _) hB] at this
  simp only [Measure.real, measure_preimage_mul_right, measure_preimage_mul] at this ⊢
  have E := R.flat_left hc ha hb (hA.left σ⁻¹) hB σ
  simp only [preimage_preimage, inv_mul_cancel_left, preimage_id'] at E
  grw [E, mul_assoc, ← mul_sub, abs_mul, this, abs_of_pos e]
  apply le_of_eq; field_simp

end

theorem isForm : IsForm (ell Λ) := by
  have T {c a b} := @R.tendsto_density _ _ a b c
  have ev {P : ℝ → Prop} (h : ∀ δ > 0, P δ) : ∀ᶠ δ in 𝓝[>] 0, P δ := eventually_nhdsWithin_of_forall h
  have E {c a b} δ (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) := R.flat_eq hc ha hb (.piece_positionStrip δ) (.piece_positionStrip δ) (S := positionStrip Z (2 * δ)) (Z.isCompact_setOf_pos_mem_Icc ..)
    fun θ m ρ m' => by simp only [positionStrip, mem_ofPred_eq, Flow.pos_mul, Flow.pos_inv] at *; constructor <;> linarith
  have P {a} δ (ha : 0 ≤ a) := (Piece.piece_positionStrip (Z := Z) δ).ind ha
  refine ⟨by simp [ell], fun hc ha hb => ?_, fun {a b} ha hb => ?_, fun hc ha hb l => ?_, fun {c c' a b} hc hc' ha hb => ?_, fun hc ha hb l l' => ?_,
    fun {c a b a' b'} hc ha hb l l' => ?_⟩
  · exact ge_of_tendsto (T hc ha hb) (ev fun δ _ => div_nonneg (R.flat_bounds hc ha hb (.piece_positionStrip δ) (.piece_positionStrip δ)).1 (by positivity))
  · refine tendsto_nhds_unique (T le_rfl ha hb) (tendsto_nhds_of_eventually_eq (ev fun δ h => ?_))
    rw [density, flat, show ind _ 0 = (0 : Z → ℝ) from indicator_zero .., R.zero (P δ ha) (P δ hb)]
    simp only [(Piece.piece_positionStrip δ).integral, volume_positionStrip h.le]; field_simp
  · refine le_of_tendsto_of_tendsto (T (hc.trans l) ha hb) (T hc ha hb) (ev fun δ _ => div_le_div_of_nonneg_right ?_ (by positivity))
    rw [E δ hc ha hb, E δ (hc.trans l) ha hb]
    exact R.anti (P _ hc) (P _ (hc.trans l)) (P δ ha) (P δ hb) isClosed_univ (by simp) fun σ _ => ind_mono l σ
  · refine le_of_tendsto_of_tendsto (T hc ha hb) ((T hc' ha hb).add_const _) (ev fun δ h => ?_)
    have d : Z.dist₁ (ind (positionStrip Z (2 * δ)) c) (ind (positionStrip Z (2 * δ)) c') = ∫ σ, ind (positionStrip Z (2 * δ)) |c - c'| σ :=
      integral_congr_ae (.of_forall fun σ => by by_cases k : σ ∈ positionStrip Z (2 * δ) <;> simp [ind, k])
    simp only [density]
    grw [E δ hc ha hb, E δ hc' ha hb, R.lipschitz (P _ hc) (P (2 * δ) hc') (P δ ha) (P δ hb), d, (Piece.piece_positionStrip _).integral, (Piece.piece_positionStrip _).integral,
      volume_positionStrip h.le, volume_positionStrip (by positivity)]
    apply le_of_eq; field_simp
  · exact le_of_tendsto_of_tendsto (T hc ha hb) (T hc (ha.trans l) (hb.trans l'))
      (ev fun δ _ => div_le_div_of_nonneg_right (R.flat_mono hc ha hb (.piece_positionStrip δ) (.piece_positionStrip δ) l l').1 (by positivity))
  · refine le_of_tendsto_of_tendsto ((T hc ha hb).const_sub _) ((T hc (ha.trans l) (hb.trans l')).const_sub _) (ev fun δ h => ?_)
    simp only [density]
    grw [(R.flat_mono hc ha hb (.piece_positionStrip δ) (.piece_positionStrip δ) l l').2, volume_positionStrip h.le]
    apply le_of_eq; field_simp; ring

end Rules
end GaussianFoundations.Boxes
end
end

-- Graphs/Boxes/LimitFormula.lean
section
noncomputable section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set Function Metric GaussianFoundations.Flow
variable {Z : Flow} {Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ} {ℓ : ℝ → ℝ → ℝ → ℝ} {ψ φ' φ ω χ' χ : Z → ℝ} {a b ε : ℝ} {σ θ : Z}

variable (Z) in
def sides : Z × Z ≃ₜ Z × Z :=
  { toFun p := (p.2, p.1 * p.2), invFun p := (p.2 * p.1⁻¹, p.1), left_inv _ := by simp, right_inv _ := by simp }

theorem sides_preserving : MeasurePreserving (sides Z) := measurePreserving_prod_mul_swap_right ..

theorem integrable_sides (h' : Integrable φ') (h : Integrable φ) : Integrable fun p : Z × Z => φ' p.2 * φ (p.1 * p.2) :=
  (sides_preserving.integrable_comp_emb (sides Z).measurableEmbedding).2 (h'.mul_prod h)

theorem integral_sides (φ' φ : Z → ℝ) : ∫ p : Z × Z, φ' p.2 * φ (p.1 * p.2) = (∫ σ, φ' σ) * ∫ σ, φ σ :=
  (sides_preserving.integral_comp (sides Z).measurableEmbedding fun p => φ' p.1 * φ p.2).trans (integral_prod_mul ..)

def integrand (ℓ : ℝ → ℝ → ℝ → ℝ) (ψ φ' φ : Z → ℝ) (p : Z × Z) : ℝ := Z.exp p.1 * ℓ (ψ p.1) ((Z.exp p.1)⁻¹ * φ' p.2) (φ (p.1 * p.2))

namespace IsForm
variable (F : IsForm ℓ)
include F

theorem integrable (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) : Integrable (integrand ℓ ψ φ' φ) := by
  have e : AEStronglyMeasurable fun p : Z × Z => Z.exp p.1 := by have hp := Z.continuous_exp; fun_prop
  refine (integrable_sides p'.2 p.2).mono' (e.mul (F.continuous.comp_aestronglyMeasurable (h.2.1.comp_fst.prodMk ((e.inv₀.mul p'.2.1.comp_snd).prodMk
    (p.2.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul ..)))))) (.of_forall fun ⟨σ, θ⟩ => ?_)
  have e := Z.exp_pos σ
  have a := mul_nonneg (inv_pos.2 e).le (p'.1 θ)
  grw [integrand, Real.norm_of_nonneg (mul_nonneg e.le (F.nonneg (h.1 _) a (p.1 _))), F.le (h.1 _) a (p.1 _)]
  apply le_of_eq; field_simp

theorem abs_integral_sub_le (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) (k : IsProfile ω) (q' : IsProfile χ') (q : IsProfile χ) :
    |(∫ p, integrand ℓ ψ φ' φ p) - ∫ p, integrand ℓ ω χ' χ p| ≤
      2 * (Z.dist₁ ψ ω * ∫ σ, φ' σ) + Z.dist₁ φ' χ' * (∫ σ, φ σ) + (∫ σ, χ' σ) * Z.dist₁ φ χ := by
  have i : Integrable fun p : Z × Z => 2 * (|ψ p.1 - ω p.1| * φ' p.2) := ((h.2.sub k.2).abs.mul_prod p'.2).const_mul 2
  have j := integrable_sides (φ' := fun σ => |φ' σ - χ' σ|) (p'.2.sub q'.2).abs p.2
  have l := integrable_sides (φ := fun σ => |φ σ - χ σ|) q'.2 (p.2.sub q.2).abs
  rw [← integral_sub (F.integrable h p' p) (F.integrable k q' q), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((i.add j).add l) (.of_forall fun ⟨σ, θ⟩ => ?_)).trans_eq ?_
  · have e := Z.exp_pos σ
    have e' := (inv_pos.2 e).le
    simp only [integrand, Pi.add_apply]
    grw [← mul_sub, Real.norm_eq_abs, abs_mul, F.abs_sub_le (h.1 _) (mul_nonneg e' (p'.1 _)) (p.1 _) (k.1 _) (mul_nonneg e' (q'.1 _)) (q.1 _),
      ← mul_sub, abs_mul, abs_inv, abs_of_pos e]
    apply le_of_eq; field_simp
  · rw [integral_add' (i.add j) l, integral_add' i j, integral_sides (fun σ => |φ' σ - χ' σ|), integral_sides _ fun σ => |φ σ - χ σ|, integral_const_mul,
      Measure.volume_eq_prod, integral_prod_mul fun σ => |ψ σ - ω σ|]; rfl

end IsForm

theorem Bounds.abs_sub_le (R : Bounds Λ) (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) (k : IsProfile ω) (q' : IsProfile χ') (q : IsProfile χ) :
    |Λ ψ φ' φ - Λ ω χ' χ| ≤ Z.dist₁ ψ ω * (∫ σ, φ' σ) + Z.dist₁ φ' χ' * (∫ σ, φ σ) + (∫ σ, χ' σ) * Z.dist₁ φ χ := by
  refine (dist_triangle4 _ (Λ ω φ' φ) (Λ ω χ' φ) _).trans (add_le_add_three ?_ ?_ ?_) <;> rw [Real.dist_eq, abs_sub_le_iff]
  · exact ⟨by linarith [R.lipschitz h k p' p], by rw [dist₁_comm]; linarith [R.lipschitz k h p' p]⟩
  · have M {f g} (a : IsProfile f) (b : IsProfile g) (l : f ≤ g) := R.mono k a p b p l le_rfl
    rw [dist₁_eq p'.2 q'.2]
    constructor <;> linarith [(M (p'.inf q') (p'.sup q') inf_le_sup).2, (M (p'.inf q') p' inf_le_left).1, (M (p'.inf q') q' inf_le_right).1,
      (M p' (p'.sup q') le_sup_left).1, (M q' (p'.sup q') le_sup_right).1]
  · have M {f g} (a : IsProfile f) (b : IsProfile g) (l : f ≤ g) := R.mono k q' a q' b le_rfl l
    rw [dist₁_eq p.2 q.2]
    constructor <;> linarith [(M (p.inf q) (p.sup q) inf_le_sup).2, (M (p.inf q) p inf_le_left).1, (M (p.inf q) q inf_le_right).1,
      (M p (p.sup q) le_sup_left).1, (M q (p.sup q) le_sup_right).1]

theorem exists_dense (Z : Flow) : ∃ g : ℕ → Z → ℝ, (∀ n, IsProfile (g n)) ∧ ∀ f, IsProfile f → ∀ ε > 0, ∃ n, Z.dist₁ f (g n) < ε := by
  let T := {f : Z → ℝ // IsProfile f}
  let _ : TopologicalSpace T := .induced (fun f => f.2.2.toL1) inferInstance
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology T := TopologicalSpace.secondCountableTopology_induced _ _ fun f : T => f.2.2.toL1
  have : Nonempty T := ⟨⟨0, .zero⟩⟩
  obtain ⟨g, d⟩ := TopologicalSpace.exists_dense_seq T
  refine ⟨fun n => g n, fun n => (g n).2, fun f h ε hε => (d.exists_mem_open (isOpen_induced (isOpen_ball (x := h.2.toL1) (ε := ε)))
    ⟨⟨f, h⟩, show h.2.toL1 ∈ ball h.2.toL1 ε from mem_ball_self hε⟩).imp fun n => lt_of_eq_of_lt (b := dist (g n).2.2.toL1 h.2.toL1) ?_⟩
  rw [dist_eq_norm', ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl

theorem Bounds.eventually {α : Type*} {l : Filter α} [CountableInterFilter l] {Λ : α → (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ} (B : ∀ᶠ y in l, Bounds (Λ y))
    (H : ∀ ψ φ' φ, IsProfile ψ → IsProfile φ' → IsProfile φ → ∃ r, ∀ᶠ y in l, Λ y ψ φ' φ = r) :
    ∃ s ∈ l, ∀ y ∈ s, ∀ y' ∈ s, ∀ ψ φ' φ, IsProfile ψ → IsProfile φ' → IsProfile φ → Λ y' ψ φ' φ = Λ y ψ φ' φ := by
  obtain ⟨g, P, d⟩ := exists_dense Z
  choose r H using fun n : ℕ × ℕ × ℕ => H _ _ _ (P n.1) (P n.2.1) (P n.2.2)
  refine ⟨_, B.and (eventually_countable_forall.2 H), fun y ⟨B, e⟩ y' ⟨B', e'⟩ ψ φ' φ h p' p => eq_of_forall_dist_le fun ε hε => ?_⟩
  obtain ⟨η, hη, s⟩ := (eventually_lt (f := fun η => η * (∫ σ, φ' σ) + η * (∫ σ, φ σ) + ((∫ σ, φ' σ) + η) * η) (by fun_prop) (x := ε / 2) (by simpa)).exists
  obtain ⟨i, di⟩ := d _ h η hη
  obtain ⟨j, dj⟩ := d _ p' η hη
  obtain ⟨k, dk⟩ := d _ p η hη
  have near {y} (B : Bounds (Λ y)) : dist (Λ y ψ φ' φ) (Λ y (g i) (g j) (g k)) ≤ ε / 2 := by
    have := p'.integral_nonneg
    have := p.integral_nonneg
    refine (B.abs_sub_le h p' p (P i) (P j) (P k)).trans (le_trans ?_ s.le)
    gcongr
    exacts [dist₁_nonneg, by linarith [abs_le.1 (Flow.abs_integral_sub_le p'.2 (P j).2)]]
  have a := near B'
  rw [(e' (i, j, k)).trans (e (i, j, k)).symm] at a
  exact (dist_triangle_right ..).trans ((add_le_add a (near B)).trans (by simp))

namespace Rules
variable (R : Rules Λ)
include R

theorem small (h : IsProfile ψ) (p' : ∀ A, Piece A → IsProfile (A.indicator φ')) (p : ∀ A, Piece A → IsProfile (A.indicator φ))
    (c : ContinuousAt ψ σ) (c' : ContinuousAt φ' θ) (c'' : ContinuousAt φ (σ * θ)) (hε : 0 < ε) :
    ∃ r > 0, ∀ A B, Piece A → Piece B → A ⊆ ball θ r → B ⊆ ball (σ * θ) r →
      |Λ ψ (A.indicator φ') (B.indicator φ) - integrand (ell Λ) ψ φ' φ (σ, θ) * (volume.real A * volume.real B)| ≤ ε * (volume.real A * volume.real B) := by
  let G η := Z.exp σ * ell Λ (max (ψ σ - η) 0) ((Z.exp σ)⁻¹ * max (φ' θ + η) 0) (max (φ (σ * θ) + η) 0)
  let E η := err |η| * (max (φ' θ + η) 0 * max (φ (σ * θ) + η) 0)
  have cE : Continuous E := by have he := continuous_err; unfold E; fun_prop
  have cG : Continuous G := continuous_const.mul (R.isForm.comp (by fun_prop) (by fun_prop) (by fun_prop))
  have n {f : Z → ℝ} (p : ∀ A, Piece A → IsProfile (A.indicator f)) x : 0 ≤ f x := by simpa using (p _ (.ball x 1)).1 x
  rw [show integrand (ell Λ) ψ φ' φ (σ, θ) = G 0 by simp [G, integrand, h.1, n p, n p']]
  obtain ⟨η, ⟨hη, u⟩, -, l⟩ := ((eventually_lt (f := fun η => G η + E η - G 0) (by fun_prop) (x := ε) (by simpa [E])).and
    (eventually_lt (f := fun η => G 0 - G (-η) + E (-η)) (by fun_prop) (x := ε) (by simpa [E]))).exists
  obtain ⟨r₁, _, d₁⟩ := Metric.continuousAt_iff.1 c η hη
  obtain ⟨r₂, _, d₂⟩ := Metric.continuousAt_iff.1 c' η hη
  obtain ⟨r₃, _, d₃⟩ := Metric.continuousAt_iff.1 c'' η hη
  refine ⟨min (min η (r₁ / 4)) (min r₂ r₃), by positivity, fun A B hA hB sA sB => ?_⟩
  simp only [subset_def, mem_ball, lt_min_iff] at sA sB
  have sq {f : Z → ℝ} {A : Set Z} {a} (n : ∀ x, 0 ≤ f x) (d : ∀ x ∈ A, dist (f x) a < η) :
      ind A (max (a + -η) 0) ≤ A.indicator f ∧ A.indicator f ≤ ind A (max (a + η) 0) :=
    ⟨fun x => indicator_le_indicator' fun m => max_le (by linarith [(abs_lt.1 (d x m)).1]) (n x),
      fun x => indicator_le_indicator' fun m => le_max_of_le_left (by linarith [(abs_lt.1 (d x m)).2])⟩
  have a := sq (n p') fun x m => d₂ (sA x m).2.1
  have b := sq (n p) fun x m => d₃ (sB x m).2.2
  have z (x : ℝ) := le_max_right x 0
  have C t := R.compare_flat (z (ψ σ - t)) (z (φ' θ + t)) (z (φ (σ * θ) + t)) hA hB h (isClosed_closedBall (x := σ) (ε := r₁ / 2)) fun x m y m' => by
    have := Z.dist_mul_mul_le y x⁻¹ (σ * θ) θ⁻¹
    rw [mul_inv_cancel_right, dist_inv_inv] at this
    exact this.trans (by linarith [(sA x m).1.2, (sB y m').1.2])
  have D t := abs_le.1 (R.flat_ell (z (ψ σ - t)) (z (φ' θ + t)) (z (φ (σ * θ) + t)) hA hB hη (fun x m => (sA x m).1.1) fun x m => (sB x m).1.1)
  have d x (m : x ∈ closedBall σ (r₁ / 2)) := abs_lt.1 (d₁ (x := x) (lt_of_le_of_lt m (by linarith)))
  have U := (R.mono h (p' A hA) (p B hB) (hA.ind (z _)) (hB.ind (z _)) a.2 b.2).1.trans ((C η).1 fun x m => max_le (by linarith [d x m]) (h.1 x))
  have L := ((C (-η)).2 fun x m => le_max_of_le_left (by linarith [d x m])).trans (R.mono h (hA.ind (z _)) (hB.ind (z _)) (p' A hA) (p B hB) a.1 b.1).1
  have v : 0 ≤ volume.real A * volume.real B := by positivity
  have u := mul_le_mul_of_nonneg_right u.le v
  have l := mul_le_mul_of_nonneg_right l.le v
  generalize G 0 = g at *
  simp only [G, E, abs_neg, abs_of_pos hη] at u l
  exact abs_le.2 ⟨by linarith [(D (-η)).1], by linarith [(D η).2]⟩

theorem tendsto_small (h : IsProfile ψ) (c : ContinuousAt ψ σ) (θ : Z) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun r => Λ ψ (ind (ball θ r) a) (ind (ball (σ * θ) r) b) / (volume.real (ball θ r) * volume.real (ball (σ * θ) r))) (𝓝[>] 0)
      (𝓝 (Z.exp σ * ell Λ (ψ σ) ((Z.exp σ)⁻¹ * a) b)) := by
  refine nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  obtain ⟨r, hr, H⟩ := R.small (θ := θ) h (fun A h => h.ind ha) (fun A h => h.ind hb) c continuousAt_const continuousAt_const hε
  filter_upwards [Ioc_mem_nhdsGT hr] with s hs
  have v (x : Z) : 0 < volume.real (ball x s) := ENNReal.toReal_pos (measure_ball_pos _ x hs.1).ne' (Piece.ball x s).finite
  have v := mul_pos (v θ) (v (σ * θ))
  rw [mem_closedBall, Real.dist_eq, div_sub' v.ne', abs_div, abs_of_pos v, div_le_iff₀ v, mul_comm (_ * _)]
  exact H _ _ (.ball ..) (.ball ..) (ball_subset_ball hs.2) (ball_subset_ball hs.2)

theorem formula_of_continuous (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) (c : Continuous ψ) (c' : Continuous φ') (c'' : Continuous φ) :
    Λ ψ φ' φ = ∫ p, integrand (ell Λ) ψ φ' φ p := by
  let F p := integrand (ell Λ) ψ φ' φ ((sides Z).symm p)
  have hp := Z.continuous_pos
  have he := Z.continuous_exp
  have cF : Continuous F := Continuous.mul (by fun_prop) (R.isForm.comp (by fun_prop) (by simp only [← Z.exp_inv]; fun_prop) (by fun_prop))
  have i {A B} (a : Piece A) (b : Piece B) : IntegrableOn F (A ×ˢ B) :=
    (cF.continuousOn.integrableOn_compact (a.2.prod b.2).isCompact_closure).mono_set subset_closure
  have add {f g : Z → ℝ} {A B} (p : IsProfile f) (q : IsProfile g) (a : Piece A) (b : Piece B) (d : Disjoint A B) :=
    R.add h (p.indicator a.1) (p.indicator b.1) q (d.mono support_indicator_subset support_indicator_subset)
  have := eq_zero_of_density (D := fun A B => Λ ψ (A.indicator φ') (B.indicator φ) - ∫ p in A ×ˢ B, F p)
    (fun A A' B a a' b d => by
      rw [union_prod, setIntegral_union (by simp [d]) (a'.1.prod b.1) (i a b) (i a' b), indicator_union_of_disjoint d, ← Pi.add_def,
        (add p' (p.indicator b.1) a a' d).1]; ring)
    (fun A B B' a b b' d => by
      rw [prod_union, setIntegral_union (by simp [d]) (a.1.prod b'.1) (i a b) (i a b'), indicator_union_of_disjoint d, ← Pi.add_def,
        (add p (p'.indicator a.1) b b' d).2]; ring)
    (fun ε hε x => by
      obtain ⟨⟨σ, θ⟩, rfl⟩ := (sides Z).surjective x
      obtain ⟨r, _, H⟩ := R.small (σ := σ) (θ := θ) h (fun _ a => p'.indicator a.1) (fun _ a => p.indicator a.1)
        c.continuousAt c'.continuousAt c''.continuousAt (half_pos hε)
      obtain ⟨r', _, H'⟩ := Metric.continuous_iff.1 cF (sides Z (σ, θ)) _ (half_pos hε)
      refine ⟨min r r', by positivity, fun A B a b s t => ?_⟩
      simp only [subset_def, mem_ball, lt_min_iff] at s t
      have H := H A B a b (fun x m => (s x m).1) fun x m => (t x m).1
      have v : volume (A ×ˢ B) < ⊤ := (a.2.prod b.2).measure_lt_top
      have := norm_setIntegral_le_of_norm_le_const (f := fun x => F x - F (sides Z (σ, θ))) v fun x m => (H' x (max_lt (s _ m.1).2 (t _ m.2).2)).le
      rw [integral_sub (i a b) (integrableOn_const v.ne), setIntegral_const, show volume.real (A ×ˢ B) = _ from measureReal_prod_prod ..,
        show F (sides Z (σ, θ)) = integrand (ell Λ) ψ φ' φ (σ, θ) by simp [F], smul_eq_mul, Real.norm_eq_abs] at this
      rw [abs_le] at H this ⊢; constructor <;> linarith) p'.3 p.3
  simp only [indicator_eq_self.2 (subset_tsupport _), sub_eq_zero] at this
  rw [this, setIntegral_eq_integral_of_forall_compl_eq_zero fun x n => ?_, ← sides_preserving.integral_comp (sides Z).measurableEmbedding]
  · simp [F]
  obtain ⟨⟨σ, θ⟩, rfl⟩ := (sides Z).surjective x
  have a := mul_nonneg (inv_pos.2 (Z.exp_pos σ)).le (p'.1 θ)
  simp only [F, Homeomorph.symm_apply_apply]
  refine mul_eq_zero_of_right _ (((R.isForm.le (h.1 _) a (p.1 _)).trans ?_).antisymm (R.isForm.nonneg (h.1 _) a (p.1 _)))
  obtain n | n : θ ∉ tsupport φ' ∨ σ * θ ∉ tsupport φ := not_and_or.1 n
  all_goals simp [image_eq_zero_of_notMem_tsupport n]

theorem formula (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) : Λ ψ φ' φ = ∫ p, integrand (ell Λ) ψ φ' φ p := by
  have seq {f : Z → ℝ} (h : IsProfile f) : ∃ g : ℕ → Z → ℝ, (∀ n, IsProfile (g n)) ∧ (∀ n, Continuous (g n)) ∧
      Tendsto (fun n => Z.dist₁ f (g n)) atTop (𝓝 0) := by
    choose g p c _ d using fun n : ℕ => h.exists_continuous isOpen_univ (subset_univ _) (ε := 1 / (n + 1)) (by positivity)
    exact ⟨g, p, c, squeeze_zero (fun _ => dist₁_nonneg) (fun n => (d n).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  obtain ⟨ω, k, c, t⟩ := seq h
  obtain ⟨χ', q', c', t'⟩ := seq p'
  obtain ⟨χ, q, c'', t''⟩ := seq p
  have m : Tendsto (fun n => ∫ σ, χ' n σ) atTop (𝓝 (∫ σ, φ' σ)) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm ..).trans_le (Flow.abs_integral_sub_le p'.2 (q' n).2)) t')
  refine sub_eq_zero.1 (abs_nonpos_iff.1 ((ge_of_tendsto' (((t.mul_const (∫ σ, φ' σ)).const_mul 3).add
    (((t'.mul_const (∫ σ, φ σ)).add (m.mul t'')).const_mul 2)) fun n => ?_).trans (by simp)))
  have A := R.abs_sub_le h p' p (k n) (q' n) (q n)
  have B := R.isForm.abs_integral_sub_le h p' p (k n) (q' n) (q n)
  rw [R.formula_of_continuous (k n) (q' n) (q n) (c n) (c' n) (c'' n)] at A
  rw [abs_le] at *; constructor <;> linarith

theorem formula' (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) :
    Λ ψ φ' φ = ∫ σ, ∫ θ, Z.exp σ * ell Λ (ψ σ) ((Z.exp σ)⁻¹ * φ' θ) (φ (σ * θ)) :=
  (R.formula h p' p).trans (integral_prod _ (R.isForm.integrable h p' p))

end Rules
end GaussianFoundations.Boxes
end
end

-- Graphs/Boxes/ThinBoxBounds.lean
section
noncomputable section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set
variable {Z : Flow} {Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ} {ℓ : ℝ → ℝ → ℝ → ℝ} {ψ : Z → ℝ} {ω : ℝ → ℝ} {a b c c' C : ℝ}

structure IsEven (ℓ : ℝ → ℝ → ℝ → ℝ) : Prop extends IsForm ℓ where
  smul {h c a b : ℝ} : 0 < h → 0 ≤ c → 0 ≤ a → 0 ≤ b → ℓ (h * c) (h * a) (h * b) = h ^ 2 * ℓ c a b
  symm (c a b : ℝ) : ℓ c a b = ℓ c b a

namespace IsEven
variable (F : IsEven ℓ)
include F

theorem thin (T : ∀ b > 0, ℓ 1 1 b ≤ C * b * ω (C * b)) (ha : 0 < a) (l : a ≤ c) (hb : 0 ≤ b) : ℓ c a b ≤ C * a * b * ω (C * b / a) := by
  obtain rfl | p := hb.eq_or_lt
  · simpa using F.le (ha.le.trans l) ha.le hb
  have := F.smul ha zero_le_one zero_le_one (div_pos p ha).le
  rw [mul_one, mul_div_cancel₀ _ ha.ne'] at this
  grw [F.anti ha.le ha.le hb l, this, T _ (div_pos p ha), mul_div_assoc]
  apply le_of_eq; field_simp

theorem thin_lipschitz (hC : 0 < C) (T : ∀ b > 0, ℓ 1 1 b ≤ C * b * ω (C * b)) (L : ∃ C, ∀ h > 0, ω h ≤ C * h) :
    ∃ C, ∀ c a b, 0 ≤ c → 0 ≤ a → 0 ≤ b → ℓ c a b ≤ b * max (a - c) 0 + C * b ^ 2 := by
  obtain ⟨D, L⟩ := L
  refine ⟨C ^ 2 * |D|, fun c a b hc ha hb => ?_⟩
  have : ℓ c c b ≤ C ^ 2 * |D| * b ^ 2 := by
    obtain rfl | p := hc.eq_or_lt
    · exact (F.le hc hc hb).trans (by rw [zero_mul]; positivity)
    obtain rfl | q := hb.eq_or_lt
    · simpa using F.le hc hc hb
    grw [F.thin T p le_rfl hb, L _ (by positivity), ← le_abs_self D]
    apply le_of_eq; field_simp
  obtain l | l := le_total a c
  · simpa [l] using (F.mono hc ha hb l le_rfl).trans this
  · rw [max_eq_left (sub_nonneg.2 l)]; linarith [F.sub_mono hc hc hb l le_rfl]

theorem injective (hC : 0 < C) (T : ∀ b > 0, ℓ 1 1 b ≤ C * b * ω (C * b)) (t : Tendsto ω (𝓝[>] 0) (𝓝 0)) (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (e : ∀ a b, 0 ≤ a → 0 ≤ b → ℓ c a b = ℓ c' a b) : c = c' := by
  by_contra n
  wlog l : c < c' generalizing c c'
  · exact this hc' hc (fun a b ha hb => (e a b ha hb).symm) (Ne.symm n) (lt_of_le_of_ne (not_lt.1 l) (Ne.symm n))
  have p := hc.trans_lt l
  obtain ⟨h, small, hh : 0 < h⟩ := ((t.eventually_lt_const (inv_pos.2 hC)).and eventually_mem_nhdsWithin).exists
  have hb := div_pos hh hC
  have step x (hx : 0 ≤ x) : ℓ (x * (c / c')) 1 (h / C) = ℓ x 1 (h / C) := by
    obtain rfl | q := hx.eq_or_lt
    · simp
    refine mul_left_cancel₀ (pow_pos (div_pos p q) 2).ne' ?_
    rw [← F.smul (div_pos p q) (by positivity) zero_le_one hb.le, ← F.smul (div_pos p q) hx zero_le_one hb.le,
      div_mul_cancel₀ _ q.ne', show c' / x * (x * (c / c')) = c by field_simp]
    apply e <;> positivity
  have all (n : ℕ) : ℓ ((c / c') ^ n) 1 (h / C) = ℓ 1 1 (h / C) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, step _ (by positivity), ih]
  have := tendsto_nhds_unique ((((F.comp continuous_id continuous_const continuous_const).tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one p).2 l))).congr all) tendsto_const_nhds
  have T := T _ hb
  rw [← this, id, F.zero zero_le_one hb.le, mul_div_cancel₀ _ hC.ne', one_mul] at T
  exact T.not_gt (mul_lt_mul_of_pos_left small hh)

end IsEven

structure Symmetric (Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ) (q : Z → ℝ) : Prop where
  profile : IsProfile q
  symm (z : Z) {φ' φ : Z → ℝ} : IsProfile φ' → IsProfile φ → Λ (Z.shift z q) φ' φ = Λ (Z.pullback z q) φ φ'

namespace Rules
variable (R : Rules Λ) (s : Symmetric Λ ψ)
include R s

theorem exchange {σ : Z} (c : ContinuousAt ψ σ) (c' : ContinuousAt ψ σ⁻¹) {h : ℝ} (p : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ell Λ (h * Z.adj ψ σ) (h * b) (h * a) = h ^ 2 * ell Λ (ψ σ) a b := by
  obtain ⟨z, rfl⟩ : ∃ z, Z.exp (σ * z) = h := ⟨σ⁻¹ * Z.real (Real.log h), by simp [Real.exp_log p]⟩
  have ha' := mul_nonneg p.le ha
  have := tendsto_nhds_unique (R.tendsto_small (σ := σ * z) (s.1.shift z) (c.comp_of_eq (f := (· * z⁻¹)) (by fun_prop) (by simp)) 1 ha' hb)
    ((R.tendsto_small (σ := (σ * z)⁻¹) (s.1.pullback z) (continuousAt_const.mul (c'.comp_of_eq (f := (z * ·)) (by fun_prop) (by simp))) (σ * z) hb ha').congr
      fun r => by rw [s.2 z ((Piece.ball ..).ind ha') ((Piece.ball ..).ind hb), mul_comm (volume.real _), inv_mul_cancel, mul_one])
  rw [show Z.pullback z ψ (σ * z)⁻¹ = Z.exp (σ * z) * Z.adj ψ σ by have := Z.exp_pos σ; simp [Flow.pullback, Flow.adj, field]] at this
  simp only [Z.exp_inv, inv_inv, inv_mul_cancel_left₀ p.ne', Flow.shift, mul_inv_cancel_right] at this
  rw [sq, mul_assoc, this, mul_inv_cancel_left₀ p.ne']

theorem isEven (k : ContinuousAt ψ 1) (p : 0 < ψ 1) : IsEven (ell Λ) := by
  have F := R.isForm
  have E {c a b} (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) : ell Λ c a b = (c / ψ 1) ^ 2 * ell Λ (ψ 1) (b / c * ψ 1) (a / c * ψ 1) := by
    rw [← R.exchange s k (by simpa) (by positivity) (by positivity) (by positivity)]; congr 1 <;> simp [Flow.adj, field]
  refine ⟨F, fun {h c a b} q hc ha hb => ?_, ?_⟩
  · obtain rfl | hc := hc.eq_or_lt
    · rw [mul_zero, F.zero (by positivity) (by positivity), F.zero ha hb]; ring
    rw [E (by positivity) (by positivity) (by positivity), E hc ha hb]; simp only [mul_div_mul_left _ _ q.ne']; ring
  suffices ∀ c a b, 0 ≤ c → 0 ≤ a → 0 ≤ b → ell Λ c a b = ell Λ c b a from fun c a b => by rw [F.clamp, F.clamp c b]; apply this <;> simp
  intro c a b hc ha hb
  obtain rfl | q := hc.eq_or_lt
  · rw [F.zero ha hb, F.zero hb ha, mul_comm]
  rw [E q ha hb, E p (by positivity) (by positivity), E q hb ha]; simp [p.ne']

theorem adj_eq (F : IsEven (ell Λ)) (hC : 0 < C) (T : ∀ b > 0, ell Λ 1 1 b ≤ C * b * ω (C * b)) (t : Tendsto ω (𝓝[>] 0) (𝓝 0))
    {σ : Z} (c : ContinuousAt ψ σ) (c' : ContinuousAt ψ σ⁻¹) : Z.adj ψ σ = ψ σ :=
  F.injective hC T t (s.1.adj.1 σ) (s.1.1 σ) fun a b ha hb => by simpa [F.symm _ b a] using R.exchange s c c' one_pos hb ha

end Rules

theorem integral_exp_mul (e : Z.adj ψ = ψ) : ∫ σ, Z.exp σ * ψ σ = ∫ σ, ψ σ := by
  conv_rhs => rw [← e, ← integral_inv_eq_self]
  simp [Flow.adj]

end GaussianFoundations.Boxes
end
end

-- CurveSquare/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Rules
open Filter Topology MeasureTheory
variable {Z : Flow}

def mass (φ : Z → ℝ) : ℝ := ∫ σ, φ σ

def comass (φ : Z → ℝ) : ℝ := ∫ σ, Z.exp σ * φ σ

def conv (φ ψ : Z → ℝ) (z : Z) : ℝ := ∫ y, φ (z * y⁻¹) * ψ y

structure IsOpenProfile (ψ : Z → ℝ) : Prop where
  nonneg : 0 ≤ ψ
  lsc : LowerSemicontinuous ψ
  bdd : BddAbove (Set.range ψ)
  compact : HasCompactSupport ψ

structure Thin (δ : ℝ) (z : Z) (α : Z → ℝ) : Prop where
  profile : IsProfile α
  le (σ) : α σ ≤ δ
  near {σ} : α σ ≠ 0 → dist σ z ≤ δ

structure Within (φ ψ : Z → ℝ) : Prop where
  profile : IsProfile φ
  continuous : Continuous φ
  lt : ∀ σ ∈ tsupport φ, φ σ < ψ σ

def Fits (ℓ : ℝ → ℝ → ℝ → ℝ) (ψ α₁ α₂ : Z → ℝ) : Prop := ∀ σ ϑ, ℓ (ψ σ) (α₁ (σ * ϑ)) ((Z.exp σ)⁻¹ * α₂ ϑ) = 0

inductive Mixed {L : Lin} (P : Class L) : ((L.Sub Unit → L.Sub Unit) → L.Sub Unit) → Prop
  | fixed {A} : P A → Mixed P fun _ => A
  | moved {B} : P B → Mixed P fun e => e B
  | inf {Φ Ψ} : Mixed P Φ → Mixed P Ψ → Mixed P fun e => Φ e ⊓ Ψ e
  | sup {Φ Ψ} : Mixed P Φ → Mixed P Ψ → Mixed P fun e => Φ e ⊔ Ψ e

structure Square (L : Lin) [World L] (Z : Flow) where
  (Const Alg Reg : Class L)
  const_neutral : Const ≤ Neutral
  const_alg : Const ≤ Alg
  alg_reg : Alg ≤ Reg
  ample : Const.Ample
  copious_alg : Alg.IsCopyClosedClass
  copious_reg : Reg.IsCopyClosedClass
  reg_step {Y' Y : L.Sub Unit} : Reg Y' → Reg Y → IsSubbundlePair Y' Y → ∀ a, Reg (step Y' Y a)
  reg_le : (∀ Y' Y : L.Sub Unit, Alg Y' → Alg Y → IsSubbundlePair Y' Y → ∀ a, Alg (step Y' Y a)) → Reg ≤ Alg
  prices : SmoothingHypothesisPrice L
  reg_smoothing {A : L.Sub Unit} : Reg A → ∀ b w, Reg (smoothing b A w)
  tr : Z → PartialRankEmbedding Alg L
  alg_tr {ι : Type} [Finite ι] {X : L.Sub ι} (u) : Alg X → Alg (tr u X)
  tr_one {ι : Type} [Finite ι] {X : L.Sub ι} : Alg X → tr 1 X = X
  tr_tr {ι : Type} [Finite ι] {X : L.Sub ι} (u z) : Alg X → tr u (tr z X) = tr (z * u) X
  tr_const {ι : Type} [Finite ι] {X : L.Sub ι} (u) : Const X → tr u X = X
  tr_perm {ι : Type} [Finite ι] {X : L.Sub ι} (u g) : Alg X → tr u (perm g X) = perm g (tr u X)
  continuous_tr {X : L.Sub Unit} : Alg X → Continuous fun u => tr u X
  Point : Type 1
  generic : Filter Point
  [neBot : generic.NeBot]
  [countableInter : CountableInterFilter generic]
  dom : Point → Class L
  val (y) : PartialRankEmbedding (dom y) L
  eventually_dom {X : L.Sub Unit} : Alg X → ∀ᶠ y in generic, dom y X
  dom_tr {y} {X : L.Sub Unit} (u) : dom y X → dom y (tr u X)
  const_val {y} {X : L.Sub Unit} : dom y X → Const (val y X)
  val_const {X : L.Sub Unit} : Const X → ∀ᶠ y in generic, val y X = X
  on_val {X : L.Sub Unit} {S} : Alg X → On S X → ∀ᶠ y in generic, On S (val y X)
  distant {Φ} : Mixed Alg Φ → ∀ᶠ y in generic, Tendsto (fun u => rk (Φ fun X => tr u X)) (cocompact Z) (𝓝 (rk (Φ fun X => val y X)))
  Div : Type
  [monoid : AddCommMonoid Div]
  degree : Div →+ ℝ
  degree_nonneg (J) : 0 ≤ degree J
  len : Div → L.Sub Unit → L.Sub Unit → ℝ
  graph : Point → (Z → ℝ) → Div
  degree_graph (y) {φ} : IsProfile φ → degree (graph y φ) = mass φ
  graph_add (y) {φ ψ} : IsProfile φ → IsProfile ψ → graph y (φ + ψ) = graph y φ + graph y ψ
  Bump : (Z → ℝ) → Prop
  genus : ℝ
  exists_bump {δ : ℝ} : 0 < δ → ∃ ψ, Bump ψ ∧ IsProfile ψ ∧ Continuous ψ ∧ Z.adj ψ = ψ ∧ 0 < ψ 1 ∧ ∀ σ, ψ σ ≠ 0 → dist σ 1 ≤ δ
  box : ℝ → ℝ → ℝ → ℝ
  isEven : Boxes.IsEven box
  box_eq_zero {a : ℝ} : a < 1 → ∃ b > 0, box 1 a b = 0

instance fgx65_1 : FoundationFieldType (@Square.neBot) := @Square.neBot
instance fgx65_2 : FoundationFieldType (@Square.countableInter) := @Square.countableInter
instance fgx65_3 : FoundationFieldType (@Square.monoid) := @Square.monoid
variable {L : Lin} [World L]

structure Factor (C : Square L Z) where
  width : ℝ
  sites : Set Site
  T : ℝ → L.Sub Unit
  Γ : L.Sub Unit → L.Sub Unit
  van : C.Div → L.Sub Unit
  K : (Z → ℝ) → L.Sub Unit
  width_pos : 0 < width
  countable : sites.Countable
  const_T (w) : C.Const (T w)
  on_T (w) : On sites (T w)
  T_mono : Monotone T
  T_width : T width = ⊤
  const_Γ (A) : C.Const (Γ A)
  Γ_inf (A B) : Γ (A ⊓ B) = Γ A ⊓ Γ B
  Γ_const {X} : C.Const X → On sitesᶜ X → Γ X = X
  perm_Γ {g : Equiv.Perm Site} : (∀ s ∈ sites, g s = s) → ∀ A, perm g (Γ A) = Γ (perm g A)
  const_van (J) : C.Const (van J)
  on_van (J) : On sites (van J)
  rk_sections {A w} : C.Reg A → On sitesᶜ A → w ≤ width → ∀ J, width * rk (Γ A ⊓ van J ⊓ T w) = h0 ⊥ A (w - C.degree J)
  lead {B X w w'} : C.Reg B → Bdl B → On sitesᶜ B → C.Const X → On sitesᶜ X → 0 ≤ w → w ≤ w' → w' ≤ width →
    (w' - w) * exc B X - h1 ⊥ B w ≤ width * exc (Γ B ⊓ T w') (X ⊔ T w)
  excess_le_length {B X} : C.Reg B → Bdl B → On sitesᶜ B → C.Const X → On sitesᶜ X → ∀ J J',
    width * exc (Γ B ⊓ van J) (X ⊔ van (J + J')) ≤ C.len J' B X
  length_le_excess {B X} : C.Reg B → Bdl B → On sitesᶜ B → C.Const X → On sitesᶜ X → ∀ J,
    C.len J B X ≤ width * exc (Γ B) (X ⊔ van J) + h1 ⊥ B (width - C.degree J)
  alg_K (φ) : C.Alg (K φ)
  on_K (φ) : On sites (K φ)
  K_sup {φ ψ} : IsProfile φ → IsProfile ψ → K (φ ⊔ ψ) = K φ ⊓ K ψ
  tr_K {φ} : IsProfile φ → ∀ u, C.tr u (K φ) = K (Z.shift u φ)
  val_K : ∀ᶠ y in C.generic, ∀ φ, IsProfile φ → C.dom y (K φ) ∧ C.val y (K φ) = van (C.graph y φ)
  van_add_graph (J) : ∀ᶠ y in C.generic, ∀ φ, IsProfile φ → van (J + C.graph y φ) = van J ⊓ van (C.graph y φ)
  ht_bump {ψ h w} : C.Bump ψ → 0 < h → 0 ≤ w → w ≤ width → ∀ u, Bdl (K (h • Z.shift u ψ) ⊓ T w) ∧
    width * ht (K (h • Z.shift u ψ) ⊓ T w) ≤ h * Z.exp u * (w * mass ψ + C.genus * h)
  len_box {ψ α₁ α₂ B} : IsProfile ψ → IsProfile α₁ → IsProfile α₂ → Fits C.box ψ α₁ α₂ → C.Reg B → Bdl B → On sites B → B ≤ K ψ →
    ∀ᶠ y in C.generic, C.len (C.graph y α₂) B (van (C.graph y α₁)) ≤ 0
  values {A} : C.Alg A → On sitesᶜ A → ∀ ε > 0, ∃ δ > 0, ∀ α, Thin δ 1 α → exc (Γ A) (K α ⊔ A) ≤ ε * mass α
  of_values {A N} : C.Alg A → Bdl A → On sitesᶜ A → C.Const N →
    (∀ ε > 0, ∃ δ > 0, ∀ α, Thin δ 1 α → exc N (K α ⊔ A) ≤ ε * mass α) → N ≤ Γ A

variable {C : Square L Z}

structure Factor.Copy (F G : Factor C) (g : Equiv.Perm Site) : Prop where
  width : G.width = F.width
  sites : G.sites = g '' F.sites
  T (w) : G.T w = perm g (F.T w)
  Γ (A) : G.Γ (perm g A) = perm g (F.Γ A)
  van (J) : G.van J = perm g (F.van J)
  K (φ) : G.K φ = perm g (F.K φ)

namespace Square
variable (C)

class Wide : Prop where
  out {n : ℕ} : 0 < n → ∃ F : Factor C, F.width = n ∧ ∀ g, ∃ G, F.Copy G g

open Classical in
def V (ψ : Z → ℝ) (w w' : ℝ) : ℝ := if h : ∃ F : Factor C, w ≤ F.width then h.choose.width * h0 ⊥ (h.choose.K ψ ⊓ h.choose.T w) w' else 0

def defect (ψ : Z → ℝ) (a a' : ℝ) : ℝ := a * a' - C.V ψ (mass ψ + a) (comass ψ + a')

structure Fin (ψ : Z → ℝ) : Prop where
  isOpen : IsOpenProfile ψ
  bounded : ∃ c, ∀ a ≥ 0, ∀ a' ≥ 0, C.defect ψ a a' ≤ c

def E (ψ : Z → ℝ) : ℝ := sSup (Set.image2 (C.defect ψ) (.Ici 0) (.Ici 0))

class Sharp : Prop where
  out {ψ α₁ α₂} : C.Fin ψ → Continuous ψ → IsProfile α₁ → IsProfile α₂ → ∀ ε > 0, ∀ w, ∃ F : Factor C, w ≤ F.width ∧ ∃ᶠ y in C.generic,
    (∫ σ, Z.exp σ * ∫ ϑ, C.box (ψ σ) (α₁ (σ * ϑ)) ((Z.exp σ)⁻¹ * α₂ ϑ)) - ε ≤ F.width * C.len (C.graph y α₂) (F.K ψ) (F.van (C.graph y α₁))

class Subadditive : Prop where
  out {φ ψ} : C.Fin φ → C.Fin ψ → C.Fin (φ + ψ) ∧ √(C.E (φ + ψ)) ≤ √(C.E φ) + √(C.E ψ)

class Flat : Prop where
  out {ψ a} : C.Fin ψ → 0 < a → Tendsto (C.defect ψ a) atTop (𝓝 (C.E ψ))

class OneWidth : Prop where
  out {ψ a c} : IsOpenProfile ψ → 0 < a → (∀ a' ≥ 0, C.defect ψ a a' ≤ c) → C.Fin ψ

class Cancels : Prop where
  out {ψ} : C.Fin ψ → ∀ ε > 0, ∃ δ > 0, ∀ R, C.Fin R → C.E R ≤ δ → C.E ψ ≤ C.E (ψ + R) + ε

class Composes : Prop where
  out {φ ψ} : C.Fin φ → Continuous φ → C.Fin ψ → Continuous ψ → C.Fin (conv φ ψ) ∧ C.E (conv φ ψ) ≤ C.E φ * C.E ψ

end Square
end GaussianFoundations.Rules
end
end

-- CurveSquare/Profile.lean
section
noncomputable section
namespace GaussianFoundations.Rules
end GaussianFoundations.Rules
section
open GaussianFoundations GaussianFoundations.Rules
open Filter Topology MeasureTheory Set GaussianFoundations.Flow
variable {Z : Flow} {φ ψ χ α : Z → ℝ} {δ ε t : ℝ} {z : Z}

@[simp] theorem GaussianFoundations.Rules.adj_adj : Z.adj (Z.adj φ) = φ := by ext σ; simp [adj, (Z.exp_pos σ).ne']
@[simp] theorem GaussianFoundations.Rules.adj_zero : Z.adj 0 = 0 := by ext; simp [adj]
theorem GaussianFoundations.Rules.adj_add : Z.adj (φ + ψ) = Z.adj φ + Z.adj ψ := by ext; simp [adj, mul_add]
theorem GaussianFoundations.Rules.adj_smul : Z.adj (t • φ) = t • Z.adj φ := by ext; simp [adj, mul_left_comm]
theorem GaussianFoundations.Rules.adj_sup : Z.adj (φ ⊔ ψ) = Z.adj φ ⊔ Z.adj ψ := funext fun σ => mul_max_of_nonneg _ _ (inv_pos.2 (Z.exp_pos σ)).le
theorem GaussianFoundations.Rules.adj_shift (u : Z) : Z.adj (Z.shift u φ) = Z.pullback u (Z.adj φ) := by
  ext; simp only [adj, shift, pullback, exp_mul, mul_inv_rev]; have := Z.exp_pos u; field_simp
theorem GaussianFoundations.Rules.adj_mono (h : φ ≤ ψ) : Z.adj φ ≤ Z.adj ψ := fun σ => mul_le_mul_of_nonneg_left (h _) (inv_pos.2 (Z.exp_pos σ)).le

@[simp] theorem GaussianFoundations.Rules.mass_zero : mass (0 : Z → ℝ) = 0 := by simp [mass]
@[simp] theorem GaussianFoundations.Rules.comass_zero : comass (0 : Z → ℝ) = 0 := by simp [comass]
@[simp] theorem GaussianFoundations.Rules.mass_smul : mass (t • φ) = t * mass φ := integral_const_mul ..
@[simp] theorem GaussianFoundations.Rules.mass_shift (u : Z) : mass (Z.shift u φ) = mass φ := integral_shift u
@[simp] theorem GaussianFoundations.Rules.mass_pullback (u : Z) : mass (Z.pullback u φ) = Z.exp u * mass φ := integral_pullback u
@[simp] theorem GaussianFoundations.Rules.mass_adj : mass (Z.adj φ) = comass φ := by rw [mass, ← integral_inv_eq_self]; simp [adj, comass]
@[simp] theorem GaussianFoundations.Rules.comass_adj : comass (Z.adj φ) = mass φ := by rw [← mass_adj, adj_adj]
@[simp] theorem GaussianFoundations.Rules.comass_smul : comass (t • φ) = t * comass φ := by rw [← mass_adj, adj_smul, mass_smul, mass_adj]
@[simp] theorem GaussianFoundations.Rules.comass_shift (u : Z) : comass (Z.shift u φ) = Z.exp u * comass φ := by rw [← mass_adj, adj_shift, mass_pullback, mass_adj]
theorem GaussianFoundations.Rules.mass_add (h : IsProfile φ) (h' : IsProfile ψ) : mass (φ + ψ) = mass φ + mass ψ := integral_add h.2 h'.2
theorem GaussianFoundations.Rules.mass_sub (h : IsProfile φ) (h' : IsProfile ψ) : mass (φ - ψ) = mass φ - mass ψ := integral_sub h.2 h'.2
theorem GaussianFoundations.Rules.comass_add (h : IsProfile φ) (h' : IsProfile ψ) : comass (φ + ψ) = comass φ + comass ψ := by simpa [← adj_add] using mass_add h.adj h'.adj
theorem GaussianFoundations.Rules.mass_nonneg (h : IsProfile φ) : 0 ≤ mass φ := h.integral_nonneg
theorem GaussianFoundations.Rules.comass_nonneg (h : IsProfile φ) : 0 ≤ comass φ := mass_adj ▸ mass_nonneg h.adj
theorem GaussianFoundations.Rules.mass_mono (h : IsProfile φ) (h' : IsProfile ψ) (l : φ ≤ ψ) : mass φ ≤ mass ψ := integral_mono h.2 h'.2 l
theorem GaussianFoundations.Rules.comass_mono (h : IsProfile φ) (h' : IsProfile ψ) (l : φ ≤ ψ) : comass φ ≤ comass ψ := by simpa using mass_mono h.adj h'.adj (adj_mono l)

theorem GaussianFoundations.Rules.mass_sup_add_inf (h : IsProfile φ) (h' : IsProfile ψ) : mass (φ ⊔ ψ) + mass (φ ⊓ ψ) = mass φ + mass ψ := by
  rw [← mass_add h h', ← mass_add (h.sup h') (h.inf h'), add_comm, inf_add_sup]

theorem GaussianFoundations.Rules.comass_sup_add_inf (h : IsProfile φ) (h' : IsProfile ψ) : comass (φ ⊔ ψ) + comass (φ ⊓ ψ) = comass φ + comass ψ := by
  rw [← comass_add h h', ← comass_add (h.sup h') (h.inf h'), add_comm, inf_add_sup]

theorem GaussianFoundations.Rules.mass_pos (h : IsProfile φ) (c : Continuous φ) (p : 0 < φ z) : 0 < mass φ := c.integral_pos_of_hasCompactSupport_nonneg_nonzero h.3 h.1 p.ne'

namespace GaussianFoundations.Rules.IsOpenProfile
end GaussianFoundations.Rules.IsOpenProfile
section
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Rules.IsOpenProfile

theorem GaussianFoundations.Rules.IsOpenProfile.profile (h : IsOpenProfile ψ) : IsProfile ψ := by
  obtain ⟨c, hc⟩ := h.bdd
  refine ⟨h.1, (integrableOn_iff_integrable_of_support_subset (subset_tsupport ψ)).1 ?_, h.4⟩
  exact Measure.integrableOn_of_bounded h.4.measure_lt_top.ne h.2.measurable.aestronglyMeasurable
    (.of_forall fun σ => (abs_of_nonneg (h.1 σ)).trans_le (hc ⟨σ, rfl⟩))

theorem GaussianFoundations.Rules.IsOpenProfile.of_continuous (h : IsProfile ψ) (c : Continuous ψ) : IsOpenProfile ψ := ⟨h.1, c.lowerSemicontinuous, c.bddAbove_range_of_hasCompactSupport h.3, h.3⟩
theorem GaussianFoundations.Rules.IsOpenProfile.zero : IsOpenProfile (0 : Z → ℝ) := of_continuous .zero continuous_const

private theorem GaussianFoundations.Rules.IsOpenProfile.of (p : IsProfile ψ) (l : LowerSemicontinuous ψ) (b : BddAbove (range ψ)) : IsOpenProfile ψ := ⟨p.1, l, b, p.3⟩

theorem GaussianFoundations.Rules.IsOpenProfile.add (h : IsOpenProfile φ) (h' : IsOpenProfile ψ) : IsOpenProfile (φ + ψ) := of (h.profile.add h'.profile) (h.2.add h'.2) (h.3.range_add h'.3)
theorem GaussianFoundations.Rules.IsOpenProfile.sup (h : IsOpenProfile φ) (h' : IsOpenProfile ψ) : IsOpenProfile (φ ⊔ ψ) := of (h.profile.sup h'.profile) (h.2.sup h'.2) (bbdAbove_range_sup h.3 h'.3)
theorem GaussianFoundations.Rules.IsOpenProfile.inf (h : IsOpenProfile φ) (h' : IsOpenProfile ψ) : IsOpenProfile (φ ⊓ ψ) :=
  of (h.profile.inf h'.profile) (h.2.inf h'.2) (h.3.range_mono _ fun _ => inf_le_left)

theorem GaussianFoundations.Rules.IsOpenProfile.comp (h : IsOpenProfile ψ) (e : Z ≃ₜ Z) : IsOpenProfile (ψ ∘ e) :=
  ⟨fun σ => h.1 (e σ), h.2.comp e.continuous, h.3.mono (range_comp_subset_range ..), h.4.comp_homeomorph e⟩

theorem GaussianFoundations.Rules.IsOpenProfile.mul (h : IsOpenProfile ψ) {f : Z → ℝ} (c : Continuous f) (p : ∀ σ, 0 < f σ) : IsOpenProfile fun σ => f σ * ψ σ := by
  refine ⟨fun σ => mul_nonneg (p σ).le (h.1 σ), fun σ y (l : y < _) => ?_, ?_, h.4.mul_left⟩
  · obtain ⟨m, l, l'⟩ := exists_between ((div_lt_iff₀' (p σ)).2 l)
    filter_upwards [h.2 σ m l', ((c.tendsto σ).mul_const m).eventually_const_lt ((div_lt_iff₀' (p σ)).1 l)] with τ a b
    exact b.trans (mul_lt_mul_of_pos_left a (p τ))
  · obtain ⟨a, ha⟩ := h.4.bddAbove_image c.continuousOn
    obtain ⟨b, hb⟩ := h.3
    refine ⟨max 0 (a * b), forall_mem_range.2 fun σ => ?_⟩
    by_cases z : ψ σ = 0
    · simp [z]
    have := ha ⟨σ, subset_tsupport _ z, rfl⟩
    exact le_max_of_le_right (mul_le_mul this (hb ⟨σ, rfl⟩) (h.1 σ) ((p σ).le.trans this))

theorem GaussianFoundations.Rules.IsOpenProfile.smul (h : IsOpenProfile ψ) (p : 0 ≤ t) : IsOpenProfile (t • ψ) :=
  p.eq_or_lt.elim (fun e => by simpa [← e] using zero) fun p => h.mul continuous_const fun _ => p

theorem GaussianFoundations.Rules.IsOpenProfile.shift (h : IsOpenProfile ψ) (u : Z) : IsOpenProfile (Z.shift u ψ) := h.comp (.mulRight u⁻¹)
theorem GaussianFoundations.Rules.IsOpenProfile.adj (h : IsOpenProfile ψ) : IsOpenProfile (Z.adj ψ) :=
  (h.comp (.inv Z)).mul (Z.continuous_exp.inv₀ fun σ => (Z.exp_pos σ).ne') fun σ => inv_pos.2 (Z.exp_pos σ)

theorem GaussianFoundations.Rules.IsOpenProfile.exists_seq (h : IsOpenProfile ψ) : ∃ f : ℕ → Z → ℝ, Monotone f ∧ (∀ n, Within (f n) ψ) ∧ ∀ σ, Tendsto (f · σ) atTop (𝓝 (ψ σ)) := by
  let g (n : ℕ) σ := ⨅ τ, ψ τ + n * dist τ σ
  have le n σ τ : g n σ ≤ ψ τ + n * dist τ σ := ciInf_le ⟨0, forall_mem_range.2 fun τ => add_nonneg (h.1 τ) (by positivity)⟩ τ
  have le' n σ : g n σ - 1 / (n + 1) < ψ σ := (sub_lt_self _ (by positivity)).trans_le (by simpa using le n σ σ)
  have c n : Continuous (g n) := (LipschitzWith.of_le_add_mul' n fun σ σ' => sub_le_iff_le_add.1 <| le_ciInf fun τ => by
    nlinarith [le n σ τ, dist_triangle_right τ σ σ', n.cast_nonneg (α := ℝ)]).continuous
  refine ⟨fun n σ => max (g n σ - 1 / (n + 1)) 0, fun m n l σ => ?_, fun n => ⟨?_, by fun_prop, fun σ m => ?_⟩, fun σ => ?_⟩
  · dsimp only; gcongr; exact le_ciInf fun τ => (le m σ τ).trans (by gcongr)
  · exact .of_continuous (by fun_prop) (h.4.mono fun σ => mt fun z => max_eq_right (z ▸ (le' n σ).le)) fun _ => le_max_right ..
  · refine max_lt (le' n σ) (lt_of_le_of_lt ?_ (le' n σ))
    exact closure_minimal (t := {σ | 0 ≤ g n σ - 1 / (n + 1)}) (fun σ z => le_of_not_ge (mt max_eq_right z)) (isClosed_le (by fun_prop) (by fun_prop)) m
  · suffices Tendsto (g · σ) atTop (𝓝 (ψ σ)) by
      simpa [show 0 ≤ ψ σ from h.1 σ] using (this.sub tendsto_one_div_add_atTop_nhds_zero_nat).max (tendsto_const_nhds (x := 0))
    refine tendsto_order.2 ⟨fun a l => ?_, fun a l => .of_forall fun n => (le n σ σ).trans_lt (by simpa)⟩
    obtain ⟨m, l, l'⟩ := exists_between l
    obtain ⟨r, p, hr⟩ := Metric.eventually_nhds_iff.1 (h.2 σ m l')
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop m] with n hn
    refine l.trans_le (le_ciInf fun τ => ?_)
    obtain d | d := lt_or_ge (dist τ σ) r
    · exact le_add_of_le_of_nonneg (hr d).le (by positivity)
    · exact le_add_of_nonneg_of_le (h.1 τ) (hn.trans (by gcongr))

end

namespace GaussianFoundations.Rules.Within
end GaussianFoundations.Rules.Within
section
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Rules.Within

theorem GaussianFoundations.Rules.Within.isOpen (h : Within φ ψ) : IsOpenProfile φ := .of_continuous h.1 h.2

theorem GaussianFoundations.Rules.Within.le (h : Within φ ψ) (p : IsOpenProfile ψ) : φ ≤ ψ := fun σ => by
  by_cases z : φ σ = 0
  exacts [z ▸ p.1 σ, (h.3 σ (subset_tsupport _ z)).le]

theorem GaussianFoundations.Rules.Within.zero : Within 0 ψ := ⟨.zero, continuous_const, by simp⟩
theorem GaussianFoundations.Rules.Within.mono (h : Within φ ψ) (l : ψ ≤ χ) : Within φ χ := ⟨h.1, h.2, fun σ m => (h.3 σ m).trans_le (l σ)⟩

theorem GaussianFoundations.Rules.Within.sup (h : Within φ ψ) (h' : Within χ ψ) : Within (φ ⊔ χ) ψ := by
  have k {φ χ σ} (h : Within φ ψ) (h' : Within χ ψ) (m : σ ∈ tsupport φ) : χ σ < ψ σ := by
    by_cases z : χ σ = 0
    exacts [z ▸ (h.1.1 σ).trans_lt (h.3 σ m), h'.3 σ (subset_tsupport _ z)]
  refine ⟨h.1.sup h'.1, h.2.sup h'.2, fun σ m => ?_⟩
  obtain m | m := closure_union (X := Z) ▸ closure_mono (Function.support_sup φ χ) m
  exacts [max_lt (k h h m) (k h h' m), max_lt (k h' h m) (k h' h' m)]

theorem GaussianFoundations.Rules.Within.shift (h : Within φ ψ) (u : Z) : Within (Z.shift u φ) (Z.shift u ψ) :=
  ⟨h.1.shift u, h.2.comp (by fun_prop), fun _ m => h.3 _ (tsupport_comp_subset_preimage φ (continuous_mul_const u⁻¹) m)⟩

theorem GaussianFoundations.Rules.continuous_adj (c : Continuous φ) : Continuous (Z.adj φ) :=
  (Z.continuous_exp.inv₀ fun σ => (Z.exp_pos σ).ne').mul (c.comp continuous_inv)

theorem GaussianFoundations.Rules.Within.adj (h : Within φ ψ) : Within (Z.adj φ) (Z.adj ψ) :=
  ⟨h.1.adj, continuous_adj h.2, fun σ m => mul_lt_mul_of_pos_left
    (h.3 _ (tsupport_comp_subset_preimage φ continuous_inv (tsupport_mul_subset_right m))) (inv_pos.2 (Z.exp_pos σ))⟩

end

theorem GaussianFoundations.Rules.IsOpenProfile.exists_within (h : IsOpenProfile ψ) (hε : 0 < ε) : ∃ φ, Within φ ψ ∧ mass ψ - ε < mass φ ∧ comass ψ - ε < comass φ := by
  obtain ⟨f, m, w, t⟩ := h.exists_seq
  have t₁ := integral_tendsto_of_tendsto_of_monotone (fun n => (w n).1.2) h.profile.2 (.of_forall fun σ _ _ l => m l σ) (.of_forall t)
  have t₂ := integral_tendsto_of_tendsto_of_monotone (fun n => (w n).1.adj.2) h.profile.adj.2 (.of_forall fun σ _ _ l => adj_mono (m l) σ)
    (.of_forall fun σ => (t _).const_mul _)
  obtain ⟨n, hn⟩ := ((t₁.eventually_const_lt (sub_lt_self _ hε)).and (t₂.eventually_const_lt (sub_lt_self _ hε))).exists
  exact ⟨f n, w n, by simp only [← mass_adj]; exact hn⟩

namespace GaussianFoundations.Rules.Thin
end GaussianFoundations.Rules.Thin
section
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Rules.Thin

theorem GaussianFoundations.Rules.Thin.mono (h : Thin δ z α) (l : δ ≤ ε) : Thin ε z α := ⟨h.1, fun σ => (h.2 σ).trans l, fun n => (h.3 n).trans l⟩

theorem GaussianFoundations.Rules.Thin.shift (h : Thin δ z α) (u : Z) : Thin δ (z * u) (Z.shift u α) :=
  ⟨h.1.shift u, fun _ => h.2 _, fun n => by rw [← dist_mul_right _ _ u⁻¹, mul_inv_cancel_right]; exact h.3 n⟩

theorem GaussianFoundations.Rules.Thin.of_le (h : Thin δ z α) (p : IsProfile φ) (l : φ ≤ α) : Thin δ z φ :=
  ⟨p, fun σ => (l σ).trans (h.2 σ), fun {σ} n => h.3 fun z => n ((z ▸ l σ).antisymm (p.1 σ))⟩

theorem GaussianFoundations.Rules.Thin.mass_le (Z : Flow) (hε : 0 < ε) : ∃ δ > 0, ∀ (z : Z) α, Thin δ z α → mass α ≤ ε := by
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt hε (volume.real (Metric.closedBall (1 : Z) 1))
  refine ⟨min δ 1, by positivity, fun z α h => ?_⟩
  replace h := mul_inv_cancel z ▸ h.shift z⁻¹
  rw [← mass_shift z⁻¹]
  refine (mass_mono h.1 (.const (S := Metric.closedBall 1 1) measurableSet_closedBall Metric.isBounded_closedBall p.le) fun σ => ?_).trans ?_
  · exact le_indicator_apply (fun _ => (h.2 σ).trans (min_le_left ..)) fun n => (not_not.1 fun z => n ((h.3 z).trans (min_le_right ..))).le
  · rw [mass, integral_indicator_const _ measurableSet_closedBall]; exact l.le

end

namespace GaussianFoundations.Rules.Square
end GaussianFoundations.Rules.Square
section
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Rules.Square
variable {L : Lin} [World L] (C : Square L Z)

theorem GaussianFoundations.Rules.Square.box_le {c a b c' a' b' : ℝ} (hc : c' ≤ c) (ha : a ≤ a') (hb : b ≤ b') (z : C.box c' a' b' = 0) : C.box c a b = 0 := by
  have F := C.isEven
  rw [F.clamp] at z ⊢
  refine le_antisymm (le_trans (le_trans ?_ (F.mono ?_ ?_ ?_ (max_le_max_right 0 ha) (max_le_max_right 0 hb))) z.le) (F.nonneg ?_ ?_ ?_)
  · refine F.anti ?_ ?_ ?_ (max_le_max_right 0 hc) <;> simp
  all_goals simp

@[simp] theorem GaussianFoundations.Rules.Square.box_zero_right (c a : ℝ) : C.box c a 0 = 0 := by
  rw [C.isEven.clamp]; exact C.box_le (le_max_right ..) le_rfl le_rfl (by rw [C.isEven.zero] <;> simp)

@[simp] theorem GaussianFoundations.Rules.Square.box_zero_left (c b : ℝ) : C.box c 0 b = 0 := by rw [C.isEven.symm, box_zero_right]

theorem GaussianFoundations.Rules.Square.exists_fits (w : Within χ ψ) (h : IsOpenProfile ψ) :
    ∃ δ > 0, ∀ t z α, Thin δ z α → Fits C.box (Z.shift t ψ) α (Z.shift z (Z.adj (Z.shift t χ))) := by
  have : ∀ᶠ p : Z × ℝ in 𝓝 (1, 0), ∀ τ ∈ tsupport χ, C.box (ψ (p.1 * τ)) p.2 (Z.exp p.1⁻¹ * χ τ) = 0 := by
    refine w.1.3.eventually_forall_of_forall_eventually fun τ m => ?_
    obtain ⟨c, l, hc⟩ := exists_between (w.3 τ m)
    have p := (w.1.1 τ).trans_lt l
    obtain ⟨a, ha, l⟩ := exists_between ((div_lt_one p).2 l)
    obtain ⟨b, hb, z⟩ := C.box_eq_zero l
    have t₁ : Tendsto (fun p : (Z × ℝ) × Z => p.1.1 * p.2) (𝓝 ((1, 0), τ)) (𝓝 τ) := Continuous.tendsto' (by fun_prop) _ _ (one_mul τ)
    have t₂ : Tendsto (fun p : (Z × ℝ) × Z => p.1.2) (𝓝 ((1, 0), τ)) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ rfl
    have t₃ : Tendsto (fun p : (Z × ℝ) × Z => Z.exp p.1.1⁻¹ * χ p.2) (𝓝 ((1, 0), τ)) (𝓝 (χ τ)) :=
      Continuous.tendsto' (by have := w.2; (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop)) _ _ (by simp)
    filter_upwards [t₁.eventually (h.2 τ c hc), t₂.eventually_le_const (mul_pos p hb), t₃.eventually_le_const ((div_lt_iff₀' p).1 ha)] with q h₁ h₂ h₃
    exact C.box_le h₁.le h₂ h₃ (by simpa [z, C.isEven.symm _ (c * b)] using C.isEven.smul p zero_le_one ((div_nonneg (w.1.1 τ) p.le).trans ha.le) hb.le)
  obtain ⟨δ, p, k⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 this
  refine ⟨δ, p, fun t z α thin σ ϑ => ?_⟩
  by_cases a : α (σ * ϑ) = 0
  · simp [a]
  by_cases b : χ (z * ϑ⁻¹ * t⁻¹) = 0
  · simp [shift, adj, b]
  convert k (x := (σ * ϑ * z⁻¹, α (σ * ϑ))) (Metric.mem_closedBall.2 (Prod.dist_eq.trans_le (max_le ?_ ?_))) _ (subset_tsupport _ b) using 2
  · simp [shift, mul_assoc]
  · simp [shift, adj]; ring
  · rw [← dist_mul_right _ _ z]; simpa using thin.3 a
  · simpa [abs_of_nonneg (thin.1.1 _)] using thin.2 _

inductive GaussianFoundations.Rules.Square.Elementary : (Z → ℝ) → Prop
  | zero : Elementary 0
  | bump {ψ : Z → ℝ} {h : ℝ} (u) : C.Bump ψ → IsProfile ψ → Continuous ψ → Z.adj ψ = ψ → 0 < h → Elementary (h • Z.shift u ψ)
  | sup {φ ψ : Z → ℝ} : Elementary φ → Elementary ψ → Elementary (φ ⊔ ψ)

theorem GaussianFoundations.Rules.Square.Elementary.isOpen {C : Square L Z} (h : C.Elementary ψ) : IsOpenProfile ψ := by
  induction h with
  | zero => exact .zero
  | bump u _ p c _ h => exact ((IsOpenProfile.of_continuous p c).shift u).smul h.le
  | sup _ _ h h' => exact h.sup h'

theorem GaussianFoundations.Rules.Square.exists_elementary (w : Within φ ψ) (h : IsOpenProfile ψ) : ∃ χ, C.Elementary χ ∧ Within φ χ ∧ Within χ ψ := by
  suffices ∃ χ, C.Elementary χ ∧ Within χ ψ ∧ ∀ σ ∈ tsupport φ, φ σ < χ σ from this.imp fun _ k => ⟨k.1, ⟨w.1, w.2, k.2.2⟩, k.2.1⟩
  refine w.1.3.induction_on (p := fun s => ∃ χ, C.Elementary χ ∧ Within χ ψ ∧ ∀ σ ∈ s, φ σ < χ σ) ⟨0, .zero, .zero, by simp⟩
    (fun _ _ l ⟨χ, e, w, k⟩ => ⟨χ, e, w, fun σ m => k σ (l m)⟩) (fun _ _ ⟨_, e, w, k⟩ ⟨_, e', w', k'⟩ =>
      ⟨_, e.sup e', w.sup w', fun σ m => lt_max_iff.2 (m.imp (k σ) (k' σ))⟩) fun σ m => ?_
  obtain ⟨c, l, hc⟩ := exists_between (w.3 σ m)
  obtain ⟨δ, p, k⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (h.2 σ c hc)
  obtain ⟨b, bump, pr, co, sym, one, near⟩ := C.exists_bump (half_pos p)
  obtain ⟨x, hx⟩ := co.exists_forall_ge_of_hasCompactSupport pr.3
  have px := one.trans_le (hx 1)
  have pc := div_pos ((w.1.1 σ).trans_lt l) px
  have co' : Continuous ((c / b x) • Z.shift (x⁻¹ * σ) b) := by unfold shift; fun_prop
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ((isOpen_lt w.2 co').mem_nhds (by simpa [shift, px.ne'])), _, .bump _ bump pr co sym pc,
    ⟨(pr.shift _).smul pc.le, co', fun τ m => lt_of_le_of_lt ?_ (k (closure_minimal (fun τ n => ?_) Metric.isClosed_closedBall m))⟩, fun _ => id⟩
  · exact (mul_le_mul_of_nonneg_left (hx _) pc.le).trans_eq (div_mul_cancel₀ _ px.ne')
  · have := dist_triangle_right (τ * (x⁻¹ * σ)⁻¹) x 1
    rw [← dist_mul_right _ x (x⁻¹ * σ), inv_mul_cancel_right, mul_inv_cancel_left] at this
    rw [Metric.mem_closedBall]; linarith [near _ (right_ne_zero_of_mul n), near _ px.ne']

end
end
end
end

-- Graphs/Boxes/LevelLimits.lean
section
noncomputable section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set Metric
open scoped ENNReal
variable {Z : Flow} {Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ}

theorem fatou {α : Type*} {l : Filter α} [l.NeBot] [l.IsCountablyGenerated] {S : Set ℝ} {P : α → Set ℝ} {c : ℝ≥0∞}
    (b : ∀ᶠ n in l, volume (P n) ≤ c) (h : ∀ᵐ t, t ∈ S → ∀ᶠ n in l, t ∈ P n) : volume S ≤ c := by
  obtain ⟨U, hU⟩ := l.exists_antitone_basis
  refine (measure_mono_ae (t := ⋃ i, {t | ∀ n ∈ U i, t ∈ P n}) (h.mono fun t h m => mem_iUnion.2 (hU.mem_iff.1 (h m)))).trans ?_
  rw [Monotone.measure_iUnion (s := fun i => {t | ∀ n ∈ U i, t ∈ P n}) fun i j l t h n m => h n (hU.2 l m)]
  refine iSup_le fun i => ?_
  obtain ⟨n, l, m⟩ := (b.and (hU.mem i)).exists
  exact le_trans (measure_mono fun t h => h n m) l

theorem markov {m : ℕ} {e : ℕ → ℝ} {ε κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) (e0 : ∀ k < m, 0 ≤ e (k + 1)) (s : ∑ k ∈ .range m, e (k + 1) ≤ m * ε) :
    volume {t ∈ Ico (0 : ℝ) 1 | κ ≤ e ⌈(1 - t) * m⌉₊} ≤ .ofReal (ε / κ) := by
  have p : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let B := {k ∈ Finset.range m | κ ≤ e (k + 1)}
  refine (measure_mono (t := ⋃ k ∈ B, Icc (1 - (k + 1) / m : ℝ) (1 - k / m)) fun t h => ?_).trans ((measure_biUnion_finset_le ..).trans ?_)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (mul_pos (sub_pos.2 h.1.2) p))
    have l : k + 1 ≤ m := hk ▸ Nat.ceil_le.2 (by nlinarith [h.1.1])
    have := (Nat.ceil_eq_iff k.add_one_ne_zero).1 hk
    rw [← div_lt_iff₀ p, ← le_div_iff₀ p] at this
    push_cast at this
    exact mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 l, hk ▸ h.2⟩, by constructor <;> linarith⟩
  have := (B.card_nsmul_le_sum _ κ fun k h => (Finset.mem_filter.1 h).2).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun k h _ => e0 k (Finset.mem_range.1 h)).trans s)
  simp only [Real.volume_Icc, sub_sub_sub_cancel_left, ← sub_div, add_sub_cancel_left, Finset.sum_const, ← ENNReal.ofReal_nsmul]
  rw [nsmul_eq_mul] at *
  exact ENNReal.ofReal_le_ofReal (by rw [mul_one_div, div_le_div_iff₀ p hκ]; linarith)

theorem Rules.thin_of_levels (R : Rules Λ) (F : IsEven (ell Λ)) {q : ℝ → Z → ℝ} {ω : ℝ → ℝ} {t₂ t₃ c H : ℝ} (lt : t₂ < t₃) (hc : 0 < c) (hH : 0 < H)
    (ω0 : ∀ b > 0, 0 ≤ ω b) (mono : MonotoneOn ω (Ioi 0))
    (hq : ∀ᵐ t, t ∈ Ioo t₂ t₃ → IsProfile (q t) ∧ ContinuousAt (q t) 1 ∧ c ≤ q t 1 ∧ q t 1 ≤ H)
    (mean : ∀ b > 0, ∀ o > ω b, ∀ᶠ r in 𝓝[>] 0, ∀ κ > 0,
      volume {t ∈ Ioo t₂ t₃ | ∃ a ∈ Icc 0 H, ind (ball 1 r) a ≤ q t ∧ κ < Λ (q t) (ind (ball 1 r) a) (ind (ball 1 r) b)} ≤
        .ofReal (volume.real (ball (1 : Z) r) * H * (volume.real (ball (1 : Z) r) * b * o) / κ)) :
    ∃ C > 0, ∀ b > 0, ell Λ 1 1 b ≤ C * b * ω (C * b) := by
  have d := sub_pos.2 lt
  have key b (hb : 0 < b) o (ho : ω (H * b) < o) : c ^ 2 * ell Λ 1 1 b ≤ H * (H * b) * o / (t₃ - t₂) := by
    have hb' := mul_pos hH hb
    have o0 := (ω0 _ hb').trans_lt ho
    by_contra! n
    obtain ⟨κ, l, u⟩ := exists_between n
    have hκ : 0 < κ := lt_trans (by positivity) l
    have v : ∀ᶠ r in 𝓝[>] 0, 0 < volume.real (ball (1 : Z) r) :=
      eventually_nhdsWithin_of_forall fun r h => ENNReal.toReal_pos (measure_ball_pos _ _ h).ne' (Piece.ball ..).finite
    have := fatou (l := 𝓝[>] 0) (S := Ioo t₂ t₃) (c := .ofReal (H * (H * b) * o / κ))
      (P := fun r => {t ∈ Ioo t₂ t₃ | ∃ a ∈ Icc 0 H, ind (ball 1 r) a ≤ q t ∧
        κ * (volume.real (ball (1 : Z) r) * volume.real (ball (1 : Z) r)) < Λ (q t) (ind (ball 1 r) a) (ind (ball 1 r) (H * b))})
      (((mean _ hb' o ho).and v).mono fun r ⟨h, v⟩ => (h _ (by positivity)).trans_eq (by congr 1; field_simp)) (hq.mono fun t h m => by
        obtain ⟨P, k, lo, hi⟩ := h m
        have p := hc.trans_le lo
        have : κ < ell Λ (q t 1) (q t 1) (H * b) := by
          have E := F.smul p zero_le_one zero_le_one hb.le
          have := F.nonneg zero_le_one zero_le_one hb.le
          rw [mul_one] at E
          refine u.trans_le (le_trans ?_ (F.mono (b := q t 1 * b) p.le p.le (by positivity) le_rfl (by gcongr)))
          rw [E]; gcongr
        obtain ⟨a, big, ha⟩ := (((((F.comp continuous_const continuous_id continuous_const).tendsto (q t 1)).eventually_const_lt this).filter_mono
          nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT p)).exists
        filter_upwards [v, (R.tendsto_small P k 1 ha.1.le hb'.le).eventually_const_lt (u := κ) (by simpa using big),
          (eventually_ball_subset (k.eventually_const_lt ha.2)).filter_mono nhdsWithin_le_nhds] with r v l s
        rw [mul_one, lt_div_iff₀ (mul_pos v v)] at l
        exact ⟨m, a, ⟨ha.1.le, ha.2.le.trans hi⟩, indicator_le' (fun σ m => le_of_lt (s m)) fun σ _ => P.1 σ, l⟩)
    rw [Real.volume_Ioo, ENNReal.ofReal_le_ofReal_iff (by positivity), le_div_comm₀ d hκ] at this
    exact this.not_gt l
  refine ⟨max H (H ^ 2 / (c ^ 2 * (t₃ - t₂))), by positivity, fun b hb => ?_⟩
  have := ω0 _ (mul_pos hH hb)
  calc _ ≤ H * (H * b) * ω (H * b) / (t₃ - t₂) / c ^ 2 := (le_div_iff₀' (by positivity)).2 <|
        ge_of_tendsto (x := 𝓝[>] ω (H * b)) (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _).div_const _) (eventually_nhdsWithin_of_forall (key b hb))
    _ = H ^ 2 / (c ^ 2 * (t₃ - t₂)) * b * ω (H * b) := by field_simp
    _ ≤ _ := by gcongr; exacts [le_max_right .., mono (mul_pos hH hb) (mem_Ioi.2 (by positivity)) (mul_le_mul_of_nonneg_right (le_max_left ..) hb.le)]

end GaussianFoundations.Boxes
end
end

-- Graphs/Boxes/Castelnuovo.lean
section
noncomputable section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set
open scoped Pointwise
variable {Z : Flow} {Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ} {ψ : Z → ℝ} {ω : ℝ → ℝ} {m H C : ℝ}

theorem Rules.castelnuovo (R : Rules Λ) (F : IsEven (ell Λ)) (hC : 0 < C) (T : ∀ b > 0, ell Λ 1 1 b ≤ C * b * ω (C * b))
    (t : Tendsto ω (𝓝[>] 0) (𝓝 0)) (h : IsProfile ψ) (hm : 0 ≤ m)
    (l : ∀ φ' φ, IsProfile φ' → IsProfile φ → ∫ σ, φ σ = m → (∫ σ, φ' σ) * m - Λ ψ φ' φ ≤ H) : m * ∫ σ, Z.exp σ * ψ σ ≤ H := by
  let c (n : ℝ) σ := min ((Z.exp σ)⁻¹ * n) (ψ σ)
  let G (n : ℝ) σ := Z.exp σ * (c n σ - n * ell Λ (ψ σ) (c n σ) n⁻¹)
  have e := Z.exp_pos
  have c0 {n} (p : 0 < n) σ : 0 ≤ c n σ := le_min (by have := e σ; positivity) (h.1 σ)
  have M n : AEStronglyMeasurable (G n) := by
    have : AEStronglyMeasurable (c n) := (Z.continuous_exp.aestronglyMeasurable.inv₀.mul_const n).inf h.2.1
    exact Z.continuous_exp.aestronglyMeasurable.mul
      (this.sub ((F.continuous.comp_aestronglyMeasurable (h.2.1.prodMk (this.prodMk aestronglyMeasurable_const))).const_mul n))
  have B {n} (p : 0 < n) σ : ‖G n σ‖ ≤ Z.exp σ * ψ σ := by
    have a := mul_nonneg p.le (F.nonneg (h.1 σ) (c0 p σ) (inv_pos.2 p).le)
    have b := (le_mul_inv_iff₀ p).1 (F.le (h.1 σ) (c0 p σ) (inv_pos.2 p).le)
    rw [Real.norm_of_nonneg (mul_nonneg (e σ).le (by linarith))]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ a).trans (min_le_right ..)) (e σ).le
  have i := h.integrable_mul Z.continuous_exp
  have pos := eventually_gt_atTop (0 : ℝ)
  refine le_of_tendsto ((tendsto_integral_filter_of_dominated_convergence _ (.of_forall M) (pos.mono fun n p => .of_forall (B p)) i
    (.of_forall fun σ => Tendsto.const_mul _ ?_)).const_mul m) (pos.mono fun n p => ?_)
  · have : Tendsto (fun n : ℝ => n * ell Λ (ψ σ) (ψ σ) n⁻¹) atTop (𝓝 0) := by
      obtain z | q := (h.1 σ).eq_or_lt'
      · exact tendsto_nhds_of_eventually_eq (pos.mono fun n p => by simp [z, F.zero le_rfl (inv_pos.2 p).le])
      refine squeeze_zero' (g := fun n => C * ψ σ * ω (n * (ψ σ / C))⁻¹) (pos.mono fun n p => mul_nonneg p.le (F.nonneg q.le q.le (by positivity)))
        (pos.mono fun n p => ?_) (mul_zero (C * ψ σ) ▸ (t.comp (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_id.atTop_mul_const (div_pos q hC)))).const_mul _)
      grw [F.thin T q le_rfl (by positivity)]
      apply le_of_eq; field_simp
    refine (sub_zero (ψ σ) ▸ this.const_sub (ψ σ) : Tendsto _ _ (𝓝 (ψ σ))).congr' ?_
    filter_upwards [eventually_ge_atTop (Z.exp σ * ψ σ)] with n k
    simp [c, min_eq_right ((le_inv_mul_iff₀ (e σ)).2 k)]
  have p' := (inv_pos.2 p).le
  set S := positionStrip Z (m * n / 2)
  have P : IsProfile (ind S n⁻¹) := (Piece.piece_positionStrip _).ind p'
  have P' := (Piece.of_compact (A := (tsupport ψ)⁻¹ * S) ((IsCompact.inv h.3).mul (Z.isCompact_setOf_pos_mem_Icc ..))).ind p.le
  have mass : ∫ σ, ind S n⁻¹ σ = m := by rw [(Piece.piece_positionStrip _).integral, volume_positionStrip (by positivity)]; field_simp
  refine le_trans ?_ (l _ _ P' P mass)
  have j := F.integrable h P' P
  rw [R.formula h P' P, mul_comm m]
  have mp : MeasurePreserving (Homeomorph.shearMulRight Z) := measurePreserving_prod_mul ..
  have : ∫ p : Z × Z, G n p.1 * ind S n⁻¹ (p.1 * p.2) = (∫ σ, G n σ) * m :=
    mass ▸ (mp.integral_comp (Homeomorph.measurableEmbedding _) fun p => G n p.1 * ind S n⁻¹ p.2).trans (integral_prod_mul ..)
  refine this.ge.trans ((integral_mono (f := fun p : Z × Z => G n p.1 * ind S n⁻¹ (p.1 * p.2))
    (mp.integrable_comp_of_integrable ((i.mono' (M n) (.of_forall (B p))).mul_prod P.2))
    ((integrable_sides P'.2 P.2).sub j) fun ⟨σ, θ⟩ => ?_).trans_eq (by rw [integral_sub' (integrable_sides P'.2 P.2) j, integral_sides, mass]))
  have e := e σ
  have a := mul_nonneg (inv_pos.2 e).le (P'.1 θ)
  simp only [Pi.sub_apply, integrand]
  by_cases k : ψ σ ≠ 0 ∧ σ * θ ∈ S
  · rw [ind_of_mem k.2, ind_of_mem (by simpa using mul_mem_mul (inv_mem_inv.2 (subset_tsupport ψ k.1)) k.2)]
    convert! mul_le_mul_of_nonneg_left (F.sub_mono (h.1 σ) (c0 p σ) p' (min_le_left ..) le_rfl) e.le using 1 <;> simp only [G, field]
  · have : G n σ * ind S n⁻¹ (σ * θ) = 0 := by
      obtain z | z := not_and_or.1 k
      · simp [show G n σ = 0 by simpa [not_not.1 z] using B p σ]
      · simp [ind, z]
    grw [this, F.le (h.1 σ) a (P.1 _)]
    simp [← mul_assoc, e.ne']

end GaussianFoundations.Boxes
end
end

-- CurveSquare/Factor.lean
section
noncomputable section
namespace GaussianFoundations.Rules
end GaussianFoundations.Rules
section
open GaussianFoundations GaussianFoundations.Rules
open Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {A B X : L.Sub Unit} {S : Set Site} {φ ψ : Z → ℝ} {w : ℝ}

namespace GaussianFoundations.Rules.Square
end GaussianFoundations.Rules.Square
section
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Rules.Square

theorem GaussianFoundations.Rules.Square.const_reg (h : C.Const X) : C.Reg X := C.alg_reg (C.const_alg h)
theorem GaussianFoundations.Rules.Square.subbundle_of_const (h : C.Const X) : Bdl X := (C.const_neutral h).1
theorem GaussianFoundations.Rules.Square.const_ht (h : C.Const X) : ht X = 0 := (C.const_neutral h).2

theorem GaussianFoundations.Rules.Square.reg_peak (h : C.Reg A) (w : ℝ) : C.Reg (peak A w) :=
  (C.copious_reg.closed _).mem_of_tendsto (tendsto_smoothing A w) (.of_forall fun _ => C.reg_smoothing h ..)

variable (C) [C.Wide]

theorem GaussianFoundations.Rules.Square.exists_factor_eq (c : S.Countable) {n : ℕ} (p : 0 < n) : ∃ F : Factor C, F.width = n ∧ Disjoint S F.sites := by
  obtain ⟨F, e, k⟩ := Wide.out (C := C) p
  obtain ⟨g, d⟩ := Site.exists_disjoint F.countable c
  exact (k g).elim fun G k => ⟨G, k.width.trans e, k.sites ▸ d⟩

theorem GaussianFoundations.Rules.Square.exists_factor (c : S.Countable) (w : ℝ) : ∃ F : Factor C, w ≤ F.width ∧ Disjoint S F.sites :=
  (C.exists_factor_eq c (Nat.succ_pos ⌊w⌋₊)).elim fun F h => ⟨F, h.1 ▸ (Nat.lt_succ_floor w).le, h.2⟩

end

namespace GaussianFoundations.Rules.Factor
end GaussianFoundations.Rules.Factor
section
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Rules.Factor
variable (F : Factor C)

structure GaussianFoundations.Rules.Factor.Off (A : L.Sub Unit) : Prop where
  reg : C.Reg A
  on : On F.sitesᶜ A

theorem GaussianFoundations.Rules.Factor.on_Γ (l : F.sites ⊆ S) (h : On S A) : On S (F.Γ A) := by
  obtain ⟨T, s, c, e⟩ := h
  exact ⟨_, Set.union_subset l s, F.countable.union c, fun g h => by rw [F.perm_Γ fun s m => h s (.inl m), e g fun s m => h s (.inr m)]⟩

theorem GaussianFoundations.Rules.Factor.on_T' (l : F.sites ⊆ S) : On S (F.T w) := On.mono (F.on_T w) l
theorem GaussianFoundations.Rules.Factor.on_K' (l : F.sites ⊆ S) : On S (F.K φ) := On.mono (F.on_K φ) l
theorem GaussianFoundations.Rules.Factor.on_van' {J} (l : F.sites ⊆ S) : On S (F.van J) := On.mono (F.on_van J) l
theorem GaussianFoundations.Rules.Factor.reg_K (φ) : C.Reg (F.K φ) := C.alg_reg (F.alg_K φ)
theorem GaussianFoundations.Rules.Factor.neutral_T (w) : Neutral (F.T w) := C.const_neutral (F.const_T w)
theorem GaussianFoundations.Rules.Factor.neutral_Γ (A) : Neutral (F.Γ A) := C.const_neutral (F.const_Γ A)
theorem GaussianFoundations.Rules.Factor.neutral_van (J) : Neutral (F.van J) := C.const_neutral (F.const_van J)
@[simp] theorem GaussianFoundations.Rules.Factor.ht_T : ht (F.T w) = 0 := (F.neutral_T w).2
@[simp] theorem GaussianFoundations.Rules.Factor.ht_Γ : ht (F.Γ A) = 0 := (F.neutral_Γ A).2
@[simp] theorem GaussianFoundations.Rules.Factor.ht_van {J} : ht (F.van J) = 0 := (F.neutral_van J).2

end

namespace GaussianFoundations.Rules.Factor
end GaussianFoundations.Rules.Factor
section
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Rules.Factor
variable (F : Factor C)

theorem GaussianFoundations.Rules.Factor.indep (h : On F.sites A := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (h' : On F.sitesᶜ B := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) : Indep A B := On.indep_compl h h'
theorem GaussianFoundations.Rules.Factor.indep' (h : On F.sitesᶜ A := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (h' : On F.sites B := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) : Indep A B := (On.indep_compl h' h).symm

@[simp] alias fgx850_1 := T_width
@[simp] theorem GaussianFoundations.Rules.Factor.Γ_top : F.Γ ⊤ = ⊤ := F.Γ_const (by simp) (by simp)
@[simp] theorem GaussianFoundations.Rules.Factor.Γ_bot : F.Γ ⊥ = ⊥ := F.Γ_const (by simp) (by simp)
theorem GaussianFoundations.Rules.Factor.Γ_mono (l : A ≤ B) : F.Γ A ≤ F.Γ B := by rw [← inf_eq_left, ← Γ_inf, inf_eq_left.2 l]
theorem GaussianFoundations.Rules.Factor.Γ_eq (X) (h : C.Const X := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (o : On F.sitesᶜ X := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) : F.Γ X = X := F.Γ_const h o

theorem GaussianFoundations.Rules.Factor.Γ_finsetInf {β : Type*} (s : Finset β) (A : β → L.Sub Unit) : F.Γ (s.inf A) = s.inf fun i => F.Γ (A i) :=
  Finset.apply_inf_eq_inf_comp F.Γ F.Γ_inf F.Γ_top

@[simp] theorem GaussianFoundations.Rules.h0_bot_top (w : ℝ) : h0 (⊥ : L.Sub Unit) ⊤ w = max w 0 := by simp [h0_neutral]

theorem GaussianFoundations.Rules.Factor.rk_van_T (J) (l : w ≤ F.width) : F.width * rk (F.van J ⊓ F.T w) = max (w - C.degree J) 0 := by
  simpa using F.rk_sections (A := ⊤) (by simp) (by simp) l J

theorem GaussianFoundations.Rules.Factor.rk_van (J) : F.width * rk (F.van J) = max (F.width - C.degree J) 0 := by simpa using F.rk_van_T J le_rfl

@[simp] theorem GaussianFoundations.Rules.Factor.van_zero : F.van 0 = ⊤ :=
  eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left (by simp [rk_van]) F.width_pos)

theorem GaussianFoundations.Rules.Factor.rk_T (l : w ≤ F.width) : F.width * rk (F.T w) = max w 0 := by simpa using F.rk_van_T 0 l
theorem GaussianFoundations.Rules.Factor.rk_Γ_T (A) (l : w ≤ F.width) (h : F.Off A := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) : F.width * rk (F.Γ A ⊓ F.T w) = h0 ⊥ A w := by simpa using F.rk_sections h.1 h.2 l 0
theorem GaussianFoundations.Rules.Factor.rk_Γ (A) (h : F.Off A := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) : F.width * rk (F.Γ A) = h0 ⊥ A F.width := by simpa using F.rk_Γ_T A le_rfl

theorem GaussianFoundations.Rules.Factor.eq_of_le (l : A ≤ B) (h : F.width * rk B ≤ F.width * rk A) : A = B := eq_of_le_of_rk_le l (le_of_mul_le_mul_left h F.width_pos)

theorem GaussianFoundations.Rules.Factor.Γ_peak (A) (h : F.Off A := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) : F.Γ (peak A F.width) = F.Γ A :=
  F.eq_of_le (F.Γ_mono (peak_le ..)) (by rw [F.rk_Γ A, F.rk_Γ (peak A _), h0_peak _ le_rfl])

theorem GaussianFoundations.Rules.Factor.Γ_sup_const (i : Indep X A) (h : F.Off A := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (c : C.Const X := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (o : On F.sitesᶜ X := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    F.Γ (X ⊔ A) = X ⊔ F.Γ A := by
  refine (F.eq_of_le (sup_le ((F.Γ_eq X).ge.trans (F.Γ_mono le_sup_left)) (F.Γ_mono le_sup_right)) ?_).symm
  have n := C.const_neutral c
  have j : Indep X (F.Γ A) := by
    obtain ⟨S, a, x⟩ := i.symm
    exact (On.indep_compl (F.on_Γ Set.subset_union_left (On.inr a)) (Set.compl_union .. ▸ On.inter o x)).symm
  have h₁ := h0_subadd' (isSubbundlePair_bot n.1) (bot_le (a := X ⊔ A)) F.width
  have h₂ := SmoothingHypothesisPrice.h0_le C.prices (isSubbundlePair_top n.1) i .top_left le_sup_left le_top le_rfl 0 F.width
  rw [inf_eq_right.2 le_sup_left, sup_eq_left.2 (le_sup_left : X ≤ X ⊔ A), h0_neutral (by simp) n bot_le, max_eq_left F.width_pos.le] at h₁
  simp [h0_neutral n] at h₁ h₂
  rw [← F.rk_Γ A] at h₂; rw [F.rk_Γ (X ⊔ A), j.rk_sup]; linarith

theorem GaussianFoundations.Rules.Factor.rk_sections_K (A J) (p : IsProfile φ) (l : w ≤ F.width) (h : F.Off A := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    F.width * rk (F.Γ A ⊓ F.van J ⊓ F.K φ ⊓ F.T w) = h0 ⊥ A (w - C.degree J - mass φ) := by
  have c : C.Const (F.Γ A ⊓ F.van J ⊓ F.T w) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  obtain ⟨y, k, d, e, a⟩ := (F.val_K.and <| (C.eventually_dom (C.const_alg c)).and <| (C.val_const c).and (F.van_add_graph J)).exists
  rw [inf_right_comm, ← (C.val y).rk_eq (Class.inf _ d (k φ p).1), (C.val y).map_inf d (k φ p).1, e, (k φ p).2, inf_right_comm,
    inf_assoc (F.Γ A), ← a φ p, F.rk_sections h.1 h.2 l, map_add, C.degree_graph y p, sub_sub]

theorem GaussianFoundations.Rules.Factor.rk_Γ_K (A) (p : IsProfile φ) (l : w ≤ F.width) (h : F.Off A := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    F.width * rk (F.Γ A ⊓ F.K φ ⊓ F.T w) = h0 ⊥ A (w - mass φ) := by simpa using F.rk_sections_K A 0 p l

theorem GaussianFoundations.Rules.Factor.rk_K_T (p : IsProfile φ) (l : w ≤ F.width) : F.width * rk (F.K φ ⊓ F.T w) = max (w - mass φ) 0 := by simpa using F.rk_Γ_K ⊤ p l
theorem GaussianFoundations.Rules.Factor.rk_K (p : IsProfile φ) : F.width * rk (F.K φ) = max (F.width - mass φ) 0 := by simpa using F.rk_K_T p le_rfl

theorem GaussianFoundations.Rules.Factor.rk_van_K (J) (p : IsProfile φ) (l : w ≤ F.width) : F.width * rk (F.van J ⊓ F.K φ ⊓ F.T w) = max (w - C.degree J - mass φ) 0 := by
  simpa using F.rk_sections_K ⊤ J p l

theorem GaussianFoundations.Rules.Factor.K_inf_T_eq_bot (p : IsProfile φ) (l : w ≤ F.width) (m : w ≤ mass φ) : F.K φ ⊓ F.T w = ⊥ :=
  (F.eq_of_le bot_le (by simpa [F.rk_K_T p l])).symm

@[simp] theorem GaussianFoundations.Rules.Factor.K_zero : F.K 0 = ⊤ := F.eq_of_le le_top (by simp [F.rk_K .zero])
theorem GaussianFoundations.Rules.Factor.T_of_nonpos (l : w ≤ 0) : F.T w = ⊥ := by simpa using F.K_inf_T_eq_bot .zero (l.trans F.width_pos.le) (by simpa)
theorem GaussianFoundations.Rules.Factor.K_anti (p : IsProfile φ) (q : IsProfile ψ) (l : φ ≤ ψ) : F.K ψ ≤ F.K φ := by rw [← inf_eq_right, ← F.K_sup p q, sup_eq_right.2 l]

theorem GaussianFoundations.Rules.Factor.width_mul_excess_kernel_le (p : IsProfile φ) (q : IsProfile ψ) : F.width * exc (F.K φ) (F.K ψ) ≤ mass (φ ⊔ ψ) - mass φ := by
  rw [excess_eq_rank_sub_rank_inf₂, ← F.K_sup p q, mul_sub, F.rk_K p, F.rk_K (p.sup q)]; have := mass_mono p (p.sup q) le_sup_left; grind

theorem GaussianFoundations.Rules.Factor.dist_K_le (p : IsProfile φ) (q : IsProfile ψ) : F.width * dist (F.K φ) (F.K ψ) ≤ Z.dist₁ φ ψ := by
  have : Z.dist₁ φ ψ = mass (φ ⊔ ψ) - mass (φ ⊓ ψ) := dist₁_eq p.2 q.2
  rw [dist_eq_excess_add_excess]; linarith [F.width_mul_excess_kernel_le p q, sup_comm ψ φ ▸ F.width_mul_excess_kernel_le q p, mass_sup_add_inf p q]

theorem GaussianFoundations.Rules.Factor.K_inf (p : IsProfile φ) (q : IsProfile ψ) (l : mass (φ ⊔ ψ) ≤ F.width) : F.K (φ ⊓ ψ) = F.K φ ⊔ F.K ψ := by
  refine (F.eq_of_le (sup_le (F.K_anti (p.inf q) p inf_le_left) (F.K_anti (p.inf q) q inf_le_right)) ?_).symm
  have h := congrArg (F.width * ·) (rk_sup_add_inf (F.K φ) (F.K ψ))
  simp only [mul_add, ← F.K_sup p q, F.rk_K p, F.rk_K q, F.rk_K (p.sup q)] at h
  have := mass_mono p (p.sup q) le_sup_left; have := mass_mono q (p.sup q) le_sup_right; have := mass_sup_add_inf p q
  rw [F.rk_K (p.inf q)]; grind

theorem GaussianFoundations.Rules.Factor.exists_elementary (h : IsOpenProfile ψ) {ε : ℝ} (hε : 0 < ε) : ∃ χ, C.Elementary χ ∧ Within χ ψ ∧ exc (F.K χ) (F.K ψ) ≤ ε := by
  obtain ⟨φ, w, m, -⟩ := h.exists_within (mul_pos F.width_pos hε)
  obtain ⟨χ, e, w₁, w₂⟩ := C.exists_elementary w h
  refine ⟨χ, e, w₂, le_of_mul_le_mul_left ((F.width_mul_excess_kernel_le w₂.1 h.profile).trans ?_) F.width_pos⟩
  rw [sup_eq_right.2 (w₂.le h)]; linarith [mass_mono w.1 w₂.1 (w₁.le w₂.isOpen)]

theorem GaussianFoundations.Rules.Factor.subbundle_K_of_elementary (e : C.Elementary ψ) : Bdl (F.K ψ) := by
  induction e with
  | zero => simp
  | bump u b _ _ _ h => simpa using (F.ht_bump b h F.width_pos.le le_rfl u).1
  | sup e e' h h' => rw [F.K_sup e.isOpen.profile e'.isOpen.profile]; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))

theorem GaussianFoundations.Rules.Factor.excess_sections_upperSemicontinuous (A) {ε : ℝ} (hε : 0 < ε) (h : F.Off A := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) : ∃ δ > 0, ∀ B, F.Off B → exc B A ≤ δ → exc (F.Γ B) (F.Γ A) ≤ ε := by
  have p := half_pos (mul_pos F.width_pos hε)
  obtain ⟨b, hb⟩ := exists_hp_le A F.width p
  obtain ⟨δ, hδ, l⟩ := exists_pos_mul_lt p |b|
  refine ⟨δ, hδ, fun B o e => (excess_mono₃ (F.Γ_mono (le_sup_left : B ≤ B ⊔ A)) le_rfl).trans (le_of_mul_le_mul_left ?_ F.width_pos)⟩
  rw [excess_of_ge₂ (F.Γ_mono le_sup_right), mul_sub, F.rk_Γ A, F.rk_Γ (B ⊔ A)]
  have := (excess_sup_le₂ B A A).trans (by simpa : _ ≤ δ)
  nlinarith [h0_le_hp b (B ⊔ A) F.width, hp_le_hp_add_mul_exc b (B ⊔ A) A F.width, abs_nonneg b]

end
end
end
end

