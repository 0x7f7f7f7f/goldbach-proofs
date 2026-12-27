import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.LocalWave
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.MarkTheory
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.UnitPrimes
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.Separation

section

/-!
Affine tests for the shared root mean square, individual edges and admissible loops.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Budget

open Cell Balance Fejer Fejer.Marked

variable {H : Type} [CommGroup H] {q : Expo →* H}

theorem larger {c g : (H → ℂ) → ℝ} (hc : Cost q c) (hg : Cost q g) :
    Cost q (fun b => max (c b) (g b)) := by
  refine ⟨hc.cont.max hg.cont,fun b d h => max_le (hc.bound b d h) (hg.bound b d h),?_⟩
  intro b d hd ε hε
  rcases le_total (g b) (c b) with h|h
  · obtain ⟨L,hL,ha,hb,he⟩ := hc.support b d hd ε hε
    refine ⟨L,hL,ha,fun w u hu => (hb w u hu).trans (le_max_left _ _),?_⟩
    simpa only [max_eq_left h] using he
  · obtain ⟨L,hL,ha,hb,he⟩ := hg.support b d hd ε hε
    refine ⟨L,hL,ha,fun w u hu => (hb w u hu).trans (le_max_right _ _),?_⟩
    simpa only [max_eq_right h] using he

theorem one_label (q : Expo →* H) (h : H) : Cost q (fun b => ‖b h‖) := by
  refine ⟨(continuous_apply h).norm, fun _ _ hd => hd.bound h, ?_⟩
  intro b d hd ε he
  let L : (H → ℂ) → ℝ := fun a => pair (a h) (b h) / ‖b h‖
  refine ⟨L,?_,?_,?_,?_⟩
  · unfold L pair
    fun_prop
  · intro x y a e _ _ _
    simp only [L,Pi.add_apply,Pi.smul_apply,scalar_pair]
    ring
  · intro a _ _
    show pair (a h) (b h) / ‖b h‖ ≤ ‖a h‖
    rcases (norm_nonneg (b h)).eq_or_lt with ht|ht
    · rw [← ht, div_zero]; exact norm_nonneg _
    · exact (div_le_iff₀ ht).mpr ((le_abs_self _).trans (pair_bound _ _))
  · have hl : L b = ‖b h‖ := by
      rw [show L b = pair (b h) (b h) / ‖b h‖ from rfl,diagonal_pair,sq]
      by_cases hz : ‖b h‖ = 0
      · simp [hz]
      · exact mul_div_cancel_right₀ _ hz
    rw [hl]
    linarith

def along (f : Fin 7 → H) (b : H → ℂ) : Cycle.Vec := fun i => b (f i)

omit [CommGroup H] in
lemma along_cont (f : Fin 7 → H) : Continuous (along f) :=
  continuous_pi (fun i => continuous_apply (f i))

theorem loop (f : Fin 7 → H) (hf : Covers.allow q f) :
    Cost q (fun b => Cycle.cost (along f b)) := by
  refine ⟨Cycle.cost_cont.comp (along_cont f),?_,?_⟩
  · intro b d hd
    obtain ⟨u,v,w,rfl⟩ := hf
    obtain ⟨μ,hμ,hm,ha,hi,hp⟩ := hd.cycle u v w
    exact (Cycle.cost_law μ _ hi ha hp).trans hm.le
  · intro b d hd ε he
    obtain ⟨v,hv⟩ := Cycle.cost_approx (along f b) he
    refine ⟨fun a => Cycle.test (along f a) v, (Cycle.test_cont v).comp (along_cont f), ?_,
      fun _ _ _ => Cycle.test_cost _ _, hv⟩
    intro x y a b _ _ _
    change Cycle.test (a • along f x + b • along f y) v = _
    rw [Cycle.test_add, Cycle.test_smul, Cycle.test_smul]

variable [Fintype H]

theorem quadratic (q : Expo →* H) : Cost q rms := by
  refine ⟨rms_cont,fun _ _ hd => rms_limit hd.pos hd.bound,?_⟩
  intro b d hd ε he
  refine ⟨plane b,plane_cont b,fun x y a t _ _ _ => plane_mix _ x y a t,
    fun x _ _ => plane_bound _ x,?_⟩
  rw [plane_self]
  linarith

def single (h : H) (b : H → ℂ) : ℝ := max (rms b) ‖b h‖

def circle (f : Fin 7 → H) (b : H → ℂ) : ℝ := max (rms b) (Cycle.cost (along f b))

theorem single_cost (q : Expo →* H) (h : H) : Cost q (single h) :=
  larger (quadratic q) (one_label q h)

theorem circle_cost (f : Fin 7 → H) (hf : Covers.allow q f) : Cost q (circle f) :=
  larger (quadratic q) (loop f hf)

end Cubic169.Budget

end
end

section

/-!
The loop improvement for the residue quadratic form. The coefficients need not be probability averages.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Net.Packing

open Twist Budget Fejer.Marked

variable {X Q : Type*} {H : Type} [AddCommGroup X] [DecidableEq X] [CommGroup H]
    [Fintype H] [DecidableEq H] {S : Finset X} {u : H → X} {q : Fejer.Expo →* H}
    (P : Packing S u (Covers.allow q) Q)

def expense : Post X H Q → (H → ℂ) → ℝ
  | .inl (e,_) => single e.2
  | .inr (r,_) => circle (fun i => (P.path r i).2)

lemma expense_cost {i : Post X H Q} (hi : i ∈ P.posts) : Cost q (P.expense i) := by
  rcases i with ⟨e,j⟩ | ⟨r,i⟩
  · exact single_cost q e.2
  · exact circle_cost _ (P.labels r (mem_product.mp (inr_mem_disjSum.mp hi)).1)

lemma expense_rms (i : Post X H Q) (b : H → ℂ) :
    Cell.rms b ≤ P.expense i b := by
  rcases i with ⟨e,j⟩ | ⟨r,i⟩ <;> exact le_max_left _ _

lemma edge_pay (b : H → ℂ) (v : X → ℂ) (e : X × H) (he : e ∈ edges S u) :
    -(P.rem e * weight b v u e) ≤
      ∑ j, P.share (.inl (e,j)) * (P.expense (.inl (e,j)) b * ‖v (P.owner (.inl (e,j)))‖^2) := by
  rw [Fintype.sum_bool]
  simp only [share,expense,owner,endAt,ite_true,Bool.false_eq_true,ite_false]
  rw [← mul_neg]
  have h := (neg_le_abs (weight b v u e)).trans
    (Cycle.term_bound (b e.2) (v e.1) (v (e.1+u e.2)))
  have h' := h.trans (mul_le_mul_of_nonneg_right (show ‖b e.2‖ ≤ single e.2 b from
    le_max_right _ _) (by positivity))
  exact (mul_le_mul_of_nonneg_left h' (P.rem_nonneg he)).trans (le_of_eq (by ring))

lemma loop_pay (b : H → ℂ) (v : X → ℂ) (r : Q) (hr : r ∈ P.C) :
    -(P.wt r * ∑ i, weight b v u (P.path r i)) ≤
      ∑ j, P.share (.inr (r,j)) * (P.expense (.inr (r,j)) b * ‖v (P.owner (.inr (r,j)))‖^2) := by
  let f (i : Fin 7) := (P.path r i).2
  let y : Cycle.Vec := fun i => v (P.path r i).1
  have he : -(∑ i, weight b v u (P.path r i)) = Cycle.loss (along f b) y := by
    simp only [Cycle.loss, weight, along, f, y, P.move r hr]
  have h := (Cycle.loss_le (along f b) y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show Cycle.cost (along f b) ≤ circle f b from le_max_right _ _)
      (by norm_num)) (Cycle.size_nonneg _))
  rw [← mul_neg,he]
  refine (mul_le_mul_of_nonneg_left h (P.pos r hr)).trans (le_of_eq ?_)
  change _ = ∑ j, 47/49 * P.wt r * (circle f b * ‖y j‖^2)
  rw [← mul_sum,← mul_sum]
  unfold Cycle.size
  ring

theorem form_bound (b : H → ℂ) (v : X → ℂ) :
    -form S u b v ≤ ∑ i ∈ P.posts, P.share i * (P.expense i b * ‖v (P.owner i)‖^2) := by
  rw [as_edges,P.account,neg_add,← sum_neg_distrib,← sum_neg_distrib,
    posts,sum_disjSum,sum_product,sum_product]
  exact add_le_add (sum_le_sum (P.edge_pay b v)) (sum_le_sum (P.loop_pay b v))

def price (a : ℝ) (i : Post X H Q) : ℝ := (1+a) * P.share i

lemma price_nonneg {a : ℝ} (ha : 0 ≤ a) {i : Post X H Q} (hi : i ∈ P.posts) :
    0 ≤ P.price a i := mul_nonneg (by linarith) (P.share_nonneg hi)

theorem margin {a ε : ℝ} (ha : 0 ≤ a) (he : 100*a ≤ ε)
    (h : ε * degree S u ≤ ∑ r ∈ P.C, P.wt r) :
    22 * a * degree S u ≤ degree S u - ∑ i ∈ P.posts, P.price a i := by
  have hd : 0 ≤ degree S u := by unfold degree; positivity
  have ht : 0 ≤ ∑ r ∈ P.C, P.wt r := sum_nonneg P.pos
  simp only [price,← mul_sum,P.sum_shares]
  linarith only [mul_nonneg ha hd,mul_nonneg ha ht,h,mul_le_mul_of_nonneg_right he hd]

end Cubic169.Net.Packing

end
end

section

/-!
Capped costs and high-frequency charges in the full dual group.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Net.Packing

open Twist Budget Balance Cell

variable {X Q : Type*} {H : Type} [AddCommGroup X] [DecidableEq X] [CommGroup H]
    [Fintype H] [DecidableEq H] {S : Finset X} {u : H → X} {q : Fejer.Expo →* H}
    (P : Packing S u (Covers.allow q) Q)

def ticket (δ : ℝ) (i : Post X H Q) (b : H → ℂ) : ℝ :=
  gate δ b * min 1 (P.expense i b)

lemma cap_nonneg (i : Post X H Q) (b : H → ℂ) :
    0 ≤ min 1 (P.expense i b) :=
  le_min zero_le_one ((rms_nonneg b).trans (P.expense_rms i b))

lemma ticket_nonneg (δ : ℝ) (i : Post X H Q) (b : H → ℂ) : 0 ≤ P.ticket δ i b :=
  mul_nonneg (gate_nonneg _ _) (P.cap_nonneg _ _)

lemma ticket_le (δ : ℝ) (i : Post X H Q) (b : H → ℂ) : P.ticket δ i b ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (gate_le _ _) (P.cap_nonneg i b)).trans ?_
  rw [one_mul]
  exact min_le_left _ _

lemma cap_bound {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hle : t ≤ 1+a) :
    t ≤ (1+a) * min 1 t := by
  rcases le_total 1 t with h|h
  · rwa [min_eq_left h, mul_one]
  · rw [min_eq_right h]
    linarith only [mul_nonneg ha ht]

theorem discounted {a : ℝ} (ha : 0 ≤ a) (δ : ℝ) (b : H → ℂ) (v : X → ℂ)
    (hc : ∀ i ∈ P.posts, P.expense i b ≤ 1+a) :
    -(∑ i ∈ P.posts, P.price a i * (P.ticket δ i b * ‖v (P.owner i)‖ ^ 2)) ≤
      gate δ b * form S u b v := by
  rw [neg_le, ← mul_neg]
  refine (mul_le_mul_of_nonneg_left (P.form_bound b v) (gate_nonneg _ _)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := cap_bound ha ((rms_nonneg b).trans (P.expense_rms i b)) (hc i hi)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (sq_nonneg ‖v (P.owner i)‖)) (P.share_nonneg hi))
    (gate_nonneg δ b)).trans (le_of_eq ?_)
  rw [ticket,price]
  ring

variable {G : Type*} [AddCommGroup G] [Fintype G] [Fintype X]

theorem restricted (π : G →+ X) (δ : ℝ) (b : D G → H → ℂ) (m : D G → ℝ)
    (f : D G → ℂ) (v : D G → X → ℂ)
    (hm : ∀ ξ η, m (turn π ξ η) = 𝔼 h, (b ξ h * η (u h)).re)
    (ht : ∀ ξ η, gate δ (b (turn π ξ η)) = gate δ (b ξ))
    (hf : ∀ ξ η, f (turn π ξ η) = expansion S (v ξ) η)
    {a : ℝ} (ha : 0 ≤ a) (hc : ∀ ξ, ∀ i ∈ P.posts, P.expense i (b ξ) ≤ 1+a) :
    -(∑ i ∈ P.posts, P.price a i *
      charge (fun ξ => P.ticket δ i (b ξ)) (fun ξ => v ξ (P.owner i))) ≤
        charge ((fun ξ => gate δ (b ξ))*m) f := by
  rw [orbit π S u b m (fun ξ => gate δ (b ξ)) f v hm ht hf]
  simp only [charge, mul_expect, ← expect_sum_comm, ← expect_neg_distrib]
  exact expect_le_expect fun ξ _ => P.discounted ha δ (b ξ) (v ξ) (hc ξ)

end Cubic169.Net.Packing

end
end

section

/-!
The finite data used to assemble all three frequency ranges.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Net

open Edge Twist Cell Balance

structure Trial (X H : Type*) [AddCommGroup X] (N : ℕ) where
  P : Finset Triple
  J : Finset Triple
  U : Finset Triple
  z : Triple
  c : ℝ
  label : Triple → H
  π : Grid N →+ X

variable {X H : Type*} [AddCommGroup X] [DecidableEq X] [Fintype H] [DecidableEq H]
    {N : ℕ} [NeZero N] {S : Finset X} {u : H → X}

namespace Trial

variable (s : Trial X H N)

def r := s.π.comp (reduce N)
def a (δ : ℝ) (ξ : Freq N) := gate δ (adjusted s.z s.label s.U ξ)
def m : Freq N → ℝ := symbol s.z s.U
def f : Freq N → ℂ := wave s.P
def j (ξ : Freq N) : ℂ := s.c * wave s.J ξ
def FX (x : X) (ξ : Freq N) := slice s.r s.P ξ x
def JX (x : X) (ξ : Freq N) : ℂ := s.c * slice s.r s.J ξ x
def b : Freq N → H → ℂ := adjusted s.z s.label s.U

structure Valid (S : Finset X) (u : H → X) : Prop where
  p : ∀ y ∈ s.P, s.π (reduce N y) ∈ S
  j : ∀ y ∈ s.J, s.π (reduce N y) ∈ S
  step : ∀ y ∈ s.U, s.π (reduce N (prod y s.z)) = u (s.label y)

theorem j_split [Fintype X] {s : Trial X H N} (hs : s.Valid S u) (δ : ℝ) :
    charge (1-s.a δ) s.j = ∑ x ∈ S, charge (1-s.a δ) (s.JX x) := by
  refine disjoint s.π S (1-s.a δ) ?_ s.j (fun ξ x => s.JX x ξ) ?_
  · intro ξ η
    simp only [Pi.sub_apply,Pi.one_apply,a,gate_turn s.π s.z s.label δ s.U u hs.step]
  · intro ξ η
    rw [j,wave_turn s.π S s.J hs.j]
    simp only [expansion,mul_sum,JX,r]
    exact sum_congr rfl fun x _ => by ring

end Trial

namespace Packing

variable {Q : Type*} {H : Type} [CommGroup H] [Fintype H] [DecidableEq H]
    [Fintype X] {q : Fejer.Expo →* H} {u : H → X} (P : Packing S u (Covers.allow q) Q)
    {s : Trial X H N}

def atPost (δ : ℝ) (s : Trial X H N) (i : Post X H Q) (ξ : Freq N) : ℝ :=
  P.ticket δ i (s.b ξ)

theorem remainder (hs : s.Valid S u) {a : ℝ} (ha : 0 ≤ a) (δ : ℝ)
    (hc : ∀ ξ, ∀ i ∈ P.posts, P.expense i (s.b ξ) ≤ 1+a) :
    -(∑ i ∈ P.posts, P.price a i * charge (P.atPost δ s i)
      (s.FX (P.owner i)-s.JX (P.owner i))) ≤ charge (s.a δ * s.m) (s.f-s.j) := by
  exact P.restricted s.π δ s.b s.m (s.f-s.j)
    (fun ξ x => s.FX x ξ - s.JX x ξ)
    (symbol_turn s.π s.z s.label s.U u hs.step)
    (gate_turn s.π s.z s.label δ s.U u hs.step)
    (wave_remainder s.π S s.P s.J hs.p hs.j s.c) ha hc

theorem positive (hs : s.Valid S u) {a δ ε σ C : ℝ}
    (hσ : 0 < σ) (hC : 0 < C) (ha : 0 < a) (he : 100*a ≤ ε)
    (hp : 0 < degree S u) (hm : ε * degree S u ≤ ∑ r ∈ P.C, P.wt r)
    (hc : ∀ ξ, ∀ i ∈ P.posts, P.expense i (s.b ξ) ≤ 1+a)
    (hlo : -a*(degree S u*C) ≤ charge ((1-s.a δ)*s.m) s.f)
    (hh : (1-a)*(degree S u*C) ≤ main s.m s.f s.j)
    (hf : σ * energy s.f ≤ a*(degree S u*C))
    (hj : (1+σ⁻¹) * charge (1-s.a δ) s.j ≤ a*(degree S u*C))
    (hQ : ∀ i ∈ P.posts, charge (P.atPost δ s i) (s.FX (P.owner i)) ≤ (2+a)*C)
    (hJ : ∀ x ∈ S, energy (s.JX x) ≤ (1+a)*C)
    (hX : ∀ x ∈ S, (1-a)*C ≤ mixed (s.FX x) (s.JX x))
    (hF : ∀ x ∈ S, σ * energy (s.FX x) ≤ a*C)
    (hB : ∀ i ∈ P.posts, σ⁻¹ * miss (P.atPost δ s i) (s.JX (P.owner i)) ≤ a*C) :
    0 < score N s.P s.U s.z :=
  combine (s.a δ) s.m s.f s.j P.posts (P.price a) (P.atPost δ s)
    (fun i => s.FX (P.owner i)) (fun i => s.JX (P.owner i))
    (symbol_bound s.z s.U) (fun _ => gate_nonneg _ _) (fun _ => gate_le _ _) hσ
    (fun _ hi => P.price_nonneg ha.le hi) (fun i _ _ => P.ticket_le δ i _)
    (P.remainder hs ha.le δ hc) hC ha (P.margin ha.le he hm) hp hlo hh hf hj hQ
    (fun _ hi => hJ _ (P.owner_mem hi)) (fun _ hi => hX _ (P.owner_mem hi))
    (fun _ hi => hF _ (P.owner_mem hi)) hB

end Packing

end Cubic169.Net

end
end

section

/-! Packing of the powered residue fibres by a fixed dilation of the sampling pool. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

open Cubic169.Field Orders

variable {t η : ℝ} {H : Type} [CommGroup H] [DecidableEq H] {q : Expo →* H}
  {E : ℕ} {B : Type} [Group B]

/-- Distinct short powers give mutually disjoint copies of any one fibre. -/
theorem fibre_pack (g : Expo) (hq : q (g^E) = 1) (π : Expo →* B)
    (U V : Finset Expo) (a : H) (m : ℕ) (hm : m ≤ orderOf (π (g^E)))
    (hV : ∀ u ∈ U, ∀ j < m, g^(E*j) * u ∈ V)
    (A : Finset Expo) (ha : ∀ u ∈ A, u ∈ U ∧ q u = a)
    (hp : ∀ u ∈ A, ∀ v ∈ A, π u = π v) :
    m * A.card ≤ (V.filter (fun u => q u = a)).card := by
  rw [←card_range m,←card_product]
  apply card_le_card_of_injOn (fun e : ℕ × Expo => (g^E)^e.1 * e.2)
  · rintro ⟨j,u⟩ h
    obtain ⟨hj,hu⟩ := mem_product.mp h
    have hu' := ha _ hu
    apply mem_filter.mpr
    constructor
    · simpa only [pow_mul] using hV u hu'.1 j (mem_range.mp hj)
    · simp only [map_mul,map_pow,hu'.2]
      rw [←map_pow,hq,one_pow,one_mul]
  · rintro ⟨i,u⟩ hi ⟨j,v⟩ hj he
    obtain ⟨hi,hu⟩ := mem_product.mp hi
    obtain ⟨hj,hv⟩ := mem_product.mp hj
    change (g^E)^i * u = (g^E)^j * v at he
    have hv' := congrArg π he
    rw [map_mul,map_mul,map_pow _ (g^E),map_pow _ (g^E),hp _ hu _ hv,mul_right_cancel_iff] at hv'
    have hij : i = j := pow_injOn_Iio_orderOf ((mem_range.mp hi).trans_le hm)
      ((mem_range.mp hj).trans_le hm) hv'
    subst j
    exact Prod.ext rfl (mul_left_cancel he)

theorem pack_cost {L P ζ : ℝ} (hL : 0 < L) (hP : 0 < P) (hE : 0 < E) {d : ℕ}
    (hd : P^ζ ≤ (d:ℝ)) :
    1 ≤ (P^(-ζ) + E/L) * (min d ⌈L/E⌉₊ : ℕ) := by
  have hE' : 0 < (E:ℝ) := by exact_mod_cast hE
  rw [Nat.cast_min, Real.rpow_neg hP.le]
  rcases le_total (d:ℝ) (⌈L/E⌉₊:ℝ) with h | h
  · rw [min_eq_left h]
    exact le_trans (le_of_eq (inv_mul_cancel₀
      (Real.rpow_pos_of_pos hP ζ).ne').symm)
      (mul_le_mul (le_add_of_nonneg_right (by positivity)) hd (by positivity) (by positivity))
  · rw [min_eq_right h]
    have hu : E/L * (L/E) = (1:ℝ) := by field_simp
    exact le_trans (le_of_eq hu.symm)
      (mul_le_mul (le_add_of_nonneg_left (by positivity)) (Nat.le_ceil _)
        (by positivity) (by positivity))

theorem Root.fibre_for (r : Root t) (hη : regular η) (g : Expo) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : Type) [CommGroup H] [Fintype H] [DecidableEq H]
      (q : Expo →* H), Function.Surjective q →
    ∀ E : ℕ, 0 < E → q (g^E) = 1 →
    ∀ᶠ T : ℕ in atTop, ∀ (a : H) (B : Type) [Group B] (π : Expo →* B)
      (P ζ : ℝ), 0 < P → P^ζ ≤ orderOf (π (g^E)) →
    ∀ A : Finset Expo, (∀ u ∈ A, u ∈ pool t η T ∧ q u = a) →
    (∀ u ∈ A, ∀ v ∈ A, π u = π v) →
      (A.card : ℝ) ≤ C * (P^(-ζ) + E/logSize T) *
        ((pool t η T).filter fun u => q u = a).card := by
  obtain ⟨K,hK,hk⟩ := r.power_dilate hη g
  refine ⟨4*(K:ℝ)^2, by positivity,?_⟩
  intro H hH hf hD q hq E hE h₁
  filter_upwards [hk,r.packet_dilate hη hq hK,eventually_ge_atTop 2]
    with T ht hd hT a B hB π P ζ hP hp A hA hfib
  let m := min (orderOf (π (g^E))) ⌈logSize T/E⌉₊
  have hu (u : Expo) (hu : u ∈ pool t η T) (j : ℕ) (hj : j < m) :
      g ^ (E*j) * u ∈ pool t η (T^K) := by
    apply ht _ hu
    have hj' := Nat.lt_ceil.mp (lt_of_lt_of_le hj (min_le_right _ _))
    rw [Nat.cast_mul, mul_comm]
    exact ((lt_div_iff₀ (Nat.cast_pos.mpr hE)).mp hj').le
  have hs := fibre_pack g h₁ π (pool t η T) (pool t η (T^K)) a m
    (min_le_left _ _) hu A hA hfib
  have hv := (Nat.cast_le (α := ℝ)).mpr hs
  rw [Nat.cast_mul] at hv
  have hp₀ := logSize_pos hT
  have hm : 1 ≤ (P^(-ζ) + E/logSize T) * (m:ℝ) := pack_cost hp₀ hP hE hp
  have hx := mul_le_mul_of_nonneg_left (hv.trans (hd a))
    (by positivity : 0 ≤ P^(-ζ) + E/logSize T)
  exact (le_mul_of_one_le_left (by positivity) hm).trans (by linarith only [hx])


theorem Root.fibre_estimate (r : Root t) (hη : regular η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : ℕ) [NeZero E], 2 ∣ E →
    ∀ᶠ T : ℕ in atTop, ∀ (a : Orders.Label E) (I : Ideal O), I.IsPrime → I ≠ ⊥ →
      ∀ ζ : ℝ, (I.absNorm:ℝ)^ζ ≤ poweredOrder E I →
      ∀ A : Finset Expo, (∀ u ∈ A, u ∈ pool t η T ∧ labelMap E u = a) →
        (∀ u ∈ A, ∀ v ∈ A, residueUnit I u = residueUnit I v) →
      (A.card : ℝ) ≤ C * ((I.absNorm:ℝ)^(-(ζ/2)) + E/logSize T) *
        ((pool t η T).filter fun u => labelMap E u = a).card := by
  obtain ⟨C,hC,hc⟩ := r.fibre_for hη grow
  obtain ⟨D,hD,hd⟩ := r.fibre_for hη turn
  refine ⟨max C D, lt_max_of_lt_left hC,?_⟩
  intro E hE he
  have hq := labelMap_surjective E
  have hv (g : Expo) : labelMap E (g^E) = 1 :=
    (labelMap_eq_one_iff E he _).mpr ⟨_,rfl⟩
  filter_upwards [hc _ _ hq E (NeZero.pos E) (hv grow),hd _ _ hq E (NeZero.pos E) (hv turn),
    eventually_ge_atTop 2] with T hg hw hT a I hI hI₀ ζ hζ A ha hf
  have hp : 0 < (I.absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    ((Ideal.absNorm_ne_zero_iff I).mpr (Ideal.finiteQuotientOfFreeOfNeBot I hI₀)))
  have ht := logSize_pos hT
  rcases poweredOrder_pow_le_one_generator E he I hI hI₀ ζ hζ with hg'|hw'
  · exact (hg a _ (residueUnit I) _ _ hp hg' A ha hf).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (by positivity))
  · exact (hw a _ (residueUnit I) _ _ hp hw' A ha hf).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (by positivity))

theorem act_param_inj {z : Triple} (hz : z ≠ 0) :
    Function.Injective (fun u => act u z) := by
  obtain ⟨t,r⟩ := root_exists
  intro u v huv
  have hi : realPlaces t 0 z ≠ 0 := by
    rw [← map_zero (realPlaces t 0)]
    exact (r.places_inj _).ne hz
  apply r.place_inj 0
  have hv := congrArg (realPlaces t 0) huv
  change realPlaces t 0 (act u z) = realPlaces t 0 (act v z) at hv
  rw [r.act_place,r.act_place] at hv
  exact mul_right_cancel₀ hi hv

def satellites (t η : ℝ) (T : ℕ) (E : ℕ) (a : Orders.Label E) (z : Triple) : Finset Triple :=
  ((pool t η T).filter fun u => labelMap E u = a).image fun u => act u z

theorem satellites_eq (t η : ℝ) (T E : ℕ) (a : Orders.Label E) (z : Triple) :
    satellites t η T E a z =
      (Cell.packet (poolLabel (labelMap E)) (pool3 t η T) a).image (fun u => prod u z) := by
  rw [packet_eq,map_eq_image,image_image]
  rfl

theorem satellites_card (t η : ℝ) (T E : ℕ) (a : Orders.Label E) {z : Triple} (hz : z ≠ 0) :
    (satellites t η T E a z).card = ((pool t η T).filter fun u => labelMap E u = a).card :=
  card_image_of_injective _ (act_param_inj hz)

theorem satellites_mem {T : ℕ} {a : Orders.Label E} {z x : Triple} :
    x ∈ satellites t η T E a z ↔
    ∃ g ∈ pool t η T, labelMap E g = a ∧ act g z = x := by
  simp [satellites,and_assoc]

theorem act_res (I : Ideal O) (z : Triple) (u : Expo) :
    Ideal.Quotient.mk I (ofTriple (act u z)) =
      (residueUnit I u : O ⧸ I) * Ideal.Quotient.mk I (ofTriple z) := by
  rw [act_apply,ofTriple_mul,unitVec_eval,map_mul,residueUnit_val]

theorem Root.satellites_fibre (r : Root t) (hη : regular η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : ℕ) [NeZero E], 2 ∣ E →
    ∀ᶠ T : ℕ in atTop, ∀ (a : Orders.Label E) (I : Ideal O), I.IsPrime → I ≠ ⊥ →
      ∀ ζ : ℝ, (I.absNorm:ℝ)^ζ ≤ poweredOrder E I →
      ∀ z : Triple, ofTriple z ∉ I → ∀ v : O ⧸ I,
      (((satellites t η T E a z).filter fun x => Ideal.Quotient.mk I (ofTriple x) = v).card : ℝ)
       ≤ C * ((I.absNorm:ℝ)^(-(ζ/2)) + E/logSize T) * (satellites t η T E a z).card := by
  obtain ⟨C,hC,hc⟩ := r.fibre_estimate hη
  refine ⟨C,hC,fun E _ he => ?_⟩
  filter_upwards [hc E he] with T ht a I hI hI₀ ζ hζ z hz v
  let _ := hI
  have hz₀ : z ≠ 0 := by intro he; apply hz; simp [he]
  have hz' : Ideal.Quotient.mk I (ofTriple z) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hz
  rw [satellites_card _ _ _ _ _ hz₀,satellites,filter_image,
    card_image_of_injective _ (act_param_inj hz₀)]
  apply ht a I hI hI₀ ζ hζ
  · exact fun _ hu => mem_filter.mp (mem_filter.mp hu).1
  · intro u hu w hw
    have hh := (mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm
    rw [act_res,act_res] at hh
    exact Units.ext (mul_right_cancel₀ hz' hh)


theorem Root.satellites_many (r : Root t) (hη : regular η) (E : ℕ) [NeZero E] (K : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ (a : Orders.Label E) (z : Triple), z ≠ 0 →
    K * Real.log T ≤ (satellites t η T E a z).card := by
  let c := 4*(1-5*η)*η/(3*step t*depth t)
  have hc : 0 < c := by
    have := hη.1
    have := sub_pos.mpr hη.2
    have := r.step_pos
    have := r.depth_pos
    unfold c
    positivity
  let m := (Fintype.card (Orders.Label E):ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  apply eventually_all.mpr
  intro a
  have he := (r.packet_mass hη (labelMap_surjective E) a).eventually (lt_mem_nhds
    (half_lt_self hc))
  have hl := logSize_lim.eventually (eventually_ge_atTop (m * K / 3 / (c/2)))
  filter_upwards [he,hl,eventually_ge_atTop 2] with T ht hv hT z hz
  have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hc)).mp hv)
    (logSize_pos hT).le
  have hx := (lt_div_iff₀ (pow_pos (logSize_pos hT) 2)).mp ht
  rw [satellites_card _ _ _ _ _ hz]
  apply le_of_mul_le_mul_left _ hm
  unfold logSize at hu hx
  unfold m at hu ⊢
  linarith only [hu,hx]

theorem Root.satellites_short (r : Root t) (hη : regular η) (z : Triple) :
    ∀ᶠ T : ℕ in atTop, ∀ (E : ℕ) (a : Orders.Label E) (x : Triple),
    x ∈ satellites t η T E a z → ‖x‖ ≤ (T:ℝ) ^ (1-2*η) := by
  filter_upwards [r.pool_short hη z] with T ht E a x hx
  obtain ⟨g,hg,_,rfl⟩ := satellites_mem.mp hx
  exact ht g hg

theorem satellites_class (t η : ℝ) (T E : ℕ) (he : 2 ∣ E) (a : Orders.Label E)
    (z : Triple) (I : Ideal O) (hI : ∀ g : Expo, residueUnit I (g^E) = 1) :
    ∃ y : O, ∀ x ∈ satellites t η T E a z, Ideal.Quotient.mk I (ofTriple x) =
      Ideal.Quotient.mk I y := by
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective
    ((labelUnit E he I hI a : O ⧸ I) * Ideal.Quotient.mk I (ofTriple z))
  refine ⟨y,?_⟩
  intro x hx
  obtain ⟨u,_,hu,rfl⟩ := satellites_mem.mp hx
  rw [hy,act_res,←hu,labelUnit_apply]

theorem delta_cost {σ : ℝ} (hσ : σ < 2) (D : ℝ) (E : ℕ) :
    ∀ᶠ T : ℕ in atTop, D * ((E:ℝ)/logSize T) * (Real.log T)^(σ/2) ≤ 1 := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := ((tendsto_rpow_atTop (by linarith : 0 < 1-σ/2)).comp hl).eventually
    (eventually_ge_atTop (D*E/3))
  filter_upwards [he,hl.eventually (eventually_gt_atTop 0)] with T ht hT
  change 0 < Real.log T at hT
  change D*E/3 ≤ (Real.log T)^(1-σ/2) at ht
  rw [Real.rpow_sub hT,Real.rpow_one,le_div_iff₀ (by positivity)] at ht
  rw [logSize, ←mul_div_assoc,div_mul_eq_mul_div, div_le_one (by positivity)]
  linarith


/-- A packet of the actual physical shifts, with constants fixed before the exponent E.
The finite power cutoff of the sampling domain contributes the error term δ. -/
theorem Root.satellites_uniform (r : Root t) (hη : regular η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : ℕ) [NeZero E], 2 ∣ E →
    ∀ (ζ : ℝ), ζ < 4 → ∀ (z : Triple), z ≠ 0 → ∀ K : ℝ,
    ∀ᶠ T : ℕ in atTop, ∃ δ : ℝ, 0 ≤ δ ∧ δ*(Real.log T)^((ζ/2)/2) ≤ 1 ∧
      ∀ a : Orders.Label E,
      K * Real.log T ≤ (satellites t η T E a z).card ∧
      (∀ x ∈ satellites t η T E a z, ‖x‖ ≤ (T:ℝ)) ∧
      ∀ I : Ideal O, I.IsPrime → I ≠ ⊥ → ofTriple z ∉ I →
        (I.absNorm:ℝ)^ζ ≤ poweredOrder E I → ∀ v : O ⧸ I,
      (((satellites t η T E a z).filter fun x => Ideal.Quotient.mk I (ofTriple x) = v).card : ℝ)
       ≤ (C * (I.absNorm:ℝ)^(-(ζ/2)) + δ) * (satellites t η T E a z).card := by
  obtain ⟨C,hC,hc⟩ := r.satellites_fibre hη
  refine ⟨C,hC,?_⟩
  intro E hE he ζ hζ z hz K
  filter_upwards [hc E he,delta_cost (by linarith : ζ/2 < 2) C E,
    r.satellites_short hη z,r.satellites_many hη E K,eventually_ge_atTop 2]
    with T ht hd hu hk hT
  have hL := logSize_pos hT
  refine ⟨C * ((E:ℝ)/logSize T),by positivity,hd, fun a => ⟨hk a z hz,?_,?_⟩⟩
  · intro x hx
    refine (hu E a x hx).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ T by omega) : (1:ℝ) ≤ T)
      (by linarith [hη.1] : 1-2*η ≤ 1)).trans_eq (Real.rpow_one _)
  · intro I hp hi hzi hpow v
    have hh := ht a I hp hi ζ hpow z hzi v
    rwa [mul_add] at hh

end Cubic169.Fejer

end
end

section

/-! The integral modulus on which all unit exponents divisible by the chosen period are trivial. -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace Cubic169.Orders

open Cubic169.Field Cubic169.Fejer
open Cubic169.Supply (modulus modulus_ne)

def exponent (R : ℕ) : ℕ := (13 ^ 2 * 12) * Nat.lcmUpto R

theorem exponent_pos (R : ℕ) : 0 < exponent R :=
  Nat.mul_pos (by decide) (Nat.lcmUpto_pos R)

theorem exponent_even (R : ℕ) : 2 ∣ exponent R :=
  (show 2 ∣ 13 ^ 2 * 12 by decide).trans (dvd_mul_right _ _)

theorem dvd_exponent {R m : ℕ} (hm : 0 < m) (hle : m ≤ R) : m ∣ exponent R := by
  have hd : m ∣ Nat.lcmUpto R :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hm, hle⟩)
  exact hd.trans (dvd_mul_left _ _)

theorem exponent_log_linear {R : ℕ} (hR : 0 < R) :
    Real.log (exponent R : ℝ) ≤ (Real.log (13 ^ 2 * 12) + Real.log 4 + 4) * R := by
  have h := Chebyshev.psi_le_const_mul_self (show 0 ≤ (R : ℝ) by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hC : 0 ≤ Real.log (13 ^ 2 * 12) := Real.log_nonneg (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hR' hC
  rw [exponent, Nat.cast_mul, Real.log_mul (by norm_num) (by exact_mod_cast
    (Nat.lcmUpto_pos R).ne')]
  push_cast
  simpa only [show (13 : ℝ) ^ 2 * 12 = 2028 by norm_num, add_mul, one_mul, mul_one, add_assoc]
    using (add_le_add hmul h)

theorem exponent_log_quadratic :
    ∀ᶠ R : ℕ in atTop, Real.log (exponent R : ℝ) ≤ ((R : ℝ) ^ 2) := by
  filter_upwards [eventually_ge_atTop (⌈Real.log (13 ^ 2 * 12) + Real.log 4 + 4⌉₊),
    eventually_gt_atTop (0 : ℕ)] with R hR hR₀
  have hbound := (Nat.le_ceil _).trans (by exact_mod_cast hR :
    (⌈Real.log (13 ^ 2 * 12) + Real.log 4 + 4⌉₊ : ℝ) ≤ R)
  rw [pow_two]
  exact (exponent_log_linear hR₀).trans (mul_le_mul_of_nonneg_right hbound (by positivity))

theorem poweredOrder_span_dvd {E : ℕ} {I J : Ideal O} (hIJ : I ≤ J)
    (h : poweredOrder E I = 1) : poweredOrder E J = 1 := by
  rw [poweredOrder_eq_one_iff] at h ⊢
  intro u
  apply Units.ext
  change Ideal.Quotient.mk J (unitMap (u ^ E) : O) = Ideal.Quotient.mk J 1
  rw [Ideal.Quotient.eq]
  have hu : Ideal.Quotient.mk I (unitMap (u ^ E) : O) = Ideal.Quotient.mk I 1 :=
    congrArg (fun v : (O ⧸ I)ˣ => (v : O ⧸ I)) (h u)
  exact hIJ (Ideal.Quotient.eq.mp hu)

theorem poweredOrder_of_dvd {d E : ℕ} {I : Ideal O} (h : d ∣ E)
    (hd : poweredOrder d I = 1) : poweredOrder E I = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [poweredOrder_eq_one_iff] at hd ⊢
  intro u
  rw [pow_mul, map_pow, hd, one_pow]

theorem poweredOrder_one_when_card_sub_one_dvd (E : ℕ) {I : Ideal O} (hI : I.IsPrime)
    (hI₀ : I ≠ ⊥) (hd : I.absNorm - 1 ∣ E) : poweredOrder E I = 1 := by
  apply poweredOrder_of_dvd hd
  rw [poweredOrder_eq_one_iff, ← local_unit_card I hI hI₀]
  intro u
  rw [map_pow]
  exact pow_card_eq_one'

theorem poweredOrder_exponent_small (R : ℕ) {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥)
    (hP : I.absNorm ≤ R + 1) : poweredOrder (exponent R) I = 1 :=
  poweredOrder_one_when_card_sub_one_dvd _ hI hI₀ <|
    dvd_exponent (by have := prime_absNorm_ge_two hI hI₀; omega) (by omega)

theorem poweredOrder_iInf (E : ℕ) {ι : Type*} {s : Finset ι} {f : ι → Ideal O}
    (hf : ∀ i ∈ s, poweredOrder E (f i) = 1) :
    poweredOrder E (⨅ i ∈ s, f i) = 1 := by
  rw [poweredOrder_eq_one_iff]
  intro u
  apply Units.ext
  change Ideal.Quotient.mk _ (unitMap (u ^ E) : O) = Ideal.Quotient.mk _ 1
  rw [Ideal.Quotient.eq, Ideal.mem_iInf]
  intro i
  rw [Ideal.mem_iInf]
  intro hi
  apply Ideal.Quotient.eq.mp
  exact congrArg (fun v : (O ⧸ f i)ˣ => (v : O ⧸ f i))
    ((poweredOrder_eq_one_iff E (f i)).mp (hf i hi) u)

theorem poweredOrder_modulus_of_factors {p E : ℕ} (hp : p.Prime) (h₁₃ : p ≠ 13)
    (hlocal : ∀ I ∈ primesAbove p, poweredOrder E I = 1) :
    poweredOrder E (modulus p) = 1 := by
  have hc : (primesAbove p : Set (Ideal O)).Pairwise (fun I J => IsCoprime I J) := by
    intro I hI J hJ hne
    have hI' := (mem_primesAbove hp.pos).mp hI
    have hJ' := (mem_primesAbove hp.pos).mp hJ
    have hI₀ : I ≠ ⊥ := fun h => (Nat.cast_ne_zero.mpr hp.ne_zero : (p : O) ≠ 0)
      (by simpa only [h, Ideal.mem_bot] using hI'.2)
    have hJ₀ : J ≠ ⊥ := fun h => (Nat.cast_ne_zero.mpr hp.ne_zero : (p : O) ≠ 0)
      (by simpa only [h, Ideal.mem_bot] using hJ'.2)
    refine Ideal.coprime_of_no_prime_ge fun P hIP hJP hP => hne ?_
    exact ((hI'.1.isMaximal hI₀).eq_of_le hP.ne_top hIP).trans
      ((hJ'.1.isMaximal hJ₀).eq_of_le hP.ne_top hJP).symm
  have heq : (∏ I ∈ primesAbove p, I) = ⨅ I ∈ primesAbove p, I :=
    Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := id) hc
  rw [modulus_eq_prime_prod hp h₁₃, heq]
  exact poweredOrder_iInf E hlocal

theorem poweredOrder_thirteen : poweredOrder (13 ^ 2 * 12) (modulus 13) = 1 := by
  let I := modulus 13
  let R := O ⧸ I
  let q : O →+* R := Ideal.Quotient.mk I
  have hIt : I ≠ ⊤ := by
    intro h
    have hN := modulus_absNorm 13
    change I.absNorm = 13 ^ 3 at hN
    rw [h, Ideal.absNorm_eq_one_iff.mpr (rfl : (⊤ : Ideal O) = ⊤)] at hN
    norm_num at hN
  let _ : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr hIt
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h13 : (13 : R) = 0 := by
    have hm : q (13 : O) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    simpa only [map_ofNat] using hm
  let _ : CharP R 13 := (CharP.charP_iff_prime_eq_zero (R := R) (by decide)).mpr h13
  let x := q root
  have hpoly : (root - 9) ^ 3 = 13 * (-2 * root ^ 2 + 19 * root - 56) := by
    linear_combination root_cube
  have hnil : (x - 9) ^ 3 = 0 := by
    have hz := congrArg q hpoly
    simpa only [map_pow, map_sub, map_add, map_mul, map_neg, map_ofNat, h13, zero_mul] using hz
  have hnil' : (x - 9) ^ 13 = 0 := by
    rw [show 13 = 3 * 4 + 1 by decide, pow_succ, pow_mul, hnil]; simp
  have hx : x ^ 13 = (9 : R) ^ 13 := by
    rw [sub_pow_char] at hnil'
    exact sub_eq_zero.mp hnil'
  let castR : ZMod 13 →+* R := ZMod.castHom (dvd_refl 13) R
  have h9 : (9 : R) ^ (13 * 12) = 1 := by
    exact (by simpa only [map_pow, map_ofNat, map_one] using
      congrArg castR (by decide : (9 : ZMod 13) ^ (13 * 12) = 1))
  have h10 : (10 : R) ^ (13 * 12) = 1 := by
    exact (by simpa only [map_pow, map_ofNat, map_one] using
      congrArg castR (by decide : (10 : ZMod 13) ^ (13 * 12) = 1))
  have ht : x ^ (13 * 12) = 1 := by rw [pow_mul, hx, ← pow_mul, h9]
  have hg : (x + 1) ^ (13 * 12) = 1 := by
    rw [pow_mul, add_pow_char, hx, ← add_pow_char, show (9 : R) + 1 = 10 by ring, ← pow_mul, h10]
  have hE : 13 ^ 2 * 12 = (13 * 12) * 13 := by decide
  have hturn : residueUnit I (turn ^ (13 ^ 2 * 12)) = 1 := by
    apply Units.ext
    rw [map_pow, Units.val_pow_eq_pow_val, residueUnit_turn_val, hE, pow_mul]
    change (x ^ (13 * 12)) ^ 13 = 1
    rw [ht, one_pow]
  have hgrow : residueUnit I (grow ^ (13 ^ 2 * 12)) = 1 := by
    apply Units.ext
    rw [map_pow, Units.val_pow_eq_pow_val, residueUnit_grow_val, map_add, map_one, hE, pow_mul]
    change ((x + 1) ^ (13 * 12)) ^ 13 = 1
    rw [hg, one_pow]
  rw [poweredOrder_eq_one_iff]
  intro u
  let a := u.toAdd.1
  let b := u.toAdd.2.1
  let s := u.toAdd.2.2
  have hu : u = expo a b s := rfl
  rw [hu, expo_decomp, mul_pow, mul_pow, parity_pow_eq_one _ (by decide), mul_one, map_mul]
  have hcomm (z : Expo) (k : ℤ) (e : ℕ) : (z ^ k) ^ e = (z ^ e) ^ k := by
    rw [← zpow_natCast (z ^ k), ← zpow_mul, zpow_mul', zpow_natCast]
  rw [hcomm, hcomm, map_zpow, map_zpow, hgrow, hturn, one_zpow, one_zpow, one_mul]

theorem poweredOrder_exponent_thirteen (R : ℕ) :
    poweredOrder (exponent R) (modulus 13) = 1 :=
  poweredOrder_of_dvd (dvd_mul_right _ _) poweredOrder_thirteen

def periodPrimes (E : ℕ) : Finset ℕ :=
  ((Ideal.span {turnDifference E}).absNorm.primeFactors).filter
    (fun p => poweredOrder E (modulus p) = 1)

theorem mem_periodPrimes {p E : ℕ} (hE : 0 < E) :
    p ∈ periodPrimes E ↔ p.Prime ∧ poweredOrder E (modulus p) = 1 := by
  constructor
  · intro h
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors hp, he⟩
  · rintro ⟨hp, hpow⟩
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp, ?_, ?_⟩, hpow⟩
    · have he := (poweredOrder_eq_one_iff E (modulus p)).mp hpow turn
      have he' := congrArg (fun u : (O ⧸ modulus p)ˣ => (u : O ⧸ modulus p)) he
      change ((residueUnit (modulus p) (turn ^ E) : (O ⧸ modulus p)ˣ) : O ⧸ modulus p) = 1 at he'
      rw [map_pow, Units.val_pow_eq_pow_val, residueUnit_turn_val, ← turnU_val] at he'
      have hm : turnDifference E ∈ modulus p := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        simpa only [turnDifference, map_sub, map_pow, map_one] using sub_eq_zero.mpr he'
      have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
      rw [modulus_absNorm] at hd
      exact (dvd_pow_self p (by decide : 3 ≠ 0)).trans hd
    · exact Ideal.absNorm_eq_zero_iff.not.mpr
        (Ideal.span_singleton_eq_bot.not.mpr (turnDifference_ne_zero hE))

def unitModulus (E : ℕ) : ℕ := ∏ p ∈ periodPrimes E, p

theorem unitModulus_pos (E : ℕ) : 0 < unitModulus E := by
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

theorem modulus_prod {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    modulus (∏ p ∈ s, g p) = ∏ p ∈ s, modulus (g p) := by
  induction s using Finset.induction with
  | empty => simp [modulus]
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, modulus, Nat.cast_mul,
      ← Ideal.span_singleton_mul_span_singleton, ← modulus, ← modulus, ih]

theorem modulus_coprime_of_distinct_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : IsCoprime (modulus p) (modulus q) := by
  have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have hz : IsCoprime (p : ℤ) (q : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc)
  have hO : IsCoprime (p : O) (q : O) := by simpa using hz.intCast
  exact (Ideal.isCoprime_span_singleton_iff _ _).mpr hO

theorem unitModulus_modulus_eq_iInf (E : ℕ) :
    modulus (unitModulus E) = ⨅ p ∈ periodPrimes E, modulus p := by
  change modulus (∏ p ∈ periodPrimes E, id p) = ⨅ p ∈ periodPrimes E, modulus p
  rw [modulus_prod (periodPrimes E) id]
  change (∏ p ∈ periodPrimes E, modulus p) = ⨅ p ∈ periodPrimes E, modulus p
  apply Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := modulus)
  intro p hp q hq hne
  exact modulus_coprime_of_distinct_primes
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hne

theorem poweredOrder_unitModulus (E : ℕ) : poweredOrder E (modulus (unitModulus E)) = 1 := by
  rw [unitModulus_modulus_eq_iInf]
  exact poweredOrder_iInf E fun _ hp => (Finset.mem_filter.mp hp).2

def mainModulus (R : ℕ) : ℕ := unitModulus (exponent R)

theorem mainModulus_pos (R : ℕ) : 0 < mainModulus R := unitModulus_pos _

theorem poweredOrder_mainModulus (R : ℕ) :
    poweredOrder (exponent R) (modulus (mainModulus R)) = 1 :=
  poweredOrder_unitModulus _

theorem thirteen_dvd_mainModulus (R : ℕ) : 13 ∣ mainModulus R :=
  Finset.dvd_prod_of_mem id <| (mem_periodPrimes (exponent_pos R)).mpr
    ⟨by decide, poweredOrder_exponent_thirteen R⟩

theorem poweredOrder_exponent_one_iff_mem {R : ℕ} {I : Ideal O} (hI : I.IsPrime)
    (hI₀ : I ≠ ⊥) :
    poweredOrder (exponent R) I = 1 ↔ I ∈ primesAbove (mainModulus R) := by
  constructor
  · intro hpow
    obtain ⟨p, _, hp, hpI, _, _, _⟩ := prime_absNorm_data hI hI₀
    have hp' : poweredOrder (exponent R) (modulus p) = 1 := by
      by_cases h₁₃ : p = 13
      · rw [h₁₃]
        exact poweredOrder_exponent_thirteen R
      · apply poweredOrder_modulus_of_factors hp h₁₃
        exact poweredOrder_one_all_primeAbove hp ((mem_primesAbove hp.pos).mpr ⟨hI, hpI⟩) hpow
    have hmem := (mem_periodPrimes (exponent_pos R)).mpr ⟨hp, hp'⟩
    have hd : p ∣ mainModulus R := Finset.dvd_prod_of_mem id hmem
    exact (mem_primesAbove (mainModulus_pos R)).mpr
      ⟨hI, I.mem_of_dvd (Nat.cast_dvd_cast (α := O) hd) hpI⟩
  · intro h
    apply poweredOrder_span_dvd _ (poweredOrder_mainModulus R)
    exact (Ideal.span_singleton_le_iff_mem _).mpr ((mem_primesAbove (mainModulus_pos R)).mp h).2

theorem small_mem_primesAbove_mainModulus {R : ℕ} {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥)
    (hP : I.absNorm ≤ R + 1) : I ∈ primesAbove (mainModulus R) :=
  (poweredOrder_exponent_one_iff_mem hI hI₀).mp (poweredOrder_exponent_small R hI hI₀ hP)

def mainLabelUnit (R : ℕ) : Label (exponent R) →* (O ⧸ modulus (mainModulus R))ˣ :=
  labelUnit (exponent R) (exponent_even R) (modulus (mainModulus R))
    ((poweredOrder_eq_one_iff _ _).mp (poweredOrder_mainModulus R))

theorem modulus_absNorm_le_pow {E : ℕ} (hE : 0 < E) :
    (modulus (unitModulus E)).absNorm ≤ 2 ^ (18 * E) := by
  have h := (poweredOrder_eq_one_iff E _).mp (poweredOrder_unitModulus E) turn
  have hval := congrArg (fun v : (O ⧸ modulus (unitModulus E))ˣ => (v : O ⧸ modulus (unitModulus E))) h
  change ((residueUnit (modulus (unitModulus E)) (turn ^ E) : (O ⧸ modulus (unitModulus E))ˣ) :
    O ⧸ modulus (unitModulus E)) = 1 at hval
  rw [map_pow, Units.val_pow_eq_pow_val, residueUnit_turn_val, ← turnU_val] at hval
  have hm : turnDifference E ∈ modulus (unitModulus E) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [turnDifference, map_sub, map_pow, map_one] using sub_eq_zero.mpr hval
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  have hpos := Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
    (Ideal.span_singleton_eq_bot.not.mpr (turnDifference_ne_zero hE))
  exact (Nat.le_of_dvd hpos hd).trans (absNorm_turnDifference_le hE)

theorem modulus_log_absNorm_le {E : ℕ} (hE : 0 < E) :
    Real.log ((modulus (unitModulus E)).absNorm : ℝ) ≤ 18 * E * Real.log 2 := by
  have hp : 0 < ((modulus (unitModulus E)).absNorm : ℝ) := by
    rw [modulus_absNorm]
    exact_mod_cast pow_pos (unitModulus_pos E) (3 : ℕ)
  have h := Real.log_le_log hp (by exact_mod_cast modulus_absNorm_le_pow hE :
    ((modulus (unitModulus E)).absNorm : ℝ) ≤ (2 : ℝ) ^ (18 * E))
  simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] using h

theorem fixed_prime_divisor_mem_mainModulus {x : O} (hx : x ≠ 0)
    {R : ℕ} (hR : ((Algebra.norm ℤ x : ℤ)).natAbs ≤ R + 1)
    {I : Ideal O} (hI : I ∈ primeDivisors x) :
    I ∈ primesAbove (mainModulus R) := by
  obtain ⟨hIp, him⟩ := (mem_primeDivisors hx).mp hI
  have hI₀ : I ≠ ⊥ := fun h => hx (by simpa only [h, Ideal.mem_bot] using him)
  apply small_mem_primesAbove_mainModulus hIp hI₀
  have hpos := Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
    (Ideal.span_singleton_eq_bot.not.mpr hx)
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr him)
  rw [← Ideal.absNorm_span_singleton] at hR
  exact (Nat.le_of_dvd hpos hd).trans hR

end Cubic169.Orders

end
end
