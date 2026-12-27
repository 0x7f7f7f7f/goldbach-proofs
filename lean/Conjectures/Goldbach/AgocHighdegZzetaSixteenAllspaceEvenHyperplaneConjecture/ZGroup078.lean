import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup077

-- SPDX-License-Identifier: Apache-2.0

section
-- PigmentFocus
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


structure Focus (s : Gauge) (φ : O →+ G) (Δ : AddSubgroup O) (B C : ℝ)
    (U : Front.Batch) (z : O) (a : ℝ) (v : Ink G) : Prop where
  tame : Tame s φ Δ B C v
  low : ∀ l, Trial l → ∀ ξ, U.intensity φ z ξ ≤ a+s.d → |v (some l) ξ| ≤ C*s.error l

lemma Focus.mul (hv : Focus s φ Δ B C U z a v) (hw : Tame s φ Δ B D w) :
    Focus s φ Δ B (2*C*D) U z a (fun l ξ => v l ξ*w l ξ) := by
  refine ⟨hv.tame.mul hw,fun l hl ξ h => ?_⟩
  rw [abs_mul]
  have he := s.err l
  have hc := hv.tame.pos
  have hd := hw.pos
  refine (mul_le_mul (hv.low _ hl _ h) (hw.bound _ _) (abs_nonneg _) (by positivity)).trans ?_
  linarith only [mul_nonneg (mul_nonneg hc.le hd.le) he]

lemma Focus.mono (hv : Focus s φ Δ B C U z a v) (hc : C ≤ D) :
    Focus s φ Δ B D U z a v :=
  ⟨hv.tame.mono hc,fun l hl ξ h => (hv.low l hl ξ h).trans
    (mul_le_mul_of_nonneg_right hc (s.err l))⟩

lemma Gauge.focus (s : Gauge) (a : ℝ) (U : Front.Batch) (φ : O →+ G) (z : O)
    (hB : 0 ≤ B) (hU : Small U z Δ B) :
    Focus s φ Δ B (shadePrice s.n s.d) U z a (s.shade (a+s.d) U φ z) := by
  have ht := s.tame (a+s.d) U φ z hB hU
  refine ⟨ht,fun l hl χ h => ?_⟩
  rw [abs_of_nonneg (s.shade_range _ _ _ _ _ _).1]
  exact (s.quiet _ _ _ hl χ h).trans (le_mul_of_one_le_left (s.err _) ht.price)

def lensPrice (n : ℕ) (d : ℝ) (k : ℕ) := slipPrice n d k + k

lemma Gauge.slip_focus (s : Gauge) (P : Deck) (a : ℝ) (φ : O →+ G) (z : O) (k : ℕ)
    (hB : 0 ≤ B) (h : P.Readable z Δ B)
    (t : P.Ticket) {u : Oˣ} (hu : u = P.unit1 t ∨ u = P.unit2 t) :
    Focus s φ Δ B (lensPrice s.n s.d k) P.V (z*(u:O)) a (s.slip P a φ z k t) := by
  have ht := s.slip_tame P a φ z hB h k t
  refine ⟨ht.mono (le_add_of_nonneg_right (by positivity)),fun l hl χ hc => ?_⟩
  apply (s.slip_low P a φ z hl k t χ ?_).trans
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ht.pos.le) (s.err _)
  rcases hu with rfl|rfl
  · exact Or.inl hc
  exact Or.inr hc

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentRay
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


variable {N W b₀ : ℕ} [Fintype (Γ n)] [Fintype (Γ N)] {u : Oˣ}
  {v w : Ink (Γ n)} {F : Γ n → ℂ} {η R : ℝ}

lemma Focus.route (hv : Focus s (gridMap n) Δ B C U (z*(u:O)) a v)
    (hl : Trial l) (hs : Short N W z u) (he : sizeFits U 1 b₀)
    (hη : 64*b₀/N/s.d^2 ≤ η) (F : Γ n → ℂ) :
    ReadyRay (through (v (some l)) F) W z (frame N U 1 a) η
      ((C*s.error l)^2*sqVol F) u := by
  refine ⟨hs,Captured.mono ?_ hη le_rfl⟩
  refine frame_capture he s.gap ?_
  rw [mul_one]
  exact through_weak (hv.low l hl) F

def send (s : Gauge) (P : Deck) (a : ℝ) (z : O) (k : ℕ) (l : Tier)
    (w : Ink (Γ n)) (F : Γ n → ℂ) (t : P.Ticket) :=
  through (fun ξ => s.slip P a (gridMap n) z k t (some l) ξ * w (some l) ξ) F

def test (s : Gauge) (P : Deck) (a : ℝ) (z : O) (k : ℕ) (w : Ink G)
    (φ : O →+ G) : Ink G :=
  fun l ξ => s.ballot P a φ z k l ξ * w l ξ

lemma test_send (s : Gauge) (P : Deck) (a : ℝ) (z : O) (k : ℕ) (l : Tier)
    (w : Ink (Γ n)) (F : Γ n → ℂ) (x : Γ n) :
    through (test s P a z k w (gridMap n) (some l)) F x =
      𝔼 t, send s P a z k l w F t x := by
  unfold test Gauge.ballot
  simp only [vote_eq,expect_mul]
  exact through_avg (fun t ξ => s.slip P a (gridMap n) z k t (some l) ξ * w (some l) ξ) F x

lemma send_null {t : P.Ticket} (ht : t.2.1 = t.2.2)
    (s : Gauge) (a : ℝ) (z : O) (k : ℕ) (l : Tier)
    (w : Ink (Γ n)) (F : Γ n → ℂ) :
    send s P a z k l w F t = 0 := by
  funext x
  simp [send,through,wedgeInv,s.slip_zero P a (gridMap n) z ht]

lemma focus_send (hs : P.Readable (z*(u:O)) Δ B)
    (hw : Tame s (gridMap n) Δ B C w) (t : P.Ticket)
    (k : ℕ) (a : ℝ) {y : Oˣ} (hy : y = P.unit1 t ∨ y = P.unit2 t) :
    Focus s (gridMap n) Δ B (2*lensPrice s.n s.d k*C) P.V (z*↑(u*y)) a
      (fun l ξ => s.slip P a (gridMap n) (z*u) k t l ξ * w l ξ) := by
  rw [Units.val_mul,← mul_assoc]
  exact (s.slip_focus _ _ _ _ k hw.scale hs t hy).mul hw

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentPath
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


variable {N W b₀ : ℕ} [Fintype (Γ n)] [Fintype (Γ N)] {u : Oˣ}
  {v w : Ink (Γ n)} {F : Γ n → ℂ} {η R : ℝ}

def Carries (s : Gauge) (φ : O →+ G) (Δ : AddSubgroup O) (B C : ℝ)
    (P : Deck) (a : ℝ) (z : O) (k : ℕ) (v : Ink G) :=
  ∃ w : Ink G, Tame s φ Δ B C w ∧ v = test s P a z k w φ

lemma Carries.mono {v : Ink G} (h : Carries s φ Δ B C P a z k v) (hc : C ≤ D) :
    Carries s φ Δ B D P a z k v := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨_,hw.mono hc,rfl⟩

lemma Carries.mul {v w : Ink G} (h : Carries s φ Δ B C P a z k v)
    (hw : Tame s φ Δ B D w) :
    Carries s φ Δ B (2*C*D) P a z k (fun l ξ => v l ξ*w l ξ) := by
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨_,hf.mul hw,by funext l ξ; exact mul_assoc ..⟩

set_option maxHeartbeats 450000 in
theorem Carries.send (h : Carries s (gridMap n) Δ B C P a (z*(u:O)) k v)
    (hl : Trial l) (hP : P.Readable (z*(u:O)) Δ B) (hS : Spaced P.S τ)
    (hs : ∀ i j, Short N W z (u*P.scale i j)) (he : sizeFits P.V 1 b₀)
    (hη : 64*b₀/N/s.d^2 ≤ η) (hf : Bounded F 1)
    (hc : 2*lensPrice s.n s.d k*C ≤ D) :
    Routed (through (v (some l)) F) W z (frame N P.V 1 a) τ η
      ((D*s.error l)^2*sqVol F) (D^2*sqVol F) (exp (D*s.cost l)) := by
  obtain ⟨w,hw,rfl⟩ := h
  refine ⟨P.Ticket,inferInstance,inferInstance,Palette.send s P a _ k l w F,
    test_send s P a _ k l w F,?_⟩
  intro t
  by_cases ht : t.2.1 = t.2.2
  · exact Or.inl (send_null ht ..)
  have h₁ := (focus_send hP hw t k a (Or.inl rfl)).mono hc
  have h₂ := (focus_send hP hw t k a (Or.inr rfl)).mono hc
  refine Or.inr ⟨h₁.tame.weight (hl.good s) hf,h₁.tame.mass _ F,
    u*P.unit1 t,u*P.unit2 t,?_,h₁.route hl (hs _ _) he hη F,h₂.route hl (hs _ _) he hη F⟩
  rw [unitLog_mul,unitLog_mul,add_sub_add_left_eq_sub]
  exact hS.mul _ ht

end
end Sixteen.Front.Bridge.Palette

end

section
-- Panel
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


abbrev Lane := Bool × Bool
abbrev Suite := Lane → Deck
def tower (J : Suite) := J (true,true)
abbrev Center (J : Suite) := (tower J).W.I × (tower J).S.I

variable {p : ProductData} {J : Suite} {q : ProductData.Tariff p} {f g : ℝ}

structure SetUp (s : Gauge) (p : ProductData) (k : ℕ) : Prop where
  step : 8*s.d ≤ p.mesh
  room : 8*s.d ≤ p.θ
  slack : s.slack ≤ s.d
  vote : (1-s.d^2/2)^k ≤ s.d

lemma SetUp.tiny (h : SetUp s p k) : s.d ≤ 1/10000 := by
  linarith only [h.step,p.hm,p.ms]

structure Sampled (s : Gauge) (J : Suite) (U : Front.Batch) (τ : ℝ) : Prop where
  accurate : ∀ j, (J j).Accurate U s.d τ

structure Readings (J : Suite) (U : Front.Batch) (z : O) (Δ : AddSubgroup O) (B : ℝ) :
    Prop where
  pos : 0 ≤ B
  full : Small U z Δ B
  views : ∀ j, (J j).Readable z Δ B

structure Registered (s : Gauge) (φ : O →+ G) (Δ : AddSubgroup O) (B C : ℝ)
    (J : Suite) (U : Front.Batch) (z : O) (k : ℕ) (f g : ℝ) (v : Ink G) : Prop where
  tame : Tame s φ Δ B C v
  supported : ∀ ξ, v none ξ ≠ 0 → f ≤ U.intensity φ z ξ
  lanes : ∀ j, Carries s φ Δ B C (J j) g z k v

lemma Registered.mono (h : Registered s φ Δ B C J U z k f g v) (hc : C ≤ D) :
    Registered s φ Δ B D J U z k f g v :=
  ⟨h.tame.mono hc,h.supported,fun j => (h.lanes j).mono hc⟩

lemma Registered.mul (h : Registered s φ Δ B C J U z k f g v) (hw : Tame s φ Δ B D w) :
    Registered s φ Δ B (2*C*D) J U z k f g (fun l ξ => v l ξ*w l ξ) :=
  ⟨h.tame.mul hw,fun ξ hξ => h.supported ξ (left_ne_zero_of_mul hξ),
    fun j => (h.lanes j).mul hw⟩

def panelPrice (n : ℕ) (d : ℝ) (k : ℕ) :=
  2*shadePrice n d*(2*ballotPrice n d k)^4

def panel (s : Gauge) (J : Suite) (U : Front.Batch) (z : O) (k : ℕ)
    (f g : ℝ) (φ : O →+ G) : Ink G :=
  fun l ξ => s.shade f U φ z l ξ * ∏ j, s.ballot (J j) g φ z k l ξ

end
end Sixteen.Front.Bridge.Palette

end

section
-- PanelBasic
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}
variable {p : ProductData} {J : Suite} {q : ProductData.Tariff p} {f g : ℝ}


lemma unit_prod {I : Type} {f : I → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    (S : Finset I) : (∏ i ∈ S, f i) ∈ Set.Icc (0:ℝ) 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [prod_insert hi]; exact unit_mul (hf _) ih

lemma missing {x y d e : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (h : 1-x ≤ d) (k : 1-y ≤ e) :
    1-x*y ≤ d+e := by
  linarith only [h,k,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

lemma prod_missing {I : Type} {f : I → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    (S : Finset I) (h : ∀ i, 1-f i ≤ d) : 1-(∏ i ∈ S, f i) ≤ S.card*d := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact (missing (hf i).2 (unit_prod hf S).2 (h i) ih).trans_eq (by ring)

lemma panel_range (s : Gauge) (J : Suite) (U : Front.Batch) (z : O) (k : ℕ)
    (f g : ℝ) (φ : O →+ G) : UnitCost (panel s J U z k f g φ) :=
  fun l ξ => unit_mul (s.shade_range _ _ _ _ _ _)
    (unit_prod (fun j => s.ballot_range _ _ _ _ _ _ _) _)

lemma panel_live {ξ : AddChar G ℂ} (h : panel s J U z k f g φ none ξ ≠ 0) :
    f ≤ U.intensity φ z ξ := (s.live _ _ _ _ _ (left_ne_zero_of_mul h)).le

lemma panel_full (hs : SetUp s p k) (hJ : Sampled s J U τ)
    (hg : 0 ≤ g) {ξ : AddChar G ℂ} (hf : f+3*s.d ≤ U.intensity φ z ξ)
    (h : g+6*s.d ≤ U.intensity φ z ξ) :
    1-panel s J U z k f g φ none ξ ≤ 5*s.d := by
  have hv (j : Lane) := s.ballot_range (J j) g φ z k none ξ
  have hw (j : Lane) := (s.ballot_high (J j) g φ z (hJ.accurate j) hg hs.slack k ξ h).trans hs.vote
  have ht := prod_missing hv univ hw
  rw [card_univ,show Fintype.card Lane = 4 by decide,Nat.cast_ofNat] at ht
  exact (missing (s.shade_range f U φ z none ξ).2 (unit_prod hv univ).2
    ((s.full f U φ z ξ hf).trans hs.slack) ht).trans_eq (by ring)

end
end Sixteen.Front.Bridge.Palette

end

section
-- PanelRoute
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}
variable {p : ProductData} {J : Suite} {q : ProductData.Tariff p} {f g : ℝ}


lemma Readings.registered (h : Readings J U z Δ B) (s : Gauge) (φ : O →+ G)
    (k : ℕ) (f g : ℝ) :
    Registered s φ Δ B (panelPrice s.n s.d k) J U z k f g (panel s J U z k f g φ) := by
  let b (j : Lane) := s.ballot (J j) g φ z k
  have hv (j : Lane) : Tame s φ Δ B (ballotPrice s.n s.d k) (b j) :=
    s.ballot_tame _ _ _ _ h.pos (h.views j) k
  have hh (S : Finset Lane) : Tame s φ Δ B (panelPrice s.n s.d k)
      (fun l ξ => s.shade f U φ z l ξ * ∏ j ∈ S, b j l ξ) := by
    refine (s.tame _ _ _ _ h.pos h.full).mul
      (Tame.prod_le h.pos (hv (true,true)).price hv S ?_)
    exact (card_le_univ S).trans (by decide)
  refine ⟨hh univ,fun _ => panel_live,fun j => ⟨_,hh (univ.erase j),?_⟩⟩
  funext l ξ
  change s.shade f U φ z l ξ * ∏ i, b i l ξ =
    b j l ξ * (s.shade f U φ z l ξ * ∏ i ∈ univ.erase j, b i l ξ)
  rw [← mul_prod_erase univ (fun i => b i l ξ) (mem_univ j),mul_left_comm]

lemma Readings.point (h : Readings J U z Δ B) (r : Center J) :
    Small (tower J).V (z*((tower J).scale r.1 r.2:O)) Δ B :=
  h.views (true,true) _ _

lemma Readings.tower (h : Readings J U z Δ B) : (tower J).Readable z Δ B := h.views _

lemma Sampled.tower (h : Sampled s J U τ) : (tower J).Accurate U s.d τ := h.accurate _

lemma Registered.above {θ : ℝ} (h : Registered s φ Δ B C J U z k f g v) (ht : 2*θ ≤ f) :
    Mesh.above U φ z θ (v none) := fun ξ hh => ht.trans (h.supported ξ hh)

lemma Registered.weak (h : Registered s φ Δ B C J U z k f g v) (hl : Trial l)
    (F : G → ℂ) : Weak (through (v (some l)) F) U φ z f ((C*s.error l)^2*sqVol F) := by
  unfold Weak
  rw [sqVol,← fiber_fourier_parseval,mul_expect]
  refine expect_le_expect fun ξ _ => ?_
  split
  · rename_i he
    have h₀ : v none ξ = 0 := not_ne_iff.mp (fun hx => he.not_ge (h.supported ξ hx))
    have hc := h.tame.close _ (hl.good _) ξ
    rw [h₀,zero_sub,abs_neg] at hc
    rw [through_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hc 2) (sq_nonneg _)
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

end
end Sixteen.Front.Bridge.Palette

end

section
-- PanelPivot
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}
variable {p : ProductData} {J : Suite} {q : ProductData.Tariff p} {f g : ℝ}


def raisedAt (p : ProductData) : ℝ := 1/8+p.θ/2

def sideAt : ℝ := 8/100

def overlayPrice (n : ℕ) (d : ℝ) (k : ℕ) :=
  1+2*(1+ballotPrice n d k)*(1+shadePrice n d)

def lanePrice (n : ℕ) (d : ℝ) (k : ℕ) :=
  2*panelPrice n d k*overlayPrice n d k

lemma unit_flip {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 1-x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

namespace Gauge
variable (s : Gauge) (p : ProductData) (J : Suite) (U : Front.Batch)
  (z : O) (k : ℕ) (r : Center J) (x : ℝ) (φ : O →+ G)

def raised := s.ballot (tower J) (raisedAt p) φ z k
def side := s.shade (sideAt+s.d) (tower J).V φ (z*((tower J).scale r.1 r.2:O))
def pivot : Ink G := fun l ξ => 1-(1-s.raised p J z k φ l ξ)*(1-s.side J z r φ l ξ)
def overlay : Ink G := if p.critical x then s.pivot p J z k r φ else fun _ _ => 1

def lane : Ink G := fun l ξ =>
  panel s J U z k x (x-6*s.d) φ l ξ * s.overlay p J z k r x φ l ξ

lemma raised_range : UnitCost (s.raised p J z k φ) := s.ballot_range _ _ _ _ _
lemma side_range : UnitCost (s.side J z r φ) := s.shade_range _ _ _ _

lemma pivot_range : UnitCost (s.pivot p J z k r φ) := fun l ξ =>
  unit_flip (unit_mul (unit_flip (s.raised_range p J z k φ l ξ))
    (unit_flip (s.side_range J z r φ l ξ)))

lemma overlay_range : UnitCost (s.overlay p J z k r x φ) := by
  unfold overlay
  split
  · exact s.pivot_range _ _ _ _ _ _
  exact fun _ _ => ⟨zero_le_one,le_rfl⟩

lemma lane_range : UnitCost (s.lane p J U z k r x φ) := fun l ξ =>
  unit_mul (panel_range s J U z k x _ φ l ξ) (s.overlay_range p J z k r x φ l ξ)

lemma lane_live {ξ : AddChar G ℂ} (h : s.lane p J U z k r x φ none ξ ≠ 0) :
    x ≤ U.intensity φ z ξ := panel_live (left_ne_zero_of_mul h)

end Gauge

end
end Sixteen.Front.Bridge.Palette

end

section
-- PanelCost
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}
variable {p : ProductData} {J : Suite} {q : ProductData.Tariff p} {f g : ℝ}


namespace Readings
variable (h : Readings J U z Δ B) (s : Gauge) (p : ProductData) (k : ℕ)
  (r : Center J) (x : ℝ) (φ : O →+ G)
include h

lemma raised : Tame s φ Δ B (ballotPrice s.n s.d k) (s.raised p J z k φ) :=
  s.ballot_tame _ _ _ _ h.pos h.tower k

lemma side :
    Focus s φ Δ B (shadePrice s.n s.d) (Palette.tower J).V
      (z*((Palette.tower J).scale r.1 r.2:O)) sideAt (s.side J z r φ) :=
  s.focus _ _ _ _ h.pos (h.point r)

lemma overlay : Tame s φ Δ B (overlayPrice s.n s.d k) (s.overlay p J z k r x φ) := by
  have ht : Tame s φ Δ B (overlayPrice s.n s.d k) (s.pivot p J z k r φ) :=
    ((h.raised s p k φ).flip.mul (h.side s r φ).tame.flip).flip
  unfold Gauge.overlay
  split
  · exact ht
  exact Tame.const s φ Δ h.pos ht.price (abs_one.le.trans ht.price)

lemma lane :
    Registered s φ Δ B (lanePrice s.n s.d k) J U z k x (x-6*s.d)
      (s.lane p J U z k r x φ) :=
  (h.registered s φ k _ _).mul (h.overlay s p k r x φ)

end Readings

lemma pivot_large (s : Gauge) (p : ProductData) (J : Suite) (z : O) (k : ℕ)
    (r : Center J) (φ : O →+ G) (l : Option Tier) (ξ : AddChar G ℂ) :
    s.raised p J z k φ l ξ ≤ s.pivot p J z k r φ l ξ ∧
    s.side J z r φ l ξ ≤ s.pivot p J z k r φ l ξ := by
  have hy := unit_flip (s.raised_range p J z k φ l ξ)
  have hx := unit_flip (s.side_range J z r φ l ξ)
  unfold Gauge.pivot
  constructor
  · linarith only [mul_le_of_le_one_right hy.1 hx.2]
  linarith only [mul_le_of_le_one_left hx.1 hy.2]

end
end Sixteen.Front.Bridge.Palette

end

section
-- PanelFull
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}
variable {p : ProductData} {J : Suite} {q : ProductData.Tariff p} {f g : ℝ}


namespace SetUp
variable (hs : SetUp s p k) (hJ : Sampled s J U τ) {ξ : AddChar G ℂ}
include hs hJ

lemma basic (hx : p.feeMin ≤ x) (hy : x+p.mesh ≤ U.intensity φ z ξ) :
    1-panel s J U z k x (x-6*s.d) φ none ξ ≤ 5*s.d := by
  refine panel_full hs hJ ?_ ?_ ?_ <;>
    linarith only [hx,hy,hs.step,s.gap,p.hm]

lemma gated (hx : p.feeMin ≤ x) (ξ : AddChar G ℂ) :
    p.Gated x (U.intensity φ z ξ) (panel s J U z k x (x-6*s.d) φ none ξ) := by
  refine ⟨panel_range _ _ _ _ _ _ _ _ _ _,fun h => panel_live h,fun h => ?_⟩
  linarith only [hs.basic hJ hx h,s.gap,hs.step]

lemma lane (hx : p.feeMin ≤ x) (hy : x+p.mesh ≤ U.intensity φ z ξ)
    (r : Center J) (h : 1-s.overlay p J z k r x φ none ξ ≤ s.d) :
    1-p.mesh ≤ s.lane p J U z k r x φ none ξ := by
  have he := missing (panel_range s J U z k x (x-6*s.d) φ none ξ).2
    (s.overlay_range p J z k r x φ none ξ).2 (hs.basic hJ hx hy) h
  unfold Gauge.lane
  linarith only [he,s.gap,hs.step]

lemma regular (hx : p.feeMin ≤ x) (hy : x+p.mesh ≤ U.intensity φ z ξ)
    (r : Center J) (hc : ¬p.critical x) : 1-p.mesh ≤ s.lane p J U z k r x φ none ξ := by
  apply hs.lane hJ hx hy r
  simp only [Gauge.overlay,ite_eq_right hc,sub_self]
  exact s.gap.le

omit hJ in
lemma raised_high (i : (tower J).W.I) (j : (tower J).S.I)
    (h : 1/8+p.θ ≤ (tower J).V.intensity φ (z*((tower J).scale i j:O)) ξ) :
    1/2 ≤ s.localAt (tower J) (raisedAt p) φ z i j none ξ := by
  have ht := s.full (raisedAt p+s.d) (tower J).V φ (z*((tower J).scale i j:O)) ξ
    (by unfold raisedAt; linarith only [hs.room,h])
  unfold Gauge.localAt
  linarith only [ht,hs.slack,hs.tiny]

omit hJ in
lemma side_high (r : Center J)
    (h : 1/10 ≤ (tower J).V.intensity φ (z*((tower J).scale r.1 r.2:O)) ξ) :
    1-s.side J z r φ none ξ ≤ s.d :=
  (s.full _ _ _ _ _ (by unfold sideAt; linarith only [hs.tiny,h])).trans hs.slack

end SetUp

end
end Sixteen.Front.Bridge.Palette

end

section
-- PanelRounds
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}
variable {p : ProductData} {J : Suite} {q : ProductData.Tariff p} {f g : ℝ}


namespace SetUp
variable (hs : SetUp s p k) (hJ : Sampled s J U τ) {ξ : AddChar G ℂ}
include hs hJ

lemma pivot (hx : p.feeMin ≤ x) (hc : p.critical x)
    (hy : x+p.mesh ≤ U.intensity φ z ξ) :
    (𝔼 r : Center J, p.missed (s.lane p J U z k r x φ none ξ)) ≤ 200*p.θ := by
  have h₁ : s.d ≤ p.θ := by linarith only [s.gap,hs.room]
  have h₂ : x ≤ U.intensity φ z ξ := by linarith only [hy,p.hp]
  have hh (r : Center J) :
      1-s.pivot p J z k r φ none ξ ≤ s.d → 1-p.mesh ≤ s.lane p J U z k r x φ none ξ := by
    intro h
    apply hs.lane hJ hx hy r
    simpa only [Gauge.overlay,ite_eq_left hc]
  refine ProductData.pivot_deck (b:=k)
    (w:=fun i j => s.localAt (tower J) (raisedAt p) φ z i j none ξ)
    hJ.tower s.gap h₁ hc h₂ (fun i j => s.local_range _ _ _ _ _ _ _ _)
    (fun i j h => hs.raised_high _ _ h) (fun r h => hh r ?_) (fun h r => hh r ?_)
  · exact (sub_le_sub_left (pivot_large s p J z k r φ none ξ).2 _).trans
      (hs.side_high r h)
  exact (sub_le_sub_left (pivot_large s p J z k r φ none ξ).1 _).trans (h.trans hs.vote)

theorem rounds (q : p.Tariff) (ξ : AddChar G ℂ) (z : O) (φ : O →+ G) :
    ProductData.Rounds q (U.intensity φ z ξ)
      (fun r i => s.lane p J U z k r (q.x i) φ none ξ) :=
  ⟨fun r i => s.lane_range _ _ _ _ _ _ _ _ _ _,
   fun r i h => s.lane_live _ _ _ _ _ _ _ _ h,
   fun r i hc hy => hs.regular hJ (q.lower i) hy r hc,
   fun i hc hy => hs.pivot hJ (q.lower i) hc hy⟩

end SetUp

end
end Sixteen.Front.Bridge.Palette

end

section
-- PanelMarked
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}
variable {p : ProductData} {J : Suite} {q : ProductData.Tariff p} {f g : ℝ}


structure Marked (s : Gauge) (φ : O →+ G) (Δ : AddSubgroup O) (B C : ℝ) (p : ProductData)
    (J : Suite) (U : Front.Batch) (z : O) (k : ℕ) (r : Center J) (x : ℝ) (v : Ink G) : Prop where
  reg : Registered s φ Δ B C J U z k x (x-6*s.d) v
  cross : p.critical x → ∃ w₁ w₂ : Ink G, (∀ l ξ, v l ξ = w₁ l ξ+w₂ l ξ) ∧
    Carries s φ Δ B C (tower J) (raisedAt p) z k w₁ ∧
    Registered s φ Δ B C J U z k x (x-6*s.d) w₂ ∧
    Focus s φ Δ B C (tower J).V (z*((tower J).scale r.1 r.2:O)) sideAt w₂

variable {r₀ : Center J}

lemma Marked.mono (h : Marked s φ Δ B C p J U z k r₀ x v) (hc : C ≤ D) :
    Marked s φ Δ B D p J U z k r₀ x v := by
  refine ⟨h.reg.mono hc,fun hx => ?_⟩
  obtain ⟨w₁,w₂,he,h₁,h₂,h₃⟩ := h.cross hx
  exact ⟨_,_,he,h₁.mono hc,h₂.mono hc,h₃.mono hc⟩

def tint (v w : Ink G) : Ink G := fun l ξ => v l ξ*w l ξ

lemma Marked.mul (h : Marked s φ Δ B C p J U z k r₀ x v) (hw : Tame s φ Δ B D w) :
    Marked s φ Δ B (2*C*D) p J U z k r₀ x (tint v w) := by
  refine ⟨h.reg.mul hw,fun hx => ?_⟩
  obtain ⟨w₁,w₂,he,h₁,h₂,h₃⟩ := h.cross hx
  refine ⟨tint w₁ w,tint w₂ w,?_,h₁.mul hw,h₂.mul hw,h₃.mul hw⟩
  exact fun l ξ => by rw [tint,tint,tint,he,add_mul]

lemma Marked.priced (h : Marked s φ Δ B C p J U z k r₀ x v)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Marked s φ Δ B (2*C*1) p J U z k r₀ x (fun l ξ => a*v l ξ) := by
  convert h.mul (Tame.const s φ Δ h.reg.tame.scale le_rfl
    ((abs_of_nonneg ha).trans_le ha')) using 1
  funext l ξ
  exact mul_comm _ _

end
end Sixteen.Front.Bridge.Palette

end

section
-- PanelSplit
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}
variable {p : ProductData} {J : Suite} {q : ProductData.Tariff p} {f g : ℝ}


lemma charges {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ≤ 2*x*(1+2*(1+y)*(1+z)) ∧
    2*(2*x*(1+y))*z ≤ 2*x*(1+2*(1+y)*(1+z)) := by
  constructor <;> linarith only [hx,mul_pos hx hy,mul_pos hx hz,mul_pos (mul_pos hx hy) hz]

set_option maxHeartbeats 600000 in
lemma Readings.marked (h : Readings J U z Δ B) (s : Gauge) (p : ProductData)
    (k : ℕ) (r : Center J) (x : ℝ) (φ : O →+ G) :
    Marked s φ Δ B (lanePrice s.n s.d k) p J U z k r x (s.lane p J U z k r x φ) := by
  refine ⟨h.lane ..,fun hc => ?_⟩
  let v := panel s J U z k x (x-6*s.d) φ
  let b := s.raised p J z k φ
  let d := s.side J z r φ
  have hv := h.registered s φ k x (x-6*s.d)
  have hb := h.raised s p k φ
  have hd := h.side s r φ
  obtain ⟨h₁,h₂⟩ := charges hv.tame.pos hb.pos hd.tame.pos
  refine ⟨tint b v,fun l ξ => v l ξ*(1-b l ξ)*d l ξ,?_,
    ⟨v,hv.tame.mono h₁,rfl⟩,((hv.mul hb.flip).mul hd.tame).mono h₂,?_⟩
  · intro l ξ
    simp only [Gauge.lane,Gauge.overlay,ite_eq_left hc,Gauge.pivot,tint,v,b,d]
    ring
  have he : (fun l ξ => v l ξ*(1-b l ξ)*d l ξ) =
      (fun l ξ => d l ξ*(v l ξ*(1-b l ξ))) := by funext l ξ; exact mul_comm _ _
  rw [he]
  exact (hd.mul (hv.tame.mul hb.flip)).mono ((show 2*shadePrice s.n s.d *
    (2*panelPrice s.n s.d k*(1+ballotPrice s.n s.d k)) =
    2*(2*panelPrice s.n s.d k*(1+ballotPrice s.n s.d k))*shadePrice s.n s.d
      by ring).trans_le h₂)

lemma Readings.crown {r : Center J} (h : Readings J U z Δ B) (s : Gauge) (p : ProductData)
    (k : ℕ) (φ : O →+ G) :
    Marked s φ Δ B (panelPrice s.n s.d k) p J U z k r p.crown
      (panel s J U z k p.crown (p.crown-6*s.d) φ) := by
  refine ⟨h.registered ..,fun hc => False.elim ?_⟩
  have h' := hc.2
  unfold ProductData.crown at h'
  linarith only [h',p.small,p.theta_tiny]

end
end Sixteen.Front.Bridge.Palette

end

section
-- PanelGrade
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}
variable {p : ProductData} {J : Suite} {q : ProductData.Tariff p} {f g : ℝ}


def gradePrice (n : ℕ) (d : ℝ) (k m : ℕ) :=
  let L := lanePrice n d k
  2*(2*L*(2*(1+L))^(m+1))*1

def grade (s : Gauge) (q : ProductData.Tariff p) (J : Suite)
    (U : Front.Batch) (z : O) (k : ℕ) (r : Center J) (φ : O →+ G) (i : q.Index) : Ink G :=
  fun l ξ => q.pay i * stagger (fun j => s.lane p J U z k r (q.x j) φ l ξ) i

def crest (s : Gauge) (p : ProductData) (J : Suite)
    (U : Front.Batch) (z : O) (k : ℕ) (φ : O →+ G) : Ink G :=
  fun l ξ => p.crown * panel s J U z k p.crown (p.crown-6*s.d) φ l ξ

lemma Readings.grade (h : Readings J U z Δ B) (s : Gauge) (q : p.Tariff)
    (k : ℕ) (r : Center J) (φ : O →+ G) (i : q.Index) :
    Marked s φ Δ B (gradePrice s.n s.d k q.N) p J U z k r (q.x i)
      (Palette.grade s q J U z k r φ i) := by
  have hh (j : q.Index) := h.marked s p k r (q.x j) φ
  have ht := Tame.prod_le (k:=q.N+1) h.pos (hh i).reg.tame.flip.price
    (fun j => (hh j).reg.tame.flip) (univ.filter fun j => j < i)
    ((card_le_univ _).trans (by simp [ProductData.Tariff.Index]))
  exact ((hh i).mul ht).priced (q.low i) (q.high i)

lemma Readings.crest {r : Center J} (h : Readings J U z Δ B) (s : Gauge) (p : ProductData)
    (k : ℕ) (φ : O →+ G) :
    Marked s φ Δ B (2*panelPrice s.n s.d k*1) p J U z k r p.crown
      (Palette.crest s p J U z k φ) :=
  (h.crown s p k φ).priced p.crown_pos.le p.crown_top

variable [Fintype (Γ n)]

def SetUp.board (hs : SetUp s p k) (hJ : Sampled s J U τ) (q : p.Tariff)
    (z : O) (r : Center J) :
    ProductData.Board q (U.intensity (gridMap n) z) where
  f ξ i := s.lane p J U z k r (q.x i) (gridMap n) none ξ
  v ξ := panel s J U z k p.crown (p.crown-6*s.d) (gridMap n) none ξ
  gates ξ i := s.lane_range _ _ _ _ _ _ _ _ _ _
  peak _ := hs.gated hJ p.crown_high _

lemma SetUp.pick (hs : SetUp s p k) (hJ : Sampled s J U τ) (q : p.Tariff)
    (z : O) (F : Γ n → ℂ) :
    ∃ r, (hs.board hJ q z r).Earned F :=
  ProductData.Board.select (fun ξ => hs.rounds hJ q ξ z (gridMap n))
    (fun _ => Batch.intensity_le _ _ _ _) F

end
end Sixteen.Front.Bridge.Palette

end
