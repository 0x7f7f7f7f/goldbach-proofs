import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.MarkedBound
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.EndpointLoss
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ProjectScreen
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.DrawLaw
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.PrimeReplacement
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SpectralLink
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.GraphTransfer
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! Sieve comparison for the measured layers on one residue class. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

open Edge Supply Quartic5.Field Orders
open Desieve (rounds)

variable {T : ℕ} {M : Level} {N E R : ℕ} {z : Quad} {t η ζ a u δ κ V c D K₀ K B C ε H₀ : ℝ}
  {l : Layers u δ}


/-- The Selberg comparison, before choosing the detectors and their physical realizations. -/
def Compared (R T : ℕ) (M : Level) (N : ℕ) [NeZero N] [DecidableEq (Residue.Ring M)]
    (ζ u K c C κ a : ℝ) : Prop :=
  ∀ x : O, IsUnit (Ideal.Quotient.mk (Supply.modulus M) x) →
    ∀ φ : Index u → Freq N → ℝ, (∀ i ξ, 0 ≤ φ i ξ) → (∀ ξ, ∑ i, φ i ξ ≤ 1) →
      (∀ i, SievePair.Piece R T M x ζ u K c C κ (alpha i)
        (Fejer.piece (Packet.single N M T (Ideal.Quotient.mk (Supply.modulus M) x)) φ i)) →
      gain (Packet.single N M T (Ideal.Quotient.mk (Supply.modulus M) x)) alpha φ ≤
        (2+a/4)*budget M T

theorem comparison_exists (hu : 0 < u) (hu' : u ≤ 1) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ∀ᶠ R : ℕ in atTop,
      Packet.Diagonal R ζ e → ∀ c C κ : ℝ, 0 < c → K ≤ C → 0 ≤ κ →
      κ ≤ Band.gain u / 100 → ∀ᶠ T : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N] [DecidableEq (Residue.Ring (mainModulus R))],
        32*T < N → Compared R T (mainModulus R) N ζ u K c C κ a :=
  Packet.gain_eventually (Index u) alpha (alpha_bounds hu) hu hu' (by positivity : 0 < a/4)
    (by linarith)

def layerCost [NeZero E] [NeZero N] (t η : ℝ) (T : ℕ) (z : Quad)
    (cost : (Orders.Label E → ℂ) → ℝ) (ξ : Freq N) :=
  discounted η (fun b => lift (min 1 (cost b)))
    (Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ)

def Matched (R : ℕ) (ζ u K a τ : ℝ) : Prop :=
  ∀ c C κ : ℝ, 0 < c → K ≤ C → 0 ≤ κ → κ ≤ Band.gain u / 100 → ∀ᶠ T : ℕ in atTop,
    ∀ (N : ℕ) [NeZero N] [DecidableEq (Residue.Ring (mainModulus R))], 32*T < N →
      Compared R T (mainModulus R) N ζ u K c C κ a ∧
      Extreme.Second R T (mainModulus R) N ζ u K c C κ a τ (alpha (u:=u))

theorem simultaneous {τ : ℝ} (ht : Extreme.Tiny a τ) (hu : 0 < u) (hut : u ≤ 1-τ) :
    ∃ e : ℝ, 0 < e ∧ ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ∀ᶠ R : ℕ in atTop,
      Packet.Diagonal R ζ e → Matched R ζ u K a τ := by
  have hu' : u ≤ 1 := hut.trans (sub_le_self _ ht.pos.le)
  obtain ⟨e,he,_,hh⟩ := comparison_exists hu hu' ht.apos (by linarith only [ht.small_a])
  let e' := min e (Extreme.precision τ a (alpha (u:=u)))
  have he' : 0 < e' := lt_min he (Extreme.precision_pos ht.apos τ _)
  refine ⟨e',he',?_⟩
  intro K ζ hK hζ
  filter_upwards [hh K ζ hK hζ,Extreme.second_late ht hu hut he'
    (α := alpha (u:=u)) (min_le_right _ _) hK hζ] with R hR hs hdiag c C κ hc hC hk hk'
  have hd : Packet.Diagonal R ζ e := by
    intro d h
    filter_upwards [hdiag d h,eventually_gt_atTop 1] with T hx hT Y N hY
    exact (hx Y N hY).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (min_le_left _ _) _) (rate_pos (mainModulus_pos R) hT).le)
  filter_upwards [hR hd c C κ hc hC hk hk',hs hdiag c C κ hc hC hk hk'] with T h₁ h₂ N _ _ hN
  exact ⟨h₁ N hN,h₂ N hN⟩

set_option maxHeartbeats 800000 in
theorem Profile.seal [NeZero N] [NeZero E] [Fintype (Residue.Ring M)]
    [DecidableEq (Residue.Ring M)] {cost : (Orders.Label E → ℂ) → ℝ}
    {p : Freq N → ℝ} {hd : Supply.level N ≤ M}
    (h : Profile l hd T η K₀ D B K ε H₀ κ V c
      (Packet.score t η T E z) p (layerCost t η T z cost))
    (hC : K ≤ C) (hC' : K₀*E ≤ C) (ha : 0 < a) (ha' : a ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hu : 2000*u ≤ a*δ) (hη : 1000*η ≤ a)
    (hN : 32*T < N) (hc : Shape cost)
    (he : Fintype.card (Index u) * (l.leakage (rounds T) + missed u V (logSize T)) ≤ u)
    (hb : ∀ x : O, BasisData R T M E x ζ K₀ D
      (Packet.single N M T (Ideal.Quotient.mk (Supply.modulus M) x)) (Packet.score t η T E z))
    (hcomp : Compared R T M N ζ u K c C κ a) :
    Supply.slice_bound t η δ a z M E T N cost := by
  choose J hJ using h.tests _ h.window_main
  intro x hx
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hpos : ∀ i ξ, 0 ≤ l.weight hd (rounds T) (Packet.score t η T E z) p i (J i) ξ :=
    fun i ξ => (l.weight_bounds h.poly h.stable _ i (hJ i).range ξ).1
  have htot := l.weight_total hd h.poly (rounds T) (J := J) (fun i => (hJ i).range)
  have hg := hcomp x hx (fun i => l.weight hd (rounds T) (Packet.score t η T E z) p i (J i))
    hpos htot (fun i => h.piece (hb x) hC hC' (hJ i))
  exact l.rated_bound ha ha' hδ hδ' hu hη h.heights.active hd hN _ hc h.poly
    (J := J) (fun i => (hJ i).active) he hg (budget_pos h.modulus h.large).le

set_option maxHeartbeats 800000 in
theorem Profile.saturate [NeZero N] [NeZero E] [Fintype (Residue.Ring M)]
    [DecidableEq (Residue.Ring M)] {j : Orders.Label E}
    {τ κ₀ : ℝ} {p : Freq N → ℝ} {hd : Supply.level N ≤ M}
    (h : Profile l hd T η K₀ D B K ε H₀ κ V c
      (Packet.score t η T E z) p (Extreme.probe t η z E T j))
    (hC : K ≤ C) (hC' : K₀*E ≤ C)
    (ht : Extreme.Tiny a τ) (hη : regular η)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hu : 2000*u ≤ a*δ) (hη' : 1000*η ≤ a)
    (hN : 32*T < N) (hk : 2*κ ≤ u)
    (he : Fintype.card (Index u) * (l.leakage (rounds T) + missed u V (logSize T)) ≤ u)
    (hb : ∀ x : O, BasisData R T M E x ζ K₀ D
      (Packet.single N M T (Ideal.Quotient.mk (Supply.modulus M) x)) (Packet.score t η T E z))
    (hcomp : Compared R T M N ζ u K c C κ a)
    (hsecond : Extreme.Second R T M N ζ u K c C κ a τ (alpha (u:=u)))
    (heven : 2 ∣ E) (hpowers : ∀ b : Expo, residueUnit (Supply.modulus M) (b ^ E) = 1)
    (hr : Extreme.Room l τ κ₀ T) (hbal : Extreme.Balanced t η τ E T)
    (hanchor : Extreme.Anchor t η a τ z M E T N) :
    ∀ x : Residue.Ring M, IsUnit x →
      (2-100*a)*budget M T ≤ Balance.charge (Extreme.toll t η δ z E T j)
        (Edge.wave (N:=N) (Cell.part (Residue.res M) (primeBox T) x)) →
      ∃ (g : Grid N → ℂ) (W : Finset (Freq N)),
        Extreme.Output t η ζ τ κ₀ z R M E T x j g W := by
  choose J hJ using h.tests _ h.window_main
  have hv := Extreme.packed h hJ hr ht hη hbal hk heven hpowers hδ hδ' hu hη' he
  intro X hx
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective X
  let φ := Extreme.fees l hd T (Packet.score t η T E z) p J
  have hp (i : Index u) : SievePair.Piece R T M x ζ u K c C κ (alpha i)
      (Fejer.piece (Packet.single N M T (Ideal.Quotient.mk (Supply.modulus M) x)) φ i) :=
    h.piece (hb x) hC hC' (hJ i)
  have hg := hcomp x hx φ hv.gate.nonneg hv.gate.total hp
  intro hl
  exact ⟨_,_,Extreme.extract h.modulus hN ht hanchor hbal hv hsecond x hx hp hg hl⟩

end Quartic5.Fejer

end
end

section

/-! Selection of all parameters after fixing the two endpoint tolerances.
A single modulus and a single late threshold on the box size suffice. -/
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Fejer
open Edge Supply Orders Quartic5.Field
open Desieve (rounds)

def Requests (t : ℝ) (z : Quad) : Prop :=
  ∀ {u δ η : ℝ} (l : Layers u δ), regular η → ∃ B : ℝ, 0 ≤ B ∧
    ∀ {K₀ D K κ : ℝ}, 0 < κ → FixedBudget l K₀ D B K →
    ∀ (R : ℕ) [NeZero (exponent R)] {cost : (Orders.Label (exponent R) → ℂ) → ℝ},
    Shape cost → Marked.Cost (labelMap (exponent R)) cost →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N], 32*T < N → ∀ hd : Supply.level N ≤ mainModulus R,
      ∃ (ε H₀ V : ℝ) (p : Freq N → ℝ),
        Profile l hd T η K₀ D B K ε H₀ κ V c
          (Packet.score t η T (exponent R) z) p (layerCost t η T z cost) ∧
        Fintype.card (Index u) * (l.leakage (rounds T) + missed u V (logSize T)) ≤ u

def AtEdge (t η δ a τ κ₀ ζ : ℝ) (z : Quad) (R : ℕ) (M : Level) (E T N : ℕ)
    [NeZero N] [NeZero E] [DecidableEq (Residue.Ring M)] (j : Orders.Label E) : Prop :=
  ∀ x : Residue.Ring M, IsUnit x →
    (2-100*a)*budget M T ≤ Balance.charge (rated t η δ z E T (Budget.single j))
      (Edge.wave (N:=N) (Cell.part (Residue.res M) (primeBox T) x)) →
    ∃ (g : Grid N → ℂ) (W : Finset (Freq N)),
      Extreme.Output t η ζ τ κ₀ z R M E T x j g W

set_option maxHeartbeats 900000 in
theorem Root.extreme_of_profiles {t : ℝ} {z : Quad} (r : Root t) (hz : z ≠ 0)
    (hprof : Requests t z) : Extreme.Result t z := by
  intro a τ η δ β κ₀ ha hτ hτ' hβ hk hprice hη hη' hδ hδ'
  have ht : Extreme.Tiny a τ := ⟨ha,hτ,hτ',hprice⟩
  let u := a*δ/2000
  have hu : 0 < u := by unfold u; positivity
  have hut : u ≤ 1-τ := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_left hδ' ha.le,ht.small_a,hτ']
  have hu' : u ≤ 1 := hut.trans (sub_le_self _ hτ.le)
  have hug : 2000*u ≤ a*δ := by unfold u; linarith
  obtain ⟨l⟩ := layers_exist hu hu' hδ hδ'
  obtain ⟨B,hB,hp⟩ := hprof l hη
  obtain ⟨e,he,hprices⟩ := simultaneous ht hu hut
  obtain ⟨ζ,hζ,K₀,_,D,hD,hR⟩ := Packet.inputs r hη hz he hβ
  obtain ⟨K,hfix⟩ := l.budget_exists K₀ hD hB
  refine ⟨ζ,hζ,?_⟩
  filter_upwards [hR,hprices K ζ hfix.one hζ.1] with R hR hpc
  obtain ⟨hloss,hdiag,hctrl⟩ := hR
  refine ⟨hloss,?_⟩
  intro hnzMod hnzExp hFin hDec
  let κ := Band.gain u / 100
  have hκ : 0 < κ := by unfold κ Band.gain; positivity
  have hκ' : 2*κ ≤ u := by
    unfold κ Band.gain
    linarith only [min_le_right ((1:ℝ)/1000) u,hu]
  let C := max K (K₀*(exponent R:ℝ))
  have hC : K ≤ C := le_max_left _ _
  have hC' : K₀*(exponent R:ℝ) ≤ C := le_max_right _ _
  have hpowers := (poweredOrder_eq_one_iff _ _).mp (poweredOrder_mainModulus R)
  have hm := mainModulus_pos R
  have hedge : ∀ᶠ T : ℕ in atTop, ∀ j : Orders.Label (exponent R),
      ∀ N : ℕ, ∀ [NeZero N], 32*T < N → Supply.level N ≤ mainModulus R →
        AtEdge t η δ a τ κ₀ ζ z R (mainModulus R) (exponent R) T N j := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨c,hc,hpr⟩ := hp hκ hfix R (Extreme.single_shape j)
      (Budget.single_cost (labelMap _) j)
    have hcomp := hpc hdiag c C κ hc hC hκ.le le_rfl
    filter_upwards [hcomp,hctrl,hpr,basis_late hm,Extreme.room_late ht hk l,
      r.packet_balanced hη (labelMap_surjective (exponent R)) hτ,
      Extreme.anchor_late ht r hη z (exponent_even R) hpowers]
      with T hcost hc₀ hp₀ hb hr hbal hanc N hn hN hd
    obtain ⟨ε,H₀,V,p,h,he⟩ := hp₀ N hN hd
    obtain ⟨h₁,h₂⟩ := hcost N hN
    exact Profile.saturate (j:=j) (t:=t) (z:=z) h hC hC' ht hη hδ hδ' hug hη' hN hκ' he
      (fun x => hb hN (hc₀ N hN x)) h₁ h₂ (exponent_even R) hpowers hr hbal (hanc N hN)
  obtain ⟨c,hc,hpr⟩ := hp hκ hfix R (cost:=Cell.rms) (Or.inr rfl)
    (Budget.quadratic (labelMap (exponent R)))
  have hcomp := hpc hdiag c C κ hc hC hκ.le le_rfl
  filter_upwards [hcomp,hctrl,hpr,basis_late hm,hedge] with T hcost hc₀ hp₀ hb he₀ N hn hN hd
  obtain ⟨ε,H₀,V,p,h,he⟩ := hp₀ N hN hd
  exact ⟨h.seal hC hC' ha (by linarith only [ht.small_a]) hδ hδ' hug hη' hN (Or.inr rfl) he
    (fun x => hb hN (hc₀ N hN x)) (hcost N hN).1, fun j => he₀ j N hN hd⟩

end Quartic5.Fejer

end
end

section

/-!
Twist invariance and the finite-quotient instances of the detector for the
arithmetic labeling of the unit pool.
-/

open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Fejer
open Edge Orders Supply

variable {t η κ d : ℝ} {z : Quad} {R T N E : ℕ} {M : Level}

theorem score_stable [NeZero N] [NeZero (exponent R)] (hd : Supply.level N ≤ mainModulus R) :
    Stable hd (Packet.score t η T (exponent R) z) := by
  let : NeZero (mainModulus R) := ⟨(mainModulus_pos R).ne'⟩
  let := Residue.finite (mainModulus R)
  let : Fintype (Residue.Ring (mainModulus R)) := Fintype.ofFinite _
  have hm := (poweredOrder_eq_one_iff _ _).mp (poweredOrder_mainModulus R)
  intro ξ ψ
  unfold Packet.score
  rw [Cell.rms_turn (Residue.project hd) z _ _ (Covers.displace (exponent_even R) hm z)
    (fun v hv => (Residue.project_reduce hd _).trans (step_label (exponent_even R) hm z hv))]

theorem Root.harvest_labels (r : Root t) (hη : regular η)
    (hsig : PrimarySignal r η (primary t η)) (E : ℕ) [NeZero E]
    (hM : 0 < M) (hz : z ≠ 0) {c : (Orders.Label E → ℂ) → ℝ}
    (hc : Marked.Cost (labelMap E) c) (hκ : 0 < κ) (hd : 0 < d) :
    ∃ ε V H₀ : ℝ, 0 < ε ∧ 0 < V ∧ 0 < H₀ ∧
      ∀ᶠ T : ℕ in atTop, ∀ H : ℝ, H₀ ≤ H → (H = logSize T ∨ H ≤ ε * logSize T) →
      ∀ (N : ℕ) [NeZero N], 32*T < N → ∀ a : ℝ, ∃ J : Freq N → ℝ,
        Captured M ((T:ℝ)^(1-2*η)) H a κ d V
          (fun ξ => (1-5*η)*lift (min 1 (c (Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ)))) J := by
  let : TopologicalSpace (Orders.Label E) := ⊥
  let : DiscreteTopology (Orders.Label E) := ⟨rfl⟩
  let : MeasurableSpace (Orders.Label E) := borel _
  let : BorelSpace (Orders.Label E) := ⟨rfl⟩
  exact r.harvest_with_signal hη hsig (labelMap E) (labelMap_surjective E) hM hz hc hκ hd

theorem Root.polynomial_labels (r : Root t) (hη : regular η) {u : ℝ} (hu : 0 < u)
    (hu' : u ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (E : ℕ) [NeZero E] (z : Quad),
      ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] {c : (Orders.Label E → ℂ) → ℝ}, Shape c →
      let b := Cell.adjusted (N := N) z (poolLabel (labelMap E)) (pool3 t η T)
      ∃ p : Freq N → ℝ, PolynomialInput (2*(T:ℝ)^(1-2*η)) B u
        (fun ξ => Approx.energy (b ξ)) p (fun ξ => discounted η (fun b => lift (min 1 (c b))) (b ξ)) := by
  obtain ⟨B,hB,h⟩ := r.polynomial_input hη hu hu'
  exact ⟨B,hB,fun E _ => h (labelMap E) (labelMap_surjective E)⟩

end Quartic5.Fejer
end

end

section

/-! From the detector on a marked torus to all of the windows for a fixed residue modulus. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

open Edge Supply Quartic5.Field Orders
open Desieve (rounds)

variable {T : ℕ} {M : Level} {N E R : ℕ} {z : Quad} {t η ζ a u δ κ V c D K₀ K B C ε H₀ : ℝ}
  {l : Layers u δ}

def observed [NeZero E] [NeZero N] (t η : ℝ) (T : ℕ) (z : Quad)
    (cost : (Orders.Label E → ℂ) → ℝ) (ξ : Freq N) :=
  discounted η (fun b => lift (min 1 (cost b))) (Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ)

def Approximable (t η u B : ℝ) : Prop :=
  ∀ (E : ℕ) [NeZero E] (z : Quad), ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N],
    ∀ {cost : (Orders.Label E → ℂ) → ℝ}, Shape cost → ∃ p : Freq N → ℝ,
      PolynomialInput (2*extent T η) B u (Packet.score t η T E z) p (observed t η T z cost)

theorem Root.approximable (r : Root t) (hη : regular η) (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ Approximable t η u B := r.polynomial_labels hη hu hu'

theorem Root.profiles (r : Root t) (hη : regular η)
    (hsig : PrimarySignal r η (primary t η)) (hz : z ≠ 0) (hκ : 0 < κ)
    (hfixed : FixedBudget l K₀ D B K) (hp : Approximable t η u B)
    (R : ℕ) [NeZero (exponent R)]
    {cost : (Orders.Label (exponent R) → ℂ) → ℝ}
    (hc : Shape cost) (hm : Marked.Cost (labelMap (exponent R)) cost) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N], 32*T < N → ∀ hd : Supply.level N ≤ mainModulus R,
      ∃ (ε H₀ V : ℝ) (p : Freq N → ℝ),
        Profile l hd T η K₀ D B K ε H₀ κ V c
          (Packet.score t η T (exponent R) z) p (observed t η T z cost) ∧
        Fintype.card (Index u) * (l.leakage (rounds T) + missed u V (logSize T)) ≤ u := by
  have hM := mainModulus_pos R
  obtain ⟨ε,V,H₀,he,hV,hH,hd⟩ :=
    r.harvest_labels hη hsig (exponent R) hM hz hm hκ l.good.pos
  obtain ⟨c,hc'⟩ := l.decay_exists hV
  refine ⟨c,hc'.positive,?_⟩
  filter_upwards [hd,hp (exponent R) z,hc'.goals,
    Desieve.heights_late hη hfixed.one hκ hH he,logSize_lim.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 2] with T hdet hpoly hh hscale hl ht N hn hN hd
  obtain ⟨p,hp⟩ := hpoly N hc
  refine ⟨ε,H₀,V,p,⟨hM,ht,hl,hκ,hH,hfixed,hc',hscale,hp,score_stable hd,?_⟩,hh⟩
  intro H hw i
  obtain ⟨J,hJ⟩ := hdet H hw.1 hw.2 N hN (alpha i+u)
  refine ⟨J,hJ.reduce (fun ξ => ?_)⟩
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hη.2.le)

end Quartic5.Fejer

end
end

section

/-! The detector windows supply all profiles at one polynomial complexity. -/

noncomputable section
open scoped Classical
namespace Quartic5.Fejer

theorem Root.extreme_result {t : ℝ} {z : Quad} (r : Root t) (hz : z ≠ 0)
    (hsig : ∀ η : ℝ, regular η → PrimarySignal r η (primary t η)) :
    Extreme.Result t z := by
  refine r.extreme_of_profiles hz ?_
  intro u δ η l hη
  obtain ⟨B,hB,hp⟩ := r.approximable hη l.good.pos l.good.small
  refine ⟨B,hB,?_⟩
  intro K₀ D K κ hκ hfix R _ cost hc hm
  exact r.profiles hη (hsig η hη) hz hκ hfix hp R hc hm

end Quartic5.Fejer

end
end
