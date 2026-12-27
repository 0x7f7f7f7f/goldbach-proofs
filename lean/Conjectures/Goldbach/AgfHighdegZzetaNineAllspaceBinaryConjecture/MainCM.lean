import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.EndpointCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from MainEstimate in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Sieve comparison for the measured layers on one residue class. -/

noncomputable section
open Finset Filter Cubic81.Rank
open scoped Classical BigOperators Topology
namespace NineCM.Fejer

open Edge Supply NineCM.Field Orders
open Desieve (rounds)

variable {T M N E R : ℕ} {z : Triple} {t η ζ a u δ κ V c D K₀ K B C ε H₀ : ℝ}
  {l : Layers u δ}


/-- The Selberg comparison, before choosing the detectors and their physical realizations. -/
def Compared (R T M N : ℕ) [NeZero N] [DecidableEq (Residue.Ring M)]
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
theorem Profile.saturate [NeZero N] [NeZero E] [Fintype (Residue.Ring M)]
    [DecidableEq (Residue.Ring M)] {j : Extreme.Ticket E}
    {τ κ₀ : ℝ} {p : Freq N → ℝ} {hd : M ∣ N}
    (h : Profile l hd T (η/2) K₀ D B K ε H₀ κ V c
      (Beam.score t η z E T) p (Beam.probe t η z E T j))
    (hC : K ≤ C) (hC' : K₀*E ≤ C)
    (ht : Extreme.Tiny a τ) (hη : regular η)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hu : 6000*u ≤ a*δ) (hη' : 1000*η ≤ a)
    (hN : 32*T < N) (hk : 2*κ ≤ u)
    (he : Fintype.card (Index u) * (l.leakage (rounds T) + missed u V (spanSize T)) ≤ u)
    (hb : ∀ x : O, BasisData R T M E x ζ K₀ D
      (Packet.single N M T (Ideal.Quotient.mk (Supply.modulus M) x)) (Beam.score t η z E T))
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
  let φ := Extreme.fees l hd T (Beam.score t η z E T) p J
  have hp (i : Index u) : SievePair.Piece R T M x ζ u K c C κ (alpha i)
      (Fejer.piece (Packet.single N M T (Ideal.Quotient.mk (Supply.modulus M) x)) φ i) :=
    h.piece (hb x) hC hC' (hJ i)
  have hg := hcomp x hx φ hv.gate.nonneg hv.gate.total hp
  intro hl
  exact ⟨_,_,Extreme.extract h.modulus hN ht hanchor hbal hv hsecond x hx hp hg hl⟩

end NineCM.Fejer

end
end

section

/-! Selection of all parameters after fixing the two endpoint tolerances.
A single modulus and a single late threshold on the box size suffice. -/
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Fejer
open Edge Supply Orders NineCM.Field
open Desieve (rounds)

def Requests (t : ℝ) (z : Triple) : Prop :=
  ∀ {u δ η : ℝ} (l : Layers u δ), regular η → ∃ B : ℝ, 0 ≤ B ∧
    ∀ {K₀ D K κ : ℝ}, 0 < κ → FixedBudget l K₀ D B K →
    ∀ (R : ℕ) [NeZero (exponent R)] (j : Extreme.Ticket (exponent R)),
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N], 32*T < N → ∀ hd : mainModulus R ∣ N,
      ∃ (ε H₀ V : ℝ) (p : Freq N → ℝ),
        Profile l hd T (η/2) K₀ D B K ε H₀ κ V c
          (Beam.score t η z (exponent R) T) p (Beam.probe t η z (exponent R) T j) ∧
        Fintype.card (Index u) * (l.leakage (rounds T) + missed u V (spanSize T)) ≤ u

def AtEdge (t η δ a τ κ₀ ζ : ℝ) (z : Triple) (R M E T N : ℕ)
    [NeZero N] [NeZero E] [DecidableEq (Residue.Ring M)] (j : Extreme.Ticket E) : Prop :=
  ∀ x : Residue.Ring M, IsUnit x →
    (2-100*a)*budget M T ≤ Balance.charge (Extreme.toll t η δ z E T j)
      (Edge.wave (N:=N) (Cell.part (Residue.res M) (primeBox T) x)) →
    ∃ (g : Grid N → ℂ) (W : Finset (Freq N)),
      Extreme.Output t η ζ τ κ₀ z R M E T x j g W

set_option maxHeartbeats 900000 in
theorem Root.extreme_of_profiles {t : ℝ} {z : Triple} (r : Root t) (hz : z ≠ 0)
    (hprof : Requests t z) : Extreme.Result t z := by
  intro a τ η δ β κ₀ ha hτ hτ' hβ hk hprice hη hη' hδ hδ'
  have ht : Extreme.Tiny a τ := ⟨ha,hτ,hτ',hprice⟩
  let u := a*δ/6000
  have hu : 0 < u := by unfold u; positivity
  have hut : u ≤ 1-τ := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_left hδ' ha.le,ht.small_a,hτ']
  have hu' : u ≤ 1 := hut.trans (sub_le_self _ hτ.le)
  have hug : 6000*u ≤ a*δ := by unfold u; linarith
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
  have hedge : ∀ᶠ T : ℕ in atTop, ∀ j : Extreme.Ticket (exponent R),
      ∀ N : ℕ, ∀ [NeZero N], 32*T < N → mainModulus R ∣ N →
        AtEdge t η δ a τ κ₀ ζ z R (mainModulus R) (exponent R) T N j := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨c,hc,hpr⟩ := hp hκ hfix R j
    have hcomp := hpc hdiag c C κ hc hC hκ.le le_rfl
    filter_upwards [hcomp,hctrl,hpr,joint_basis_late hm,Extreme.room_late ht hk l,
      Root.packet_balanced r hη (labelMap_surjective (exponent R)) hτ,
      Extreme.anchor_late ht r hη z (exponent_even R) hpowers]
      with T hcost hc₀ hp₀ hb hr hbal hanc N hn hN hd
    obtain ⟨ε,H₀,V,p,h,he⟩ := hp₀ N hN hd
    obtain ⟨h₁,h₂⟩ := hcost N hN
    exact Profile.saturate (j:=j) (t:=t) (z:=z) h hC hC' ht hη hδ hδ' hug hη' hN hκ' he
      (fun x => hb hN (hc₀ N hN x)) h₁ h₂ (exponent_even R) hpowers hr hbal (hanc N hN)
  filter_upwards [hedge] with T ht N _ hn hd j
  exact ht j N hn hd

end NineCM.Fejer
end
end

section
noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace NineCM.Fejer
open Edge Orders
open Desieve (rounds)

theorem extreme_result {t : ℝ} {z : Triple} (r : Root t) (hz : z ≠ 0) :
    Extreme.Result t z := by
  refine Root.extreme_of_profiles r hz ?_
  intro u δ η l hη
  obtain ⟨B,hB,hp⟩ := Beam.approximate r hη l.good.pos l.good.small
  refine ⟨B,hB,?_⟩
  intro K₀ D K κ hκ hfixed R _ j
  have hM := mainModulus_pos R
  have hη₂ : regular (η/2) := ⟨half_pos hη.1,by linarith only [hη.2]⟩
  obtain ⟨ε,V,H₀,he,hV,hH,hd⟩ := Beam.harvest r hη hM hz j hκ l.good.pos
  obtain ⟨c,hc'⟩ := l.decay_exists hV
  refine ⟨c,hc'.positive,?_⟩
  filter_upwards [hd,hp (exponent R) z,hc'.goals,
    Desieve.heights_late hη₂ hfixed.one hκ hH he,spanSize_lim.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 2] with T hdet hpoly hh hscale hl ht N hn hN hd
  obtain ⟨p,hp⟩ := hpoly N hN j
  have heq : extent T (η/2) = (T:ℝ)^(1-η) := by unfold extent; rw [show 2*(η/2)=η by ring]
  refine ⟨ε,H₀,V,p,⟨hM,ht,hl,hκ,hH,hfixed,hc',hscale,?_,?_,?_⟩,hh⟩
  · rwa [heq]
  · let _ : NeZero (mainModulus R) := ⟨hM.ne'⟩
    let _ : Finite (Residue.Ring (mainModulus R)) := Residue.finite _
    let _ : Fintype (Residue.Ring (mainModulus R)) := Fintype.ofFinite _
    exact Extreme.score_stable hd (exponent_even R)
      ((poweredOrder_eq_one_iff _ _).mp (poweredOrder_mainModulus R))
  · intro H hw i
    rw [heq]
    exact hdet H hw.1 hw.2 N hN (alpha i+u)

end NineCM.Fejer
end
end
