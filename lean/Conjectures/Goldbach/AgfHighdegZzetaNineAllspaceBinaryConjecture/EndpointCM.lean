import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.JointAnchor

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from EndpointLoss in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Data returned by the endpoint argument for one label and one residue class. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate BigOperators
namespace NineCM.Extreme
open Beam
open Edge Fejer Supply Orders

variable {R T M N : ℕ} [NeZero N]

/-- All Fourier averages use the counting probability on the dual group. -/
structure Output (t η ζ τ κ₀ : ℝ) (z : Triple) (R M E T : ℕ) [NeZero E]
    [DecidableEq (Residue.Ring M)] (x : Residue.Ring M) (j : Ticket E)
    (g : Grid N → ℂ) (W : Finset (Freq N)) : Prop where
  norm : (𝔼 ξ, ‖Cubic81.Fejer.wave g ξ‖^2) ≤ (2+3*τ)*share M T
  mix : (1-6*τ)*share M T ≤
    (𝔼 ξ, Cubic81.Fejer.wave g ξ * conj (Edge.wave (bulk M T x) ξ)).re
  gap : (𝔼 ξ, ‖Cubic81.Fejer.wave g ξ - Edge.wave (bulk M T x) ξ‖^2) ≤
    (1+15*τ)*share M T
  volume : (𝔼 ξ : Freq N, if ξ ∈ W then (1:ℝ) else 0) ≤ (T:ℝ)^(-6+κ₀)
  coeff : ∀ ξ ∈ W, ∀ i, 1-7*τ ≤ ‖Cell.coeff (orient z i) (poolLabel (labelMap E)) (pool3 t η T) ξ (j i)‖
  include_top : ∀ ξ, Near t η τ z E T j ξ → ξ ∈ W
  adjusted : ∀ ξ ∈ W, ∀ i, 1-6*τ ≤ ‖value t η (orient z i) E T ξ (j i)‖
  outside : ∀ ξ ∉ W, ‖Cubic81.Fejer.wave g ξ‖ ≤
    ((spanSize T)^20)⁻¹ * ‖Edge.wave (Cell.part (Residue.res M) (primeBox T) x) ξ‖ / rate M T
  test : ∀ {C : ℝ}, 0 < C → ∀ {S : Grid N → ℂ}, Test R M T ζ τ C x S →
    (∑ y, ‖S y‖ * ‖g y‖^2) ≤ 60*C*τ

end NineCM.Extreme

end
end

section

/-! The simultaneous upper estimate and the endpoint information used by the outer argument. -/
noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate BigOperators
namespace NineCM.Extreme
open Beam
open Edge Fejer Supply Orders Balance

def AtSize (t η δ a τ κ₀ ζ : ℝ) (z : Triple) (R M E T N : ℕ)
    [NeZero N] [NeZero E] [DecidableEq (Residue.Ring M)] : Prop :=
  ∀ (j : Ticket E) (x : Residue.Ring M), IsUnit x →
    (2-100*a)*budget M T ≤
      charge (toll t η δ z E T j)
        (Edge.wave (N:=N) (Cell.part (Residue.res M) (primeBox T) x)) →
      ∃ (g : Grid N → ℂ) (W : Finset (Freq N)), Output t η ζ τ κ₀ z R M E T x j g W

def Result (t : ℝ) (z : Triple) : Prop :=
  ∀ {a τ η δ β κ₀ : ℝ}, 0 < a → 0 < τ → τ ≤ 1/10000 → 0 < β →
    15*τ < κ₀ → 100*a ≤ 1/100000000*τ^6 →
    regular η → 1000*η ≤ a → 0 < δ → δ ≤ 1/2 →
    ∃ ζ ∈ Set.Ioo (0:ℝ) 4, ∀ᶠ R : ℕ in atTop, Sieve.orderLoss R ζ β ∧
      ∀ [NeZero (mainModulus R)] [NeZero (exponent R)]
        [Fintype (Residue.Ring (mainModulus R))] [DecidableEq (Residue.Ring (mainModulus R))],
      ∀ᶠ T : ℕ in atTop, ∀ N : ℕ, ∀ [NeZero N], 32*T < N → mainModulus R ∣ N →
        AtSize t η δ a τ κ₀ ζ z R (mainModulus R) (exponent R) T N

end NineCM.Extreme

end
end
section

/-! Transfer from the experiments to a sparse set of high weight. -/
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Extreme
open Beam
open Fejer Edge Supply Orders
open Desieve (rounds)

variable {M E T N : ℕ} [NeZero N] [NeZero E] {z : Triple}
  {t η τ κ₀ a δ u κ K₀ D B K ε H₀ V c : ℝ}
  {p : Freq N → ℝ} {l : Layers u δ}
  {j : Ticket E} {φ J : Index u → Freq N → ℝ}

def support (τ : ℝ) (T : ℕ) (φ : Index u → Freq N → ℝ) :=
  univ.filter fun ξ => cut T ≤ mask τ alpha φ ξ

structure Bundle (t η δ a τ κ₀ : ℝ) (z : Triple) (E T : ℕ) [NeZero E]
    (j : Ticket E) (φ : Index u → Freq N → ℝ) : Prop where
  gate : Gate alpha φ
  major : ∀ ξ, (1-a)*lift (toll t η δ z E T j ξ) ≤ ∑ i, alpha i*φ i ξ
  full : ∀ ξ, Near t η τ z E T j ξ →
    1-2*τ ≤ mask τ alpha φ ξ
  volume : (𝔼 ξ, if ξ ∈ support τ T φ then (1:ℝ) else 0) ≤ (T:ℝ)^(-6+κ₀)
  near : ∀ ξ ∈ support τ T φ, ∀ i, 1-6*τ ≤ ‖value t η (orient z i) E T ξ (j i)‖
  capture : ∀ ξ, Near t η τ z E T j ξ →
    ξ ∈ support τ T φ

lemma outside_mask {ξ : Freq N} (hh : ξ ∉ support τ T φ) :
    mask τ alpha φ ξ ≤ cut T := by
  exact le_of_not_ge fun h => hh (mem_filter.mpr ⟨mem_univ _,h⟩)

variable [Fintype (Residue.Ring M)] {hd : M ∣ N}

def fees (l : Layers u δ) (hd : M ∣ N) (T : ℕ) (b p : Freq N → ℝ)
    (J : Index u → Freq N → ℝ) (i : Index u) :=
  l.weight hd (rounds T) b p i (J i)

lemma volume_bound
    (h : Profile l hd T (η/2) K₀ D B K ε H₀ κ V c (Beam.score t η z E T) p (probe t η z E T j))
    (hJ : ∀ i, Captured M (extent T (η/2)) (spanSize T) (alpha i+u) κ u V (probe t η z E T j) (J i))
    (hr : Room l τ κ₀ T) (hk : 2*κ ≤ u) :
    (𝔼 ξ, if ξ ∈ support τ T (fees l hd T (Beam.score t η z E T) p J)
      then (1:ℝ) else 0) ≤ (T:ℝ)^(-6+κ₀) := by
  let b := Beam.score (N:=N) t η z E T
  refine level_count (s := selected τ (alpha (u:=u))) (φ := fees l hd T b p J)
    (fun i ξ => (l.weight_bounds h.poly h.stable _ i (hJ i).range ξ).1)
    ?_ (Real.exp_pos _).le hr.pos hr.count
  intro i hi
  refine (weight_volume hd l h.poly (hJ i) _).trans ?_
  rw [← Real.exp_sub, Real.exp_le_exp]
  have hu : 1-τ ≤ alpha i := (mem_filter.mp hi).2
  have hm : 2*κ-(alpha i+u) ≤ -(1-τ) := by linarith only [hu,hk]
  linarith only [mul_le_mul_of_nonneg_right hm (spanSize_pos h.large).le]

lemma near_bound
    (h : Profile l hd T (η/2) K₀ D B K ε H₀ κ V c (Beam.score t η z E T) p (probe t η z E T j))
    (hJ : ∀ i, Captured M (extent T (η/2)) (spanSize T) (alpha i+u) κ u V (probe t η z E T j) (J i))
    (hr : Room l τ κ₀ T) (ht : Tiny a τ) (hη : 0 < η)
    (hb : Balanced t η τ E T) (hs : Stable hd (probe t η z E T j))
    (ξ : Freq N) (hξ : ξ ∈ support τ T (fees l hd T (Beam.score t η z E T) p J)) :
    ∀ i, 1-6*τ ≤ ‖value t η (orient z i) E T ξ (j i)‖ := by
  intro k
  by_contra! hn
  have hl := hb.probe_low ht hη j ξ k hn.le
  refine (not_le.mpr ?_) (mem_filter.mp hξ).2
  refine level_low (s := selected τ (alpha (u:=u)))
    (w := fun i => fees l hd T (Beam.score t η z E T) p J i ξ)
    ?_ (l.leakage_pos _).le hr.leak
  intro i hi
  have hu : 1-τ ≤ alpha i := (mem_filter.mp hi).2
  refine expect_le univ_nonempty fun ψ _ => ?_
  let v := Twist.turn (Residue.project hd) ξ ψ
  refine (l.raw_bounds h.poly _ i (hJ i).range v).2.trans
    (l.good.band_low h.heights.active (h.poly.range v) (h.poly.accuracy v) ?_)
  have hm : probe t η z E T j v ≤ 1-τ := (hs ξ ψ).trans_le hl
  exact (hm.trans hu).trans (le_add_of_nonneg_right (by have := l.good.pos; positivity))

theorem packed
    (h : Profile l hd T (η/2) K₀ D B K ε H₀ κ V c (Beam.score t η z E T) p (probe t η z E T j))
    (hJ : ∀ i, Captured M (extent T (η/2)) (spanSize T) (alpha i+u) κ u V (probe t η z E T j) (J i))
    (hr : Room l τ κ₀ T) (ht : Tiny a τ) (hη : regular η)
    (hb : Balanced t η τ E T) (hk : 2*κ ≤ u)
    (he : 2 ∣ E) (hm : ∀ b : Expo, residueUnit (modulus M) (b ^ E) = 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hu : 6000*u ≤ a*δ) (hη' : 1000*η ≤ a)
    (herr : Fintype.card (Index u)*(l.leakage (rounds T) + missed u V (spanSize T)) ≤ u) :
    Bundle t η δ a τ κ₀ z E T j (fees l hd T (Beam.score t η z E T) p J) := by
  let φ := fees l hd T (Beam.score t η z E T) p J
  have hg : Gate alpha φ :=
    ⟨fun i => ⟨l.good.pos.le.trans (alpha_bounds l.good.pos i).1,(alpha_bounds l.good.pos i).2⟩,
      fun i ξ => (l.weight_bounds h.poly h.stable _ i (hJ i).range ξ).1,
      l.weight_total hd h.poly _ (J := J) (fun i => (hJ i).range)⟩
  have ha (ξ) : (1-a)*lift (toll t η δ z E T j ξ) ≤ ∑ i, alpha i * φ i ξ :=
    lifted_gain ht.apos hδ hδ' hu hη' h.heights.active hd
      (toll_stable hd he hm j) h.poly (J := J) (l := l) (fun i => (hJ i).active) herr ξ
  have hv (ξ : Freq N) (h₁ : Near t η τ z E T j ξ) : 1-2*τ ≤ mask τ alpha φ ξ :=
    ht.top_mass (ha ξ) (hg.value_upper ht.le_one ξ) (near_cost hδ hδ' j ξ h₁)
  exact ⟨hg,ha,hv,volume_bound h hJ hr hk,
    near_bound h hJ hr ht hη.1 hb (probe_stable hd he hm j),
    fun ξ hn => mem_filter.mpr ⟨mem_univ _,hr.low.trans (hv ξ hn)⟩⟩

end NineCM.Extreme

end
end

section

/-! Endpoint witness in the physical grid. -/
open Finset Filter
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace NineCM.Extreme
open Beam
open Edge Fejer Orders Supply NineCM.Field

variable {R M E T N : ℕ} [NeZero N] [NeZero E] [DecidableEq (Residue.Ring M)]
  {ζ u K c C κ a τ κ₀ t η δ : ℝ} {z : Triple} {j : Ticket E}
  {φ : Index u → Freq N → ℝ}

theorem extract (hM : 0 < M) (hN : 32*T < N) (ht : Tiny a τ)
    (ha : Anchor t η a τ z M E T N) (hb : Balanced t η τ E T)
    (h : Bundle t η δ a τ κ₀ z E T j φ)
    (hsecond : Second R T M N ζ u K c C κ a τ (alpha (u:=u)))
    (x : O) (hx : IsUnit (Ideal.Quotient.mk (modulus M) x)) :
    let X := Ideal.Quotient.mk (modulus M) x
    let F := Packet.single N M T X
    (∀ i, SievePair.Piece R T M x ζ u K c C κ (alpha i) (piece F φ i)) →
    gain F alpha φ ≤ (2+a/4)*budget M T →
    (2-100*a)*budget M T ≤ Balance.charge (toll t η δ z E T j)
      (Edge.wave (N:=N) (Cell.part (Residue.res M) (primeBox T) X)) →
    Output t η ζ τ κ₀ z R M E T X j (signal F (rate M T) τ alpha φ) (support τ T φ) := by
  intro X F hpiece hgain hl
  have hp := rate_pos hM ha.size
  have hs := share_pos hM T
  have hB := budget_pos hM ha.size
  have hu : gain F alpha φ ≤ (2+a)*budget M T :=
    hgain.trans (mul_le_mul_of_nonneg_right (by linarith only [ht.apos]) hB.le)
  have hU := (h.gate.amount_le F τ).trans hu
  have hi : (2-7*τ)*budget M T ≤ amount F τ alpha φ := by
    refine h.gate.amount_ge ht F (toll t η δ z E T j) hB.le (toll_range j) h.major hu ?_
    unfold F
    simp_rw [Packet.single_wave hN X]
    exact hl
  have hnorm : (𝔼 ξ, ‖Cubic81.Fejer.wave (signal F (rate M T) τ alpha φ) ξ‖^2)
      ≤ (2+a)*share M T := h.gate.signal_norm ht hp F hu
  have hm := ha.mix ht hM hx j h.gate h.full hU
  refine ⟨hnorm.trans (mul_le_mul_of_nonneg_right
      (by linarith only [ht.linear,ht.pos]) hs.le),hm,
    displacement ht hs _ _ hnorm (ha.mass X) hm,h.volume,?_,h.capture,h.near,?_,?_⟩
  · intro ξ hξ i
    linarith only [h.near ξ hξ i,hb.adjust (z:=orient z i) ξ (j i)]
  · intro ξ hξ
    rw [← Packet.single_wave hN X]
    exact h.gate.signal_small ht hp F (outside_mask hξ)
  · exact hsecond x hx φ h.gate hpiece hi hU

end NineCM.Extreme

end
end
