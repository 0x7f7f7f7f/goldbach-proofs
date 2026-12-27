import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.LocalDensity

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from ActualPairs in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! The boundary estimate on a genuine box is kept separate from the
mean estimate. On the short part the sieve resolution is at most B^2
and the sum of absolute coefficient charges at most B^3. -/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators

namespace Qrt2.Band
open Qrt2.Field Sieve Edge Fejer

variable {N T M D D₁ D₂ : ℕ} {P U : Factors} {S : Finset Factors}
  {u E B W : ℝ} {c : Factors → ℂ}

def resolution (T : ℕ) := ⌊exp ((logSize T)^(0.99:ℝ)) * boundary T⌋₊

lemma small_short (h : SplitData T M P U D₁ D₂ (boundary T) (gain u)) :
    let f := shortPart (logSize T) P U D₁ D₂ (boundary T)
    Short M (resolution T) (P ∪ U) U f.S (fun q => (f.c q:ℂ)) 3 ((logSize T)^10) := by
  intro f
  refine ⟨h.prime,h.away,subset_union_right,h.short.sub,h.short_new,
    (fun q hq => Nat.le_floor (h.short.size q hq)),by norm_num,by positivity,?_⟩
  intro q hq
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact h.short.coeff _ hq

lemma ShortScale.edge (h : ShortScale u T M) : halfGain u T ≤ boundary T := by
  have hl := h.log_one
  have hb := rpow_le_rpow_of_exponent_le hl (show (0.5:ℝ) ≤ 1 by norm_num)
  rw [rpow_one] at hb
  rw [halfGain,boundary,exp_le_exp]
  exact (mul_le_mul_of_nonneg_right (by linarith [gain_small u] : gain u ≤ 1/1000)
    (by positivity : 0 ≤ logSize T ^ (0.5:ℝ))).trans
      (mul_le_mul_of_nonneg_left hb (by norm_num))

lemma ShortScale.boundary_power (h : ShortScale u T M) : boundary T ^ 25 ≤ T := by
  have ht : (0:ℝ) < T := by exact_mod_cast h.pos
  rw [boundary,← exp_nat_mul,← le_log_iff_exp_le ht,logSize]
  push_cast
  linarith [log_nonneg (show (1:ℝ) ≤ T by exact_mod_cast h.pos)]

lemma ShortScale.resolution_bound (h : ShortScale u T M) :
    (resolution T:ℝ) ≤ boundary T ^ 2 := by
  have hb : exp ((logSize T)^(0.99:ℝ)) ≤ boundary T := exp_le_exp.mpr h.extra
  rw [resolution,sq]
  exact (Nat.floor_le (mul_nonneg (exp_pos _).le (exp_pos _).le)).trans
    (mul_le_mul_of_nonneg_right hb (exp_pos _).le)

lemma ShortScale.coeff_bound (h : ShortScale u T M)
    (hs : SplitData T M P U D₁ D₂ (boundary T) (gain u)) :
    let f := shortPart (logSize T) P U D₁ D₂ (boundary T)
    (∑ q ∈ f.S, ‖(f.c q:ℂ)‖ * Sieve.period q) ≤ boundary T ^ 3 := by
  intro f
  have hb : exp ((logSize T)^(0.99:ℝ)) ≤ boundary T := exp_le_exp.mpr h.extra
  have hg : exp (gain u * logSize T) ≤ boundary T := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith [gain_small u]) (zero_le_one.trans h.log_one))
  simp only [Complex.norm_real,Real.norm_eq_abs]
  have hc : 0 < boundary T := exp_pos _
  refine hs.short_sum.trans ?_
  rw [show 3=2+1 by rfl,pow_succ,sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hb hc.le) hg (exp_pos _).le (by positivity)

lemma vol_simple (ht : 0 < T) (he : 5488 ≤ E) : volume T ≤ E * (T:ℝ)^4 := by
  have h : (1:ℝ) ≤ T := by exact_mod_cast ht
  calc
    _ ≤ (7*(T:ℝ))^4 := by unfold volume; gcongr; linarith
    _ = 2401*(T:ℝ)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma cell_card (N M T : ℕ) (x : O) : ((cell N M T x).card:ℝ) ≤ volume T := by
  have h : cell N M T x ⊆ supportBox N T :=
    image_mono (Edge.reduce N) (filter_subset _ _)
  exact (Nat.cast_le.mpr (card_le_card h)).trans (support_card _ _)

lemma upper_main (ht : 0 < T) (hm : 0 < M) (he : 5488 ≤ E)
    (hw : 0 ≤ W) (hl : W ≤ E) (hg : productCost P 3 ≤ E)
    (hc : localCost 3 ≤ E) (hr : (∑ p ∈ U, 1/(p.absNorm:ℝ)^2) ≤ E / E^40) :
    volume T / (Supply.period M:ℝ) * (W^4 * productCost P 3 * localCost 3 *
        ((∑ p ∈ U, 1/(p.absNorm:ℝ)^2) + 6 * allowance E)) ≤ (T:ℝ)^4 / E^3 := by
  have h₁ : 1 ≤ E := by linarith
  have he' := zero_lt_one.trans_le h₁
  have hm' : (1:ℝ) ≤ Supply.period M := by exact_mod_cast Supply.period_pos hm
  have hv := volume_pos T
  have hv' := (div_le_self hv.le hm').trans (vol_simple ht he)
  have ha := productCost_nonneg P 3
  have hb := localCost_nonneg 3
  have hs : 0 ≤ allowance E := by unfold allowance; positivity
  calc
    _ ≤ E * (T:ℝ)^4 * (E^4 * E * E * (E/E^40 + 6 * allowance E)) := by gcongr
    _ = 13 * (T:ℝ)^4 / E^32 := by unfold allowance; field_simp; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = (T:ℝ)^4 * (13 * E^3) := by ring
        _ ≤ (T:ℝ)^4 * (E * E^3) := by gcongr; linarith
        _ ≤ _ := by
          rw [← pow_succ']
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide)) (by positivity)

lemma upper_error (ht : 0 < T) (hm : (Supply.period M:ℝ) ≤ E) (he : 5488 ≤ E)
    (hb : E ≤ B) (hB : B^25 ≤ (T:ℝ)) (hd : (D:ℝ) ≤ B^2)
    (hc : (∑ q ∈ S, ‖c q‖ * Sieve.period q) ≤ B^3) :
    16*(6*(T:ℝ)+1)^3 * (Supply.period M:ℝ) * (D:ℝ)^4 *
      (∑ q ∈ S, ‖c q‖ * Sieve.period q)^4 ≤ (T:ℝ)^4 / E^3 := by
  have h₁ : 1 ≤ E := by linarith
  have he' := zero_lt_one.trans_le h₁
  have h₀ := he'.trans_le hb
  have hT : (1:ℝ) ≤ T := by exact_mod_cast ht
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 16*(7*(T:ℝ))^3 * B * (B^2)^4 * (B^3)^4 * B^3 := by
      have hm' := hm.trans hb
      gcongr
      linarith
    _ = (T:ℝ)^3 * (5488 * B^24) := by ring
    _ ≤ (T:ℝ)^3 * (B * B^24) := by gcongr; linarith
    _ ≤ _ := by rw [← pow_succ',pow_succ (T:ℝ) 3]; gcongr

lemma short_cost (N : ℕ) (x : O) (hm : 0 < M) (h : ShortScale u T M) (hsz : 5488 ≤ halfGain u T)
    (hs : SplitData T M P U D₁ D₂ (boundary T) (gain u))
    (hp : ∀ p ∈ P ∪ U, p.absNorm ≤ T^2) :
    let f := shortPart (logSize T) P U D₁ D₂ (boundary T)
    (cell N M T x).card *
      shortPrice T M (resolution T) (P ∪ U) U f.S (fun q => (f.c q:ℂ)) 3
        ((logSize T)^10) (allowance (halfGain u T)) * halfGain u T ≤ (T:ℝ)^8 := by
  intro f
  let e := halfGain u T
  have he : 0 < e := exp_pos _
  have h₁ := upper_main h.pos hm hsz (by positivity) h.weight
    (h.factor _ hs.prime hp) h.cost (h.recip hs hp)
  have h₂ := upper_error h.pos h.modulus hsz h.edge h.boundary_power
    h.resolution_bound (h.coeff_bound hs)
  have hc := (cell_card N M T x).trans (vol_simple h.pos hsz)
  have ha : 0 ≤ allowance e := by unfold allowance; positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hc (add_le_add h₁ h₂)
    (shortPrice_nonneg T M (resolution T) (P ∪ U) U f.S (fun q => (f.c q:ℂ))
      3 ((logSize T)^10) ha) (mul_nonneg he.le (by positivity))) he.le).trans ?_
  calc
    _ = (2/e)*(T:ℝ)^8 := by change e * _ * (_ / e^3 + _ / e^3) * e = _; field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀
      (by have : 5488 ≤ e := hsz; linarith) he.le)

theorem short_estimate (hu : 0 < u) (M : ℕ) (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ∀ {N D₁ D₂ : ℕ} [NeZero N] {P U : Factors}
      {A B : Finset (Grid N)} {a b : Grid N → Triple} {K β γ F G : Grid N → ℂ} (x : O),
      32*T < N → Lift T A a → Lift T B b →
      SplitData T M P U D₁ D₂ (boundary T) (gain u) →
      (∀ p ∈ P ∪ U, p.absNorm ≤ T^2) →
      (∀ y ∈ Supply.box3 (5*T:ℝ), K (Edge.reduce N y) =
        ((shortPart (logSize T) P U D₁ D₂ (boundary T)).value (ofTriple y):ℂ)) →
      (∀ i, ‖β i‖ = 1) → (∀ i, ‖γ i‖ = 1) →
      (∀ i ∈ A, ofTriple (a i) ∈ Supply.modulus M) →
      (∀ v, G v ≠ 0 → ∃ y ∈ classBox (2*T) M x, Edge.reduce N y = v) →
      exp (u*(logSize T)^(0.5:ℝ)) ≤ A.card → exp (u*(logSize T)^(0.5:ℝ)) ≤ B.card →
      ‖∑ y, K y * Rect.shifted A β F y * Rect.shifted B γ G y‖^4 ≤
        (∑ y, ‖G y‖^4) * (∑ y, ‖F y‖^4) * ((T:ℝ)^8 * exp (-(gain u)*(logSize T)^(0.5:ℝ))) := by
  filter_upwards [shortScale_eventually hu M,(halfGain_lim hu).eventually (eventually_ge_atTop 5488)] with T h hsz
  intro N D₁ D₂ _ P U A B a b K β γ F G x hN ha hb hs hp hK hβ hγ h0 hg hA hB
  let f := shortPart (logSize T) P U D₁ D₂ (boundary T)
  have he : 0 < halfGain u T := exp_pos _
  have hδ : 0 ≤ allowance (halfGain u T) := by unfold allowance; positivity
  have hh := short_shifted (F:=F) x hm h.pos hN ha hb (matches_value f hK) (small_short hs)
    hδ (h.bias hu hs hp ha hA) (h.bias hu hs hp hb hB) hβ hγ h0 hg
  apply priced_pairing
  refine (mul_le_mul_of_nonneg_right hh he.le).trans ?_
  rw [mul_assoc _ _ (halfGain u T)]
  exact mul_le_mul_of_nonneg_left (short_cost N x hm h hsz hs hp) (by positivity)

end Qrt2.Band

end
end

section

/-! Extension from physical atoms to the two finite linear combinations.
Conjugation of the right-hand function is absorbed into that atom's phase
and its input. The support and its normalized fourth moment are unchanged. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate BigOperators

namespace Qrt2.Band
open Qrt2.Field Supply Edge Fejer Desieve

variable {N M T : ℕ} [NeZero N] {x : O}
  {q q' : Finset (Grid N) → (Grid N → Triple) → Prop} {C : ℝ}

def cross (W f g : Grid N → ℂ) : ℂ := ∑ y, W y * f y * conj (g y)

lemma cross_left (W g f f' : Grid N → ℂ) :
    ‖cross W (f+f') g‖ ≤ ‖cross W f g‖ + ‖cross W f' g‖ := by
  simp only [cross,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
  exact norm_add_le _ _

lemma cross_right (W f g g' : Grid N → ℂ) :
    ‖cross W f (g+g')‖ ≤ ‖cross W f g‖ + ‖cross W f g'‖ := by
  simp only [cross,Pi.add_apply,map_add,mul_add,sum_add_distrib]
  exact norm_add_le _ _

lemma cross_scale_left (W g : Grid N → ℂ) (c : ℂ) (f : Grid N → ℂ) :
    ‖cross W (c • f) g‖ ≤ ‖c‖ * ‖cross W f g‖ := by
  have h : cross W (c • f) g = c * cross W f g := by
    rw [cross,cross,mul_sum]
    exact sum_congr rfl fun y _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring
  exact (congrArg norm h).le.trans_eq (norm_mul _ _)

lemma cross_scale_right (W f : Grid N → ℂ) (c : ℂ) (g : Grid N → ℂ) :
    ‖cross W f (c • g)‖ ≤ ‖c‖ * ‖cross W f g‖ := by
  have h : cross W f (c • g) = conj c * cross W f g := by
    rw [cross,cross,mul_sum]
    exact sum_congr rfl fun y _ => by simp only [Pi.smul_apply,smul_eq_mul,map_mul]; ring
  rw [h,norm_mul,RCLike.norm_conj]

theorem cross_atom_bound (W : Grid N → ℂ) (hm : 0 < M) (hc : 0 ≤ C)
    (h : ∀ r s f g, PhysicalAtom T M x q r f → PhysicalAtom T M x q' s g →
      ‖cross W f g‖ ≤ C*r*s) :
    ∀ r s f g, Physical T M x q r f → Physical T M x q' s g →
      ‖cross W f g‖ ≤ C*r*s := by
  intro r s f g hf hg
  have hg' := Physical.nonneg hg hm
  have hleft : ‖cross W f g‖ ≤ r*(C*s) := by
    refine SpreadEnvelope.bound hf (fun z => ‖cross W z g‖) (mul_nonneg hc hg')
      (by simp [cross]) (cross_left W g) (cross_scale_left W g) ?_
    intro a z hz
    have ha := PhysicalAtom.nonneg hz hm
    have hright : ‖cross W z g‖ ≤ s*(C*a) := by
      refine SpreadEnvelope.bound hg (fun w => ‖cross W z w‖) (mul_nonneg hc ha)
        (by simp [cross]) (cross_right W z) (cross_scale_right W z) ?_
      intro b w hw
      exact (h a b z w hz hw).trans_eq (mul_comm _ _)
    exact hright.trans_eq (by ring)
  exact hleft.trans_eq (by ring)

omit [NeZero N] in
lemma conjugated_class {G : Grid N → ℂ} (hg : OnClass T M x G) :
    OnClass T M x (fun y => conj (G y)) :=
  fun y hy => hg y fun hh => hy (by simp [hh])

lemma conjugated_fourth (V : ℝ) (G : Grid N → ℂ) :
    fourth V (fun y => conj (G y)) = fourth V G := by
  unfold Desieve.fourth
  simp only [RCLike.norm_conj]

omit [NeZero N] in
lemma conjugated_shift (A : Finset (Grid N)) (γ G : Grid N → ℂ) (y : Grid N) :
    conj (Rect.shifted A γ G y) =
      Rect.shifted A (fun i => conj (γ i)) (fun u => conj (G u)) y := by
  simp only [Rect.shifted,map_expect,map_mul]

theorem physical_pair (W : Grid N → ℂ) (hm : 0 < M) (hc : 0 ≤ C)
    (h : ∀ (A B : Finset (Grid N)) (a b : Grid N → Triple) (β γ F G : Grid N → ℂ),
      Lift T A a → Lift T B b →
      (∀ i ∈ A, ofTriple (a i) ∈ modulus M) → (∀ i ∈ B, ofTriple (b i) ∈ modulus M) →
      q A a → q' B b → (∀ i, ‖β i‖ = 1) → (∀ i, ‖γ i‖ = 1) →
      OnClass T M x F → OnClass T M x G →
      ‖∑ y, W y * Rect.shifted A β F y * Rect.shifted B γ G y‖ ≤
        C * fourth (share M T) F * fourth (share M T) G) :
    ∀ r s f g, Physical T M x q r f → Physical T M x q' s g →
      ‖∑ y, W y * f y * conj (g y)‖ ≤ C*r*s := by
  refine cross_atom_bound W hm hc ?_
  rintro r s f g ⟨A,a,β,F,ha,ha₀,hq,hβ,hf,hf',rfl⟩
    ⟨B,b,γ,G,hb,hb₀,hq',hγ,hg,hg',rfl⟩
  have hγ' (i : Grid N) : ‖conj (γ i)‖ = 1 := by rw [RCLike.norm_conj,hγ]
  simp only [cross,conjugated_shift]
  have hh := h A B a b β (fun i => conj (γ i)) F (fun u => conj (G u))
    ha hb ha₀ hb₀ hq hq' hβ hγ' hf (conjugated_class hg)
  rw [conjugated_fourth] at hh
  have hv := share_pos hm T
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left hf' hc) hg'
    (fourth_nonneg hv _) (mul_nonneg hc ((fourth_nonneg hv _).trans hf')))

end Qrt2.Band

end
end

section

/-! Normalization on one residue class. The fixed modulus and powers
of the prime rate are absorbed before applying the physical envelope.
The estimates are uniform in the shifts, the kernels and both phases. -/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators ComplexConjugate

namespace Qrt2.Band
open Qrt2.Field Sieve Edge Fejer

variable {N M T : ℕ} [NeZero N] {u Z κ ε : ℝ} {x : O}
  {K β γ F G f g : Grid N → ℂ}
  {q q' : Finset (Grid N) → (Grid N → Triple) → Prop}

def rebate (u Z : ℝ) : ℝ := exp (-(gain u/8)*Z)

def expansion (κ Z : ℝ) : ℝ := exp (4*κ*Z)

structure Normalize (u ε : ℝ) (M T : ℕ) (Z : ℝ) : Prop where
  volume : (T:ℝ)^8 * exp (-(gain u)*Z) ≤ (Supply.share M T)^2 * rebate u Z ^ 4
  loss : ∀ κ : ℝ, κ ≤ gain u/100 →
    rebate u Z * expansion κ Z * expansion κ Z ≤ ε * (Supply.rate M T)^3

lemma normalize_share (hm : 0 < M)
    (h : (Supply.period M:ℝ)^2 ≤ exp (gain u/2 * Z)) :
    (T:ℝ)^8 * exp (-(gain u)*Z) ≤ (Supply.share M T)^2 * rebate u Z ^ 4 := by
  have hM : (0:ℝ) < Supply.period M := Nat.cast_pos.mpr (Supply.period_pos hm)
  have hh : (T:ℝ)^4 ≤ Supply.share M T * (Supply.period M:ℝ) := by
    rw [Supply.share,div_mul_cancel₀ _ (by positivity),Supply.volume]
    gcongr
    linarith
  calc
    _ ≤ (Supply.share M T * (Supply.period M:ℝ))^2 * exp (-(gain u)*Z) := by
      rw [show 8=4*2 by rfl,pow_mul]
      gcongr
    _ = (Supply.share M T)^2 * ((Supply.period M:ℝ)^2 * exp (-(gain u)*Z)) := by ring
    _ ≤ (Supply.share M T)^2 * (exp (gain u/2 * Z) * exp (-(gain u)*Z)) := by gcongr
    _ = _ := by
      rw [rebate,← exp_nat_mul,← exp_add]
      push_cast
      ring_nf

lemma normalize_rate (hu : 0 < u) (hε : 0 < ε) (hm : 0 < M)
    (ht : 1 < T) (hZ : 0 ≤ Z) (hκ : κ ≤ gain u/100)
    (h₁ : (ε*(Supply.constant M)^3)⁻¹ ≤ exp (gain u/50 * Z))
    (h₂ : (logSize T)^3 ≤ exp (gain u/50 * Z)) :
    rebate u Z * expansion κ Z * expansion κ Z ≤ ε * (Supply.rate M T)^3 := by
  have hr := Supply.constant_pos hm
  have hl := Real.log_pos (by exact_mod_cast ht : (1:ℝ) < T)
  have hg := gain_pos hu
  have hc : (log T)^3 ≤ exp (gain u/50 * Z) :=
    (pow_le_pow_left₀ hl.le (by rw [logSize]; linarith) 3).trans h₂
  have hb : (ε*(Supply.constant M)^3)⁻¹ * (log T)^3 ≤
      exp (gain u/50 * Z) * exp (gain u/50 * Z) :=
    mul_le_mul h₁ hc (by positivity) (exp_pos _).le
  have ha : (log T)^3 / (ε*(Supply.constant M)^3) ≤
      (rebate u Z * expansion κ Z * expansion κ Z)⁻¹ := by
    rw [div_eq_inv_mul]
    refine hb.trans ?_
    rw [rebate,expansion,← exp_add,← exp_add,← exp_add,← exp_neg,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hκ hZ,mul_nonneg hg.le hZ]
  have hx := one_div_le_one_div_of_le (by positivity) ha
  rw [one_div,inv_inv,one_div,inv_div] at hx
  rw [Supply.rate,div_pow,← mul_div_assoc]
  exact hx

lemma normalize_eventually (hu : 0 < u) (hε : 0 < ε) (hm : 0 < M)
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ T : ℕ in atTop, Normalize u ε M T ((logSize T)^t) := by
  have hg := gain_pos hu
  have he (d : ℝ) (hd : 0 < d) :
      Tendsto (fun T : ℕ => exp (d*(logSize T)^t)) atTop atTop :=
    tendsto_exp_atTop.comp (((tendsto_rpow_atTop ht).comp logSize_lim).const_mul_atTop hd)
  filter_upwards [eventually_gt_atTop 1,
    (he (gain u/2) (by positivity)).eventually (eventually_ge_atTop ((Supply.period M:ℝ)^2)),
    (he (gain u/50) (by positivity)).eventually (eventually_ge_atTop
      ((ε*(Supply.constant M)^3)⁻¹)),logSize_lim.eventually
      (log_cost ht (show 0 < gain u/50 by positivity) 3)] with T hT h₁ h₂ h₃
  have hl := logSize_pos hT
  refine ⟨normalize_share hm h₁,fun κ hκ => normalize_rate hu hε hm hT
    (by positivity) hκ h₂ ?_⟩
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  push_cast
  exact h₃

omit [NeZero N] in
lemma inBox_of_class (hf : Desieve.OnClass T M x F) : InBox T F := by
  intro y hy
  obtain ⟨z,hz,he⟩ := hf y hy
  exact ⟨z,(mem_filter.mp hz).1,he⟩

lemma Normalize.physical (hn : Normalize u ε M T Z) (hm : 0 < M) (hκ : κ ≤ gain u/100)
    (h : ∀ (A B : Finset (Grid N)) (a b : Grid N → Triple) (β γ F G : Grid N → ℂ),
      Lift T A a → Lift T B b →
      (∀ i ∈ A, ofTriple (a i) ∈ Supply.modulus M) →
      (∀ i ∈ B, ofTriple (b i) ∈ Supply.modulus M) →
      q A a → q' B b → (∀ i, ‖β i‖ = 1) → (∀ i, ‖γ i‖ = 1) →
      Desieve.OnClass T M x F → Desieve.OnClass T M x G →
      ‖∑ y, K y * Rect.shifted A β F y * Rect.shifted B γ G y‖^4 ≤
        (∑ y, ‖G y‖^4) * (∑ y, ‖F y‖^4) * ((T:ℝ)^8 * exp (-(gain u)*Z)))
    (hf : Physical T M x q (expansion κ Z) f) (hg : Physical T M x q' (expansion κ Z) g) :
    ‖∑ y, K y * f y * conj (g y)‖ ≤ ε * Supply.share M T * (Supply.rate M T)^3 := by
  have hv := Supply.share_pos hm T
  have hr : 0 ≤ rebate u Z := (exp_pos _).le
  refine (physical_pair K hm (mul_nonneg hv.le hr) ?_ _ _ _ _ hf hg).trans ?_
  swap
  · refine (le_of_eq (by ring : Supply.share M T * rebate u Z * expansion κ Z *
      expansion κ Z = Supply.share M T * (rebate u Z * expansion κ Z * expansion κ Z))).trans ?_
    exact (mul_le_mul_of_nonneg_left (hn.loss κ hκ) hv.le).trans_eq (by ring)
  intro A B a b β γ F G ha hb ha₀ hb₀ hq hq' hβ hγ hF hG
  refine Desieve.normalize hv hr _ _ ((h A B a b β γ F G
    ha hb ha₀ hb₀ hq hq' hβ hγ hF hG).trans ?_)
  exact mul_le_mul_of_nonneg_left hn.volume (by positivity)

theorem long_physical (hu : 0 < u) (M : ℕ) (hm : 0 < M)
    (hκ : κ ≤ gain u/100) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N] {P U : Factors} {r s : ℝ}
      {K f g : Grid N → ℂ} {x : O},
      32*T < N → r ∈ Set.Icc u 1 → s ∈ Set.Icc u 1 →
      SplitData T M P U (selLevel r T) (selLevel s T) (boundary T) (gain u) →
      (∀ p ∈ P ∪ U, p.absNorm ≤ T^2) →
      (∀ y ∈ Supply.box3 (5*T:ℝ), K (Edge.reduce N y) =
        ((longPart (logSize T) P U (selLevel r T) (selLevel s T) (boundary T)).value
          (ofTriple y):ℂ)) →
      Physical T M x (fun A _ => exp ((r+u)*logSize T) ≤ A.card)
        (exp (4*κ*logSize T)) f →
      Physical T M x (fun A _ => exp ((s+u)*logSize T) ≤ A.card)
        (exp (4*κ*logSize T)) g →
      ‖∑ y, K y * f y * conj (g y)‖ ≤ ε * Supply.share M T * (Supply.rate M T)^3 := by
  filter_upwards [long_estimate hu,normalize_eventually hu hε hm zero_lt_one] with T hh hn
  intro N _ P U r s K f g x hN hr hs hd hp hK hf hg
  rw [rpow_one] at hn
  refine hn.physical hm hκ ?_ hf hg
  intro A B a b β γ F G ha hb _ _ hA hB hβ hγ hF hG
  exact hh hN ha hb hr hs hd hp hK hβ hγ (inBox_of_class hF) (inBox_of_class hG) hA hB

theorem short_physical (hu : 0 < u) (M : ℕ) (hm : 0 < M)
    (hκ : κ ≤ gain u/100) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ {N D₁ D₂ : ℕ} [NeZero N] {P U : Factors}
      {K f g : Grid N → ℂ} {x : O},
      32*T < N → SplitData T M P U D₁ D₂ (boundary T) (gain u) →
      (∀ p ∈ P ∪ U, p.absNorm ≤ T^2) →
      (∀ y ∈ Supply.box3 (5*T:ℝ), K (Edge.reduce N y) =
        ((shortPart (logSize T) P U D₁ D₂ (boundary T)).value (ofTriple y):ℂ)) →
      Physical T M x (fun A _ => exp (u*(logSize T)^(0.5:ℝ)) ≤ A.card)
        (exp (4*κ*(logSize T)^(0.5:ℝ))) f →
      Physical T M x (fun A _ => exp (u*(logSize T)^(0.5:ℝ)) ≤ A.card)
        (exp (4*κ*(logSize T)^(0.5:ℝ))) g →
      ‖∑ y, K y * f y * conj (g y)‖ ≤ ε * Supply.share M T * (Supply.rate M T)^3 := by
  filter_upwards [short_estimate hu M hm,normalize_eventually hu hε hm
    (by norm_num : (0:ℝ)<0.5)] with T hh hn
  intro N D₁ D₂ _ P U K f g x hN hd hp hK hf hg
  refine hn.physical hm hκ ?_ hf hg
  intro A B a b β γ F G ha hb ha₀ _ hA hB hβ hγ _ hG
  exact hh (F:=F) x hN ha hb hd hp hK hβ hγ ha₀ hG hA hB

end Qrt2.Band

end
end

section

/-! Support of a physical envelope and its stability under multiplication
by a tame factor. Only active physical coefficients need a lift. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Qrt2.Band
open Qrt2.Field Edge Fejer

variable {N T M : ℕ} [NeZero N] {x : O}
  {q : Finset (Grid N) → (Grid N → Triple) → Prop}
  {B R d : ℝ} {f : Grid N → ℂ} {w U : Freq N → ℂ}

theorem physical_support (hf : Physical T M x q R f)
    (y : Grid N) (hy : y ∉ cell N M T x) : f y = 0 := by
  induction hf with
  | atom h =>
    obtain ⟨A,a,β,G,ha,ha₀,_,_,hg,_,rfl⟩ := h
    exact Desieve.cell_support ha ha₀ hg β y hy
  | zero => rfl
  | add _ _ h₁ h₂ => simp only [Pi.add_apply,h₁,h₂,zero_add]
  | scale c _ hh => simp only [Pi.smul_apply,hh,smul_zero]
  | mono _ _ hh => exact hh

theorem tame_translate (hm : 0 < M) (hd : 0 ≤ d) (hw : IdealTame M d B w)
    (hu : ∀ h : Grid N, idealTiny M d h → Physical T M x q R (fun y => synth U (y-h))) :
    Physical T M x q (B*R) (synth (w*U)) := by
  have hr := Physical.nonneg (hu 0 (idealTiny.zero _ _ hd)) hm
  let F (h : Grid N) (y : Grid N) := synth U (y-h)
  have he : synth (w*U) = ∑ h, synth w h • F h := by
    funext y
    simp only [synth_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,F]
  have hh (h : Grid N) (_ : h ∈ univ) :
      Physical T M x q (‖synth w h‖ * R) (synth w h • F h) := by
    by_cases h₀ : synth w h = 0
    · rw [h₀,norm_zero,zero_mul,zero_smul]
      exact .zero
    exact .scale _ (hu h (hw.loc _ h₀))
  rw [he]
  exact (SpreadEnvelope.sum univ hh).mono (by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hw.mass hr)

theorem tame_physical (hm : 0 < M) (hw : IdealTame M ((T:ℝ)/2) B w)
    (hu : ∀ h : Grid N, idealTiny M ((T:ℝ)/2) h →
      Physical T M x q R (fun y => synth U (y-h))) :
    Physical T M x q (B*R) (synth (w*U)) :=
  tame_translate hm (by positivity) hw hu

end Qrt2.Band

end
end

section

/-! From the frequency decomposition to physical atoms on a single
residue class. The normalization of the input is at most one uniformly
in the class, by a count of all the primes in the input box. -/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology

namespace Qrt2.Band
open Qrt2.Field Edge Fejer Supply

variable {N T M : ℕ} [NeZero N] {x : O}
  {s : Finset (Grid N)} {β F : Grid N → ℂ} {w : Freq N → ℂ}
  {A B : ℝ}

lemma primeBox_share (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ((primeBox T).card:ℝ) ≤ share M T := by
  let C := Supply.density / phiK 1 + 1
  have hd := density_limit (m:=1) (a:=0) (by decide) (isUnit_residue (by simp))
  have hl : Supply.density / phiK 1 < C := lt_add_one _
  filter_upwards [hd.eventually (gt_mem_nhds hl),eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (C * (Supply.period M:ℝ)))] with T h ht hh
  change C * (Supply.period M:ℝ) ≤ log T at hh
  have ht' : (1:ℝ) < T := by exact_mod_cast ht
  have hp := log_pos ht'
  have hb : (0:ℝ) < Supply.period M := Nat.cast_pos.mpr (Supply.period_pos hm)
  have hv : (T:ℝ)^4 ≤ Supply.volume T := by
    unfold Supply.volume
    gcongr
    linarith
  refine (Nat.cast_le.mpr (card_le_card (primeBox_sub T))).trans ?_
  have h' : ((countSet 1 0 T).card:ℝ) * log T / (T:ℝ)^4 ≤ C := h.le
  rw [div_le_iff₀ (by positivity)] at h'
  rw [share,le_div_iff₀ (by positivity)]
  refine le_trans ?_ hv
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_right h' hb.le,
    mul_le_mul_of_nonneg_right hh (show 0 ≤ (T:ℝ)^4 by positivity)]

lemma fourth_translate (d : ℝ) (F : Grid N → ℂ) (h : Grid N) :
    Desieve.fourth d (fun y => F (y-h)) = Desieve.fourth d F := by
  have he : (∑ y, ‖F (y-h)‖^4) = ∑ y, ‖F y‖^4 :=
    Equiv.sum_comp (Equiv.subRight h) (fun y => ‖F y‖^4)
  rw [Desieve.fourth,Desieve.fourth,he]

omit [NeZero N] in
lemma tiny_lifts (h : ∀ i ∈ s, idealTiny M ((T:ℝ)/2) i) :
    ∃ a : Grid N → Triple, Lift T s a ∧ ∀ i ∈ s, ofTriple (a i) ∈ modulus M := by
  unfold idealTiny at h
  choose! a ha hn hr using h
  refine ⟨a,fun i hi => ⟨ha i hi,(hn i hi).trans (by linarith [norm_nonneg (a i)])⟩,?_⟩
  exact fun i hi => Ideal.Quotient.eq_zero_iff_mem.mp (hr i hi)

omit [NeZero N] in
lemma tiny_translate {h : Grid N} (hh : idealTiny M ((T:ℝ)/2) h)
    (hf : ∀ u, F u ≠ 0 → ∃ y ∈ Sieve.classBox T M x, Edge.reduce N y = u) :
    Desieve.OnClass T M x (fun y => F (y-h)) := by
  obtain ⟨z,hz,hn,hr⟩ := hh
  have hm : ofTriple z ∈ modulus M := Ideal.Quotient.eq_zero_iff_mem.mp hr
  intro u hu
  obtain ⟨y,hy,he⟩ := hf _ hu
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hy
  refine ⟨y+z,mem_filter.mpr ⟨?_,?_⟩,?_⟩
  · rw [box_mem] at h₀ ⊢
    push_cast
    exact (norm_add_le _ _).trans (by linarith [norm_nonneg z])
  · rw [map_add,add_sub_right_comm]
    exact (modulus M).add_mem h₁ hm
  rw [map_add,hz,he,sub_add_cancel]

lemma circle_translate (hs : A ≤ s.card) (ht : ∀ i ∈ s, idealTiny M ((T:ℝ)/2) i)
    (hβ : ∀ i, ‖β i‖ = 1)
    (hf : ∀ u, F u ≠ 0 → ∃ y ∈ Sieve.classBox T M x, Edge.reduce N y = u)
    (hc : Desieve.fourth (share M T) F ≤ 1)
    (h : Grid N) (hh : idealTiny M ((T:ℝ)/2) h) :
    Physical T M x (fun S _ => A ≤ S.card) 1
      (fun y => synth (circle s id β * Fejer.wave F) (y-h)) := by
  obtain ⟨a,ha,ha₀⟩ := tiny_lifts ht
  refine .atom ⟨s,a,β,fun y => F (y-h),ha,ha₀,hs,hβ,tiny_translate hh hf,?_,?_⟩
  · rw [fourth_translate]; exact hc
  funext y
  simp only [synth_circle_mul,id_eq,synth_wave,Rect.shifted]
  exact expect_congr rfl fun i _ => by rw [sub_right_comm]

lemma spread_atom (hm : 0 < M) (hw : IdealSpreadAtom M ((T:ℝ)/2) A B w)
    (hf : ∀ u, F u ≠ 0 → ∃ y ∈ Sieve.classBox T M x, Edge.reduce N y = u)
    (hc : Desieve.fourth (share M T) F ≤ 1) :
    Physical T M x (fun s _ => A ≤ s.card) B (synth (w * Fejer.wave F)) := by
  obtain ⟨s,β,P,hs,ht,hβ,hp,rfl⟩ := hw
  have h := tame_physical hm hp (circle_translate hs ht hβ hf hc)
  rw [mul_one,← mul_assoc,mul_comm P] at h
  exact h

def through (F : Grid N → ℂ) : (Freq N → ℂ) →ₗ[ℂ] (Grid N → ℂ) where
  toFun w := synth (w * Fejer.wave F)
  map_add' w w' := by
    funext y
    simp only [synth,Pi.mul_apply,Pi.add_apply,add_mul,expect_add_distrib]
  map_smul' c w := by
    funext y
    simp only [synth,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      mul_assoc,← mul_expect]

lemma spread_input (hm : 0 < M) (hw : IdealSpread M ((T:ℝ)/2) A B w)
    (hf : ∀ u, F u ≠ 0 → ∃ y ∈ Sieve.classBox T M x, Edge.reduce N y = u)
    (hc : Desieve.fourth (share M T) F ≤ 1) :
    Physical T M x (fun s _ => A ≤ s.card) B (synth (w * Fejer.wave F)) := by
  have h := SpreadEnvelope.map (Q:=PhysicalAtom T M x (fun s _ => A ≤ s.card)) hw (through F)
    (by norm_num : (0:ℝ) ≤ 1) (fun r f h => by
      rw [mul_one]
      exact spread_atom hm h hf hc)
  rw [mul_one] at h
  exact h

section Single

variable [DecidableEq (Residue.Ring M)]

lemma single_fourth (hm : 0 < M) (hc : ((primeBox T).card:ℝ) ≤ share M T)
    (x : Residue.Ring M) :
    Desieve.fourth (share M T) (Packet.single N M T x) ≤ 1 := by
  have hv := share_pos hm T
  refine (pow_le_pow_iff_left₀ (Desieve.fourth_nonneg hv _) zero_le_one
    (by decide : 4 ≠ 0)).mp ?_
  rw [Desieve.fourth_pow hv,one_pow]
  apply div_le_one_of_le₀ _ hv.le
  let Q := Cell.part (Residue.res M) (primeBox T) x
  let S := Q.image (Edge.reduce N)
  have hs : S.card ≤ (primeBox T).card :=
    card_image_le.trans (card_le_card (filter_subset _ _))
  have hz (y : Grid N) (_ : y ∈ univ) (hy : y ∉ S) :
      ‖Packet.single N M T x y‖^4 = 0 := by
    rw [Packet.single,ite_eq_right hy,norm_zero,zero_pow (by decide : 4≠0)]
  rw [← sum_subset (subset_univ S) hz]
  have hb (y : Grid N) (_ : y ∈ S) : ‖Packet.single N M T x y‖^4 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (Packet.single_le _ _)
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr hs).trans hc

lemma single_class (x : O) (u : Grid N)
    (h : Packet.single N M T (Ideal.Quotient.mk (modulus M) x) u ≠ 0) :
    ∃ y ∈ Sieve.classBox T M x, Edge.reduce N y = u := by
  obtain ⟨y,hy,he⟩ := Packet.single_support h
  exact ⟨y,mem_filter.mpr ⟨box_mem.mpr (Packet.part_small hy),
    Ideal.Quotient.eq.mp (mem_filter.mp hy).2⟩,he⟩

theorem spread_single (hm : 0 < M) (hc : ((primeBox T).card:ℝ) ≤ share M T)
    (x : O) (hw : IdealSpread M ((T:ℝ)/2) A B w) :
    Physical T M x (fun s _ => A ≤ s.card) B
      (synth (w * Fejer.wave (Packet.single N M T (Ideal.Quotient.mk (modulus M) x)))) :=
  spread_input hm hw (single_class x) (single_fourth hm hc _)

end Single

theorem spread_physical (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N] [DecidableEq (Residue.Ring M)]
      (x : O) {A B : ℝ} {w : Freq N → ℂ}, IdealSpread M ((T:ℝ)/2) A B w →
      Physical T M x (fun s _ => A ≤ s.card) B
        (synth (w * Fejer.wave (Packet.single N M T (Ideal.Quotient.mk (modulus M) x)))) := by
  filter_upwards [primeBox_share hm] with T hc
  intro N _ _ x A B w hw
  exact spread_single hm hc x hw

end Qrt2.Band

end
end

section

/-!
Uniform choices of the approximation degree and the shorter observation
lengths. The degree of the main polynomial may be chosen before the
individual bands are known.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Qrt2.Desieve
open Qrt2.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open Real (log_pos le_log_iff_exp_le log_le_iff_le_exp exp_le_one_iff
  rpow_nonneg one_le_rpow rpow_le_rpow_of_exponent_le)
open Fejer (logSize logSize_pos logSize_lim)


def rounds (T : ℕ) := ⌈(logSize T)^(0.064:ℝ)⌉₊

structure Heights (η K κ H₀ ε : ℝ) (T : ℕ) : Prop where
  active : 0 < rounds T
  radius : (2 + K*(1+(rounds T:ℝ)^7)) * (2*(T:ℝ)^(1-2*η)) ≤ (T:ℝ)/2
  work : K*(1+(rounds T:ℝ)^7) ≤ κ*(logSize T)^(0.5:ℝ)
  Hlow : H₀ ≤ (logSize T)^(0.5:ℝ)
  Hhigh : (logSize T)^(0.5:ℝ) ≤ ε*logSize T
  Hle : (logSize T)^(0.5:ℝ) ≤ logSize T
  short : ∀ A : ℝ, 200 ≤ A → A ≤ (logSize T)^(0.65:ℝ) →
    0 < degree A ∧ degree A ≤ rounds T ∧
      (¬near A (logSize T) → H₀ ≤ height A ∧ height A ≤ ε*logSize T)

variable {η K κ H₀ ε : ℝ} {T : ℕ}

lemma rounds_bound (hK : 1 ≤ K) (ht : 1 ≤ logSize T) :
    K * (1+(rounds T:ℝ)^7) ≤ 129*K*(logSize T)^(0.448:ℝ) := by
  have hl := zero_lt_one.trans_le ht
  have hr : (rounds T:ℝ) ≤ 2 * (logSize T)^(0.064:ℝ) := by
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ (logSize T)^(0.064:ℝ))).le.trans
    linarith only [one_le_rpow ht (by norm_num : (0:ℝ) ≤ 0.064)]
  have he : (rounds T:ℝ)^7 ≤ 128 * (logSize T)^(0.448:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hr 7).trans_eq ?_
    rw [mul_pow,← Real.rpow_mul_natCast hl.le]
    norm_num
  have hp := one_le_rpow ht (by norm_num : (0:ℝ) ≤ 0.448)
  have hk := zero_le_one.trans hK
  linarith only [mul_le_mul_of_nonneg_left he hk,mul_le_mul_of_nonneg_left hp hk]

lemma rounds_radius (hη : Fejer.regular η) (ht : 2 ≤ T) (hl : 1 ≤ logSize T)
    (ha : 12*logSize T ≤ (T:ℝ)^η) (hw : K*(1+(rounds T:ℝ)^7) ≤ logSize T) :
    (2 + K*(1+(rounds T:ℝ)^7)) * (2*(T:ℝ)^(1-2*η)) ≤ (T:ℝ)/2 := by
  have hT : 1 ≤ (T:ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have hT' := zero_lt_one.trans_le hT
  have hh := ha.trans (rpow_le_rpow_of_exponent_le hT (show η ≤ 2*η by linarith [hη.1]))
  rw [Real.rpow_sub hT',Real.rpow_one]
  field_simp
  linarith only [hh,hw,hl]

theorem heights_late (hη : Fejer.regular η) (hK : 1 ≤ K) (hκ : 0 < κ)
    (_hH : 0 < H₀) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, Heights η K κ H₀ ε T := by
  filter_upwards [eventually_ge_atTop (2:ℕ), Fejer.logSize_small hη 12,
    logSize_lim.eventually (eventually_ge_atTop (1:ℝ)),
    logSize_lim.eventually (power_limit (show (0.448:ℝ)<0.5 by norm_num) hκ (129*K)),
    logSize_lim.eventually (cost_power (show (0.448:ℝ)<1 by norm_num) (129*K)),
    logSize_lim.eventually (power_limit (show (0.5:ℝ)<1 by norm_num) hε 1),
    logSize_lim.eventually ((tendsto_rpow_atTop (show (0:ℝ)<0.5 by norm_num)).eventually
      (eventually_ge_atTop H₀)),
    logSize_lim.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop H₀))]
    with T ht h₁ hl h₂ h₃ h₄ h₅ h₆
  rw [Real.rpow_one] at h₃
  rw [Real.rpow_one,one_mul] at h₄
  have hL := logSize_pos ht
  have hd := rounds_bound hK hl
  have hm : (logSize T)^(0.5:ℝ) ≤ logSize T :=
    (rpow_le_rpow_of_exponent_le hl (show (0.5:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  refine ⟨Nat.ceil_pos.mpr (by positivity),rounds_radius hη ht hl h₁ (hd.trans h₃),
    hd.trans h₂,h₅,h₄,hm,?_⟩
  intro A ha ha'
  have hA : 1 ≤ A := by linarith
  have hle := ha'.trans ((rpow_le_rpow_of_exponent_le hl
    (show (0.65:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
  refine ⟨Nat.ceil_pos.mpr (by positivity),Nat.ceil_mono ?_,?_⟩
  · exact (Real.rpow_le_rpow (zero_le_one.trans hA) hle
      (show (0:ℝ) ≤ 0.011 by norm_num)).trans (rpow_le_rpow_of_exponent_le hl (by norm_num))
  intro hn
  have hlog := h₆.trans (lt_of_not_ge hn).le
  refine ⟨hlog.trans (rpow_le_rpow_of_exponent_le hA (by norm_num)),?_⟩
  exact (Real.rpow_le_rpow (zero_le_one.trans hA) hle
    (show (0:ℝ) ≤ 0.22 by norm_num)).trans
      ((rpow_le_rpow_of_exponent_le hl (by norm_num)).trans h₄)

end Qrt2.Desieve

end
end

section

/-!
Physical approximants on the two ranges of the log-norm parameter.
The linear combination is charged separately from the loss in replacing
the original function.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Qrt2.Desieve
open Qrt2.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open Real (log_pos le_log_iff_exp_le log_le_iff_le_exp exp_le_one_iff
  rpow_nonneg one_le_rpow rpow_le_rpow_of_exponent_le)
open Fejer (logSize logSize_pos logSize_lim)
open Fejer (Physical)
open Edge (Grid)
open Packet (RegularFibre)


def leak (A L c : ℝ) : ℝ :=
  (1/2:ℝ)^degree A + exp (-c*L^(0.35:ℝ)) + exp (-c*L) +
    if near A L then 0 else exp (-c*height A)

lemma leak_nonneg (A L c : ℝ) : 0 ≤ leak A L c := by
  unfold leak
  split <;> positivity

variable {R T M N : ℕ} {x : O} {g : Grid N → ℂ} {A L K ζ u c C κ K' C' c' : ℝ}

lemma leak_le (ha : 0 ≤ A) (hl : 0 ≤ L) (hc : 0 ≤ c) : leak A L c ≤ 4 := by
  have h₀ : (1/2:ℝ)^degree A ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h₁ := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
    (rpow_nonneg hl (0.35:ℝ)))
  have h₂ := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hl)
  have h₃ := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
    (show 0 ≤ height A by unfold height; positivity))
  unfold leak
  split <;> linarith

lemma leak_mono (ha : 0 ≤ A) (hl : 0 ≤ L) (hc : c' ≤ c) :
    leak A L c ≤ leak A L c' := by
  have hh : 0 ≤ height A := by unfold height; positivity
  unfold leak
  split <;> gcongr

lemma fibre_mono {ι : Type} {s : Finset ι} {a : ι → Triple}
    (hf : RegularFibre R T ζ K C s a) (hT : 2 ≤ T) (hk : K ≤ K') (hC : C ≤ C') :
    RegularFibre R T ζ K' C' s a := by
  have hl := logSize_pos hT
  intro p hp v
  exact (hf p hp v).trans (by gcongr)

variable [NeZero N]

structure Wave (R T M : ℕ) (x : O) (ζ u K c C κ : ℝ) (g : Grid N → ℂ) : Prop where
  energy : ∑ y, ‖g y‖^2 ≤ share M T * (K*Supply.rate M T)^2
  approx : ∀ A : ℝ, log R ≤ A → A ≤ (logSize T)^(0.65:ℝ) → Regular A →
    ∃ G : Grid N → ℂ,
      (∑ y, ‖g y-G y‖^2) ≤ share M T * (K*Supply.rate M T*leak A (logSize T) c)^2 ∧
      (if near A (logSize T) then
        Physical T M x (RegularFibre R T ζ K C)
          (K * Supply.rate M T * exp (work K A)) G
      else
        Physical T M x (fun s _ => exp (u * height A) ≤ s.card)
          (K * exp (work K A + 2*κ*height A)) G)

theorem Wave.mono (h : Wave R T M x ζ u K c C κ g) (hm : 0 < M) (ht : 2 ≤ T)
    (hK : 0 ≤ K) (hk : K ≤ K') (hc : c' ≤ c) (hC : C ≤ C') :
    Wave R T M x ζ u K' c' C' κ g := by
  have hv := share_pos hm T
  have hr := rate_pos hm ht
  have hl := logSize_pos ht
  have hk' := hK.trans hk
  refine ⟨h.energy.trans (by gcongr),?_⟩
  intro A ha ha' hs
  obtain ⟨G,hG,hg⟩ := h.approx A ha ha' hs
  have hA : 0 ≤ A := by linarith only [hs.1]
  have h₁ := leak_nonneg A (logSize T) c
  have h₂ := leak_mono hA hl.le hc
  have h₃ : work K A ≤ work K' A := by unfold work; gcongr
  refine ⟨G,hG.trans (by gcongr),?_⟩
  split at hg
  · rename_i hn
    rw [ite_eq_left hn]
    exact hg.weaken (fun _ _ _ h => fibre_mono h ht hk hC) (by gcongr)
  rename_i hn
  rw [ite_eq_right hn]
  exact hg.weaken (fun _ _ _ h => h) (by gcongr)

end Qrt2.Desieve

end
end

section

section
/-!
Realizing the normalized sifting functions on the grid. Only a single
physical cell enters the telescoping argument.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Qrt2.Desieve
open Qrt2.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open Real (log_pos le_log_iff_exp_le log_le_iff_le_exp exp_le_one_iff
  rpow_nonneg one_le_rpow rpow_le_rpow_of_exponent_le)
open Fejer (logSize logSize_pos logSize_lim)
open Fejer (Physical)
open Edge (Grid)
open Packet (RegularFibre)


variable {R M N T : ℕ} {x : O} {P U : Factors} {A : ℝ}

def multiplier (N T M : ℕ) (x : O) (P : Factors) (u : Grid N) : ℂ :=
  ∑ y ∈ classBox (3*T) M x,
    if Edge.reduce N y = u then (sigma P (ofTriple y) : ℂ) else 0

lemma multiplier_class (hN : 32*T < N) (M : ℕ) (x : O) (P : Factors) :
    Represents T M x (multiplier N T M x P) (sigma P) := by
  intro y hy
  unfold multiplier
  rw [sum_eq_single_of_mem _ hy]
  · simp
  intro z hz hne
  exact ite_eq_right (fun he => hne
    (small_injective hN (class_small hz) (class_small hy) he))

lemma multiplier_off {u : Grid N} (h : u ∉ cell N M T x) (P : Factors) :
    multiplier N T M x P u = 0 := by
  unfold multiplier
  exact sum_eq_zero fun y hy => ite_eq_right (fun he => h (mem_image.mpr ⟨y,hy,he⟩))

def step (N T M : ℕ) (x : O) (P U : Factors) :=
  multiplier N T M x P - multiplier N T M x U

lemma step_class (hN : 32*T < N) (M : ℕ) (x : O) (P U : Factors) :
    Represents T M x (step N T M x P U) (fun y => sigma P y - sigma U y) := by
  intro y hy
  rw [step,Pi.sub_apply,multiplier_class hN M x P y hy,
    multiplier_class hN M x U y hy,Complex.ofReal_sub]

lemma sigma_max (hr : Regular A) (hp : ∀ p ∈ P, Prime p)
    (hP : ∀ p ∈ P, (p.absNorm:ℝ) ≤ exp (2*A)) (hu : U ⊆ P) (y : O) :
    sigma U y ∈ Set.Icc (0:ℝ) (A^(16384:ℝ)) := by
  have hq (p) (h : p ∈ U) := hp p (hu h)
  exact ⟨sigma_nonneg hq y,(sigma_le hq y).trans ((loss_mono hu (by norm_num)).trans
    ((loss_increasing P (by norm_num) (by norm_num)).trans (hr.2 P hp hP)))⟩

lemma step_bound (hN : 32*T < N) (M : ℕ) (x : O) (hr : Regular A)
    (hp : ∀ p ∈ P, Prime p) (hP : ∀ p ∈ P, (p.absNorm:ℝ) ≤ exp (2*A))
    (hu : U ⊆ P) (v : Grid N) : ‖step N T M x P U v‖ ≤ A^(32769:ℝ) := by
  have ha : 1 ≤ A := by linarith only [hr.1]
  by_cases h : v ∈ cell N M T x
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [step_class hN M x P U y hy,Complex.norm_real,Real.norm_eq_abs]
    obtain ⟨h₁,h₂⟩ := sigma_max hr hp hP hu (ofTriple y)
    obtain ⟨h₃,h₄⟩ := sigma_max hr hp hP Subset.rfl (ofTriple y)
    exact (abs_le.mpr ⟨by linarith only [h₂,h₃],by linarith only [h₁,h₄]⟩ :
      |sigma P (ofTriple y) - sigma U (ofTriple y)| ≤ A^(16384:ℝ)).trans
        (rpow_le_rpow_of_exponent_le ha (by norm_num))
  rw [step,Pi.sub_apply,multiplier_off h,multiplier_off h,sub_self,norm_zero]
  positivity

variable [NeZero N] {W f g : Grid N → ℂ}

def value (T M : ℕ) (x : O) (f g : Grid N → ℂ) (P : Factors) : ℂ :=
  ∑ y, multiplier N T M x P y * f y * conj (g y)

lemma value_sub (T M : ℕ) (x : O) (f g : Grid N → ℂ) (P U : Factors) :
    value T M x f g P - value T M x f g U =
      ∑ y, step N T M x P U y * f y * conj (g y) := by
  simp only [value,step,Pi.sub_apply,sub_mul,sum_sub_distrib]

lemma value_total (hN : 32*T < N) (g : Grid N → ℂ)
    (hw : Represents T M x W (fun y => sigma P y - 1))
    (hf : ∀ y ∉ cell N M T x, f y = 0) :
    value T M x f g P - value T M x f g ∅ = ∑ y, W y * f y * conj (g y) := by
  rw [value_sub]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : y ∈ cell N M T x
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    simp only [step_class hN M x P ∅ z hz,sigma_empty,hw z hz]
  simp [hf y h]

end Qrt2.Desieve
end
end

section
/-!
Each replacement error is normalized by a fixed multiple of the target
energy. This keeps constants which may depend on the level confined to
terms already known to decay with the large box.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Qrt2.Desieve
open Qrt2.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open Real (log_pos le_log_iff_exp_le log_le_iff_le_exp exp_le_one_iff
  rpow_nonneg one_le_rpow rpow_le_rpow_of_exponent_le)
open Fejer (logSize logSize_pos logSize_lim)
open Fejer (Physical)
open Edge (Grid)
open Packet (RegularFibre)


variable {R M N T : ℕ} {x : O} {P U : Factors} {A L K ζ u c C κ d : ℝ}

def charge (M T : ℕ) (K : ℝ) := 6 * K^2 * share M T * (Supply.rate M T)^2

def overhead (A L K c : ℝ) := K * A^(32769:ℝ) * leak A L c

lemma charge_nonneg (hm : 0 < M) (T : ℕ) (K : ℝ) : 0 ≤ charge M T K := by
  have hv := share_pos hm T
  unfold charge
  positivity

lemma near_charge (hm : 0 < M) (hk : 1 ≤ K) (hd : 0 ≤ d) (w : ℝ) :
    share M T * d * (K * Supply.rate M T * exp w) * (K * Supply.rate M T * exp w) ≤
      K * d * (exp w)^2 * charge M T K := by
  have hv := share_pos hm T
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 6*K by linarith)
    (show 0 ≤ share M T * d * K^2 * (Supply.rate M T)^2 * (exp w)^2 by positivity)]

lemma far_charge (hm : 0 < M) (hd : 0 ≤ d) (w : ℝ)
    (hc : 1 ≤ C * (logSize T)^2 * (Supply.rate M T)^2) :
    share M T * d * (K * exp w) * (K * exp w) ≤
      C * (logSize T)^2 * d * (exp w)^2 * charge M T K := by
  have hv := share_pos hm T
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ 6 * (C * (logSize T)^2 * (Supply.rate M T)^2) by linarith)
    (show 0 ≤ share M T * d * K^2 * (exp w)^2 by positivity)]

lemma charge_level (hm : 0 < M) (ht : 2 ≤ T)
    (hc : 1/(3*constant M)^2 ≤ C) :
    1 ≤ C * (logSize T)^2 * (Supply.rate M T)^2 := by
  have hz := constant_pos hm
  have hlog := log_pos (show 1 < (T:ℝ) by exact_mod_cast ht)
  rw [div_le_iff₀ (by positivity)] at hc
  rw [logSize,Supply.rate]
  field_simp
  linarith only [hc]

lemma replacement_cost {V p : ℝ} (hV : 0 ≤ V) (hA : 0 ≤ A) (hk : 1 ≤ K)
    (hd : 0 ≤ d) (hd' : d ≤ 4) :
    V*A^(32769:ℝ) * (K*p*(K*p*d) + K*p*d*(K*p) + K*p*d*(K*p*d)) ≤
      K*A^(32769:ℝ)*d * (6*K^2*V*p^2) := by
  have h : 2+d ≤ 6*K := by linarith
  linarith only [mul_le_mul_of_nonneg_right h
    (show 0 ≤ V*A^(32769:ℝ)*K^2*p^2*d by positivity)]

lemma near_split (h : near A L) :
    cost A L K ζ u c C κ =
      overhead A L K c + K * price A (nearBias A L K ζ C) * (exp (work K A))^2 := by
  simp only [cost,ite_eq_left h,nearCost,smooth,overhead,leak,add_zero]

lemma far_split (h : ¬near A L) :
    cost A L K ζ u c C κ =
      overhead A L K c + C * L^2 * price A (farBias A L u C) *
        (exp (work K A + 2*κ*height A))^2 := by
  simp only [cost,ite_eq_right h,farCost,smooth,overhead,leak]
  ring

variable [NeZero N] {f g F G : Grid N → ℂ}

lemma replacement (hm : 0 < M) (ht : 2 ≤ T) (hN : 32*T < N)
    (hk : 1 ≤ K) (hc : 0 ≤ c) (hr : Regular A)
    (hp : ∀ p ∈ P, Prime p) (hP : ∀ p ∈ P, (p.absNorm:ℝ) ≤ exp (2*A))
    (hu : U ⊆ P)
    (hf : Wave R T M x ζ u K c C κ f) (hg : Wave R T M x ζ u K c C κ g)
    (hF : ∑ y, ‖f y-F y‖^2 ≤ share M T * (K*Supply.rate M T*leak A (logSize T) c)^2)
    (hG : ∑ y, ‖g y-G y‖^2 ≤ share M T * (K*Supply.rate M T*leak A (logSize T) c)^2) :
    ‖(value T M x f g P - value T M x f g U) -
      (∑ y, step N T M x P U y * F y * conj (G y))‖ ≤
      overhead A (logSize T) K c * charge M T K := by
  have hA : 0 ≤ A := by linarith only [hr.1]
  have hv := (share_pos hm T).le
  have hr' := mul_nonneg (zero_le_one.trans hk) (rate_pos hm ht).le
  have hd := leak_nonneg A (logSize T) c
  have hd' := leak_le hA (logSize_pos ht).le hc
  have he := mul_nonneg hr' hd
  rw [value_sub]
  exact (l2_difference hv (by positivity) hr' hr' he he (step_bound hN M x hr hp hP hu)
    hf.energy hg.energy hF hG).trans (replacement_cost hv hA hk hd hd')

end Qrt2.Desieve
end
end

section
/-!
Passing from translated atoms to approximations and then back to the two
physical functions. Fresh prime ideals are used only in the bias of the atoms.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Qrt2.Desieve
open Qrt2.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open Real (log_pos le_log_iff_exp_le log_le_iff_le_exp exp_le_one_iff
  rpow_nonneg one_le_rpow rpow_le_rpow_of_exponent_le)
open Fejer (logSize logSize_pos logSize_lim)
open Fejer (Physical)
open Edge (Grid)
open Packet (RegularFibre)


variable {R M N T : ℕ} {x : O} {P U : Factors} {A K ζ u c C κ δ d : ℝ}
  {F G f g : Grid N → ℂ} [NeZero N]
  {q : Finset (Grid N) → (Grid N → Triple) → Prop}

lemma physical_step (hm : 0 < M) (ht : 2 ≤ T) (hN : 32*T < N)
    (hs : Spacious T M) (hr : Regular A) (hl : A ≤ (logSize T)^(0.65:ℝ))
    (hu : U ⊆ P) (hp : ∀ p ∈ P, Prime p) (ho : ∀ p ∈ P, ¬p ∣ modulus M)
    (hP : ∀ p ∈ P, (p.absNorm:ℝ) ≤ exp (2*A))
    (hU : ∀ p ∈ P \ U, exp A ≤ (p.absNorm:ℝ)) (hδ : 0 ≤ δ)
    (hq : ∀ s a, Lift T s a → q s a → Bias (P \ U) T s a δ)
    (hF : Physical T M x q d F) (hG : Physical T M x q d G) :
    ‖∑ y, step N T M x P U y * F y * conj (G y)‖ ≤ share M T * price A δ * d * d := by
  have hA : 0 ≤ A := by linarith only [hr.1]
  refine physical_pair _ hm (mul_nonneg (share_pos hm T).le (price_nonneg hA hδ))
    ?_ d d F G hF hG
  intro s t a b β γ f g ha hb ha₀ hb₀ hq₁ hq₂ hβ hγ _ hg
  exact remove_band hm (by omega) hN hs hr hl hu hp ho hP hU (step_class hN M x P U)
    ha hb ha₀ hb₀ hδ (hq s a ha hq₁) (hq t b hb hq₂) hg hβ hγ

lemma step_estimate (hm : 0 < M) (ht : Tall T) (hN : 32*T < N)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hc : 0 < c) (hC : 1 ≤ C)
    (hC' : 4/log 2 ≤ C) (hc' : 1/(3*constant M)^2 ≤ C)
    (hs : Spacious T M)
    (hR : log R ≤ A) (hl : A ≤ (logSize T)^(0.65:ℝ)) (hr : Regular A)
    (hu : U ⊆ P) (hp : ∀ p ∈ P, goodAt R ζ p) (ho : ∀ p ∈ P, ¬p ∣ modulus M)
    (hP : ∀ p ∈ P, (p.absNorm:ℝ) ≤ exp (2*A))
    (hU : ∀ p ∈ P \ U, exp A ≤ (p.absNorm:ℝ))
    (hf : Wave R T M x ζ u K c C κ f) (hg : Wave R T M x ζ u K c C κ g) :
    ‖value T M x f g P - value T M x f g U‖ ≤
      cost A (logSize T) K ζ u c C κ * charge M T K := by
  obtain ⟨F,hF,hF'⟩ := hf.approx A hR hl hr
  obtain ⟨G,hG,hG'⟩ := hg.approx A hR hl hr
  have hp' (p) (h : p ∈ P) := (hp p h).prime
  have hdiff := replacement hm ht.1 hN hK hc.le hr hp' hP hu hf hg hF hG
  have hA : 0 ≤ A := by linarith only [hr.1]
  have hL := (logSize_pos ht.1).le
  have hk := zero_le_one.trans hK
  have hC₀ := zero_le_one.trans hC
  refine (norm_le_norm_sub_add _ (∑ y, step N T M x P U y * F y * conj (G y))).trans ?_
  by_cases hn : near A (logSize T)
  · rw [ite_eq_left hn] at hF' hG'
    rw [near_split hn,add_mul]
    apply add_le_add hdiff
    have hd := nearBias_nonneg (ζ := ζ) hA hL hk hC₀
    refine (physical_step hm ht.1 hN hs hr hl hu hp' ho hP hU hd ?_ hF' hG').trans
      (near_charge hm hK (price_nonneg hA hd) _)
    exact fun _ _ _ h => near_bias ht.1 hr hk hζ.le hC₀ hp hP hU h
  rw [ite_eq_right hn] at hF' hG'
  rw [far_split hn,add_mul]
  apply add_le_add hdiff
  have hd := farBias_nonneg (u := u) hA hL hC₀
  refine (physical_step hm ht.1 hN hs hr hl hu hp' ho hP hU hd ?_ hF' hG').trans
    (far_charge hm (price_nonneg hA hd) _ (charge_level hm ht.1 hc'))
  exact fun _ _ ha h => far_bias ht hr hC hC' hp' hP hU ha h

end Qrt2.Desieve
end
end

section
/-!
Removal of the normalized small-prime sieve for two physical waves.
The precision, fibre exponent and minimum scale are fixed before choosing
the exceptional small primes and the congruence level.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Qrt2.Desieve
open Qrt2.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open Real (log_pos le_log_iff_exp_le log_le_iff_le_exp exp_le_one_iff
  rpow_nonneg one_le_rpow rpow_le_rpow_of_exponent_le)
open Fejer (logSize logSize_pos logSize_lim)
open Fejer (Physical)
open Edge (Grid)
open Packet (RegularFibre)


theorem remove_sigma {K ζ u ε : ℝ}
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hu : 0 < u) (hu' : u ≤ 1) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ M : ℕ, 0 < M → ∀ c C κ : ℝ, 0 < c → 0 ≤ κ → κ ≤ u/100 →
    ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N], 32*T < N →
    ∀ {x : O} {P : Factors} {W f g : Grid N → ℂ},
      (∀ p ∈ P, goodAt R ζ p) → (∀ p ∈ P, ¬p ∣ modulus M) →
      (∀ p ∈ P, (p.absNorm:ℝ) ≤ exp ((logSize T)^(0.65:ℝ))) →
      Represents T M x W (fun y => sigma P y-1) →
      (∀ y ∉ cell N M T x, f y = 0) →
      Wave R T M x ζ u K c C κ f → Wave R T M x ζ u K c C κ g →
      ‖∑ y, W y * f y * conj (g y)‖ ≤ ε * share M T * (Supply.rate M T)^2 := by
  have hK' := zero_lt_one.trans_le hK
  have hε : 0 < ε/(6*K^2) := by positivity
  filter_upwards [remove_all hK hζ hu hu' hε] with R hR M hm c C κ hc hκ hκ'
  let C' := max (max 1 C) (max (4/log 2) (1/(3*constant M)^2))
  have hC₀ : 1 ≤ C' := le_max_of_le_left (le_max_left _ _)
  have hC₁ : C ≤ C' := le_max_of_le_left (le_max_right _ _)
  have hC₂ : 4/log 2 ≤ C' := le_max_of_le_right (le_max_left _ _)
  have hC₃ : 1/(3*constant M)^2 ≤ C' := le_max_of_le_right (le_max_right _ _)
  filter_upwards [hR c C' κ hc hC₀ hκ hκ',tall_late,spacious_late M]
    with T hT ht hs N inst hN x P W f g hp ho hP hw hfs hf hg
  rw [← value_total hN g hw hfs]
  have hp' (p) (h : p ∈ P) : (R:ℝ) < p.absNorm ∧
      (p.absNorm:ℝ) ≤ exp ((logSize T)^(0.65:ℝ)) := by
    refine ⟨?_,hP p h⟩
    exact_mod_cast (Nat.lt_succ_self R).trans (hp p h).large
  refine (hT (value T M x f g) (charge_nonneg hm T K) hp' ?_).trans_eq ?_
  · intro A ha hl hr V U hu hv hV hU
    exact step_estimate hm ht hN hK hζ hc hC₀ hC₂ hC₃ hs ha hl hr hu
      (fun _ h => hp _ (hv h)) (fun _ h => ho _ (hv h)) hV hU
      (hf.mono hm ht.1 hK'.le le_rfl le_rfl hC₁)
      (hg.mono hm ht.1 hK'.le le_rfl le_rfl hC₁)
  unfold charge
  field_simp

end Qrt2.Desieve
end
end

end

section

/-!
Grid representatives of the small and rough weights. They are independent
of the two test functions and the target residue. The pair estimate below
will use their values only on that residue.
-/
open Finset NumberField Filter Real
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Qrt2.SievePair
open Qrt2.Field Supply Orders Sieve
open Edge (Grid)
open Band (Factors boundary gain cell)
open Fejer (Physical logSize logSize_lim logSize_pos)

def small (R T : ℕ) (ζ : ℝ) : Factors := sharpPrimes R ζ (smallLimit T)
def rough (R T : ℕ) (ζ : ℝ) : Factors := roughPrimes R ζ (smallLimit T) (T^2)

def pull (N T : ℕ) (w : O → ℝ) : Grid N → ℝ :=
  Function.extend (fun y : box3 (5*T:ℝ) => Edge.reduce N y.val)
    (fun y => w (ofTriple y.val)) (fun _ => 0)

def sigma (N R T : ℕ) (ζ : ℝ) : Grid N → ℝ :=
  pull N T (smallExpansion (logSize T) (small R T ζ)).value

def weight (N R T : ℕ) (ζ a : ℝ) : Grid N → ℝ :=
  pull N T fun y => selWeight (rough R T ζ) (selLevel a T) (hitPrimes (rough R T ζ) y)

def density (R T : ℕ) (ζ : ℝ) := primeDensity (small R T ζ)

def covariance (R T : ℕ) (ζ a b : ℝ) :=
  selCov (rough R T ζ) (selLevel a T) (selLevel b T)

def Diag (R T : ℕ) (ζ a : ℝ) : Prop :=
  a * covariance R T ζ a a * density R T ζ ≤ 3 * Supply.rate (mainModulus R) T

structure Piece (R T M : ℕ) (x : O) (ζ u K c C κ a : ℝ)
    {N : ℕ} [NeZero N] (f : Grid N → ℂ) : Prop where
  main : Physical T M x (fun s _ => exp ((a+u)*logSize T) ≤ s.card)
    (exp (4*κ*logSize T)) f
  short : ∃ G : Grid N → ℂ,
    (∑ y, ‖f y-G y‖^2) ≤ share M T * (C*Supply.rate M T*exp (-c*(logSize T)^(0.384:ℝ)))^2 ∧
    Physical T M x (fun s _ => exp (u*(logSize T)^(0.5:ℝ)) ≤ s.card)
      (exp (4*κ*(logSize T)^(0.5:ℝ))) G
  wave : Desieve.Wave R T M x ζ u K c C κ f

variable {N T R M : ℕ} {ζ a b u : ℝ}

lemma pull_val (hN : 32*T < N) (w : O → ℝ) {y : Triple} (hy : y ∈ box3 (5*T:ℝ)) :
    pull N T w (Edge.reduce N y) = w (ofTriple y) := by
  have hi : Function.Injective (fun y : box3 (5*T:ℝ) => Edge.reduce N y.val) :=
    fun a b h => Subtype.ext (Desieve.small_injective hN a.property b.property h)
  exact hi.extend_apply (fun y => w (ofTriple y.val)) (fun _ => 0) ⟨y,hy⟩

lemma pull_nonneg {w : O → ℝ} (hw : ∀ x, 0 ≤ w x) (y : Grid N) :
    0 ≤ pull N T w y := by
  unfold pull Function.extend
  split
  · exact hw _
  exact le_rfl

lemma small_good (p : Ideal O) (h : p ∈ small R T ζ) : goodAt R ζ p :=
  (mem_sharpPrimes.mp h).1

lemma small_upper (p : Ideal O) (h : p ∈ small R T ζ) :
    (p.absNorm:ℝ) ≤ exp ((logSize T)^(0.65:ℝ)) :=
  (Nat.le_floor_iff (exp_pos _).le).mp (mem_sharpPrimes.mp h).2

lemma rough_prime (p : Ideal O) (h : p ∈ rough R T ζ) : Prime p :=
  (mem_roughPrimes.mp h).1.prime

lemma size_upper (hT : smallLimit T ≤ T^2) (p : Ideal O)
    (h : p ∈ small R T ζ ∪ rough R T ζ) : p.absNorm ≤ T^2 := by
  rcases mem_union.mp h with h|h
  · exact (mem_sharpPrimes.mp h).2.trans hT
  exact (mem_roughPrimes.mp h).2.2

lemma density_pos (R T : ℕ) (ζ : ℝ) : 0 < density R T ζ :=
  primeDensity_pos (fun p h => (small_good p h).prime)

lemma density_inv_ge (R T : ℕ) (ζ : ℝ) : 1 ≤ (density R T ζ)⁻¹ := by
  have hp (p) (h : p ∈ small R T ζ) := (small_good p h).prime
  rw [density,Desieve.density_inv_cost hp]
  simpa only [prod_const_one] using prod_le_prod₀ (s:=small R T ζ) (f:=fun _ => 1)
    (fun _ _ => zero_le_one) (fun p h => le_add_of_nonneg_right (selCost_pos (hp p h)).le)

lemma level_pos (ht : 2 ≤ T) (ha : 0 ≤ a) : 1 ≤ selLevel a T := by
  have hl := logSize_pos ht
  change 1 ≤ ⌊exp (a * logSize T / 2)⌋₊
  rw [Nat.le_floor_iff (exp_pos _).le,Nat.cast_one]
  exact one_le_exp (by positivity)

lemma split_late (hu : 0 < u) :
    ∀ᶠ T : ℕ in atTop, ∀ (R : ℕ) (ζ a b : ℝ), a ∈ Set.Icc u 1 → b ∈ Set.Icc u 1 →
      SplitData T (mainModulus R) (small R T ζ) (rough R T ζ)
        (selLevel a T) (selLevel b T) (boundary T) (gain u) := by
  filter_upwards [split_data (Band.gain_pos hu),eventually_ge_atTop 2] with T h ht
  have ht' : 1 ≤ T := by omega
  have hl := logSize_pos ht
  intro R ζ a b ha hb
  exact h _ _ _ _ _ (level_pos ht (hu.le.trans ha.1)) (selLevel_bound ha.2 ht')
    (level_pos ht (hu.le.trans hb.1)) (selLevel_bound hb.2 ht')
    (one_le_exp (by positivity)) (exp_le_exp.mpr (by linarith))

lemma sigma_nonneg (hd : SplitData T M (small R T ζ) (rough R T ζ)
    (selLevel a T) (selLevel b T) (boundary T) (gain u)) (y : Grid N) :
    0 ≤ sigma N R T ζ y := pull_nonneg hd.smooth.nonneg y

lemma sigma_weight_on [NeZero N] [DecidableEq (Residue.Ring M)]
    (hd : SplitData T M (small R T ζ) (rough R T ζ)
      (selLevel a T) (selLevel b T) (boundary T) (gain u))
    (hN : 32*T < N) {x : Residue.Ring M} {y : Grid N} (hy : Packet.single N M T x y ≠ 0) :
    sigma N R T ζ y = (density R T ζ)⁻¹ ∧ weight N R T ζ a y = 1 := by
  obtain ⟨v,hv,rfl⟩ := Packet.single_support hy
  have h : v ∈ box3 (5*T:ℝ) := box_mem.mpr
    (by linarith [Packet.part_small hv,Nat.cast_nonneg (α:=ℝ) T])
  rw [sigma,weight,pull_val hN _ h,pull_val hN _ h]
  exact ⟨hd.exact_small _ (mem_filter.mp hv).1,hd.exact_rough _ (mem_filter.mp hv).1⟩

end Qrt2.SievePair

end
end

section

/-!
Error budgets for the small-prime approximation and the replacement of
the functions in the short-conductor estimate. All prices use the same
unnormalized physical sum.
-/
open Finset NumberField Filter Real
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Qrt2.SievePair
open Qrt2.Field Supply Orders Sieve
open Edge (Grid)
open Band (Factors boundary gain cell)
open Fejer (Physical logSize logSize_lim logSize_pos)

def price (R T : ℕ) (ζ ε : ℝ) :=
  ε * (density R T ζ)⁻¹ * share (mainModulus R) T * (Supply.rate (mainModulus R) T)^3

variable {N T R M : ℕ} {ζ a b u K C c ε : ℝ}

lemma initial_price (ht : 2 ≤ T) (he : 0 < ε) :
    ε * share (mainModulus R) T * (Supply.rate (mainModulus R) T)^3 ≤ price R T ζ ε := by
  have hM := mainModulus_pos R
  have hr := rate_pos hM ht
  have hv := share_pos hM T
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he.le
      (density_inv_ge R T ζ)) hv.le) (by positivity)

lemma price_sum (R T : ℕ) (ζ ε : ℝ) :
    price R T ζ ε + price R T ζ ε + price R T ζ ε + price R T ζ ε + price R T ζ ε =
      price R T ζ (5*ε) := by unfold price; ring

lemma covariance_le :
    |covariance R T ζ a b| ≤ (covariance R T ζ a a + covariance R T ζ b b)/2 := by
  unfold covariance selCov selMean
  rw [← sum_add_distrib,sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun B _ => ?_)
  rw [abs_mul,abs_of_nonneg (selLaw_nonneg rough_prime _),← mul_add,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (selLaw_nonneg rough_prime _)
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (selWeight (rough R T ζ) (selLevel a T) B +
      selWeight (rough R T ζ) (selLevel b T) B)]
  nlinarith [sq_nonneg (selWeight (rough R T ζ) (selLevel a T) B -
    selWeight (rough R T ζ) (selLevel b T) B)]

lemma Diag.le (ht : 2 ≤ T) (hu : 0 < u) (ha : u ≤ a) (hd : Diag R T ζ a) :
    covariance R T ζ a a ≤ (3/u) * (density R T ζ)⁻¹ * Supply.rate (mainModulus R) T := by
  have hρ := density_pos R T ζ
  have hr := rate_pos (mainModulus_pos R) ht
  have h₁ := hu.trans_le ha
  apply le_of_mul_le_mul_left _ h₁
  apply le_of_mul_le_mul_right _ hρ
  refine hd.trans ?_
  field_simp
  exact ha

lemma covariance_price (ht : 2 ≤ T) (hu : 0 < u) (ha : u ≤ a) (hb : u ≤ b)
    (hd : Diag R T ζ a) (hd' : Diag R T ζ b) (he : 0 < ε) :
    |covariance R T ζ a b| * (ε * u / 3 * share (mainModulus R) T *
      (Supply.rate (mainModulus R) T)^2) ≤ price R T ζ ε := by
  have hρ := density_pos R T ζ
  have hv := share_pos (mainModulus_pos R) T
  have hc := (covariance_le (R:=R) (T:=T) (ζ:=ζ) (a:=a) (b:=b)).trans
    (show (covariance R T ζ a a + covariance R T ζ b b)/2 ≤
      (3/u) * (density R T ζ)⁻¹ * Supply.rate (mainModulus R) T by
      linarith only [hd.le ht hu ha,hd'.le ht hu hb])
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  unfold price
  field_simp

lemma exp_saving {d α : ℝ} (hm : 0 < M) (he : 0 < ε) (hd : 0 < d)
    (ha : 0 < α) (A : ℝ) :
    ∀ᶠ T : ℕ in atTop, A * exp (-d * (logSize T)^α) ≤ ε * Supply.rate M T := by
  have hconst := constant_pos hm
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/α) d hd).comp
    ((tendsto_rpow_atTop ha).comp logSize_lim)).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds (show 0 < ε * (4 * constant M) by positivity)),
    eventually_ge_atTop 2] with T hT ht
  have hL := logSize_pos ht
  change A * ((logSize T ^ α)^(1/α) * exp (-d * logSize T ^ α)) ≤ ε * (4 * constant M) at hT
  rw [← rpow_mul hL.le,mul_one_div_cancel ha.ne',rpow_one] at hT
  apply le_of_mul_le_mul_right _ hL
  have hlog := log_pos (show (1:ℝ) < T by exact_mod_cast ht)
  have hrate : Supply.rate M T * logSize T = 4 * constant M := by
    rw [Supply.rate,logSize]
    field_simp
  rw [mul_assoc ε,hrate]
  exact le_trans (le_of_eq (by ring)) hT

lemma error_price (R : ℕ) (ζ K : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      share (mainModulus R) T * ((density R T ζ)⁻¹ * exp (-((logSize T)^(0.03:ℝ)))) *
        ((K*Supply.rate (mainModulus R) T) * (K*Supply.rate (mainModulus R) T)) ≤ price R T ζ ε := by
  have hm := mainModulus_pos R
  filter_upwards [exp_saving hm he zero_lt_one (show (0:ℝ)<0.03 by norm_num) (K^2)] with T hT
  have hρ := density_pos R T ζ
  have hv := share_pos hm T
  rw [neg_one_mul] at hT
  have h := mul_le_mul_of_nonneg_right hT
    (show 0 ≤ (density R T ζ)⁻¹ * share (mainModulus R) T * (Supply.rate (mainModulus R) T)^2 by
      positivity)
  unfold price
  linarith only [h]

lemma short_saving (M : ℕ) (hm : 0 < M) (C : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      (3*C^2) * exp ((logSize T)^(0.37:ℝ)) * exp (-c*(logSize T)^(0.384:ℝ)) ≤ ε * Supply.rate M T := by
  filter_upwards [exp_saving hm he (half_pos hc) (show (0:ℝ)<0.384 by norm_num) (3*C^2),
    logSize_lim.eventually (cost_power (show (0.37:ℝ)<0.384 by norm_num) (2/c))] with T hT hs
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hs
  rw [mul_assoc,← exp_add]
  exact le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hs]))
    (by positivity)) hT

lemma short_price (R : ℕ) (ζ : ℝ) (hc : 0 < c) (he : 0 < ε) (hK : 1 ≤ K) (hC : K ≤ C) :
    ∀ᶠ T : ℕ in atTop,
      let V := share (mainModulus R) T
      let r := Supply.rate (mainModulus R) T
      let d := C*r*exp (-c*(logSize T)^(0.384:ℝ))
      V * exp ((logSize T)^(0.37:ℝ)) * (K*r*d + d*(K*r) + d*d) ≤ price R T ζ ε := by
  have hm := mainModulus_pos R
  have hK₀ := zero_lt_one.trans_le hK
  have hC₀ := hK₀.trans_le hC
  filter_upwards [short_saving _ hm C hc he,eventually_ge_atTop 2] with T hT ht
  let V := share (mainModulus R) T
  let r := Supply.rate (mainModulus R) T
  let q := exp (-c*(logSize T)^(0.384:ℝ))
  let d := C*r*q
  have hv : 0 < V := share_pos hm T
  have hr : 0 < r := rate_pos hm ht
  have hl := logSize_pos ht
  have hq : 0 < q := exp_pos _
  have hd : 0 < d := mul_pos (by positivity) hq
  have hd' : d ≤ C*r := mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  have hk := mul_le_mul_of_nonneg_right hC hr.le
  have hsum : K*r*d + d*(K*r) + d*d ≤ 3*(C*r)*d := by
    linarith only [mul_le_mul_of_nonneg_right hk hd.le,mul_le_mul_of_nonneg_right hd' hd.le]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity :
    0 ≤ V * exp ((logSize T)^(0.37:ℝ)))).trans ?_
  refine le_trans ?_ (initial_price ht he)
  have hh := mul_le_mul_of_nonneg_right hT (show 0 ≤ V*r^2 by positivity)
  unfold d q V r at *
  linarith only [hh]

end Qrt2.SievePair

end
end

section

/-!
The coefficient identity on the grid. The unit hypothesis only enters in
the two pointwise estimates, where it rules out the zero lift.
-/
open Finset NumberField Filter Real
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Qrt2.SievePair
open Qrt2.Field Supply Orders Sieve
open Edge (Grid)
open Band (Factors boundary gain cell)
open Fejer (Physical logSize logSize_lim logSize_pos)

def liftRam (N T : ℕ) (s : RamSum) (y : Grid N) : ℂ := pull N T s.value y

def longKernel (N R T : ℕ) (ζ a b : ℝ) : Grid N → ℂ :=
  liftRam N T (longPart (logSize T) (small R T ζ) (rough R T ζ)
    (selLevel a T) (selLevel b T) (boundary T))

def shortKernel (N R T : ℕ) (ζ a b : ℝ) : Grid N → ℂ :=
  liftRam N T (shortPart (logSize T) (small R T ζ) (rough R T ζ)
    (selLevel a T) (selLevel b T) (boundary T))

def centered (N R T : ℕ) (ζ : ℝ) (y : Grid N) : ℂ :=
  ↑(pull N T (Desieve.sigma (small R T ζ)) y - 1 : ℝ)

def discrepancy (N R T : ℕ) (ζ : ℝ) (y : Grid N) : ℂ :=
  ↑(sigma N R T ζ y - pull N T (Desieve.sigma (small R T ζ)) y : ℝ)

def difference (N R T : ℕ) (ζ a b : ℝ) (y : Grid N) : ℂ :=
  ↑(sigma N R T ζ y * weight N R T ζ a y * weight N R T ζ b y - covariance R T ζ a b : ℝ)

def form {N : ℕ} [NeZero N] (W f g : Grid N → ℂ) := ∑ y, W y * f y * conj (g y)

abbrev Split (R T : ℕ) (ζ u a b : ℝ) :=
  SplitData T (mainModulus R) (small R T ζ) (rough R T ζ)
    (selLevel a T) (selLevel b T) (boundary T) (gain u)

variable {N T R M : ℕ} {ζ a b u K C c ε : ℝ} {x : O}

lemma liftRam_val (hN : 32*T < N) (s : RamSum) (y : Triple) (hy : y ∈ box3 (5*T:ℝ)) :
    liftRam N T s (Edge.reduce N y) = (s.value (ofTriple y):ℂ) := by
  rw [liftRam,pull_val hN _ hy]

lemma centered_val (hN : 32*T < N) :
    Desieve.Represents T M x (centered N R T ζ) (fun y => Desieve.sigma (small R T ζ) y - 1) := by
  intro y hy
  rw [centered,pull_val hN _ (Desieve.class_small hy)]

lemma class_ne (hx : IsUnit (Ideal.Quotient.mk (modulus (mainModulus R)) x))
    {y : Triple} (hy : y ∈ classBox (3*T) (mainModulus R) x) : y ≠ 0 := by
  let M := mainModulus R
  let _ : NeZero M := ⟨(mainModulus_pos R).ne'⟩
  let _ := Residue.finite M
  let _ := Fintype.ofFinite (Residue.Ring M)
  let P : Ideal O := Ideal.span {ofTriple (0,1,0,0)}
  have hp : P.absNorm = 2 := by
    unfold P
    rw [Ideal.absNorm_span_singleton,norm_eq]
    decide
  have hP : Prime P := Seven.prime_of_prime_norm K (by rw [hp]; decide)
  have hle : modulus M ≤ P := (poweredOrder_level_iff R P).mp
    (poweredOrder_one_when_card_sub_one_dvd _ (Ideal.isPrime_of_prime hP) hP.ne_zero
      (by rw [hp];exact one_dvd _))
  have hcard : 1 < Fintype.card (Residue.Ring M) := by
    rw [← Nat.card_eq_fintype_card,Residue.ring_card]
    have hd := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [hp] at hd
    exact Nat.le_of_dvd (Supply.period_pos (mainModulus_pos R)) hd
  let _ : Nontrivial (Residue.Ring M) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  intro he
  have hm : Ideal.Quotient.mk (modulus M) (ofTriple y) = Ideal.Quotient.mk (modulus M) x :=
    Ideal.Quotient.eq.mpr (mem_filter.mp hy).2
  rw [he,map_zero,map_zero] at hm
  exact hx.ne_zero hm.symm

lemma short_bound (hd : Split R T ζ u a b) (hN : 32*T < N)
    (hx : IsUnit (Ideal.Quotient.mk (modulus (mainModulus R)) x))
    {y : Grid N} (hy : y ∈ cell N (mainModulus R) T x) :
    ‖shortKernel N R T ζ a b y‖ ≤ exp ((logSize T)^(0.37:ℝ)) := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  rw [shortKernel,liftRam_val hN _ _ (Desieve.class_small hz),
    Complex.norm_real,Real.norm_eq_abs]
  exact hd.short_sup z (Desieve.class_small hz) (class_ne hx hz)

lemma err_bound (hd : Split R T ζ u a b) (hN : 32*T < N)
    (hx : IsUnit (Ideal.Quotient.mk (modulus (mainModulus R)) x))
    {y : Grid N} (hy : y ∈ cell N (mainModulus R) T x) :
    ‖discrepancy N R T ζ y‖ ≤ (density R T ζ)⁻¹ * exp (-((logSize T)^(0.03:ℝ))) := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  have h := Desieve.class_small hz
  rw [discrepancy,sigma,pull_val hN _ h,pull_val hN _ h,Complex.norm_real,Real.norm_eq_abs]
  exact hd.approx z h (class_ne hx hz)

lemma coefficient_id (hd : Split R T ζ u a b) (hN : 32*T < N)
    {y : Grid N} (hy : y ∈ cell N (mainModulus R) T x) :
    difference N R T ζ a b y =
      longKernel N R T ζ a b y + shortKernel N R T ζ a b y +
      (covariance R T ζ a b:ℂ) * discrepancy N R T ζ y +
      (covariance R T ζ a b:ℂ) * centered N R T ζ y := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  have h := Desieve.class_small hz
  rw [difference,longKernel,shortKernel,add_comm (liftRam _ _ _ _),liftRam_val hN _ _ h,
    liftRam_val hN _ _ h,← Complex.ofReal_add,hd.identity,discrepancy,centered,sigma,weight,weight,
    pull_val hN _ h,pull_val hN _ h,pull_val hN _ h,covariance]
  push_cast
  ring

variable [NeZero N] {f g : Grid N → ℂ}

lemma form_id (hd : Split R T ζ u a b) (hN : 32*T < N)
    (hf : ∀ y ∉ cell N (mainModulus R) T x, f y = 0) :
    form (difference N R T ζ a b) f g =
      form (longKernel N R T ζ a b) f g + form (shortKernel N R T ζ a b) f g +
      (covariance R T ζ a b:ℂ) * form (discrepancy N R T ζ) f g +
      (covariance R T ζ a b:ℂ) * form (centered N R T ζ) f g := by
  simp only [form,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ cell N (mainModulus R) T x
  · rw [coefficient_id hd hN hy]
    ring
  simp [hf y hy]

def clip (s : Finset (Grid N)) (W : Grid N → ℂ) (y : Grid N) :=
  if y ∈ s then W y else 0

omit [NeZero N] in
lemma clip_bound {s : Finset (Grid N)} {W : Grid N → ℂ} {A : ℝ}
    (ha : 0 ≤ A) (hw : ∀ y ∈ s, ‖W y‖ ≤ A) (y : Grid N) : ‖clip s W y‖ ≤ A := by
  unfold clip
  split
  · exact hw _ (by assumption)
  rwa [norm_zero]

lemma clip_form {s : Finset (Grid N)} (W : Grid N → ℂ) (hf : ∀ y ∉ s, f y = 0) :
    form (clip s W) f g = form W f g := by
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ s
  · rw [clip,ite_eq_left hy]
  simp [hf _ hy]

end Qrt2.SievePair

end
end

section

/-!
Uniform data for the comparison of every pair of pieces at a fixed level.
-/
open Finset NumberField Filter Real
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Qrt2.SievePair
open Qrt2.Field Supply Orders Sieve
open Edge (Grid)
open Band (Factors boundary gain cell)
open Fejer (Physical logSize logSize_lim logSize_pos)

structure Ready (R T N : ℕ) [NeZero N] (ζ u K c C κ ε : ℝ) : Prop where
  positive : ∀ y : Grid N, 0 ≤ sigma N R T ζ y
  on_prime : ∀ [DecidableEq (Residue.Ring (mainModulus R))] (a : ℝ), a ∈ Set.Icc u 1 →
    ∀ (x : Residue.Ring (mainModulus R)) (y : Grid N),
    Packet.single N (mainModulus R) T x y ≠ 0 →
      sigma N R T ζ y = (density R T ζ)⁻¹ ∧ weight N R T ζ a y = 1
  pair : ∀ {x : O} {a b : ℝ} {f g : Grid N → ℂ},
    IsUnit (Ideal.Quotient.mk (modulus (mainModulus R)) x) →
    a ∈ Set.Icc u 1 → b ∈ Set.Icc u 1 → Diag R T ζ a → Diag R T ζ b →
    Piece R T (mainModulus R) x ζ u K c C κ a f →
    Piece R T (mainModulus R) x ζ u K c C κ b g →
    ‖∑ y, ((sigma N R T ζ y * weight N R T ζ a y * weight N R T ζ b y -
      covariance R T ζ a b : ℝ):ℂ) * f y * conj (g y)‖ ≤
      ε * (density R T ζ)⁻¹ * share (mainModulus R) T * (Supply.rate (mainModulus R) T)^3

lemma diag_late {R : ℕ} {ζ ε : ℝ} (h : Packet.Diagonal R ζ ε) (he : ε ≤ 1)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ᶠ T : ℕ in atTop, Diag R T ζ a := by
  filter_upwards [h a ha,eventually_ge_atTop 2] with T hT ht
  exact (hT (smallLimit T) (T^2) (selLevel_bound ha' (by omega))).trans
    (mul_le_mul_of_nonneg_right (by linarith) (rate_pos (mainModulus_pos R) ht).le)

end Qrt2.SievePair

end
end
