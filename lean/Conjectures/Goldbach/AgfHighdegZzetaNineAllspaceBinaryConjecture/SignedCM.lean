import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.SystemCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.DampingCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BlendCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SignedBound in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

variable (Ω : Set NineCM.Triple)

section

/-!
Instantiate all three pairs of ideal bands on the same set of
physical coordinates. Only the second bands exclude word divisors.
-/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open NineCM.Field
open Mid (Label family residues)
open Fock Supply
open Mid (wordVal word_eq)

def survival (J : Finset Label) := exp (-(∑ P ∈ J, 1/(P.absNorm:ℝ)))

structure Ready (N T j q : ℕ) [NeZero N] (U : Finset Triple) (z γ γinv : Triple)
    (J : Finset Label) (c v R K t : ℝ) : Prop where
  scales : RangeControl j T R K
  band : Bands j T
  uniform : Uniform j c v (log T/U.card) (survival J) (Fintype.card U)
  residue : ∀ {D : Finset Label}, (∀ P ∈ D, Prime P ∧ P.absNorm ≤ T) →
    Fock.Residues (family D) (residues N D) T (3*log T)
  labels : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T
  dimension : (Fintype.card (LabelSpace J):ℝ) ≤ K
  few : Few T
  modulus : T.factorial ∣ N
  larger : 4*T < N
  nonzero : z ≠ 0
  unit : (normForm γ).natAbs = 1
  inverse : NineCM.prod γinv γ = one
  neg : ∀ u ∈ U, -u ∈ U
  nonempty : U.Nonempty
  upper : (U.card:ℝ) ≤ (log T)^3
  small : ∀ u ∈ U, ‖NineCM.prod u z‖ ≤ R
  real : ∀ u : U, incl u.val.1 = u.val
  window : Cubic81.Word.Window t q (fun u : U => u.val.1)
  scale : Cubic81.Word.scaleGood t q
  budget : Cubic81.Word.Budget (j^110) q (j^22) (Fintype.card U)

variable {T N j q D : ℕ} [NeZero N] {U : Finset Triple} {z γ γinv : Triple}
  {J : Finset Label} {c v R K t : ℝ}
  (h : Ready N T j q U z γ γinv J c v R K t)
  {B : Finset (LabelSpace J)}

def Works (N T j D : ℕ) [NeZero N] (U : Finset Triple) (z γ γinv : Triple)
    (J : Finset Label) (c v : ℝ) (B C : Finset (LabelSpace J)) (i : Fin 3) :=
  let f := vecWork γ γinv (restricted Ω T γinv C) (labelMap J)
  avQ T (box3 D) f ((system N U z J).detect (log T/U.card) B c (threshold j v i) ^ 2) ≤
    price j i * avMass N T (box3 D) f + 2*expense (3*log T/1000) (box3 D)

include h

theorem Ready.back_unit : (normForm γinv).natAbs = 1 := by
  have hm := congrArg (fun x => (normForm x).natAbs) h.inverse
  simpa [norm_prod,Int.natAbs_mul,h.unit] using hm

theorem Ready.nowrap : (system N U z J).NoWrap (j^110) :=
  system_nowrap h.real (by have := h.larger; omega) h.nonzero h.small h.scales.nonneg h.scales.reach

theorem Ready.stripBound :
    ((allDivisors z U j).card:ℝ) ≤ exp ((j:ℝ)^42) := by
  apply all_divisors_le h.scales.size _ h.small h.scales.nonneg h.scales.reach h.few
  apply h.upper.trans
  have ht := h.scales.log_bound
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem Ready.single (D : ℕ) (i : Fin 3)
    (h₀ : Six (system N U z J) h.uniform.plan (log T/U.card) B) :
    ∃ C ⊆ B, ((B \ C).card:ℝ) ≤ loss j*Fintype.card (LabelSpace J) ∧
      ∀ C' ⊆ C, Works Ω N T j D U z γ γinv J c v B C' i := by
  let A := strip j 22 i ∅
  let A' := strip j 42 i (allDivisors z U j)
  let X := system N U z J
  have hA : Series j T i (mainSize j i) A := h.band.1 i
  have hA' : Series j T i (auxSize j i) A' := h.band.2 i _ h.stripBound
  let _ := hA.active
  let _ := hA'.active
  let _ : Nonempty U := h.nonempty.to_subtype
  have hR := h.scales
  have hq := h.residue hA.labels
  have hq' := h.residue hA'.labels
  have hF := hA.ready hR.size
  have hG := hA'.ready hR.size
  let p := h.uniform.plan
  have hx := hR.frame (N:=N) h.real h.small h.neg h.upper h.nonempty h.dimension
    (h.uniform.env (p.spec i false)) (p.short i)
  have hτ := system_compatible (U:=U) (z:=z) h.modulus h.labels
  have hr := system_rare (J:=J) h.real hR.size hq h.small hR.nonneg hR.reach
  have hc := system_clear (z:=z) (J:=J) (U:=U) h.real h.modulus i hA'.labels (j:=j) rfl
  obtain ⟨C,hCB,hcard,hpair⟩ := layer X p (family A) (family A') (residues N A)
    (residues N A') i hF hG (hR.exp_bound hA.right) (hR.exp_bound hA'.right)
    hx hτ h.nowrap h.window h.scale h.budget hr hc (hA.lower hR.size) hA.weight
    hR.size.bound hR.size.divisor h.uniform h₀
  refine ⟨C,hCB,hcard,fun C' hC' => ?_⟩
  apply av_pair (family A) (residues N A) (family A') (residues N A')
    hF hG rfl hq hq' (hpair C' hC') h.inverse
    (A:=restricted Ω T γinv C') (Y:=labelMap J) (W:=box3 D) (i:=i)
  · exact h.back_unit
  · intro k x hx'
    exact hits_no_label Ω h.modulus hA.labels h.inverse h.unit k x (restricted_sub Ω _ _ _ hx')
  · intro k x hx'
    exact hits_no_label Ω h.modulus hA'.labels h.inverse h.unit k x (restricted_sub Ω _ _ _ hx')
  · exact restricted_mem Ω _ _ _
  · exact hR.size.pos
  · exact hA.gain hR.size
  · exact hA'.gain hR.size

theorem Ready.collect (D : ℕ) (hb : B ⊆ allowed J)
    (h₁ : ((allowed J \ B).card:ℝ) ≤ 6*loss j*Fintype.card (LabelSpace J))
    (h₀ : Six (system N U z J) h.uniform.plan (log T/U.card) B) :
    ∃ C ⊆ B, ((allowed J \ C).card:ℝ) ≤ 9*loss j*Fintype.card (LabelSpace J) ∧
      AllCosts (system N U z J) j T (3*log T/1000) c v (log T/U.card) B (box3 D)
        (vecWork γ γinv (restricted Ω T γinv C) (labelMap J)) := by
  exact three_select _ _ (fun i C => Works Ω N T j D U z γ γinv J c v B C i) hb h₁
    (fun i => h.single Ω D i h₀)


end
end NineCM.Low

end

section

/-!
The initial compression at small prime ideals. The rotation by the
centre of the piece fixes the sign in the actual vector packets.
-/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open NineCM.Field
open Mid (Label family residues)
open Fock Supply
open Mid (wordVal word_eq)
open CubicCount
open Fejer (unitVec turn unitVec_norm)

variable {T N j q D : ℕ} [NeZero N] {U : Finset Triple} {z γ γinv : Triple}
  {J : Finset Label} {c v R K t : ℝ}
  (h : Ready N T j q U z γ γinv J c v R K t)

structure Origin (j q : ℕ) (t : ℝ) (U : Finset Triple) (z : Triple) (J : Finset Label) : Prop where
  room : (j^110+2)^6 * (33275*q^2) ≤ Fintype.card U * j^1000
  size : ∀ i, 2*((j^1000:ℕ):ℝ)*|Cubic81.Word.logAt t i (Cubic81.Fejer.unitVec turn)| ≤ q
  order : ∀ P ∈ J, ∀ hp : Prime P, let _ := wordField P hp
    (wordResidue P hp).map z ≠ 0 ∧ j^1000 ≤ orderOf ((wordResidue P hp).map (unitVec turn))

theorem reciprocal_labels (hp : ∀ P ∈ J, Prime P) :
    exp (-(reciprocalSum (family J))) = survival J := by
  simp only [reciprocalSum,survival,family,Mid.field_card (hp _ (Subtype.property _)),one_div]
  rw [univ_eq_attach J,sum_attach J (fun P => ((P.absNorm:ℝ))⁻¹)]

include h

theorem Ready.mass : 0 < reciprocalSum (family J) := by
  have hx : (1:ℝ) < j := by linarith only [h.scales.size.x]
  have hu : exp (-(reciprocalSum (family J))) < 1 := by
    rw [reciprocal_labels (fun P hP => (h.labels P hP).1)]
    exact h.uniform.sparse.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hx (by decide)))
  simpa only [exp_lt_one_iff,neg_lt_zero] using hu

theorem Ready.dimension_le (hT : 2 ≤ T) : Fintype.card (LabelSpace J) ≤ T := by
  have hl := h.scales.log_bound
  apply Nat.cast_le.mp (h.dimension.trans (h.scales.low.trans _))
  exact (exp_le_exp.mpr (by linarith : 3*log T/1000/1000 ≤ log T)).trans_eq
    (exp_log (by exact_mod_cast (show 0 < T by omega) : (0:ℝ) < T))

theorem Ready.initial (o : Origin j q t U z J) :
    ∃ B ⊆ allowed J, ((allowed J \ B).card:ℝ) ≤ 6*loss j*Fintype.card (LabelSpace J) ∧
      Six (system N U z J) h.uniform.plan (log T/U.card) B := by
  let _ : Nonempty U := h.nonempty.to_subtype
  have hp (i : J) := (h.labels _ i.property).1
  let _ : ∀ i : J, Field (family J i) := fun i => wordField _ (hp i)
  let ρ : ∀ i : J, Word.Residue (family J i) := fun i => wordResidue _ (hp i)
  let X := system N U z J
  have hs : Word.Suitable X.val ρ z t q (j^22) (j^110) (j^1000) (Cubic81.Fejer.unitVec turn) := by
    refine ⟨h.window,h.scale,h.budget,?_,?_,pow_pos h.uniform.plan.one _,o.room⟩
    · intro i
      exact ⟨Cubic81.Fejer.unitVec_norm _,o.size,(o.order _ i.property (hp i)).2⟩
    · exact fun i => (o.order _ i.property (hp i)).1
  have htag (x : U) : X.tag (X.val x) = Word.tags ρ z X.val x := rfl
  have hu := h.uniform
  have ha : 0 ≤ log T / U.card := div_nonneg (zero_le_one.trans h.scales.log_bound) (by positivity)
  rw [← reciprocal_labels (fun P hP => (h.labels P hP).1)] at hu
  exact six_select h.uniform.plan X ha h.nowrap htag hs h.mass hu

theorem Ready.result (o : Origin j q t U z J) (hT : 2 ≤ T)
    (hv : v ≤ 1) (hc : c ≤ 8*(j:ℝ)^60)
    (hD : D ≤ T) (hW : ∀ w ∈ box3 D, ‖NineCM.prod γ w‖ ≤ T)
    (hP : ((pruned Ω T).card:ℝ) ≤ primeCap * (volume T / log T)) :
    |response N (Piece.shift γ U) (pruned Ω T) z (log T) c| ≤
      coefficient j D (3*log T/1000) (log T) R c v * (volume T/log T) := by
  obtain ⟨B,hb,h₀,h₁⟩ := h.initial o
  obtain ⟨C,hcb,hcard,hcost⟩ := h.collect Ω D hb h₀ h₁
  exact physical Ω h.uniform.plan (system_sym h.neg) h.real system_freq system_tag
    (label_factor h.modulus h.labels) h.inverse h.unit h.back_unit hv hc
    h.larger hD h.modulus hW h.small h.scales.nonneg (zero_lt_one.trans_le h.scales.log_bound)
    hP h.labels (h.dimension_le hT) hcb hcard hcost


end
end NineCM.Low

end

section

/-!
The signed low-frequency contribution of each normalized unit piece.
The choices of the compression, bands and auxiliary grid are made
under the original prime-box quantifiers.
-/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open NineCM.Field
open Mid (Label family residues)
open Fock Supply
open Mid (wordVal word_eq)
open Fejer (unitVec turn)

variable {t b C η θ : ℝ} {z : Triple}

theorem signed (hb : 0 < b) (hη : 0 < η) (hθ : 0 < θ)
    (hsmall : θ ≤ 1 / 10000000) (hsep : θ ≤ η/10) (hz : z ≠ 0) :
    Blend.LowResult Ω t b C η θ z := by
  intro ε hε
  obtain ⟨v,hv,hv',hp⟩ := price_late hη hθ hsmall hsep hε
  obtain ⟨j₀,hj⟩ := eventually_atTop.mp (hp.and ((growth_late hsmall C).and
    ((room_late hb t (Cubic81.Fejer.unitVec turn)).and ((uniform_late hb hv).and
    ((small_moduli z hz).and bands_late)))))
  filter_upwards [index_late j₀,Mid.divisors_late,Mid.residues_late,prime_upper,
    eventually_ge_atTop 2] with T hj' hdiv hres hP hT
  intro q γ U hu N inst hN hn
  obtain ⟨j,hj₀,hl,hr⟩ := hj'
  obtain ⟨hprice,hgrowth,hroom,hu',hmod,hbands⟩ := hj j hj₀
  obtain ⟨D,hD,hcost,hW⟩ := hprice T hT hl hr
  obtain ⟨hsize,hreach,he₁,he₂,hC,hh,hmove⟩ := hgrowth T hT hl hr
  obtain ⟨hbud,hroom',hlog⟩ := hroom T hT hl hr hu
  obtain ⟨J,hJ,hcard,hsurv,ho⟩ := hmod T hT hl
  obtain ⟨δ,hδ,_⟩ := inverse_exists hu.center
  let κ := exp (sqrt (sqrt (log T)))
  have hL : 0 < log T := by linarith only [hsize.largeL]
  have hU : 0 < (U.card:ℝ) := lt_of_lt_of_le (by positivity) hu.lower
  have hc : (log (log T))^3 ≤ 8*(j:ℝ)^60 := by
    apply (pow_le_pow_left₀ (by exact le_trans (by positivity) hl) hr 3).trans
    rw [mul_pow,← pow_mul]
    norm_num
  have hu₃ : (U.card:ℝ) ≤ (log T)^3 := by
    apply hu.upper.trans
    rw [pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  have hre : ∀ u : U, incl u.val.1 = u.val := by
    obtain ⟨V,hV,_⟩ := hu.source
    rw [hV]
    intro x
    obtain ⟨a,_,ha⟩ := mem_image.mp x.property
    rw [← ha]
    rfl
  have hdata : Ready N T j q U z γ δ J ((log (log T))^3) v ((T:ℝ)^θ) κ t :=
    ⟨⟨hsize,hreach,he₁,he₂,hh,hmove,by positivity⟩,hbands T hT hsize,
      hu' T hT hl hr U hu.lower _ hsurv,(fun ha => hres hn ha),hJ,hcard,hdiv,hn,
      by omega,hz,hu.center,hδ,hu.neg,card_pos.mp (Nat.cast_pos.mp hU),hu₃,hu.small,
      hre,hu.window,hu.scale,hbud⟩
  have horig : Origin j q t U z J := ⟨hroom',hlog,ho⟩
  exact (hdata.result Ω horig hT hv' hc hD (hW γ hu.bound)
    ((Nat.cast_le.mpr (card_le_card (pruned_sub Ω T))).trans hP)).trans
    (mul_le_mul_of_nonneg_right hcost (div_nonneg (volume_pos T).le hL.le))


end
end NineCM.Low

end


namespace NineCM

theorem signed_lower {t : ℝ} {z : Triple} (ht : Fejer.Root t) (hz : z ≠ 0) :
    Supply.LowerResult Ω t z :=
  Blend.lower Ω ht hz fun hb _ hη hθ hsmall hsep =>
    Low.signed Ω hb hη.1 hθ hsmall hsep hz

end NineCM
