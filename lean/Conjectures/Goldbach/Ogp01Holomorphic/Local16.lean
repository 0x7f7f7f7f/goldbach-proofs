import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book002Stickelberger
import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp01Holomorphic.Local00
import Conjectures.Goldbach.Ogp01Holomorphic.Local01
import Conjectures.Goldbach.Ogp01Holomorphic.Local02
import Conjectures.Goldbach.Ogp01Holomorphic.Local03
import Conjectures.Goldbach.Ogp01Holomorphic.Local04
import Conjectures.Goldbach.Ogp01Holomorphic.Local05
import Conjectures.Goldbach.Ogp01Holomorphic.Local06
import Conjectures.Goldbach.Ogp01Holomorphic.Local07
import Conjectures.Goldbach.Ogp01Holomorphic.Local08
import Conjectures.Goldbach.Ogp01Holomorphic.Local09
import Conjectures.Goldbach.Ogp01Holomorphic.Local10
import Conjectures.Goldbach.Ogp01Holomorphic.Local11
import Conjectures.Goldbach.Ogp01Holomorphic.Local12
import Conjectures.Goldbach.Ogp01Holomorphic.Local13
import Conjectures.Goldbach.Ogp01Holomorphic.Local14
import Conjectures.Goldbach.Ogp01Holomorphic.Local15
import Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Lib.ClassField.Places.DecompositionCompletion
import Lib.GaloisRep.Main.LocalConditions
import Lib.General.Geometry.GaloisCovers
import Lib.PadicHodge.PeriodRings.Ainf
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- Kummer.Divisible
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
lemma fixed_le {U : Subgroup DM.SL} (hu : Gamma N ≤ U) : fixedField U ≤ principal N :=
  fun a ha A hA => ha _ (hu (Gamma_mem'.mpr (congrArg Subtype.val hA)))
lemma unit_over [NeZero d] [NeZero N] (hu : Gamma N ≤ U) (hg : Free U)
    (hc : FiniteOrder d χ) (ξ : ℍ) :
    ∃ u : R, eigen χ (liftR u) ∧ ∀ A : DM.SL, atPoint ξ (move A (u^d)) ≠ 0 := by
  let pt := fun l : Label N => (DM.lift l)⁻¹ • ξ
  obtain ⟨u,he,hx⟩ := simultaneous hu hg hc (univ.image pt)
  have hp := fixed_le hu (he.power hc)
  rw [← map_pow] at hp
  refine ⟨u,he,fun A => ?_⟩
  have hl : move A (u^d) = move (DM.lift (label N A)) (u^d) := by
    apply liftR_inj
    rw [← act_lift,← act_lift]
    exact act_equal hp (DM.label_lift _).symm
  rw [hl,move_at,map_pow]
  exact pow_ne_zero _ (hx (pt (label N A)) (mem_image_of_mem _ (mem_univ _)))
lemma order_zero_test (h : ∀ A : DM.SL, atPoint ξ (move A (u^d)) ≠ 0) (hd : d ≠ 0) :
    u ≠ 0 := by
  intro e;exact h 1 (by rw [e,zero_pow hd,map_zero,map_zero])
def DivisibleAt (d : ℕ) (a : E) := ∀ ζ : ℍ, (d:ℤ) ∣ ord ζ a
lemma Shift.divisible [NeZero d] [NeZero N] (hN : 4 ≤ N) (hu : Gamma N ≤ U)
    (hg : Free U) (hc : FiniteOrder d χ) (ha : a ≠ 0) (he : eigen χ a)
    (hs : Shift N σ (a^d) b) : DivisibleAt d b := by
  intro ζ
  obtain ⟨ξ,hξ⟩ := j_onto (σ.symm (Registry.invariant ζ))
  have hj : Registry.invariant ζ = σ (Registry.invariant ξ) := by rw [hξ,RingEquiv.apply_symm_apply]
  obtain ⟨u,ht,hp⟩ := unit_over hu hg hc ξ
  have hn := lift_ne (order_zero_test hp (NeZero.ne d))
  have hy := fixed_le hu (ht.power hc)
  rw [← map_pow] at hy
  obtain ⟨g,_,hx⟩ := transport hN σ hy
  have hz := hx.unit_order hN hy hj hp
  have h0 := fixed_le hu (he.div ht)
  obtain ⟨c,_,hcc⟩ := transport hN σ h0
  have hv : b = c^d * g := by
    have h := (hcc.pow d).mul hx
    rw [map_pow,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hn)] at h
    exact hs.unique h
  have hh := hcc.ne (div_ne_zero ha hn)
  rw [hv,ord_mul ζ (pow_ne_zero d hh) (hx.ne (lift_ne (pow_ne_zero d
    (order_zero_test hp (NeZero.ne d))))),hz,add_zero,ord_pow ζ hh]
  exact dvd_mul_right _ _
end GLPrime.ModularField
end
end
-- Kummer.Continuous
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V D : Set ℂ} {F G L : ℂ → ℂ}
lemma root_diff (hd : d ≠ 0) (hz : G z ≠ 0) (hg : ContinuousAt G z)
    (h : DifferentiableAt ℂ (fun w => G w ^ d) z) : DifferentiableAt ℂ G z := by
  have hf := hasStrictDerivAt_pow d (G z)
  have hn : (d:ℂ) * G z ^ (d-1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hd) (pow_ne_zero _ hz)
  have hv := (hf.to_localInverse hn).hasDerivAt.differentiableAt
  apply (hv.comp z h).congr_of_eventuallyEq
  exact (hg.eventually (hf.eventually_left_inverse hn)).mono (fun _ he => he.symm)
lemma local_equal (hd : d ≠ 0) (hz : G z ≠ 0) (hg : ContinuousAt G z)
    (hl : ContinuousAt L z) (ha : G z = L z)
    (he : ∀ᶠ w in 𝓝 z, G w ^ d = L w ^ d) : G =ᶠ[𝓝 z] L := by
  have hf := hasStrictDerivAt_pow d (G z)
  have hn : (d:ℂ) * G z ^ (d-1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hd) (pow_ne_zero _ hz)
  have hi := hf.eventually_left_inverse hn
  have ht : Tendsto L (𝓝 z) (𝓝 (G z)) := ha.symm ▸ hl.tendsto
  filter_upwards [he,hg.eventually hi,ht.eventually hi] with w hw h₁ h₂
  rw [hw,h₂] at h₁
  exact h₁.symm
structure Branch (d : ℕ) (F G : ℂ → ℂ) (V : Set ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ G V
  value : ∀ z ∈ V, G z ^ d = F z
lemma Branch.mono (h : Branch d F G V) (hD : D ⊆ V) : Branch d F G D :=
  ⟨h.analytic.mono hD,fun _ hz => h.value _ (hD hz)⟩
lemma Branch.unique (h : Branch d F G V) (k : Branch d F L V) (hd : d ≠ 0)
    (ho : IsOpen V) (hv : IsPreconnected V) (hz : z ∈ V) (hn : F z ≠ 0)
    (he : G z = L z) : Set.EqOn G L V := by
  apply h.analytic.eqOn_of_preconnected_of_eventuallyEq k.analytic hv hz
  have hg : G z ≠ 0 := fun h0 => hn (by rw [← h.value z hz,h0,zero_pow hd])
  apply local_equal hd hg (h.analytic z hz).continuousAt (k.analytic z hz).continuousAt he
  filter_upwards [ho.mem_nhds hz] with w hw using (h.value w hw).trans (k.value w hw).symm
lemma without_zeros (hd : d ≠ 0) (ho : IsOpen V) (hv : Convex ℝ V) (hne : V.Nonempty)
    (hf : AnalyticOnNhd ℂ F V) (hn : ∀ z ∈ V, F z ≠ 0) : ∃ G, Branch d F G V := by
  let _ : ContractibleSpace V := hv.contractibleSpace hne
  have hs : IsSimplyConnected V := by unfold IsSimplyConnected;infer_instance
  obtain ⟨G,hg,he⟩ := Complex.exists_continuousOn_pow_eq hs ho hf.continuousOn
    (by rintro ⟨z,hz,h⟩;exact hn z hz h) hd
  refine ⟨G,DifferentiableOn.analyticOnNhd ?_ ho,fun z _ => he z⟩
  intro z hz
  have hn' : G z ≠ 0 := fun h0 => hn z hz (by rw [← he,h0,zero_pow hd])
  apply DifferentiableAt.differentiableWithinAt
  apply root_diff hd hn' (hg.continuousAt (ho.mem_nhds hz))
  simp_rw [he]
  exact (hf z hz).differentiableAt
end GLPrime.ModularField
end
end
-- Kummer.Remove
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V D : Set ℂ} {F G L : ℂ → ℂ}
structure Prepared (d : ℕ) (F : ℂ → ℂ) (V : Set ℂ) : Prop where
  hol : AnalyticOnNhd ℂ F V
  finite : ∀ x ∈ V, analyticOrderAt F x ≠ ⊤
  div : ∀ x ∈ V, d ∣ analyticOrderNatAt F x
lemma Prepared.mono (h : Prepared d F V) (hs : D ⊆ V) : Prepared d F D :=
  ⟨h.hol.mono hs,fun x hx => h.finite x (hs hx),fun x hx => h.div x (hs hx)⟩
lemma remove_zero (hf : Prepared d F V) (hz : z ∈ V) : ∃ n : ℕ, ∃ G : ℂ → ℂ,
    Prepared d G V ∧ G z ≠ 0 ∧ ∀ w, F w = (w-z)^(d*n) * G w := by
  obtain ⟨n,hn⟩ := hf.div z hz
  obtain ⟨g,hg,hg₀,he⟩ := (hf.hol z hz).analyticOrderAt_ne_top.mp (hf.finite z hz)
  simp only [hn,smul_eq_mul] at he
  let L := fun w : ℂ => (w-z)^(d*n)
  let G := fun w : ℂ => if w = z then g z else F w / L w
  have hl : AnalyticOnNhd ℂ L Set.univ := by
    intro w _
    exact (analyticAt_id.sub analyticAt_const).pow _
  have hl₀ {w : ℂ} (hw : w ≠ z) : L w ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw)
  have eq : F = L * G := by
    funext w
    rw [Pi.mul_apply]
    by_cases hw : w = z
    · subst w
      simpa [L,G] using he.eq_of_nhds
    simp only [G,ite_eq_right hw,mul_div_cancel₀ _ (hl₀ hw)]
  have hh : AnalyticOnNhd ℂ G V := by
    intro w hw
    by_cases hw' : w = z
    · subst w
      apply hg.congr
      filter_upwards [he] with x hx
      by_cases hx' : x = z
      · simp [G,hx']
      have hv : F x = L x * g x := hx
      simp only [G,ite_eq_right hx',hv,mul_div_cancel_left₀ _ (hl₀ hx')]
    apply ((hf.hol w hw).div (hl _ (Set.mem_univ _)) (hl₀ hw')).congr
    filter_upwards [eventually_ne_nhds hw'] with x hx
    simp [G,hx]
  have hnz : G z ≠ 0 := by simpa only [G,ite_eq_left rfl] using hg₀
  have ho {w : ℂ} (hw : w ∈ V) (h' : w ≠ z) :
      analyticOrderAt F w = analyticOrderAt G w := by
    rw [eq,analyticOrderAt_mul (hl w (Set.mem_univ _)) (hh w hw),
      analyticOrderAt_eq_zero.mpr (Or.inr (hl₀ h')),zero_add]
  have hu : analyticOrderAt G z = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hnz)
  refine ⟨n,G,⟨hh,fun w hw => ?_,fun w hw => ?_⟩,hnz,fun w => congrFun eq w⟩
  · by_cases h' : w = z
    · simp [h',hu]
    rw [← ho hw h']; exact hf.finite w hw
  by_cases h' : w = z
  · simp [h',analyticOrderNatAt,hu]
  simpa only [analyticOrderNatAt,ho hw h'] using hf.div w hw
end GLPrime.ModularField
end
end
-- Kummer.Branch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V D : Set ℂ} {F G L : ℂ → ℂ}
lemma branch_finite (hd : d ≠ 0) (ho : IsOpen V) (hv : Convex ℝ V) (hne : V.Nonempty)
    (hf : Prepared d F V) (s : Finset ℂ) (hs : ∀ w ∈ V, F w = 0 → w ∈ s) :
    ∃ G, Branch d F G V := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    exact without_zeros hd ho hv hne hf.hol fun w hw h => notMem_empty _ (hs w hw h)
  | @insert z s _ ih =>
    by_cases hz : z ∈ V
    · obtain ⟨n,g,hg,hg₀,he⟩ := remove_zero hf hz
      have ht : ∀ w ∈ V, g w = 0 → w ∈ s := by
        intro w hw h
        have ha := hs w hw (by rw [he,h,mul_zero])
        exact (mem_insert.mp ha).resolve_left (fun e => hg₀ (e ▸ h))
      obtain ⟨L,hL⟩ := ih hg ht
      refine ⟨fun w => (w-z)^n * L w,⟨fun w hw =>
        ((analyticAt_id.sub analyticAt_const).pow _).mul (hL.analytic w hw),fun w hw => ?_⟩⟩
      rw [mul_pow,hL.value w hw,← pow_mul,mul_comm n,he]
    apply ih hf
    intro w hw h
    exact (mem_insert.mp (hs w hw h)).resolve_left (fun e => hz (e ▸ hw))
lemma Branch.choose (h : Branch d F G V) (hd : d ≠ 0) (hz : z ∈ V)
    (hn : F z ≠ 0) (ha : x^d = F z) : ∃ L, Branch d F L V ∧ L z = x := by
  have hh : G z ≠ 0 := fun e => hn (by rw [← h.value z hz,e,zero_pow hd])
  refine ⟨fun w => x / G z * G w,⟨fun y hy => analyticAt_const.mul (h.analytic y hy),
    fun w hw => ?_⟩,div_mul_cancel₀ _ hh⟩
  rw [mul_pow,div_pow,ha,h.value z hz,div_self hn,one_mul,h.value w hw]
lemma branch_glue (hd : d ≠ 0) (hoD : IsOpen D) (hn : F z ≠ 0)
    (h : ∀ y ∈ D, ∃ V : Set ℂ, ∃ G : ℂ → ℂ,
      IsOpen V ∧ Convex ℝ V ∧ z ∈ V ∧ y ∈ V ∧ Branch d F G V ∧ G z = x) :
    ∃ G, Branch d F G D := by
  choose V G ho hv h₁ h₂ hb hg using h
  let L := fun y : ℂ => if hy : y ∈ D then G y hy y else 0
  refine ⟨L,fun y hy => ?_,fun y hy => ?_⟩
  · apply ((hb y hy).analytic _ (h₂ y hy)).congr
    filter_upwards [(ho y hy).mem_nhds (h₂ y hy),hoD.mem_nhds hy] with w hw hwD
    simp only [L,dite_eq_left hwD]
    let s := V y hy ∩ V w hwD
    have h₀ : z ∈ s := ⟨h₁ _ _,h₁ _ _⟩
    have hw₀ : w ∈ s := ⟨hw,h₂ _ _⟩
    have hr := ((hb y hy).mono (Set.inter_subset_left (t:=V w hwD))).unique
      ((hb w hwD).mono (Set.inter_subset_right (s:=V y hy))) hd
      ((ho _ _).inter (ho _ _)) ((hv _ _).inter (hv _ _)).isPreconnected h₀ hn
      ((hg y hy).trans (hg w hwD).symm)
    exact hr hw₀
  · simp only [L,dite_eq_left hy]
    exact (hb y hy).value _ (h₂ y hy)
end GLPrime.ModularField
end
end
-- Kummer.Global
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V D : Set ℂ} {F G L : ℂ → ℂ}
open Metric
lemma two_places (hx : 0 < x.im) (hy : 0 < y.im) :
    ∃ V K : Set ℂ, IsOpen V ∧ Convex ℝ V ∧ x ∈ V ∧ y ∈ V ∧
      V ⊆ K ∧ IsCompact K ∧ K ⊆ {z : ℂ | 0 < z.im} := by
  let r := max ‖x‖ ‖y‖ + 1
  let b := min x.im y.im / 2
  have hb : 0 < b := by unfold b;positivity
  have hb' : b < min x.im y.im := half_lt_self (lt_min hx hy)
  refine ⟨ball (0:ℂ) r ∩ {z : ℂ | b < z.im},closedBall (0:ℂ) r ∩ {z : ℂ | b ≤ z.im},
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im),
    (convex_ball _ _).inter (convex_halfSpace_im_gt _),
    ⟨mem_ball_zero_iff.mpr ((le_max_left _ _).trans_lt (lt_add_one _)),
      hb'.trans_le (min_le_left _ _)⟩,
    ⟨mem_ball_zero_iff.mpr ((le_max_right _ _).trans_lt (lt_add_one _)),
      hb'.trans_le (min_le_right _ _)⟩,
    fun w h => ⟨ball_subset_closedBall h.1,show b ≤ w.im from (show b < w.im from h.2).le⟩,
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im),
    fun _ h => hb.trans_le h.2⟩
lemma plane_branch (hd : d ≠ 0) (hf : Prepared d F {z | 0 < z.im})
    (hx : 0 < x.im) (hn : F x ≠ 0) : ∃ G, Branch d F G {z | 0 < z.im} := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (F x) (Nat.pos_of_ne_zero hd)
  apply branch_glue (x:=c) hd isOpen_upperHalfPlaneSet hn
  intro y hy
  obtain ⟨V,K,ho,hv,hx',hy',hk,hi,hs⟩ := two_places hx hy
  have hdisk := hf.hol.preimage_zero_mem_codiscreteWithin hn hx
    ⟨⟨x,hx⟩,halfplane_connected⟩
  have ht := hi.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono hs hdisk)
  have hzero : ∀ w ∈ V, F w = 0 → w ∈ ht.toFinset := by
    intro w hw he
    rw [Set.Finite.mem_toFinset]
    exact ⟨hk hw,fun h => h he⟩
  obtain ⟨G,hg⟩ := branch_finite hd ho hv ⟨x,hx'⟩ (hf.mono (hk.trans hs)) _ hzero
  obtain ⟨L,hl,hL⟩ := hg.choose hd hx' hn hc
  exact ⟨V,L,ho,hv,hx',hy',hl,hL⟩
lemma hol_root (hd : d ≠ 0) (hu : u ≠ 0) (ho : DivisibleAt d (liftR u)) :
    ∃ f : ℍ → ℂ, MDiff f ∧ f^d = u.val := by
  have hp : Prepared d (plane u) {z | 0 < z.im} := by
    refine ⟨plane_analytic u,fun z hz => finite_order hu ⟨z,hz⟩,fun z hz => ?_⟩
    have he := ho ⟨z,hz⟩
    rw [ord_lift _ hu,multiplicity] at he
    exact_mod_cast he
  obtain ⟨τ,hτ⟩ := nonzero hu
  obtain ⟨G,hg⟩ := plane_branch hd hp τ.im_pos (by rwa [plane_coe])
  refine ⟨fun ζ : ℍ => G ζ,?_,?_⟩
  · intro ζ
    exact (hg.analytic ζ ζ.im_pos).differentiableAt.mdifferentiableAt.comp ζ
      (mdifferentiable_coe ζ)
  funext ζ
  exact (hg.value ζ ζ.im_pos).trans (plane_coe _ _)
end GLPrime.ModularField
end
end
-- Kummer.WeakRoot
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
lemma Growth.root (hd : 0 < d) (hf : Growth (f^d)) : Growth f := by
  obtain ⟨n,hn⟩ := hf
  have h : Leading 1 (-(↑(n+1:ℕ):ℤ)) (f^d) 0 := hn.before (by omega)
  have ht : Leading 1 (-(↑(n+1:ℕ):ℤ)) (fun _ => 1) 0 :=
    (Leading.const 1).before (by omega)
  let D := fun τ => Registry.qt 1 τ ^ (- -(↑(n+1:ℕ):ℤ))
  have hD : Tendsto D atImInfty (𝓝 0) := by simpa only [Leading,D,mul_one] using ht
  have hs : Tendsto (fun τ => D τ * f τ ^ d) atImInfty (𝓝 0) := h
  refine ⟨n+1,?_⟩
  change Tendsto (fun τ => D τ * f τ) _ _
  refine squeeze_zero_norm' ?_ (show Tendsto (fun τ => ‖D τ‖ + ‖D τ * f τ ^ d‖)
    atImInfty (𝓝 0) from ?_)
  · apply Eventually.of_forall
    intro τ
    rw [norm_mul,norm_mul,norm_pow]
    rcases le_total ‖f τ‖ 1 with he|he
    · exact (mul_le_of_le_one_right (norm_nonneg _) he).trans (le_add_of_nonneg_right
        (by positivity))
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ he hd.ne') (norm_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity))
  simpa only [norm_zero,add_zero] using hD.norm.add hs.norm
lemma Weak.root (hd : 0 < d) (hh : MDiff f) (hf : Weak (f^d)) : Weak f where
  hol := hh
  cusp A := Growth.root hd (hf.cusp A)
  orb := by
    apply Set.Finite.of_finite_fibers (fun g : ℍ → ℂ => g^d)
    · apply hf.orb.subset
      rintro _ ⟨_,⟨A,rfl⟩,rfl⟩
      exact ⟨A,rfl⟩
    rintro _ ⟨_,⟨A,rfl⟩,rfl⟩
    let a := keep (change_hol A hh)
    refine (((Polynomial.nthRoots d (a ^ d)).toFinset.finite_toSet).image
      (fun g : H => g.val)).subset ?_
    rintro _ ⟨⟨B,rfl⟩,hb⟩
    refine ⟨keep (change_hol B hh),?_,rfl⟩
    rw [SetLike.mem_coe,Multiset.mem_toFinset,Polynomial.mem_nthRoots hd]
    exact Subtype.ext hb
theorem weak_root (hd : d ≠ 0) (hu : u ≠ 0) (ho : DivisibleAt d (liftR u)) :
    ∃ v : R, v ^ d = u := by
  obtain ⟨f,hf,he⟩ := hol_root hd hu ho
  have hw : Weak (f^d) := he.symm ▸ (weak u)
  exact ⟨⟨f,Weak.root (Nat.pos_of_ne_zero hd) hf hw⟩,Subtype.ext he⟩
end GLPrime.ModularField
end
end
-- Kummer.Lift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
theorem field_root (hd : d ≠ 0) (ha : a ≠ 0) (ho : DivisibleAt d a) :
    ∃ b : E, b ^ d = a := by
  obtain ⟨u,v,hu,hv,h⟩ := ratio ha
  let t := u*v^(d-1)
  have ht : t ≠ 0 := mul_ne_zero hu (pow_ne_zero _ hv)
  have he : a * liftR v ^ d = liftR t := by
    unfold t
    rw [map_mul,map_pow,← h,mul_assoc,← pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)]
  have hp : DivisibleAt d (liftR t) := by
    intro ζ
    rw [← he,ord_mul ζ ha (pow_ne_zero _ (lift_ne hv)),ord_pow ζ (lift_ne hv)]
    exact dvd_add (ho _) (dvd_mul_right _ _)
  obtain ⟨b,hb⟩ := weak_root hd ht hp
  refine ⟨liftR b / liftR v,?_⟩
  rw [div_pow,← map_pow,hb,← he,mul_div_cancel_right₀ _ (pow_ne_zero _ (lift_ne hv))]
lemma scalar_root [NeZero d] (h : a^d = 1) :
    ∃ z : ℂ, z^d = 1 ∧ algebraMap ℂ E z = a := by
  have ht := (Registry.omega_primitive d).map_of_injective (algebraMap ℂ E).injective
  obtain ⟨i,_,hi⟩ := ht.eq_pow_of_pow_eq_one h
  refine ⟨Registry.omegaN d ^ i,?_,by rw [map_pow];exact hi⟩
  rw [← pow_mul,mul_comm,pow_mul,(Registry.omega_primitive d).pow_eq_one,one_pow]
lemma eigen_unique {ρ : U →* ℂ} (ha : a ≠ 0) (hc : eigen χ a) (hg : eigen ρ a) :
    χ = ρ := by
  apply MonoidHom.ext
  intro A
  apply (algebraMap ℂ E).injective
  apply mul_right_cancel₀ ha
  rw [← hc,← hg]
theorem eigen_exists [NeZero d] (ha : a ≠ 0) (h : a^d ∈ fixedField U) :
    ∃ χ : U →* ℂ, FiniteOrder d χ ∧ eigen χ a := by
  have he (A : U) : ∃ z : ℂ, z ^ d = 1 ∧ act A.val a = algebraMap ℂ E z * a := by
    obtain ⟨z,hz,hc⟩ := scalar_root (d:=d) (a:=act A.val a / a)
      (by rw [div_pow,← map_pow,h _ A.property,div_self (pow_ne_zero _ ha)])
    exact ⟨z,hz,(div_eq_iff ha).mp hc.symm⟩
  choose f hf hl using he
  let χ : U →* ℂ :=
    { toFun := f
      map_one' := by
        apply (algebraMap ℂ E).injective
        apply mul_right_cancel₀ ha
        rw [← hl,map_one,Subgroup.coe_one,map_one,one_mul]
        rfl
      map_mul' := fun A B => by
        apply (algebraMap ℂ E).injective
        apply mul_right_cancel₀ ha
        rw [← hl,Subgroup.coe_mul,map_mul]
        change act A.val (act B.val a) = _
        rw [hl,map_mul,act_c,hl,map_mul]
        ring }
  exact ⟨χ,hf,hl⟩
end GLPrime.ModularField
end
end
-- Kummer.Transport
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
variable {ψ φ : U →* ℂ} {θ₁ θ₂ θ₃ : Gamma1 N →* ℂ} {ρ : ℂ ≃+* ℂ}
lemma principal_le_column (N : ℕ) : Gamma N ≤ Gamma1 N := by
  intro A h
  obtain ⟨u,_,v,w⟩ := Gamma_mem.mp h
  exact (Gamma1_mem N A).mpr ⟨u,w,v⟩
theorem FiniteOrder.represent [NeZero N] [NeZero d] (hu : Gamma N ≤ U) (hg : Free U)
    (hc : FiniteOrder d χ) : ∃ a : E, a ≠ 0 ∧ eigen χ a := by
  obtain ⟨u,he,h⟩ := unit_at hu hg hc (default : ℍ)
  exact ⟨_,lift_ne (fun hz => h (by rw [hz,map_zero])),he⟩
lemma eigen.mul (ha : eigen χ a) (hb : eigen ψ b) : eigen (χ*ψ) (a*b) := by
  intro A
  rw [map_mul,ha A,hb A,MonoidHom.mul_apply,map_mul,mul_mul_mul_comm]
lemma eigen.fixed (ha : eigen χ a) (hb : b ∈ fixedField U) : eigen χ (a*b) := by
  intro A
  rw [map_mul,ha A,hb _ A.property,mul_assoc]
lemma eigen.from_power [NeZero d] (ha : eigen χ a) (hn : a ≠ 0)
    (he : b^d = a^d) : eigen χ b := by
  obtain ⟨z,_,hz⟩ := scalar_root (a := b/a) (d := d)
    (by rw [div_pow,he,div_self (pow_ne_zero _ hn)])
  rw [(div_eq_iff hn).mp hz.symm]
  exact ha.scale z
variable [NeZero N] [NeZero d]
def Transport (N d : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (χ ψ : Gamma1 N →* ℂ) :=
  ∃ a b : E, a ≠ 0 ∧ b ≠ 0 ∧ eigen χ a ∧ eigen ψ b ∧ Shift N σ (a^d) (b^d)
theorem lift_character (hN : 5 ≤ N) (σ : ℂ ≃+* ℂ) (hc : FiniteOrder d θ₁)
    (ha : a ≠ 0) (he : eigen θ₁ a) :
    ∃ b : E, b ≠ 0 ∧ Shift N σ (a^d) (b^d) ∧ ∃ ψ : Gamma1 N →* ℂ, FiniteOrder d ψ ∧ eigen ψ b := by
  have hN' : 4 ≤ N := by omega
  obtain ⟨c,hc₁,hs⟩ := column_transport hN' σ (he.power hc)
  have hn := hs.ne (pow_ne_zero _ ha)
  have hv := hs.divisible hN' (principal_le_column _) (free_column hN) hc ha he
  obtain ⟨b,rfl⟩ := field_root (NeZero.ne d) hn hv
  have hb : b ≠ 0 := by intro hx;exact hn (by rw [hx,zero_pow (NeZero.ne d)])
  exact ⟨b,hb,hs,eigen_exists hb hc₁⟩
theorem transport_character (hN : 5 ≤ N) (σ : ℂ ≃+* ℂ) (hc : FiniteOrder d θ₁) :
    ∃ ψ, FiniteOrder d ψ ∧ Transport N d σ θ₁ ψ := by
  obtain ⟨a,ha,he⟩ := hc.represent (principal_le_column _) (free_column hN)
  obtain ⟨b,hb,hs,ψ,hp,hf⟩ := lift_character hN σ hc ha he
  exact ⟨ψ,hp,a,b,ha,hb,he,hf,hs⟩
namespace Transport
omit [NeZero d] in
lemma apply (h : Transport N d σ θ₁ θ₂) (hN : 4 ≤ N)
    (ha : a ≠ 0) (he : eigen θ₁ a) :
    ∃ b : E, b ≠ 0 ∧ eigen θ₂ b ∧ Shift N σ (a^d) (b^d) := by
  obtain ⟨x,y,hx,hy,h₁,h₂,hs⟩ := h
  obtain ⟨z,hz,ht⟩ := column_transport hN σ (he.div h₁)
  refine ⟨y*z,mul_ne_zero hy (ht.ne (div_ne_zero ha hx)),h₂.fixed hz,?_⟩
  have hr := hs.mul (ht.pow d)
  rwa [div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hx),← mul_pow] at hr
lemma unique (h : Transport N d σ θ₁ θ₂) (hN : 4 ≤ N)
    (g : Transport N d σ θ₁ θ₃) : θ₂ = θ₃ := by
  obtain ⟨x,y,hx,hy,h₁,h₂,hs⟩ := h
  obtain ⟨z,hzn,hz,ht⟩ := g.apply hN hx h₁
  exact eigen_unique hy h₂ (hz.from_power hzn (hs.unique ht))
end Transport
end GLPrime.ModularField
end
end
-- Kummer.Laws
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
variable {ψ φ : U →* ℂ} {θ₁ θ₂ θ₃ : Gamma1 N →* ℂ} {ρ : ℂ ≃+* ℂ}
variable [NeZero N]
lemma Shift.id (hN : 4 ≤ N) (ha : a ∈ principal N) : Shift N 1 a a := by
  obtain ⟨X,hx⟩ := expression hN ha
  exact ⟨X,hx,by rw [qAct_one];exact hx⟩
lemma Transport.comp (h : Transport N d σ θ₁ θ₂) (g : Transport N d ρ θ₂ θ₃)
    (hN : 4 ≤ N) : Transport N d (ρ*σ) θ₁ θ₃ := by
  obtain ⟨a,b,ha,hb,he,hf,hs⟩ := h
  obtain ⟨c,hc,hg,ht⟩ := g.apply hN hb hf
  exact ⟨a,c,ha,hc,he,hg,hs.comp ht⟩
lemma Transport.id [NeZero d] (hN : 5 ≤ N) (hc : FiniteOrder d θ₁) :
    Transport N d 1 θ₁ θ₁ := by
  obtain ⟨a,ha,he⟩ := hc.represent (principal_le_column _) (free_column hN)
  exact ⟨a,a,ha,ha,he,he,Shift.id (by omega) (column_le _ (he.power hc))⟩
end GLPrime.ModularField
end
end
-- Kummer.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
variable {ψ φ : U →* ℂ} {θ₁ θ₂ θ₃ : Gamma1 N →* ℂ} {ρ : ℂ ≃+* ℂ}
lemma fg_sl : Group.FG DM.SL :=
  Group.fg_iff.mpr ⟨_,SpecialLinearGroup.SL2Z_generators,(Set.finite_singleton _).insert _⟩
lemma fg_sub (U : Subgroup DM.SL) [U.FiniteIndex] : Group.FG U := by
  letI := fg_sl
  infer_instance
lemma char_ext {s : Set U} (hs : Subgroup.closure s = ⊤)
    (h : ∀ A ∈ s, χ A = ψ A) : χ = ψ := by
  apply MonoidHom.ext
  intro A
  have hA : A ∈ Subgroup.closure s := by rw [hs];trivial
  induction hA using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => rw [map_one,map_one]
  | mul x y _ _ h₁ h₂ => rw [map_mul,map_mul,h₁,h₂]
  | inv x _ he =>
    apply mul_left_cancel₀ ((Group.isUnit x).map χ).ne_zero
    rw [← map_mul,he,← map_mul,mul_inv_cancel,map_one,map_one]
abbrev FChar (U : Subgroup DM.SL) (d : ℕ) := {χ : U →* ℂ // FiniteOrder d χ}
theorem finite_char (U : Subgroup DM.SL) [U.FiniteIndex] (d : ℕ) [NeZero d] :
    Finite (FChar U d) := by
  obtain ⟨s,hs,hf⟩ := Group.fg_iff.mp (fg_sub U)
  let t := (Set.Iio d).image (fun j => Registry.omegaN d ^ j)
  have ht : t.Finite := (Set.finite_Iio _).image _
  letI := ht.fintype
  letI := hf.fintype
  let f : FChar U d → s → t := fun χ A =>
    ⟨χ.val A.val,by
      obtain ⟨j,hj,he⟩ := (Registry.omega_primitive d).eq_pow_of_pow_eq_one (χ.property A.val)
      exact ⟨j,hj,he⟩⟩
  exact Finite.of_injective f fun χ ψ h => Subtype.ext (char_ext hs fun A hA =>
    congrArg Subtype.val (congrFun h ⟨A,hA⟩))
end GLPrime.ModularField
end
end
-- Inertia.Frattini
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
variable {ℓ p r : ℕ} {γ : U →* G} {j₀ : G → U} {χ : G →* ℂ}
lemma frattini [Finite G] [Fact ℓ.Prime] (hp : IsPGroup ℓ G)
    (D : Subgroup G) (hd : D ≠ ⊤) :
    ∃ χ : G →* ℂ, (∀ g, χ g ^ ℓ = 1) ∧ (∀ g ∈ D, χ g = 1) ∧ ∃ g, χ g ≠ 1 := by
  have := hp.isNilpotent
  obtain ⟨H,hH,h⟩ := (eq_top_or_exists_le_coatom D).resolve_left hd
  have : H.Normal := Subgroup.NormalizerCondition.normal_of_coatom H Group.normalizerCondition_of_isNilpotent hH
  have hi : Nat.card (G ⧸ H) = ℓ := by
    rw [← H.index_eq_card]
    exact hp.isCoatom_iff_index_eq_prime.mp hH
  let e := mulEquivOfPrimeCardEq hi (Complex.card_rootsOfUnity ℓ)
  let f := e.toMonoidHom.comp (QuotientGroup.mk' H)
  let χ := (Units.coeHom ℂ).comp ((rootsOfUnity ℓ ℂ).subtype.comp f)
  have he (g : G) : χ g = 1 ↔ g ∈ H := by
    change ((f g).val : ℂ) = 1 ↔ _
    rw [← Units.val_one (α:=ℂ),Units.val_inj,← Subgroup.coe_one (H:=rootsOfUnity ℓ ℂ),
      Subtype.val_inj]
    exact (map_eq_one_iff e e.injective).trans (QuotientGroup.eq_one_iff _)
  refine ⟨χ,fun g => (mem_rootsOfUnity' _ _).mp (f g).property,
    fun g hg => (he g).mpr (h hg),?_⟩
  by_contra! hx
  exact hH.1 (top_unique fun g _ => (he g).mp (hx g))
def preserves (s : Finset G) : Subgroup G where
  carrier := {g | ∀ h ∈ s, g*h ∈ s}
  one_mem' := fun h hh => by simpa
  mul_mem' := fun {g k} hg hk h hh => by rw [mul_assoc];exact hg _ (hk h hh)
  inv_mem' := by
    intro g hg
    have he : s.image (fun h => g*h) = s := by
      exact eq_of_subset_of_card_le (image_subset_iff.mpr hg)
        (card_image_of_injective s (mul_right_injective g)).ge
    intro h hh
    obtain ⟨x,hx,hk⟩ := mem_image.mp (show h ∈ s.image (fun x => g*x) by rwa [he])
    rwa [← hk,inv_mul_cancel_left]
lemma preserves_proper {s : Finset G} (h : 1 ∈ s) (hn : ∃ g, g ∉ s) :
    preserves s ≠ ⊤ := by
  obtain ⟨g,hg⟩ := hn
  intro he
  have hm : g ∈ preserves s := by rw [he];trivial
  exact hg (by simpa using hm 1 h)
end GLPrime.ModularField
end
end
-- Inertia.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
variable {ℓ p r : ℕ} {γ : U →* G} {j₀ : G → U} {χ : G →* ℂ}
def kernelField (γ : U →* G) := fixedField (γ.ker.map U.subtype)
lemma in_kernel : a ∈ kernelField γ ↔ ∀ A : U, γ A = 1 → act A.val a = a := by
  refine ⟨fun h A hA => h _ ⟨A,hA,rfl⟩,?_⟩
  rintro h A ⟨B,hB,rfl⟩
  exact h B hB
lemma kernel_le (γ : U →* G) : full ≤ kernelField γ :=
  fun _ ha => in_kernel.mpr fun A _ => full_iff.mp ha _
lemma kernel_equal (ha : a ∈ kernelField γ) {A B : U} (h : γ A = γ B) :
    act A.val a = act B.val a := by
  have he := in_kernel.mp ha (B⁻¹*A) (by rw [map_mul,map_inv,h,inv_mul_cancel])
  have ht := congrArg (act B.val) he
  change (act B.val * act (B⁻¹*A).val) a = _ at ht
  rwa [← map_mul,Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_cancel_left] at ht
lemma kernel_mem (ha : a ∈ kernelField γ) (A : U) : act A.val a ∈ kernelField γ := by
  apply in_kernel.mpr
  intro B h
  change (act B.val * act A.val) a = _
  rw [← map_mul,← Subgroup.coe_mul]
  exact kernel_equal ha (by rw [map_mul,h,one_mul])
lemma kernel_action (hj : Function.RightInverse j₀ γ) (ha : a ∈ kernelField γ)
    (A : U) (g : G) : act A.val (act (j₀ g).val a) = act (j₀ (γ A * g)).val a := by
  change (act A.val * act (j₀ g).val) a = _
  rw [← map_mul,← Subgroup.coe_mul]
  exact kernel_equal ha (by rw [map_mul,hj _,hj _])
end GLPrime.ModularField
end
end
-- Inertia.Indicator
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
variable {ℓ p r : ℕ} {γ : U →* G} {j₀ : G → U} {χ : G →* ℂ}
lemma kernel_selector (hj : Function.RightInverse j₀ γ) (hv : SmallValue ν)
    (ha : a ∈ kernelField γ) (h : Reads ν a 1)
    {A : U} (hb : ¬Reads ν (act A.val a) 1) [Fintype G] :
    ∃ D : Subgroup G, D ≠ ⊤ ∧ ∃ x ∈ kernelField γ, ∀ g : G,
      Reads ν (act (j₀ g).val x) (if g ∈ D then 1 else 0) := by
  let s := univ.filter fun g => ν (act (j₀ g).val a - 1) < 1
  have h1 : 1 ∈ s := mem_filter.mpr ⟨mem_univ _,by
    rw [in_kernel.mp ha _ (hj 1)];exact h.sub⟩
  have hn : γ A ∉ s := by
    intro hs
    have ht := (mem_filter.mp hs).2
    rw [kernel_equal ha (hj (γ A))] at ht
    exact hb (Reads.at_one.mpr ht)
  obtain ⟨x,hx,hr⟩ := selector hv univ (fun g => (j₀ g).val) a (kernel_le γ) ha
  refine ⟨preserves s,preserves_proper h1 ⟨_,hn⟩,
    ∏ g ∈ s, act (j₀ g).val x,(kernelField γ).prod_mem (fun _ _ => kernel_mem hx _),?_⟩
  intro g
  rw [map_prod]
  have hh (i : G) : Reads ν (act (j₀ g).val (act (j₀ i).val x)) (if g*i ∈ s then 1 else 0) := by
    rw [kernel_action hj hx,hj g]
    simpa only [s,mem_filter,mem_univ,true_and] using hr (g*i) (mem_univ _)
  have he : (∏ i ∈ s, if g*i ∈ s then (1:E) else 0) = if g ∈ preserves s then 1 else 0 := by
    split_ifs with hg
    · exact prod_eq_one (fun i hi => if_pos (hg i hi))
    change ¬∀ i ∈ s, g*i ∈ s at hg
    push Not at hg
    obtain ⟨i,hi,hgi⟩ := hg
    exact prod_eq_zero hi (if_neg hgi)
  rw [← he]
  exact Reads.prod s (fun i _ => hh i)
end GLPrime.ModularField
end
end
-- Inertia.Roots
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
variable {ℓ p r : ℕ} {γ : U →* G} {j₀ : G → U} {χ : G →* ℂ}
lemma Reads.pow (h : Reads ν a b) (m : ℕ) : Reads ν (a^m) (b^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero];exact Reads.one _
  | succ m ih => rw [pow_succ,pow_succ];exact ih.mul h
lemma value_root (ν : Valuation E Γ) (hd : d ≠ 0) (h : a^d = 1) : ν a = 1 := by
  have he : ν a ^ d = 1 := by rw [← map_pow,h,map_one]
  exact le_antisymm ((pow_le_one_iff_of_nonneg zero_le hd).mp he.le)
    ((one_le_pow_iff_of_nonneg zero_le hd).mp he.ge)
lemma root_sep (hn : ν (d:E) = 1) (h : a^d = 1) (ha : Reads ν a 1) : a = 1 := by
  by_contra he
  have h0 : ∑ m ∈ range d, a^m = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr he)
    rw [geom_sum_mul,h,sub_self]
  have hh := Reads.sum (range d) (fun m _ => ha.pow m)
  simp only [h0,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  exact (Reads.at_zero.mp hh.symm).ne hn
lemma normalize_power [NeZero d] (ha : Reads ν (a^d) 1) :
    ∃ z : ℂ, z^d = 1 ∧ Reads ν (a * algebraMap ℂ E z) 1 := by
  let ω := Registry.omegaN d
  have hw := (Registry.omega_primitive d).map_of_injective (algebraMap ℂ E).injective
  have he := X_pow_sub_C_eq_prod hw (Nat.pos_of_ne_zero (NeZero.ne d)) (one_pow d)
  have hh := congrArg (Polynomial.eval a) he
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_prod,mul_one] at hh
  have ht := ha.sub
  rw [hh,map_prod] at ht
  have hs : ∃ i : ℕ, ν (a - algebraMap ℂ E (ω^i)) < 1 := by
    by_contra! h
    apply ht.not_ge
    apply one_le_prod
    intro i hi
    simpa only [map_pow,ω] using h i
  obtain ⟨i,hi⟩ := hs
  have hz : (ω^i)^d = 1 := by
    rw [← pow_mul,mul_comm,pow_mul]; exact (congrArg (fun t => t^i)
      (Registry.omega_primitive d).pow_eq_one).trans (one_pow _)
  have hu : algebraMap ℂ E (ω^i) ^ d = 1 := by rw [← map_pow,hz,map_one]
  have hm := value_root ν (NeZero.ne d) hu
  refine ⟨(ω^i)⁻¹,by rw [inv_pow,hz,inv_one],Reads.at_one.mpr ?_⟩
  rw [map_inv₀,← div_eq_mul_inv,div_sub_one (by intro hc;rw [hc,map_zero] at hm;exact zero_ne_one hm),
    map_div₀,hm,div_one]
  exact hi
end GLPrime.ModularField
end
end
-- Inertia.Project
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
variable {ℓ p r : ℕ} {γ : U →* G} {j₀ : G → U} {χ : G →* ℂ}
variable [Fintype G]
def projection (j₀ : G → U) (χ : G →* ℂ) (a : E) :=
  ∑ g : G, algebraMap ℂ E (χ g⁻¹) * act (j₀ g).val a
lemma projection_eigen (hj : Function.RightInverse j₀ γ) (ha : a ∈ kernelField γ)
    (χ : G →* ℂ) : eigen (χ.comp γ) (projection j₀ χ a) := by
  intro A
  rw [projection,map_sum,mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft (γ A))
  intro g
  rw [show Equiv.mulLeft (γ A) g = γ A * g from rfl,MonoidHom.comp_apply]
  rw [map_mul,act_c,kernel_action hj ha,← mul_assoc,← map_mul]
  rw [mul_inv_rev,mul_comm (χ (γ A)),← map_mul,inv_mul_cancel_right]
lemma projection_read (D : Subgroup G)
    (ha : ∀ g : G, Reads ν (act (j₀ g).val a) (if g ∈ D then 1 else 0))
    (hl : ℓ ≠ 0) (hc : ∀ g, χ g ^ ℓ = 1) (hd : ∀ g ∈ D, χ g = 1) :
    Reads ν (projection j₀ χ a) ((Nat.card D):E) := by
  have hh (g : G) :
      Reads ν (algebraMap ℂ E (χ g⁻¹) * act (j₀ g).val a) (if g ∈ D then 1 else 0) := by
    have hu : ν (algebraMap ℂ E (χ g⁻¹)) = 1 :=
      value_root ν hl (by rw [← map_pow,hc,map_one])
    have h := (Reads.refl hu.le).mul (ha g)
    by_cases hg : g ∈ D
    · simpa only [hd _ (D.inv_mem hg),map_one,one_mul] using h
    simpa only [hg,ite_false,mul_zero] using h
  have he : (∑ g : G, if g ∈ D then (1:E) else 0) = (Nat.card D : E) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    congr 1
    exact (Fintype.card_subtype (fun g => g ∈ D)).symm
  rw [← he]
  exact Reads.sum _ (fun g _ => hh g)
omit [Fintype G] in
lemma subgroup_count [Finite G] [Fact ℓ.Prime] (hp : IsPGroup ℓ G)
    (hn : ν (ℓ:E) = 1) (D : Subgroup G) : ν (Nat.card D : E) = 1 := by
  obtain ⟨n,he⟩ := IsPGroup.iff_card.mp (hp.to_subgroup D)
  rw [he,Nat.cast_pow,map_pow,hn,one_pow]
end GLPrime.ModularField
end
end
-- Inertia.Elementary
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
variable {ℓ p r : ℕ} {γ : U →* G} {j₀ : G → U} {χ : G →* ℂ}
def Detect (ν : Valuation E Γ) (U : Subgroup DM.SL) (d : ℕ) :=
  ∀ (χ : U →* ℂ), FiniteOrder d χ → ∀ a : E, eigen χ a → Reads ν a 1 → ∀ A, χ A = 1
lemma detect_point {ψ : U →* ℂ} (hn : ν (d:E) = 1) (hc : FiniteOrder d ψ)
    (he : eigen ψ a) (ha : Reads ν a 1) (A : U) (hg : Reads ν (act A.val a) 1) :
    ψ A = 1 := by
  have hd : d ≠ 0 := by rintro rfl;simpa using hn
  have hp : algebraMap ℂ E (ψ A) ^ d = 1 := by rw [← map_pow,hc,map_one]
  have ht := (Reads.refl (value_root ν hd hp).le).mul ha
  rw [mul_one,← he A] at ht
  exact (algebraMap ℂ E).injective ((root_sep hn hp (ht.symm.trans hg)).trans (map_one _).symm)
lemma finite_kernel {ψ : U →* ℂ} [NeZero d] (hc : FiniteOrder d ψ) :
    ψ.toHomUnits.ker.FiniteIndex := by
  have ht : (Set.range ψ.toHomUnits).Finite := by
    apply Set.Finite.of_finite_image (f:=Units.val) _ (Set.injOn_of_injective Units.val_injective)
    rw [← Set.range_comp]
    exact hc.range
  have : Finite ψ.toHomUnits.range := ht
  exact Subgroup.finiteIndex_ker _
def elementary (U : Subgroup DM.SL) (d : ℕ) :=
  (⨅ χ : FChar U d, χ.val.toHomUnits.ker).map U.subtype
lemma finite_elementary [U.FiniteIndex] [NeZero d] : (elementary U d).FiniteIndex := by
  let := finite_char U d
  have h := Subgroup.finiteIndex_iInf (fun χ : FChar U d => finite_kernel χ.property)
  constructor
  rw [elementary,Subgroup.index_map_subtype]
  exact mul_ne_zero h.index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=U))
lemma elementary_mem {ψ : U →* ℂ} (hc : FiniteOrder d ψ) (he : eigen ψ a) :
    a ∈ fixedField (elementary U d) := by
  rintro _ ⟨B,hB,rfl⟩
  have hf := (Subgroup.mem_iInf.mp hB) (⟨ψ,hc⟩ : FChar U d)
  have hg : ψ B = 1 := congrArg Units.val (show ψ.toHomUnits B = 1 from hf)
  change act B.val a = _
  rw [he B,hg,map_one,one_mul]
end GLPrime.ModularField
end
end
-- Inertia.Tower
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
variable {ℓ p r : ℕ} {γ : U →* G} {j₀ : G → U} {χ : G →* ℂ}
theorem elementary_test (U : Subgroup DM.SL) [U.FiniteIndex] (ℓ : ℕ) [NeZero ℓ] :
    ∃ n : ℕ, ∃ w : Finset R, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (ν : Valuation E Γ), SmallValue ν → SmallNat ν n → Test ν w →
        ν (ℓ:E) = 1 → Detect ν U ℓ := by
  let H := elementary U ℓ
  have : H.FiniteIndex := finite_elementary
  let G := DM.SL ⧸ H.normalCore
  let := Fintype.ofFinite G
  let ρ := QuotientGroup.mk' H.normalCore
  have ht : Function.Surjective ρ := QuotientGroup.mk'_surjective _
  obtain ⟨t,ht⟩ := ht.hasRightInverse
  obtain ⟨w,hw⟩ := fixed_test ρ t ht
  refine ⟨Fintype.card G,w,fun Γ _ ν hv hn hs hℓ ψ hc a ha hr A =>
    detect_point hℓ hc ha hr A (hw Γ ν hv hn hs a ?_ hr A.val)⟩
  intro B h
  exact elementary_mem hc ha B (H.normalCore_le ((QuotientGroup.eq_one_iff _).mp h))
theorem Detect.extend [Fact ℓ.Prime] [Fintype G] (ht : Detect ν U ℓ)
    (hv : SmallValue ν) (hl : ν (ℓ:E) = 1) (hp : IsPGroup ℓ G)
    (hs : Function.Surjective γ) (ha : a ∈ kernelField γ) (h : Reads ν a 1) (A : U) :
    Reads ν (act A.val a) 1 := by
  by_contra hh
  obtain ⟨j₀,hj⟩ := hs.hasRightInverse
  obtain ⟨D,hd,x,hx,hr⟩ := kernel_selector hj hv ha h hh
  obtain ⟨χ,hc,hd',g,hg⟩ := frattini hp D hd
  have he := projection_eigen hj hx χ
  have hu := projection_read D hr (NeZero.ne ℓ) hc hd'
  have hm := subgroup_count hp hl D
  let z := algebraMap ℂ E (Nat.card D : ℂ)⁻¹
  have hz : z * (Nat.card D : E) = 1 := by
    have hn : (Nat.card D : E) ≠ 0 := by intro h₀;rw [h₀,map_zero] at hm;exact zero_ne_one hm
    unfold z
    rw [map_inv₀,map_natCast,inv_mul_cancel₀ hn]
  have hvz : ν z = 1 := by
    have hu := congrArg ν hz
    rwa [map_mul,hm,mul_one,map_one] at hu
  have h₁ := (Reads.refl hvz.le).mul hu
  rw [hz] at h₁
  obtain ⟨B,rfl⟩ := hs g
  exact hg (ht (χ.comp γ) (fun A => hc _) _ (he.scale _) h₁ B)
end GLPrime.ModularField
end
end
-- Inertia.Congruence
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
variable {ℓ p r : ℕ} {γ : U →* G} {j₀ : G → U} {χ : G →* ℂ}
lemma principal_iff (N : ℕ) (A : DM.SL) : A ∈ Gamma N ↔ DM.reduce N A = 1 := Gamma_mem'
lemma congruence_divides (N : ℕ) (A : DM.SL) (i j : Fin 2) :
    (N:ℤ) ∣ A i j - (1:Matrix (Fin 2) (Fin 2) ℤ) i j ↔
      (DM.reduce N A).val i j = (1:Matrix (Fin 2) (Fin 2) (ZMod N)) i j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero,DM.reduce_apply]
  simp [Matrix.one_apply]
lemma principal_dvd (h : A ∈ Gamma N) (i j : Fin 2) :
    (N:ℤ) ∣ (A.val - 1) i j := by
  rw [Matrix.sub_apply,congruence_divides,(principal_iff _ _).mp h]
  rfl
lemma nil_square {T : Type*} [Ring T] {D : T} (hd : D*D = 0) (m : ℕ) :
    (1+D)^m = 1 + m • D := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,hd]
    simp only [add_nsmul,one_smul,smul_zero,add_zero]
    abel
lemma principal_power (N : ℕ) (A : DM.SL) (h : A ∈ Gamma N)
    (hℓ : ℓ ∣ N) : A^ℓ ∈ Gamma (N*ℓ) := by
  let D := (DM.reduce (N*ℓ) A).val - 1
  have hD (i j : Fin 2) : D i j = ((A.val-1) i j : ℤ) := by
    simp [D,Matrix.one_apply]
  have hz (i j k l : Fin 2) : D i j * D k l = 0 := by
    rw [hD,hD,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_mul]
    exact mul_dvd_mul (principal_dvd h i j) (dvd_trans (by exact_mod_cast hℓ : (ℓ:ℤ) ∣ N)
      (principal_dvd h k l))
  have he : D*D = 0 := by ext i j;simp [Matrix.mul_apply,hz]
  have hs : ℓ • D = 0 := by
    ext i j
    rw [Matrix.smul_apply,hD,nsmul_eq_mul,Matrix.zero_apply,← Int.cast_natCast,← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_mul,mul_comm (N:ℤ)]
    exact mul_dvd_mul dvd_rfl (principal_dvd h _ _)
  rw [principal_iff,map_pow]
  apply Subtype.ext
  change (DM.reduce (N*ℓ) A).val ^ ℓ = 1
  rw [show (DM.reduce (N*ℓ) A).val = 1+D by unfold D;abel,nil_square he,hs,add_zero]
end GLPrime.ModularField
end
end
-- Inertia.Depth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
variable {ℓ p r : ℕ} {γ : U →* G} {j₀ : G → U} {χ : G →* ℂ}
lemma column_dvd (N : ℕ) (A : DM.SL) :
    A ∈ Gamma1 N ↔ (N:ℤ) ∣ A 0 0 - 1 ∧ (N:ℤ) ∣ A 1 1 - 1 ∧ (N:ℤ) ∣ A 1 0 := by
  rw [Gamma1_mem]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,sub_eq_zero]
lemma column_anti (hd : N ∣ M) : Gamma1 M ≤ Gamma1 N := by
  intro A h
  have h₁ : (N:ℤ) ∣ (M:ℤ) := by exact_mod_cast hd
  obtain ⟨hu,hv,hw⟩ := (column_dvd _ _).mp h
  exact (column_dvd _ _).mpr ⟨h₁.trans hu,h₁.trans hv,h₁.trans hw⟩
lemma column_coprime (h : N.Coprime M) (ha : A ∈ Gamma1 N) (hb : A ∈ Gamma1 M) :
    A ∈ Gamma1 (N*M) := by
  obtain ⟨u,v,w⟩ := (column_dvd _ _).mp ha
  obtain ⟨r,s,t⟩ := (column_dvd _ _).mp hb
  rw [column_dvd,Nat.cast_mul]
  exact ⟨h.isCoprime.mul_dvd u r,h.isCoprime.mul_dvd v s,h.isCoprime.mul_dvd w t⟩
lemma unipotent_level (h : A ∈ Gamma1 ℓ) : A^ℓ ∈ Gamma ℓ := by
  let D := (DM.reduce ℓ A).val - 1
  obtain ⟨u,v,w⟩ := (Gamma1_mem _ _).mp h
  have hd : D*D = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,D,u,v,w]
  have hs : ℓ • D = 0 := by ext i j;simp [nsmul_eq_mul,ZMod.natCast_self]
  rw [principal_iff,map_pow]
  apply Subtype.ext
  change (DM.reduce ℓ A).val ^ ℓ = 1
  rw [show (DM.reduce ℓ A).val = 1+D by unfold D;abel,nil_square hd,hs,add_zero]
lemma column_depth (h : A ∈ Gamma1 ℓ) (r : ℕ) : A^(ℓ^r) ∈ Gamma (ℓ^r) := by
  induction r with
  | zero => rw [pow_zero];exact mem_Gamma_one _
  | succ r ih =>
    by_cases hr : r = 0
    · subst r;simpa using unipotent_level h
    rw [pow_succ,pow_mul]
    exact principal_power _ _ ih (dvd_pow_self ℓ hr)
lemma tower_depth (h : A ∈ Gamma1 (N*ℓ)) (hc : N.Coprime ℓ) (r : ℕ) :
    A^(ℓ^r) ∈ Gamma1 (N*ℓ^r) :=
  column_coprime (hc.pow_right _)
    ((Gamma1 N).pow_mem (column_anti (dvd_mul_right _ _) h) _)
    (principal_le_column _ (column_depth (column_anti (dvd_mul_left _ _) h) _))
end GLPrime.ModularField
end
end
-- Inertia.Lift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
variable {ℓ p r : ℕ} {γ : U →* G} {j₀ : G → U} {χ : G →* ℂ}
variable {V : Subgroup DM.SL}
lemma power_core {D : Subgroup U} (h : ∀ x : U, x^(ℓ^r) ∈ D) :
    IsPGroup ℓ (U ⧸ D.normalCore) := by
  intro g
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective D.normalCore g
  refine ⟨r,?_⟩
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  intro y
  rw [← conj_pow]
  exact h _
theorem Detect.lower [Fact ℓ.Prime] [V.FiniteIndex] (ht : Detect ν U ℓ)
    (hv : SmallValue ν) (hl : ν (ℓ:E) = 1)
    (hu : V ≤ U) (he : ∀ x : U, (x.val)^(ℓ^r) ∈ V) (m : ℕ) :
    Detect ν V (ℓ^m) := by
  intro ψ hc a ha hr A
  have hd : ν ((ℓ^m:ℕ):E) = 1 := by rw [Nat.cast_pow,map_pow,hl,one_pow]
  apply detect_point hd hc ha hr
  let H := ψ.toHomUnits.ker.map V.subtype
  have : H.FiniteIndex := by
    constructor
    unfold H
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero (finite_kernel hc).index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=V))
  let D := H.comap U.subtype
  have hp (x : U) : x^(ℓ^(r+m)) ∈ D := by
    let y : V := ⟨_,he x⟩
    refine ⟨y^(ℓ^m),?_,?_⟩
    · apply MonoidHom.mem_ker.mpr
      apply Units.ext
      rw [MonoidHom.coe_toHomUnits,map_pow,hc]
      rfl
    change (y.val)^(ℓ^m) = (x.val)^(ℓ^(r+m))
    rw [pow_add,pow_mul]
  let := Fintype.ofFinite (U ⧸ D.normalCore)
  let γ := QuotientGroup.mk' D.normalCore
  have hm : a ∈ kernelField γ := by
    apply in_kernel.mpr
    intro B hB
    have hh : B ∈ D := D.normalCore_le ((QuotientGroup.eq_one_iff _).mp hB)
    obtain ⟨z,hz,he⟩ := (show B.val ∈ H from hh)
    have h₁ : ψ z = 1 := congrArg Units.val (show ψ.toHomUnits z = 1 from hz)
    rw [← he,show V.subtype z = z.val from rfl,ha z,h₁,map_one,one_mul]
  exact ht.extend hv hl (power_core hp) (QuotientGroup.mk'_surjective _) hm hr
    ⟨A.val,hu A.property⟩
theorem Detect.from_power {ψ : U →* ℂ} [NeZero d] (ht : Detect ν U d)
    (hc : FiniteOrder d ψ) (he : eigen ψ a) (ha : Reads ν (a^d) 1) : ψ = 1 := by
  obtain ⟨z,_,hz⟩ := normalize_power ha
  rw [mul_comm] at hz
  exact MonoidHom.ext (ht ψ hc _ (he.scale z) hz)
end GLPrime.ModularField
end
end
-- Inertia.Uniform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
variable {ℓ p r : ℕ} {γ : U →* G} {j₀ : G → U} {χ : G →* ℂ}
theorem tower_test (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] (hc : N.Coprime ℓ) :
    ∃ n : ℕ, ∃ w : Finset R, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (ν : Valuation E Γ), SmallValue ν → SmallNat ν n → Test ν w →
        ν (ℓ:E) = 1 → ∀ r : ℕ, 0 < r → ∀ m : ℕ, Detect ν (Gamma1 (N*ℓ^r)) (ℓ^m) := by
  obtain ⟨n,w,hw⟩ := elementary_test (Gamma1 (N*ℓ)) ℓ
  refine ⟨n,w,fun Γ _ ν hv hn ht hl r hr m => ?_⟩
  have hu : Gamma1 (N*ℓ^r) ≤ Gamma1 (N*ℓ) :=
    column_anti (mul_dvd_mul_left N (dvd_pow_self ℓ hr.ne'))
  exact (hw Γ ν hv hn ht hl).lower hv hl hu (fun x => tower_depth x.property hc r) m
end GLPrime.ModularField
end
end
-- NoRoot.Specialize
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Special
open MvPolynomial
variable {K ι : Type*} [Field K]
def Bounded {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation K Γ) (s : Finset K) := ∀ z ∈ s, ν z ≤ 1
lemma mv_bounded (p : MvPolynomial ι K) :
    ∃ s : Finset K, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : Valuation K Γ),
      Bounded ν s → ∀ x : ι → K, (∀ i, ν (x i) ≤ 1) → ν (aeval x p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨{a},fun Γ _ ν h x _ => ?_⟩
    simpa using h a (mem_singleton_self _)
  | add p q hp hq =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨t,ht⟩ := hq
    refine ⟨s∪t,fun Γ _ ν h x hx => ?_⟩
    rw [map_add]
    exact ν.map_add_le (hs Γ ν (fun z hz => h z (mem_union_left _ hz)) x hx)
      (ht Γ ν (fun z hz => h z (mem_union_right _ hz)) x hx)
  | mul_X p i hp =>
    obtain ⟨s,hs⟩ := hp
    refine ⟨s,fun Γ _ ν h x hx => ?_⟩
    rw [map_mul,map_mul,aeval_X]
    exact (mul_le_of_le_one_right zero_le (hx i)).trans (hs Γ ν h x hx)
def negligible (B : Set (MvPolynomial ι K)) : Ideal (MvPolynomial ι K) := {
  carrier := {p | ∃ s : Finset K, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : Valuation K Γ),
    Bounded ν s → ∀ x : ι → K, (∀ i, ν (x i) ≤ 1) →
    (∀ b ∈ B, ν (aeval x b) < 1) → ν (aeval x p) < 1}
  zero_mem' := ⟨∅,fun _ _ _ _ _ _ => by simp⟩
  , add_mem' := by
    rintro p q ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨s∪t,fun Γ _ ν h x hx hb => ?_⟩
    rw [map_add]
    exact ν.map_add_lt (hs Γ ν (fun z hz => h z (mem_union_left _ hz)) x hx hb)
      (ht Γ ν (fun z hz => h z (mem_union_right _ hz)) x hx hb)
  smul_mem' := by
    rintro p q ⟨t,ht⟩
    obtain ⟨s,hs⟩ := mv_bounded p
    refine ⟨s∪t,fun Γ _ ν h x hx hb => ?_⟩
    rw [smul_eq_mul,map_mul,map_mul]
    exact (mul_le_of_le_one_left zero_le (hs Γ ν (fun z hz => h z (mem_union_left _ hz)) x hx)).trans_lt
      (ht Γ ν (fun z hz => h z (mem_union_right _ hz)) x hx hb)
}
theorem specialize [IsAlgClosed K] [Finite ι] (B : Set (MvPolynomial ι K))
    (hn : ∀ x : ι → K, (∀ b ∈ B, aeval x b = 0) → False) :
    ∃ s : Finset K, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : Valuation K Γ),
      Bounded ν s → ∀ x : ι → K, (∀ i, ν (x i) ≤ 1) →
        (∀ b ∈ B, ν (aeval x b) < 1) → False := by
  have hi : negligible B = ⊤ := by
    by_contra hh
    obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal _ hh
    obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hI
    apply hn x
    intro b hb
    rw [← mem_vanishingIdeal_singleton_iff,hx.symm]
    exact hle ⟨∅,fun _ _ _ _ _ _ h => h b hb⟩
  obtain ⟨s,hs⟩ := (show (1:MvPolynomial ι K) ∈ negligible B by rw [hi];trivial)
  refine ⟨s,fun Γ _ ν h x hx hb => ?_⟩
  have := hs Γ ν h x hx hb
  simp at this
end GLPrime.Special
end
end
-- NoRoot.Equation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Special
variable {R S : Type*} [CommRing R] [CommRing S] {p q x : R} {f : ℕ → R} {n : ℕ}
def root (n : ℕ) (f : ℕ → R) (x : R) := x^n = ∑ i ∈ range n, f i * x^i
def relation (n : ℕ) (f : ℕ → R) (p q : R) :=
  p^n = ∑ i ∈ range n, f i * p^i * q^(n-i)
lemma root.map (h : root n f x) (g : R →+* S) : root n (fun i => g (f i)) (g x) := by
  unfold root at *
  simpa only [map_pow,map_sum,map_mul] using congrArg g h
lemma common (f : ℕ → R) (n : ℕ) (d p q : R) :
    (∑ i ∈ range n, f i * (d*p)^i * (d*q)^(n-i)) =
      d^n * ∑ i ∈ range n, f i * p^i * q^(n-i) := by
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by
    have he : d^i * d^(n-i) = d^n := by rw [← pow_add,Nat.add_sub_of_le (mem_range.mp hi).le]
    rw [mul_pow,mul_pow,← he]
    ring
lemma root.clear (hx : root n f x) (d : R) : relation n f (d*x) d := by
  have hh := common f n d x 1
  simp only [mul_one,one_pow] at hh
  rw [relation,hh,mul_pow,hx]
lemma relation.cancel [IsDomain R] {d : R} (h : relation n f (d*p) (d*q)) (hd : d ≠ 0) :
    relation n f p q := by
  rw [relation,mul_pow,common] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hd) h
lemma relation.unit (h : relation n f p q) (hp : IsCoprime p q) : IsUnit q := by
  apply (hp.pow_left (m:=n)).symm.isUnit_of_dvd
  rw [show p^n = _ from h]
  exact dvd_sum fun i hi => dvd_mul_of_dvd_right
    (dvd_pow_self q (Nat.sub_pos_of_lt (mem_range.mp hi)).ne') _
lemma relation.to_root [IsDomain R] (h : relation n f (q*x) q) (hq : q ≠ 0) :
    root n f x := by
  have hh := common f n q x 1
  simp only [mul_one,one_pow] at hh
  rw [relation,mul_pow,hh] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hq) h
end GLPrime.Special
end
end
-- NoRoot.Degree
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Special
open Polynomial
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}
  {n r m D : ℕ} {ι : Type*}
variable {f : ℕ → K[X]} {p q x : K[X]}
lemma relation.integral (h : relation n f p q) (hq : q ≠ 0) : ∃ x : K[X], root n f x := by
  let d := EuclideanDomain.gcd p q
  obtain ⟨a,ha⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨b,hb⟩ := EuclideanDomain.gcd_dvd_right p q
  change p = d * a at ha
  change q = d * b at hb
  have hd : d ≠ 0 := by intro hz;rw [hz,zero_mul] at hb;exact hq hb
  have hc : IsCoprime a b := by
    refine ⟨EuclideanDomain.gcdA p q,EuclideanDomain.gcdB p q,mul_left_cancel₀ hd ?_⟩
    rw [mul_one,mul_add,mul_comm _ a,mul_comm _ b,← mul_assoc,← mul_assoc,← ha,← hb]
    exact (EuclideanDomain.gcd_eq_gcd_ab p q).symm
  rw [ha,hb] at h
  have hm := h.cancel hd
  have hu := hm.unit hc
  obtain ⟨y,hy⟩ := (hu.dvd : b ∣ a)
  rw [hy] at hm
  exact ⟨y,hm.to_root hu.ne_zero⟩
lemma root.degree (h : root n f x) (hn : 0 < n) (hf : ∀ i < n, (f i).natDegree ≤ D) :
    x.natDegree ≤ D := by
  by_contra! hx
  have hd : 0 < n*x.natDegree := Nat.mul_pos hn ((Nat.zero_le D).trans_lt hx)
  have hb : (x^n).natDegree ≤ n*x.natDegree-1 := by
    rw [h]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply natDegree_mul_le.trans
    rw [natDegree_pow]
    have he := Nat.mul_le_mul_right x.natDegree (mem_range.mp hi)
    change (i+1)*x.natDegree ≤ _ at he
    rw [Nat.succ_mul] at he
    have ht := hf i (mem_range.mp hi)
    omega
  rw [natDegree_pow] at hb
  omega
end GLPrime.Special
end
end
-- NoRoot.Universal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Special
open Polynomial
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}
  {n r m D : ℕ} {ι : Type*}
def candidate {R : Type*} [CommRing R] {D : ℕ} (x : Fin D → R) : R[X] :=
  ∑ i : Fin D, C (x i) * X^i.val
lemma candidate_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin D → R) :
    (candidate x).map φ = candidate (fun i => φ (x i)) := by
  simp only [candidate,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X]
lemma candidate_coeff (p : K[X]) (hp : p.natDegree < D) :
    candidate (fun i : Fin D => p.coeff i.val) = p := by
  unfold candidate
  rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X^i)]
  exact (as_sum_range_C_mul_X_pow' p hp).symm
def residual {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R[X]) (p : R[X]) :=
  p^n - ∑ i ∈ range n, f i * p^i
lemma residual_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (f : ℕ → R[X]) (p : R[X]) :
    (residual n f p).map φ = residual n (fun i => (f i).map φ) (p.map φ) := by
  simp only [residual,Polynomial.map_sub,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow]
def generic (n D : ℕ) (f : ℕ → K[X]) : Polynomial (MvPolynomial (Fin D) K) :=
  residual n (fun i => (f i).map MvPolynomial.C) (candidate MvPolynomial.X)
lemma generic_eval (n D : ℕ) (f : ℕ → K[X]) (x : Fin D → K) (i : ℕ) :
    MvPolynomial.aeval x ((generic n D f).coeff i) =
      (residual n f (candidate x)).coeff i := by
  let g := (MvPolynomial.aeval x : MvPolynomial (Fin D) K →ₐ[K] K).toRingHom
  have he : g.comp MvPolynomial.C = RingHom.id _ := by ext;simp [g]
  have hf : (fun i : Fin D => g (MvPolynomial.X i)) = x := funext fun i => MvPolynomial.aeval_X x i
  change g _ = _
  rw [← Polynomial.coeff_map,generic,residual_map,candidate_map,hf]
  simp only [Polynomial.map_map,he,Polynomial.map_id]
theorem polynomial_separation [IsAlgClosed K] (D : ℕ) (f : ℕ → K[X])
    (h : ∀ p : K[X], ¬ root n f p) :
    ∃ s : Finset K, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : Valuation K Γ),
      Bounded ν s → ∀ x : Fin D → K, (∀ i, ν (x i) ≤ 1) →
        (∀ i, ν ((residual n f (candidate x)).coeff i) < 1) → False := by
  let B := Set.range ((generic n D f).coeff)
  have hn (x : Fin D → K) (hx : ∀ p ∈ B, MvPolynomial.aeval x p = 0) : False := by
    apply h (candidate x)
    apply sub_eq_zero.mp
    change residual n f (candidate x) = 0
    ext i
    rw [coeff_zero,← generic_eval]
    exact hx _ (Set.mem_range_self _)
  obtain ⟨s,hs⟩ := specialize B hn
  refine ⟨s,fun Γ _ ν hb x hx hi => hs Γ ν hb x hx ?_⟩
  rintro _ ⟨i,rfl⟩
  rw [generic_eval]
  exact hi i
end GLPrime.Special
end
end
-- NoRoot.Residue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Special
open Polynomial
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}
  {n r m D : ℕ} {ι : Type*}
abbrev O (ν : Valuation K Γ) := ν.valuationSubring
abbrev k (ν : Valuation K Γ) := IsLocalRing.ResidueField (O ν)
abbrev includeO (ν : Valuation K Γ) : O ν →+* K := (O ν).toSubring.subtype
abbrev reduceO (ν : Valuation K Γ) : O ν →+* k ν := IsLocalRing.residue (O ν)
def integral (ν : Valuation K Γ) (p : K[X]) := ∀ i, ν (p.coeff i) ≤ 1
def vanishes (ν : Valuation K Γ) (p : K[X]) := ∀ i, ν (p.coeff i) < 1
lemma includeO_inj (ν : Valuation K Γ) : Function.Injective (includeO ν) :=
  Subtype.val_injective
lemma lift_integral {p : K[X]} (hp : integral ν p) :
    ∃ P : Polynomial (O ν), P.map (includeO ν) = p := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  exact fun i => ⟨⟨_,hp i⟩,rfl⟩
lemma vanishes_iff (ν : Valuation K Γ) (p : Polynomial (O ν)) :
    vanishes ν (p.map (includeO ν)) ↔ p.map (reduceO ν) = 0 := by
  rw [vanishes,Polynomial.ext_iff]
  apply forall_congr'
  intro i
  rw [coeff_map,coeff_map,coeff_zero]
  exact ((IsLocalRing.residue_eq_zero_iff (p.coeff i)).trans (Valuation.mem_maximalIdeal_iff K ν)).symm
lemma bound_list (p : K[X]) : ∃ s : Finset K,
    ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : Valuation K Γ), Bounded ν s → integral ν p := by
  refine ⟨p.support.image p.coeff,fun Γ _ ν h i => ?_⟩
  by_cases hi : p.coeff i = 0
  · simp [hi]
  exact h _ (mem_image_of_mem _ (mem_support_iff.mpr hi))
lemma lift_residual (ν : Valuation K Γ) (f : ℕ → Polynomial (O ν))
    (y : Polynomial (k ν)) (hr : root n (fun i => (f i).map (reduceO ν)) y)
    (hy : y.natDegree < D) :
    ∃ x : Fin D → K, (∀ i, ν (x i) ≤ 1) ∧
      vanishes ν (residual n (fun i => (f i).map (includeO ν)) (candidate x)) := by
  choose z hz using (fun i : Fin D => IsLocalRing.residue_surjective (R:=O ν) (y.coeff i.val))
  have he : (candidate z).map (reduceO ν) = y := by
    rw [candidate_map]
    exact (congrArg candidate (show (fun i => reduceO ν (z i)) = fun i => y.coeff i.val
      from funext hz)).trans (candidate_coeff y hy)
  refine ⟨fun i => includeO ν (z i),fun i => (z i).property,?_⟩
  rw [← candidate_map,← residual_map,vanishes_iff,residual_map,he]
  exact sub_eq_zero.mpr hr
end GLPrime.Special
end
end
-- NoRoot.Rational
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Special
open Polynomial
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}
  {n r m D : ℕ} {ι : Type*}
def difference {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) (p q : R) :=
  p^n - ∑ i ∈ range n, f i * p^i * q^(n-i)
lemma difference_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (f : ℕ → R[X]) (p q : R[X]) :
    (difference n f p q).map φ =
      difference n (fun i => (f i).map φ) (p.map φ) (q.map φ) := by
  simp only [difference,Polynomial.map_sub,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow]
lemma lift_rational {f : ℕ → K[X]} {p q : K[X]} (hn : 0 < n)
    (hd : ∀ i < n, (f i).natDegree ≤ D) (hf : ∀ i, integral ν (f i))
    (hp : integral ν p) (hq : integral ν q) (hu : ¬vanishes ν q)
    (he : vanishes ν (difference n f p q)) :
    ∃ x : Fin (D+1) → K, (∀ i, ν (x i) ≤ 1) ∧ vanishes ν (residual n f (candidate x)) := by
  choose F hF using (fun i => lift_integral (hf i))
  obtain ⟨P,hP⟩ := lift_integral hp
  obtain ⟨Q,hQ⟩ := lift_integral hq
  have hE : (fun i => (F i).map (includeO ν)) = f := funext hF
  rw [← hQ,vanishes_iff] at hu
  rw [← hE,← hP,← hQ,← difference_map,vanishes_iff,difference_map] at he
  have hr : relation n (fun i => (F i).map (reduceO ν))
      (P.map (reduceO ν)) (Q.map (reduceO ν)) := sub_eq_zero.mp he
  obtain ⟨y,hy⟩ := hr.integral hu
  have hD : y.natDegree ≤ D := by
    apply hy.degree hn
    intro i hi
    refine natDegree_map_le.trans ?_
    have ht := hd i hi
    rwa [← hF i,natDegree_map_eq_of_injective (includeO_inj ν)] at ht
  rw [← hE]
  exact lift_residual ν F y hy (Nat.lt_succ_of_le hD)
theorem rational_separation [IsAlgClosed K] (hn : 0 < n) (f : ℕ → K[X])
    (h : ∀ p : K[X], ¬ root n f p) :
    ∃ s : Finset K, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : Valuation K Γ),
      Bounded ν s → (∀ i, integral ν (f i)) → ∀ p q : K[X],
      integral ν p → integral ν q → ¬vanishes ν q →
      ¬vanishes ν (difference n f p q) := by
  let D := (range n).sup (fun i => (f i).natDegree)
  have hd : ∀ i < n, (f i).natDegree ≤ D := fun _ hi => Finset.le_sup (f:=fun j => (f j).natDegree) (mem_range.mpr hi)
  obtain ⟨s,hs⟩ := polynomial_separation (D+1) f h
  refine ⟨s,fun Γ _ ν hb hf p q hp hq hu he => ?_⟩
  obtain ⟨x,hx,hy⟩ := lift_rational hn hd hf hp hq hu he
  exact hs Γ ν hb x hx hy
end GLPrime.Special
end
end
-- Inertia.Moduli
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
open Polynomial
def atJ : ℂ[X] →+* E := (aeval (liftR j)).toRingHom
lemma atJ_def (p : ℂ[X]) : atJ p = liftR (aeval j p) := by
  change aeval (liftR j) p = _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial i x =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,map_mul,aeval_C,
      map_pow,aeval_X,map_mul,map_pow,IsScalarTower.algebraMap_apply ℂ R E]
lemma atJ_full (p : ℂ[X]) : atJ p ∈ full := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add];exact full.add_mem hp hq
  | monomial i x =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    exact full.mul_mem (by change aeval (liftR j) _ ∈ _;rw [aeval_C];exact full_c _)
      (full.pow_mem (by change aeval (liftR j) _ ∈ _;rw [aeval_X];exact full_j) _)
lemma full_ratio (ha : a ∈ full) :
    ∃ p q : ℂ[X], atJ q ≠ 0 ∧ a * atJ q = atJ p := by
  obtain ⟨u,v,hv,hs,h⟩ := fraction a
  obtain ⟨q,hq⟩ := hs.expression
  have hu : Stable u := fun A => (move_iff h hv hs).mp (full_iff.mp ha A)
  obtain ⟨p,hp⟩ := hu.expression
  exact ⟨p,q,by rw [atJ_def,hq];exact lift_ne hv,by rw [atJ_def,atJ_def,hq,hp,h]⟩
structure Model (u : R) (n : ℕ) (P : ℕ → ℂ[X]) : Prop where
  pos : 0 < n
  finite : ∀ i, n ≤ i → P i = 0
  iff_root : ∀ a, Special.root n (fun i => atJ (P i)) a ↔ ∃ v ∈ deck u, liftR v = a
lemma Model.no_root {P : ℕ → ℂ[X]} (h : Model u n P) (hu : ¬ Stable u) :
    ∀ p : ℂ[X], ¬Special.root n P p := by
  intro p hp
  obtain ⟨v,hv,he⟩ := (h.iff_root _).mp (hp.map atJ)
  obtain ⟨A,rfl⟩ := mem_deck.mp hv
  have ht := congrArg (act A⁻¹) he
  rw [full_iff.mp (atJ_full _) _,← act_lift] at ht
  change (act A⁻¹ * act A) (liftR u) = atJ p at ht
  rw [← map_mul,inv_mul_cancel,map_one] at ht
  have hs : liftR u ∈ full := by rw [show liftR u = atJ p from ht];exact atJ_full _
  exact hu fun B => liftR_inj (by rw [← act_lift,full_iff.mp hs])
end GLPrime.ModularField
end
end
-- Inertia.Gauss
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
open Polynomial
open Special (integral vanishes Bounded difference)
variable {P : ℕ → ℂ[X]} {p q : ℂ[X]}
def onC (ν : Valuation E Γ) : Valuation ℂ Γ := ν.comap (algebraMap ℂ E)
structure Gauss (ν : Valuation E Γ) : Prop where
  j_le : ν (liftR j) ≤ 1
  dominates : ∀ (p : ℂ[X]) i, onC ν (p.coeff i) ≤ ν (atJ p)
namespace Gauss
lemma upper (h : Gauss ν) {g : Γ} (hp : ∀ i, onC ν (p.coeff i) ≤ g) :
    ν (atJ p) ≤ g := by
  change ν (aeval (liftR j) p) ≤ g
  rw [aeval_eq_sum_range]
  exact ν.map_sum_le fun i _ => by
    rw [Algebra.smul_def,map_mul,map_pow]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le h.j_le)).trans (hp i)
lemma upper_strict (h : Gauss ν) (hp : vanishes (onC ν) p) : ν (atJ p) < 1 := by
  change ν (aeval (liftR j) p) < 1
  rw [aeval_eq_sum_range]
  exact ν.map_sum_lt one_ne_zero fun i _ => by
    rw [Algebra.smul_def,map_mul,map_pow]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le h.j_le)).trans_lt (hp i)
lemma integral_iff (h : Gauss ν) : integral (onC ν) p ↔ ν (atJ p) ≤ 1 :=
  ⟨fun hp => h.upper hp,fun hp i => (h.dominates p i).trans hp⟩
lemma vanishes_iff (h : Gauss ν) : vanishes (onC ν) p ↔ ν (atJ p) < 1 :=
  ⟨h.upper_strict,fun hp i => (h.dominates p i).trans_lt hp⟩
lemma occurs (h : Gauss ν) (hp : atJ p ≠ 0) : ∃ z : ℂ, onC ν z = ν (atJ p) := by
  have hn : p ≠ 0 := fun hz => hp (by rw [hz,map_zero])
  obtain ⟨i,_,hi⟩ := p.support.exists_max_image (fun t => onC ν (p.coeff t))
    (support_nonempty.mpr hn)
  refine ⟨_,le_antisymm (h.dominates p i) (h.upper ?_)⟩
  intro t
  by_cases ht : p.coeff t = 0
  · rw [ht,map_zero];exact zero_le
  exact hi t (mem_support_iff.mpr ht)
end Gauss
end GLPrime.ModularField
end
end
-- Inertia.Primitive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
open Polynomial
open Special (integral vanishes Bounded difference)
variable {P : ℕ → ℂ[X]} {p q : ℂ[X]}
lemma Gauss.normalize (h : Gauss ν) (hb : b ∈ full) (hu : ν b ≤ 1) :
    ∃ p q : ℂ[X], integral (onC ν) p ∧ integral (onC ν) q ∧
      ¬vanishes (onC ν) q ∧ atJ p = atJ q * b := by
  obtain ⟨p,q,hq,he⟩ := full_ratio hb
  obtain ⟨z,hz⟩ := h.occurs hq
  have hx : ν (atJ (C z⁻¹ * q)) = 1 := by
    rw [map_mul,map_mul]
    have hm : atJ (C z⁻¹) = (algebraMap ℂ E z)⁻¹ := by
      change aeval (liftR j) _ = _
      rw [aeval_C,map_inv₀]
    rw [hm,map_inv₀,show ν (algebraMap ℂ E z) = _ from hz,inv_mul_cancel₀ (by simpa using hq)]
  have hy : atJ (C z⁻¹ * p) = atJ (C z⁻¹ * q) * b := by
    rw [map_mul,map_mul,← he];ring
  exact ⟨_,_,h.integral_iff.mpr (by rw [hy,map_mul,hx,one_mul];exact hu),
    h.integral_iff.mpr hx.le,fun hv => hx.not_lt (h.vanishes_iff.mp hv),hy⟩
lemma root_bound {f : ℕ → E} (h : Special.root n f a) (hf : ∀ i, ν (f i) ≤ 1) :
    ν a ≤ 1 := by
  by_contra! hn
  have hh : ν (a^n) < ν a ^ n := by
    rw [h]
    apply ν.map_sum_lt (pow_ne_zero _ (zero_lt_one.trans hn).ne')
    intro i hi
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left zero_le (hf i)).trans_lt
      (pow_lt_pow_right₀ hn (mem_range.mp hi))
  rw [map_pow] at hh
  exact lt_irrefl _ hh
lemma Gauss.congruence (h : Gauss ν) (hr : Special.root n (fun i => atJ (P i)) a)
    (hf : ∀ i, integral (onC ν) (P i)) (hq : integral (onC ν) q)
    (ha : Reads ν a b) (hp : atJ p = atJ q * b) :
    vanishes (onC ν) (difference n P p q) := by
  have ht : Reads ν (atJ p) (atJ q * a) := hp.symm ▸
    (Reads.refl (h.integral_iff.mp hq)).mul ha.symm
  have hs := Reads.sum (range n) (fun i _ =>
    ((Reads.refl (h.integral_iff.mp (hf i))).mul (ht.pow i)).mul
      ((Reads.refl (h.integral_iff.mp hq)).pow (n-i)))
  have he := hr.clear (atJ q)
  rw [Special.relation] at he
  rw [← he] at hs
  have hu := ((ht.pow n).trans hs.symm).sub
  rw [h.vanishes_iff,difference,map_sub,map_pow,map_sum]
  simp only [map_mul,map_pow]
  exact hu
end GLPrime.ModularField
end
end
-- Inertia.Equation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
open Polynomial
lemma equation_eval (u : R) (a : E) : (equation u).eval₂ liftR a = 0 ↔
    ∃ v ∈ deck u, liftR v = a := by
  simp only [equation,← eval_map,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,eval_prod,eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff,sub_eq_zero]
  exact exists_congr fun v => and_congr_right (fun _ => eq_comm)
lemma model (u : R) : ∃ n : ℕ, ∃ P : ℕ → ℂ[X], Model u n P := by
  let F := equation u
  let n := F.natDegree
  have hm : F.Monic := monic_prod_X_sub_C id _
  have hp : 0 < n := by
    change 0 < (equation u).natDegree
    rw [equation,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,sum_const,nsmul_eq_mul,mul_one]
    exact card_pos.mpr ⟨_,in_deck u⟩
  have hv (i : ℕ) : Stable (-F.coeff i) := fun A => by rw [map_neg,stable_coeff u i A]
  choose Q hQ using fun i => (hv i).expression
  let P := fun i => if i < n then Q i else 0
  refine ⟨n,P,hp,fun i hi => ite_eq_right (not_lt.mpr hi),fun a => ?_⟩
  rw [← equation_eval]
  have he (i : ℕ) (hi : i ∈ range n) : atJ (P i) = -liftR (F.coeff i) := by
    simp only [P,mem_range.mp hi,ite_true,atJ_def,hQ,map_neg]
  have hs : ∑ i ∈ range n, atJ (P i) * a^i = -∑ i ∈ range n, liftR (F.coeff i) * a^i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by rw [he i hi,neg_mul]
  rw [Special.root,hs]
  change a^n = _ ↔ F.eval₂ liftR a = 0
  rw [eval₂_eq_sum_range,sum_range_succ,hm.coeff_natDegree,map_one,one_mul]
  exact ⟨fun h => by change _ + a^n = 0;rw [h,add_neg_cancel],fun h => eq_neg_of_add_eq_zero_right h⟩
end GLPrime.ModularField
end
end
-- Inertia.Good
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
open Polynomial
open Special (integral vanishes Bounded difference)
variable {P : ℕ → ℂ[X]} {p q : ℂ[X]}
lemma Model.bound (h : Model u n P) :
    ∃ s : Finset ℂ, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : Valuation E Γ),
      Special.Bounded (onC ν) s → ∀ i, integral (onC ν) (P i) := by
  choose t ht using fun i => Special.bound_list (P i)
  refine ⟨(range n).biUnion t,fun Γ _ ν hb i => ?_⟩
  by_cases hi : i < n
  · exact ht i Γ (onC ν) fun z hz => hb z (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hz⟩)
  rw [h.finite i (le_of_not_gt hi)]
  intro j
  simp
lemma Model.rational (h : Model u n P) :
    ∃ s : Finset ℂ, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : Valuation E Γ),
      Gauss ν → Special.Bounded (onC ν) s → (∀ i, integral (onC ν) (P i)) →
        ∀ b ∈ full, Reads ν (liftR u) b → Stable u := by
  by_cases hu : Stable u
  · exact ⟨∅,fun _ _ _ _ _ _ _ _ _ => hu⟩
  obtain ⟨s,hs⟩ := Special.rational_separation h.pos P (h.no_root hu)
  refine ⟨s,fun Γ _ ν hg hb hf b he ht => ?_⟩
  obtain ⟨p,q,hp,hq,hv,hy⟩ := hg.normalize he ht.right
  have hr := (h.iff_root _).mpr ⟨u,in_deck u,rfl⟩
  exact (hs Γ _ hb hf p q hp hq hv (hg.congruence hr hf hq ht hy)).elim
lemma good_orbit (u : R) :
    ∃ s : Finset ℂ, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : Valuation E Γ),
      Gauss ν → Special.Bounded (onC ν) s → (∀ A, ν (act A (liftR u)) ≤ 1) ∧
        ∀ b ∈ full, Reads ν (liftR u) b → Stable u := by
  obtain ⟨n,P,h⟩ := model u
  obtain ⟨s,hs⟩ := h.bound
  obtain ⟨t,ht⟩ := h.rational
  refine ⟨s∪t,fun Γ _ ν hg hb => ?_⟩
  have hf := hs Γ ν (fun z hz => hb z (mem_union_left _ hz))
  refine ⟨fun A => ?_,ht Γ ν hg (fun z hz => hb z (mem_union_right _ hz)) hf⟩
  rw [act_lift]
  exact root_bound ((h.iff_root _).mpr ⟨move A u,mem_deck.mpr ⟨A,rfl⟩,rfl⟩) fun i =>
    hg.integral_iff.mp (hf i)
theorem good_test (w : Finset R) :
    ∃ s : Finset ℂ, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : Valuation E Γ),
      Gauss ν → Special.Bounded (onC ν) s → Test ν w := by
  choose t ht using good_orbit
  exact ⟨w.biUnion t,fun Γ _ ν hg hb u hu => ht u Γ ν hg (fun z hz =>
    hb z (mem_biUnion.mpr ⟨u,hu,hz⟩))⟩
end GLPrime.ModularField
end
end
-- Inertia.Main
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
lemma smallNat_test (n : ℕ) :
    ∃ s : Finset ℂ, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : Valuation E Γ),
      Special.Bounded (onC ν) s → SmallNat ν n := by
  let t := (range (n+1)).image (fun i : ℕ => (i:ℂ))
  refine ⟨t ∪ t.image Inv.inv,fun Γ _ ν h m hm hn => ?_⟩
  have hx : (m:ℂ) ∈ t := mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hn))
  have ha : onC ν m ≤ 1 := h _ (mem_union_left _ hx)
  have hb : onC ν (m:ℂ)⁻¹ ≤ 1 := h _ (mem_union_right _ (mem_image_of_mem _ hx))
  have hh : onC ν m = 1 := le_antisymm ha (by
    have he := mul_le_of_le_one_right (a:=onC ν m) zero_le hb
    rwa [← map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),map_one] at he)
  change ν (algebraMap ℂ E (m:ℂ)) = 1 at hh
  rwa [map_natCast] at hh
theorem uniform_detection (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] (hc : N.Coprime ℓ) :
    ∃ s : Finset ℂ, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : Valuation E Γ),
      SmallValue ν → Gauss ν → Special.Bounded (onC ν) s →
      ∀ r : ℕ, 0 < r → ∀ m : ℕ, Detect ν (Gamma1 (N*ℓ^r)) (ℓ^m) := by
  obtain ⟨n,w,hw⟩ := tower_test N ℓ hc
  obtain ⟨s,hs⟩ := good_test w
  obtain ⟨t,ht⟩ := smallNat_test (max n ℓ)
  refine ⟨s∪t,fun Γ _ ν hv hg h => ?_⟩
  have hn := ht Γ ν (fun z hz => h z (mem_union_right _ hz))
  exact hw Γ ν hv (fun i hi hi' => hn i hi (hi'.trans (le_max_left _ _)))
    (hs Γ ν hg (fun z hz => h z (mem_union_left _ hz)))
    (hn ℓ (Nat.pos_of_ne_zero (NeZero.ne _)) (le_max_right _ _))
end GLPrime.ModularField
end
end
-- GaussPlace.Reduce
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V : ValuationSubring ℂ} {F G : PowerSeries V} {X Y Z : PField}
open IsLocalRing
abbrev ResidueQ (V : ValuationSubring ℂ) := FractionRing (PowerSeries (ResidueField V))
def iq (V : ValuationSubring ℂ) : PowerSeries V →+* PField :=
  (inc (PowerSeries ℂ)).comp (PowerSeries.map V.toSubring.subtype)
def rq (V : ValuationSubring ℂ) : PowerSeries V →+* ResidueQ V :=
  (inc _).comp (PowerSeries.map (residue V))
lemma iq_inj (V : ValuationSubring ℂ) : Function.Injective (iq V) := by
  exact (inc_inj (PowerSeries ℂ)).comp (PowerSeries.map_injective V.toSubring.subtype Subtype.val_injective)
lemma iq_ne (h : rq V F ≠ 0) : iq V F ≠ 0 := by
  intro hx
  exact h (by rw [(iq_inj V) (hx.trans (map_zero _).symm),map_zero])
def Reduces (V : ValuationSubring ℂ) (X : PField) (Y : ResidueQ V) :=
  ∃ F G : PowerSeries V, rq V G ≠ 0 ∧ iq V F / iq V G = X ∧ rq V F / rq V G = Y
variable {X' Y' Z' : ResidueQ V}
namespace Reduces
lemma unique (h : Reduces V X X') (g : Reduces V X Y') : X' = Y' := by
  obtain ⟨F,G,hG,rfl,rfl⟩ := h
  obtain ⟨P,Q,hQ,he,rfl⟩ := g
  rw [div_eq_div_iff (iq_ne hQ) (iq_ne hG),← map_mul,← map_mul] at he
  rw [div_eq_div_iff hG hQ,← map_mul,← map_mul,(iq_inj V he)]
lemma series (F : PowerSeries V) : Reduces V (iq V F) (rq V F) :=
  ⟨F,1,by simp,by simp,by simp⟩
lemma zero : Reduces V 0 0 := by simpa using (series (0:PowerSeries V))
lemma one : Reduces V 1 1 := by simpa using (series (1:PowerSeries V))
lemma add (h : Reduces V X X') (g : Reduces V Y Y') : Reduces V (X+Y) (X'+Y') := by
  obtain ⟨F,G,hG,rfl,rfl⟩ := h
  obtain ⟨P,Q,hQ,rfl,rfl⟩ := g
  refine ⟨F*Q+G*P,G*Q,by rw [map_mul];exact mul_ne_zero hG hQ,?_,?_⟩
  · simp only [map_add,map_mul,div_add_div _ _ (iq_ne hG) (iq_ne hQ)]
  · simp only [map_add,map_mul,div_add_div _ _ hG hQ]
lemma mul (h : Reduces V X X') (g : Reduces V Y Y') : Reduces V (X*Y) (X'*Y') := by
  obtain ⟨F,G,hG,rfl,rfl⟩ := h
  obtain ⟨P,Q,hQ,rfl,rfl⟩ := g
  exact ⟨F*P,G*Q,by rw [map_mul];exact mul_ne_zero hG hQ,
    by rw [map_mul,map_mul,div_mul_div_comm],by rw [map_mul,map_mul,div_mul_div_comm]⟩
lemma neg (h : Reduces V X X') : Reduces V (-X) (-X') := by
  obtain ⟨F,G,hG,rfl,rfl⟩ := h
  exact ⟨-F,G,hG,by rw [map_neg];exact neg_div _ _,by rw [map_neg];exact neg_div _ _⟩
lemma inv (h : Reduces V X X') (hn : X' ≠ 0) : Reduces V X⁻¹ X'⁻¹ := by
  obtain ⟨F,G,hG,rfl,rfl⟩ := h
  exact ⟨G,F,(div_ne_zero_iff.mp hn).1,by rw [inv_div],by rw [inv_div]⟩
lemma div (h : Reduces V X X') (g : Reduces V Y Y') (hn : Y' ≠ 0) :
    Reduces V (X/Y) (X'/Y') := by
  rw [div_eq_mul_inv,div_eq_mul_inv];exact h.mul (g.inv hn)
end Reduces
end GLPrime.ModularField
end
end
-- GaussPlace.Image
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V : ValuationSubring ℂ} {F G : PowerSeries V} {X Y Z : PField}
open IsLocalRing
variable {X' Y' Z' : ResidueQ V}
variable [NeZero N] {h g' : H} {s t : Mer}
def Image (V : ValuationSubring ℂ) (N : ℕ) [NeZero N] (a : E) (X' : ResidueQ V) :=
  ∃ X : PField, Chart N (ambient a) X ∧ Reduces V X X'
namespace Image
lemma unique (h : Image V N a X') (g : Image V N a Y') : X' = Y' := by
  obtain ⟨X,hX,hx⟩ := h
  obtain ⟨Y,hY,hy⟩ := g
  rw [((hX.cancel hY).mp rfl)] at hx
  exact hx.unique hy
lemma zero : Image V N 0 0 :=
  ⟨_,by rw [map_zero];exact Chart.zero,Reduces.zero⟩
lemma one : Image V N 1 1 :=
  ⟨_,by rw [map_one];exact Chart.one,Reduces.one⟩
lemma add (h : Image V N a X') (g : Image V N b Y') : Image V N (a+b) (X'+Y') := by
  obtain ⟨X,hX,hx⟩ := h
  obtain ⟨Y,hY,hy⟩ := g
  exact ⟨_,by rw [map_add];exact hX.add hY,hx.add hy⟩
lemma mul (h : Image V N a X') (g : Image V N b Y') : Image V N (a*b) (X'*Y') := by
  obtain ⟨X,hX,hx⟩ := h
  obtain ⟨Y,hY,hy⟩ := g
  exact ⟨_,by rw [map_mul];exact hX.mul hY,hx.mul hy⟩
lemma neg (h : Image V N a X') : Image V N (-a) (-X') := by
  obtain ⟨X,hX,hx⟩ := h
  exact ⟨_,by rw [map_neg];exact hX.neg,hx.neg⟩
lemma sub (h : Image V N a X') (g : Image V N b Y') : Image V N (a-b) (X'-Y') := by
  rw [sub_eq_add_neg,sub_eq_add_neg];exact h.add g.neg
lemma inv (h : Image V N a X') (hn : X' ≠ 0) : Image V N a⁻¹ X'⁻¹ := by
  obtain ⟨X,hX,hx⟩ := h
  exact ⟨_,by rw [map_inv₀];exact hX.inv,hx.inv hn⟩
lemma pow (h : Image V N a X') (n : ℕ) : Image V N (a^n) (X'^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact one
  | succ m ih => rw [pow_succ,pow_succ];exact ih.mul h
end Image
end GLPrime.ModularField
end
end
-- GaussPlace.Extend
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V : ValuationSubring ℂ} {F G : PowerSeries V} {X Y Z : PField}
open IsLocalRing
variable {X' Y' Z' : ResidueQ V}
variable [NeZero N] {h g' : H} {s t : Mer}
variable {W : ValuationSubring E}
def definedAt (V : ValuationSubring ℂ) (N : ℕ) [NeZero N] : Subring E := {
  carrier := {a | ∃ b, Image V N a b}
  zero_mem' := ⟨_,Image.zero⟩
  one_mem' := ⟨_,Image.one⟩
  , add_mem' := by rintro a b ⟨x,hx⟩ ⟨y,hy⟩;exact ⟨_,hx.add hy⟩
  mul_mem' := by rintro a b ⟨x,hx⟩ ⟨y,hy⟩;exact ⟨_,hx.mul hy⟩
  neg_mem' := by rintro a ⟨x,hx⟩;exact ⟨_,hx.neg⟩
}
def disappears (V : ValuationSubring ℂ) (N : ℕ) [NeZero N] : Ideal (definedAt V N) := {
  carrier := {a | Image V N a.val 0}
  zero_mem' := Image.zero
  , add_mem' := fun {a b} x y => by
    change Image V N (a.val + b.val) 0
    simpa only [add_zero] using Image.add x y
  smul_mem' := by
    intro a b hb
    obtain ⟨x,hx⟩ := a.property
    change Image V N (a.val * b.val) 0
    simpa only [mul_zero] using hx.mul hb
}
structure Above (V : ValuationSubring ℂ) (N : ℕ) [NeZero N] (W : ValuationSubring E) : Prop where
  integral : ∀ {a y}, Image V N a y → W.valuation a ≤ 1
  zero : ∀ {a}, Image V N a 0 → W.valuation a < 1
theorem above_exists (V : ValuationSubring ℂ) (N : ℕ) [NeZero N] :
    ∃ W : ValuationSubring E, Above V N W := by
  have hn : disappears V N ≠ ⊤ := by
    intro he
    have h : Image V N 1 0 := (show 1 ∈ disappears V N by rw [he];trivial)
    exact zero_ne_one (h.unique Image.one)
  obtain ⟨W,hw,hk⟩ := (disappears V N).image_subset_nonunits_valuationSubring hn
  exact ⟨W,fun h => (W.valuation_le_one_iff _).mpr (hw ⟨_,h⟩),
    fun {a} h => W.mem_nonunits_iff.mp (hk ⟨⟨a,0,h⟩,h,rfl⟩)⟩
lemma Above.unit (hw : Above V N W) (h : Image V N a X') (hn : X' ≠ 0) :
    W.valuation a = 1 := by
  have ha : a ≠ 0 := fun he => hn ((he ▸ h : Image V N 0 X').unique Image.zero)
  refine le_antisymm (hw.integral h) ?_
  have hu := mul_le_of_le_one_right (a:=W.valuation a) zero_le (hw.integral (h.inv hn))
  rwa [← map_mul,mul_inv_cancel₀ ha,map_one] at hu
lemma Above.read (hw : Above V N W) (h : Image V N a 1) : Reads W.valuation a 1 :=
  Reads.at_one.mpr (hw.zero (by simpa only [sub_self] using h.sub Image.one))
end GLPrime.ModularField
end
end
-- GaussPlace.Constants
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V : ValuationSubring ℂ} {F G : PowerSeries V} {X Y Z : PField}
open IsLocalRing
variable {X' Y' Z' : ResidueQ V}
variable [NeZero N] {h g' : H} {s t : Mer}
variable {W : ValuationSubring E}
def scalarQ (V : ValuationSubring ℂ) : ResidueField V →+* ResidueQ V :=
  (inc _).comp PowerSeries.C
lemma iq_C (z : V) : iq V (PowerSeries.C z) = constQ z.val := by
  rw [iq,RingHom.comp_apply,PowerSeries.map_C]
  rfl
lemma rq_C (z : V) : rq V (PowerSeries.C z) = scalarQ V (residue V z) := by
  rw [rq,RingHom.comp_apply,PowerSeries.map_C]
  rfl
lemma Image.constant (N : ℕ) [NeZero N] (z : V) :
    Image V N (algebraMap ℂ E z.val) (scalarQ V (residue V z)) := by
  refine ⟨_,constChart N _,?_⟩
  rw [← iq_C,← rq_C]
  exact Reduces.series _
lemma Above.constant (hw : Above V N W) (hz : x ∈ V) : onC W.valuation x ≤ 1 :=
  hw.integral (Image.constant N (⟨x,hz⟩ : V))
lemma Above.small (hw : Above V N W) (hz : x ∈ V.nonunits) : onC W.valuation x < 1 := by
  let z : V := ⟨x,(V.valuation_le_one_iff _).mp (V.mem_nonunits_iff.mp hz).le⟩
  have he : residue V z = 0 := (residue_eq_zero_iff _).mpr (V.coe_mem_nonunits_iff.mp hz)
  have h := Image.constant N z
  rw [he,map_zero] at h
  exact hw.zero h
open Polynomial
lemma Image.poly (hj : Image V N (liftR j) X') (P : Polynomial V) :
    Image V N (atJ (P.map V.toSubring.subtype))
      ((P.map (residue V)).eval₂ (scalarQ V) X') := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [Polynomial.map_add,Polynomial.map_add,map_add,eval₂_add]
    exact hp.add hq
  | monomial n z =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_C,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_X,
      map_mul,map_pow,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
    have hc : atJ (C (V.toSubring.subtype z)) = algebraMap ℂ E z.val := aeval_C _ _
    have hx : atJ Polynomial.X = liftR j := aeval_X _
    rw [hc,hx]
    exact (Image.constant N z).mul (hj.pow _)
end GLPrime.ModularField
end
end
-- GaussPlace.Primitive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V : ValuationSubring ℂ} {F G : PowerSeries V} {X Y Z : PField}
open IsLocalRing
variable {X' Y' Z' : ResidueQ V}
variable [NeZero N] {h g' : H} {s t : Mer}
variable {W : ValuationSubring E}
open Polynomial
lemma primitive_poly (V : ValuationSubring ℂ) {p : ℂ[X]} (hp : p ≠ 0) :
    ∃ z : ℂ, ∃ P : Polynomial V, P.map (residue V) ≠ 0 ∧
      p = C z * P.map V.toSubring.subtype := by
  obtain ⟨i,hi,h⟩ := p.support.exists_max_image (fun i => V.valuation (p.coeff i))
    (support_nonempty.mpr hp)
  let z := p.coeff i
  have hz : z ≠ 0 := mem_support_iff.mp hi
  have hm (n : ℕ) : V.valuation (p.coeff n) ≤ V.valuation z := by
    by_cases hn : p.coeff n = 0
    · rw [hn,map_zero];exact zero_le
    exact h n (mem_support_iff.mpr hn)
  have hg : C z⁻¹ * p ∈ lifts V.toSubring.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_C_mul]
    refine ⟨⟨_,(V.valuation_le_one_iff _).mp ?_⟩,rfl⟩
    change V.valuation (z⁻¹ * p.coeff n) ≤ 1
    rw [map_mul,map_inv₀,inv_mul_le_iff₀ (V.valuation.pos_iff.mpr hz),mul_one]
    exact hm n
  obtain ⟨P,hP⟩ := (mem_lifts _).mp hg
  refine ⟨z,P,?_,by rw [hP,← mul_assoc,← map_mul,mul_inv_cancel₀ hz,map_one,one_mul]⟩
  have he : P.coeff i = 1 := by
    apply Subtype.ext
    change V.toSubring.subtype (P.coeff i) = (1:ℂ)
    rw [← coeff_map,hP,coeff_C_mul]
    exact inv_mul_cancel₀ hz
  intro h₁
  have hh := congrArg (fun Q : Polynomial (ResidueField V) => Q.coeff i) h₁
  change (P.map _).coeff i = (0:Polynomial _).coeff i at hh
  rw [coeff_map,he,map_one,coeff_zero] at hh
  exact one_ne_zero hh
lemma scalarQ_eq (V : ValuationSubring ℂ) :
    scalarQ V = algebraMap (ResidueField V) (ResidueQ V) := by
  rw [IsScalarTower.algebraMap_eq (ResidueField V) (PowerSeries (ResidueField V)) (ResidueQ V)]
  rfl
end GLPrime.ModularField
end
end
-- GaussPlace.Standard
section
namespace GLPrime.BaseGaussPlaceStandard
noncomputable abbrev bernoulliBase (v : ℕ) := bernoulli v
end GLPrime.BaseGaussPlaceStandard
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open ArithmeticFunction (sigma)
variable {D D' : Type} [CommRing D] [CommRing D'] {V : ValuationSubring ℂ}
def basicSeries (D : Type) [CommRing D] (c : ℤ) (k : ℕ) : PowerSeries D :=
  PowerSeries.mk fun i => if i = 0 then 1 else (c:D) * ((sigma k i:ℕ):D)
abbrev weight4 (D : Type) [CommRing D] := basicSeries D 240 3
abbrev weight6 (D : Type) [CommRing D] := basicSeries D (-504) 5
lemma standard_map (φ : D →+* D') (c : ℤ) (k : ℕ) :
    PowerSeries.map φ (basicSeries D c k) = basicSeries D' c k := by
  ext i
  rw [PowerSeries.coeff_map,basicSeries,basicSeries,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
  split <;> simp
lemma standard_four : qExpansion 1 E₄ = weight4 ℂ := by
  ext i
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2,rfl⟩,weight4,basicSeries,PowerSeries.coeff_mk]
  norm_num [show GLPrime.BaseGaussPlaceStandard.bernoulliBase 4 = -1 / 30 by decide +kernel]
lemma standard_six : qExpansion 1 E₆ = weight6 ℂ := by
  ext i
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨3,rfl⟩,weight6,basicSeries,PowerSeries.coeff_mk]
  norm_num [show GLPrime.BaseGaussPlaceStandard.bernoulliBase 6 = 1 / 42 by decide +kernel]
lemma standard_zero (D : Type) [CommRing D] (c : ℤ) (k : ℕ) :
    PowerSeries.constantCoeff (basicSeries D c k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,basicSeries,PowerSeries.coeff_mk]
  simp
lemma standard_one (D : Type) [CommRing D] (c : ℤ) (k : ℕ) :
    PowerSeries.coeff 1 (basicSeries D c k) = (c:D) := by
  simp [basicSeries]
def diffSeries (D : Type) [CommRing D] := weight4 D ^ 3 - weight6 D ^ 2
lemma diff_zero (D : Type) [CommRing D] :
    PowerSeries.constantCoeff (diffSeries D) = 0 := by
  simp [diffSeries,weight4,weight6,standard_zero]
lemma diff_one (D : Type) [CommRing D] : PowerSeries.coeff 1 (diffSeries D) = 1728 := by
  norm_num [diffSeries,weight4,weight6,pow_succ,PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_succ,standard_one,standard_zero]
end GLPrime.ModularField
end
end
-- GaussPlace.Pole
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Polynomial
variable {K : Type} [Field K]
lemma trans_series {F : (PowerSeries K)} (hF : F ≠ 0) (hu : ¬IsUnit F) :
    Transcendental K (inc (PowerSeries K) F) := by
  have ht : Transcendental K F := Transcendental.of_not_isUnit hF hu
  rintro ⟨P,hP,h⟩
  have he : inc (PowerSeries K) (aeval F P) = aeval (inc (PowerSeries K) F) P := by
    clear hP h
    induction P using Polynomial.induction_on' with
    | add P Q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | monomial n c =>
      simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
      rw [IsScalarTower.algebraMap_apply K (PowerSeries K) (FractionRing (PowerSeries K))]
  exact ht ⟨P,hP,inc_inj _ (he.trans (h.trans (map_zero _).symm))⟩
lemma trans_pole {F G : (PowerSeries K)} (hf : PowerSeries.constantCoeff F ≠ 0)
    (hg : PowerSeries.constantCoeff G = 0) (hn : G ≠ 0) :
    Transcendental K (inc (PowerSeries K) F / inc (PowerSeries K) G) := by
  have hu := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf)
  obtain ⟨Y,hy⟩ := (hu.dvd : F ∣ G)
  have hz : Y ≠ 0 := fun h => hn (by rw [hy,h,mul_zero])
  have hh : ¬IsUnit Y := fun h => (by
    rw [hy] at hg
    exact (hu.mul h).map PowerSeries.constantCoeff |>.ne_zero <| hg)
  intro h
  apply trans_series hz hh
  have hi := IsAlgebraic.inv h
  rwa [inv_div,hy,map_mul,mul_div_cancel_left₀ _ (inc_ne hu.ne_zero)] at hi
end GLPrime.ModularField
end
end
-- GaussPlace.Invariant
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open ArithmeticFunction (sigma)
variable {D D' : Type} [CommRing D] [CommRing D'] {V : ValuationSubring ℂ}
open IsLocalRing
variable [NeZero N]
def numeratorJ (D : Type) [CommRing D] (N : ℕ) [NeZero N] :=
  PowerSeries.expand N (NeZero.ne N) (weight4 D) ^ 3 * 1728
def denominatorJ (D : Type) [CommRing D] (N : ℕ) [NeZero N] :=
  PowerSeries.expand N (NeZero.ne N) (diffSeries D)
lemma num_map (φ : D →+* D') (N : ℕ) [NeZero N] :
    PowerSeries.map φ (numeratorJ D N) = numeratorJ D' N := by
  rw [numeratorJ,numeratorJ,map_mul,map_pow,PowerSeries.map_expand,map_ofNat,
    weight4,weight4,standard_map]
lemma den_map (φ : D →+* D') (N : ℕ) [NeZero N] :
    PowerSeries.map φ (denominatorJ D N) = denominatorJ D' N := by
  simp only [denominatorJ,PowerSeries.map_expand,diffSeries,map_sub,map_pow,weight4,weight6,standard_map]
lemma num_constant (D : Type) [CommRing D] (N : ℕ) [NeZero N] :
    PowerSeries.constantCoeff (numeratorJ D N) = 1728 := by
  simp [numeratorJ,PowerSeries.constantCoeff_expand,weight4,standard_zero,map_ofNat]
lemma den_constant (D : Type) [CommRing D] (N : ℕ) [NeZero N] :
    PowerSeries.constantCoeff (denominatorJ D N) = 0 := by
  rw [denominatorJ,PowerSeries.constantCoeff_expand,diff_zero]
lemma den_nonzero (N : ℕ) [NeZero N] (h : (1728:D) ≠ 0) : denominatorJ D N ≠ 0 := by
  intro he
  have hh := congrArg (PowerSeries.coeff (N*1)) he
  rw [denominatorJ,PowerSeries.coeff_expand_mul,diff_one,map_zero] at hh
  exact h hh
lemma jQ_fraction (N : ℕ) [NeZero N] :
    jQ N = inc (PowerSeries ℂ) (numeratorJ ℂ N) / inc (PowerSeries ℂ) (denominatorJ ℂ N) := by
  simp only [jQ,deltaQ,fourQ,sixQ,basicExp,standard_four,standard_six,numeratorJ,
    denominatorJ,diffSeries,map_mul,map_pow,map_sub,map_ofNat,div_div_eq_mul_div]
theorem transcendent_j (N : ℕ) [NeZero N] (h : (1728:ResidueField V) ≠ 0) :
    ∃ S : ResidueQ V, Image V N (liftR j) S ∧ Transcendental (ResidueField V) S := by
  let D := ResidueField V
  refine ⟨inc _ (numeratorJ D N) / inc _ (denominatorJ D N),
    ⟨_,jChart N,?_⟩,trans_pole (by rw [num_constant];exact h) (den_constant _ _) (den_nonzero N h)⟩
  refine ⟨numeratorJ V N,denominatorJ V N,?_,?_,?_⟩
  · rw [rq,RingHom.comp_apply,den_map]
    exact inc_ne (den_nonzero _ h)
  · rw [iq,RingHom.comp_apply,RingHom.comp_apply,num_map,den_map,jQ_fraction]
  rw [rq,RingHom.comp_apply,RingHom.comp_apply,num_map,den_map]
end GLPrime.ModularField
end
end
-- GaussPlace.Gauss
section
namespace GLPrime.BaseGaussPlaceGauss
alias map_ne_zeroBase := map_ne_zero
end GLPrime.BaseGaussPlaceGauss
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V : ValuationSubring ℂ} {F G : PowerSeries V} {X Y Z : PField}
open IsLocalRing
variable {X' Y' Z' : ResidueQ V}
variable [NeZero N] {h g' : H} {s t : Mer}
variable {W : ValuationSubring E}
open Polynomial
lemma Above.gauss (hw : Above V N W) (hs : (1728:ResidueField V) ≠ 0) :
    Gauss W.valuation := by
  obtain ⟨S,hj,ht⟩ := transcendent_j N hs
  refine ⟨hw.integral hj,fun p i => ?_⟩
  by_cases hp : p = 0
  · simp [hp]
  obtain ⟨z,P,hP,rfl⟩ := primitive_poly V hp
  have he : (P.map (residue V)).eval₂ (scalarQ V) S ≠ 0 := by
    rw [scalarQ_eq,← aeval_def]
    exact fun h => ht ⟨_,hP,h⟩
  have hc : atJ (C z) = algebraMap ℂ E z := aeval_C _ _
  have hb : onC W.valuation (V.toSubring.subtype (P.coeff i)) ≤ 1 :=
    hw.constant (P.coeff i).property
  rw [coeff_C_mul,coeff_map,map_mul,map_mul,hc,map_mul,hw.unit (hj.poly P) he,mul_one]
  exact mul_le_of_le_one_right zero_le hb
lemma Above.anySmall (hw : Above V N W) (hz : ∃ z : ℂ, z ≠ 0 ∧ z ∈ V.nonunits) :
    SmallValue W.valuation := by
  obtain ⟨z,hn,hz⟩ := hz
  exact ⟨_,full_c z,W.valuation.pos_iff.mpr ((GLPrime.BaseGaussPlaceGauss.map_ne_zeroBase _).mpr hn),hw.small hz⟩
def GoodConstants (V : ValuationSubring ℂ) (s : Finset ℂ) :=
  (1728:ResidueField V) ≠ 0 ∧ (∃ z : ℂ, z ≠ 0 ∧ z ∈ V.nonunits) ∧ ∀ z ∈ s, z ∈ V
theorem chart_detection (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] (hc : N.Coprime ℓ) :
    ∃ s : Finset ℂ, ∀ (V : ValuationSubring ℂ), GoodConstants V s →
      ∀ (r : ℕ), 0 < r → ∀ (m w : ℕ) [NeZero w] (χ : Gamma1 (N*ℓ^r) →* ℂ),
        FiniteOrder (ℓ^m) χ → ∀ a : E, eigen χ a → Image V w (a^(ℓ^m)) 1 → χ = 1 := by
  obtain ⟨s,hs⟩ := uniform_detection N ℓ hc
  refine ⟨s,fun V hv r hr m w _ χ hχ a ha hy => ?_⟩
  obtain ⟨W,hw⟩ := above_exists V w
  have ht := hs _ W.valuation (hw.anySmall hv.2.1) (hw.gauss hv.1)
    (fun z hz => hw.constant (hv.2.2 z hz)) r hr m
  exact ht.from_power hχ ha (hw.read hy)
end GLPrime.ModularField
end
end
-- GaussPlace.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V : ValuationSubring ℂ} {X Y Z : PField}
open IsLocalRing
variable {F G : (PowerSeries ℂ)} {S T : Submodule ℤ ℂ}
def arithmeticRing : Subring (PowerSeries ℂ) := {
  carrier := {F | ∃ S : Submodule ℤ ℂ, S.FG ∧ ∀ n, F.coeff n ∈ S}
  zero_mem' := ⟨⊥,Submodule.fg_bot,fun n => by simp⟩
  one_mem' := ⟨_,Submodule.fg_span_singleton (1:ℂ),fun n => by
    rw [PowerSeries.coeff_one];split
    · exact Submodule.subset_span rfl
    exact zero_mem _⟩
  neg_mem' := by
    rintro F ⟨S,hs,hf⟩
    exact ⟨S,hs,fun n => by rw [map_neg];exact S.neg_mem (hf _)⟩
  , add_mem' := by
    rintro F G ⟨S,hs,hf⟩ ⟨T,ht,hg⟩
    refine ⟨S⊔T,hs.sup ht,fun n => ?_⟩
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,hf _,_,hg _,rfl⟩
  mul_mem' := by
    rintro F G ⟨S,hs,hf⟩ ⟨T,ht,hg⟩
    refine ⟨S*T,hs.mul ht,fun n => ?_⟩
    rw [PowerSeries.coeff_mul]
    exact (S*T).sum_mem fun _ _ => Submodule.mul_mem_mul (hf _) (hg _)
}
lemma arithmetic_C (z : ℂ) : PowerSeries.C z ∈ arithmeticRing := by
  refine ⟨_,Submodule.fg_span_singleton z,fun n => ?_⟩
  rw [PowerSeries.coeff_C];split
  · exact Submodule.subset_span rfl
  exact zero_mem _
lemma arithmetic_expand (n : ℕ) [NeZero n] (h : F ∈ arithmeticRing) :
    PowerSeries.expand n (NeZero.ne _) F ∈ arithmeticRing := by
  obtain ⟨S,hs,hf⟩ := h
  refine ⟨S,hs,fun i => ?_⟩
  rw [PowerSeries.coeff_expand];split
  · exact hf _
  exact zero_mem _
lemma arithmetic_basic (c : ℤ) (k : ℕ) : basicSeries ℂ c k ∈ arithmeticRing := by
  let S := Submodule.span ℤ ({1}:Set ℂ)
  have h : (1:ℂ) ∈ S := Submodule.subset_span (Set.mem_singleton _)
  refine ⟨S,Submodule.fg_span_singleton _,fun n => ?_⟩
  rw [basicSeries,PowerSeries.coeff_mk]
  split
  · exact h
  simpa [zsmul_eq_mul] using S.smul_mem (c * (ArithmeticFunction.sigma k n:ℕ) : ℤ) h
lemma arithmetic_level [NeZero N] (α : Fin 2 → ZMod N) : arithmetic α ∈ arithmeticRing := by
  let A := Set.range (phase : ZMod N → ℂ)
  let S := Submodule.span ℤ A
  have hs (β : Fin 2 → ZMod N) (n : ℕ) : charge β n ∈ S := by
    unfold charge
    apply S.sum_mem
    intro x _
    rw [leg]
    split
    · have hh : phase (β 1) ^ x.2 ∈ S := by
        apply Submodule.subset_span
        exact ⟨((β 1).val * x.2 : ℕ),by rw [phase_cast,pow_mul];rfl⟩
      have h := S.smul_mem ((x.2:ℤ)^11) hh
      rw [zsmul_eq_mul,Int.cast_pow,Int.cast_natCast] at h
      exact h
    exact S.zero_mem
  refine ⟨S,Submodule.fg_span (Set.finite_range _),fun i => ?_⟩
  rw [arithmetic,PowerSeries.coeff_mk]
  exact S.add_mem (hs _ _) (hs _ _)
end GLPrime.ModularField
end
end
-- GaussPlace.Field
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V : ValuationSubring ℂ} {X Y Z : PField}
open IsLocalRing
variable {F G : (PowerSeries ℂ)} {S T : Submodule ℤ ℂ}
lemma arith_inj : Function.Injective arithmeticRing.subtype := Subtype.val_injective
def arithmeticField : Subfield PField := (extend arith_inj).fieldRange
lemma series_arith (h : F ∈ arithmeticRing) : inc (PowerSeries ℂ) F ∈ arithmeticField :=
  ⟨inc _ (⟨F,h⟩:arithmeticRing),extend_inc arith_inj _⟩
lemma const_arith (z : ℂ) : constQ z ∈ arithmeticField := series_arith (arithmetic_C z)
lemma four_arith (N : ℕ) [NeZero N] : fourQ N ∈ arithmeticField := by
  rw [fourQ,basicExp,standard_four]
  exact series_arith (arithmetic_expand _ (arithmetic_basic _ _))
lemma six_arith (N : ℕ) [NeZero N] : sixQ N ∈ arithmeticField := by
  rw [sixQ,basicExp,standard_six]
  exact series_arith (arithmetic_expand _ (arithmetic_basic _ _))
lemma delta_arith (N : ℕ) [NeZero N] : deltaQ N ∈ arithmeticField :=
  arithmeticField.div_mem (arithmeticField.sub_mem (arithmeticField.pow_mem (four_arith _) _)
    (arithmeticField.pow_mem (six_arith _) _)) (by simp)
variable [NeZero N]
def arithmeticElements (N : ℕ) [NeZero N] : Subfield E := {
  carrier := {a | ∃ X ∈ arithmeticField, Chart N (ambient a) X}
  one_mem' := ⟨_,one_mem _,by rw [map_one];exact Chart.one⟩
  zero_mem' := ⟨_,zero_mem _,by rw [map_zero];exact Chart.zero⟩
  inv_mem' := by
    rintro a ⟨X,hX,h⟩
    exact ⟨_,arithmeticField.inv_mem hX,by rw [map_inv₀];exact h.inv⟩
  neg_mem' := by
    rintro a ⟨X,hX,h⟩
    exact ⟨_,arithmeticField.neg_mem hX,by rw [map_neg];exact h.neg⟩
  mul_mem' := by
    rintro a b ⟨X,hX,h⟩ ⟨Y,hY,g⟩
    exact ⟨_,arithmeticField.mul_mem hX hY,by rw [map_mul];exact h.mul g⟩
  , add_mem' := by
    rintro a b ⟨X,hX,h⟩ ⟨Y,hY,g⟩
    exact ⟨_,arithmeticField.add_mem hX hY,by rw [map_add];exact h.add g⟩
}
lemma arithmetic_expansion (hN : 4 ≤ N) (ha : a ∈ principal N) :
    ∃ X ∈ arithmeticField, Chart N (ambient a) X := by
  apply principal_generated (S:=arithmeticElements N) hN _ _ _ ha
  · exact fun z => ⟨_,const_arith z,constChart N z⟩
  · exact ⟨_,arithmeticField.div_mem (arithmeticField.pow_mem (four_arith _) _) (delta_arith _),
      jChart N⟩
  exact fun α h => ⟨_,arithmeticField.div_mem (series_arith (arithmetic_level α))
    (delta_arith _),genChart h⟩
end GLPrime.ModularField
end
end
-- GaussPlace.Attained
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V : ValuationSubring ℂ} {X Y Z : PField}
open IsLocalRing
variable {F G : (PowerSeries ℂ)} {S T : Submodule ℤ ℂ}
lemma span_bound {s : Set ℂ} (hs : ∀ z ∈ s, V.valuation z < V.valuation y) (hy : y ≠ 0)
    (hx : x ∈ Submodule.span ℤ s) : V.valuation x < V.valuation y := by
  induction hx using Submodule.span_induction with
  | mem z hz => exact hs z hz
  | zero => rw [map_zero];exact V.valuation.pos_iff.mpr hy
  | add a b _ _ ha hb => exact V.valuation.map_add_lt ha hb
  | smul n a _ ha =>
    rw [zsmul_eq_mul,map_mul]
    exact (mul_le_of_le_one_left zero_le ((V.valuation_le_one_iff _).mpr (intCast_mem V n))).trans_lt ha
lemma attained (V : ValuationSubring ℂ) (h : F ∈ arithmeticRing) (hf : F ≠ 0) :
    ∃ n : ℕ, F.coeff n ≠ 0 ∧ ∀ i, V.valuation (F.coeff i) ≤ V.valuation (F.coeff n) := by
  obtain ⟨S,hs,hc⟩ := h
  let f := fun n => F.coeff n
  have ht : Submodule.span ℤ (Set.range f) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hc i)
  obtain ⟨s,he⟩ := hs.of_le ht
  obtain ⟨z,hz,hmax⟩ := (insert 0 s).exists_max_image V.valuation (insert_nonempty _ _)
  have hu (i : ℕ) : V.valuation (f i) ≤ V.valuation z := by
    by_contra! hi
    have hy := V.valuation.pos_iff.mp (zero_le.trans_lt hi)
    have hm : f i ∈ Submodule.span ℤ (s:Set ℂ) := by
      rw [he];exact Submodule.subset_span (Set.mem_range_self _)
    exact lt_irrefl _ (span_bound (s:=(s:Set ℂ)) (V:=V)
      (fun a ha => (hmax a (mem_insert_of_mem ha)).trans_lt hi) hy hm)
  have hn : z ≠ 0 := by
    intro hz
    apply hf
    ext i
    rw [map_zero]
    exact V.valuation.zero_iff.mp (le_antisymm (by simpa [hz] using hu i) zero_le)
  have hm : z ∈ Submodule.span ℤ (Set.range f) := by
    rw [← he]
    exact Submodule.subset_span ((mem_insert.mp hz).resolve_left hn)
  have hh : ∃ i, V.valuation z ≤ V.valuation (f i) := by
    by_contra! hh
    exact lt_irrefl _ (span_bound (V:=V) (by rintro _ ⟨i,rfl⟩;exact hh i) hn hm)
  obtain ⟨i,hi⟩ := hh
  exact ⟨i,V.valuation.pos_iff.mp ((V.valuation.pos_iff.mpr hn).trans_le hi),
    fun j => (hu j).trans hi⟩
end GLPrime.ModularField
end
end
