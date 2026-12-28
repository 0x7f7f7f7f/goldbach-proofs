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
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- Cuspidal.Hol
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
lemma onH_sum (hc : Fourier c) (τ : ℍ) :
    HasSum (fun n => c n • qt M τ ^ n) (onH M c τ) := by
  refine (hc _ (div_im_pos M τ.im_pos)).hasSum.congr_fun ?_
  intro n
  rw [term,qt,Function.Periodic.qParam,smul_eq_mul,← Complex.exp_nat_mul,
    Complex.ofReal_natCast]
  congr 2
  ring
lemma onH_limit (hc : Fourier c) : Tendsto (onH M c) atImInfty (𝓝 (c 0)) :=
  tendsto_atImInfty_of_hasSum_qExpansion (Nat.cast_pos.mpr (NeZero.pos M)) (onH_sum hc)
lemma series_hol (hc : Fourier c) :
    DifferentiableOn ℂ (series c) {z | 0 < z.im} := by
  intro z hz
  change 0 < z.im at hz
  let y := z.im/2
  let w : ℂ := ↑y * Complex.I
  have hw : w.im = y := by simp [w]
  have hs := (hc w (by rw [hw]; unfold y; positivity)).norm
  have ho : IsOpen {t : ℂ | y < t.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (series c) {t : ℂ | y < t.im} := by
    refine Complex.differentiableOn_tsum_of_summable_norm (F := fun n z => term c z n)
      hs (fun i => by unfold term; fun_prop) ho ?_
    intro i t ht
    change y < t.im at ht
    rw [term_eq, term_eq, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (norm_nonneg _)
    rw [Function.Periodic.norm_qParam,Function.Periodic.norm_qParam,hw,Real.exp_le_exp,div_one,div_one]
    nlinarith only [ht,Real.pi_pos]
  have hmem : z ∈ {t : ℂ | y < t.im} := show z.im/2 < z.im from half_lt_self hz
  exact (hd.differentiableAt (ho.mem_nhds hmem)).differentiableWithinAt
lemma onH_hol (hc : Fourier c) : MDiff (onH M c) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine ((series_hol hc).comp (show DifferentiableOn ℂ (fun z : ℂ => z/(M:ℂ))
      {z : ℂ | 0 < z.im} by fun_prop) (fun z hz => div_im_pos M hz)).congr ?_
  intro z hz
  simp [onH, ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
lemma onH_period (c : ℕ → ℂ) :
    Function.Periodic (onH M c ∘ ofComplex) ((M:ℝ):ℂ) := by
  apply periodic_comp_ofComplex
  intro τ
  have hn : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  simp only [onH,coe_vadd,Complex.ofReal_natCast,add_div,div_self hn,series_period]
lemma onH_coeff (hc : Fourier c) (n : ℕ) :
    c n = (qExpansion M (onH M c)).coeff n :=
  @qExpansion_coeff_unique (ℍ → ℂ) ⟨id, Function.injective_id⟩ M (onH M c) c
    (Nat.cast_pos.mpr (NeZero.pos M))
    (analyticAt_cuspFunction_zero (Nat.cast_pos.mpr (NeZero.pos M))
      (onH_period c) (onH_hol hc) ((onH_limit hc).isBigO_one ℝ)) (onH_sum hc) n
lemma onH_inj (hc : Fourier c) (hd : Fourier d) (h : onH M c = onH M d) : c = d := by
  funext n
  rw [onH_coeff (M:=M) hc,h,← onH_coeff hd]
end GLPrime.Registry
end
end
-- Cuspidal.Bound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
structure Vanishing (N : ℕ) (l : ℤ) (f : ℍ → ℂ) : Prop where
  hol : MDiff f
  law : ∀ G : DM.SL, label N G = 1 → f ∣[l] G = f
  zero : ∀ G : DM.SL, IsZeroAtImInfty (f ∣[l] G)
lemma Vanishing.scalar (h : Vanishing N l f) : Scalar N l f :=
  ⟨h.hol,h.law,fun G => (h.zero G).isBigO_one ℝ⟩
def Vanishing.pack [NeZero N] (h : Vanishing N l f) : CuspForm (Gamma N) l where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨γ,hγ,rfl⟩
    change f ∣[l] (γ : GL (Fin 2) ℝ) = f
    rw [← SL_slash]
    exact h.law γ (Subtype.ext (Gamma_mem'.mp hγ))
  holo' := h.hol
  zero_at_cusps' := by
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    exact h.zero γ
theorem Vanishing.bound [NeZero N] (h : Vanishing N l f) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, ‖f τ‖ * τ.im ^ ((l:ℝ)/2) ≤ C := by
  obtain ⟨C,hC⟩ := CuspFormClass.exists_bound h.pack
  refine ⟨|C|+1,by positivity,fun τ => ?_⟩
  exact ((le_div_iff₀ (by positivity)).mp (hC τ)).trans
    ((le_abs_self C).trans (by linarith))
theorem Vanishing.global (h : Vanishing M k (onH M c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im →
      ‖series c z‖ * z.im ^ ((k:ℝ)/2) ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨C,hC,fun z hz => ?_⟩
  have hd := hb ⟨_,DM.dil_pos M hz⟩
  have hn : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [onH,coe_mk,mul_div_cancel_left₀ _ hn,Int.cast_natCast,← UpperHalfPlane.coe_im,
    coe_mk,← Complex.ofReal_natCast,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero] at hd
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hz.le ?_ (by positivity)) (norm_nonneg _)) hd
  exact le_mul_of_one_le_left hz.le (by exact_mod_cast (show 1 ≤ M from NeZero.one_le))
end GLPrime.Registry
end
end
-- Cuspidal.Forms
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open ModularGroup (S T)
variable [NeZero M] {u : 𝓞 K} {τ : ℍ} {G : DM.SL}
variable (r : Ray (O.modIdeal M) e l)
variable (he : O.Oriented e) (h : N ∣ M) (hl : 0 < l)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
include he h hl hψ hs ho
theorem Ray.vanishing : Vanishing M (l+1:ℕ) (onH M (weightSum r.value)) where
  hol := onH_hol ((Ray.bounds O r (O.mod_ne (NeZero.pos M) h)).fourier O hψ hs ho)
  law G hG := by
    obtain ⟨hc,hd⟩ := DM.lower_zero G hG
    have hb : (M:ℤ) ∣ G 0 1 := by
      have hh : DM.reduce M G = 1 := congrArg Subtype.val hG
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← DM.reduce_apply,hh]
      simp
    have hg := G.property
    rw [Matrix.det_fin_two] at hg
    apply slash_of
    intro τ
    rw [onH,onH,DM.image_eq,DM.top,top,ModularGroup.denom_apply,zpow_natCast,
      Ray.scaled_rule O r he h hl hψ hs ho hg hb hc τ.im_pos,hd,map_one,one_mul]
  zero G := by
    obtain ⟨c,hc,_,hz,hh⟩ := Ray.cusp_expansion O r he h hl hψ hs ho G
    rw [hh]
    have ht := onH_limit (M:=M) hc
    rw [hz] at ht
    exact ht
theorem Ray.form : OGP.Form (M^2) (l+1) (Ray.squareChar O r ψ h) (weightSum r.value) := by
  have ht := Ray.bounds O r (O.mod_ne (NeZero.pos M) h)
  exact ⟨pow_pos (NeZero.pos M) _,by omega,ht.zero hl,weight_one _,
    ht.fourier O hψ hs ho,(Ray.vanishing O r he h hl hψ hs ho).global,
    Ray.rule O r he h hl hψ hs ho,(Ray.full_hecke O r h hψ hs ho).hecke⟩
end GLPrime.Registry
end
end
-- Blocks.Principal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
namespace Vanishing
lemma plus (h : Vanishing N l f) (h' : Vanishing N l g) : Vanishing N l (f+g) := by
  have hs := h.scalar.add h'.scalar
  refine ⟨hs.hol,hs.law,fun G => ?_⟩
  rw [SlashAction.add_slash]
  simpa only [add_zero] using! ((show Tendsto _ _ _ from h.zero G).add (h'.zero G))
lemma scale (h : Vanishing N l f) (z : ℂ) : Vanishing N l (z • f) := by
  have hs := h.scalar.scale z
  refine ⟨hs.hol,hs.law,fun G => ?_⟩
  rw [SL_smul_slash]
  simpa only [smul_zero] using! (show Tendsto _ _ _ from h.zero G).const_smul z
lemma slash (h : Vanishing N l f) (γ : Label N) : Vanishing N l (atG l f γ) := by
  have hs := h.scalar.slash γ
  refine ⟨hs.hol,hs.law,fun G => ?_⟩
  rw [atG,← SlashAction.slash_mul]
  exact h.zero _
lemma void (N : ℕ) (l : ℤ) : Vanishing N l 0 := by
  refine ⟨(Scalar.zero N l).hol,(Scalar.zero N l).law,fun G => ?_⟩
  rw [SlashAction.zero_slash]
  exact tendsto_const_nhds
lemma sum {S : Finset ι} {w : ι → ℍ → ℂ}
    (h : ∀ j ∈ S, Vanishing N l (w j)) : Vanishing N l (∑ j ∈ S, w j) := by
  induction S using Finset.induction_on with
  | empty => simpa using void N l
  | @insert j S hj ih =>
    rw [sum_insert hj]
    exact (h _ (mem_insert_self _ _)).plus (ih fun i hi => h i (mem_insert_of_mem hi))
lemma project (h : Vanishing M l f) (u : ZMod M) : Vanishing M l (Registry.project u l f) :=
  sum fun x _ => (h.slash (shift x)).scale _
end Vanishing
def principal (M k : ℕ) [NeZero M] : Submodule ℂ (ℕ → ℂ) := {
  carrier := {c | Fourier c ∧ Vanishing M k (onH M c)}
  zero_mem' := by
    refine ⟨fun z _ => by unfold term; simp,?_⟩
    rw [show onH M 0 = 0 by funext τ; simp [onH,series,term]]
    exact Vanishing.void _ _
  , add_mem' := by
    rintro c d ⟨hc,h⟩ ⟨hd,t⟩
    refine ⟨add_fourier hc hd,?_⟩
    rw [onH_add hc hd]
    exact h.plus t
  smul_mem' := by
    rintro w c ⟨hc,h⟩
    refine ⟨smul_fourier hc _,?_⟩
    rw [onH_smul]
    exact h.scale _
}
end GLPrime.Registry
end
end
-- Blocks.Coefficients
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
lemma onH_term (c : ℕ → ℂ) (M : ℕ) (τ : ℍ) (n : ℕ) :
    term c (τ/M) n = c n • qt M τ ^ n := by
  rw [term,qt,Function.Periodic.qParam,smul_eq_mul,← Complex.exp_nat_mul,
    Complex.ofReal_natCast]
  congr 2
  ring
lemma of_onH_sum (h : ∀ τ : ℍ, HasSum (fun n => c n • qt M τ ^ n) (f τ)) :
    Fourier c ∧ onH M c = f := by
  have hx (τ : ℍ) : HasSum (term c (τ/M)) (f τ) :=
    (h τ).congr_fun fun n => onH_term c M τ n
  refine ⟨fun z hz => ?_,funext fun τ => (hx τ).tsum_eq⟩
  have hh := (hx ⟨_,DM.dil_pos M hz⟩).summable
  rwa [coe_mk,mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne M : (M:ℂ) ≠ 0)] at hh
def coeffs (M : ℕ) (f : ℍ → ℂ) (n : ℕ) := (qExpansion M f).coeff n
lemma Scalar.coeffs (h : Scalar M l f) :
    Fourier (Registry.coeffs M f) ∧ onH M (Registry.coeffs M f) = f := by
  apply of_onH_sum
  have hb := (h.slash 1).bdd 1
  rw [h.identity,SlashAction.slash_one] at hb
  exact hasSum_qExpansion (Nat.cast_pos.mpr (NeZero.pos M))
    (periodic_comp_ofComplex h.period) h.hol hb
lemma Vanishing.coeffs (h : Vanishing M k f) :
    Registry.coeffs M f ∈ principal M k ∧ onH M (Registry.coeffs M f) = f := by
  obtain ⟨h₁,h₂⟩ := h.scalar.coeffs
  exact ⟨⟨h₁,by rwa [h₂]⟩,h₂⟩
lemma principal_zero (hc : c ∈ principal M k) : c 0 = 0 := by
  have hh := hc.2.zero 1
  rw [SlashAction.slash_one] at hh
  exact tendsto_nhds_unique (onH_limit (M:=M) hc.1) hh
end GLPrime.Registry
end
end
-- Blocks.Cut
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
def cut (u : ZMod M) (c : ℕ → ℂ) (n : ℕ) := if u=n then c n else 0
lemma onH_shift (hc : c ∈ principal M k) (x : ZMod M) (τ : ℍ) :
    HasSum (fun n : ℕ => stdAddChar (x*(n:ZMod M)) * (c n • qt M τ ^ n))
      (atG k (onH M c) (shift x) τ) := by
  rw [shift,← by_label hc.2.law rfl,at_trans]
  refine (onH_sum hc.1 _).congr_fun fun n => ?_
  rw [qt_trans,mul_pow,← zpow_natCast (omegaN M ^ (x.val:ℤ)) n,← zpow_mul]
  simp only [smul_eq_mul,← std_int,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  ring
lemma project_sum (hc : c ∈ principal M k) (u : ZMod M) (τ : ℍ) :
    HasSum (fun n => (M:ℂ) * (cut u c n • qt M τ ^ n))
      (project u k (onH M c) τ) := by
  rw [project,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  refine (hasSum_sum (s:=univ) fun x (_ : x ∈ univ) =>
    (onH_shift hc x τ).mul_left (stdAddChar (-(u*x)))).congr_fun fun n => ?_
  simp only [← mul_assoc,← sum_mul]
  rw [show (∑ x : ZMod M, stdAddChar (-(u*x)) * stdAddChar (x*(n:ZMod M))) =
    if u=n then (M:ℂ) else 0 by simpa only [mul_comm u] using std_sum u n]
  unfold cut
  split <;> simp [mul_assoc]
lemma cut_mem (hc : c ∈ principal M k) (u : ZMod M) :
    cut u c ∈ principal M k ∧
    onH M (cut u c) = (M:ℂ)⁻¹ • project u k (onH M c) := by
  have h : ∀ τ : ℍ, HasSum (fun n => cut u c n • qt M τ ^ n)
      (((M:ℂ)⁻¹ • project u k (onH M c)) τ) := by
    intro τ
    have hn : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
    rw [Pi.smul_apply,smul_eq_mul]
    simpa only [inv_mul_cancel_left₀ hn] using (project_sum hc u τ).mul_left (M:ℂ)⁻¹
  obtain ⟨h₁,h₂⟩ := of_onH_sum h
  exact ⟨⟨h₁,by rw [h₂];exact (hc.2.project _).scale _⟩,h₂⟩
end GLPrime.Registry
end
end
-- Blocks.Strand
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
def strand (k : ℕ) (u : ZMod M) : Submodule ℂ (ℕ → ℂ) := {
  carrier := {c | c ∈ principal M k ∧ ∀ n : ℕ, u ≠ n → c n = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => rfl⟩
  , add_mem' := by
    rintro c d ⟨hc,h⟩ ⟨hd,t⟩
    exact ⟨Submodule.add_mem _ hc hd,fun n hn => by simp [h n hn,t n hn]⟩
  smul_mem' := by
    rintro w c ⟨hc,h⟩
    exact ⟨Submodule.smul_mem _ w hc,fun n hn => by simp [h n hn]⟩
}
lemma cut_strand (hc : c ∈ principal M k) (u : ZMod M) : cut u c ∈ strand k u :=
  ⟨(cut_mem hc u).1,fun _ hn => ite_eq_right hn⟩
lemma strand_cut (hc : c ∈ strand k u) : cut u c = c := by
  funext n
  exact ite_eq_left_iff.mpr fun hn => (hc.2 n hn).symm
lemma cut_sum (M : ℕ) [NeZero M] (c : ℕ → ℂ) : ∑ u : ZMod M, cut u c = c := by
  funext n
  simp [cut,Finset.sum_apply]
lemma cut_own (hc : c ∈ principal M k) (u : ZMod M) : Own k u (onH M (cut u c)) := by
  rw [(cut_mem hc u).2]
  intro t
  rw [atG,SL_smul_slash]
  change _ • atG _ _ _ = _
  rw [hc.2.scalar.project_own,smul_comm]
lemma strand_own (hc : c ∈ strand k u) : Own k u (onH M c) := by
  simpa only [strand_cut hc] using cut_own hc.1 u
lemma own_strand (hc : c ∈ principal M k) (ho : Own k u (onH M c)) : c ∈ strand k u := by
  have h : project u k (onH M c) = (M:ℂ) • onH M c := by
    unfold project
    have hh (x : ZMod M) : atG k (onH M c) (shift x) =
        stdAddChar (u*x) • onH M c := by
      rw [← shift_tag,ho,tagChar_shift]
    simp only [hh,smul_smul,← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one,
      one_smul,sum_const,card_univ,ZMod.card,Nat.cast_smul_eq_nsmul]
  have he : cut u c = c := by
    apply onH_inj (M:=M) (cut_mem hc u).1.1 hc.1
    rw [(cut_mem hc u).2,h,inv_smul_smul₀ (by exact_mod_cast NeZero.ne M : (M:ℂ) ≠ 0)]
  rw [← he]
  exact cut_strand hc _
end GLPrime.Registry
end
end
-- Blocks.Decode
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable [Fintype ι] [DecidableEq ι] (C : Atlas M ι) {F : ℍ → ι → ℂ}
namespace Atlas
def decode (l : ℤ) (u : ZMod M) (F : ℍ → ι → ℂ) (τ : ℍ) :=
  C.sectionAt l u (F τ) 1
lemma decode_slash (h : VectorForm (C.action l u) l F) (G : DM.SL) :
    C.decode l u F ∣[l] G = fun τ => C.sectionAt l u (F τ) (label M G) := by
  apply slash_of
  intro τ
  rw [decode,h.law,← one_mul (label M G),← C.covariance]
  simp only [one_mul,sectionAt,Pi.smul_apply,smul_eq_mul]
  ring
lemma decode_vanish (h : F ∈ layer (C.action l u) l 1) :
    Vanishing M l (C.decode l u F) := by
  obtain ⟨hf,v,hv⟩ := h
  refine ⟨mdifferentiable_const.mul (hf.hol _),fun G hG => ?_,fun G => ?_⟩
  · rw [C.decode_slash hf,hG];rfl
  rw [C.decode_slash hf]
  exact ((hv _).scale _).later one_pos
lemma decode_at (h : VectorForm (C.action l u) l F) (γ : Label M) :
    atG l (C.decode l u F) γ = fun τ => C.sectionAt l u (F τ) γ := by
  rw [atG,C.decode_slash h,DM.label_lift]
lemma decode_own (h : VectorForm (C.action l u) l F) :
    Own l u (C.decode l u F) := by
  intro t
  rw [C.decode_at h]
  funext τ
  rw [Pi.smul_apply,smul_eq_mul,decode,← C.section_map,mul_one]
lemma pack_decode (h : VectorForm (C.action l u) l F) :
    C.pack l (C.decode l u F) = F := by
  funext τ i
  rw [pack,C.decode_at h]
  exact C.section_rep _ _ _ _
lemma induce_cusp (h : Vanishing M l f) (ho : Own l u f) :
    C.pack l f ∈ layer (C.action l u) l 1 := by
  have hh (i : ι) : ∃ z, Leading M 1 (atG l f (C.rep i)) z := by
    have t : Leading M 0 (atG l f (C.rep i)) 0 := Leading.zero.mpr (h.zero _)
    have hd := h.scalar.slash (C.rep i)
    simpa using t.next hd.hol hd.period
  choose v hv using hh
  exact ⟨(C.induce h.scalar ho).1,v,hv⟩
end Atlas
end GLPrime.Registry
end
end
-- Blocks.Rank
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable [Fintype ι] [DecidableEq ι] (C : Atlas M ι) {F : ℍ → ι → ℂ}
namespace Atlas
def induceMap (k : ℕ) (u : ZMod M) : strand k u →ₗ[ℂ] layer (C.action k u) k 1 where
  toFun a := ⟨C.pack k (onH M a.val),C.induce_cusp a.property.1.2 (strand_own a.property)⟩
  map_add' a b := by
    ext τ i
    change atG k (onH M (a.val+b.val)) (C.rep i) τ = _ + _
    rw [onH_add a.property.1.1 b.property.1.1,atG,SlashAction.add_slash]
    rfl
  map_smul' z a := by
    apply Subtype.ext
    funext τ i
    change atG k (onH M (z • a.val)) (C.rep i) τ = _
    rw [onH_smul,atG,SL_smul_slash]
    rfl
lemma induce_bijective (k : ℕ) (u : ZMod M) : Function.Bijective (C.induceMap k u) := by
  constructor
  · intro a b he
    apply Subtype.ext
    apply onH_inj (M:=M) a.property.1.1 b.property.1.1
    funext τ
    exact ((C.recover a.property.1.2.scalar (strand_own a.property) τ).symm.trans
      (congrArg (fun t : layer (C.action k u) k 1 => C.sectionAt k u (t.val τ) 1) he)).trans
      (C.recover b.property.1.2.scalar (strand_own b.property) τ)
  intro t
  obtain ⟨ha,hh⟩ := (C.decode_vanish t.property).coeffs
  have ht := own_strand ha (u:=u) (by rw [hh]; exact C.decode_own t.property.1)
  refine ⟨⟨_,ht⟩,Subtype.ext ?_⟩
  change C.pack k (onH M (coeffs M (C.decode k u t.val))) = t.val
  rw [hh,C.pack_decode t.property.1]
def equivLayer (k : ℕ) (u : ZMod M) : strand k u ≃ₗ[ℂ] layer (C.action k u) k 1 :=
  LinearEquiv.ofBijective (C.induceMap k u) (C.induce_bijective k u)
theorem strand_rank (k : ℕ) (u : ZMod M) :
    Module.finrank ℂ (strand k u) = Module.finrank ℂ (layer (C.action k u) k 1) :=
  (C.equivLayer k u).finrank_eq
include C in
theorem strand_finite (k : ℕ) (u : ZMod M) : FiniteDimensional ℂ (strand k u) := by
  obtain ⟨_,_,_,ho⟩ := (C.supply u k).eligible.optimize
  have := ho.finite 1
  exact Module.Finite.of_injective _ (C.equivLayer k u).injective
end Atlas
end GLPrime.Registry
end
end
-- Blocks.Unit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
def unitPart (M k : ℕ) [NeZero M] : Submodule ℂ (ℕ → ℂ) := {
  carrier := {c | c ∈ principal M k ∧ ∀ n : ℕ, ¬ n.Coprime M → c n = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => rfl⟩
  , add_mem' := by
    rintro c d ⟨hc,h⟩ ⟨hd,t⟩
    exact ⟨Submodule.add_mem _ hc hd,fun n hn => by simp [h n hn,t n hn]⟩
  smul_mem' := by
    rintro w c ⟨hc,h⟩
    exact ⟨Submodule.smul_mem _ w hc,fun n hn => by simp [h n hn]⟩
}
lemma strand_unit (hc : c ∈ strand k u) (hu : IsUnit u) : c ∈ unitPart M k :=
  ⟨hc.1,fun n hn => hc.2 n (fun he => hn ((ZMod.isUnit_iff_coprime _ _).mp (he ▸ hu)))⟩
lemma cut_vanish (hc : c ∈ unitPart M k) (hu : ¬ IsUnit u) : cut u c = 0 := by
  funext n
  unfold cut
  split
  · rename_i he
    exact hc.2 _ (fun h => hu (he.symm ▸ (ZMod.isUnit_iff_coprime _ _).mpr h))
  rfl
def takeStrand (k : ℕ) (u : ZMod M) : unitPart M k →ₗ[ℂ] strand k u where
  toFun c := ⟨cut u c.val,cut_strand c.property.1 _⟩
  map_add' c d := by
    apply Subtype.ext
    funext n
    change cut u (c.val+d.val) n = cut u c.val n + cut u d.val n
    unfold cut
    split <;> simp
  map_smul' w c := by
    apply Subtype.ext
    funext n
    change cut u (w • c.val) n = w • cut u c.val n
    unfold cut
    split <;> simp
lemma injective_strands (k : ℕ) :
    Function.Injective (LinearMap.pi (takeStrand (M:=M) k)) := by
  intro c d he
  apply Subtype.ext
  rw [← cut_sum M c.val,← cut_sum M d.val]
  exact sum_congr rfl fun u _ => congrArg Subtype.val (congrFun he u)
include M in
theorem unitPart_finite (hM : 5 ≤ M) (k : ℕ) : FiniteDimensional ℂ (unitPart M k) := by
  obtain ⟨ι,⟨_⟩,⟨C⟩⟩ := atlas_exists hM
  have hi (u : ZMod M) := C.strand_finite k u
  exact Module.Finite.of_injective _ (injective_strands (M:=M) k)
end GLPrime.Registry
end
end
-- Blocks.Trace
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable (ψ : DirichletCharacter ℂ M)
def putStrand (k : ℕ) (u : ZMod M) : strand k u →ₗ[ℂ] unitPart M k where
  toFun c := ⟨ψ u • c.val,by
    by_cases hu : IsUnit u
    · exact Submodule.smul_mem _ _ (strand_unit c.property hu)
    rw [ψ.map_nonunit hu,zero_smul]
    exact Submodule.zero_mem _⟩
  map_add' c d := Subtype.ext (smul_add _ _ _)
  map_smul' z c := Subtype.ext (smul_comm (ψ u) z c.val)
lemma take_put (k : ℕ) (u : ZMod M) :
    (takeStrand k u).comp (putStrand ψ k u) = ψ u • LinearMap.id := by
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  exact strand_cut (Submodule.smul_mem _ _ c.property)
def twister (k : ℕ) : Module.End ℂ (unitPart M k) :=
  ∑ u : ZMod M, (putStrand ψ k u).comp (takeStrand k u)
lemma twister_val (a : unitPart M k) : (twister ψ k a).val = DM.twist a.val ψ := by
  funext n
  rw [twister,LinearMap.sum_apply,Submodule.coe_sum,Finset.sum_apply]
  change ∑ u : ZMod M, ψ u * cut u a.val n = a.val n * ψ n
  simp [cut,mul_ite,mul_comm]
lemma twist_mem (hc : c ∈ unitPart M k) : DM.twist c ψ ∈ unitPart M k :=
  (twister_val ψ ⟨c,hc⟩) ▸ (twister ψ k ⟨c,hc⟩).property
theorem Atlas.twist_trace [Fintype ι] [DecidableEq ι] (C : Atlas M ι)
    (hM : 5 ≤ M) (k : ℕ) :
    LinearMap.trace ℂ _ (twister ψ k) = C.rankSum k ψ := by
  have := unitPart_finite hM k
  rw [twister,map_sum,rankSum]
  refine sum_congr rfl fun u _ => ?_
  have := C.strand_finite k u
  rw [LinearMap.trace_comp_comm',take_put,map_smul,LinearMap.trace_id,C.strand_rank,
    smul_eq_mul]
end GLPrime.Registry
end
end
-- Diamond.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
lemma diag_matrix {γ : Label M} (hb : γ.val 0 1 = 0) (hc : γ.val 1 0 = 0)
    (hd : γ.val 1 1 = g.val) :
    γ.val.val = !![(g⁻¹).val,0;0,g.val] := by
  have hh := γ.val.property
  rw [Matrix.det_fin_two,hb,zero_mul,sub_zero,hd] at hh
  have ha : γ.val 0 0 = (g⁻¹).val := by
    simpa only [mul_assoc,Units.mul_inv,mul_one,one_mul] using
      congrArg (· * (g⁻¹).val) hh
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd
lemma diag_exists (g : (ZMod M)ˣ) :
    ∃ γ : Label M, γ.val.val = !![(g⁻¹).val,0;0,g.val] := by
  obtain ⟨γ,hg⟩ := bottom_exists (isCoprime_zero_left.mpr g.isUnit)
  let t := -γ.val 0 1*(g⁻¹).val
  refine ⟨shift t*γ,diag_matrix ?_ ?_ ?_⟩
  · have hd : γ.val 1 1 = g.val := congrArg Prod.snd hg
    change (shift t*γ).val.val 0 1 = 0
    rw [shift_left]
    simp [Matrix.mul_apply,Fin.sum_univ_two,t,hd,mul_assoc]
  · exact congrArg Prod.fst ((bottom_shift _ _).trans hg)
  exact congrArg Prod.snd ((bottom_shift _ _).trans hg)
def diag (g : (ZMod M)ˣ) : Label M := (diag_exists g).choose
lemma diag_eq (g : (ZMod M)ˣ) : (diag g).val.val = !![(g⁻¹).val,0;0,g.val] :=
  (diag_exists g).choose_spec
lemma diag_one (M : ℕ) [NeZero M] : diag (1:(ZMod M)ˣ) = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  rw [diag_eq]
  change _ = (1 : Matrix (Fin 2) (Fin 2) (ZMod M))
  ext i j
  fin_cases i <;> fin_cases j <;> simp
lemma diag_mul (g h : (ZMod M)ˣ) : diag (g*h) = diag g * diag h := by
  apply Subtype.ext
  apply Subtype.ext
  change _ = (diag g).val.val*(diag h).val.val
  rw [diag_eq,diag_eq,diag_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
lemma diag_shift (g : (ZMod M)ˣ) (x : ZMod M) :
    diag g * shift x = shift ((g⁻¹).val^2*x) * diag g := by
  apply Subtype.ext
  apply Subtype.ext
  rw [shift_right,shift_left,diag_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  rw [sq,mul_assoc,mul_comm x,mul_assoc,← mul_assoc (g⁻¹).val g.val,Units.inv_mul,one_mul]
end GLPrime.Registry
end
end
-- Diamond.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
def diamond (k : ℕ) (g : (ZMod M)ˣ) (c : ℕ → ℂ) := coeffs M (atG k (onH M c) (diag g))
lemma dmem (hc : c ∈ principal M k) (g : (ZMod M)ˣ) :
    diamond k g c ∈ principal M k := (hc.2.slash _).coeffs.1
lemma dval (hc : c ∈ principal M k) (g : (ZMod M)ˣ) :
    onH M (diamond k g c) = atG k (onH M c) (diag g) := (hc.2.slash _).coeffs.2
lemma done (hc : c ∈ principal M k) : diamond k (1:(ZMod M)ˣ) c = c := by
  apply onH_inj (M:=M) (dmem hc _).1 hc.1
  rw [dval hc,diag_one,hc.2.scalar.identity]
lemma dmul (hc : c ∈ principal M k) (g h : (ZMod M)ˣ) :
    diamond k g (diamond k h c) = diamond k (h*g) c := by
  apply onH_inj (M:=M) (dmem (dmem hc _) _).1 (dmem hc _).1
  rw [dval (dmem hc _),dval hc,dval hc,hc.2.scalar.translate,diag_mul]
lemma dadd (hc : c ∈ principal M k) (hd : d ∈ principal M k) (g : (ZMod M)ˣ) :
    diamond k g (c+d) = diamond k g c + diamond k g d := by
  apply onH_inj (M:=M) (dmem (Submodule.add_mem _ hc hd) _).1
    (add_fourier (dmem hc _).1 (dmem hd _).1)
  rw [dval (Submodule.add_mem _ hc hd),onH_add (dmem hc _).1 (dmem hd _).1,
    dval hc,dval hd,onH_add hc.1 hd.1,atG,SlashAction.add_slash]
  rfl
lemma dscale (hc : c ∈ principal M k) (g : (ZMod M)ˣ) (w : ℂ) :
    diamond k g (w • c) = w • diamond k g c := by
  apply onH_inj (M:=M) (dmem (Submodule.smul_mem _ w hc) _).1 (smul_fourier (dmem hc _).1 _)
  rw [dval (Submodule.smul_mem _ _ hc),onH_smul,onH_smul,dval hc,atG,SL_smul_slash]
  rfl
lemma dstrand (hc : c ∈ strand k u) (g : (ZMod M)ˣ) :
    diamond k g c ∈ strand k (u*(g⁻¹).val^2) := by
  apply own_strand (dmem hc.1 _)
  rw [dval hc.1]
  apply (hc.1.2.scalar.slash _).own_of
  intro x
  rw [hc.1.2.scalar.translate,diag_shift,← hc.1.2.scalar.translate,← shift_tag,
    strand_own hc _,tagChar_shift,atG,SL_smul_slash,mul_assoc]
  rfl
end GLPrime.Registry
end
end
-- Diamond.Unit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
lemma dzero (k : ℕ) (g : (ZMod M)ˣ) : diamond k g 0 = 0 := by
  simpa using dscale (Submodule.zero_mem (principal M k)) g 0
lemma dsum {S : Finset ι} {v : ι → ℕ → ℂ}
    (hv : ∀ i ∈ S, v i ∈ principal M k) (g : (ZMod M)ˣ) :
    diamond k g (∑ i ∈ S, v i) = ∑ i ∈ S, diamond k g (v i) := by
  induction S using Finset.induction_on with
  | empty => simp [dzero]
  | @insert i S hi ih =>
    have ht : ∀ j ∈ S, v j ∈ principal M k := fun j hj => hv j (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi,
      dadd (hv i (mem_insert_self _ _)) (Submodule.sum_mem _ ht),ih ht]
lemma dunit (hc : c ∈ unitPart M k) (g : (ZMod M)ˣ) : diamond k g c ∈ unitPart M k := by
  rw [← cut_sum M c,dsum (fun u _ => (cut_mem hc.1 u).1)]
  refine Submodule.sum_mem _ fun u _ => ?_
  by_cases hu : IsUnit u
  · exact strand_unit (dstrand (cut_strand hc.1 u) _) (hu.mul ((g⁻¹).isUnit.pow _))
  rw [cut_vanish hc hu,dzero]
  exact Submodule.zero_mem _
lemma twist_strand (hc : c ∈ strand k u) (ψ : DirichletCharacter ℂ M) :
    DM.twist c ψ = ψ u • c := by
  funext n
  rw [DM.twist,Pi.smul_apply,smul_eq_mul]
  by_cases hu : u = (n:ZMod M)
  · rw [hu,mul_comm]
  rw [hc.2 n hu,zero_mul,mul_zero]
omit [NeZero M] in
lemma twist_sum (ψ : DirichletCharacter ℂ M) (S : Finset ι) (v : ι → ℕ → ℂ) :
    DM.twist (∑ i ∈ S, v i) ψ = ∑ i ∈ S, DM.twist (v i) ψ := by
  funext n
  simp only [DM.twist,Finset.sum_apply,sum_mul]
lemma dtwist (hc : c ∈ principal M k) (g : (ZMod M)ˣ) (hs : ψ^2 = 1) :
    diamond k g (DM.twist c ψ) = DM.twist (diamond k g c) ψ := by
  have h (u : ZMod M) : DM.twist (cut u c) ψ ∈ principal M k := by
    rw [twist_strand (cut_strand hc u)]
    exact Submodule.smul_mem _ _ (cut_mem hc u).1
  rw [← cut_sum M c,twist_sum,dsum (fun u _ => h u),dsum (fun u _ => (cut_mem hc u).1),twist_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [twist_strand (cut_strand hc u),dscale (cut_mem hc u).1,
    twist_strand (dstrand (cut_strand hc u) _),map_mul,map_pow,← MulChar.pow_apply_coe,hs,
    MulChar.one_apply_coe,mul_one]
end GLPrime.Registry
end
end
-- Diamond.Neb
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
def nebSpace (k : ℕ) (χ : DirichletCharacter ℂ M) : Submodule ℂ (ℕ → ℂ) := {
  carrier := {c | c ∈ unitPart M k ∧ ∀ g : (ZMod M)ˣ, diamond k g c = χ g • c}
  zero_mem' := ⟨Submodule.zero_mem _,fun g => by rw [dzero,smul_zero]⟩
  , add_mem' := by
    rintro c d ⟨hc,h⟩ ⟨hd,t⟩
    exact ⟨Submodule.add_mem _ hc hd,fun g => by rw [dadd hc.1 hd.1,h,t,smul_add]⟩
  smul_mem' := by
    rintro w c ⟨hc,h⟩
    exact ⟨Submodule.smul_mem _ _ hc,fun g => by rw [dscale hc.1,h,smul_comm]⟩
}
lemma neb_twist (hc : c ∈ nebSpace k χ) (hs : ψ^2 = 1) : DM.twist c ψ ∈ nebSpace k χ := by
  refine ⟨twist_mem ψ hc.1,fun g => ?_⟩
  rw [dtwist hc.1.1 _ hs,hc.2]
  funext n
  simp only [DM.twist,Pi.smul_apply,smul_eq_mul,mul_assoc]
def component (k : ℕ) (χ : DirichletCharacter ℂ M) (c : ℕ → ℂ) :=
  ∑ g : (ZMod M)ˣ, χ g • diamond k g⁻¹ c
lemma component_mem (hc : c ∈ unitPart M k) (χ : DirichletCharacter ℂ M) :
    component k χ c ∈ nebSpace k χ := by
  have hh (g : (ZMod M)ˣ) : χ g • diamond k g⁻¹ c ∈ unitPart M k :=
    Submodule.smul_mem _ _ (dunit hc _)
  refine ⟨Submodule.sum_mem _ (fun g _ => hh g),fun g => ?_⟩
  rw [component,dsum (fun v _ => (hh v).1),Finset.smul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun v : (ZMod M)ˣ =>
    diamond k g (χ v • diamond k v⁻¹ c))]
  refine sum_congr rfl fun v _ => ?_
  rw [Equiv.coe_mulLeft,dscale (dmem hc.1 _),dmul hc.1,Units.val_mul,map_mul,smul_smul,
    mul_inv_rev,inv_mul_cancel_right]
lemma component_sum (hc : c ∈ unitPart M k) :
    ∑ χ : DirichletCharacter ℂ M, component k χ c = (M.totient:ℂ) • c := by
  simp only [component]
  rw [sum_comm]
  simp_rw [← Finset.sum_smul,DirichletCharacter.sum_characters_eq]
  rw [sum_eq_single 1]
  · simp [done hc.1]
  · intro g _ hg
    rw [ite_eq_right (show g.val ≠ 1 from fun e => hg (Units.ext e)),zero_smul]
  simp
end GLPrime.Registry
end
end
-- Diamond.Rescale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
def Scaled (k : ℕ) (χ : DirichletCharacter ℂ M) (c : ℕ → ℂ) :=
  ∀ G : DM.SL, (M:ℤ) ∣ G 0 1 → (M:ℤ) ∣ G 1 0 →
    onH M c ∣[(k:ℤ)] G = χ (G 1 1:ZMod M) • onH M c
omit [NeZero M] in
lemma scaling (h : DM.Rule (M^2) k (DM.neb χ) (series c))
    (G : DM.SL) (hb : (M:ℤ) ∣ G 0 1) (hc : (M:ℤ) ∣ G 1 0)
    (hz : 0 < z.im) (hM : 0 < M) :
    series c (((G 0 0*z+G 0 1)/(G 1 0*z+G 1 1))/M) =
    (G 1 0*z+G 1 1)^k * (χ (G 1 1:ZMod M)*series c (z/M)) := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨b,hb⟩ := hb
  have he := G.property
  rw [Matrix.det_fin_two,hb] at he
  have hg : G 0 0*G 1 1-b*((M:ℤ)*G 1 0) = 1 := by linear_combination he
  have hd : ((M^2:ℕ):ℤ) ∣ (M:ℤ)*G 1 0 := by
    rw [Nat.cast_pow,sq]
    exact mul_dvd_mul_left _ hc
  have hh := h _ _ _ _ hg hd _ (div_im_pos M hz)
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [DM.neb,Int.cast_mul,Int.cast_natCast,
    show (M:ℂ)*G 1 0*(z/M) = G 1 0*z by field_simp,
    show (G 0 0:ℂ)*(z/M)+b = (G 0 0*z+M*b)/M by field_simp] at hh
  rw [hb,Int.cast_mul,Int.cast_natCast,div_right_comm,hh,mul_left_comm,← mul_assoc]
lemma scaled_of (h : DM.Rule (M^2) k (DM.neb χ) (series c)) : Scaled k χ c := by
  intro G hb hc
  apply slash_of
  intro τ
  rw [onH,Pi.smul_apply,smul_eq_mul,onH,top,DM.image_eq,DM.top,ModularGroup.denom_apply,zpow_natCast]
  exact scaling h G hb hc τ.im_pos (NeZero.pos M)
lemma Scaled.rule (h : Scaled k χ c) : DM.Rule (M^2) k (DM.neb χ) (series c) := by
  intro a b t d hγ hc z hz
  obtain ⟨u,rfl⟩ := hc
  rw [Nat.cast_pow,sq] at hγ ⊢
  have ht : a*d - ((M:ℤ)*b)*((M:ℤ)*u) = 1 := by linear_combination hγ
  let G : DM.SL := ⟨!![a,(M:ℤ)*b;(M:ℤ)*u,d],by simp [Matrix.det_fin_two,ht]⟩
  have hh := slash_val (h G (dvd_mul_right _ _) (dvd_mul_right _ _)) ⟨_,DM.dil_pos M hz⟩
  rw [onH,Pi.smul_apply,smul_eq_mul,onH,top,DM.image_eq,DM.top,ModularGroup.denom_apply,zpow_natCast,
    coe_mk] at hh
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [show G 0 0 = a from rfl,show G 0 1 = (M:ℤ)*b from rfl,
    show G 1 0 = (M:ℤ)*u from rfl,show G 1 1 = d from rfl] at hh
  push_cast at hh ⊢
  rw [mul_div_cancel_left₀ _ hm,
    show (M:ℂ)*u*(M*z)+d = (M:ℂ)*M*u*z+d by ring,
    show (a:ℂ)*(M*z)+M*b = M*(a*z+b) by ring,
    mul_div_assoc, mul_div_cancel_left₀ _ hm] at hh
  rw [hh,DM.neb]
  ring
end GLPrime.Registry
end
end
-- Diamond.Rule
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
lemma neb_scaled (hc : c ∈ nebSpace k χ) : Scaled k χ c := by
  intro G hb ht
  have hh : (G 0 0:ZMod M)*G 1 1 = 1 := by
    have he := G.property
    rw [Matrix.det_fin_two] at he
    exact inverse_mod he ht
  let g : (ZMod M)ˣ := ⟨G 1 1,G 0 0,(mul_comm _ _).trans hh,hh⟩
  have hg : label M G = diag g := by
    apply Subtype.ext
    apply Subtype.ext
    rw [diag_eq]
    exact diag_matrix (γ:=label M G) (g:=g)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht) rfl
  rw [by_label hc.1.1.2.law hg,← dval hc.1.1,hc.2,onH_smul]
lemma neb_rule (hc : c ∈ nebSpace k χ) :
    DM.Rule (M^2) k (DM.neb χ) (series c) := (neb_scaled hc).rule
omit [NeZero M] in
lemma Scaled.law (h : Scaled k χ c) (G : DM.SL) (hG : label M G = 1) :
    onH M c ∣[(k:ℤ)] G = onH M c := by
  obtain ⟨ht,hd⟩ := DM.lower_zero G hG
  rw [h G (DM.upper_right _ hG) ht,hd,map_one,one_smul]
lemma Scaled.neb (h : Scaled k χ c) (hc : c ∈ unitPart M k) : c ∈ nebSpace k χ := by
  refine ⟨hc,fun g => ?_⟩
  let G := DM.lift (diag g)
  have he : (DM.reduce M G).val = !![(g⁻¹).val,0;0,g.val] := by
    change (label M (DM.lift (diag g))).val.val = _
    rw [DM.label_lift,diag_eq]
  have hb : (M:ℤ) ∣ G 0 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← DM.reduce_apply,he]
    rfl
  have ht : (M:ℤ) ∣ G 1 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← DM.reduce_apply,he]
    rfl
  have hd : (G 1 1:ZMod M) = g.val := by rw [← DM.reduce_apply,he]; rfl
  apply onH_inj (M:=M) (dmem hc.1 _).1 (smul_fourier hc.1.1 _)
  rw [dval hc.1,onH_smul,atG]
  exact hd ▸ h G hb ht
lemma neb_finite (hM : 5 ≤ M) (k : ℕ) (χ : DirichletCharacter ℂ M) :
    FiniteDimensional ℂ (nebSpace k χ) := by
  have := unitPart_finite hM k
  exact Module.Finite.of_injective (Submodule.inclusion
    (show nebSpace k χ ≤ unitPart M k from fun _ h => h.1)) (Submodule.inclusion_injective _)
end GLPrime.Registry
end
end
-- Diamond.Growth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
variable {C : ℝ}
lemma weight_sq (f : ℍ → ℂ) (k : ℕ) (τ : ℍ) :
    (‖f τ‖ * τ.im ^ ((k:ℝ)/2))^2 = ‖petersson k f f τ‖ := by
  rw [mul_pow,← Real.rpow_mul_natCast τ.im_pos.le,Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero,
    Real.rpow_natCast]
  simp [petersson,sq,abs_of_pos τ.im_pos]
lemma weight_slash (f : ℍ → ℂ) (k : ℕ) (G : DM.SL) (τ : ℍ) :
    ‖(f ∣[(k:ℤ)] G) τ‖ * τ.im ^ ((k:ℝ)/2) =
    ‖f (G • τ)‖ * (G • τ : ℍ).im ^ ((k:ℝ)/2) := by
  apply (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp
  rw [weight_sq,weight_sq,petersson_slash_SL]
lemma weight_zero (f : ℍ → ℂ) (hk : 0 < k) (hf : ∀ τ : ℍ, ‖f τ‖ * τ.im ^ ((k:ℝ)/2) ≤ C)
    (G : DM.SL) : IsZeroAtImInfty (f ∣[(k:ℤ)] G) := by
  have ht : Tendsto (fun τ : ℍ => C / τ.im ^ ((k:ℝ)/2)) atImInfty (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by positivity : 0 < (k:ℝ)/2)).comp
      (show Tendsto UpperHalfPlane.im atImInfty atTop from tendsto_comap))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun τ => norm_nonneg _) (fun τ => ?_) ht
  rw [le_div_iff₀ (by positivity),weight_slash]
  exact hf _
lemma vanishing_of (hc : Fourier c) (hk : 0 < k)
    (hb : ∀ z : ℂ, 0 < z.im → ‖series c z‖ * z.im ^ ((k:ℝ)/2) ≤ C)
    (h : DM.Rule (M^2) k (DM.neb χ) (series c)) : Vanishing M k (onH M c) := by
  refine ⟨onH_hol hc,(scaled_of h).law,weight_zero _ hk (C:=C*M^((k:ℝ)/2)) ?_⟩
  intro τ
  have ht := hb _ (div_im_pos M τ.im_pos)
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_im,UpperHalfPlane.coe_im,
    Real.div_rpow τ.im_pos.le hm.le,← mul_div_assoc,div_le_iff₀ (by positivity),
    Complex.ofReal_natCast] at ht
  exact ht
lemma neb_of (hc : Fourier c) (hk : 0 < k)
    (hb : ∀ z : ℂ, 0 < z.im → ‖series c z‖ * z.im ^ ((k:ℝ)/2) ≤ C)
    (hu : ∀ n : ℕ, ¬ n.Coprime M → c n = 0)
    (h : DM.Rule (M^2) k (DM.neb χ) (series c)) : c ∈ nebSpace k χ :=
  (scaled_of h).neb ⟨⟨hc,vanishing_of hc hk hb h⟩,hu⟩
lemma principal_moderate (hc : c ∈ principal M k) : ∃ C, DM.Moderate k C (series c) := by
  obtain ⟨C,hC,ht⟩ := hc.2.global
  exact ⟨C,hC,fun z hz => (series_hol hc.1).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz),ht⟩
end GLPrime.Registry
end
end
-- Hecke.Representatives
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable {a b u v : ℤ} {s j i : ℕ} {F : ℂ → ℂ}
section Ratio
variable {R : Type*} [Field R] [DecidableEq R]
def ratio (x y : R) := if y = 0 then none else some (x/y)
lemma ratio_cross {x y z w : R} (h : ratio x y = ratio z w) : x*w = z*y := by
  unfold ratio at h
  split_ifs at h with hy hw hw
  · simp [hy,hw]
  exact (div_eq_div_iff hy hw).mp (Option.some.inj h)
def perm (a b u v : R) : Option R → Option R
  | none => ratio v u
  | some x => ratio (b+x*v) (a+x*u)
lemma perm_injective {a b u v : R} (he : a*v-b*u=1) :
    Function.Injective (perm a b u v) := by
  rintro (_|x) (_|y) h
  · rfl
  · have hh := ratio_cross (show ratio v u = ratio (b+y*v) (a+y*u) from h)
    exact (one_ne_zero (α:=R) (by linear_combination hh - he)).elim
  · have hh := ratio_cross (show ratio v u = ratio (b+x*v) (a+x*u) from h.symm)
    exact (one_ne_zero (α:=R) (by linear_combination hh - he)).elim
  have hh := ratio_cross (show ratio (b+x*v) (a+x*u) = ratio (b+y*v) (a+y*u) from h)
  congr 1
  linear_combination hh - (x-y)*he
end Ratio
variable [Fact p.Prime]
def rearrange (p : ℕ) [Fact p.Prime] (a b u v : ℤ) (he : a*v-b*u=1) :
    Equiv.Perm (Option (ZMod p)) :=
  Equiv.ofBijective (perm (a:ZMod p) b u v)
    (Finite.injective_iff_bijective.mp (perm_injective (by
      simpa using congrArg (Int.cast (R:=ZMod p)) he)))
lemma perm_div (a b : ℤ) (ha : (a:ZMod p) ≠ 0) :
    (p:ℤ) ∣ b - a * (((b:ZMod p)/a).val:ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val,mul_div_cancel₀ _ ha,sub_self]
end GLPrime.Registry.Operators
end
end
-- Hecke.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable {a b u v : ℤ} {s j i : ℕ} {F : ℂ → ℂ}
variable [NeZero M] [NeZero p] (h : Rule (M^2) k (neb χ) F)
    (he : a*v-b*u = 1) (hu : ((M^2:ℕ):ℤ) ∣ u) (hz : 0 < z.im)
omit [NeZero M] in
lemma neb_sub (χ : DirichletCharacter ℂ M) (hu : ((M^2:ℕ):ℤ) ∣ u) (v i : ℤ) :
    neb χ (v-u*i) = neb χ v := by
  have hd : (M:ℤ) ∣ u := dvd_trans (by rw [Nat.cast_pow,sq]; exact dvd_mul_right _ _) hu
  rw [neb,neb,Int.cast_sub,Int.cast_mul,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd,
    zero_mul,sub_zero]
include h he hu hz
omit [NeZero M] in
lemma finite_to_finite (j i : ℕ) {t : ℤ} (ht : (b+j*v)-(a+j*u)*i = p*t) :
    F ((j+(a*z+b)/(u*z+v))/p) =
      neb χ v * (u*z+v)^k * F ((i+z)/p) := by
  have hδ : (a+j*u)*(v-u*i)-t*((p:ℤ)*u)=1 := by linear_combination he + u*ht
  have hh := h _ _ _ _ hδ (dvd_mul_of_dvd_right hu _) _
    (shr_pos p (by simpa using hz : 0 < ((i:ℂ)+z).im))
  have h₀ : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hh' : (b:ℂ)+j*v-(a+j*u)*i = p*t := by exact_mod_cast ht
  rw [neb_sub χ hu] at hh
  push_cast at hh
  rw [show (p:ℂ)*u*((i+z)/p)+(v-u*i) = u*z+v by field_simp; ring] at hh
  rw [← hh]
  congr 1
  have h₁ := raw_ne he hz
  rw [eq_div_iff h₁,div_mul_eq_mul_div,add_mul,div_mul_cancel₀ _ h₁]
  field_simp
  linear_combination hh'
omit [NeZero M] in
lemma finite_to_infty (j : ℕ) {t : ℤ} (ht : a+j*u = p*t) :
    F ((j+(a*z+b)/(u*z+v))/p) =
      neb χ v * (u*z+v)^k * (χ p * (p:ℂ)^k * F (p*z)) := by
  have hδ : t*((p:ℤ)*v)-(b+j*v)*u=1 := by linear_combination he - v*ht
  have hh := h _ _ _ _ hδ hu _ (dil_pos p hz)
  have h₀ : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hh' : (a:ℂ)+j*u = p*t := by exact_mod_cast ht
  rw [neb] at hh
  push_cast at hh
  rw [map_mul] at hh
  rw [show (u:ℂ)*(p*z)+p*v = p*(u*z+v) by ring,mul_pow] at hh
  rw [show (j+(a*z+b)/(u*z+v))/p =
    (t*(p*z)+(b+j*v))/(p*(u*z+v)) by
      have h₁ := raw_ne he hz
      rw [mul_comm (p:ℂ) (u*z+v),← div_div,add_div_eq_mul_add_div _ _ h₁]
      congr 2
      linear_combination z*hh',hh,neb]
  ring
end GLPrime.Registry.Operators
end
end
-- Hecke.Infty
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable {a b u v : ℤ} {s j i : ℕ} {F : ℂ → ℂ}
variable [NeZero M] [NeZero p] (h : Rule (M^2) k (neb χ) F)
    (he : a*v-b*u = 1) (hu : ((M^2:ℕ):ℤ) ∣ u) (hz : 0 < z.im)
include h he hu hz
omit [NeZero M] in
lemma infty_to_finite (i : ℕ) {t : ℤ} (ht : v-u*i = p*t) :
    χ p * (p:ℂ)^k * F (p*((a*z+b)/(u*z+v))) =
      neb χ v * (u*z+v)^k * F ((i+z)/p) := by
  have hδ : ((p:ℤ)*a)*t-(b-a*i)*u=1 := by linear_combination he - a*ht
  have hh := h _ _ _ _ hδ hu _
    (shr_pos p (by simpa using hz : 0 < ((i:ℂ)+z).im))
  have h₀ : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hh' : (v:ℂ)-u*i = p*t := by exact_mod_cast ht
  have hχ : χ p * neb χ t = neb χ v := by
    rw [← neb_sub χ hu v i,ht,neb,neb,Int.cast_mul,Int.cast_natCast,map_mul]
  push_cast at hh
  rw [show (p:ℂ)*a*((i+z)/p)+(b-a*i)=a*z+b by field_simp; ring,
    show (u:ℂ)*((i+z)/p)+t=(u*z+v)/p by field_simp;linear_combination -hh',
    div_div_eq_mul_div,mul_comm _ (p:ℂ),mul_div_assoc,div_pow] at hh
  rw [hh,← hχ]
  field_simp
omit [NeZero M] in
lemma infty_to_infty (hc : p.Coprime M) {t : ℤ} (ht : u = (p:ℤ)*t) :
    χ p * (p:ℂ)^k * F (p*((a*z+b)/(u*z+v))) =
      neb χ v * (u*z+v)^k * (χ p * (p:ℂ)^k * F (p*z)) := by
  have hδ : a*v-((p:ℤ)*b)*t=1 := by rw [ht] at he;linear_combination he
  have hd : ((M^2:ℕ):ℤ) ∣ t := by
    rw [ht] at hu
    exact (hc.pow_right 2).isCoprime.symm.dvd_of_dvd_mul_left hu
  have hh := h _ _ _ _ hδ hd _ (dil_pos p hz)
  push_cast at hh
  rw [show (t:ℂ)*(p*z)+v=u*z+v by rw [ht,Int.cast_mul,Int.cast_natCast];ring,
    show (a:ℂ)*(p*z)+p*b=p*(a*z+b) by ring,mul_div_assoc] at hh
  rw [hh]
  ring
end GLPrime.Registry.Operators
end
end
-- Hecke.Permutation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable {a b u v : ℤ} {s j i : ℕ} {F : ℂ → ℂ}
variable [Fact p.Prime]
def branch (p k : ℕ) (χ : DirichletCharacter ℂ M) (F : ℂ → ℂ) (z : ℂ) :
    Option (ZMod p) → ℂ
  | none => χ p * (p:ℂ)^k * F (p*z)
  | some j => F ((j.val+z)/p)
lemma branch_law (h : Rule (M^2) k (neb χ) F)
    (he : a*v-b*u = 1) (hu : ((M^2:ℕ):ℤ) ∣ u) (hz : 0 < z.im)
    (hc : p.Coprime M) (x : Option (ZMod p)) :
    branch p k χ F ((a*z+b)/(u*z+v)) x =
      neb χ v * (u*z+v)^k * branch p k χ F z (rearrange p a b u v he x) := by
  change _ = _ * branch p k χ F z (perm (a:ZMod p) b u v x)
  cases x with
  | none =>
    rw [perm,ratio]
    split
    · rename_i h₀
      obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
      exact infty_to_infty h he hu hz hc ht
    rename_i h₀
    obtain ⟨t,ht⟩ := perm_div u v h₀
    exact infty_to_finite h he hu hz _ ht
  | some j =>
    rw [perm]
    have hi (s t : ℤ) : (s:ZMod p)+j*t = ↑(s+j.val*t) := by simp
    rw [hi,hi,ratio]
    split
    · rename_i h₀
      obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
      exact finite_to_infty h he hu hz _ ht
    rename_i h₀
    obtain ⟨t,ht⟩ := perm_div (a+j.val*u) (b+j.val*v) h₀
    exact finite_to_finite h he hu hz _ _ ht
theorem sum_rule (h : Rule (M^2) k (neb χ) F) (hc : p.Coprime M) :
    Rule (M^2) k (neb χ) (fun z => ∑ x, branch p k χ F z x) := by
  intro a b u v he hu z hz
  dsimp only
  rw [← Equiv.sum_comp (rearrange p a b u v he) (branch p k χ F z),mul_sum]
  exact sum_congr rfl fun x _ => branch_law h he hu hz hc x
end GLPrime.Registry.Operators
end
end
-- Hecke.Apply
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
def apply (k p : ℕ) (χ : DirichletCharacter ℂ M) (c : ℕ → ℂ) :=
  thin p c + (χ p * (p:ℂ)^(k-1)) • DM.stretch p c
lemma at_n (k p : ℕ) (χ : DirichletCharacter ℂ M) (c : ℕ → ℂ) (n : ℕ) :
    apply k p χ c n = c (p*n) + if p ∣ n then χ p * (p:ℂ)^(k-1)*c (n/p) else 0 := by
  simp [apply,thin,DM.stretch,mul_ite]
lemma support [NeZero M] (hc : c ∈ nebSpace k χ) (h : p.Coprime M) (n : ℕ)
    (hn : ¬ n.Coprime M) : apply k p χ c n = 0 := by
  rw [at_n,hc.1.2 _ (fun ht => hn (Nat.coprime_mul_iff_left.mp ht).2),zero_add]
  split
  · rename_i hd
    rw [hc.1.2 _ (fun ht => hn (by simpa [Nat.mul_div_cancel' hd] using h.mul_left ht)),mul_zero]
  rfl
lemma fourier [NeZero p] (hc : Fourier c) (k : ℕ) (χ : DirichletCharacter ℂ M) :
    Fourier (apply k p χ c) := add_fourier (hc.thin p) (smul_fourier (hc.stretch p) (χ p * (p:ℂ)^(k-1)))
lemma formula [NeZero p] (hc : Fourier c) (hk : 0 < k) (χ : DirichletCharacter ℂ M)
    (hz : 0 < z.im) :
    (p:ℂ) * series (apply k p χ c) z = ∑ x, branch p k χ (series c) z x := by
  have hh : series (apply k p χ c) z =
      series (thin p c) z + (χ p * (p:ℂ)^(k-1)) * raise p (series c) z := by
    refine HasSum.tsum_eq ?_
    refine (((hc.thin p _ hz).hasSum).add
      ((stretch_sum hc p hz).mul_left (χ p * (p:ℂ)^(k-1)))).congr_fun fun n => ?_
    simp only [apply,term,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]
  have ha : (p:ℂ) * (p:ℂ)^(k-1) = (p:ℂ)^k := by rw [← pow_succ',Nat.sub_add_cancel hk]
  rw [hh,Fintype.sum_option]
  change _ = χ p * (p:ℂ)^k * raise p (series c) z + ∑ j : ZMod p, lower p (series c) (j.val+z)
  rw [trace_thin hc p hz,← ha]
  ring
lemma rule [NeZero M] (hc : c ∈ nebSpace k χ) (hk : 0 < k) (hp : p.Prime) (h : p.Coprime M) :
    Rule (M^2) k (neb χ) (series (apply k p χ c)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro a b u v he hu z hz
  apply mul_left_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)
  rw [formula hc.1.1.1 hk χ (raw_pos he hz),mul_left_comm (p:ℂ),formula hc.1.1.1 hk χ hz]
  exact sum_rule (neb_rule hc) h _ _ _ _ he hu _ hz
end GLPrime.Registry.Operators
end
end
-- Hecke.Preserve
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
lemma branch_bound [NeZero p] (hm : Moderate k C (series c)) (χ : DirichletCharacter ℂ M)
    (x : Option (ZMod p)) :
    ∃ B : ℝ, ∀ z : ℂ, 0 < z.im → ‖branch p k χ (series c) z x‖ * z.im ^ ((k:ℝ)/2) ≤ B := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  cases x with
  | none =>
    refine ⟨‖χ p * (p:ℂ)^k‖ * (C/(p:ℝ)^((k:ℝ)/2)),fun z hz => ?_⟩
    rw [branch,norm_mul,mul_assoc]
    simpa only [Complex.ofReal_natCast] using mul_le_mul_of_nonneg_left
      ((hm.dilate hp).growth z hz) (norm_nonneg (χ p * (p:ℂ)^k))
  | some i =>
    refine ⟨C/((p:ℝ)⁻¹)^((k:ℝ)/2),fun z hz => ?_⟩
    have ht := (hm.dilate (inv_pos.mpr hp)).growth ((i.val:ℂ)+z)
      (by simpa only [Complex.add_im,Complex.natCast_im,zero_add] using hz)
    rw [Complex.ofReal_inv,Complex.ofReal_natCast,mul_comm (p:ℂ)⁻¹,← div_eq_mul_inv,
      Complex.add_im,Complex.natCast_im,zero_add] at ht
    exact ht
lemma growth [NeZero p] (hc : Fourier c) (hm : Moderate k C (series c))
    (hk : 0 < k) (χ : DirichletCharacter ℂ M) :
    ∃ B : ℝ, ∀ z : ℂ, 0 < z.im → ‖series (apply k p χ c) z‖ * z.im ^ ((k:ℝ)/2) ≤ B := by
  choose B hB using branch_bound (p:=p) hm χ
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  refine ⟨(∑ i, B i)/p,fun z hz => ?_⟩
  rw [le_div_iff₀' hp,← mul_assoc,← Complex.norm_natCast,← norm_mul,formula hc hk χ hz]
  exact (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
    (by rw [sum_mul];exact sum_le_sum fun i _ => hB i _ hz)
lemma preserve [NeZero M] (hc : c ∈ nebSpace k χ) (hk : 0 < k)
    (hp : p.Prime) (h : p.Coprime M) : apply k p χ c ∈ nebSpace k χ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨B,hB⟩ := principal_moderate hc.1.1
  obtain ⟨_,hb⟩ := growth (p:=p) hc.1.1.1 hB hk χ
  exact neb_of (fourier hc.1.1.1 _ _) hk hb (support hc h) (rule hc hk hp h)
end GLPrime.Registry.Operators
end
end
-- Hecke.Commutation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
lemma stretch_mul (p q : ℕ) (c : ℕ → ℂ) :
    DM.stretch p (DM.stretch q c) = DM.stretch (p*q) c := by
  funext n
  by_cases hp : p ∣ n
  · simp only [DM.stretch,ite_eq_left hp,Nat.dvd_div_iff_mul_dvd hp,Nat.div_div_eq_div_mul]
  have hh : ¬ p*q ∣ n := fun hd => hp ((dvd_mul_right _ _).trans hd)
  simp [DM.stretch,hp,hh]
lemma thin_stretch (h : p.Coprime q) (c : ℕ → ℂ) :
    thin p (DM.stretch q c) = DM.stretch q (thin p c) := by
  funext n
  simp only [thin,DM.stretch,h.symm.dvd_mul_left]
  split
  · rename_i hd
    rw [Nat.mul_div_assoc p hd]
  rfl
lemma expand (p q k : ℕ) (χ : DirichletCharacter ℂ M) (c : ℕ → ℂ) :
    apply k p χ (apply k q χ c) =
      (thin (q*p) c + (χ q*(q:ℂ)^(k-1)) • thin p (DM.stretch q c)) +
      (χ p*(p:ℂ)^(k-1)) • (DM.stretch p (thin q c) +
        (χ q*(q:ℂ)^(k-1)) • DM.stretch (p*q) c) := by
  rw [← stretch_mul]
  funext n
  simp only [apply,thin,Pi.add_apply,Pi.smul_apply,smul_eq_mul,DM.stretch,mul_assoc]
  split_ifs <;> simp
lemma commute_apply (hp : p.Prime) (hq : q.Prime) (k : ℕ) (χ : DirichletCharacter ℂ M)
    (c : ℕ → ℂ) : apply k p χ (apply k q χ c) = apply k q χ (apply k p χ c) := by
  by_cases he : p = q
  · rw [he]
  have h := (Nat.coprime_primes hp hq).mpr he
  rw [expand,expand,thin_stretch h,thin_stretch h.symm,Nat.mul_comm q p,smul_add,smul_add,
    smul_comm (χ p * (p:ℂ)^(k-1)) (χ q * (q:ℂ)^(k-1))]
  abel
abbrev Good (M : ℕ) := {p : ℕ // p.Prime ∧ p.Coprime M}
variable [NeZero M]
def action (hk : 0 < k) (χ : DirichletCharacter ℂ M) (p : Good M) :
    Module.End ℂ (nebSpace k χ) where
  toFun c := ⟨_,preserve c.property hk p.property.1 p.property.2⟩
  map_add' c d := by
    apply Subtype.ext
    funext n
    change apply k p.val χ (c.val+d.val) n = apply k p.val χ c.val n + apply k p.val χ d.val n
    simp only [at_n,Pi.add_apply]
    split <;> ring
  map_smul' z c := by
    apply Subtype.ext
    funext n
    change apply k p.val χ (z • c.val) n = z • apply k p.val χ c.val n
    simp only [at_n,Pi.smul_apply,smul_eq_mul]
    split <;> ring
lemma commuting (hk : 0 < k) (χ : DirichletCharacter ℂ M) (p q : Good M) :
    Commute (action hk χ p) (action hk χ q) :=
  LinearMap.ext fun c => Subtype.ext (commute_apply p.property.1 q.property.1 k χ c.val)
end GLPrime.Registry.Operators
end
end
-- Hecke.Simultaneous
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
variable {ι V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {T : ι → Module.End ℂ V}
def Invariant (T : ι → Module.End ℂ V) (S : Submodule ℂ V) :=
  ∀ i, ∀ x ∈ S, T i x ∈ S
omit [FiniteDimensional ℂ V] in
lemma eigenspace_invariant (hc : ∀ i j, Commute (T i) (T j)) (i : ι) (a : ℂ) :
    Invariant T ((T i).eigenspace a) := by
  intro j x hx
  have hh := DFunLike.congr_fun (hc i j).eq x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,Module.End.mem_eigenspace_iff.mp hx,map_smul] at hh
  exact Module.End.mem_eigenspace_iff.mpr hh
theorem simultaneous (hc : ∀ i j, Commute (T i) (T j)) {W : Submodule ℂ V}
    (hw : Invariant T W) (hne : W ≠ ⊥) :
    ∃ x ∈ W, x ≠ (0:V) ∧ ∀ i, ∃ a : ℂ, T i x = a • x := by
  let family := {S : Submodule ℂ V | S ≤ W ∧ Invariant T S ∧ S ≠ ⊥}
  obtain ⟨S,⟨hS,hs,hn⟩,hm⟩ := wellFounded_lt.has_min family ⟨W,le_rfl,hw,hne⟩
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨x,hx,hx'⟩ := S.ne_bot_iff.mp hn
  refine ⟨x,hS hx,hx',fun i => ?_⟩
  let U : Module.End ℂ S := (T i).restrict (hs i)
  obtain ⟨a,ha⟩ := U.exists_eigenvalue
  obtain ⟨y,hy⟩ := ha.exists_hasEigenvector
  have hv : S ⊓ (T i).eigenspace a ∈ family := by
    refine ⟨inf_le_left.trans hS,fun j z hz =>
      ⟨hs j z hz.1,eigenspace_invariant hc i a j z hz.2⟩,?_⟩
    exact (Submodule.ne_bot_iff _).mpr ⟨y.val,⟨y.property,Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val hy.apply_eq_smul)⟩,fun hh => hy.2 (Subtype.ext hh)⟩
  have hh : S ≤ (T i).eigenspace a := by
    by_contra h
    exact hm _ hv (inf_lt_left.mpr h)
  exact ⟨a,Module.End.mem_eigenspace_iff.mp (hh hx)⟩
end GLPrime.Registry.Operators
end
end
-- Hecke.Eigen
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
def up (χ : DirichletCharacter ℂ M) : DirichletCharacter ℂ (M^2) :=
  χ.changeLevel (dvd_pow_self _ (by decide))
lemma up_nat (χ : DirichletCharacter ℂ M) (n : ℕ) : up χ n = χ n := by
  by_cases hc : n.Coprime M
  · simpa [up] using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ
      (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) (hc.pow_right 2).isCoprime
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp
      (show ¬ n.Coprime (M^2) by simp [Nat.coprime_pow_right_iff,hc])),
    MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hc)]
lemma up_int (χ : DirichletCharacter ℂ M) {u v a b : ℤ}
    (he : a*v-b*u = 1) (hu : ((M^2:ℕ):ℤ) ∣ u) : up χ v = χ (v:ZMod M) :=
  DirichletCharacter.changeLevel_eq_cast_of_dvd' χ _
    ((coprime_lower he).of_isCoprime_of_dvd_right hu)
structure Eigen (k : ℕ) (χ : DirichletCharacter ℂ M) (c : ℕ → ℂ) : Prop where
  mem : c ∈ nebSpace k χ
  one : c 1 = 1
  eigen : ∀ p : ℕ, p.Prime → p.Coprime M → apply k p χ c = c p • c
lemma Eigen.euler (hc : Eigen k χ c) : EulerLaw (up χ) (k-1) c := by
  refine ⟨hc.one,fun p hp n => ?_⟩
  rw [up_nat]
  by_cases h : p.Coprime M
  · rw [eq_sub_iff_add_eq,← at_n]
    exact congrFun (hc.eigen p hp h) n
  rw [hc.mem.1.2 p h,hc.mem.1.2 _ (fun hn => h (Nat.coprime_mul_iff_left.mp hn).1),
    MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime _ _).mp h)]
  simp
theorem Eigen.form (hc : Eigen k χ c) (hk : 2 ≤ k) :
    OGP.Form (M^2) k (up χ) c := by
  refine ⟨pow_pos (NeZero.pos M) _,hk,principal_zero hc.mem.1.1,hc.one,hc.mem.1.1.1,
    hc.mem.1.1.2.global,fun a b u v he hu z hz => ?_,hc.euler.hecke⟩
  rw [up_int χ he hu]
  exact neb_rule hc.mem _ _ _ _ he hu _ hz
lemma eigen_of_form (f : OGP.Form (M^2) k (up χ) c)
    (hu : ∀ n : ℕ, ¬ n.Coprime M → c n = 0) : Eigen k χ c := by
  obtain ⟨_,_,hb⟩ := f.bound
  refine ⟨neb_of f.summ (by have := f.weight;omega) hb hu ?_,f.one,?_⟩
  · intro a b u v he ht z hz
    rw [f.modular _ _ _ _ he ht z hz,up_int χ he ht]
    rfl
  intro p hp _
  funext n
  have ht := at_all f hp n
  rw [up_nat] at ht
  exact ht.symm
end GLPrime.Registry.Operators
end
end
-- Hecke.Normalize
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
lemma first_coeff (hc : c ∈ nebSpace k χ)
    (ho : ∀ p : ℕ, p.Prime → p.Coprime M → ∃ z : ℂ, apply k p χ c = z • c)
    (h0 : c 1 = 0) : c = 0 := by
  funext n
  change c n = 0
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · rw [hz];exact principal_zero hc.1.1
    by_cases hn : n = 1
    · rwa [hn]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨m,rfl⟩ := hd
    by_cases ht : p.Coprime M
    · obtain ⟨z,hz'⟩ := ho p hp ht
      have hlt : m < p*m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul hz))
        hp.one_lt
      have he := congrFun hz' m
      rw [at_n,Pi.smul_apply,ih _ hlt,ih _ ((Nat.div_le_self m p).trans_lt hlt),
        mul_zero,ite_self,add_zero,smul_zero] at he
      exact he
    exact hc.1.2 _ (fun h => ht (Nat.coprime_mul_iff_left.mp h).1)
lemma Eigen.ext (hc : Eigen k χ c) (hd : Eigen k χ d)
    (he : ∀ p : ℕ, p.Prime → p.Coprime M → c p = d p) : c = d := by
  apply sub_eq_zero.mp
  refine first_coeff (Submodule.sub_mem _ hc.mem hd.mem) ?_ (by simp [hc.one,hd.one])
  intro p hp h
  refine ⟨c p,?_⟩
  have hh : apply k p χ (c-d) = apply k p χ c - apply k p χ d := by
    funext n
    simp only [at_n,Pi.sub_apply]
    split <;> ring
  rw [hh,hc.eigen p hp h,hd.eigen p hp h,he p hp h,smul_sub]
lemma normalize (hc : c ∈ nebSpace k χ)
    (ho : ∀ p : ℕ, p.Prime → p.Coprime M → ∃ z : ℂ, apply k p χ c = z • c)
    (hn : c ≠ 0) : Eigen k χ ((c 1)⁻¹ • c) := by
  have ht : c 1 ≠ 0 := fun he => hn (first_coeff hc ho he)
  refine ⟨Submodule.smul_mem _ _ hc,by simp [ht],fun p hp h => ?_⟩
  obtain ⟨z,hz⟩ := ho p hp h
  have he := congrFun hz 1
  rw [at_n,mul_one,ite_eq_right hp.not_dvd_one,add_zero,Pi.smul_apply,smul_eq_mul] at he
  have hs : apply k p χ ((c 1)⁻¹ • c) = (c 1)⁻¹ • apply k p χ c := by
    funext n
    simp only [at_n,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  rw [hs,hz,Pi.smul_apply,smul_eq_mul,he,mul_comm z,inv_mul_cancel_left₀ ht,smul_comm]
theorem invariant_eigen (hM : 5 ≤ M) (hk : 0 < k) {S : Submodule ℂ (nebSpace k χ)}
    (hs : Invariant (action hk χ) S) (hn : S ≠ ⊥) :
    ∃ a ∈ S, Eigen k χ a.val := by
  have := neb_finite hM k χ
  obtain ⟨a,ha,hne,ht⟩ := simultaneous (commuting hk χ) hs hn
  refine ⟨_,Submodule.smul_mem _ (a.val 1)⁻¹ ha,normalize a.property ?_
    (fun he => hne (Subtype.ext he))⟩
  intro p hp h
  obtain ⟨z,hz⟩ := ht ⟨p,hp,h⟩
  exact ⟨z,congrArg Subtype.val hz⟩
end GLPrime.Registry.Operators
end
end
-- Hecke.Twist
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
omit [NeZero M] in
lemma char_square (hs : ψ^2 = 1) (h : p.Coprime M) : ψ p * ψ p = 1 := by
  rw [← sq]
  let g : (ZMod M)ˣ := ((ZMod.isUnit_iff_coprime _ _).mpr h).unit
  change (ψ g)^2 = 1
  rw [← MulChar.pow_apply_coe,hs,MulChar.one_apply_coe]
lemma Eigen.twist (hc : Eigen k χ c) (hs : ψ^2 = 1) : Eigen k χ (DM.twist c ψ) := by
  refine ⟨neb_twist hc.mem hs,by simp [DM.twist,hc.one],fun p hp h => ?_⟩
  funext n
  have hh := congrFun (hc.eigen p hp h) n
  rw [Pi.smul_apply,smul_eq_mul] at hh
  rw [at_n,Pi.smul_apply,smul_eq_mul,DM.twist,DM.twist,DM.twist,DM.twist,Nat.cast_mul,map_mul,
    mul_mul_mul_comm (c p),← hh,at_n,add_mul]
  congr 1
  split
  · rename_i hd
    have ht : ψ (n/p:ℕ) = ψ p * ψ n := by
      conv_rhs => rhs; rw [← Nat.mul_div_cancel' hd,Nat.cast_mul,map_mul]
      rw [← mul_assoc,char_square hs h,one_mul]
    rw [ht]
    ring
  rw [zero_mul]
lemma Eigen.fixed (hc : Eigen k χ c) (hs : ψ^2 = 1)
    (h : ∀ p : ℕ, p.Prime → p.Coprime M → c p * ψ p = c p) : DM.twist c ψ = c :=
  (hc.twist hs).ext hc h
end GLPrime.Registry.Operators
end
end
-- Pairing.Regular
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
lemma adapted_formula (hc : c ∈ principal M k) {a b t d : ℤ}
    (hγ : a*d-b*t = 1) (ht : ((M^2:ℕ):ℤ) ∣ t) (hd : (d:ZMod M) = 1) (hz : 0 < z.im) :
    series c ((a*z+b)/(t*z+d)) = (t*z+d)^k * series c z := by
  obtain ⟨u,rfl⟩ := ht
  rw [Nat.cast_pow,sq] at hγ ⊢
  have he : a*d - ((M:ℤ)*b)*((M:ℤ)*u) = 1 := by linear_combination hγ
  let G : SL := ⟨!![a,(M:ℤ)*b;(M:ℤ)*u,d],by simp [Matrix.det_fin_two,he]⟩
  have hg : label M G = 1 := by
    have ha := inverse_mod he (dvd_mul_right (M:ℤ) _)
    rw [hd,mul_one] at ha
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    change (G i j:ZMod M) = (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) i j
    fin_cases i <;> fin_cases j <;> simp [G,hd,ha,ZMod.natCast_self]
  have hh := slash_val (hc.2.law G hg) ⟨_,DM.dil_pos M hz⟩
  rw [onH,onH,Registry.top,DM.image_eq,DM.top,ModularGroup.denom_apply,zpow_natCast,
    coe_mk] at hh
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [show G 0 0 = a from rfl,show G 0 1 = (M:ℤ)*b from rfl,
    show G 1 0 = (M:ℤ)*u from rfl,show G 1 1 = d from rfl] at hh
  push_cast at hh ⊢
  rw [mul_div_cancel_left₀ _ hm,
    show (M:ℂ)*u*(M*z)+d = (M:ℂ)*M*u*z+d by ring,
    show (a:ℂ)*(M*z)+M*b = M*(a*z+b) by ring,
    mul_div_assoc, mul_div_cancel_left₀ _ hm] at hh
  exact hh
lemma regular (hc : c ∈ principal M k) (hn : M^2 ∣ n) :
    ∃ C, DM.Regular n k C c := by
  obtain ⟨C,hC⟩ := principal_moderate hc
  refine ⟨_,hc.1,hC,fun G hG τ => ?_⟩
  obtain ⟨ht,hd⟩ := lower_zero G hG
  have he := G.property
  rw [Matrix.det_fin_two] at he
  have hm := dvd_trans (dvd_pow_self M (by decide : (2:ℕ) ≠ 0)) hn
  have hd' : (G 1 1:ZMod M) = 1 := by
    simpa using weaken (v:=1) hm (by simpa using hd : (G 1 1:ZMod n) = (↑(1:ℤ):ZMod n))
  rw [image_eq,DM.top,ModularGroup.denom_apply]
  exact adapted_formula hc he ((show ((M^2:ℕ):ℤ) ∣ n by exact_mod_cast hn).trans ht) hd' τ.im_pos
lemma limits (hc : c ∈ principal M k) (hd : d ∈ principal M k) :
    Tendsto (heat0 k c d) (𝓝[>] (0:ℝ)) (𝓝 (main k c d)) := by
  obtain ⟨C,hC⟩ := regular hc dvd_rfl
  obtain ⟨D,hD⟩ := regular hd dvd_rfl
  exact heat_limit (hC.mono (le_max_left C D)) (hD.mono (le_max_right C D))
end GLPrime.Registry.Operators
end
end
-- Pairing.Dual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
variable {t : ℝ}
lemma heat_add (hc : Fourier c) (hd : Fourier d) (he : Fourier e)
    {D : ℝ} (h : Moderate k C (series d)) (h' : Moderate k D (series e)) (ht : 0 < t) :
    heat0 k c (d+e) t = heat0 k c d t + heat0 k c e t := by
  rw [heat0,heat,heat0,heat,heat0,heat,← mul_add,
    ← (hsumm hc hd h ht).tsum_add (hsumm hc he h' ht)]
  exact congrArg _ (tsum_congr fun m => by simp [lterm,mul_add,add_mul])
lemma heat_scale (k : ℕ) (c d : ℕ → ℂ) (z : ℂ) (t : ℝ) :
    heat0 k c (z • d) t = conj z * heat0 k c d t := by
  rw [heat0,heat,heat0,heat,mul_left_comm (conj z)]
  apply congrArg ((t:ℂ)^k * ·)
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [lterm,Pi.smul_apply,smul_eq_mul,map_mul]
  ring
lemma main_add (hc : c ∈ principal M k) (hd : d ∈ principal M k)
    (he : e ∈ principal M k) :
    main k c (d+e) = main k c d + main k c e := by
  obtain ⟨C,hC⟩ := principal_moderate hd
  obtain ⟨D,hD⟩ := principal_moderate he
  apply tendsto_nhds_unique (limits hc (Submodule.add_mem _ hd he))
  refine ((limits hc hd).add (limits hc he)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (heat_add hc.1 hd.1 he.1 hC hD ht).symm
lemma main_scale (hc : c ∈ principal M k) (hd : d ∈ principal M k) (z : ℂ) :
    main k c (z • d) = conj z * main k c d := by
  apply tendsto_nhds_unique (limits hc (Submodule.smul_mem _ z hd))
  exact ((limits hc hd).const_mul (conj z)).congr fun t => (heat_scale k c d z t).symm
def functional (hc : c ∈ principal M k) : unitPart M k →ₗ[ℂ] ℂ where
  toFun d := conj (main k c d.val)
  map_add' x y := by
    change conj (main k c (x.val+y.val)) = _
    rw [main_add hc x.property.1 y.property.1,map_add]
  map_smul' z x := by
    change conj (main k c (z • x.val)) = _
    rw [main_scale hc x.property.1,map_mul,starRingEnd_self_apply]
    rfl
end GLPrime.Registry.Operators
end
end
-- Pairing.Transfer
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
variable {t : ℝ}
lemma heat_symm (k : ℕ) (c d : ℕ → ℂ) (t : ℝ) :
    heat0 k c d t = conj (heat0 k d c t) := by
  rw [heat0,heat,heat0,heat,map_mul,map_pow,Complex.conj_ofReal,Complex.conj_tsum]
  apply congrArg ((t:ℂ)^k * ·)
  refine tsum_congr fun m => ?_
  simp only [lterm,map_mul,starRingEnd_self_apply,← Complex.exp_conj,
    map_neg,map_natCast,map_ofNat,Complex.conj_ofReal]
  ring
lemma heat_apply [NeZero p] (hc : Fourier c) (hd : Fourier d)
    (hm : Moderate k C (series c)) (ht : 0 < t) (χ : DirichletCharacter ℂ M) :
    heat0 k c (apply k p χ d) t =
      heat0 k c (thin p d) t + conj (χ p * (p:ℂ)^(k-1)) * heat0 k c (DM.stretch p d) t := by
  rw [heat_symm,heat_symm k c (thin p d),heat_symm k c (DM.stretch p d),← map_mul,← map_add]
  apply congrArg (conj : ℂ → ℂ)
  rw [heat0,heat,heat0,heat,heat0,heat,mul_left_comm (χ p * (p:ℂ)^(k-1)),← mul_add]
  apply congrArg ((t:ℂ)^k * ·)
  rw [← tsum_mul_left,← (hsumm (hd.thin p) hc hm ht).tsum_add
    ((hsumm (hd.stretch p) hc hm ht).mul_left _)]
  exact tsum_congr fun m => by simp [lterm,apply,add_mul,mul_assoc]
variable [NeZero p]
lemma heat_stretch (k : ℕ) (c d : ℕ → ℂ) (t : ℝ) :
    (p:ℂ)^k * heat0 k (DM.stretch p c) d t = heat0 k c (thin p d) (p*t) := by
  have hs : Function.support (lterm (DM.stretch p c) d t) ⊆ Set.range (fun m => p*m) := by
    intro m hm
    rcases em (p ∣ m) with ⟨i,hi⟩|h'
    · exact ⟨i,hi.symm⟩
    exact False.elim (hm (by simp [lterm,DM.stretch,h']))
  rw [heat0,heat,heat0,heat,← (mul_right_injective₀ (NeZero.ne p)).tsum_eq hs,
    Complex.ofReal_mul,Complex.ofReal_natCast,mul_pow,← mul_assoc]
  apply congrArg ((p:ℂ)^k * (t:ℂ)^k * ·)
  refine tsum_congr fun m => ?_
  simp only [lterm,thin,stretch_eq,Nat.cast_mul]
  ring_nf
lemma heat_pull (k : ℕ) (c d : ℕ → ℂ) (t : ℝ) :
    (p:ℂ)^k * heat0 k c (DM.stretch p d) t = heat0 k (thin p c) d (p*t) := by
  have hh := congrArg (conj : ℂ → ℂ) (heat_stretch (p:=p) k d c t)
  rw [map_mul,map_pow,map_natCast] at hh
  rw [heat_symm,hh,← heat_symm]
end GLPrime.Registry.Operators
end
end
-- Pairing.Adjoint
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
lemma adjoint_limit [NeZero n] (hk : 0 < k) (hc : Eigen k χ c) (hd : d ∈ nebSpace k χ)
    (hp : p.Prime) (h : p.Coprime M) (hr : Regular n k C d)
    (hl : Nice n k (lower p (series c))) (hu : Nice n k (raise p (series c))) :
    n * main k c (apply k p χ d) =
      (p:ℂ)^k * dot n k (raise p (series c)) (series d) +
      (conj (χ p)/p) * dot n k (lower p (series c)) (series d) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp₀ : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨_,hm⟩ := principal_moderate hc.mem.1.1
  have h₁ := (dot_limit hu hr.nice).comp (scale_tends hp')
  have h₂ := (dot_limit hl hr.nice).comp (up_tends hp.pos)
  apply tendsto_nhds_unique ((limits hc.mem.1.1 (preserve hd hk hp h).1.1).const_mul _)
  refine ((h₁.const_mul ((p:ℂ)^k)).add (h₂.const_mul (conj (χ p)/p))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have ht' := div_pos ht hp'
  have ht'' := mul_pos hp' ht
  simp only [Function.comp_apply,raise_axis hc.mem.1.1.1 hr.summ hr.bound n p ht',
    lower_axis hc.mem.1.1.1 hr.summ hr.bound hl hr.nice ht'']
  rw [heat_apply hc.mem.1.1.1 hr.summ hm ht,← heat_pull,mul_left_comm ((p:ℂ)^k),
    heat_stretch,mul_div_cancel₀ _ hp'.ne',map_mul,map_pow,map_natCast (starRingEnd ℂ)]
  have he : (p:ℂ)^k = p * (p:ℂ)^(k-1) := by rw [← pow_succ',Nat.sub_add_cancel hk]
  rw [he]
  field_simp
lemma adjoint_algebra {A B X Y t u : ℂ} (hp : p.Prime) (hk : 0 < k)
    (hu : u*conj u = 1) (h₁ : t*A = X + u * (p:ℂ)^(k-1) * Y)
    (h₂ : X = (u * (p:ℂ)^k) * Y)
    (h₃ : B = (p:ℂ)^k * Y + (conj u / p) * X) : u*B = t*A := by
  have hp₀ : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : (p:ℂ)^k = p * (p:ℂ)^(k-1) := by rw [← pow_succ',Nat.sub_add_cancel hk]
  rw [h₃,mul_add,← mul_assoc u,← h₂,← mul_assoc u,← mul_div_assoc,hu,h₁]
  congr 1
  rw [h₂,he]
  field_simp
end GLPrime.Registry.Operators
end
end
-- Pairing.Relations
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
theorem Eigen.adjoint (hc : Eigen k χ c) (hk : 2 ≤ k) (hd : d ∈ nebSpace k χ)
    (hp : p.Prime) (h : p.Coprime M) :
    main k c (apply k p χ d) = conj (c p) * main k c d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let n := p*M^2
  have : NeZero n := ⟨(mul_pos hp.pos (pow_pos (NeZero.pos M) 2)).ne'⟩
  have hn : M^2 ∣ n := dvd_mul_left _ _
  have h₀ : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hχ : ‖χ p‖ = 1 := χ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime _ _).mpr h).unit
  have hz := left_ne_zero_of_mul ((DM.conj_norm hχ).trans_ne one_ne_zero)
  have f := hc.form hk
  obtain ⟨C,hC⟩ := regular hc.mem.1.1 hn
  obtain ⟨D,hD⟩ := regular hd.1.1 hn
  have ha := hC.mono (le_max_left C D)
  have hb := hD.mono (le_max_right C D)
  have h₁ := dot_hecke f hp dvd_rfl ha hb
  have h₂ := dot_bridge f dvd_rfl (h.pow_right 2) dvd_rfl hb.nice (neb_rule hd)
    (by simp [neb])
  have h₃ := adjoint_limit (by omega) hc hd hp h hb (nice_lower f dvd_rfl) (nice_raise f dvd_rfl)
  rw [dot_main ha hb,up_nat] at h₁
  rw [up_nat] at h₂
  have he := adjoint_algebra hp (by omega) (DM.conj_norm hχ) h₁ h₂ h₃
  have ht := self_prime f hp (h.pow_right 2)
  rw [up_nat] at ht
  apply mul_left_cancel₀ h₀
  apply mul_left_cancel₀ hz
  rw [he]
  calc
    _ = (χ p * conj (c p)) * ((n:ℂ) * main k c d) := congrArg (· * _) ht
    _ = _ := by ring
theorem Eigen.distinct (hc : Eigen k χ c) (hd : Eigen k χ d) (hk : 2 ≤ k)
    (hne : c ≠ d) : main k c d = 0 := by
  by_contra hh
  apply hne
  apply hc.ext hd
  intro p hp h
  have ht := hc.adjoint hk hd.mem hp h
  rw [hd.eigen p hp h,main_scale hc.mem.1.1 hd.mem.1.1] at ht
  exact (starRingEnd ℂ).injective (mul_right_cancel₀ hh ht.symm)
lemma Eigen.diagonal (hc : Eigen k χ c) (hk : 2 ≤ k) : main k c c ≠ 0 :=
  main_nonzero (hc.form hk)
end GLPrime.Registry.Operators
end
end
-- Pairing.Orthogonal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
lemma different_character (hc : c ∈ nebSpace k χ) (hd : d ∈ nebSpace k ψ)
    (hne : χ ≠ ψ) : main k c d = 0 := by
  obtain ⟨C,hC⟩ := regular hc.1.1 dvd_rfl
  obtain ⟨D,hD⟩ := regular hd.1.1 dvd_rfl
  have ha := hC.mono (le_max_left C D)
  have hb := hD.mono (le_max_right C D)
  by_contra hn
  apply hne
  refine MulChar.ext fun g => ?_
  obtain ⟨G,ht,hx⟩ := DM.diamond (dvd_pow_self M (by decide : (2:ℕ) ≠ 0)) g
  have hh := dot_move ha.nice hb.nice ha.nice hb.nice G _
    (fun τ => dot_symm G τ ((neb_rule hc).apply G ht τ) ((neb_rule hd).apply G ht τ))
  rw [dot_main ha hb,neb,neb,hx] at hh
  have h₀ : ((M^2:ℕ):ℂ) * main k c d ≠ 0 := mul_ne_zero (by exact_mod_cast NeZero.ne _) hn
  have ho := mul_right_cancel₀ h₀ ((one_mul _).trans hh)
  exact mul_right_cancel₀ (right_ne_zero_of_mul
    ((DM.conj_norm (ψ.unit_norm_eq_one g)).trans_ne one_ne_zero))
    (ho.symm.trans (DM.conj_norm (ψ.unit_norm_eq_one g)).symm)
structure Packet (M k : ℕ) [NeZero M] where
  char : DirichletCharacter ℂ M
  seq : ℕ → ℂ
  eigen : Eigen k char seq
namespace Packet
def vector (a : Packet M k) : unitPart M k := ⟨a.seq,a.eigen.mem.1⟩
def form (a : Packet M k) : unitPart M k →ₗ[ℂ] ℂ := functional a.eigen.mem.1.1
lemma self (hk : 2 ≤ k) (a : Packet M k) : a.form a.vector ≠ 0 :=
  (map_ne_zero (starRingEnd ℂ)).mpr (a.eigen.diagonal hk)
lemma away (hk : 2 ≤ k) {a b : Packet M k} (hn : a ≠ b) : a.form b.vector = 0 := by
  rcases a with ⟨χ,c,hc⟩
  rcases b with ⟨ψ,d,hd⟩
  change conj (main k c d) = 0
  by_cases h : χ = ψ
  · subst ψ
    rw [hc.distinct hd hk (by rintro rfl; exact hn rfl),map_zero]
  rw [different_character hc.mem hd.mem h,map_zero]
end Packet
end GLPrime.Registry.Operators
end
end
-- Pairing.Annihilator
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
def kernel (k : ℕ) (χ : DirichletCharacter ℂ M) : Submodule ℂ (nebSpace k χ) := {
  carrier := {x | ∀ c : ℕ → ℂ, Eigen k χ c → main k c x.val = 0}
  zero_mem' := by
    intro c hc
    simpa using main_scale hc.mem.1.1 hc.mem.1.1 0
  , add_mem' := by
    intro x y hx hy c hc
    rw [Submodule.coe_add,main_add hc.mem.1.1 x.property.1.1 y.property.1.1,
      hx _ hc,hy _ hc,add_zero]
  smul_mem' := by
    intro z x hx c hc
    rw [Submodule.coe_smul_of_tower,main_scale hc.mem.1.1 x.property.1.1,hx _ hc,mul_zero]
}
lemma kernel_zero (hM : 5 ≤ M) (hk : 2 ≤ k) (χ : DirichletCharacter ℂ M) :
    kernel k χ = ⊥ := by
  have hs : Invariant (action (show 0 < k by omega) χ) (kernel k χ) := by
    intro p x hx c hc
    change main k c (apply k p.val χ x.val) = 0
    rw [hc.adjoint hk x.property p.property.1 p.property.2,hx _ hc,mul_zero]
  by_contra hn
  obtain ⟨a,ha,h⟩ := invariant_eigen hM _ hs hn
  exact h.diagonal hk (ha _ h)
namespace Packet
lemma independent (M : ℕ) [NeZero M] (hk : 2 ≤ k) :
    LinearIndependent ℂ (vector (M:=M) (k:=k)) := by
  rw [linearIndependent_iff']
  intro S z hz a ha
  have hh := congrArg a.form hz
  rw [map_sum,map_zero,sum_eq_single_of_mem a ha] at hh
  · rw [map_smul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right (a.self hk)
  intro b _ hb
  rw [map_smul,away hk (Ne.symm hb),smul_zero]
lemma finite (hM : 5 ≤ M) (hk : 2 ≤ k) : Finite (Packet M k) := by
  have := unitPart_finite hM k
  exact (independent M hk).finite
def part (χ : DirichletCharacter ℂ M) (x : unitPart M k) : unitPart M k :=
  ⟨_,(component_mem x.property χ).1⟩
lemma part_sum (x : unitPart M k) :
    ∑ χ : DirichletCharacter ℂ M, part χ x = (M.totient:ℂ) • x := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact component_sum x.property
lemma part_zero (a : Packet M k) (x : unitPart M k) (hx : a.form x = 0) :
    a.form (part a.char x) = 0 := by
  have hh := congrArg a.form (part_sum x)
  rw [map_sum,map_smul,hx,smul_zero,sum_eq_single a.char] at hh
  · exact hh
  · intro ψ _ hψ
    exact (congrArg (conj : ℂ → ℂ) (different_character a.eigen.mem (component_mem x.property ψ)
      hψ.symm)).trans (map_zero _)
  simp
theorem separates (hM : 5 ≤ M) (hk : 2 ≤ k) {x : unitPart M k}
    (hx : ∀ a : Packet M k, a.form x = 0) : x = 0 := by
  have hχ (χ : DirichletCharacter ℂ M) : part χ x = 0 := by
    let y : nebSpace k χ := ⟨_, component_mem x.property χ⟩
    have hy : y ∈ kernel k χ := by
      intro c hc
      apply (starRingEnd ℂ).injective
      rw [map_zero]
      exact part_zero ⟨χ,c,hc⟩ x (hx _)
    rw [kernel_zero hM hk] at hy
    exact Subtype.ext (congrArg (fun t : nebSpace k χ => t.val) (show y = 0 from hy))
  have ht := part_sum x
  simp only [hχ,sum_const_zero] at ht
  exact (smul_eq_zero.mp ht.symm).resolve_left
    (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos M)).ne')
end Packet
end GLPrime.Registry.Operators
end
end
-- Pairing.Basis
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
namespace Packet
lemma spans (hM : 5 ≤ M) (hk : 2 ≤ k) :
    ⊤ ≤ Submodule.span ℂ (Set.range (vector (M:=M) (k:=k))) := by
  have := unitPart_finite hM k
  have := finite hM hk
  let _ := Fintype.ofFinite (Packet M k)
  have h : Function.Injective (LinearMap.pi (form (M:=M) (k:=k))) := by
    intro x y he
    apply sub_eq_zero.mp
    apply separates hM hk
    intro a
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun he a)
  have he := LinearMap.finrank_le_finrank_of_injective h
  rw [Module.finrank_pi] at he
  apply le_of_eq
  symm
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (independent M hk)]
  exact le_antisymm (independent M hk).fintype_card_le_finrank he
def basis (hM : 5 ≤ M) (hk : 2 ≤ k) : Module.Basis (Packet M k) ℂ (unitPart M k) :=
  Module.Basis.mk (independent M hk) (spans hM hk)
lemma basis_val (hM : 5 ≤ M) (hk : 2 ≤ k) (a : Packet M k) :
    basis hM hk a = a.vector := by simp [basis]
def twist (hs : ψ^2 = 1) (a : Packet M k) : Packet M k :=
  ⟨a.char,DM.twist a.seq ψ,a.eigen.twist hs⟩
lemma twist_vector (hs : ψ^2 = 1) (a : Packet M k) :
    twister ψ k a.vector = (a.twist hs).vector := Subtype.ext (twister_val _ _)
lemma twisted_basis (hM : 5 ≤ M) (hk : 2 ≤ k) (hs : ψ^2 = 1) (a : Packet M k) :
    twister ψ k (basis hM hk a) = basis hM hk (a.twist hs) := by
  rw [basis_val,basis_val,twist_vector hs]
lemma fixed_iff (hs : ψ^2 = 1) (a : Packet M k) :
    a.twist hs = a ↔ DM.twist a.seq ψ = a.seq := by
  constructor
  · intro h
    exact congrArg seq h
  rcases a with ⟨χ,c,hc⟩
  change DM.twist c ψ = c → _
  intro h
  unfold twist
  simp only
  congr
end Packet
end GLPrime.Registry.Operators
end
end
-- Pairing.Fixed
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
def FixedPackets (k : ℕ) (ψ : DirichletCharacter ℂ M) :=
  {a : Packet M k // DM.twist a.seq ψ = a.seq}
lemma fixed_finite (hM : 5 ≤ M) (hk : 2 ≤ k) (ψ : DirichletCharacter ℂ M) :
    Finite (FixedPackets k ψ) := by
  have := Packet.finite hM hk
  unfold FixedPackets
  infer_instance
theorem trace_twister (hM : 5 ≤ M) (hk : 2 ≤ k) (hs : ψ^2 = 1) :
    LinearMap.trace ℂ _ (twister ψ k) = (Nat.card (FixedPackets k ψ):ℂ) := by
  have := Packet.finite hM hk
  let _ := Fintype.ofFinite (Packet M k)
  rw [LinearMap.trace_eq_matrix_trace ℂ (Packet.basis hM hk)]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,
    Packet.twisted_basis hM hk hs,Module.Basis.repr_self,Finsupp.single_apply,Packet.fixed_iff]
  unfold FixedPackets
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [Finset.sum_boole]
theorem count_packets {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Atlas M ι)
    (hM : 5 ≤ M) (hk : 2 ≤ k) (hs : ψ^2 = 1) :
    ‖C.rankSum k ψ‖ = Nat.card (FixedPackets k ψ) := by
  rw [← C.twist_trace ψ hM k,trace_twister hM hk hs,Complex.norm_natCast]
omit [NeZero M] in
lemma change_square {N : ℕ} {φ : DirichletCharacter ℂ N} (h : N ∣ M) (hs : φ^2 = 1) :
    φ.changeLevel h ^ 2 = 1 := by rw [← map_pow,hs,map_one]
end GLPrime.Registry.Operators
end
end
-- Classification.Correspondence
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {B : ℝ}
open Operators
variable [NeZero M] {χ : DirichletCharacter ℂ M}
variable (r : Ray (O.modIdeal M) e l)
variable (he : O.Oriented e) (h : N ∣ M) (hl : 0 < l)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hn : ψ ≠ 1)
include he h hl hψ hs ho in
lemma Ray.eigen :
    Eigen (l+1) (Ray.neb O r ψ h) (weightSum r.value) :=
  eigen_of_form (Ray.form O r he h hl hψ hs ho) (fun _ => Ray.vanish O r h)
include he h hl hψ hs ho in
lemma Ray.invariant : DM.twist (weightSum r.value) (ψ.changeLevel h) = weightSum r.value := by
  refine (Ray.eigen O r he h hl hψ hs ho).fixed (change_square h hs) ?_
  intro p hp hc
  have hh : ψ.changeLevel h p = ψ p := by
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ h hc.isCoprime
  rw [hh]
  by_cases hv : ψ p = 1
  · rw [hv,mul_one]
  rw [Ray.supported O r h hψ hs ho hp hc hv,zero_mul]
def thetaMap (he : O.Oriented e) (h : N ∣ M) (hl : 0 < l)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (x : Labels (O.modIdeal M) e l) : FixedPackets (l+1) (ψ.changeLevel h) :=
  let r := buildRay (O.emb_inj e) hl x
  ⟨⟨_,_,Ray.eigen O r he h hl hψ hs ho⟩,Ray.invariant O r he h hl hψ hs ho⟩
include hn in
theorem theta_bijective (hM : 5 ≤ M) (ht : N * 3 ∣ M) :
    Function.Bijective (thetaMap O he h hl hψ hs ho) := by
  have hk : 2 ≤ l+1 := by omega
  have := fixed_finite hM hk (ψ.changeLevel h)
  rw [Nat.bijective_iff_injective_and_card]
  constructor
  · intro x y hxy
    exact theta_injective O (O.emb_inj e) hl (O.mod_ne (NeZero.pos M) h)
      (O.big_mod ht) hψ hs ho
      (congrArg (fun f : FixedPackets (l+1) (ψ.changeLevel h) => f.val.seq) hxy)
  obtain ⟨ι,⟨_⟩,⟨C⟩⟩ := atlas_exists hM
  have hh := count_packets C hM hk (change_square h hs)
  rw [Nat.cast_add,Nat.cast_one,C.trace_count O e l ht hψ hs ho hn hM hl] at hh
  exact_mod_cast hh
include hn hψ hs in
theorem fixed_odd (hM : 5 ≤ M) (hk : 2 ≤ k) (a : FixedPackets k (ψ.changeLevel h)) :
    ψ.Odd := by
  rcases ψ.even_or_odd with h'|h'
  · obtain ⟨ι,⟨_⟩,⟨C⟩⟩ := atlas_exists hM
    have hh := count_packets C hM hk (change_square h hs)
    rw [C.even_zero h hψ hs h' hn hM (by exact_mod_cast hk),norm_zero] at hh
    have hpos := Nat.card_pos_iff.mpr
      (show Nonempty (FixedPackets k (ψ.changeLevel h)) ∧ Finite _ from
        ⟨⟨a⟩,fixed_finite hM hk (ψ.changeLevel h)⟩)
    exact False.elim (hpos.ne (by exact_mod_cast hh))
  exact h'
end GLPrime.Registry
end
end
-- Classification.Theorem
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {B : ℝ}
open Operators
variable [NeZero M] {χ : DirichletCharacter ℂ M}
variable (r : Ray (O.modIdeal M) e l)
variable (he : O.Oriented e) (h : N ∣ M) (hl : 0 < l)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hn : ψ ≠ 1)
open GLPrime.Line
open HolShift (absolute)
def SplitModel (M k : ℕ) (ψ : DirichletCharacter ℂ N) (c : ℕ → ℂ) : Prop :=
  AtCusps k M c ∧
  ∀ m : ℕ, 0 < m → ∃ (φ : DirichletCharacter ℂ (M^2)) (d : ℕ → ℂ),
    OGP.Form (M^2) (Dihedral.weight k m) φ d ∧ ∀ p : ℕ, p.Prime → p.Coprime M →
      normalized (Dihedral.weight k m) d p =
      if ψ p = 1 then ↑(2 * Real.cos (m*CM.angle (absolute k c p))) else 0
include he h hl hψ hs ho in
lemma Ray.model : SplitModel M (l+1) ψ (weightSum r.value) := by
  refine ⟨Ray.all_cusps O r he h hl hψ hs ho,fun m hm => ?_⟩
  rw [Dihedral.weight,Nat.add_sub_cancel]
  exact ⟨_,_,Ray.form O (Ray.derived O r h hm) he h (by positivity) hψ hs ho,
    fun p hp hc => Ray.mode O r h hm hp hc hψ hs ho⟩
include hψ hs hn in
theorem model_of_fixed (hM : 5 ≤ M) (ht : N*3 ∣ M) (hl : 0 < l)
    (a : FixedPackets (l+1) (ψ.changeLevel h)) : SplitModel M (l+1) ψ a.val.seq := by
  have ho := fixed_odd h hψ hs hn hM (by omega) a
  obtain ⟨K,_,_,⟨O⟩⟩ := order_exists (fundamental hψ hs ho)
  obtain ⟨e,he⟩ := O.orientation
  obtain ⟨x,rfl⟩ := (theta_bijective O he h hl hψ hs ho hn hM ht).2 a
  exact Ray.model O (buildRay (O.emb_inj e) hl x) he h hl hψ hs ho
include hψ hs hn in
theorem model_of_eigen (hM : 5 ≤ M) (ht : N*3 ∣ M) (hk : 2 ≤ k)
    (hc : Eigen k χ c) (htw : ∀ p : ℕ, p.Prime → p.Coprime M → c p * ψ p = c p) :
    SplitModel M k ψ c := by
  cases k with
  | zero => omega
  | succ l =>
    have hd := dvd_trans (dvd_mul_right _ _) ht
    have hh := hc.fixed (change_square hd hs) (by
      intro p hp h
      have hu : ψ.changeLevel hd p = ψ p := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd h.isCoprime
      rw [hu];exact htw _ hp h)
    exact model_of_fixed hd hψ hs hn hM ht (by omega : 0 < l) ⟨⟨_,_,hc⟩,hh⟩
end GLPrime.Registry
end
end
-- Classification.Prepare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM Operators GLPrime.Dihedral GLPrime.Mass
variable {M q f p t : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {Q : Quad f}
lemma eigen_at_level [NeZero N] (hf : Form N k χ a)
    (hu : ∀ n : ℕ, ¬ n.Coprime N → a n = 0) : Eigen k χ a := by
  obtain ⟨_,_,hb⟩ := hf.bound
  refine ⟨neb_of hf.summ (by have := hf.weight;omega) hb hu ?_,hf.one,fun p hp _ => ?_⟩
  · intro u v w d h hw z hz
    have hn : N ∣ N^2 := dvd_pow_self _ (by decide)
    exact hf.modular _ _ _ _ h ((show (N:ℤ) ∣ (N^2:ℕ) by exact_mod_cast hn).trans hw) _ hz
  funext n
  exact (at_all hf hp n).symm
lemma remove_bad (a : ℕ → ℂ) (h : ¬ n.Coprime q) : Exclude.remove q a n = 0 := by
  rw [Exclude.remove,DM.twist,MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h),
    mul_zero]
lemma removed_eigen [NeZero q] [NeZero N] (hf : Form N k χ a) (h : N ∣ q) :
    Eigen k (Exclude.neu q χ) (Exclude.remove (N*q^2) a) := by
  have he : Exclude.remove (N*q^2) a = Exclude.remove q a := by
    funext n
    by_cases hn : n.Coprime q
    · rw [Exclude.value _ ((hn.of_dvd_right h).mul_right (hn.pow_right 2)),Exclude.value _ hn]
    rw [remove_bad _ hn,remove_bad _ (fun ht => hn
      (ht.of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)))]
  refine eigen_at_level (by rw [he]; exact Exclude.form hf) (fun _ => remove_bad _)
lemma reserve (hN : 0 < N) (hf : 0 < f) (t : ℕ) :
    ∃ q : ℕ, 0 < q ∧ N ∣ q ∧ 5 ≤ N*q^2 ∧ f*3 ∣ N*q^2 ∧
      ∀ p : ℕ, p.Prime → p.Coprime (N*q^2) → t < p := by
  let q := 5 * (N*(f*3)*t.factorial)
  have hq : 0 < q := by unfold q; positivity
  have hd : q ∣ N*q^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have h₁ : 5 ∣ q := dvd_mul_right _ _
  have h₂ : N*(f*3) ∣ q := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have h₃ : t.factorial ∣ q := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  refine ⟨q,hq,(dvd_mul_right _ _).trans h₂,
    Nat.le_of_dvd (by positivity) (h₁.trans hd),
    ((dvd_mul_left _ _).trans h₂).trans hd,fun p hp h => ?_⟩
  contrapose! h
  exact mt hp.coprime_iff_not_dvd.mp (not_not.mpr ((Nat.dvd_factorial hp.pos h).trans
    (h₃.trans hd)))
end GLPrime.Registry
end
end
-- Classification.Dihedral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM Operators GLPrime.Dihedral GLPrime.Mass
variable {M q f p t : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {Q : Quad f}
lemma primitive_square [NeZero f] (Q : Quad f) : Q.ψ.primitiveCharacter^2 = 1 := by
  apply DirichletCharacter.changeLevel_injective Q.ψ.conductor_dvd_level
  rw [map_pow,Q.ψ.changeLevel_primitiveCharacter,Q.order,map_one]
lemma primitive_ne (Q : Quad f) : Q.ψ.primitiveCharacter ≠ 1 := by
  intro he
  apply Q.nontrivial
  exact Q.ψ.changeLevel_primitiveCharacter.symm.trans (by rw [he,map_one])
lemma primitive_sigma (Q : Quad f) (h : p.Coprime f) :
    Q.ψ.primitiveCharacter p = 1 ↔ Q.sigma p := by
  have hh : Q.ψ.primitiveCharacter p = Q.ψ p := by
    simpa using Q.ψ.primitiveCharacter_apply_of_isCoprime h.isCoprime
  rw [hh,Quad.sigma,Quad.label,ite_eq_left h]
  split <;> simp_all
theorem model (hf : Form N k χ a) (hs : Q.Supports a) :
    ∃ M : ℕ, 0 < M ∧ f ∣ M ∧
      SplitModel M k Q.ψ.primitiveCharacter (Exclude.remove M a) := by
  have : NeZero f := ⟨Q.pos.ne'⟩
  have : NeZero N := ⟨hf.level.ne'⟩
  have : NeZero Q.ψ.conductor := ⟨Q.ψ.conductor_ne_zero⟩
  obtain ⟨t,ht⟩ := hs
  obtain ⟨q,hq,hN,hM,hd,hp⟩ := reserve hf.level Q.pos t
  have : NeZero q := ⟨hq.ne'⟩
  have h₁ := (dvd_mul_right _ _).trans hd
  have h₂ := (Nat.mul_dvd_mul Q.ψ.conductor_dvd_level (dvd_refl 3)).trans hd
  refine ⟨N*q^2,by positivity,h₁,model_of_eigen Q.ψ.primitiveCharacter_isPrimitive
    (primitive_square Q) (primitive_ne Q) hM h₂ hf.weight (removed_eigen hf hN) ?_⟩
  intro p hpr hc
  rw [Exclude.value _ hc]
  by_cases hσ : Q.sigma p
  · rw [(primitive_sigma Q (hc.of_dvd_right h₁)).mpr hσ,mul_one]
  rw [ht _ (hp _ hpr hc) hpr hσ,zero_mul]
theorem cusps : Dihedral.Cusps := by
  intro N k χ a hf f Q hs
  obtain ⟨M,hM,_,hh⟩ := model hf hs
  exact ⟨M,hM,hh.1⟩
theorem localCM : Dihedral.LocalCM := cusps.localCM
theorem lifts : Dihedral.Lifts := by
  intro N k χ a hf f Q hs
  obtain ⟨M,hM,hd,hh⟩ := model hf hs
  refine ⟨M^2,M,pow_pos hM _,fun m hm => ?_⟩
  obtain ⟨φ,d,hf',hp⟩ := hh.2 m hm
  refine ⟨φ,d,hf',fun p hpr ht => ?_⟩
  have hc : p.Coprime M := hpr.coprime_iff_not_dvd.mpr (fun h =>
    (not_le.mpr ht) (Nat.le_of_dvd hM h))
  rw [hp p hpr hc,Dihedral.labels,Line.CM.lift,Line.CM.modes,HolShift.absolute,normalized,
    Exclude.value _ hc]
  by_cases hv : Q.sigma p <;>
    simp [primitive_sigma Q (hc.of_dvd_right hd),hpr,hv,HolShift.absolute,normalized]
end GLPrime.Registry
end
end
-- Classification.Branches
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP HolShift GLPrime.Local
variable {M q p : ℕ} {c d : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {x y : ℂ}
lemma same_cm (hc : HasCM c) (h : ∀ n : ℕ, ¬ p ∣ n → d n = c n) (hp : p.Prime) :
    HasCM d := by
  obtain ⟨q,hq,ψ,hψ,hs,t,ht⟩ := hc
  refine ⟨q,hq,ψ,hψ,hs,t+p+1,fun n hn hpr => ?_⟩
  have hh : ¬p ∣ n := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp hpr).mp h; omega
  rw [h _ hh,ht _ (by omega) hpr]
lemma cm_root (f : Form N k χ c) (hc : HasCM c) (hp : p.Prime) (hd : ¬p ∣ N)
    (he : x+y = c p) (hv : x*y = χ p*(p:ℂ)^(k-1)) : ‖x‖ = root k p := by
  have h := hp.coprime_iff_not_dvd.mpr hd
  refine unit_root (χ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime _ _).mpr h).unit)
    (root_pos k hp) ?_ (by rw [root_cast];exact hv) ?_
  · rw [he]
    exact OGP.Model.self_dual f hp h
  rw [he,← abs_mul_root f.weight hp]
  exact mul_le_mul_of_nonneg_right (localCM N k χ c f hc p hp hd) (root_pos k hp).le
theorem cm_local (f : Form N k χ c) (hc : HasCM c) (hp : p.Prime) (j : ℕ) :
    absolute k c (p^j) ≤ j+1 := by
  by_cases hd : p ∣ N
  · apply ramified_local f hp hd
    by_contra! ha
    obtain ⟨M,_,ht,ψ,b,β,g,hh,he,hv⟩ := descend_large f hp hd ha
    have hr := cm_root g (same_cm hc hh hp) hp (hp.coprime_iff_not_dvd.mp ht) he hv
    rw [← abs_mul_root f.weight hp] at hr
    exact (lt_mul_of_one_lt_left (root_pos k hp) ha).ne hr.symm
  obtain ⟨⟨x,y⟩,he,hv⟩ := RamanujanPeterssonGeneral.exists_roots (χ p) (c p) ((p:ℂ)^(k-1))
  have ht := f.good_power hp he hv (cm_root f hc hp hd he hv).le (cm_root f hc hp hd
    ((add_comm _ _).trans he) ((mul_comm _ _).trans hv)).le (root_sq k p) j
  exact le_of_sq_le_sq ht (by positivity)
end GLPrime.Registry
end
end
-- Typical.Hyperbola
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.Mean
variable {z : ℂ} {x y B C : ℝ} {s t q a b m n p d : ℕ}
lemma nested (s : ℕ) (hm : 0 < m) (f : ℕ → ℂ) :
    (∑ n ∈ Ioc 0 s, if m*n ≤ s then f n else 0) = ∑ n ∈ Ioc 0 (s/m), f n := by
  rw [← sum_filter]
  apply sum_congr _ fun _ _ => rfl
  ext n
  rw [mem_filter,mem_Ioc,mem_Ioc,Nat.le_div_iff_mul_le hm,mul_comm n]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(Nat.le_mul_of_pos_left n hm).trans h.2⟩,h.2⟩⟩
end GLPrime.Law.Mean
end
end
-- Mertens.Abel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Mertens
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open OGP.Model OGP.Gain.Pairs
open Real (log exp)
variable {C K X A Y B σ δ : ℝ} {v : ℕ → ℂ} {F : ℂ → ℂ}
def abscissa (X : ℝ) := 1+1/log X
lemma abscissa_le (hl : 1 ≤ log X) : abscissa X ≤ 2 := by
  unfold abscissa
  linarith [(div_le_self (by norm_num : (0:ℝ) ≤ 1) hl)]
lemma abscissa_gt (hl : 1 ≤ log X) : 1 < abscissa X := by
  have := zero_lt_one.trans_le hl
  exact lt_add_of_pos_right _ (by positivity)
lemma discrepancy (hy : 0 < Y) (hm : 0 < X) (hl : 1 ≤ log X) (hy' : 1 ≤ Y) :
    |1/Y^(abscissa X) - if Y ≤ X then 1/Y else 0| ≤
      exp 1/log X * (log Y/Y^(abscissa X)) := by
  have hx := zero_lt_one.trans_le hl
  have he := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)
  have hb := Real.log_nonneg hy'
  split
  next hh =>
    have hs : Y ≤ Y^abscissa X := Real.self_le_rpow_of_one_le hy' (abscissa_gt hl).le
    have hd := Real.log_le_log hy hh
    rw [abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le hy hs)),neg_sub]
    have hv : Y^(abscissa X) = Y * exp (log Y/log X) := by
      rw [abscissa,Real.rpow_add hy,Real.rpow_one,Real.rpow_def_of_pos hy,mul_one_div]
    have ht : exp (log Y/log X)-1 ≤ exp 1 * (log Y/log X) := by
      have hi := Real.add_one_le_exp (-(log Y/log X))
      rw [Real.exp_neg] at hi
      rw [← one_div] at hi
      have hj := (le_div_iff₀ (Real.exp_pos _)).mp hi
      have hu := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((div_le_one hx).mpr hd))
        (div_nonneg hb hx.le)
      linarith
    rw [hv]
    field_simp at ht ⊢
    linarith
  next hh =>
    have hd := Real.log_le_log hm (le_of_not_ge hh)
    rw [sub_zero,abs_of_nonneg (by positivity)]
    field_simp
    nlinarith
def approx (v : ℕ → ℂ) (X : ℝ) (n : ℕ) :=
  if n ∈ primes X then (v n).re/n else 0
lemma approx_sum (v : ℕ → ℂ) (X : ℝ) :
    HasSum (approx v X) (unionMass (fun n => (v n).re) (primes X)) := by
  have he : HasSum (approx v X) (∑ n ∈ primes X, approx v X n) :=
    hasSum_sum_of_ne_finset_zero (f:=approx v X) (s:=primes X)
      (fun n hn => by simp [approx,hn])
  have hh : ∑ n ∈ primes X, approx v X n = unionMass (fun n => (v n).re) (primes X) :=
    sum_congr rfl fun n hn => ite_eq_left hn
  exact hh ▸ he
end GLPrime.Eisen.Quartic.Mertens
end
end
-- Smooth.Gaussian
section
namespace GLPrime.Smooth
open MeasureTheory Complex Filter
noncomputable section
def wave (v u : ℝ) : ℂ := cexp ((v:ℂ)*I*u)
def gauss (u : ℝ) : ℝ := Real.exp (-(1/2)*u^2)
def mass := ∫ u : ℝ, gauss u
theorem wave_norm (v u : ℝ) : ‖wave v u‖ = 1 := by simp [wave,norm_exp]
theorem gauss_pos (u : ℝ) : 0 < gauss u := Real.exp_pos _
theorem gauss_int : Integrable gauss := integrable_exp_neg_mul_sq (by norm_num)
theorem mass_pos : 0 < mass := by
  unfold mass gauss
  rw [integral_gaussian]
  positivity
def majorant (k : ℕ) (u : ℝ) := (1+|u|)^k * gauss u
theorem majorant_int (k : ℕ) : Integrable (majorant k) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)
    (show -1 < (k:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k])).norm
  have h₀ : Integrable (fun u : ℝ => |u|^k * gauss u) := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_mul,abs_pow,Real.abs_exp,gauss] using h
  apply ((gauss_int.add h₀).const_mul (2^k:ℝ)).mono'
    (show Continuous (majorant k) by unfold majorant gauss; fun_prop).aestronglyMeasurable
  filter_upwards with u
  change ‖(1+|u|)^k*gauss u‖ ≤ 2^k * (gauss u + |u|^k*gauss u)
  have hg := gauss_pos u
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← one_add_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hg.le
  rcases le_total |u| 1 with hu|hu
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+|u| ≤ 2) k).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  · apply le_trans (pow_le_pow_left₀ (by positivity) (by linarith : 1+|u| ≤ 2*|u|) k)
    rw [mul_pow]
    gcongr
    linarith
theorem majorant_nonneg (k : ℕ) (u : ℝ) : 0 ≤ majorant k u :=
  mul_nonneg (by positivity) (gauss_pos _).le
theorem gauss_transform (v : ℝ) :
    (∫ u : ℝ, (gauss u:ℂ) * wave v u) = (mass:ℂ) * gauss v := by
  have h (v : ℝ) : (∫ u : ℝ, (gauss u:ℂ)*wave v u) =
      (Real.pi / (1/2:ℂ))^(1/2:ℂ) * (gauss v:ℂ) := by
    have he := integral_cexp_quadratic (b := -(1/2:ℂ)) (by norm_num) ((v:ℂ)*I) 0
    rw [neg_neg] at he
    refine Eq.trans ?_ (he.trans ?_)
    · apply integral_congr_ae
      filter_upwards with u
      simp only [gauss,wave,ofReal_exp,ofReal_mul,ofReal_pow,ofReal_neg,ofReal_div,
        ofReal_one,ofReal_ofNat,add_zero,exp_add]
    · unfold gauss
      rw [ofReal_exp,ofReal_mul,ofReal_neg,ofReal_div,ofReal_one,ofReal_ofNat,ofReal_pow,
        mul_pow,I_sq]
      congr 2
      ring
  have hz := h 0
  have e : (Real.pi / (1/2:ℂ))^(1/2:ℂ) = (mass:ℂ) := by
    simpa only [wave,ofReal_zero,zero_mul,exp_zero,mul_one,show gauss 0 = 1 by simp [gauss],
      ofReal_one,integral_complex_ofReal,mass] using hz.symm
  rw [h,e]
end
end GLPrime.Smooth
end
-- Smooth.GaussianStrip
section
namespace GLPrime.Smooth.Smoothed
open Complex MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section
def line (σ u : ℝ) : ℂ := ↑σ + ↑u*I
@[simp] theorem line_re (σ u : ℝ) : (line σ u).re = σ := by simp [line]
@[simp] theorem line_im (σ u : ℝ) : (line σ u).im = u := by simp [line]
theorem line_cont (σ : ℝ) : Continuous (line σ) := by unfold line; fun_prop
theorem majorant_limit (k : ℕ) : Tendsto (majorant k) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1+x) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  apply squeeze_zero_norm' (a:=fun x : ℝ => (1+x)^k * Real.exp (-(1+x))) _
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp h)
  filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (majorant_nonneg k x),majorant,abs_of_pos (by linarith : 0 < x)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
theorem majorant_even (k : ℕ) (u : ℝ) : majorant k (-u) = majorant k u := by
  simp only [majorant,gauss,abs_neg,neg_sq]
def verticalInt (F : ℂ → ℂ) (σ : ℝ) := ∫ u : ℝ, F (line σ u)
theorem contour {F : ℂ → ℂ} {a b C : ℝ} {k : ℕ}
    (hd : ∀ z : ℂ, z.re ∈ uIcc a b → DifferentiableAt ℂ F z)
    (hg : ∀ z : ℂ, z.re ∈ uIcc a b → ‖F z‖ ≤ C * majorant k z.im) :
    verticalInt F a = verticalInt F b := by
  have hi (x : ℝ) (hx : x ∈ uIcc a b) : Integrable (fun u => F (line x u)) := by
    have hc : Continuous (fun u => F (line x u)) := continuous_iff_continuousAt.mpr fun u =>
      (hd _ (by simpa)).continuousAt.comp (line_cont x).continuousAt
    exact ((majorant_int k).const_mul C).mono' hc.aestronglyMeasurable
      (.of_forall fun u => by simpa using hg (line x u) (by simpa))
  let J (u : ℝ) := ∫ x in a..b, F (line x u)
  have hj (u : ℝ) : ‖J u‖ ≤ C * majorant k u * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    simpa using hg (line x u) (by simpa using (uIoc_subset_uIcc hx))
  have hm : Tendsto (fun u => C * majorant k u * |b-a|) atTop (𝓝 0) := by
    simpa using ((majorant_limit k).const_mul C).mul_const |b-a|
  have hplus := squeeze_zero_norm' (Eventually.of_forall hj) hm
  have hminus := squeeze_zero_norm' (f := fun u => J (-u))
    (Eventually.of_forall (fun u => by simpa only [majorant_even] using hj (-u))) hm
  have ht (x : ℝ) (hx : x ∈ uIcc a b) :=
    (intervalIntegral_tendsto_integral (hi x hx) tendsto_neg_atTop_atBot
      (tendsto_id (α:=ℝ))).const_mul I
  have h := (((hminus.sub hplus).add (ht b right_mem_uIcc)).sub (ht a left_mem_uIcc))
  have e (u : ℝ) :
      J (-u) - J u + I * (∫ y in -u..u, F (line b y)) - I * (∫ y in -u..u, F (line a y)) = 0 :=
    integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a,-u⟩ ⟨b,u⟩
      fun z hz => (hd z hz.1).differentiableWithinAt
  have eq := tendsto_nhds_unique (h.congr' (.of_forall e)) tendsto_const_nhds
  rw [sub_zero,zero_add,sub_eq_zero] at eq
  exact (mul_left_cancel₀ I_ne_zero eq).symm
end
end GLPrime.Smooth.Smoothed
end
