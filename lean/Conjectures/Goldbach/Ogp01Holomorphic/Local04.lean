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
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- Registry.Independent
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
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
variable [NeZero N]
def slotDegree (N : ℕ) (ν : ι → ℤ) (t : ℤ) (i : Slots N ν t) :
    ℤ := ν i.1 - N*i.2.val
omit [Fintype ι] [DecidableEq ι] in
lemma degree_unique (i : ι) (m n : Fin (qty N t (ν i)))
    (he : slotDegree N ν t ⟨i,m⟩ = slotDegree N ν t ⟨i,n⟩) : m = n := by
  have hn : (N:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  change ν i - (N:ℤ)*m.val = ν i - N*n.val at he
  have ht : (m.val:ℤ) = n.val := mul_left_cancel₀ hn (sub_right_injective he)
  exact Fin.ext (by exact_mod_cast ht)
lemma Optimal.independent (h : Optimal ρ l U ν L) (t : ℤ) :
    LinearIndependent ℂ (terms N ν U t) := by
  rw [Fintype.linearIndependent_iff]
  intro c he j
  by_contra hj
  let I := univ.filter (fun i => c i ≠ 0)
  let D := slotDegree N ν t
  obtain ⟨r,hr,hx⟩ := I.exists_min_image D ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let b (i : Slots N ν t) := if D r = D i then c i else 0
  have ht (i : Slots N ν t) (k : ι) :
      Leading N (D r) (fun τ => c i * terms N ν U t i τ k) (b i * L i.1 k) := by
    by_cases hc : c i = 0
    · simpa [hc,b] using Leading.void N (D r)
    have ha : Lead N (D i) (terms N ν U t i) (L i.1) :=
      power_lead (h.lead _) _
    rcases (hx i (mem_filter.mpr ⟨mem_univ _,hc⟩)).eq_or_lt with hi|hi
    · simp only [b,hi,ite_true]
      exact (ha k).scale _
    simpa only [b,ite_eq_right hi.ne,zero_mul] using! ((ha k).scale (c i)).before hi
  let a (i : ι) := ∑ n : Fin (qty N t (ν i)), b ⟨i,n⟩
  have ha : cols L *ᵥ a = 0 := by
    funext k
    have hv := Leading.sum univ (fun i τ => c i * terms N ν U t i τ k)
      (fun i => b i * L i.1 k) (fun i _ => ht i k)
    have hm (τ : ℍ) : ∑ i, c i * terms N ν U t i τ k = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
        congrFun (congrFun he τ) k
    simp_rw [hm] at hv
    have hz := hv.unique (Leading.void _ _)
    rw [Fintype.sum_sigma] at hz
    simpa only [cols_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,a,sum_mul] using! hz
  have he' := cancel _ h.nonsingular (ha.trans (Matrix.mulVec_zero _).symm)
  rcases r with ⟨i,n⟩
  have hs := congrFun he' i
  change ∑ m : Fin (qty N t (ν i)), b ⟨i,m⟩ = 0 at hs
  rw [sum_eq_single n] at hs
  · exact (mem_filter.mp hr).2 (by simpa [b] using hs)
  · intro m _ hmn
    exact ite_eq_right (fun hx => hmn (degree_unique i n m hx).symm)
  · simp
theorem Optimal.count (h : Optimal ρ l U ν L) (t : ℤ) :
    Module.finrank ℂ (layer ρ l t) = ∑ i, qty N t (ν i) := by
  rw [h.span,finrank_span_eq_card (h.independent t)]
  simp only [Slots,Fintype.card_sigma,Fintype.card_fin]
theorem Optimal.finite (h : Optimal ρ l U ν L) (t : ℤ) :
    FiniteDimensional ℂ (layer ρ l t) := by
  rw [h.span]
  exact Module.Finite.span_of_finite _ (Set.finite_range _)
end GLPrime.Registry
end
end
-- Registry.Coordinates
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
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
def HolVec (F : ℍ → ι → ℂ) := ∀ i, MDiff (fun τ => F τ i)
def HolMat (R : ℍ → Matrix ι ι ℂ) := ∀ i j, MDiff (fun τ => R τ i j)
lemma Optimal.expand [NeZero N] (h : Optimal ρ l U ν L) (hf : F ∈ layer ρ l t) :
    ∃ G : ℍ → ι → ℂ, HolVec G ∧ ∀ τ, atPoint U τ *ᵥ G τ = F τ := by
  rw [h.span] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j,n⟩,rfl⟩ := hx
    refine ⟨fun τ => Pi.single j (invariant τ ^ n.val),fun i => ?_,fun τ => ?_⟩
    · by_cases hi : i = j
      · simp only [hi,Pi.single_eq_same]
        exact invariant_level.hol.pow _
      simp only [Pi.single_eq_of_ne hi]
      exact mdifferentiable_const
    rw [atPoint,cols_sum]
    simp [Pi.single_apply,ite_smul,terms,powerTerm]
  | zero =>
    exact ⟨0,fun i => mdifferentiable_const,fun τ => Matrix.mulVec_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨X,hX,eX⟩ := hx
    obtain ⟨Y,hY,eY⟩ := hy
    exact ⟨X+Y,fun i => (hX i).add (hY i),fun τ => by
      simp only [Pi.add_apply,Matrix.mulVec_add,eX,eY]⟩
  | smul c x _ hx =>
    obtain ⟨X,hX,eX⟩ := hx
    exact ⟨c • X,fun i => mdifferentiable_const.mul (hX i),fun τ => by
      simp only [Pi.smul_apply,Matrix.mulVec_smul,eX]⟩
lemma Optimal.matrix [NeZero N] (h : Optimal ρ l U ν L) (hv : ∀ i, ∃ t, V i ∈ layer ρ l t) :
    ∃ R : ℍ → Matrix ι ι ℂ, HolMat R ∧
      ∀ τ, atPoint U τ * R τ = atPoint V τ := by
  choose t ht using hv
  choose G hg he using fun i => h.expand (ht i)
  refine ⟨atPoint G,fun i j => hg j i,fun τ => ?_⟩
  ext i j
  exact congrFun (he j τ) i
lemma Optimal.det_as_factor [NeZero N] (h : Optimal ρ l U ν L)
    (hv : ∀ i, ∃ t, V i ∈ layer ρ l t) :
    ∃ f : ℍ → ℂ, MDiff f ∧ ∀ τ, (atPoint U τ).det * f τ = (atPoint V τ).det := by
  obtain ⟨R,hR,he⟩ := h.matrix hv
  exact ⟨_,hol_det hR,fun τ => by rw [← Matrix.det_mul,he]⟩
omit [DecidableEq ι] in
lemma HolMat.mul (hR : HolMat R) (hS : HolMat S) :
    HolMat (fun τ => R τ * S τ) := by
  intro i j
  simp only [Matrix.mul_apply]
  apply hol_sum
  exact fun k _ => (hR _ _).mul (hS _ _)
end GLPrime.Registry
end
end
-- Registry.LocalRatio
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
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
def Divides (D f : ℍ → ℂ) :=
  ∀ τ : ℍ, ∃ g h : ℍ → ℂ, MDiff g ∧ MDiff h ∧ h τ ≠ 0 ∧
    ∀ z, D z * g z = h z * f z
theorem Divides.divide {D : ℍ → ℂ} (a : Divides D f) (hD : MDiff D)
    (hd : ∃ τ, D τ ≠ 0) : ∃ b : ℍ → ℂ, MDiff b ∧ ∀ z, D z * b z = f z := by
  choose g h hg hh hn he using a
  let b (τ : ℍ) := g τ τ / h τ τ
  refine ⟨b,?_,fun z => ?_⟩
  · intro τ
    have hu := (hg τ τ).div (hh τ τ) (hn τ)
    apply hu.congr_of_eventuallyEq
    filter_upwards [(hh τ).continuous.continuousAt.eventually_ne (hn τ)] with z hz
    have hv : (g z * h τ - g τ * h z : ℍ → ℂ) = 0 := by
      refine hol_extension hD (((hg z).mul (hh τ)).sub ((hg τ).mul (hh z))) hd ?_
      intro w hw
      simp only [Pi.sub_apply,Pi.mul_apply]
      apply mul_left_cancel₀ hw
      rw [mul_sub,← mul_assoc,← mul_assoc (D w),he,he,mul_zero]
      ring
    change g z z / h z z = g τ z / h τ z
    exact (div_eq_div_iff (hn z) hz).mpr (sub_eq_zero.mp (congrFun hv z))
  unfold b
  rw [← mul_div_assoc,he,mul_div_cancel_left₀ _ (hn z)]
lemma HolMat.adjugate (h : HolMat R) : HolMat (fun τ => (R τ).adjugate) := by
  intro i j
  simp only [Matrix.adjugate_apply]
  refine hol_det (R:=fun τ => (R τ).updateRow j (Pi.single i 1)) ?_
  intro a b
  by_cases e : a = j
  · simp only [e,Matrix.updateRow_self]
    exact mdifferentiable_const
  simp only [Matrix.updateRow_ne e]
  exact h a b
lemma adj_col (U : ι → ℍ → ι → ℂ) (τ : ℍ) (i j : ι) :
    (atPoint U τ).adjugate i j = ((atPoint U τ).updateCol i (Pi.single j 1)).det := by
  rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_single_one]
  rfl
lemma adj_lead (h : ∀ j, Lead N (ν j) (U j) (L j)) (i j : ι) :
    Leading N ((∑ j, ν j)-ν i) (fun τ => (atPoint U τ).adjugate i j)
      (((cols L).updateCol i (Pi.single j 1)).det) := by
  have hh : Lead N 0 (fun _ => Pi.single j 1) (Pi.single j 1 : ι → ℂ) :=
    fun _ => Leading.const _
  have ht := update_lead h i hh
  rw [sum_update_of_mem (mem_univ i),zero_add,sum_sdiff_eq_sub (subset_univ _),sum_singleton] at ht
  simpa only [adj_col] using ht
lemma Leading.ne (h : Leading N l f z) (hz : z ≠ 0) :
    ∀ᶠ τ in atImInfty, f τ ≠ 0 := by
  have hv : ∀ᶠ τ in atImInfty, qt N τ ^ (-l) * f τ ≠ 0 := Tendsto.eventually_ne h hz
  exact hv.mono fun τ hτ he => hτ (by rw [he,mul_zero])
lemma Leading.factor {b : ℍ → ℂ} (a : Leading N l f z) (c : Leading N t g w)
    (hz : z ≠ 0) (he : ∀ τ, f τ*b τ = g τ) : Leading N (-l+t) b (z⁻¹*w) := by
  have ht := (a.inv hz).mul c
  apply Tendsto.congr' _ ht
  filter_upwards [a.ne hz] with τ hτ
  rw [← he,inv_mul_cancel_left₀ hτ]
end GLPrime.Registry
end
end
-- Registry.Supply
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
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
def Supply (ρ : Label N →* Matrix ι ι ℂ) (l : ℤ) :=
  ∀ τ : ℍ, ∃ W V : ι → ℍ → ι → ℂ, (atPoint W τ).det ≠ 0 ∧
    HolMat (atPoint W) ∧ ∀ j, ∃ (t : ℤ) (f : ℍ → ℂ), V j ∈ layer ρ l t ∧
      MDiff f ∧ ∀ z, f z • V j z = differential z • W j z
lemma Supply.eligible [NeZero N] (hs : Supply ρ l) : Eligible ρ l := by
  obtain ⟨τ,hτ⟩ := ((differential_level.lead N).ne one_ne_zero).exists
  obtain ⟨W,V,hd,_,hv⟩ := hs τ
  choose ν f hg _ he using hv
  choose R hR using fun j => (hg j).2
  refine ⟨V,ν,R,fun j => (hg j).1,hR,τ,?_⟩
  have he' : (Matrix.of fun i j => f j τ * atPoint V τ i j) =
      differential τ • atPoint W τ := by
    ext i j
    exact congrFun (he j τ) i
  have hh := congrArg Matrix.det he'
  rw [Matrix.det_mul_row,Matrix.det_smul] at hh
  intro hn
  rw [hn,mul_zero] at hh
  exact mul_ne_zero (pow_ne_zero _ hτ) hd hh.symm
lemma Optimal.local_matrix [NeZero N] (h : Optimal ρ l U ν L) (hs : Supply ρ l) (τ : ℍ) :
    ∃ R S : ℍ → Matrix ι ι ℂ, (S τ).det ≠ 0 ∧ HolMat R ∧ HolMat S ∧
      ∀ z, atPoint U z * R z = differential z • S z := by
  obtain ⟨W,V,hd,hw,hv⟩ := hs τ
  choose t f hg hf he using hv
  choose G hG hu using fun j => h.expand (hg j)
  let R (j : ι) (z : ℍ) := f j z • G j z
  refine ⟨atPoint R,atPoint W,hd,fun i j => (hf j).mul (hG j i),hw,fun z => ?_⟩
  ext i j
  have hv' : atPoint U z *ᵥ R j z = differential z • W j z := by
    unfold R
    rw [Matrix.mulVec_smul,hu,he]
  exact congrFun hv' i
lemma adj_identity {A R S : Matrix ι ι ℂ} {x : ℂ} (h : A*R=x • S) :
    A.det • (R*S.adjugate) = S.det • (x • A.adjugate) := by
  calc
    _ = A.adjugate * A * (R * S.adjugate) := by rw [Matrix.adjugate_mul,smul_mul_assoc,one_mul]
    _ = A.adjugate * ((x • S) * S.adjugate) := by rw [mul_assoc,← mul_assoc A,h]
    _ = _ := by rw [smul_mul_assoc,Matrix.mul_adjugate,mul_smul_comm,mul_smul_comm,
      mul_one,smul_comm]
theorem Optimal.hol_inverse [NeZero N] (h : Optimal ρ l U ν L) (hs : Supply ρ l) :
    ∃ R : ℍ → Matrix ι ι ℂ, HolMat R ∧
      ∀ z, (atPoint U z).det • R z = differential z • (atPoint U z).adjugate := by
  have hv (i j : ι) : Divides (fun z => (atPoint U z).det)
      (fun z => differential z * (atPoint U z).adjugate i j) := by
    intro τ
    obtain ⟨R,S,hd,hR,hS,he⟩ := h.local_matrix hs τ
    exact ⟨_,_,(hR.mul hS.adjugate) i j,hol_det hS,hd,fun z =>
      congrArg (fun M : Matrix ι ι ℂ => M i j) (adj_identity (he z))⟩
  choose G hg he using fun i j => (hv i j).divide (packet_hol h.law) h.free
  refine ⟨fun τ => Matrix.of fun i j => G i j τ, hg,fun z => ?_⟩
  ext i j
  exact he i j z
end GLPrime.Registry
end
end
-- Registry.Dual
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
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
lemma hol_eq {D : ℍ → ℂ} (hd : MDiff D) (hn : ∃ τ, D τ ≠ 0)
    (hf : MDiff f) (hg : MDiff g) (he : ∀ τ, D τ ≠ 0 → f τ = g τ) : f = g :=
  sub_eq_zero.mp (hol_extension hd (hf.sub hg) hn fun τ ht => sub_eq_zero.mpr (he τ ht))
structure Dual (U : ι → ℍ → ι → ℂ) (R : ℍ → Matrix ι ι ℂ) : Prop where
  hol : HolMat R
  eqn : ∀ τ, (atPoint U τ).det • R τ = differential τ • (atPoint U τ).adjugate
lemma Dual.right (h : Optimal ρ l U ν L) (r : Dual U R) (τ : ℍ) :
    R τ * atPoint U τ = differential τ • (1 : Matrix ι ι ℂ) := by
  have hv : HolMat (atPoint U) := fun i j => (h.law j).hol i
  have ht (z : ℍ) (hz : (atPoint U z).det ≠ 0) :
      R z * atPoint U z = differential z • (1 : Matrix ι ι ℂ) := by
    apply smul_right_injective _ hz
    dsimp only
    rw [← smul_mul_assoc,r.eqn,smul_mul_assoc,Matrix.adjugate_mul,smul_comm]
  ext i j
  have hw : MDiff (fun z : ℍ => (differential z • (1 : Matrix ι ι ℂ)) i j) :=
    differential_level.hol.mul mdifferentiable_const
  exact congrFun (hol_eq (packet_hol h.law) h.free ((r.hol.mul hv) i j) hw
    (fun z hz => congrArg (fun M : Matrix ι ι ℂ => M i j) (ht z hz))) τ
lemma Dual.transform (h : Optimal ρ l U ν L) (r : Dual U R) (A : DM.SL)
    (hz : (atPoint U τ).det ≠ 0) :
    R (A • τ) = top (2-l) A τ • (R τ * ρ (label N A)⁻¹) := by
  have hv := r.right h (A • τ)
  rw [packet_law h.law,slash_val (differential_level.law A),mul_smul,
    show (2:ℤ) = l + (2-l) by ring,top_add,mul_smul,mul_smul_comm,
    ← r.right h τ,← mul_assoc] at hv
  have hm : R (A • τ) * ρ (label N A) = top (2-l) A τ • R τ := by
    apply (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hz)).mul_right_cancel
    rw [smul_mul_assoc]
    exact smul_right_injective _ (top_ne _ _ _) hv
  rw [← smul_mul_assoc,← hm,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
lemma Dual.slide (h : Optimal ρ l U ν L) (r : Dual U R) (A : DM.SL) (i j : ι) :
    (fun τ => R τ i j) ∣[2-l] A = fun τ => (R τ * ρ (label N A)⁻¹) i j := by
  have hv : HolMat (fun _ : ℍ => ρ (label N A)⁻¹) := fun _ _ => mdifferentiable_const
  have hd : MDiff ((fun τ => R τ i j) ∣[2-l] A) :=
    (r.hol i j).slash (2-l) (A : GL (Fin 2) ℝ)
  apply hol_eq (packet_hol h.law) h.free hd ((r.hol.mul hv) i j)
  intro τ hτ
  rw [SL_slash_apply,r.transform h A hτ,Matrix.smul_apply,smul_eq_mul,top,zpow_neg]
  have hn := zpow_ne_zero (2-l) (denom_ne_zero A τ)
  field_simp
end GLPrime.Registry
end
end
-- Registry.Orders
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
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
def Reduced (ρ : Label N →* Matrix ι ι ℂ) :=
  ∀ v : ι → ℂ, (∀ g, v ᵥ* ρ g = v) → v = 0
variable [NeZero N]
lemma Dual.row_limit (h : Optimal ρ l U ν L) (r : Dual U R) {i : ι}
    (hi : ν i ≤ -(N:ℤ)) (j : ι) :
    ∃ z : ℂ, Leading N 0 (fun τ => R τ i j) z := by
  have hv := (differential_level.lead N).mul (adj_lead h.lead i j)
  have ht := (packet_lead h.lead).factor (b:=fun τ => R τ i j) hv h.nonsingular
    (fun τ => congrArg (fun M : Matrix ι ι ℂ => M i j) (r.eqn τ))
  have hm : 0 ≤ -(∑ j, ν j)+((N:ℤ)*(-1)+((∑ j, ν j)-ν i)) := by linarith
  rcases hm.eq_or_lt with he|he
  · rw [← he] at ht; exact ⟨_,ht⟩
  exact ⟨0,ht.before he⟩
lemma Dual.scalar (h : Optimal ρ l U ν L) (r : Dual U R) {i : ι}
    (hi : ν i ≤ -(N:ℤ)) (j : ι) : Scalar N (2-l) (fun τ => R τ i j) := by
  refine ⟨r.hol i j,fun A hA => ?_,fun A => ?_⟩
  · rw [r.slide h,hA,inv_one,map_one];simp
  rw [r.slide h]
  choose v hv using r.row_limit h hi
  have ht := Leading.sum univ (fun k τ => R τ i k * ρ (label N A)⁻¹ k j)
    (fun k => v k * ρ (label N A)⁻¹ k j) (fun k _ =>
      by simpa only [mul_comm] using! (hv k).scale (ρ (label N A)⁻¹ k j))
  exact limit_bdd (Leading.zero.mp ht)
lemma Dual.nonzero (h : Optimal ρ l U ν L) (r : Dual U R) (i : ι) :
    ¬∀ τ j, R τ i j = 0 := by
  intro he
  obtain ⟨τ,hτ⟩ := ((differential_level.lead N).ne one_ne_zero).exists
  have ht := congrArg (fun M : Matrix ι ι ℂ => M i i) (r.right h τ)
  simp [Matrix.mul_apply,he] at ht
  exact hτ ht.symm
theorem Optimal.lower (h : Optimal ρ l U ν L) (hv : Supply ρ l)
    (hr : Reduced ρ) (hl : 2 ≤ l) (i : ι) : -(N:ℤ) < ν i := by
  by_contra! hi
  obtain ⟨R,hR,he⟩ := h.hol_inverse hv
  have r : Dual U R := ⟨hR,he⟩
  apply r.nonzero h i
  rcases hl.eq_or_lt with h₂|h₂
  · subst l
    have ht (j : ι) : Scalar N 0 (fun τ => R τ i j) := by
      simpa only [sub_self] using r.scalar h hi j
    choose v hx using fun j => (ht j).constant
    have he' (τ : ℍ) (j : ι) : R τ i j = v j := congrFun (hx j) τ
    have h₀ : v = 0 := by
      apply hr
      intro g
      funext j
      let A := DM.lift g⁻¹
      have ha : label N A = g⁻¹ := DM.label_lift _
      have hy := congrFun (r.slide h A i j) UpperHalfPlane.I
      simpa only [SL_slash_apply,sub_self,neg_zero,zpow_zero,mul_one,ha,inv_inv,
        Matrix.mul_apply,he',Matrix.vecMul,dotProduct] using hy.symm
    simpa [h₀] using he'
  intro τ j
  exact congrFun ((r.scalar h hi j).negative (by omega)) τ
end GLPrime.Registry
end
end
-- Registry.Compare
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
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
variable {ω : ι → ℤ} {K : ι → ι → ℂ}
def Relates (ρ σ : Label N →* Matrix ι ι ℂ) (l : ℤ) :=
  ∀ τ : ℍ, ∃ R : ℍ → Matrix ι ι ℂ, HolMat R ∧ (R τ).det ≠ 0 ∧
    ∀ (t : ℤ) (F : ℍ → ι → ℂ), F ∈ layer ρ l t → ∃ s, (fun z => R z *ᵥ F z) ∈ layer σ l s
variable [NeZero N]
lemma Relates.ratio (e : Relates ρ σ l) (h : Optimal ρ l U ν L) (g : Optimal σ l V ω K) :
    ∃ f : ℍ → ℂ, MDiff f ∧ ∀ τ, (atPoint V τ).det * f τ = (atPoint U τ).det := by
  refine Divides.divide ?_ (packet_hol g.law) g.free
  intro τ
  obtain ⟨R,hR,hd,hm⟩ := e τ
  let X (j : ι) (z : ℍ) := R z *ᵥ U j z
  have hx (j : ι) : ∃ t, X j ∈ layer σ l t :=
    hm _ _ (show U j ∈ layer ρ l (ν j) from ⟨h.law j,L j,h.lead j⟩)
  obtain ⟨f,hf,hv⟩ := g.det_as_factor hx
  refine ⟨f,_,hf,hol_det hR,hd,fun z => ?_⟩
  rw [hv,← Matrix.det_mul]
  rfl
omit [NeZero N] in
lemma det_ne (ρ : Label N →* Matrix ι ι ℂ) (γ : Label N) : (ρ γ).det ≠ 0 := by
  have h : (ρ γ).det * (ρ γ⁻¹).det = 1 := by
    rw [← Matrix.det_mul,← map_mul,mul_inv_cancel,map_one,Matrix.det_one]
  exact left_ne_zero_of_mul (by rw [h];exact one_ne_zero)
omit [NeZero N] in
lemma ratio_rule (h : Optimal ρ l U ν L) (g : Optimal σ l V ω K)
    (hf : MDiff f) (he : ∀ τ, (atPoint V τ).det * f τ = (atPoint U τ).det)
    (A : DM.SL) :
    f ∣[(0:ℤ)] A = fun τ => ((ρ (label N A)).det / (σ (label N A)).det) * f τ := by
  have hh : MDiff (f ∣[(0:ℤ)] A) := hf.slash 0 (A : GL (Fin 2) ℝ)
  apply hol_eq (packet_hol g.law) g.free hh (mdifferentiable_const.mul hf)
  intro τ hτ
  have hx := he (A • τ)
  rw [packet_rule h.law,packet_rule g.law,← he τ] at hx
  rw [SL_slash_apply,neg_zero,zpow_zero,mul_one]
  have h₁ := top_ne (Wt l ι) A τ
  have h₂ := det_ne σ (label N A)
  change f (A • τ) = (ρ (label N A)).det / (σ (label N A)).det * f τ
  field_simp at hx ⊢
  exact hx
theorem Relates.compare (e : Relates ρ σ l) (h : Optimal ρ l U ν L) (g : Optimal σ l V ω K) :
    ∑ i, ν i ≤ ∑ i, ω i := by
  obtain ⟨f,hf,he⟩ := e.ratio h g
  by_contra! hh
  have ha := (packet_lead g.lead).factor (packet_lead h.lead) g.nonsingular he
  have ht := ha.later (by omega)
  have hs : Scalar N 0 f := by
    refine ⟨hf,fun A hA => ?_,fun A => ?_⟩
    · rw [ratio_rule h g hf he,hA,map_one,map_one,Matrix.det_one]
      simp
    rw [ratio_rule h g hf he]
    exact (const_boundedAtFilter _ _).mul ht.isBoundedAtImInfty
  obtain ⟨c,rfl⟩ := hs.constant
  have hc : c = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  obtain ⟨τ,hτ⟩ := h.free
  exact hτ (by rw [← he];simp [hc])
end GLPrime.Registry
end
end
-- Registry.Exponents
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
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
open ZMod (stdAddChar)
variable [NeZero N]
def shift (a : ZMod N) := label N (trans a.val)
lemma shift_int (i : ℤ) : shift (i:ZMod N) = label N (trans i) :=
  (DM.trans_iff _ _ _).mpr (by simp)
lemma shift_zero : shift (0:ZMod N) = 1 := by simpa [DM.trans] using shift_int (N:=N) 0
lemma shift_add (a b : ZMod N) : shift (a+b) = shift a * shift b := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective b
  rw [← Int.cast_add,shift_int,shift_int,shift_int,← map_mul,DM.trans,DM.trans,DM.trans,zpow_add]
lemma shift_inj : Function.Injective (shift (N:=N)) := by
  intro a b h
  simpa using (DM.trans_iff N a.val b.val).mp h
lemma std_int (i : ℤ) : stdAddChar (i:ZMod N) = omegaN N ^ i := by
  rw [ZMod.stdAddChar_coe,omegaN,← Complex.exp_int_mul]
  congr 1
  ring
lemma std_sum (a b : ZMod N) :
    ∑ x : ZMod N, stdAddChar (-(x*a)) * stdAddChar (x*b) =
      if a=b then (N:ℂ) else 0 := by
  simp_rw [← AddChar.map_add_eq_mul,neg_add_eq_sub,← mul_sub]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),ZMod.card]
  simp only [sub_eq_zero,eq_comm (a:=b) (b:=a),Nat.cast_ite,Nat.cast_zero]
lemma Optimal.trace (h : Optimal ρ l U ν L) (a : ZMod N) :
    (ρ (shift a)).trace = ∑ j, stdAddChar (a * (ν j:ZMod N)) := by
  let v (j : ι) := stdAddChar (a * (ν j:ZMod N))
  have he : ρ (shift a) * cols L = cols L * Matrix.diagonal v := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (ρ (shift a) *ᵥ L j) i = L j i * v j
    rw [shift,(h.law j).eig (h.lead j)]
    simp only [Pi.smul_apply,smul_eq_mul,v,← std_int,Int.cast_mul,Int.cast_natCast,
      ZMod.natCast_zmod_val,mul_comm]
  have ht := isUnit_iff_ne_zero.mpr h.nonsingular
  have hB := Matrix.mul_nonsing_inv _ ht
  rw [← mul_one (ρ (shift a)),← hB,← mul_assoc,he,Matrix.trace_mul_cycle]
  rw [Matrix.nonsing_inv_mul _ ht,one_mul,Matrix.trace_diagonal]
def multiplicity (ρ : Label N →* Matrix ι ι ℂ) (a : ZMod N) : ℂ :=
  (∑ x : ZMod N, stdAddChar (-(x*a)) * (ρ (shift x)).trace) / N
lemma Optimal.mult (h : Optimal ρ l U ν L) (a : ZMod N) :
    multiplicity ρ a = ∑ i, if a=(ν i:ZMod N) then (1:ℂ) else 0 := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold multiplicity
  simp_rw [h.trace,mul_sum]
  rw [sum_comm,sum_div]
  simp_rw [std_sum]
  exact sum_congr rfl fun i _ => by split <;> simp [hn]
end GLPrime.Registry
end
end
-- Registry.Index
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
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
variable [NeZero N] {ω : ι → ℤ} {K : ι → ι → ℂ}
def excess (ρ : Label N →* Matrix ι ι ℂ) :=
  ∑ a : ZMod N, ((a-1).val:ℂ) * multiplicity ρ a
def score (ρ : Label N →* Matrix ι ι ℂ) (l : ℤ) : ℂ :=
  (N:ℂ) * Module.finrank ℂ (layer ρ l 1) + excess ρ
lemma qty_int (h : -(N:ℤ) < t) :
    (N:ℤ) * (qty N 1 t:ℤ) + (((t:ZMod N)-1).val:ℤ) = N-1+t := by
  have hn : (0:ℤ) < N := by exact_mod_cast NeZero.pos N
  have hd : -1 ≤ (t-1)/(N:ℤ) := (Int.le_ediv_iff_mul_le hn).mpr (by linarith)
  rw [show (t:ZMod N)-1 = ↑(t-1) by push_cast;rfl, ZMod.val_intCast,
    qty,Int.toNat_of_nonneg (by omega)]
  linarith [Int.emod_add_mul_ediv (t-1) (N:ℤ)]
lemma Optimal.excess_eq (h : Optimal ρ l U ν L) :
    excess ρ = ∑ i, (((ν i:ZMod N)-1).val:ℂ) := by
  unfold excess
  simp_rw [h.mult,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp
theorem Optimal.score_eq (h : Optimal ρ l U ν L) (hs : Supply ρ l) (hr : Reduced ρ)
    (hl : 2 ≤ l) :
    score ρ l = (Fintype.card ι:ℂ)*(N-1)+(↑(∑ i, ν i):ℂ) := by
  rw [score,h.count,h.excess_eq,Nat.cast_sum,mul_sum,← sum_add_distrib,
    Int.cast_sum,← nsmul_eq_mul,← card_univ,← sum_const,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have ht := congrArg (Int.cast (R:=ℂ)) (qty_int (h.lower hs hr hl i))
  push_cast at ht
  exact ht
theorem score_eq (rel : Relates ρ σ l) (rev : Relates σ ρ l)
    (hs : Supply ρ l) (hs' : Supply σ l) (hr : Reduced ρ) (hr' : Reduced σ)
    (hl : 2 ≤ l) : score ρ l = score σ l := by
  obtain ⟨_,_,_,h⟩ := hs.eligible.optimize
  obtain ⟨_,_,_,g⟩ := hs'.eligible.optimize
  rw [h.score_eq hs hr hl,g.score_eq hs' hr' hl,
    le_antisymm (rel.compare h g) (rev.compare g h)]
end GLPrime.Registry
end
end
-- Translation.Signs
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
abbrev Tag (N : ℕ) := ZMod 2 × ZMod N
variable {u v : Tag N}
def negLabel (N : ℕ) : Label N := label N (-1)
def orient (N : ℕ) (p : ZMod 2) : Label N :=
  if p = 0 then 1 else negLabel N
def tagMap (u : Tag N) := orient N u.1 * shift u.2
def scalarSign (l : ℤ) (p : ZMod 2) : ℂ := if p = 0 then 1 else (-1)^l
def tagChar (l : ℤ) (a : ZMod N) (u : Tag N) :=
  scalarSign l u.1 * stdAddChar (a*u.2)
omit [NeZero N] in
lemma neg_sq (N : ℕ) : negLabel N * negLabel N = 1 := by
  unfold negLabel
  rw [← map_mul]
  simp
omit [NeZero N] in
lemma neg_comm (γ : Label N) : γ * negLabel N = negLabel N * γ := by
  rw [← DM.label_lift γ,negLabel,← map_mul,← map_mul]
  simp
omit [NeZero N] in
lemma orient_comm (p : ZMod 2) (γ : Label N) :
    γ * orient N p = orient N p * γ := by
  unfold orient
  split
  · simp
  exact neg_comm _
lemma sign_cases : ∀ p : ZMod 2, p=0 ∨ p=1 := by decide
lemma orient_add (N : ℕ) (p q : ZMod 2) : orient N (p+q) = orient N p * orient N q := by
  rcases sign_cases p with rfl|rfl <;> rcases sign_cases q with rfl|rfl <;>
    simp [orient,neg_sq,show (1:ZMod 2)+1=0 by decide]
lemma tagMap_add (u v : Tag N) : tagMap (u+v) = tagMap u * tagMap v := by
  simp only [tagMap,Prod.fst_add,Prod.snd_add,orient_add,shift_add]
  rw [mul_assoc,mul_assoc,← mul_assoc (shift u.2),orient_comm,mul_assoc]
lemma tagMap_zero : tagMap (0 : Tag N) = 1 := by simp [tagMap,orient,shift_zero]
lemma scalarSign_add (l : ℤ) (p q : ZMod 2) :
    scalarSign l (p+q) = scalarSign l p * scalarSign l q := by
  have hh : (-1:ℂ)^l * (-1)^l = 1 := by rw [← mul_zpow];simp
  rcases sign_cases p with rfl|rfl <;> rcases sign_cases q with rfl|rfl <;>
    simp [scalarSign,hh,show (1:ZMod 2)+1=0 by decide]
lemma tagChar_add (l : ℤ) (a : ZMod N) (u v : Tag N) :
    tagChar l a (u+v) = tagChar l a u * tagChar l a v := by
  rw [tagChar,tagChar,tagChar,Prod.fst_add,Prod.snd_add,scalarSign_add,mul_add,
    AddChar.map_add_eq_mul,mul_mul_mul_comm]
lemma tagChar_zero (l : ℤ) (a : ZMod N) : tagChar l a 0 = 1 := by
  simp [tagChar,scalarSign]
lemma shift_matrix (a : ZMod N) : (shift a).val.val = !![1,a;0,1] := by
  ext i j
  change (↑(trans a.val i j):ZMod N) = _
  fin_cases i <;> fin_cases j <;> simp [DM.trans_eq]
omit [NeZero N] in
lemma neg_matrix (N : ℕ) : (negLabel N).val.val = -1 := by
  ext i j
  change (↑((-1:DM.SL) i j):ZMod N) = _
  simp [Matrix.one_apply]
lemma shift_ne_neg (hN : 5 ≤ N) (a : ZMod N) : shift a ≠ negLabel N := by
  intro h
  have he := shift_matrix a
  rw [h,neg_matrix] at he
  have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod N) => M 0 0) he
  have hc : -(1:ZMod N) = 1 := by simpa using h₀
  have hd : (N:ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    rw [Int.cast_ofNat,← one_add_one_eq_two,← neg_eq_iff_add_eq_zero];exact hc)
  have hh := Int.le_of_dvd (by norm_num : (0:ℤ) < 2) hd
  omega
end GLPrime.Registry
end
end
-- Translation.Atlas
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
lemma tagMap_inj (hN : 5 ≤ N) : Function.Injective (tagMap (N:=N)) := by
  have hk : ∀ t : Tag N, tagMap t = 1 → t = 0 := by
    rintro ⟨p,x⟩ hx
    rcases sign_cases p with rfl|rfl
    · simp only [tagMap,orient,ite_true,one_mul] at hx
      have ht : x = 0 := shift_inj (hx.trans shift_zero.symm)
      simp [ht]
    simp only [tagMap,orient,one_ne_zero,ite_false] at hx
    exact (shift_ne_neg hN x (mul_left_cancel (hx.trans (neg_sq N).symm))).elim
  intro u v he
  apply sub_eq_zero.mp
  apply hk
  rw [sub_eq_add_neg,tagMap_add,he,← tagMap_add,add_neg_cancel,tagMap_zero]
def orbit (N : ℕ) [NeZero N] : Setoid (Label N) where
  r g h := ∃ t : Tag N, tagMap t * g = h
  iseqv := by
    refine ⟨fun g => ⟨0,by rw [tagMap_zero,one_mul]⟩,?_,?_⟩
    · rintro g _ ⟨u,rfl⟩
      exact ⟨-u,by rw [← mul_assoc,← tagMap_add,neg_add_cancel,tagMap_zero,one_mul]⟩
    rintro g _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨v+u,by rw [tagMap_add,mul_assoc]⟩
structure Atlas (N : ℕ) [NeZero N] (ι : Type*) where
  rep : ι → Label N
  bij : Function.Bijective fun p : Tag N × ι => tagMap p.1 * rep p.2
theorem atlas_exists (hN : 5 ≤ N) : ∃ ι : Type, Nonempty (Fintype ι) ∧ Nonempty (Atlas N ι) := by
  let S := orbit N
  let I := Quotient S
  let r (i : I) := i.out
  have hh (t : Tag N) (i : I) : Quotient.mk S (tagMap t * r i) = i :=
    (Quotient.sound (s:=S) (show S.r (tagMap t * r i) (r i) from
      S.symm (show S.r (r i) (tagMap t * r i) from ⟨t,rfl⟩))).trans (Quotient.out_eq i)
  have hf : Finite I := Finite.of_surjective (Quotient.mk S) Quotient.mk_surjective
  refine ⟨I,⟨Fintype.ofFinite I⟩,⟨⟨r,?_,?_⟩⟩⟩
  · rintro ⟨t,i⟩ ⟨u,j⟩ he
    change tagMap t * r i = tagMap u * r j at he
    have hi := ((hh t i).symm.trans (congrArg (Quotient.mk S) he)).trans (hh u j)
    subst j
    rw [tagMap_inj hN (mul_right_cancel he)]
  intro g
  let i : I := Quotient.mk S g
  have hi : S.r (r i) g := Quotient.exact (Quotient.out_eq i)
  obtain ⟨t,ht⟩ := hi
  exact ⟨(t,i),ht⟩
namespace Atlas
variable (C : Atlas N ι)
def view : Tag N × ι ≃ Label N := Equiv.ofBijective _ C.bij
def origin (g : Label N) := (C.view.symm g).2
def offset (g : Label N) := (C.view.symm g).1
lemma expand (g : Label N) : tagMap (C.offset g) * C.rep (C.origin g) = g :=
  C.view.apply_symm_apply g
lemma coord (t : Tag N) (j : ι) : C.view.symm (tagMap t*C.rep j) = (t,j) :=
  C.view.symm_apply_apply (t,j)
lemma at_rep (j : ι) : C.view.symm (C.rep j) = (0,j) := by
  simpa only [tagMap_zero,one_mul] using C.coord 0 j
lemma origin_rep (j : ι) : C.origin (C.rep j) = j := by rw [origin,at_rep]
lemma offset_rep (j : ι) : C.offset (C.rep j) = 0 := by rw [offset,at_rep]
lemma change (t : Tag N) (g : Label N) :
    C.view.symm (tagMap t * g) = (t+C.offset g,C.origin g) := by
  apply C.view.injective
  rw [Equiv.apply_symm_apply]
  change tagMap t*g = tagMap (t+C.offset g)*C.rep (C.origin g)
  rw [tagMap_add,mul_assoc,C.expand]
end Atlas
end GLPrime.Registry
end
end
-- Translation.Action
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable [Fintype ι] [DecidableEq ι] (C : Atlas N ι)
  {w₁ : ι → ℂ} {F : ℍ → ι → ℂ}
namespace Atlas
def sectionAt (l : ℤ) (a : ZMod N) (w : ι → ℂ) (g : Label N) :=
  tagChar l a (C.offset g) * w (C.origin g)
omit [Fintype ι] [DecidableEq ι] in
lemma section_rep (l : ℤ) (a : ZMod N) (w : ι → ℂ) (i : ι) :
    C.sectionAt l a w (C.rep i) = w i := by
  rw [sectionAt,C.offset_rep,C.origin_rep,tagChar_zero,one_mul]
omit [Fintype ι] [DecidableEq ι] in
lemma section_map (l : ℤ) (a : ZMod N) (w : ι → ℂ) (u : Tag N) (g : Label N) :
    C.sectionAt l a w (tagMap u*g) = tagChar l a u * C.sectionAt l a w g := by
  simp only [sectionAt,offset,origin,C.change,tagChar_add,mul_assoc]
def array (l : ℤ) (a : ZMod N) (g : Label N) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if C.origin (C.rep i * g) = j then
    tagChar l a (C.offset (C.rep i*g)) else 0
lemma array_vec (l : ℤ) (a : ZMod N) (w : ι → ℂ) (g : Label N) (i : ι) :
    (C.array l a g *ᵥ w) i = C.sectionAt l a w (C.rep i*g) := by
  simp [Matrix.mulVec,dotProduct,array,ite_mul,sectionAt]
lemma array_map (l : ℤ) (a : ZMod N) (w : ι → ℂ) (g h : Label N) :
    C.sectionAt l a (C.array l a h *ᵥ w) g = C.sectionAt l a w (g*h) := by
  rw [sectionAt,C.array_vec,← C.section_map,← mul_assoc,C.expand]
def action (l : ℤ) (a : ZMod N) : Label N →* Matrix ι ι ℂ where
  toFun := C.array l a
  map_one' := by
    apply Matrix.mulVec_injective
    funext w i
    rw [Matrix.one_mulVec,C.array_vec,mul_one,C.section_rep]
  map_mul' g h := by
    apply Matrix.mulVec_injective
    funext w i
    rw [← Matrix.mulVec_mulVec,C.array_vec,C.array_vec,C.array_map,mul_assoc]
lemma value (l : ℤ) (a : ZMod N) (g : Label N) (w : ι → ℂ) (i : ι) :
    (C.action l a g *ᵥ w) i = C.sectionAt l a w (C.rep i*g) := C.array_vec _ _ _ _ _
lemma covariance (l : ℤ) (a : ZMod N) (w : ι → ℂ) (g h : Label N) :
    C.sectionAt l a (C.action l a h *ᵥ w) g = C.sectionAt l a w (g*h) := C.array_map _ _ _ _ _
end Atlas
end GLPrime.Registry
end
end
-- Translation.Fixed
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable [Fintype ι] [DecidableEq ι] (C : Atlas N ι)
  {w₁ : ι → ℂ} {F : ℍ → ι → ℂ}
omit [NeZero N] in
lemma shift_tag (a : ZMod N) : tagMap (0,a) = shift a := by simp [tagMap,orient]
lemma tagChar_shift (l : ℤ) (a x : ZMod N) :
    tagChar l a (0,x) = stdAddChar (a*x) := by simp [tagChar,scalarSign]
namespace Atlas
omit [Fintype ι] [DecidableEq ι] in
lemma section_shift (w : ι → ℂ) (x : ZMod N) (γ : Label N) :
    C.sectionAt l a w (shift x * γ) = stdAddChar (a*x) * C.sectionAt l a w γ := by
  rw [← shift_tag,C.section_map,tagChar_shift]
omit [Fintype ι] [DecidableEq ι] in
lemma section_zero (ha : a ≠ 0) (l : ℤ) (w : ι → ℂ) :
    ∑ g, C.sectionAt l a w g = 0 := by
  have hh := Equiv.sum_comp (Equiv.mulLeft (shift (1:ZMod N))) (C.sectionAt l a w)
  simp only [Equiv.coe_mulLeft,C.section_shift,mul_one,← mul_sum] at hh
  have hx : stdAddChar a ≠ 1 := by
    intro he
    apply ha
    exact ZMod.injective_stdAddChar (by rw [he,AddChar.map_zero_eq_one])
  exact (mul_eq_zero.mp (by rw [sub_mul,one_mul,hh,sub_self] :
    (stdAddChar a - 1) * ∑ g, C.sectionAt l a w g = 0)).resolve_left (sub_ne_zero.mpr hx)
lemma average (ha : a ≠ 0) (l : ℤ) : ∑ g, C.action l a g = 0 := by
  apply Matrix.mulVec_injective
  funext w i
  rw [Matrix.zero_mulVec,Matrix.sum_mulVec,Finset.sum_apply]
  simp_rw [C.value]
  exact (Equiv.sum_comp (Equiv.mulLeft (C.rep i)) (C.sectionAt l a w)).trans
    (C.section_zero ha l w)
theorem reduced (ha : a ≠ 0) (l : ℤ) : Reduced (C.action l a) := by
  intro v hv
  have ht := Matrix.vecMul_sum v univ (C.action l a)
  rw [C.average ha,Matrix.vecMul_zero] at ht
  simp only [hv,sum_const,card_univ] at ht
  have hh : (Fintype.card (Label N):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext i
  have he := congrFun ht.symm i
  simp only [Pi.zero_apply,Pi.smul_apply,nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hh
end Atlas
end GLPrime.Registry
end
end
-- Translation.ScalarAction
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
open ZMod (stdAddChar)
open scoped Matrix
variable {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
def atG (l : ℤ) (f : ℍ → ℂ) (g : Label N) := f ∣[l] DM.lift g
lemma by_label (h : ∀ A : DM.SL, label N A = 1 → f ∣[l] A = f) (he : label N A = γ) :
    f ∣[l] A = atG l f γ := by
  have hh : label N (A*(DM.lift γ)⁻¹) = 1 := by rw [map_mul,map_inv,he,DM.label_lift,mul_inv_cancel]
  rw [show A = (A*(DM.lift γ)⁻¹)*DM.lift γ by group,SlashAction.slash_mul,h _ hh]
  rfl
namespace Scalar
lemma slash (h : Scalar N l f) (γ : Label N) : Scalar N l (atG l f γ) := by
  refine ⟨h.hol.slash l (DM.lift γ:GL (Fin 2) ℝ),fun A ha => ?_, fun A => ?_⟩
  · rw [atG,← SlashAction.slash_mul]
    exact by_label h.law (by rw [map_mul,ha,mul_one,DM.label_lift])
  rw [atG,← SlashAction.slash_mul]
  exact h.bdd _
lemma translate (h : Scalar N l f) (γ δ : Label N) :
    atG l (atG l f γ) δ = atG l f (γ*δ) := by
  unfold atG
  rw [← SlashAction.slash_mul]
  exact by_label h.law (by rw [map_mul,DM.label_lift,DM.label_lift])
lemma mul (h : Scalar N l f) (a : Scalar N t g) : Scalar N (l+t) (f*g) := by
  refine ⟨h.hol.mul a.hol,fun A hA => ?_,fun A => ?_⟩
  · rw [mul_slash_SL2,h.law A hA,a.law A hA]
  rw [mul_slash_SL2]
  exact BoundedAtFilter.mul (h.bdd A) (a.bdd A)
lemma add (h : Scalar N l f) (a : Scalar N l g) : Scalar N l (f+g) := by
  refine ⟨h.hol.add a.hol,fun A hA => ?_,fun A => ?_⟩
  · rw [SlashAction.add_slash,h.law A hA,a.law A hA]
  rw [SlashAction.add_slash]
  exact BoundedAtFilter.add (h.bdd A) (a.bdd A)
lemma zero (N : ℕ) (l : ℤ) : Scalar N l 0 := by
  refine ⟨mdifferentiable_const,fun A _ => ?_,fun A => ?_⟩
  · simp
  simp only [SlashAction.zero_slash]
  exact zero_form_isBoundedAtImInfty
lemma const (N : ℕ) (x : ℂ) : Scalar N 0 (fun _ => x) := by
  have he (A : DM.SL) : (fun _ : ℍ => x) ∣[(0:ℤ)] A = fun _ => x :=
    slash_of (fun τ => by simp [top])
  exact ⟨mdifferentiable_const,fun A _ => he _,fun A => by rw [he];exact const_boundedAtFilter _ _⟩
lemma scale (h : Scalar N l f) (c : ℂ) : Scalar N l (c • f) := by
  have ht := (const N c).mul h
  rw [zero_add] at ht
  exact ht
lemma sum {S : Finset ι} {u : ι → ℍ → ℂ} (h : ∀ j ∈ S, Scalar N l (u j)) :
    Scalar N l (∑ j ∈ S,u j) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero N l
  | @insert j S hj ih =>
    rw [sum_insert hj]
    exact (h _ (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
lemma leading [NeZero N] (h : Scalar N l f) (γ : Label N) :
    ∃ z, Leading N 0 (atG l f γ) z := by
  have hh : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hp := periodic_comp_ofComplex (h.slash γ).period
  have hv := analyticAt_cuspFunction_zero hh hp (h.slash γ).hol (h.bdd _)
  exact ⟨_,Leading.zero.mpr ((hv.continuousAt.tendsto.comp
    (qParam_tendsto_atImInfty hh)).congr fun τ => eq_cuspFunction τ hh.ne' hp)⟩
lemma eis [NeZero N] (v : Fin 2 → ZMod N) (hm : 3 ≤ m) :
    Scalar N (m:ℤ) (eisensteinSeries v m) := by
  have hm' : 3 ≤ (m:ℤ) := by omega
  refine ⟨(eisensteinSeriesMF hm' v).holo',fun A hA => ?_,
    EisensteinSeries.isBoundedAtImInfty_eisensteinSeriesSIF v hm'⟩
  have ha : DM.reduce N A = 1 := congrArg Subtype.val hA
  simp [EisensteinSeries.eisensteinSeries_slash_apply,show
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A = 1 from ha]
lemma eis_at (v : Fin 2 → ZMod N) (γ : Label N) (m : ℕ) :
    atG m (eisensteinSeries v m) γ = eisensteinSeries (v ᵥ* γ.val.val) m := by
  rw [atG,EisensteinSeries.eisensteinSeries_slash_apply]
  have he : DM.reduce N (DM.lift γ) = γ.val := congrArg Subtype.val (DM.label_lift γ)
  rw [← he]
end Scalar
end GLPrime.Registry
end
end
-- Translation.Interpolate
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
open ZMod (stdAddChar)
open scoped Matrix
variable {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable {G : ι → Label N} {X : ι → ℂ}
def readings (τ : ℍ) (G : ι → Label N) (X : ι → ℂ) :=
  {b : ι → ℂ | ∃ (l : ℤ) (f : ℍ → ℂ), Scalar N l f ∧
    b = fun i => X i ^ l * atG l f (G i) τ}
lemma readings_mul (hx : ∀ i, X i ≠ 0) {b c : ι → ℂ}
    (hb : b ∈ readings τ G X) (hc : c ∈ readings τ G X) :
    b*c ∈ readings τ G X := by
  obtain ⟨l,f,hf,rfl⟩ := hb
  obtain ⟨s,g,hg,rfl⟩ := hc
  refine ⟨l+s,f*g,hf.mul hg,?_⟩
  funext i
  rw [Pi.mul_apply]
  simp only [atG,mul_slash_SL2,Pi.mul_apply,zpow_add₀ (hx i)]
  ring
lemma readings_const (x : ℂ) : (fun _ => x) ∈ readings τ G X := by
  refine ⟨0,_,Scalar.const N x,?_⟩
  funext i
  simp [atG,SL_slash_apply]
lemma interpolate {S : Set (ι → ℂ)}
    (hm : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S)
    (hc : ∀ x : ℂ, (fun _ => x) ∈ S) (i : ι)
    (hh : ∀ j : ι, i ≠ j → ∃ a ∈ S, a i ≠ a j) (T : Finset ι) :
    ∃ f ∈ Submodule.span ℂ S, f i = 1 ∧ ∀ j ∈ T, i ≠ j → f j = 0 := by
  let V := Submodule.span ℂ S
  have hu (a : ι → ℂ) (ha : a ∈ S) (b : ι → ℂ) (hb : b ∈ V) : a*b ∈ V := by
    induction hb using Submodule.span_induction with
    | mem b hb => exact Submodule.subset_span (hm a ha b hb)
    | zero => rw [mul_zero];exact V.zero_mem
    | add x y _ _ hx hy => rw [mul_add];exact V.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm];exact V.smul_mem c hx
  induction T using Finset.induction_on with
  | empty => exact ⟨_,Submodule.subset_span (hc 1),rfl,by simp⟩
  | @insert j T _ ih =>
    obtain ⟨f,hf,hi,hT⟩ := ih
    by_cases h : i = j
    · exact ⟨f,hf,hi,fun k hk ht => hT k (mem_of_mem_insert_of_ne hk (by exact h ▸ ht.symm)) ht⟩
    obtain ⟨g,hg,he⟩ := hh j h
    refine ⟨_,V.smul_mem ((g i-g j)⁻¹) (V.sub_mem (hu _ hg _ hf) (V.smul_mem (g j) hf)),?_,?_⟩
    · simp only [Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,hi,smul_eq_mul,mul_one]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr he)
    intro k hk ht
    rcases mem_insert.mp hk with rfl|hk
    · simp
    simp [hT k hk ht]
lemma reading_single [Fintype ι] [DecidableEq ι] (hx : ∀ i, X i ≠ 0) (i : ι)
    (hh : ∀ j : ι, i ≠ j → ∃ a ∈ readings τ G X, a i ≠ a j) :
    Pi.single i 1 ∈ Submodule.span ℂ (readings τ G X) := by
  obtain ⟨f,hf,hi,ht⟩ := interpolate
    (fun _ ha _ hb => readings_mul hx ha hb) (fun x => readings_const x) i hh univ
  have he : f = Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · simpa [hj]
    rw [Pi.single_eq_of_ne hj,ht j (mem_univ _) (Ne.symm hj)]
  exact he ▸ hf
lemma ties [NeZero N] (hx : ∀ i, X i ≠ 0) (i j : ι)
    (hh : ∀ a ∈ readings τ G X, a i = a j) :
    Tracks τ (X j/X i) (G i) (G j) := by
  intro v m hm
  have ht := hh _ ⟨m,_,Scalar.eis v hm,rfl⟩
  rw [Scalar.eis_at,Scalar.eis_at,zpow_natCast,zpow_natCast] at ht
  rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ (hx i)),mul_comm]
  exact ht
end GLPrime.Registry
end
end
-- Translation.Projection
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
def project (a : ZMod N) (l : ℤ) (f : ℍ → ℂ) :=
  ∑ x : ZMod N, stdAddChar (-(a*x)) • atG l f (shift x)
def Own (l : ℤ) (a : ZMod N) (f : ℍ → ℂ) :=
  ∀ u : Tag N, atG l f (tagMap u) = tagChar l a u • f
namespace Scalar
omit [NeZero N] in
lemma identity (h : Scalar N l f) : atG l f (1:Label N) = f := by
  rw [atG,h.law _ (DM.label_lift _)]
omit [NeZero N] in
lemma neg (h : Scalar N l f) : atG l f (negLabel N) = (-1:ℂ)^l • f := by
  rw [← by_label h.law (show label N (-1:DM.SL) = negLabel N from rfl)]
  funext τ
  rw [SL_slash_apply]
  have hd : denom (-1:DM.SL) τ = -1 := by
    rw [ModularGroup.denom_apply]
    simp
  rw [hd]
  have hv : (-1:DM.SL) • τ = τ := by simp
  rw [hv,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [zpow_neg,← inv_zpow,inv_neg,inv_one]
lemma project (h : Scalar N l f) (a : ZMod N) : Scalar N l (Registry.project a l f) :=
  Scalar.sum fun x _ => (h.slash (shift x)).scale _
lemma project_translate (h : Scalar N l f) (a : ZMod N) (g : Label N) :
    atG l (Registry.project a l f) g =
      ∑ x : ZMod N, stdAddChar (-(a*x)) • atG l f (shift x*g) := by
  rw [atG,Registry.project,SlashAction.sum_slash]
  refine sum_congr rfl fun x _ => ?_
  rw [SL_smul_slash,← h.translate];rfl
lemma project_shift (h : Scalar N l f) (a x : ZMod N) :
    atG l (Registry.project a l f) (shift x) = stdAddChar (a*x) • Registry.project a l f := by
  rw [h.project_translate,Registry.project,Finset.smul_sum,
    ← Equiv.sum_comp (Equiv.addRight x) (fun j => stdAddChar (a*x) •
      stdAddChar (-(a*j)) • atG l f (shift j))]
  apply sum_congr rfl
  intro j _
  rw [Equiv.coe_addRight,shift_add,smul_smul,← AddChar.map_add_eq_mul,
    show a*x + -(a*(j+x)) = -(a*j) by ring]
lemma own_of (h : Scalar N l f)
    (ht : ∀ x : ZMod N, atG l f (shift x) = stdAddChar (a*x) • f) : Own l a f := by
  rintro ⟨p,x⟩
  rcases sign_cases p with rfl|rfl
  · rw [shift_tag,tagChar_shift,ht]
  rw [tagMap,← h.translate]
  simp only [orient,one_ne_zero,ite_false,h.neg,tagChar,scalarSign]
  rw [atG,SL_smul_slash]
  change (-1:ℂ)^l • atG l f (shift x) = _
  rw [ht,smul_smul]
lemma project_own (h : Scalar N l f) (a : ZMod N) : Own l a (Registry.project a l f) :=
  (h.project a).own_of (h.project_shift a)
end Scalar
end GLPrime.Registry
end
end
-- Translation.Induce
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable [Fintype ι] [DecidableEq ι] (C : Atlas N ι)
  {w₁ : ι → ℂ} {F : ℍ → ι → ℂ}
namespace Atlas
def pack (l : ℤ) (f : ℍ → ℂ) (z : ℍ) (i : ι) := atG l f (C.rep i) z
omit [Fintype ι] [DecidableEq ι] in
lemma packed (hf : Scalar N l f) (ho : Own l a f) (z : ℍ) (g : Label N) :
    C.sectionAt l a (C.pack l f z) g = atG l f g z := by
  have hh := hf.translate (C.offset g |> tagMap) (C.rep (C.origin g))
  rw [ho,C.expand] at hh
  rw [← hh]
  unfold atG
  rw [SL_smul_slash]
  rfl
theorem induce (hf : Scalar N l f) (ho : Own l a f) :
    C.pack l f ∈ layer (C.action l a) l 0 := by
  choose v hv using fun i => hf.leading (C.rep i)
  refine ⟨⟨fun i => (hf.slash _).hol,fun A τ => ?_⟩,v,fun i => hv i⟩
  funext i
  rw [Pi.smul_apply,smul_eq_mul,C.value,C.packed hf ho]
  apply slash_val
  rw [by_label (hf.slash (C.rep i)).law rfl,hf.translate]
omit [Fintype ι] [DecidableEq ι] in
lemma recover (hf : Scalar N l f) (ho : Own l a f) (z : ℍ) :
    C.sectionAt l a (C.pack l f z) 1 = f z := by rw [C.packed hf ho,hf.identity]
def projected (a : ZMod N) (l : ℤ) (f : ℍ → ℂ) := C.pack l (project a l f)
lemma projected_mem (hf : Scalar N l f) (a : ZMod N) :
    C.projected a l f ∈ layer (C.action l a) l 0 :=
  C.induce (hf.project a) (hf.project_own a)
omit [Fintype ι] [DecidableEq ι] in
lemma projected_apply (hf : Scalar N l f) (a : ZMod N) (z : ℍ) (i : ι) :
    C.projected a l f z i = ∑ x : ZMod N,
      stdAddChar (-(a*x)) * atG l f (shift x*C.rep i) z := by
  rw [projected,pack,hf.project_translate]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
end Atlas
end GLPrime.Registry
end
end
-- Translation.Select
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable [Fintype ι] [DecidableEq ι] (C : Atlas N ι)
  {w₁ : ι → ℂ} {F : ℍ → ι → ℂ}
def samples (l : ℤ) (f : ℍ → ℂ) (τ : ℍ) (g : Label N) := atG l f g τ
omit [NeZero N] in
lemma Scalar.signed (h : Scalar N l f) (τ : ℍ) (g : Label N) :
    samples l f τ (negLabel N * g) = (-1:ℂ)^l * samples l f τ g := by
  rw [samples,← h.translate,h.neg,samples]
  unfold atG
  rw [SL_smul_slash]
  rfl
lemma sample_span (τ : ℍ) (γ : Label N) :
    Pi.single γ 1 ∈ Submodule.span ℂ (readings τ id (fun _ : Label N => 1)) := by
  apply reading_single (fun _ => one_ne_zero)
  intro δ h
  by_contra! hs
  have ht := ties (fun _ => one_ne_zero) γ δ hs
  rw [div_one] at ht
  exact h ht.one
namespace Atlas
def select (l : ℤ) (a : ZMod N) : (Label N → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun f i := ∑ x : ZMod N, stdAddChar (-(a*x)) *
    (f (shift x * C.rep i) + (-1:ℂ)^l * f (negLabel N*(shift x * C.rep i)))
  map_add' f g := by
    funext i
    simp only [Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  map_smul' c f := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
omit [Fintype ι] [DecidableEq ι] in
lemma select_samples (hf : Scalar N s f) (l : ℤ) (a : ZMod N) (τ : ℍ) :
    C.select l a (samples s f τ) =
      (1+(-1:ℂ)^(l+s)) • C.projected a s f τ := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul,C.projected_apply hf,mul_sum]
  change ∑ x : ZMod N, _ = _
  apply sum_congr rfl
  intro x _
  rw [hf.signed,samples,zpow_add₀ (by simp : (-1:ℂ) ≠ 0)]
  ring
omit [Fintype ι] in
lemma selects (l : ℤ) (a : ZMod N) (i : ι) :
    C.select l a (Pi.single (C.rep i) 1) = Pi.single i 1 := by
  funext j
  have aux (u : Tag N) : (tagMap u * C.rep j = C.rep i) ↔ (u = 0 ∧ j = i) := by
    rw [← C.view.symm.injective.eq_iff,coord,at_rep,Prod.mk.injEq]
  have hx (x : ZMod N) : shift x * C.rep j = C.rep i ↔ x=0 ∧ j=i := by
    simpa [shift_tag,Prod.mk.injEq] using aux (0,x)
  have hn (x : ZMod N) : negLabel N*(shift x*C.rep j) ≠ C.rep i := by
    rw [← mul_assoc]
    have he : tagMap ((1,x):Tag N) = negLabel N*shift x := by simp [tagMap,orient]
    rw [← he]
    exact fun h => one_ne_zero (congrArg Prod.fst (aux _ |>.mp h).1)
  change ∑ x : ZMod N, _ = _
  simp only [Pi.single_apply,ite_eq_right (hn _),hx]
  by_cases hi : j = i <;> simp [hi]
end Atlas
end GLPrime.Registry
end
end
-- Translation.Extract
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable [Fintype ι] [DecidableEq ι] (C : Atlas N ι)
  {w₁ : ι → ℂ} {F : ℍ → ι → ℂ}
variable {S : Set (ι → ℂ)}
lemma select_one (M : Matrix ι ι ℂ) (hM : M.det ≠ 0) (j : ι)
    (hv : (fun i => M i j) ∈ Submodule.span ℂ S) :
    ∃ v ∈ S, (M.updateCol j v).det ≠ 0 := by
  by_contra! h
  have ht (v : ι → ℂ) (ha : v ∈ Submodule.span ℂ S) :
      (M.updateCol j v).det = 0 := by
    induction ha using Submodule.span_induction with
    | mem v hv => exact h _ hv
    | zero =>
      have he := Matrix.det_updateCol_smul M j 0 (0 : ι → ℂ)
      simpa using he
    | add v w _ _ hv hw => rw [Matrix.det_updateCol_add,hv,hw,add_zero]
    | smul c v _ hv => rw [Matrix.det_updateCol_smul,hv,mul_zero]
  have hh := ht _ hv
  rw [Matrix.updateCol_eq_self] at hh
  exact hM hh
lemma extract_frames (hs : ∀ j, Pi.single j 1 ∈ Submodule.span ℂ S) (T : Finset ι) :
    ∃ M : Matrix ι ι ℂ, M.det ≠ 0 ∧
      (∀ j ∈ T, (fun i => M i j) ∈ S) ∧ ∀ j ∉ T, (fun i => M i j) = Pi.single j 1 := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨1,by simp,by simp,fun j _ => ?_⟩
    funext i
    simp [Pi.single_apply,Matrix.one_apply]
  | @insert j T hj ih =>
    obtain ⟨M,hM,hg,hv⟩ := ih
    obtain ⟨v,hv',hd⟩ := select_one M hM j (show (fun i => M i j) ∈ Submodule.span ℂ S by
      rw [hv j hj]; exact hs j)
    refine ⟨M.updateCol j v,hd,fun k hk => ?_,fun k hk => ?_⟩
    · rcases mem_insert.mp hk with rfl|hk
      · simpa
      simpa only [Matrix.updateCol_ne (show k ≠ j from ne_of_mem_of_not_mem hk hj)] using hg k hk
    rw [mem_insert,not_or] at hk
    simpa only [Matrix.updateCol_ne hk.1] using hv k hk.2
theorem extract (hs : ∀ j, Pi.single j 1 ∈ Submodule.span ℂ S) :
    ∃ M : Matrix ι ι ℂ, M.det ≠ 0 ∧ ∀ j, (fun i => M i j) ∈ S := by
  obtain ⟨M,hM,he,_⟩ := extract_frames hs univ
  exact ⟨M,hM,fun i => he _ (mem_univ _)⟩
def Candidates (ρ : Label N →* Matrix ι ι ℂ) (l : ℤ) (τ : ℍ) :=
  {v : ι → ℂ | ∃ (m : ℤ) (F : ℍ → ι → ℂ), Even (l-m) ∧ F ∈ layer ρ m 0 ∧ F τ = v}
lemma Atlas.same_parity (a : ZMod N) (he : Even (l-s)) :
    C.action l a = C.action s a := by
  have ht : (-1:ℂ)^l = (-1)^s := by
    have hv := he.neg_one_zpow (α:=ℂ)
    rw [zpow_sub₀ (by simp : (-1:ℂ) ≠ 0)] at hv
    exact (div_eq_one_iff_eq (zpow_ne_zero _ (by simp : (-1:ℂ) ≠ 0))).mp hv
  apply MonoidHom.ext
  intro g
  change C.array l a g = C.array s a g
  simp only [Atlas.array,tagChar,scalarSign,ht]
theorem Atlas.full (a : ZMod N) (l : ℤ) (τ : ℍ) (i : ι) :
    Pi.single i 1 ∈ Submodule.span ℂ (Candidates (C.action l a) l τ) := by
  let B := Submodule.span ℂ (Candidates (C.action l a) l τ)
  rw [← C.selects l a i]
  suffices ∀ x ∈ Submodule.span ℂ (readings τ id (fun _ : Label N => 1)),
      C.select l a x ∈ B from this _ (sample_span τ (C.rep i))
  intro x he
  induction he using Submodule.span_induction with
  | mem x hv =>
    obtain ⟨s,f,hf,rfl⟩ := hv
    simp only [one_zpow,one_mul,id_eq]
    change C.select l a (samples s f τ) ∈ B
    rw [C.select_samples hf]
    by_cases hh : Even (l-s)
    · apply B.smul_mem
      apply Submodule.subset_span
      exact ⟨s,_,hh,by rw [C.same_parity a hh];exact C.projected_mem hf a,rfl⟩
    have hn : Odd (l+s) := by
      simp only [Int.even_iff] at hh
      rw [Int.odd_iff];omega
    rw [hn.neg_one_zpow,add_neg_cancel,zero_smul]
    exact B.zero_mem
  | zero => rw [map_zero];exact B.zero_mem
  | add x y _ _ hx hy => rw [map_add];exact B.add_mem hx hy
  | smul c x _ hx => rw [map_smul];exact B.smul_mem _ hx
end GLPrime.Registry
end
end
-- Translation.Enough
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable [Fintype ι] [DecidableEq ι] (C : Atlas N ι)
  {w₁ : ι → ℂ} {F : ℍ → ι → ℂ}
variable {ρ : Label N →* Matrix ι ι ℂ}
lemma adjust_weight (he : Even l) :
    ∃ (u v : ℕ) (n : ℤ), u ≤ 2 ∧ v ≤ 1 ∧ l = 4*(u:ℤ)+6*v+12*n := by
  have hh : l % 12 = 0 ∨ l % 12 = 2 ∨ l % 12 = 4 ∨ l % 12 = 6 ∨ l % 12 = 8 ∨ l % 12 = 10 := by
    obtain ⟨a,ha⟩ := he
    omega
  rcases hh with ht|ht|ht|ht|ht|ht
  · exact ⟨0,0,l/12,by omega,by omega,by omega⟩
  · exact ⟨2,1,l/12-1,by omega,by omega,by omega⟩
  · exact ⟨1,0,l/12,by omega,by omega,by omega⟩
  · exact ⟨0,1,l/12,by omega,by omega,by omega⟩
  · exact ⟨2,0,l/12,by omega,by omega,by omega⟩
  · exact ⟨1,1,l/12,by omega,by omega,by omega⟩
def adjustment (u v : ℕ) (n : ℤ) (τ : ℍ) :=
  E₄ τ ^ u * E₆ τ ^ v * discriminant τ ^ n
lemma adjustment_level (u v : ℕ) (n : ℤ) :
    Level (4*(u:ℤ)+6*v+12*n) n (adjustment u v n) := by
  simpa only [zero_mul,one_mul,zero_add] using!
    ((Level.four.pow u).mul (Level.six.pow v)).mul (Level.delta.zpow discriminant_ne_zero n)
lemma adjust (he : Even l) : ∃ (t : ℤ) (f g : ℍ → ℂ),
    Level l t f ∧ MDiff g ∧ ∀ τ, g τ * f τ = differential τ := by
  obtain ⟨u,v,n,hu,hv,rfl⟩ := adjust_weight he
  refine ⟨_,_,_,adjustment_level u v n,(adjustment_level (2-u) (1-v) (-1-n)).hol,fun τ => ?_⟩
  have he₁ : E₄ τ ^ (2-u) * E₄ τ ^ u = E₄ τ ^ 2 := by rw [← pow_add,Nat.sub_add_cancel hu]
  have he₂ : E₆ τ ^ (1-v) * E₆ τ ^ v = E₆ τ := by
    rw [← pow_add,Nat.sub_add_cancel hv,pow_one]
  have he₃ : discriminant τ ^ (-1-n) * discriminant τ ^ n = (discriminant τ)⁻¹ := by
    rw [← zpow_add₀ (discriminant_ne_zero _),sub_add_cancel,zpow_neg_one]
  unfold adjustment differential
  rw [mul_mul_mul_comm,mul_mul_mul_comm (E₄ τ ^ (2-u)),he₁,he₂,he₃]
lemma as_layer (hf : F ∈ layer ρ s 0) (he : Even (l-s)) :
    ∃ (V : ℍ → ι → ℂ) (t : ℤ) (g : ℍ → ℂ),
      V ∈ layer ρ l t ∧ MDiff g ∧ ∀ τ, g τ • V τ = differential τ • F τ := by
  obtain ⟨n,f,g,hl,hg,he⟩ := adjust he
  obtain ⟨hF,v,hv⟩ := hf
  have hh := hF.times hl
  rw [sub_add_cancel] at hh
  refine ⟨_,(N:ℤ)*n,g,⟨hh,v,?_⟩,hg,fun τ => by rw [smul_smul,he]⟩
  intro i
  simpa only [add_zero,one_mul] using! (hl.lead N).mul (hv i)
theorem Atlas.supply (a : ZMod N) (l : ℤ) : Supply (C.action l a) l := by
  intro τ
  obtain ⟨M,hM,hM'⟩ := extract (C.full a l τ)
  choose w F hw hF hx using hM'
  choose V t g hv hg he using fun j => as_layer (hF j) (hw j)
  refine ⟨F,V,?_,fun i j => (hF j).1.hol i,fun j => ⟨_,_,hv j,hg j,he j⟩⟩
  have hh : atPoint F τ = M := by
    ext i j
    exact congrFun (hx j) i
  rwa [hh]
end GLPrime.Registry
end
end
-- Translation.Homogeneous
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable [Fintype ι] [DecidableEq ι] (C : Atlas N ι)
  {w₁ : ι → ℂ} {F : ℍ → ι → ℂ}
abbrev Joint (N : ℕ) := ZMod N × ZMod 12
def places (γ : Label N) (p : Joint N) := shift p.1 * γ
def phase (p : Joint N) := stdAddChar p.2
lemma norm_std (x : ZMod N) : ‖stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _
omit [NeZero N] in
lemma phase_norm (p : Joint N) : ‖phase p‖ = 1 := norm_std _
lemma joint_single (hN : 5 ≤ N) (τ : ℍ) (γ : Label N) :
    Pi.single 0 1 ∈ Submodule.span ℂ (readings τ (places γ) phase) := by
  have hh : ∀ p : Joint N, phase p ≠ 0 :=
    fun p => norm_ne_zero_iff.mp (by rw [phase_norm];norm_num)
  apply reading_single hh
  intro p hp
  by_contra! he
  have ht := ties hh 0 p he
  rw [places,places,Prod.fst_zero,shift_zero,one_mul] at ht
  have hx : tracePair γ (shift p.1*γ) = 2 := trace_trans _ _
  obtain ⟨hv,hw⟩ := ht.rigid_pair hN (by rw [norm_div,phase_norm,phase_norm,div_one]) hx
  have hu : p.1 = 0 := shift_inj (N:=N)
    ((mul_right_cancel (hv.symm.trans (one_mul γ).symm)).trans shift_zero.symm)
  have hq := (div_eq_one_iff_eq (hh 0)).mp hw
  have hz : p.2 = 0 := ZMod.injective_stdAddChar hq
  exact hp (Prod.ext hu hz).symm
def probe (a : ZMod N) : (Joint N → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ x, stdAddChar (-(a*x)) * ∑ b, f (x,b)
  map_add' f g := by simp [sum_add_distrib,mul_add]
  map_smul' c f := by simp [mul_sum,mul_left_comm]
lemma probe_single (a : ZMod N) : probe a (Pi.single 0 1) = 1 := by
  change ∑ x, stdAddChar (-(a*x)) * ∑ b : ZMod 12, _ = _
  simp [Pi.single_apply,Prod.mk_eq_zero,ite_and]
lemma phase_sum (s : ℤ) :
    ∑ b : ZMod 12, stdAddChar b ^ s = if (s : ZMod 12) = 0 then 12 else (0:ℂ) := by
  simp_rw [← AddChar.map_zsmul_eq_zpow,zsmul_eq_mul,mul_comm (s:ZMod 12)]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),ZMod.card]
  split <;> norm_num
omit [Fintype ι] [DecidableEq ι] in
lemma Atlas.probe_apply (hf : Scalar N s f) (i : ι) (τ : ℍ) (a : ZMod N) :
    probe a (fun p => phase p ^ s * atG s f (places (C.rep i) p) τ) =
    (if (s:ZMod 12) = 0 then 12 else 0) * C.projected a s f τ i := by
  rw [C.projected_apply hf,mul_sum]
  change ∑ x : ZMod N, _ = _
  refine sum_congr rfl fun x _ => ?_
  simp only [places,phase,← sum_mul,phase_sum]
  ring
omit [Fintype ι] [DecidableEq ι] in
lemma Atlas.some_weight (hN : 5 ≤ N) (τ : ℍ) (a : ZMod N) (i : ι) :
    ∃ (s : ℤ) (f : ℍ → ℂ), Scalar N s f ∧ (12:ℤ) ∣ s ∧ C.projected a s f τ i ≠ 0 := by
  by_contra! hn
  have ht : ∀ x ∈ Submodule.span ℂ (readings τ (places (C.rep i)) phase), probe a x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s,f,hf,rfl⟩ := hx
      rw [C.probe_apply hf]
      split
      next hs =>
        have hv : (12:ℤ) ∣ s := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hs
        rw [hn s f hf hv,mul_zero]
      exact zero_mul _
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
    | smul c x _ hx => rw [map_smul,hx,smul_zero]
  exact one_ne_zero ((probe_single a).symm.trans (ht _ (joint_single hN τ _)))
end GLPrime.Registry
end
end
-- Translation.Avoid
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable [Fintype ι] [DecidableEq ι] (C : Atlas N ι)
  {w₁ : ι → ℂ} {F : ℍ → ι → ℂ}
variable {ρ : Label N →* Matrix ι ι ℂ}
lemma times_level (hf : F ∈ layer ρ s t) (hg : Level l h g) :
    (fun z => g z • F z) ∈ layer ρ (l+s) ((N:ℤ)*h+t) := by
  obtain ⟨hF,v,hv⟩ := hf
  refine ⟨hF.times hg,v,fun i => ?_⟩
  simpa only [one_mul] using! (hg.lead N).mul (hv i)
lemma Atlas.some_zero (hN : 5 ≤ N) (τ : ℍ) (a : ZMod N) (i : ι) :
    ∃ (F : ℍ → ι → ℂ) (t : ℤ), F ∈ layer (C.action 0 a) 0 t ∧ F τ i ≠ 0 := by
  obtain ⟨s,f,hf,⟨n,rfl⟩,hx⟩ := C.some_weight hN τ a i
  have h₀ : C.action (12*n) a = C.action 0 a := C.same_parity a
    ⟨6*n,by ring⟩
  have ht := times_level (C.projected_mem hf a) (Level.delta.zpow discriminant_ne_zero (-n))
  rw [h₀,show 12*(-n)+12*n=0 by ring] at ht
  exact ⟨_,_,ht,mul_ne_zero (zpow_ne_zero _ (discriminant_ne_zero _)) hx⟩
lemma avoid (ρ : Label N →* Matrix ι ι ℂ) (τ : ℍ) (S : Finset ι)
    (hv : ∀ i, ∃ (F : ℍ → ι → ℂ) (t : ℤ), F ∈ layer ρ 0 t ∧ F τ i ≠ 0) :
    ∃ (F : ℍ → ι → ℂ) (t : ℤ), F ∈ layer ρ 0 t ∧ ∀ i ∈ S, F τ i ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,Submodule.zero_mem _,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨F,t,hF,hS⟩ := ih
    obtain ⟨G,s,hG,hi⟩ := hv i
    obtain ⟨c,hc⟩ := (Set.finite_range (fun j => -F τ j/G τ j)).exists_notMem
    refine ⟨F+c • G,min t s,(layer ρ 0 (min t s)).add_mem
      (layer_antitone (min_le_left _ _) hF)
      (Submodule.smul_mem _ _ (layer_antitone (min_le_right _ _) hG)),fun j hj => ?_⟩
    change F τ j + c*G τ j ≠ 0
    by_cases hg : G τ j = 0
    · rw [hg,mul_zero,add_zero]
      apply hS
      exact mem_of_mem_insert_of_ne hj (fun e => hi (e ▸ hg))
    intro h
    apply hc
    exact ⟨j,(div_eq_iff hg).mpr (by linear_combination -h)⟩
lemma Atlas.fiber (hN : 5 ≤ N) (a : ZMod N) (τ : ℍ) :
    ∃ (F : ℍ → ι → ℂ) (t : ℤ), F ∈ layer (C.action 0 a) 0 t ∧ ∀ i, F τ i ≠ 0 := by
  simpa only [mem_univ,forall_const] using avoid _ τ univ (C.some_zero hN τ a)
end GLPrime.Registry
end
end
-- Translation.Transport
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable [Fintype ι] [DecidableEq ι] (C : Atlas N ι)
  {w₁ : ι → ℂ} {F : ℍ → ι → ℂ}
variable {G : ℍ → ι → ℂ}
lemma tagChar_translate (l : ℤ) (a b : ZMod N) (u : Tag N) :
    tagChar 0 b u * tagChar l a u = tagChar l (a+b) u := by
  simp only [tagChar,scalarSign,zpow_zero,ite_self,one_mul,add_mul,AddChar.map_add_eq_mul]
  ring
lemma Atlas.transport (a b : ZMod N) (l : ℤ) (hF : F ∈ layer (C.action 0 b) 0 t)
    (hG : G ∈ layer (C.action l a) l s) :
    (fun z => Matrix.diagonal (F z) *ᵥ G z) ∈ layer (C.action l (a+b)) l (t+s) := by
  obtain ⟨hF,u,hu⟩ := hF
  obtain ⟨hG,v,hv⟩ := hG
  refine ⟨⟨fun i => ?_,fun A z => ?_⟩,fun i => u i * v i,fun i => ?_⟩
  · simp only [Matrix.mulVec_diagonal]
    exact (hF.hol i).mul (hG.hol i)
  · funext i
    simp only [Matrix.mulVec_diagonal,hF.law,hG.law,Pi.smul_apply,smul_eq_mul,C.value,
      Atlas.sectionAt,← tagChar_translate,top,zpow_zero]
    ring
  simp only [Matrix.mulVec_diagonal]
  exact (hu i).mul (hv i)
theorem Atlas.relates (hN : 5 ≤ N) (a b : ZMod N) (l : ℤ) :
    Relates (C.action l a) (C.action l b) l := by
  intro τ
  obtain ⟨F,t,hF,hv⟩ := C.fiber hN (b-a) τ
  refine ⟨fun z => Matrix.diagonal (F z),?_,?_,?_⟩
  · intro i j
    by_cases hi : i = j
    · subst j;simp only [Matrix.diagonal_apply_eq];exact hF.1.hol _
    simp only [Matrix.diagonal_apply_ne _ hi]
    exact mdifferentiable_const
  · rw [Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => hv i
  intro s G hG
  have ht := C.transport _ _ _ hF hG
  rw [add_sub_cancel] at ht
  exact ⟨_,ht⟩
theorem Atlas.common (hN : 5 ≤ N) (ha : a ≠ 0) (hb : b ≠ 0) (hl : 2 ≤ l) :
    score (C.action l a) l = score (C.action l b) l :=
  score_eq (C.relates hN a b l) (C.relates hN b a l) (C.supply _ _) (C.supply _ _)
    (C.reduced ha _) (C.reduced hb _) hl
end GLPrime.Registry
end
end
-- Ledger.Conjugate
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable [Fintype ι] [DecidableEq ι] (C : Atlas N ι)
  {w₁ : ι → ℂ} {F : ℍ → ι → ℂ}
lemma shift_left (x : ZMod N) (γ : Label N) :
    (shift x*γ).val.val = !![1,x;0,1] * γ.val.val := by
  change (shift x).val.val * _ = _
  rw [shift_matrix]
lemma shift_right (x : ZMod N) (γ : Label N) :
    (γ*shift x).val.val = γ.val.val * !![1,x;0,1] := by
  change _ * (shift x).val.val = _
  rw [shift_matrix]
lemma signed_unipotent (hN : 5 ≤ N) (h : γ * shift x = tagMap u * γ) : u.1 = 0 := by
  have he : tracePair γ (γ * shift x) = 2 := by
    rw [tracePair,inv_mul_cancel_left]
    change (shift x).val.val 0 0 + (shift x).val.val 1 1 = 2
    simp [shift_matrix,one_add_one_eq_two]
  by_contra hh
  rw [h,trace_comm,mul_inv_cancel_right,tagMap,orient,ite_eq_right hh] at he
  have hs : (negLabel N * shift u.2).val.val = - !![1,u.2;0,1] := by
    change (negLabel N).val.val * (shift u.2).val.val = _
    rw [neg_matrix,shift_matrix,neg_one_mul]
  change (negLabel N * shift u.2).val.val 0 0 + (negLabel N * shift u.2).val.val 1 1 = 2 at he
  rw [hs] at he
  simp at he
  have hd : (N:ℤ) ∣ 4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    rw [Int.cast_ofNat]
    linear_combination -he)
  have := Int.le_of_dvd (by norm_num : (0:ℤ) < 4) hd
  omega
lemma shift_stop (hN : 5 ≤ N) (h : γ * shift x = tagMap u * γ) :
    γ.val 1 0 * x = 0 := by
  rw [tagMap,orient,ite_eq_left (signed_unipotent hN h),one_mul] at h
  have he := congrArg (fun g : Label N => g.val.val) h
  change (γ * shift x).val.val = (shift u.2 * γ).val.val at he
  rw [shift_left,shift_right] at he
  have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod N) => M 1 1) he
  simpa [Matrix.mul_apply,Fin.sum_univ_two] using hi
omit [NeZero N] in
lemma short_det (h : γ.val 1 0 * x = 0) : γ.val 0 0 * γ.val 1 1 * x = x := by
  have hd := γ.val.property
  rw [Matrix.det_fin_two] at hd
  linear_combination x*hd + γ.val 0 1 * h
lemma shift_go (h : γ.val 1 0 * x = 0) :
    γ * shift x = tagMap (0,γ.val 0 0 ^ 2*x) * γ := by
  simp only [tagMap,orient,ite_true,one_mul]
  apply Subtype.ext
  apply Subtype.ext
  change (γ * shift x).val.val = (shift _ * γ).val.val
  rw [shift_right,shift_left]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,h]
  · linear_combination γ.val 0 0 ^ 2 * h
  · linear_combination -γ.val 0 0 * short_det h
lemma Atlas.diag (hN : 5 ≤ N) (l : ℤ) (a x : ZMod N) (i : ι) :
    C.action l a (shift x) i i = if (C.rep i).val 1 0 * x = 0
      then stdAddChar (a*((C.rep i).val 0 0 ^ 2*x)) else 0 := by
  change C.array l a (shift x) i i = _
  by_cases hw : (C.rep i).val 1 0 * x = 0
  · simp only [array,Matrix.of_apply,shift_go hw,origin,offset,C.coord,
      hw,ite_true,tagChar,scalarSign,one_mul]
  have hn : C.origin (C.rep i * shift x) ≠ i := by
    intro hi
    have he := C.expand (C.rep i * shift x)
    rw [hi] at he
    exact hw (shift_stop hN he.symm)
  simp [array,hn,hw]
omit [NeZero N] in
lemma short_square (h : γ.val 1 0 * x = 0) :
    γ.val 0 0 ^ 2 * (γ.val 1 1 ^ 2 * x) = x := by
  linear_combination (γ.val 0 0 * γ.val 1 1 + 1) * short_det h
end GLPrime.Registry
end
end
-- Ledger.Orbit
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable [Fintype ι] [DecidableEq ι] (C : Atlas N ι)
  {w₁ : ι → ℂ} {F : ℍ → ι → ℂ}
lemma change_variable (γ : Label N) (a b : ZMod N) :
    (∑ x : ZMod N, stdAddChar (-(x*b)) *
      (if γ.val 1 0 * x = 0 then stdAddChar (a*(γ.val 0 0 ^ 2*x)) else 0)) =
    ∑ x : ZMod N, if γ.val 1 0 * x = 0 then
      stdAddChar (x*(a - γ.val 1 1 ^ 2*b)) else 0 := by
  simp only [mul_ite,mul_zero,← sum_filter]
  symm
  have hh (x c : ZMod N) (hx : γ.val 1 0 * x = 0) :
      γ.val 1 0 * (c ^ 2 * x) = 0 := by rw [mul_left_comm,hx,mul_zero]
  refine sum_bij' (fun x _ => γ.val 1 1 ^ 2 * x) (fun x _ => γ.val 0 0 ^ 2 * x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,hh _ _ (mem_filter.mp hx).2⟩
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,hh _ _ (mem_filter.mp hx).2⟩
  · intro x hx
    exact short_square (γ:=γ) (mem_filter.mp hx).2
  · intro x hx
    rw [mul_left_comm]
    exact short_square (γ:=γ) (mem_filter.mp hx).2
  intro x hx
  rw [short_square (γ:=γ) (mem_filter.mp hx).2,← AddChar.map_add_eq_mul]
  congr 1
  ring
lemma std_single (a : ZMod N) :
    ∑ x : ZMod N, stdAddChar (x*a) = if a=0 then (N:ℂ) else 0 := by
  simpa [eq_comm] using std_sum (0:ZMod N) a
lemma expand_orbit (d w a b : ZMod N) :
    (∑ x : ZMod N, if w*x=0 then stdAddChar (x*(a-d^2*b)) else 0) =
    ∑ r : ZMod N, if a = d^2*b+w*r then (1:ℂ) else 0 := by
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  apply mul_left_cancel₀ hN
  calc
    _ = ∑ x : ZMod N, ∑ r : ZMod N, stdAddChar (x*(a-(d^2*b+w*r))) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have he (r : ZMod N) : x*(a-(d^2*b+w*r)) = r*(-(w*x)) + x*(a-d^2*b) := by ring
      simp_rw [he,AddChar.map_add_eq_mul,← sum_mul,std_single,neg_eq_zero]
      split <;> simp
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun r _ => ?_
      simp [std_single,sub_eq_zero]
lemma Atlas.mult (hN : 5 ≤ N) (l : ℤ) (a b : ZMod N) :
    multiplicity (C.action l a) b =
    (∑ i : ι, ∑ r : ZMod N, if a = (C.rep i).val 1 1 ^ 2*b+(C.rep i).val 1 0*r
      then (1:ℂ) else 0) / N := by
  unfold multiplicity
  simp only [Matrix.trace,Matrix.diag_apply,C.diag hN,mul_sum]
  rw [sum_comm]
  simp_rw [change_variable,expand_orbit]
end GLPrime.Registry
end
end
-- Ledger.Bottom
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable [Fintype ι] [DecidableEq ι] (C : Atlas N ι)
  {w₁ : ι → ℂ} {F : ℍ → ι → ℂ}
open DM (bottom)
omit [NeZero N] in
lemma bottom_exists {c : ZMod N} (hd : IsCoprime c d) :
    ∃ γ : Label N, bottom γ = (c,d) := by
  obtain ⟨c',d',hc,hd',ht⟩ := RamanujanPeterssonGeneral.isCoprime_exists_int_lifts_an1 hd
  obtain ⟨γ,hcγ,hdγ⟩ := ht.exists_SL2_row 1
  refine ⟨label _ γ,?_⟩
  change ((↑(γ 1 0):ZMod N), (↑(γ 1 1):ZMod N)) = _
  rw [hcγ,hdγ,hc,hd']
omit [NeZero N] in
lemma bottom_shift (γ : Label N) (x : ZMod N) : bottom (shift x*γ) = bottom γ := by
  rw [← DM.label_lift γ,shift,← map_mul,DM.label_trans]
lemma bottom_phase (h : bottom γ = bottom δ) : ∃ t : ZMod N, shift t*δ = γ := by
  obtain ⟨i,_,hi⟩ := DM.translate_to (DM.lift δ) γ (by rw [DM.label_lift];exact h)
  rw [map_mul,DM.label_lift] at hi
  exact ⟨i,by rw [← Int.cast_natCast,shift_int,hi]⟩
omit [NeZero N] in
lemma bottom_orient (γ : Label N) (p : ZMod 2) :
    bottom (orient N p*γ) = if p=0 then bottom γ else -(bottom γ) := by
  unfold orient
  split
  · simp
  have he : (negLabel N*γ).val.val = -γ.val.val := by
    change (negLabel N).val.val * γ.val.val = _
    rw [neg_matrix,neg_one_mul]
  change ((negLabel N*γ).val.val 1 0,(negLabel N*γ).val.val 1 1) = _
  rw [he]
  rfl
namespace Atlas
def row (t : ι × ZMod 2) := bottom (orient N t.2 * C.rep t.1)
omit [Fintype ι] [DecidableEq ι] in
lemma row_inj : Function.Injective C.row := by
  rintro ⟨i,p⟩ ⟨j,q⟩ he
  obtain ⟨t,ht⟩ := bottom_phase he
  change shift t * (orient N q * C.rep j) = orient N p * C.rep i at ht
  have hh : C.view ((q,t),j) = C.view ((p,0),i) := by
    change tagMap (q,t)*C.rep j = tagMap (p,0)*C.rep i
    simp only [tagMap,shift_zero,mul_one]
    rw [← mul_assoc,orient_comm] at ht
    exact ht
  have hh' := C.view.injective hh
  simp at hh'
  simp [hh'.1.1,hh'.2]
omit [Fintype ι] [DecidableEq ι] in
lemma row_exists {c : ZMod N} (h : IsCoprime c d) : ∃ t, C.row t = (c,d) := by
  obtain ⟨γ,hγ⟩ := bottom_exists h
  obtain ⟨⟨⟨p,x⟩,i⟩,rfl⟩ := C.bij.2 γ
  refine ⟨(i,p),?_⟩
  change bottom (tagMap (p,x) * C.rep i) = _ at hγ
  simp only [tagMap] at hγ
  rw [← orient_comm,mul_assoc,bottom_shift] at hγ
  exact hγ
end Atlas
omit [DecidableEq ι] in
lemma Atlas.sum_rows (f : ZMod N → ZMod N → ℂ)
    (he : ∀ c d, f (-c) (-d) = f c d)
    (hz : ∀ c d, ¬ IsCoprime c d → f c d = 0) :
    2 * (∑ i, f ((C.rep i).val 1 0) ((C.rep i).val 1 1)) =
    ∑ c : ZMod N, ∑ d : ZMod N, f c d := by
  let F (q : ZMod N × ZMod N) := f q.1 q.2
  rw [← Fintype.sum_prod_type' f]
  change _ = ∑ t : ZMod N × ZMod N, F t
  have hs : ∑ t, F (C.row t) = ∑ t, F t := by
    refine Fintype.sum_of_injective C.row C.row_inj _ _ ?_ (fun i => rfl)
    rintro ⟨c,d⟩ h
    exact hz c d (fun h' => h (C.row_exists h'))
  rw [← hs,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hv (p : ZMod 2) : F (C.row (i,p)) = f ((C.rep i).val 1 0) ((C.rep i).val 1 1) := by
    simp only [Atlas.row,bottom_orient]
    split
    · rfl
    exact he _ _
  simp [hv,ZMod.card]
end GLPrime.Registry
end
end
-- Ledger.Weighted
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable [Fintype ι] [DecidableEq ι] (C : Atlas N ι)
  {w₁ : ι → ℂ} {F : ℍ → ι → ℂ}
variable {ψ : DirichletCharacter ℂ N}
def rowSum (ψ : DirichletCharacter ℂ N) (b c d : ZMod N) :=
  ∑ r : ZMod N, ψ (d^2*b+c*r)
def triSum (ψ : DirichletCharacter ℂ N) (b : ZMod N) : ℂ :=
  (∑ c : ZMod N, ∑ d : ZMod N, rowSum ψ b c d) / N
lemma flip_row (ψ : DirichletCharacter ℂ N) (b c d : ZMod N) :
    rowSum ψ b (-c) (-d) = rowSum ψ b c d := by
  let g (r : ZMod N) := ψ (d^2*b+c*r)
  simpa [g,rowSum,neg_sq] using Equiv.sum_comp (Equiv.neg (ZMod N)) g
lemma trivial_row (ψ : DirichletCharacter ℂ N) (b c d : ZMod N) (h : ¬ IsCoprime c d) :
    rowSum ψ b c d = 0 := by
  refine sum_eq_zero fun r _ => ψ.map_nonunit ?_
  intro hu
  apply h
  obtain ⟨u,hu⟩ := hu
  refine ⟨↑(u⁻¹)*r,↑(u⁻¹)*d*b,?_⟩
  calc
    _ = ↑(u⁻¹)*(d^2*b+c*r) := by ring
    _ = 1 := by rw [← hu,Units.inv_mul]
lemma Atlas.mult_twisted (hN : 5 ≤ N) (l : ℤ) (ψ : DirichletCharacter ℂ N) (b : ZMod N) :
    2 * ∑ a, ψ a * multiplicity (C.action l a) b = triSum ψ b := by
  have hh : ∑ a, ψ a * multiplicity (C.action l a) b =
      (∑ i, rowSum ψ b ((C.rep i).val 1 0) ((C.rep i).val 1 1)) / N := by
    simp only [C.mult hN,← mul_div_assoc,mul_sum,← sum_div]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp [rowSum,mul_ite]
  rw [hh,← mul_div_assoc,C.sum_rows _ (flip_row ψ b) (trivial_row ψ b),triSum]
end GLPrime.Registry
end
end
-- Ledger.Balance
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable [Fintype ι] [DecidableEq ι] (C : Atlas N ι)
  {w₁ : ι → ℂ} {F : ℍ → ι → ℂ}
variable {ψ : DirichletCharacter ℂ N}
def boundary (ψ : DirichletCharacter ℂ N) : ℂ :=
  (∑ b : ZMod N, ((b-1).val:ℂ) * triSum ψ b) / N
def Atlas.rankSum (l : ℤ) (ψ : DirichletCharacter ℂ N) : ℂ :=
  ∑ a : ZMod N, ψ a * Module.finrank ℂ (layer (C.action l a) l 1)
lemma Atlas.score_cancel (hN : 5 ≤ N) (hl : 2 ≤ l) (hψ : ψ ≠ 1) :
    ∑ a : ZMod N, ψ a * score (C.action l a) l = 0 := by
  have : Fact (1 < N) := ⟨by omega⟩
  have he : ∑ a, ψ a * score (C.action l a) l =
      ∑ a, ψ a * score (C.action l 1) l := by
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a=0
    · simp [ha,ψ.map_nonunit (not_isUnit_zero : ¬ IsUnit (0:ZMod N))]
    rw [C.common hN ha one_ne_zero hl]
  rw [he,← sum_mul,MulChar.sum_eq_zero_of_ne_one hψ,zero_mul]
theorem Atlas.balance (hN : 5 ≤ N) (hl : 2 ≤ l) (hψ : ψ ≠ 1) :
    2 * C.rankSum l ψ = -boundary ψ := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have ht := C.score_cancel hN hl hψ
  simp only [score,mul_add,sum_add_distrib] at ht
  have he : 2 * ∑ a, ψ a * excess (C.action l a) =
      ∑ b : ZMod N, ((b-1).val:ℂ) * triSum ψ b := by
    simp only [excess,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← C.mult_twisted hN l ψ b]
    simp only [mul_sum]
    exact sum_congr rfl fun a _ => by ring
  rw [boundary,← he,eq_neg_of_add_eq_zero_right ht,mul_neg,neg_div,neg_neg]
  rw [rankSum,eq_div_iff hn]
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl fun a _ => by ring
end GLPrime.Registry
end
end
-- Ledger.Primitive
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
open ZMod (stdAddChar)
open scoped Matrix
variable [NeZero N] {p q : ZMod 2} {d e a b x y : ZMod N}
variable {u v : Tag N}
variable [Fintype ι] [DecidableEq ι] (C : Atlas N ι)
  {w₁ : ι → ℂ} {F : ℍ → ι → ℂ}
variable {ψ : DirichletCharacter ℂ N}
lemma dual_sum (ψ : DirichletCharacter ℂ N) (z : ZMod N) :
    (N:ℂ)* ψ z = ∑ j, stdAddChar (j*z) * ZMod.dft ψ j := by
  have ht := congrFun (ZMod.dft_dft (ψ : ZMod N → ℂ)) (-z)
  rw [ZMod.dft_apply] at ht
  simpa only [mul_neg,neg_neg,smul_eq_mul] using ht.symm
lemma row_vanish (hψ : ψ.IsPrimitive) {c : ZMod N} (hc : c ≠ 0) (b d : ZMod N) :
    rowSum ψ b c d = 0 := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  simp only [rowSum,mul_sum,dual_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : IsUnit j
  · have h : j*c ≠ 0 := fun he => hc (hj.mul_left_cancel (he.trans (mul_zero j).symm))
    have he (r : ZMod N) : j*(d^2*b+c*r) = r*(j*c) + j*(d^2*b) := by ring
    simp_rw [he,AddChar.map_add_eq_mul,← sum_mul,std_single]
    simp [h]
  have hz : ¬ IsUnit (-j) := by simpa using hj
  simp [hψ.fourierTransform_eq_inv_mul_gaussSum,(ψ⁻¹).map_nonunit hz]
lemma tri_primitive (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (b : ZMod N) :
    triSum ψ b = (Nat.totient N:ℂ)*ψ b := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold triSum
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · have hh (d : ZMod N) : ψ (d^2) = (1 : DirichletCharacter ℂ N) d := by
      rw [map_pow,← MulChar.pow_apply' _ two_ne_zero,hs]
    simp only [rowSum,zero_mul,add_zero,map_mul,hh,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul,← mul_sum,← sum_mul,MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient]
    field_simp
  exact fun c _ hc => sum_eq_zero fun d _ => row_vanish hψ hc _ _
end GLPrime.Registry
end
end
-- Ledger.Residues
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
lemma tri_scale (ψ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) (b : ZMod N) :
    triSum ψ (u*b) = ψ u * triSum ψ b := by
  rw [triSum,triSum,← mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold rowSum
  rw [← u.mulLeft_bijective.sum_comp (fun r => ψ (d^2*(u*b)+c*r)),mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [← map_mul]
  congr 1
  ring
lemma tri_cancel (hψ : ψ ≠ 1) : ∑ b, triSum ψ b = 0 := by
  obtain ⟨u,hu⟩ := MulChar.ne_one_iff.mp hψ
  refine eq_zero_of_mul_eq_self_left hu ?_
  simp only [mul_sum,← tri_scale]
  exact u.mulLeft_bijective.sum_comp _
lemma sum_val (f : ℕ → ℂ) : (∑ x : ZMod N, f x.val) = ∑ i ∈ range N, f i := by
  refine sum_bij' (fun x _ => x.val) (fun i _ => (i:ZMod N)) ?_ ?_ ?_ ?_ ?_
  · exact fun x _ => mem_range.mpr x.val_lt
  · exact fun i _ => mem_univ _
  · exact fun x _ => ZMod.natCast_zmod_val x
  · exact fun i hi => ZMod.val_natCast_of_lt (mem_range.mp hi)
  exact fun _ _ => rfl
lemma sum_reps (f : ZMod N → ℂ) : (∑ x, f x) = ∑ i ∈ range N, f (i:ZMod N) := by
  simpa using sum_val (N:=N) (fun i => f i)
lemma sum_blocks (f : ℕ → ℂ) (N p : ℕ) :
    (∑ i ∈ range (N*p), f i) = ∑ j ∈ range p, ∑ i ∈ range N, f (N*j+i) := by
  induction p with
  | zero => simp
  | succ p ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
def mark (N : ℕ) (i : ℕ) := (i:ZMod N)+1
lemma sum_marks (hψ : ψ ≠ 1) : ∑ i ∈ range N, triSum ψ (mark N i) = 0 := by
  unfold mark
  rw [← tri_cancel hψ,← sum_reps (fun x : ZMod N => triSum ψ (x+1))]
  exact Equiv.sum_comp (Equiv.addRight 1) _
def moment (N : ℕ) (f : ℕ → ℂ) : ℂ :=
  (∑ i ∈ range N, (i+1:ℂ) * f i) / N
lemma boundary_moment (hψ : ψ ≠ 1) :
    boundary ψ = moment N (fun i => triSum ψ (mark N i)) := by
  unfold boundary moment
  rw [← Equiv.sum_comp (Equiv.addRight 1) (fun b : ZMod N => ((b-1).val:ℂ) * triSum ψ b)]
  simp only [Equiv.coe_addRight,add_sub_cancel_right,add_mul,one_mul,sum_add_distrib,
    sum_marks hψ,add_zero]
  simpa [mark] using congrArg (· / (N:ℂ)) (sum_val (N:=N)
    (fun i => (i:ℂ)*triSum ψ (mark N i)))
end GLPrime.Registry
end
end
-- Ledger.Moments
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
variable [NeZero p]
lemma moment_lift (hψ : ψ ≠ 1) :
    moment (N*p) (fun i => triSum ψ (mark N i)) = boundary ψ := by
  rw [boundary_moment hψ,moment,moment,sum_blocks]
  have he (j : ℕ) : ∑ i ∈ range N, (↑(N*j+i)+1:ℂ) * triSum ψ (mark N (N*j+i)) =
      ∑ i ∈ range N, (i+1:ℂ) * triSum ψ (mark N i) := by
    have hh (i : ℕ) : mark N (N*j+i) = mark N i := by simp [mark,ZMod.natCast_self]
    simp only [hh,Nat.cast_add,add_assoc,add_mul,sum_add_distrib,← mul_sum,sum_marks hψ,
      mul_zero,zero_add]
  simp_rw [he]
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp
lemma moment_scale (f : ℕ → ℂ) (a : ℂ) (N : ℕ) :
    moment N (fun i => a * f i) = a * moment N f := by
  simp only [moment,← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring
lemma mark_zero (i j : ℕ) (hi : i < p) : mark p (p*j+i) = 0 ↔ i=p-1 := by
  have hp := NeZero.pos p
  simp only [mark,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
  rw [← Nat.cast_add_one,ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  intro h
  rw [show i+1=p by omega]
lemma moment_remove (hp : IsUnit (p : ZMod N)) (hψ : ψ ≠ 1) :
    moment (N*p) (fun i => if mark p i = 0 then triSum ψ (mark N i) else 0) =
      ψ p * boundary ψ := by
  have h : 0 < p := NeZero.pos p
  rw [boundary_moment hψ,moment,moment,Nat.mul_comm N p,sum_blocks,Nat.cast_mul]
  have he (j : ℕ) : (∑ i ∈ range p, (↑(p*j+i)+1:ℂ) *
      (if mark p (p*j+i) = 0 then triSum ψ (mark N (p*j+i)) else 0)) =
      p * (ψ p * ((j+1:ℂ)*triSum ψ (mark N j))) := by
    rw [sum_eq_single_of_mem (p-1) (mem_range.mpr (by omega)),ite_eq_left
      ((mark_zero _ _ (by omega)).mpr rfl)]
    · have hx : p*j+(p-1)+1 = p*(j+1) := by rw [Nat.mul_succ];omega
      rw [← Nat.cast_add_one,hx,mark,← Nat.cast_add_one,hx,Nat.cast_mul,Nat.cast_mul,
        ← hp.unit_spec,tri_scale,Nat.cast_add_one,Nat.cast_add_one,hp.unit_spec,mark]
      ring
    intro i hi hn
    rw [ite_eq_right (mt (mark_zero _ _ (mem_range.mp hi)).mp hn),mul_zero]
  simp_rw [he]
  rw [← mul_sum,← mul_sum]
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp
end GLPrime.Registry
end
end
-- Ledger.Raise
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
variable [NeZero p]
abbrev firstMod (N p : ℕ) := ZMod.castHom (N.dvd_mul_right p) (ZMod N)
abbrev lastMod (N p : ℕ) := ZMod.castHom (p.dvd_mul_left N) (ZMod p)
abbrev raised (p : ℕ) (ψ : DirichletCharacter ℂ N) := ψ.changeLevel (N.dvd_mul_right p)
omit [NeZero N] [NeZero p] in
lemma raised_unit (ψ : DirichletCharacter ℂ N) {x : ZMod (N*p)} (hx : IsUnit x) :
    raised p ψ x = ψ (firstMod N p x) := by
  obtain ⟨u,rfl⟩ := hx
  exact changeLevel_eq_cast_of_dvd ψ _ u
lemma raised_old (hd : p ∣ N) (ψ : DirichletCharacter ℂ N) (x : ZMod (N*p)) :
    raised p ψ x = ψ (firstMod N p x) := by
  by_cases hx : IsUnit x
  · exact raised_unit ψ hx
  rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit]
  intro hu
  apply hx
  obtain ⟨i,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast,ZMod.isUnit_iff_coprime] at hu
  exact (ZMod.isUnit_iff_coprime _ _).mpr (hu.mul_right (hu.of_dvd_right hd))
lemma raised_new (ψ : DirichletCharacter ℂ N) (x : ZMod (N*p)) :
    raised p ψ x = ψ (firstMod N p x) * (1:DirichletCharacter ℂ p) (lastMod N p x) := by
  by_cases hx : IsUnit x
  · rw [raised_unit ψ hx,MulChar.one_apply (hx.map (lastMod N p)),mul_one]
  rw [MulChar.map_nonunit _ hx]
  by_cases ha : IsUnit (firstMod N p x)
  · rw [MulChar.map_nonunit (1:DirichletCharacter ℂ p),mul_zero]
    intro hb
    apply hx
    obtain ⟨i,rfl⟩ := ZMod.natCast_zmod_surjective x
    rw [map_natCast,ZMod.isUnit_iff_coprime] at ha hb
    exact (ZMod.isUnit_iff_coprime _ _).mpr (ha.mul_right hb)
  rw [MulChar.map_nonunit _ ha,zero_mul]
lemma old_fibers (f : ZMod N → ℂ) (p : ℕ) [NeZero p] :
    (∑ x : ZMod (N*p), f (firstMod N p x)) = p * ∑ y, f y := by
  rw [sum_reps,sum_blocks,sum_reps f]
  simp only [map_natCast]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,
    sum_const,card_range,nsmul_eq_mul]
lemma new_fibers (hc : N.Coprime p) (f : ZMod N → ℂ) (g : ZMod p → ℂ) :
    (∑ x : ZMod (N*p), f (firstMod N p x) * g (lastMod N p x)) =
    (∑ i, f i) * (∑ j, g j) := by
  let V (t : ZMod N × ZMod p) := f t.1 * g t.2
  have he := (ZMod.chineseRemainder hc).toEquiv.sum_comp V
  rw [Fintype.sum_prod_type] at he
  simp only [V,← mul_sum,← sum_mul] at he
  rw [← he]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨i,rfl⟩ := ZMod.natCast_zmod_surjective x
  simp
end GLPrime.Registry
end
end
-- Ledger.Factors
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
variable [NeZero p]
lemma row_old (hd : p ∣ N) (ψ : DirichletCharacter ℂ N) (b c d : ZMod (N*p)) :
    rowSum (raised p ψ) b c d = p * rowSum ψ (firstMod N p b) (firstMod N p c)
      (firstMod N p d) := by
  simp only [rowSum,raised_old hd,map_add,map_mul,map_pow]
  exact old_fibers (fun r => ψ ((firstMod N p d)^2*(firstMod N p b)+firstMod N p c*r)) p
lemma tri_old (hd : p ∣ N) (ψ : DirichletCharacter ℂ N) (b : ZMod (N*p)) :
    triSum (raised p ψ) b = p^2 * triSum ψ (firstMod N p b) := by
  let B := firstMod N p b
  have he (c : ZMod (N*p)) :
      ∑ d, rowSum (raised p ψ) b c d = p * (p * ∑ d, rowSum ψ B (firstMod N p c) d) := by
    simp only [row_old hd,← mul_sum]
    rw [old_fibers (rowSum ψ B (firstMod N p c)) p]
  rw [triSum,triSum]
  simp_rw [he,← mul_sum]
  rw [old_fibers (fun c => ∑ d, rowSum ψ B c d) p,Nat.cast_mul]
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  dsimp [B]
  field_simp
lemma row_new (hc : N.Coprime p) (ψ : DirichletCharacter ℂ N) (b c d : ZMod (N*p)) :
    rowSum (raised p ψ) b c d = rowSum ψ (firstMod N p b) (firstMod N p c) (firstMod N p d)
      * rowSum 1 (lastMod N p b) (lastMod N p c) (lastMod N p d) := by
  simp only [rowSum,raised_new,map_add,map_mul,map_pow]
  exact new_fibers hc (fun r => ψ ((firstMod N p d)^2*firstMod N p b+firstMod N p c*r))
    (fun r => (1:DirichletCharacter ℂ p) ((lastMod N p d)^2*lastMod N p b+lastMod N p c*r))
lemma tri_new (hc : N.Coprime p) (ψ : DirichletCharacter ℂ N) (b : ZMod (N*p)) :
    triSum (raised p ψ) b = triSum ψ (firstMod N p b) * triSum 1 (lastMod N p b) := by
  let B := firstMod N p b
  let D := lastMod N p b
  have he (c : ZMod (N*p)) :
      ∑ d, rowSum (raised p ψ) b c d = (∑ d, rowSum ψ B (firstMod N p c) d) *
        ∑ d, rowSum 1 D (lastMod N p c) d := by
    simp only [row_new hc]
    exact new_fibers hc (rowSum ψ B (firstMod N p c)) (rowSum 1 D (lastMod N p c))
  simp only [triSum,he]
  rw [new_fibers hc (fun c => ∑ d, rowSum ψ B c d) (fun c => ∑ d, rowSum 1 D c d),
    Nat.cast_mul,div_mul_div_comm]
end GLPrime.Registry
end
end
-- Ledger.Prime
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
variable [Fact p.Prime]
lemma trivial_sum :
    (∑ x : ZMod p, (1:DirichletCharacter ℂ p) x) = (p:ℂ)-1 := by
  have hp : p.Prime := Fact.out
  rw [MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient,Nat.totient_prime hp,
    Nat.cast_sub hp.one_le,Nat.cast_one]
lemma prime_row (b c : ZMod p) :
    ∑ d, rowSum 1 b c d = p * ((p:ℂ)-1) - if c=0 ∧ b=0 then p * ((p:ℂ)-1) else 0 := by
  by_cases hc : c=0
  · subst c
    by_cases hb : b=0
    · have hz : (1:DirichletCharacter ℂ p) 0 = 0 := MulChar.map_nonunit _ not_isUnit_zero
      simp [hb,rowSum,hz]
    have he (d : ZMod p) :
        (1:DirichletCharacter ℂ p) (d^2*b) = (1:DirichletCharacter ℂ p) d := by
      by_cases hd : d=0
      · simp [hd]
      rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (by positivity)),
        MulChar.one_apply (isUnit_iff_ne_zero.mpr hd)]
    simp only [rowSum,zero_mul,add_zero,he,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
      ← mul_sum,trivial_sum,hb,and_false,ite_false,sub_zero]
  have hu := isUnit_iff_ne_zero.mpr hc
  have he (d : ZMod p) : rowSum 1 b c d = (p:ℂ)-1 := by
    rw [← trivial_sum (p:=p)]
    exact ((Equiv.addLeft (d^2*b)).bijective.comp hu.unit.mulLeft_bijective).sum_comp _
  simp [he,hc,ZMod.card]
  ring
lemma prime_tri (b : ZMod p) :
    triSum 1 b = ((p:ℂ)-1)*(p - if b=0 then (1:ℂ) else 0) := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [triSum]
  simp only [prime_row,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  by_cases hb : b=0 <;> simp [hb] <;> field_simp
end GLPrime.Registry
end
end
-- Ledger.Boundary
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
variable [NeZero p]
lemma boundary_old (hd : p ∣ N) (hψ : ψ ≠ 1) :
    boundary (raised p ψ) = p^2 * boundary ψ := by
  have h' : raised p ψ ≠ 1 := mt (changeLevel_eq_one_iff _).mp hψ
  have hm (i : ℕ) : firstMod N p (mark (N*p) i) = mark N i := by simp [mark]
  rw [boundary_moment h']
  simp_rw [tri_old hd,hm]
  rw [moment_scale,moment_lift hψ]
lemma boundary_new (hp : p.Prime) (hd : ¬p ∣ N) (hψ : ψ ≠ 1) :
    boundary (raised p ψ) = (p-1:ℂ)*(p-ψ p)*boundary ψ := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : N.Coprime p := (hp.coprime_iff_not_dvd.mpr hd).symm
  have hu := (ZMod.isUnit_prime_iff_not_dvd (n:=N) hp).mpr hd
  have h' : raised p ψ ≠ 1 := mt (changeLevel_eq_one_iff _).mp hψ
  let f (i : ℕ) := triSum ψ (mark N i)
  let g (i : ℕ) := if mark p i=0 then f i else 0
  have he (i : ℕ) : triSum (raised p ψ) (mark (N*p) i) =
      ((p:ℂ)-1)*(p * f i - g i) := by
    rw [tri_new hc,prime_tri]
    simp only [firstMod,lastMod,mark,map_add,map_natCast,map_one,f,g]
    by_cases ht : (i:ZMod p)+1=0 <;> simp only [ht,ite_true,ite_false] <;> ring
  rw [boundary_moment h']
  simp_rw [he]
  rw [moment_scale]
  have hm : moment (N*p) (fun i => p * f i - g i) =
      p * moment (N*p) f - moment (N*p) g := by
    rw [← moment_scale]
    simp only [moment,mul_sub,sum_sub_distrib,sub_div]
  rw [hm,moment_lift hψ,moment_remove hu hψ]
  ring
end GLPrime.Registry
end
end
-- Ledger.Extension
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
lemma multiples_induction {Q : ℕ → Prop} (hN : Q N)
    (step : ∀ {m p}, N ∣ m → 0 < m → p.Prime → Q m → Q (m * p))
    {M : ℕ} [NeZero M] (h : N ∣ M) : Q M := by
  obtain ⟨k,rfl⟩ := h
  have hk : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (N*k)))
  suffices ∀ j : ℕ, 0 < j → Q (N*j) from this k hk
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases ht : k = 1
    · simpa [ht] using hN
    let p := k.minFac
    have hp : p.Prime := Nat.minFac_prime ht
    have hd : p ∣ k := Nat.minFac_dvd k
    have hv := Nat.div_pos (Nat.le_of_dvd hk hd) hp.pos
    rw [← Nat.div_mul_cancel hd,← Nat.mul_assoc]
    exact step (N.dvd_mul_right _) (Nat.mul_pos (NeZero.pos _) hv) hp
      (ih _ (Nat.div_lt_self hk hp.one_lt) hv)
lemma boundary_step (hψ : ψ ≠ 1) (hp : p.Prime) [NeZero p] :
    boundary (raised p ψ) =
    (if p ∣ N then (p:ℂ)^2 else (p-1:ℂ)*(p-ψ p)) * boundary ψ := by
  split
  · exact boundary_old ‹_› hψ
  exact boundary_new hp ‹_› hψ
theorem boundary_propagate (hψ : ψ ≠ 1) (F : ℕ → ℂ) (hF : boundary ψ = F N)
    (hstep : ∀ {m p}, N ∣ m → 0 < m → p.Prime →
      F (m*p) = (if p ∣ m then (p:ℂ)^2 else (p-1:ℂ)*(p-ψ p)) * F m)
    {M : ℕ} [NeZero M] (h : N ∣ M) :
    boundary (ψ.changeLevel h) = F M := by
  let Q (m : ℕ) := ∀ (_ : NeZero m) (hd : N ∣ m), boundary (ψ.changeLevel hd) = F m
  suffices Q M from this inferInstance _
  apply multiples_induction (Q:=Q) _ _ h
  · intro _ _
    simpa [changeLevel_self] using hF
  intro m p hm hm' hp ih _ _
  have : NeZero m := ⟨hm'.ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [changeLevel_trans ψ hm (m.dvd_mul_right p),hstep hm hm' hp]
  have h' : ψ.changeLevel hm ≠ 1 := mt (changeLevel_eq_one_iff _).mp hψ
  rw [boundary_step h' hp,ih inferInstance hm]
  split
  · rfl
  next hn =>
    have hu := (ZMod.isUnit_prime_iff_not_dvd (n:=m) hp).mpr hn
    have he : ψ.changeLevel hm p = ψ p := by
      simpa [ZMod.cast_natCast hm] using changeLevel_eq_cast_of_dvd ψ hm hu.unit
    rw [he]
end GLPrime.Registry
end
end
-- Ledger.Zero
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
lemma level_ne_one (hψ : ψ ≠ 1) : N ≠ 1 := by
  intro h
  exact hψ (eq_one_iff_conductor_eq_one.mpr
    (Nat.eq_one_of_dvd_one (h ▸ conductor_dvd_level ψ)))
lemma value_zero (hψ : ψ ≠ 1) :
    LFunction ψ 0 = - (∑ a, ((a-1).val:ℂ) * ψ a) / N := by
  have hn := level_ne_one hψ
  have hp : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [LFunction,ZMod.LFunction,neg_zero,Complex.cpow_zero,one_mul]
  conv_rhs =>
    rw [neg_div,← zero_sub,← zero_mul ((1:ℂ)/2-1/N),
      ← MulChar.sum_eq_zero_of_ne_one hψ,sum_mul,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a = 0
  · simp [ha,ψ.map_zero' hn]
  have ht : (a.val:ℝ) / N ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast ZMod.val_pos.mpr ha) hp,
      (div_lt_one hp).mpr (by exact_mod_cast ZMod.val_lt a)⟩
  rw [ZMod.toAddCircle_apply,Catalan.hurwitzZeta_apply_zero_of_mem_Ioo _ ht,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have hv : (a-1).val = a.val-1 := by
    have hv := ZMod.val_pos.mpr ha
    have h : a-1 = (↑(a.val-1):ZMod N) := by
      rw [Nat.cast_sub hv,ZMod.natCast_zmod_val,Nat.cast_one]
    rw [h,ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) a.val_lt)]
  rw [hv,Nat.cast_sub (ZMod.val_pos.mpr ha),Nat.cast_one]
  ring
theorem boundary_conductor (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (hψ : ψ ≠ 1) :
    boundary ψ = -(Nat.totient N:ℂ) * LFunction ψ 0 := by
  rw [value_zero hψ,boundary]
  simp only [tri_primitive hp hs]
  rw [neg_div,neg_mul_neg,← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring
end GLPrime.Registry
end
end
-- Ledger.Gauss
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
open ZMod (stdAddChar)
omit [NeZero N] in
lemma quad_inv (hs : ψ^2 = 1) : ψ⁻¹ = ψ := by
  rw [← mul_left_cancel_iff (a:=ψ),mul_inv_cancel,← sq,hs]
lemma odd_gauss (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    gaussSum ψ stdAddChar ^ 2 = -(N:ℂ) := by
  have ht := dual_sum ψ 1
  simp only [map_one,mul_one,hp.fourierTransform_eq_inv_mul_gaussSum,quad_inv hs,
    ho.eval_neg,neg_mul,mul_neg,← mul_assoc,sum_neg_distrib,← sum_mul] at ht
  rw [ht,neg_neg,sum_congr (g:=fun j => ψ j * stdAddChar j) rfl
    (fun j _ => mul_comm _ _),sq]
  rfl
lemma odd_gauss_norm (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    ‖gaussSum ψ stdAddChar‖ = Real.sqrt N := by
  rw [← Real.sqrt_sq (norm_nonneg (gaussSum ψ stdAddChar)),← norm_pow,
    odd_gauss hp hs ho,norm_neg,Complex.norm_natCast]
lemma gamma_pair : Complex.Gammaℝ (1+1) = (π:ℂ)⁻¹ := by
  rw [Complex.Gammaℝ_def,show (1+1:ℂ)/2=1 by norm_num,
    show -(1+1:ℂ)/2 = -1 by norm_num,Complex.Gamma_one,Complex.cpow_neg_one,mul_one]
lemma odd_relation (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hψ : ψ ≠ 1) :
    (π:ℂ)*Complex.I*LFunction ψ 0 = gaussSum ψ stdAddChar * LFunction ψ 1 := by
  have he := hp.completedLFunction_one_sub 1
  have hh : (N:ℂ) ^ (1 / 2:ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (Or.inl (by exact_mod_cast NeZero.ne N))
  have ht : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [sub_self,show (1:ℂ)-1/2=1/2 by norm_num,rootNumber,ite_eq_right ho.not_even,pow_one,
    quad_inv hs] at he
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inr (level_ne_one hψ)),ho.gammaFactor_def,
    zero_add,Complex.Gammaℝ_one,div_one,he,LFunction_eq_completed_div_gammaFactor _ _ (.inl one_ne_zero),
    ho.gammaFactor_def,gamma_pair]
  field_simp [Complex.I_ne_zero]
lemma odd_norm (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hψ : ψ ≠ 1) :
    π*‖LFunction ψ 0‖ = √N * ‖LFunction ψ 1‖ := by
  have h := congrArg norm (odd_relation hp hs ho hψ)
  simpa only [norm_mul,odd_gauss_norm hp hs ho,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le] using h
lemma even_zero (he : ψ.Even) (hψ : ψ ≠ 1) : LFunction ψ 0 = 0 := by
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inr (level_ne_one hψ)),
    (gammaFactor_eq_zero_iff_of_even he).mpr ⟨0,by simp⟩,div_zero]
end GLPrime.Registry
end
end
-- Cyclotomy.Reduction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
open ZMod (stdAddChar)
abbrev Integers := integralClosure ℤ ℂ
lemma residue_exists (hp : p.Prime) :
    ∃ Q : Ideal Integers, Q.IsPrime ∧ CharP (Integers ⧸ Q) p := by
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  let P := Ideal.span ({(p:ℤ)} : Set ℤ)
  have : P.IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
  obtain ⟨Q,hQ,h⟩ := P.exists_ideal_over_prime_of_isIntegral_of_isDomain (S:=Integers) (by
    intro z hz
    rw [RingHom.mem_ker,algebraMap_int_eq] at hz
    change (z:Integers) = 0 at hz
    rw [Int.cast_eq_zero] at hz
    rw [hz];exact P.zero_mem)
  refine ⟨Q,hQ,⟨fun x => ?_⟩⟩
  rw [← map_natCast (Ideal.Quotient.mk Q),Ideal.Quotient.eq_zero_iff_mem]
  have he : (x:Integers) ∈ Q ↔ (x:ℤ) ∈ Q.under ℤ := by simp [Ideal.under]
  rw [he,h,Ideal.mem_span_singleton,Int.natCast_dvd_natCast]
def lamp (a : ZMod N) : Integers := ⟨stdAddChar a,by
  apply IsIntegral.of_pow (NeZero.pos N)
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,
    AddChar.map_zero_eq_one]
  exact isIntegral_one⟩
def signValue (hs : ψ^2 = 1) (a : ZMod N) : Integers :=
  ⟨ψ a,by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hs a with ha|ha|ha
    · rw [ha];exact isIntegral_zero
    · rw [ha];exact isIntegral_one
    rw [ha];exact isIntegral_one.neg⟩
def crystal (hs : ψ^2 = 1) : Integers := ∑ a, signValue hs a * lamp a
lemma crystal_val (hs : ψ^2 = 1) :
    (crystal hs:ℂ) = gaussSum ψ stdAddChar := by
  change Integers.val (crystal hs) = _
  rw [crystal,map_sum]
  rfl
lemma crystal_sq (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    crystal hs ^ 2 = -(N:Integers) := by
  apply Subtype.ext
  change Integers.val (crystal hs ^ 2) = Integers.val (- (N:Integers))
  rw [map_pow,map_neg,map_natCast,← odd_gauss hp hs ho]
  exact congrArg (· ^ 2) (crystal_val hs)
lemma lamp_pow (a : ZMod N) (m : ℕ) : lamp a ^ m = lamp ((m:ZMod N)*a) := by
  apply Subtype.ext
  change stdAddChar a ^ m = _
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  rfl
omit [NeZero N] in
lemma sign_odd_power (hs : ψ^2 = 1) (a : ZMod N) (h : Odd p) :
    signValue hs a ^ p = signValue hs a := by
  apply Subtype.ext
  change ψ a ^ p = ψ a
  rw [← MulChar.pow_apply' _ h.pos.ne',
    (MulChar.isQuadratic_iff_sq_eq_one.mpr hs).pow_odd h]
lemma crystal_shift (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (m : ℕ) :
    ∑ a : ZMod N, signValue hs a * lamp ((m:ZMod N)*a) =
      signValue hs m * crystal hs := by
  apply (show Function.Injective Integers.val from fun _ _ h => Subtype.ext h)
  rw [map_sum,map_mul]
  change (∑ a : ZMod N, ψ a * stdAddChar ((m:ZMod N)*a)) = ψ m * (crystal hs:ℂ)
  rw [crystal_val]
  have he := gaussSum_mulShift_of_isPrimitive stdAddChar hp (m:ZMod N)
  rw [quad_inv hs] at he
  exact he
end GLPrime.Registry
end
end
