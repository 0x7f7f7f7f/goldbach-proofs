import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook011Series
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book012Registry, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Registry.Level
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
structure Level (l t : ℤ) (f : ℍ → ℂ) : Prop where
  hol : MDiff f
  law : ∀ A : DM.SL, f ∣[l] A = f
  lead : ∀ (N : ℕ) [NeZero N], Leading N (N*t) f 1
namespace Level
lemma mul (a : Level l t f) (b : Level i h g) :
    Level (l+i) (t+h) (fun τ => f τ * g τ) := by
  refine ⟨a.hol.mul b.hol,fun A => slash_of (fun τ => ?_),fun N _ => ?_⟩
  · rw [slash_val (a.law A),slash_val (b.law A),top_add]; ring
  rw [mul_add]
  simpa using (a.lead N).mul (b.lead N)
lemma inv (a : Level l t f) (h : ∀ τ, f τ ≠ 0) :
    Level (-l) (-t) (fun τ => (f τ)⁻¹) := by
  refine ⟨hol_inv a.hol h,fun A => slash_of (fun τ => ?_),fun N _ => ?_⟩
  · rw [slash_val (a.law A),top,top,zpow_neg,mul_inv]
  rw [mul_neg]
  simpa using (a.lead N).inv one_ne_zero
lemma one : Level 0 0 (fun _ => 1) :=
  ⟨mdifferentiable_const,fun A => slash_of fun τ => by simp [top],
    fun N _ => by rw [mul_zero];exact Leading.const _⟩
lemma pow (a : Level l t f) (n : ℕ) :
    Level (l*n) (t*n) (fun τ => f τ ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [mul_add,pow_succ] using ih.mul a
lemma zpow (a : Level l t f) (h : ∀ τ, f τ ≠ 0) (i : ℤ) :
    Level (l*i) (t*i) (fun τ => f τ ^ i) := by
  rcases Int.eq_nat_or_neg i with ⟨n,rfl|rfl⟩
  · simpa using a.pow n
  simpa using (a.pow n).inv (fun τ => pow_ne_zero _ (h τ))
lemma from_mf (f : ModularForm 𝒮ℒ l) (hf : Tendsto (f : ℍ → ℂ) atImInfty (𝓝 1)) :
    Level l 0 f := by
  refine ⟨f.holo',fun A => ?_,fun N _ => by rw [mul_zero];exact Leading.zero.mpr hf⟩
  rw [SL_slash]
  exact f.slash_action_eq' _ ⟨A,rfl⟩
lemma four : Level 4 0 E₄ := from_mf _ (EisensteinSeries.tendsto_E_atImInfty (k:=4))
lemma six : Level 6 0 E₆ := from_mf _ (EisensteinSeries.tendsto_E_atImInfty (k:=6))
lemma delta : Level 12 1 discriminant := by
  refine ⟨CuspForm.discriminant.holo',fun A => ?_,fun N _ => ?_⟩
  · change (CuspForm.discriminant : ℍ → ℂ) ∣[12] A = ⇑CuspForm.discriminant
    rw [SL_slash]
    exact CuspForm.discriminant.slash_action_eq' _ ⟨A,rfl⟩
  rw [mul_one]
  apply tendsto_atImInfty_tprod_one_sub_eta_q_pow.congr
  intro τ
  rw [discriminant_eq_q_prod,zpow_neg,zpow_natCast,qt_avg,inv_mul_cancel_left₀
    (Function.Periodic.qParam_ne_zero _)]
end Level
def invariant (τ : ℍ) := E₄ τ ^ 3 * (discriminant τ)⁻¹
def differential (τ : ℍ) := E₄ τ ^ 2 * E₆ τ * (discriminant τ)⁻¹
lemma invariant_level : Level 0 (-1) invariant := by
  convert (Level.four.pow 3).mul (Level.delta.inv discriminant_ne_zero) using 1 <;> norm_num
  rfl
lemma differential_level : Level 2 (-1) differential := by
  convert ((Level.four.pow 2).mul Level.six).mul (Level.delta.inv discriminant_ne_zero)
    using 1 <;> norm_num
  rfl
end GLPrime.Registry
end
end

-- Registry.Columns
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
def Lead (N : ℕ) (t : ℤ) (F : ℍ → ι → ℂ) (v : ι → ℂ) :=
  ∀ i, Leading N t (fun τ => F τ i) (v i)
structure VectorForm (ρ : Label N →* Matrix ι ι ℂ) (l : ℤ) (F : ℍ → ι → ℂ) : Prop where
  hol : ∀ i, MDiff (fun τ => F τ i)
  law : ∀ (A : DM.SL) (τ : ℍ),
    F (A • τ) = top l A τ • (ρ (label N A) *ᵥ F τ)
lemma hol_sum {S : Finset κ} {b : κ → ℍ → ℂ} (h : ∀ i ∈ S, MDiff (b i)) :
    MDiff (fun τ => ∑ i ∈ S, b i τ) := by
  simpa only [← Finset.sum_apply] using MDifferentiable.sum h
lemma hol_prod {S : Finset κ} {b : κ → ℍ → ℂ} (h : ∀ i ∈ S, MDiff (b i)) :
    MDiff (fun τ => ∏ i ∈ S, b i τ) := by
  simpa only [← Finset.prod_apply] using MDifferentiable.prod h
lemma limit_bdd (a : Tendsto f atImInfty (𝓝 z)) : IsBoundedAtImInfty f := by
  have h := a.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))
  obtain ⟨B,hB⟩ := atImInfty_mem _ |>.mp h
  exact isBoundedAtImInfty_iff.mpr ⟨‖z‖+1,B,fun τ ht => le_of_lt (hB τ ht)⟩
namespace VectorForm
lemma slide (h : VectorForm ρ l F) (A : DM.SL) (i : ι) :
    (fun τ => F τ i) ∣[l] A = fun τ => (ρ (label N A) *ᵥ F τ) i :=
  slash_of (fun τ => by rw [h.law];rfl)
lemma trans_eq (h : VectorForm ρ l F) (n : ℤ) (τ : ℍ) :
    F ((n:ℝ) +ᵥ τ) = ρ (label N (trans n)) *ᵥ F τ := by
  funext i
  exact (at_trans l (fun τ => F τ i) n τ).symm.trans (congrFun (h.slide _ i) τ)
lemma period (h : VectorForm ρ l F) (τ : ℍ) : F ((N:ℝ) +ᵥ τ) = F τ := by
  simpa [trans_kernel] using h.trans_eq N τ
lemma next [NeZero N] (h : VectorForm ρ l F) (a : Lead N t F 0) :
    ∃ v, Lead N (t+1) F v := by
  choose v hv using fun i => (a i).next (h.hol _) (fun τ => congrFun (h.period τ) i)
  exact ⟨v,hv⟩
lemma eig (h : VectorForm ρ l F) (a : Lead N t F v) (n : ℤ) :
    ρ (label N (trans n)) *ᵥ v = omegaN N ^ (n*t) • v := by
  funext i
  have hb := (a i).shift n
  simp only [h.trans_eq] at hb
  refine Leading.unique ?_ hb
  exact Leading.sum univ (fun j τ => ρ (label N (trans n)) i j * F τ j)
    (fun j => ρ (label N (trans n)) i j * v j) (fun j _ => (a j).scale _)
lemma times (h : VectorForm ρ l F) (b : Level s t f) :
    VectorForm ρ (s+l) (fun τ => f τ • F τ) := by
  refine ⟨fun i => b.hol.mul (h.hol i),fun A τ => ?_⟩
  rw [slash_val (b.law A),h.law,top_add,Matrix.mulVec_smul]
  simp only [smul_smul]
  congr 1
  ring
lemma combo {S : Finset κ} {G : κ → ℍ → ι → ℂ} (h : ∀ i ∈ S, VectorForm ρ l (G i)) :
    VectorForm ρ l (fun τ => ∑ i ∈ S, G i τ) := by
  constructor
  · intro i
    simp only [Finset.sum_apply]
    exact hol_sum (b:=fun j τ => G j τ i) fun j hj => (h j hj).hol i
  intro A τ
  rw [Matrix.mulVec_sum,Finset.smul_sum]
  exact sum_congr rfl fun i hi => (h _ hi).law _ _
end VectorForm
end GLPrime.Registry
end
end

-- Registry.Matrices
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
def cols (L : ι → ι → ℂ) := Matrix.of fun i j => L j i
def atPoint (U : ι → ℍ → ι → ℂ) (τ : ℍ) := cols (fun j => U j τ)
def Wt (l : ℤ) (ι : Type*) [Fintype ι] := l*(Fintype.card ι:ℤ)
lemma hol_det (h : ∀ i j, MDiff (fun τ => R τ i j)) :
    MDiff (fun τ => (R τ).det) := by
  simp only [Matrix.det_apply']
  apply hol_sum
  intro p _
  exact mdifferentiable_const.mul (hol_prod (b:=fun j τ => R τ (p j) j) (fun j _ => h _ _))
lemma packet_hol (h : ∀ j, VectorForm ρ l (U j)) : MDiff (fun τ => (atPoint U τ).det) :=
  hol_det (R:=atPoint U) fun i j => (h j).hol i
lemma packet_law (h : ∀ j, VectorForm ρ l (U j)) (A : DM.SL) (τ : ℍ) :
    atPoint U (A • τ) = top l A τ • (ρ (label N A) * atPoint U τ) := by
  ext i j
  exact congrFun ((h j).law A τ) i
lemma packet_rule (h : ∀ j, VectorForm ρ l (U j)) (A : DM.SL) (τ : ℍ) :
    (atPoint U (A • τ)).det = top (Wt l ι) A τ *
      ((ρ (label N A)).det * (atPoint U τ).det) := by
  rw [packet_law h,Matrix.det_smul,Matrix.det_mul,Wt,top_mul,zpow_natCast]
lemma packet_lead (h : ∀ j, Lead N (ν j) (U j) (L j)) :
    Leading N (∑ j, ν j) (fun τ => (atPoint U τ).det) (cols L).det := by
  simp only [Matrix.det_apply']
  apply Leading.sum
  intro p _
  exact (Leading.prod univ (fun j τ => U j τ (p j)) (fun j => L j (p j)) ν
    (fun j _ => h j _)).scale _
lemma scalar_bounded [NeZero N] {ξ : Label N → ℂ}
    (hh : MDiff f) (he : ξ 1 = 1) (hlaw : ∀ A τ, f (A • τ) = top l A τ * (ξ (label N A)*f τ))
    (ha : Leading N i f z) (hi : (l.natAbs+1:ℤ)*N ≤ i) : f = 0 := by
  let s : ℤ := -((l.natAbs:ℤ)+1)
  let g (τ : ℍ) := discriminant τ ^ s
  have hg : Level (12*s) s g := by simpa using Level.delta.zpow discriminant_ne_zero s
  have hn : 12*s+l < 0 := by unfold s;omega
  have hr (A : DM.SL) : (fun τ => g τ * f τ) ∣[12*s+l] A =
      fun τ => ξ (label N A)*(g τ * f τ) := by
    apply slash_of
    intro τ
    rw [hlaw,slash_val (hg.law A),top_add]
    ring
  have hv : 0 ≤ (N:ℤ)*s+i := by dsimp [s];rw [mul_neg,mul_comm];omega
  have hw := (hg.lead N).mul ha
  have ht : IsBoundedAtImInfty (fun τ => g τ * f τ) := by
    rcases hv.eq_or_lt with he|hh
    · rw [← he] at hw
      exact limit_bdd (Leading.zero.mp hw)
    exact (hw.later hh).isBoundedAtImInfty
  have hs : Scalar N (12*s+l) (fun τ => g τ*f τ) := by
    refine ⟨hg.hol.mul hh,fun A hA => ?_,fun A => ?_⟩
    · rw [hr,hA,he];simp
    rw [hr]
    exact (const_boundedAtFilter _ _).mul ht
  have h₀ := hs.negative hn
  funext τ
  exact (mul_eq_zero.mp (congrFun h₀ τ)).resolve_left (zpow_ne_zero _ (discriminant_ne_zero _))
def budget (N : ℕ) (ι : Type*) [Fintype ι] (l : ℤ) :=
  ((Wt l ι).natAbs+1:ℤ)*N
lemma total_lt [NeZero N] (h : ∀ j, VectorForm ρ l (U j))
    (hv : ∀ j, Lead N (ν j) (U j) (L j))
    (hd : ∃ τ, (atPoint U τ).det ≠ 0) :
    ∑ j, ν j < budget N ι l := by
  by_contra! ht
  have h₀ := scalar_bounded (ξ:=fun g => (ρ g).det) (packet_hol h)
    (by rw [map_one,Matrix.det_one]) (packet_rule h) (packet_lead hv) ht
  obtain ⟨τ,hτ⟩ := hd
  exact hτ (congrFun h₀ _)
end GLPrime.Registry
end
end

-- Registry.Optimal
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
structure Trial (ρ : Label N →* Matrix ι ι ℂ) (l : ℤ)
    (U : ι → ℍ → ι → ℂ) (ν : ι → ℤ) (L : ι → ι → ℂ) : Prop where
  law : ∀ j, VectorForm ρ l (U j)
  lead : ∀ j, Lead N (ν j) (U j) (L j)
  free : ∃ τ, (atPoint U τ).det ≠ 0
def Eligible (ρ : Label N →* Matrix ι ι ℂ) (l : ℤ) :=
  ∃ U ν L, Trial ρ l U ν L
structure Optimal (ρ : Label N →* Matrix ι ι ℂ) (l : ℤ)
    (U : ι → ℍ → ι → ℂ) (ν : ι → ℤ) (L : ι → ι → ℂ)
    : Prop extends Trial ρ l U ν L where
  high : ∀ U' ν' L', Trial ρ l U' ν' L' → ∑ j, ν' j ≤ ∑ j, ν j
lemma Eligible.optimize [NeZero N] (h : Eligible ρ l) : ∃ U ν L, Optimal ρ l U ν L := by
  let P (x : ℤ) := ∃ U ν L, Trial ρ l U ν L ∧ x = ∑ j, ν j
  have hb : ∃ b, ∀ z, P z → z ≤ b := by
    refine ⟨budget N ι l,fun z hz => ?_⟩
    obtain ⟨_,_,_,h,rfl⟩ := hz
    exact (total_lt h.law h.lead h.free).le
  obtain ⟨U,ν,L,h⟩ := h
  obtain ⟨x,⟨V,ν',L',g,rfl⟩,hx⟩ := Int.exists_greatest_of_bdd hb ⟨_,U,ν,L,h,rfl⟩
  exact ⟨V,ν',L',g,fun U ν L ht => hx _ ⟨U,ν,L,ht,rfl⟩⟩
omit [Fintype ι] in
lemma change_column (U : ι → ℍ → ι → ℂ) (j : ι) (F : ℍ → ι → ℂ) (τ : ℍ) :
    atPoint (Function.update U j F) τ = (atPoint U τ).updateCol j (F τ) := by
  ext i r
  by_cases h : r = j <;> simp [atPoint,cols,h]
lemma Optimal.replace (h : Optimal ρ l U ν L) (j : ι)
    (hf : VectorForm ρ l F) (hx : Lead N t F v) (ht : ν j < t) (τ : ℍ) :
    ((atPoint U τ).updateCol j (F τ)).det = 0 := by
  by_contra hc
  have ha : Trial ρ l (Function.update U j F) (Function.update ν j t) (Function.update L j v) := by
    refine ⟨fun i => ?_,fun i => ?_,τ,by rwa [change_column]⟩
    · by_cases hi : i = j
      · simpa [hi]
      simpa [hi] using h.law i
    by_cases hi : i = j
    · simpa [hi]
    simpa [hi] using h.lead i
  have hb := h.high _ _ _ ha
  have hd : ∑ i, ν i < ∑ i, Function.update ν j t i := by
    refine sum_lt_sum ?_ ⟨j,mem_univ _,by simpa⟩
    intro i _
    by_cases hi : i = j
    · simpa [hi] using ht.le
    simp [hi]
  exact hb.not_gt hd
lemma Optimal.eig (h : Optimal ρ l U ν L) (j : ι) :
    ρ (label N (trans 1)) *ᵥ L j = omegaN N ^ (ν j) • L j := by
  simpa using (h.law j).eig (h.lead j) 1
lemma change_det (A : Matrix ι ι ℂ) (j : ι) (c : ι → ℂ) :
    (A.updateCol j (A *ᵥ c)).det = c j * A.det := by
  have hh : A *ᵥ c = fun k => ∑ i, c i • A k i := by
    ext k
    simp [Matrix.mulVec,dotProduct,mul_comm]
  rw [hh,Matrix.det_updateCol_sum,smul_eq_mul]
end GLPrime.Registry
end
end

-- Registry.Frequencies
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
omit [DecidableEq ι] in
lemma cols_sum (L : ι → ι → ℂ) (v : ι → ℂ) :
    cols L *ᵥ v = ∑ j, v j • L j := by
  funext i
  simp [Matrix.mulVec,dotProduct,cols,Finset.sum_apply,mul_comm]
lemma Optimal.diagonal (h : Optimal ρ l U ν L) (c : ι → ℂ) :
    ρ (label N (trans 1)) *ᵥ (cols L *ᵥ c) =
      cols L *ᵥ fun j => omegaN N ^ (ν j) * c j := by
  rw [cols_sum,Matrix.mulVec_sum,cols_sum]
  exact sum_congr rfl fun i _ => by rw [Matrix.mulVec_smul,h.eig,smul_smul,mul_comm]
lemma Optimal.narrow (h : Optimal ρ l U ν L) {j : ι} (hc : cols L *ᵥ u = 0)
    (hj : u j ≠ 0) (S : Finset ι) :
    ∃ c : ι → ℂ, cols L *ᵥ c = 0 ∧ c j ≠ 0 ∧ ∀ i ∈ S, c i ≠ 0 →
      omegaN N ^ (ν i) = omegaN N ^ (ν j) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨u,hc,hj,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨c,hc,hj,hS⟩ := ih
    by_cases he : omegaN N ^ (ν i) = omegaN N ^ (ν j)
    · refine ⟨c,hc,hj,fun k hk ht => ?_⟩
      rcases mem_insert.mp hk with rfl|hk
      · exact he
      exact hS _ hk ht
    let d (k : ι) := omegaN N ^ (ν k) * c k
    let e := d - omegaN N ^ (ν i) • c
    refine ⟨e,?_,?_,?_⟩
    · have hd : cols L *ᵥ d = 0 := by unfold d;rw [← h.diagonal,hc,Matrix.mulVec_zero]
      unfold e
      rw [Matrix.mulVec_sub,hd,Matrix.mulVec_smul,hc,smul_zero,sub_zero]
    · change omegaN N ^ ν j * c j - omegaN N ^ ν i * c j ≠ 0
      rw [← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm he)) hj
    intro k hk ht
    rcases mem_insert.mp hk with rfl|hk
    · simp [e,d] at ht
    apply hS _ hk
    intro hc'
    simp [e,d,hc'] at ht
lemma Optimal.dependence [NeZero N] (h : Optimal ρ l U ν L) (hd : (cols L).det = 0) :
    ∃ (c : ι → ℂ) (j : ι), cols L *ᵥ c = 0 ∧ c j ≠ 0 ∧
      ∀ i, c i ≠ 0 → ∃ n : ℕ, ν i = ν j + (N:ℤ)*n := by
  obtain ⟨a,ha,hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  obtain ⟨c,hc,hi,hS⟩ := h.narrow hx (show a i ≠ 0 from hi) univ
  let V := univ.filter (fun j => c j ≠ 0)
  obtain ⟨j,hj,hh⟩ := V.exists_min_image ν ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hj' := (mem_filter.mp hj).2
  refine ⟨c,j,hc,hj',fun k hk => ?_⟩
  have he : (ν k : ZMod N) = ν j := (omega_iff _ _).mp
    ((hS k (mem_univ _) hk).trans (hS j (mem_univ _) hj').symm)
  have hd : (N:ℤ) ∣ ν k - ν j :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub,he,sub_self])
  have hv := hh k (mem_filter.mpr ⟨mem_univ _,hk⟩)
  obtain ⟨x,hx⟩ := hd
  have hx' : 0 ≤ x := nonneg_of_mul_nonneg_right (by rw [← hx];omega)
    (show 0 < (N:ℤ) by exact_mod_cast NeZero.pos N)
  exact ⟨x.toNat,by rw [Int.toNat_of_nonneg hx',← hx];omega⟩
end GLPrime.Registry
end
end

-- Registry.Invariant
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
def combine (r : ι → ℕ) (c : ι → ℂ) (U : ι → ℍ → ι → ℂ) (τ : ℍ) :=
  ∑ i, (c i * invariant τ ^ r i) • U i τ
lemma VectorForm.scale (h : VectorForm ρ l F) (a : ℂ) :
    VectorForm ρ l (fun τ => a • F τ) := by
  refine ⟨fun i => mdifferentiable_const.mul (h.hol i),fun A τ => ?_⟩
  rw [h.law,Matrix.mulVec_smul,smul_comm]
lemma VectorForm.mono (h : VectorForm ρ l F) (c : ℂ) (n : ℕ) :
    VectorForm ρ l (fun τ => (c * invariant τ ^ n) • F τ) := by
  simpa only [zero_mul,zero_add,← mul_smul] using
    (h.times (invariant_level.pow n)).scale c
lemma mix (h : ∀ j, VectorForm ρ l (U j)) (r : ι → ℕ) (c : ι → ℂ) :
    VectorForm ρ l (combine r c U) :=
  VectorForm.combo (G:=fun i τ => (c i * invariant τ ^ r i) • U i τ)
    fun j _ => (h j).mono _ _
omit [DecidableEq ι] in
lemma mix_eq (r : ι → ℕ) (c : ι → ℂ) (U : ι → ℍ → ι → ℂ) (τ : ℍ) :
    combine r c U τ = atPoint U τ *ᵥ (fun i => c i * invariant τ ^ r i) :=
  (cols_sum _ _).symm
omit [DecidableEq ι] in
lemma mix_lead [NeZero N] (h : ∀ i, Lead N (ν i) (U i) (L i)) (r : ι → ℕ) (c : ι → ℂ)
    (hr : ∀ i, c i ≠ 0 → ν i = t + (N:ℤ)*r i) :
    Lead N t (combine r c U) (cols L *ᵥ c) := by
  intro j
  simp only [cols_sum,combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Leading.sum
  intro i _
  by_cases hc : c i = 0
  · simpa [hc] using Leading.void N t
  have ht := (((invariant_level.pow (r i)).lead N).mul (h i j)).scale (c i)
  rw [hr i hc,show (N:ℤ)*(-1*(r i:ℤ))+(t+N*r i)=t by ring] at ht
  simpa only [mul_assoc,one_mul] using ht
omit [DecidableEq ι] [Fintype ι] in
lemma pick_orders {c : ι → ℂ} (he : ∀ i, c i ≠ 0 → ∃ n : ℕ, ν i = t+(N:ℤ)*n) :
    ∃ r : ι → ℕ, ∀ i, c i ≠ 0 → ν i = t+(N:ℤ)*r i := by
  choose! r hr using he
  exact ⟨r,hr⟩
theorem Optimal.nonsingular [NeZero N] (h : Optimal ρ l U ν L) : (cols L).det ≠ 0 := by
  intro he
  obtain ⟨c,j,h₀,hc,hm⟩ := h.dependence he
  obtain ⟨r,hr⟩ := pick_orders hm
  have ha := mix_lead h.lead r c hr
  rw [h₀] at ha
  obtain ⟨v,hv⟩ := (mix h.law r c).next ha
  obtain ⟨τ,hτ⟩ := h.free
  have hd := h.replace j (mix h.law r c) hv (by omega) τ
  have hj : r j = 0 := by
    have hn : (N:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have ht : (N:ℤ)*(r j:ℤ) = 0 := by linarith [hr j hc]
    exact_mod_cast (mul_eq_zero.mp ht).resolve_left hn
  rw [mix_eq,change_det,hj,pow_zero,mul_one] at hd
  exact mul_ne_zero hc hτ hd
end GLPrime.Registry
end
end

-- Registry.Replace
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
lemma possible (A : Matrix ι ι ℂ) (h : A.det ≠ 0) (v : ι → ℂ) :
    ∃ c, A *ᵥ c = v :=
  Matrix.mulVec_surjective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)) v
lemma cancel (A : Matrix ι ι ℂ) (h : A.det ≠ 0) :
    Function.Injective A.mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))
lemma hol_extension (hh : MDiff f) (hd : MDiff g) (he : ∃ τ, f τ ≠ 0)
    (h : ∀ τ, f τ ≠ 0 → g τ = 0) : g = 0 := by
  have ht : f * g = 0 := by
    funext τ
    by_cases hv : f τ = 0 <;> simp [hv,h]
  obtain ⟨τ,hτ⟩ := he
  exact ((UpperHalfPlane.mul_eq_zero_iff hh hd).mp ht).resolve_left fun e => hτ (congrFun e τ)
lemma update_lead (h : ∀ i, Lead N (ν i) (U i) (L i)) (j : ι) (hf : Lead N t F v) :
    Leading N (∑ i, Function.update ν j t i)
      (fun τ => ((atPoint U τ).updateCol j (F τ)).det) ((cols L).updateCol j v).det := by
  have ht : ∀ i, Lead N (Function.update ν j t i) (Function.update U j F i)
      (Function.update L j v i) := by
    intro i
    by_cases hi : i = j
    · simpa [hi]
    simpa [hi] using h i
  have he : cols (Function.update L j v) = (cols L).updateCol j v := by
    ext i r
    by_cases hr : r = j <;> simp [cols,hr]
  simpa only [change_column,he] using packet_lead ht
lemma Optimal.ceiling (h : Optimal ρ l U ν L) (hf : VectorForm ρ l F)
    (hx : Lead N t F v) (j : ι) (ht : ν j < t) :
    ((cols L).updateCol j v).det = 0 := by
  have ha := update_lead h.lead j hx
  simp only [h.replace j hf hx ht] at ha
  exact ha.unique (Leading.void _ _)
lemma Optimal.high_zero (h : Optimal ρ l U ν L) (hf : VectorForm ρ l F)
    (hx : Lead N t F v) (ht : ∀ j, ν j < t) : F = 0 := by
  have ha (τ : ℍ) (hd : (atPoint U τ).det ≠ 0) : F τ = 0 := by
    obtain ⟨c,hc⟩ := possible _ hd (F τ)
    have hv : c = 0 := by
      funext j
      have hh := h.replace j hf hx (ht j) τ
      rw [← hc,change_det] at hh
      exact (mul_eq_zero.mp hh).resolve_right hd
    rw [← hc,hv,Matrix.mulVec_zero]
  funext τ i
  exact congrFun (hol_extension (packet_hol h.law) (hf.hol i) h.free
    (fun τ hd => congrFun (ha τ hd) i)) τ
lemma Optimal.relevant [NeZero N] (h : Optimal ρ l U ν L) (hf : VectorForm ρ l F)
    (hx : Lead N t F v) {c : ι → ℂ} (hc : cols L *ᵥ c = v) (j : ι) (hj : c j ≠ 0) :
    ∃ n : ℕ, ν j = t + (N:ℤ)*n := by
  have ht : t ≤ ν j := by
    by_contra! he
    have ha := h.ceiling hf hx j he
    rw [← hc,change_det] at ha
    exact mul_ne_zero hj h.nonsingular ha
  have hd := h.diagonal c
  rw [hc,hf.eig hx,one_mul,← hc,← Matrix.mulVec_smul] at hd
  have he := congrFun (cancel _ h.nonsingular hd) j
  change omegaN N ^ t * c j = omegaN N ^ ν j * c j at he
  have hu := (omega_iff _ _).mp (mul_right_cancel₀ hj he.symm)
  have hv : (N:ℤ) ∣ ν j - t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (by rw [Int.cast_sub,hu,sub_self])
  obtain ⟨x,hx⟩ := hv
  have hx' : 0 ≤ x := nonneg_of_mul_nonneg_right (by rw [← hx];omega)
    (show 0 < (N:ℤ) by exact_mod_cast NeZero.pos N)
  exact ⟨x.toNat,by rw [Int.toNat_of_nonneg hx',← hx];omega⟩
end GLPrime.Registry
end
end

-- Registry.Layers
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
omit [Fintype ι] [DecidableEq ι] in
lemma Lead.down [NeZero N] (a : Lead N t F v) (hl : s < t) :
    Lead N s F 0 := fun i => (a i).before hl
lemma VectorForm.sub (a : VectorForm ρ l F) (b : VectorForm ρ l G) :
    VectorForm ρ l (F-G) := by
  refine ⟨fun i => (a.hol i).sub (b.hol i),fun A τ => ?_⟩
  rw [Pi.sub_apply,a.law,b.law,Pi.sub_apply,Matrix.mulVec_sub,smul_sub]
lemma VectorForm.zero : VectorForm ρ l 0 :=
  ⟨fun _ => mdifferentiable_const,fun A τ => by rw [Pi.zero_apply,Pi.zero_apply,
    Matrix.mulVec_zero,smul_zero]⟩
def layer (ρ : Label N →* Matrix ι ι ℂ) (l t : ℤ) : Submodule ℂ (ℍ → ι → ℂ) := {
  carrier := {F | VectorForm ρ l F ∧ ∃ v, Lead N t F v}
  zero_mem' := ⟨VectorForm.zero,0,fun i => Leading.void _ _⟩
  , add_mem' := by
    rintro F G ⟨hF,v,hv⟩ ⟨hG,w,hw⟩
    refine ⟨⟨fun i => (hF.hol i).add (hG.hol i),fun A τ => ?_⟩,
      v+w,fun i => (hv _).add (hw _)⟩
    rw [Pi.add_apply,hF.law,hG.law,Pi.add_apply,Matrix.mulVec_add,smul_add]
  smul_mem' := by
    rintro c F ⟨hF,v,hv⟩
    exact ⟨hF.scale c,c • v,fun i => (hv _).scale c⟩
}
lemma layer_antitone [NeZero N] (ht : s ≤ t) : layer ρ l t ≤ layer ρ l s := by
  rcases ht.eq_or_lt with rfl|ht
  · exact le_rfl
  rintro F ⟨hf,v,hv⟩
  exact ⟨hf,0,hv.down ht⟩
def powerTerm (F : ℍ → ι → ℂ) (n : ℕ) := fun τ => invariant τ ^ n • F τ
lemma power_form (a : VectorForm ρ l F) (n : ℕ) : VectorForm ρ l (powerTerm F n) := by
  unfold powerTerm
  simpa only [one_mul] using! a.mono 1 n
omit [Fintype ι] [DecidableEq ι] in
lemma power_lead [NeZero N] (a : Lead N t F v) (n : ℕ) :
    Lead N (t-N*n) (powerTerm F n) v := by
  intro j
  have ht := ((invariant_level.pow n).lead N).mul (a j)
  rw [show (N:ℤ)*(-1*(n:ℤ))+t = t-N*n by ring,one_mul] at ht
  exact ht
def qty (N : ℕ) (t x : ℤ) := ((x-t)/(N:ℤ)+1).toNat
lemma lt_qty [NeZero N] : n < qty N t l ↔ t ≤ l-(N:ℤ)*n := by
  have hn : (0:ℤ) < N := by exact_mod_cast NeZero.pos N
  have he := Int.le_ediv_iff_mul_le hn (b:=l-t) (a:=(n:ℤ))
  unfold qty
  rw [mul_comm]
  omega
abbrev Slots (N : ℕ) (ν : ι → ℤ) (t : ℤ) := Σ j, Fin (qty N t (ν j))
def terms (N : ℕ) (ν : ι → ℤ) (U : ι → ℍ → ι → ℂ) (t : ℤ)
    (i : Slots N ν t) := powerTerm (U i.1) i.2.val
lemma Trial.contains [NeZero N] (h : Trial ρ l U ν L) (t : ℤ) (i : Slots N ν t) :
    terms N ν U t i ∈ layer ρ l t :=
  layer_antitone (lt_qty.mp i.2.isLt)
    (show powerTerm _ _ ∈ layer ρ l (ν i.1-N*i.2.val) from
      ⟨power_form (h.law i.1) _, L i.1,power_lead (h.lead i.1) _⟩)
end GLPrime.Registry
end
end

-- Registry.Generation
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
omit [DecidableEq ι] in
lemma combine_span {r : ι → ℕ} {c : ι → ℂ}
    (hr : ∀ i, c i ≠ 0 → ν i = s+(N:ℤ)*r i) (hst : t ≤ s) (U : ι → ℍ → ι → ℂ) :
    combine r c U ∈ Submodule.span ℂ (Set.range (terms N ν U t)) := by
  let B := Submodule.span ℂ (Set.range (terms N ν U t))
  have ht : combine r c U = ∑ i, c i • powerTerm (U i) (r i) := by
    funext τ
    simp only [combine,Finset.sum_apply,Pi.smul_apply,powerTerm,smul_smul]
  rw [ht]
  apply B.sum_mem
  intro i _
  by_cases hi : c i = 0
  · simp [hi]
  have hn : r i < qty N t (ν i) := lt_qty.mpr (by rw [hr i hi];omega)
  exact B.smul_mem _ (Submodule.subset_span ⟨⟨i,r i,hn⟩,rfl⟩)
theorem Optimal.span_aux (h : Optimal ρ l U ν L) (hf : VectorForm ρ l F)
    (hx : Lead N s F v) (hst : t ≤ s) (n : ℕ) (hn : ∀ j, ν j < s+n) :
    F ∈ Submodule.span ℂ (Set.range (terms N ν U t)) := by
  induction n generalizing s F v with
  | zero =>
    have hz := h.high_zero hf hx (fun j => by simpa using hn j)
    simp [hz]
  | succ n ih =>
    obtain ⟨c,hc⟩ := possible _ h.nonsingular v
    obtain ⟨r,hr⟩ := pick_orders (h.relevant hf hx hc)
    have ht := mix_lead h.lead r c hr
    rw [hc] at ht
    have hG := hf.sub (mix h.law r c)
    have hz : Lead N s (F-combine r c U) 0 :=
      fun i => by simpa only [sub_self] using! (hx i).sub (ht i)
    obtain ⟨w,hw⟩ := hG.next hz
    have ha := ih hG hw (by omega) (fun j => by have := hn j;omega)
    simpa only [sub_add_cancel] using Submodule.add_mem _ ha (combine_span hr hst U)
theorem Optimal.span (h : Optimal ρ l U ν L) (t : ℤ) :
    layer ρ l t = Submodule.span ℂ (Set.range (terms N ν U t)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩;exact h.contains _ i))
  rintro F ⟨hf,v,hv⟩
  obtain ⟨a,ha⟩ := (Set.finite_range ν).bddAbove
  exact h.span_aux hf hv le_rfl ((a-t).toNat+1)
    fun j => by have := ha (Set.mem_range_self j);omega
end GLPrime.Registry
end
end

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

end Ogp01AnglesFixedProof
end SignedDelta
