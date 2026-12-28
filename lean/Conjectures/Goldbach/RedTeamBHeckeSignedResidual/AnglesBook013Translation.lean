import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook012Registry
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book013Translation, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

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

-- Cyclotomy.Symbol
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
open ZMod (stdAddChar)
variable {R : Type*} [CommRing R] [IsDomain R] [Fact p.Prime] [CharP R p]
omit [IsDomain R] in
lemma residue_frob (f : Integers →+* R) (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (h : Odd p) :
    f (crystal hs) ^ p = f (signValue hs p) * f (crystal hs) := by
  rw [← map_mul,← crystal_shift hp hs p]
  conv_lhs => rw [crystal,map_sum,sum_pow_char]
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← map_pow,mul_pow,sign_odd_power hs _ h,lamp_pow]
lemma residue_legendre (f : Integers →+* R) (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (h : Odd p) (hd : ¬p ∣ N) : f (signValue hs p) = (legendreSym p (-(N:ℤ)):R) := by
  have he : f (crystal hs) ^ 2 = -(N:R) := by rw [← map_pow,crystal_sq hp hs ho,map_neg,map_natCast]
  have hn : f (crystal hs) ≠ 0 := by
    intro hz
    rw [hz,zero_pow two_ne_zero,eq_neg_iff_add_eq_zero,zero_add] at he
    exact hd ((CharP.cast_eq_zero_iff R p N).mp he)
  have hv := congrArg (ZMod.castHom (dvd_refl p) R) (legendreSym.eq_pow p (-(N:ℤ)))
  rw [map_intCast,map_pow,map_intCast,Int.cast_neg,Int.cast_natCast] at hv
  apply mul_right_cancel₀ hn
  rw [← residue_frob f hp hs h,hv,← he,← pow_mul,← pow_succ]
  have ht := Nat.mod_add_div p 2
  rw [Nat.odd_iff.mp h] at ht
  congr 1
  omega
omit [NeZero N] in
lemma sign_int (hs : ψ^2 = 1) (x : ZMod N) :
    ∃ a : ℤ, a ∈ ({0,1,-1} : Set ℤ) ∧ signValue hs x = a := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hs x with h|h|h
  · exact ⟨0,by simp,Subtype.ext (by simpa [signValue] using h)⟩
  · exact ⟨1,by simp,Subtype.ext (by simpa [signValue] using h)⟩
  exact ⟨-1,by simp,Subtype.ext (by simpa [signValue] using h)⟩
lemma odd_prime_symbol (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (h : Odd p) : ψ p = (legendreSym p (-(N:ℤ)):ℂ) := by
  have hpr : p.Prime := Fact.out
  by_cases hd : p ∣ N
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_prime_iff_not_dvd hpr).mp (not_not.mpr hd)),
      (legendreSym.eq_zero_iff p _).mpr (by simpa [ZMod.natCast_eq_zero_iff] using hd),Int.cast_zero]
  obtain ⟨Q,hQ,hc⟩ := residue_exists hpr
  let f := Ideal.Quotient.mk Q
  have he := residue_legendre f hp hs ho h hd
  obtain ⟨a,ha,ha'⟩ := sign_int hs (p:ZMod N)
  rw [ha',map_intCast] at he
  have hb : legendreSym p (-(N:ℤ)) ∈ ({0,1,-1} : Set ℤ) := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    simpa using jacobiSym.trichotomy (-(N:ℤ)) p
  have hh : ringChar (Integers ⧸ Q) ≠ 2 := by
    rw [ringChar.eq (Integers ⧸ Q) p]
    have := Nat.odd_iff.mp h
    omega
  rw [← Int.cast_injOn_of_ringChar_ne_two hh ha hb he]
  change Integers.val (signValue hs _) = _
  rw [ha',map_intCast]
end GLPrime.Registry
end
end

-- Cyclotomy.Reciprocity
section
namespace GLPrime.BaseCyclotomyReciprocity
noncomputable abbrev OddBase (v : ℕ) := Odd v
end GLPrime.BaseCyclotomyReciprocity
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
open jacobiSym ZMod
lemma odd_symbol (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (hn : Odd n) : ψ n = (jacobiSym (-(N:ℤ)) n:ℂ) := by
  induction n using Nat.recOnMul with
  | zero => simp at hn
  | one => simp [one_right]
  | prime p hp' =>
    have : Fact p.Prime := ⟨hp'⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym,odd_prime_symbol hp hs ho hn]
  | mul m n hm hn' =>
    obtain ⟨hm₁,hn₁⟩ := Nat.odd_mul.mp hn
    rw [Nat.cast_mul,map_mul,hm hm₁,hn' hn₁,
      jacobiSym.mul_right' _ hm₁.pos.ne' hn₁.pos.ne',Int.cast_mul]
lemma jacobi_neg (m : ℕ) (hn : Odd n) :
    jacobiSym (-(m:ℤ)) n = χ₄ n * jacobiSym m n := by
  rw [← jacobiSym.at_neg_one hn,← jacobiSym.mul_left,neg_one_mul]
lemma negative_reciprocity (hm : m % 4 = 3) (hn : Odd n) :
    jacobiSym (-(m:ℤ)) n = jacobiSym n m := by
  rw [jacobi_neg _ hn,← quadratic_reciprocity_if (show m % 2 = 1 by omega)
    (Nat.odd_iff.mp hn)]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hn) with h|h
  · simp [χ₄_nat_one_mod_four h,h]
  simp [χ₄_nat_three_mod_four h,hm,h]
lemma jacobi_succ (a : ℕ) (m : ℕ) : jacobiSym (↑(a*m+1)) m = 1 := by
  rw [← jacobiSym.one_left m]
  apply jacobiSym.mod_left'
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,add_comm,Int.add_mul_emod_self_right]
lemma qa_test (hm : m % 4 = 1) :
    jacobiSym (-(m:ℤ)) (2*m+1) = -1 := by
  have hn : GLPrime.BaseCyclotomyReciprocity.OddBase (2*m+1) := ⟨_,rfl⟩
  rw [jacobi_neg _ hn,χ₄_nat_three_mod_four (by omega),
    quadratic_reciprocity_one_mod_four hm hn,jacobi_succ,mul_one]
lemma even_test (hm : m % 2 = 1) :
    jacobiSym (-(↑(2*m):ℤ)) (2*(2*m)+1) = -1 := by
  have hn : GLPrime.BaseCyclotomyReciprocity.OddBase (2*(2*m)+1) := ⟨_,rfl⟩
  rw [jacobi_neg _ hn,χ₄_nat_one_mod_four (by omega),Nat.cast_mul,Nat.cast_ofNat,
    jacobiSym.mul_left,at_two hn,quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr hm)
      (by omega),χ₈_nat_eq_if_mod_eight]
  simp only [show 2*(2*m)+1 = 4*m+1 by ring,jacobi_succ]
  split_ifs <;> omega
lemma level_sign (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    (-(N:ℤ)) % 4 = 0 ∨ (-(N:ℤ)) % 4 = 1 := by
  have hn : GLPrime.BaseCyclotomyReciprocity.OddBase (2*N+1) := ⟨_,rfl⟩
  have hh := odd_symbol hp hs ho hn
  have ht : (↑(2*N+1):ZMod N) = 1 := by simp [ZMod.natCast_self]
  rw [ht,map_one] at hh
  have he : jacobiSym (-(N:ℤ)) (2*N+1) ≠ -1 := by
    intro h
    rw [h] at hh
    norm_num at hh
  have h₁ : N % 4 ≠ 1 := fun h => he (qa_test h)
  have h₂ : N % 4 ≠ 2 := by
    intro h
    apply he
    generalize N = m at *
    nth_rw 1 2 [show m=2*(m/2) by omega]
    exact even_test (by omega)
  omega
lemma jacobi_one_of_reduced (hd : (-(d:ℤ)) % 4 = 0 ∨ (-(d:ℤ)) % 4 = 1)
    (hn : Odd n) (h : (n:ZMod d) = 1) : jacobiSym (-(d:ℤ)) n = 1 := by
  rcases hd with hd|hd
  · have he : 4 * ((-(d:ℤ))/4).natAbs = d := by omega
    have hh : n % d = 1 % d := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h)
    rw [← jacobiSym.div_four_left hd (Nat.odd_iff.mp hn),jacobiSym.mod_right _ hn,he,hh]
    simpa only [he] using ((jacobiSym.mod_right ((-(d:ℤ))/4)
      (by decide : GLPrime.BaseCyclotomyReciprocity.OddBase 1)).symm.trans (jacobiSym.one_right _))
  rw [negative_reciprocity (by omega) hn,← jacobiSym.one_left d]
  exact jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h))
end GLPrime.Registry
end
end

-- Cyclotomy.Fundamental
section
namespace GLPrime.BaseCyclotomyFundamental
noncomputable abbrev OddBase (v : ℕ) := Odd v
end GLPrime.BaseCyclotomyFundamental
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
open jacobiSym ZMod
lemma odd_representative (u : (ZMod N)ˣ) :
    ∃ n : ℕ, Odd n ∧ (n:ZMod N) = u := by
  obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective u.val
  by_cases h : Odd n
  · exact ⟨n,h,hn⟩
  have hn' : n.Coprime N := (ZMod.isUnit_iff_coprime _ _).mp (hn.symm ▸ u.isUnit)
  have h₂ : ¬ 2 ∣ N := by
    intro hN
    have hh : 2 ∣ n := by rw [Nat.odd_iff] at h;omega
    have ht := Nat.dvd_gcd hh hN
    rw [hn'.gcd_eq_one] at ht
    omega
  exact ⟨n+N,by rw [Nat.odd_iff] at h ⊢;omega,by simp [hn,ZMod.natCast_self]⟩
lemma remove_square (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    {d : ℕ} (he : N=p^2*d) (hd : (-(d:ℤ)) % 4 = 0 ∨ (-(d:ℤ)) % 4 = 1) :
    ψ.FactorsThrough d := by
  have h : d ∣ N := by rw [he];exact dvd_mul_left _ _
  refine (factorsThrough_iff_ker_unitsMap h).mpr fun u hu => ?_
  obtain ⟨n,hn,hn'⟩ := odd_representative u
  have huv : (n:ZMod d) = 1 := by
    rw [MonoidHom.mem_ker,Units.ext_iff,unitsMap_val,Units.val_one,← hn',ZMod.cast_natCast h] at hu
    exact hu
  have hcop := (ZMod.isUnit_iff_coprime _ N).mp (hn'.symm ▸ u.isUnit)
  have ht : (p:ℤ).gcd n = 1 := by
    simpa [Int.gcd] using (hcop.symm.of_dvd_left (show p ∣ N by rw [he,sq];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).gcd_eq_one
  rw [MonoidHom.mem_ker,Units.ext_iff,MulChar.coe_toUnitHom,Units.val_one,← hn',
    odd_symbol hp hs ho hn,show -(N:ℤ) = (p:ℤ)^2*(-(d:ℤ)) by rw [he];push_cast;ring,
    jacobiSym.mul_left,jacobiSym.sq_one' ht,jacobi_one_of_reduced hd hn huv,one_mul,Int.cast_one]
theorem fundamental (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    Int.IsFundamentalDiscr (-(N:ℤ)) := by
  refine Int.isFundamentalDiscr_iff_forall_prime.mpr ⟨level_sign hp hs ho,?_⟩
  rintro p hpr ⟨e,he,hd⟩
  have he' : e < 0 := by
    by_contra! h
    have : 0 ≤ -(N:ℤ) := by rw [he];positivity
    have := NeZero.pos N
    omega
  have hn : N = p^2*e.natAbs := by
    simpa [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs he
  have hh := remove_square hp hs ho hn (by rw [show -(e.natAbs:ℤ)=e by omega];exact hd)
  have hv : N ≤ e.natAbs := hp ▸ (show ψ.conductor ≤ e.natAbs from Nat.sInf_le hh)
  have hl : 1 < p^2 := one_lt_pow₀ hpr.one_lt two_ne_zero
  have ht : e.natAbs < p^2 * e.natAbs := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hl (show 0 < e.natAbs by omega)
  omega
lemma at_two_value (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (h : ¬2 ∣ N) :
    ψ (2:ZMod N) = if N % 8 = 7 then 1 else -1 := by
  have ht := level_sign hp hs ho
  have hn : N % 4 = 3 := by omega
  have hm : GLPrime.BaseCyclotomyFundamental.OddBase (N+2) := Nat.odd_iff.mpr (by omega)
  have he := odd_symbol hp hs ho hm
  rw [Nat.cast_add,natCast_self,zero_add,Nat.cast_ofNat,negative_reciprocity hn hm] at he
  have hh : jacobiSym (↑(N+2)) N = jacobiSym 2 N := by
    apply jacobiSym.mod_left'
    rw [Nat.cast_add,Nat.cast_ofNat,Int.add_emod_left]
  rw [he,hh,jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),χ₈_nat_eq_if_mod_eight]
  split_ifs <;> norm_num <;> omega
end GLPrime.Registry
end
end

-- Quadratic.Model
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
structure OrderData (K : Type*) [Field K] [NumberField K] (N : ℕ) where
  A : ℤ
  B : ℤ
  disc : B^2 + 4*A = -(N:ℤ)
  model : QuadraticAlgebra ℤ A B ≃ₐ[ℤ] 𝓞 K
lemma asNumberField (E : Type) [Field E] [s : Algebra ℚ E] [h : FiniteDimensional ℚ E] :
    NumberField E := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  refine @NumberField.mk E _ this ?_
  have he : DivisionRing.toRatAlgebra = s := Subsingleton.elim _ _
  rw [he]
  exact h
lemma order_exists [NeZero N] (h : Int.IsFundamentalDiscr (-(N:ℤ))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Nonempty (OrderData K N) := by
  let a := -(N:ℤ) / 4
  let b := -(N:ℤ) % 4
  have hd : QuadraticAlgebra.discr a b = -(N:ℤ) := by
    have hh := h.emod_four_eq_zero_or_one
    rw [QuadraticAlgebra.discr_def]
    change b=0 ∨ b=1 at hh
    have hx : b + 4*a = -(N:ℤ) := Int.emod_add_mul_ediv _ _
    rcases hh with h'|h' <;> rw [h'] at hx ⊢ <;> norm_num at hx ⊢ <;> omega
  have hd' : QuadraticAlgebra.discr (a:ℚ) (b:ℚ) = -(N:ℚ) := by
    simpa [QuadraticAlgebra.discr_def] using congrArg (Int.cast (R:=ℚ)) hd
  have : Fact (¬ IsSquare (QuadraticAlgebra.discr (a:ℚ) (b:ℚ))) := ⟨by
    rintro ⟨x,hx⟩
    rw [hd'] at hx
    have : (0:ℚ) < N := by exact_mod_cast NeZero.pos N
    nlinarith [sq_nonneg x]⟩
  let K := QuadraticAlgebra ℚ a b
  have : NumberField K := asNumberField K
  exact ⟨K,inferInstance,inferInstance,
    ⟨⟨a,b,hd,QuadraticAlgebra.Int.algEquivIntegralClosure (hd.symm ▸ h)⟩⟩⟩
namespace OrderData
variable (O : OrderData K N)
def frame := (QuadraticAlgebra.basis O.A O.B).map O.model.toLinearEquiv
def ω := O.frame 1
lemma b_zero : O.frame 0 = 1 := by
  rw [frame,Module.Basis.map_apply,QuadraticAlgebra.basis_apply_zero]
  exact map_one O.model
lemma b_one : O.ω = O.model QuadraticAlgebra.omega := by
  rw [ω,frame,Module.Basis.map_apply,QuadraticAlgebra.basis_apply_one]
  rfl
lemma relation : O.ω^2 = (O.A : 𝓞 K) + O.B * O.ω := by
  rw [O.b_one,sq,← map_mul,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp
include O in
lemma rank : Module.finrank ℤ (𝓞 K) = 2 := by
  simpa using Module.finrank_eq_card_basis O.frame
end OrderData
end GLPrime.Registry
end
end

-- Quadratic.Infinity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open NumberField.InfinitePlace NumberField.Units
namespace OrderData
include O
lemma degree : Module.finrank ℚ K = 2 := (RingOfIntegers.rank K).symm.trans O.rank
lemma discr_eq : discr K = -(N:ℤ) := by
  rw [← NumberField.discr_eq_discr _ O.frame]
  change Algebra.discr ℤ (O.model ∘ QuadraticAlgebra.basis O.A O.B) = _
  rw [← Algebra.discr_eq_discr_of_algEquiv,Algebra.discr_quadraticAlgebra]
  exact O.disc
lemma places : nrRealPlaces K = 0 ∧ nrComplexPlaces K = 1 := by
  have he := card_add_two_mul_card_eq_rank K
  rw [O.degree] at he
  have hn := NumberField.sign_discr K
  rw [O.discr_eq] at hn
  by_cases h : nrComplexPlaces K = 0
  · rw [h,pow_zero] at hn
    have := Int.sign_eq_one_iff_pos.mp hn
    omega
  omega
lemma places_card : Fintype.card (InfinitePlace K) = 1 := by
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces,O.places.1,O.places.2,zero_add]
lemma unit_rank : NumberField.Units.rank K = 0 := by
  rw [NumberField.Units.rank,O.places_card]
lemma reg : regulator K = 1 := by
  obtain ⟨w,hw⟩ := Fintype.card_eq_one_iff.mp O.places_card
  have hs : IsEmpty {v // v ≠ w} := ⟨fun v => v.property (hw _)⟩
  have ht : IsEmpty (Fin (NumberField.Units.rank K)) := by rw [O.unit_rank];infer_instance
  rw [regulator_eq_det K w (Equiv.equivOfIsEmpty _ _),Matrix.det_isEmpty,abs_one]
lemma unit_card : Nat.card (𝓞 K)ˣ = torsionOrder K := by
  have hh := closure_fundSystem_sup_torsion_eq_top K
  have hv : Set.range (fundSystem K) = ∅ := by
    ext u
    simp only [Set.mem_range,Set.notMem_empty,iff_false,not_exists]
    intro i
    have ht := i.isLt
    have := O.unit_rank
    omega
  rw [hv,Subgroup.closure_empty,bot_sup_eq] at hh
  rw [torsionOrder,hh]
  exact Nat.card_congr (Subgroup.topEquiv).symm.toEquiv
lemma residue : dedekindZeta_residue K =
    (2 * π * classNumber K)/(Nat.card (𝓞 K)ˣ * Real.sqrt N) := by
  rw [dedekindZeta_residue_def,O.reg,O.places.1,O.places.2,O.discr_eq,
    O.unit_card,Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  simp
end OrderData
end GLPrime.Registry
end
end

-- Quadratic.Reduction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
lemma norm_kernel [NeZero p] (f : 𝓞 K →+* ZMod p) : absNorm (RingHom.ker f) = p := by
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective y
    exact ⟨n,map_natCast f n⟩
  rw [Ideal.absNorm_eq_natCard,Nat.card_congr
    (RingHom.quotientKerEquivOfSurjective hs).toEquiv,Nat.card_eq_fintype_card,ZMod.card]
lemma norm_to_kernel (hp : p.Prime) (hi : absNorm I = p) :
    ∃ f : 𝓞 K →+* ZMod p, I = RingHom.ker f := by
  have hf := (Ideal.absNorm_ne_zero_iff I).mp (hi ▸ hp.ne_zero)
  let _ := Fintype.ofFinite (𝓞 K ⧸ I)
  rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card] at hi
  let e := (ZMod.ringEquivOfPrime (𝓞 K ⧸ I) hp hi).symm
  refine ⟨e.toRingHom.comp (Ideal.Quotient.mk I),?_⟩
  ext x
  rw [RingHom.mem_ker,RingHom.comp_apply]
  simp [Ideal.Quotient.eq_zero_iff_mem]
omit [NumberField K] in
lemma same_kernel [NeZero p] {f g : 𝓞 K →+* ZMod p}
    (h : RingHom.ker f = RingHom.ker g) : f = g := by
  ext x
  obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective (f x)
  have ht : x-(n:𝓞 K) ∈ RingHom.ker f := by rw [RingHom.mem_ker,map_sub,map_natCast,hn,sub_self]
  rw [h,RingHom.mem_ker,map_sub,map_natCast,hn,sub_eq_zero] at ht
  exact ht.symm
namespace OrderData
def Root {R : Type*} [CommRing R] (z : R) := z^2 = (O.A:R) + O.B*z
lemma root_hom {R : Type*} [CommRing R] (f : 𝓞 K →+* R) : O.Root (f O.ω) := by
  simpa [Root] using congrArg f O.relation
lemma hom_root {R : Type*} [CommRing R] {z : R} (h : O.Root z) :
    ∃ f : 𝓞 K →+* R, f O.ω = z := by
  let x : {u : R // u*u = O.A • 1 + O.B • u} :=
    ⟨z,by simpa only [Root,zsmul_eq_mul,mul_one,← sq] using h⟩
  let f := QuadraticAlgebra.lift x
  refine ⟨f.toRingHom.comp O.model.symm.toRingEquiv.toRingHom,?_⟩
  simp [O.b_one,f,x]
lemma coordinates (z : 𝓞 K) : ∃ a b : ℤ, z = (a : 𝓞 K) + b*O.ω := by
  refine ⟨O.frame.repr z 0,O.frame.repr z 1,?_⟩
  simpa only [Fin.sum_univ_two,O.b_zero,zsmul_eq_mul,mul_one,ω] using
    (O.frame.sum_repr z).symm
lemma hom_ext {R : Type*} [CommRing R] {f g : 𝓞 K →+* R} (h : f O.ω = g O.ω) : f = g := by
  ext z
  obtain ⟨a,b,rfl⟩ := O.coordinates z
  simp [h]
end OrderData
end GLPrime.Registry
end
end

-- Quadratic.Pattern
section
namespace GLPrime.BaseQuadraticPattern
alias neg_sqBase := neg_sq
end GLPrime.BaseQuadraticPattern
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
variable [Fact p.Prime] [NeZero N]
inductive Pattern {α : Type*} (z : ℂ) (q : α → Prop) : Prop where
  | empty (h : z = -1) (no : ∀ x, ¬ q x)
  | single (h : z = 0) (x : α) (hx : q x) (uniq : ∀ y, q y → y=x)
  | double (h : z = 1) (x y : α) (hx : q x) (hy : q y) (hne : x≠y)
omit [NeZero N] in
lemma OrderData.pattern {z : ℂ} (h : Pattern z (O.Root (R:=ZMod p))) :
    Pattern z (fun P : Ideal (𝓞 K) => absNorm P = p) := by
  have hp : p.Prime := Fact.out
  cases h with
  | empty hv hn =>
    apply Pattern.empty hv
    intro P hP
    obtain ⟨f,_⟩ := norm_to_kernel hp hP
    exact hn _ (O.root_hom f)
  | single hv x hx hu =>
    obtain ⟨f,hf⟩ := O.hom_root hx
    refine Pattern.single hv _ (norm_kernel f) ?_
    intro P hP
    obtain ⟨g,rfl⟩ := norm_to_kernel hp hP
    rw [O.hom_ext ((hu _ (O.root_hom g)).trans hf.symm)]
  | double hv x y hx hy hxy =>
    obtain ⟨f,hf⟩ := O.hom_root hx
    obtain ⟨g,hg⟩ := O.hom_root hy
    refine Pattern.double hv _ _ (norm_kernel f) (norm_kernel g) fun hfg => hxy ?_
    rw [← hf,← hg,same_kernel hfg]
omit [NeZero N] in
lemma OrderData.disc_mod (p : ℕ) :
    (O.B:ZMod p)^2 + 4*O.A = -(N:ZMod p) := by
  simpa using congrArg (Int.cast (R:=ZMod p)) O.disc
lemma odd_two_ne (h : Odd p) : (2:ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have he : (2:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n:=2),Ne,ZMod.natCast_eq_zero_iff]
    have hh := Nat.odd_iff.mp h
    have ht : 2 < p := by have := hp.two_le;omega
    exact Nat.not_dvd_of_pos_of_lt (by norm_num) ht
  exact he
omit [NeZero N] in
lemma OrderData.root_odd (h : Odd p) (x : ZMod p) :
    O.Root x ↔ (2*x-O.B)^2 = -(N:ZMod p) := by
  have he := odd_two_ne h
  rw [Root,← O.disc_mod]
  constructor
  · intro hh
    linear_combination 4*hh
  intro hh
  apply mul_left_cancel₀ (pow_ne_zero 2 he)
  linear_combination hh
omit [NeZero N] in
lemma OrderData.onto_odd (h : Odd p) :
    Function.Bijective (fun x : ZMod p => 2*x-O.B) := by
  have he := odd_two_ne h
  exact (Equiv.subRight (O.B:ZMod p)).bijective.comp (isUnit_iff_ne_zero.mpr he).unit.mulLeft_bijective
lemma OrderData.odd_pattern (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (h : Odd p) :
    Pattern (ψ p) (O.Root (R:=ZMod p)) := by
  rw [odd_prime_symbol hp hs ho h]
  let D := -(N:ℤ)
  have ht := O.onto_odd h
  by_cases hd : (D:ZMod p) = 0
  · obtain ⟨x,hx⟩ := ht.2 0
    have he (z : ZMod p) : O.Root z ↔ 2*z-O.B=0 := by
      rw [O.root_odd h,← Int.cast_natCast,← Int.cast_neg,hd,sq_eq_zero_iff]
    refine Pattern.single (by rw [(legendreSym.eq_zero_iff p D).mpr hd,Int.cast_zero])
      x ((he x).mpr hx) ?_
    exact fun y hy => ht.1 (((he y).mp hy).trans hx.symm)
  by_cases hu : IsSquare (D:ZMod p)
  · obtain ⟨t,ht'⟩ := hu
    have hn : t ≠ 0 := by intro he;rw [he,mul_zero] at ht';exact hd ht'
    obtain ⟨x,hx⟩ := ht.2 t
    obtain ⟨y,hy⟩ := ht.2 (-t)
    dsimp only at hx hy
    refine Pattern.double (by rw [(legendreSym.eq_one_iff p hd).mpr ⟨t,ht'⟩,Int.cast_one])
      x y ?_ ?_ ?_
    · rw [O.root_odd h,hx,sq,← ht'];simp [D]
    · rw [O.root_odd h,hy,GLPrime.BaseQuadraticPattern.neg_sqBase,sq,← ht'];simp [D]
    intro he
    rw [he,hy] at hx
    exact ZMod.ne_neg_self h hn hx.symm
  refine Pattern.empty (by rw [(legendreSym.eq_neg_one_iff p).mpr hu,Int.cast_neg,Int.cast_one]) ?_
  intro x hx
  apply hu
  exact ⟨2*x-O.B,by simpa [D,sq] using ((O.root_odd h _).mp hx).symm⟩
end GLPrime.Registry
end
end

-- Quadratic.Two
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
variable [Fact p.Prime] [NeZero N]
lemma square_mod_eight (m : ℤ) (hm : ¬2 ∣ m) : m^2 % 8 = 1 := by
  rw [sq,Int.mul_emod]
  rcases show m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 by omega with h|h|h|h <;>
    rw [h] <;> norm_num
namespace OrderData
lemma two_pattern (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    Pattern (ψ 2) (O.Root (R:=ZMod 2)) := by
  have he : ∀ x : ZMod 2, x^2 = x := by decide
  have hf : (O.B:ZMod 2) = 0 ↔ 2 ∣ N := by
    have h := O.disc_mod 2
    rw [he,show (4:ZMod 2)=0 by decide,zero_mul,add_zero] at h
    rw [h,neg_eq_zero,ZMod.natCast_eq_zero_iff]
  by_cases hN : 2 ∣ N
  · have hh (x : ZMod 2) : O.Root x ↔ x = (O.A : ZMod 2) := by
      rw [Root,he,hf.mpr hN,zero_mul,add_zero]
    have hv : ψ 2 = 0 := by
      apply MulChar.map_nonunit
      rw [← Nat.cast_ofNat (n:=2),ZMod.isUnit_prime_iff_not_dvd Nat.prime_two]
      exact not_not.mpr hN
    exact Pattern.single hv _ ((hh _).mpr rfl) (fun y => (hh y).mp)
  have hb : (O.B:ZMod 2) = 1 := (sign_cases _).resolve_left (mt hf.mp hN)
  have hv : ¬ (2:ℤ) ∣ O.B := fun h => zero_ne_one
    (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h).symm.trans hb)
  have hh (x : ZMod 2) : O.Root x ↔ N % 8 = 7 := by
    rw [Root,he,hb,one_mul,eq_comm,add_eq_right,ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := O.disc
    have := square_mod_eight O.B hv
    omega
  rw [at_two_value hp hs ho hN]
  split
  · next h => exact Pattern.double rfl 0 1 ((hh _).mpr h) ((hh _).mpr h) zero_ne_one
  next h => exact Pattern.empty rfl (fun x => mt (hh x).mp h)
include O in
lemma prime_pattern (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (p : ℕ) (h : p.Prime) :
    Pattern (ψ p) (fun P : Ideal (𝓞 K) => absNorm P = p) := by
  have : Fact p.Prime := ⟨h⟩
  apply O.pattern
  rcases h.eq_two_or_odd with rfl|h'
  · simpa using O.two_pattern hp hs ho
  exact O.odd_pattern hp hs ho (Nat.odd_iff.mpr h')
end OrderData
end GLPrime.Registry
end
end

-- Quadratic.Above
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
def rational (K : Type*) [Field K] (n : ℕ) : Ideal (𝓞 K) :=
  Ideal.span {(n:𝓞 K)}
include O in
lemma OrderData.norm_rat (m : ℕ) : absNorm (rational K m) = m^2 := by
  rw [rational,Ideal.absNorm_span_natCast,O.rank]
lemma rat_nonzero (K : Type*) [Field K] [NumberField K] (hm : 0 < m) :
    rational K m ≠ 0 := by
  simp [rational,hm.ne']
lemma norm_dvd_eq (hd : I ∣ J) (h : absNorm I = absNorm J) (hn : absNorm I ≠ 0) : I = J := by
  obtain ⟨A,rfl⟩ := hd
  rw [map_mul] at h
  have ha : absNorm A = 1 := (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
    (h.symm.trans (mul_one _).symm))
  rw [Ideal.absNorm_eq_one_iff.mp ha,← Ideal.one_eq_top,mul_one]
lemma within_rat (hi : absNorm I = p) : I ∣ rational K p := by
  rw [← hi,Ideal.dvd_iff_le]
  exact Ideal.span_singleton_absNorm_le _
lemma norm_prime (hp : p.Prime) (hi : absNorm I = p) : Prime I := by
  have hn : I ≠ ⊥ := by intro h;rw [h,Ideal.absNorm_bot] at hi;exact hp.ne_zero hi.symm
  apply (Ideal.prime_iff_isPrime hn).mpr
  exact Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr (hi.symm ▸ hp))
lemma above (hp : p.Prime) (h : p ∣ absNorm I) :
    ∃ A : Ideal (𝓞 K), Prime A ∧ A ∣ rational K p ∧ A ∣ I := by
  obtain ⟨A,ha,ht,hi⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I h
  have hh : (p:𝓞 K) ∈ A := by
    have ha' : (p:ℤ) ∈ A.under ℤ := by rw [ht];exact Ideal.subset_span (by simp)
    simpa [Ideal.under] using ha'
  refine ⟨A,?_,Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hh),hi⟩
  have hn : A ≠ ⊥ := by
    intro ht
    rw [ht,Ideal.mem_bot,Nat.cast_eq_zero] at hh
    exact hp.ne_zero hh
  exact (Ideal.prime_iff_isPrime hn).mpr ha.isPrime
include O in
lemma OrderData.complement_norm (hp : p.Prime) (hi : absNorm I = p) :
    ∃ J : Ideal (𝓞 K), absNorm J = p ∧ rational K p = I * J := by
  obtain ⟨J,h⟩ := within_rat hi
  have he := O.norm_rat p
  rw [h,map_mul,hi,sq] at he
  exact ⟨J,Nat.eq_of_mul_eq_mul_left hp.pos he,h⟩
include O in
lemma OrderData.distinct_product (hp : p.Prime) (hi : absNorm I = p) (hj : absNorm J = p)
    (hij : I ≠ J) : rational K p = I*J := by
  obtain ⟨Q,hQ,he⟩ := O.complement_norm hp hi
  have hd := within_rat hj
  rw [he] at hd
  rcases (norm_prime hp hj).dvd_or_dvd hd with ht|ht
  · exact (hij (norm_dvd_eq ht (hj.trans hi.symm) (hj.symm ▸ hp.ne_zero)).symm).elim
  exact he.trans (congrArg (I * ·) (norm_dvd_eq ht (hj.trans hQ.symm) (hj.symm ▸ hp.ne_zero)).symm)
include O in
lemma OrderData.inert (hp : p.Prime) (h : ∀ P : Ideal (𝓞 K), absNorm P ≠ p) :
    Prime (rational K p) := by
  obtain ⟨A,ha,hd,_⟩ := above (K:=K) (I:=rational K p) hp
    (by rw [O.norm_rat,sq];exact dvd_mul_right _ _)
  have hn := map_dvd absNorm hd
  rw [O.norm_rat] at hn
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp hn
  interval_cases k
  · rw [pow_zero] at he
    rw [Ideal.absNorm_eq_one_iff.mp he,← Ideal.one_eq_top] at ha
    exact (ha.not_isUnit isUnit_one).elim
  · rw [pow_one] at he;exact (h A he).elim
  rw [← norm_dvd_eq hd (he.trans (O.norm_rat p).symm) (by rw [he];exact pow_ne_zero _ hp.ne_zero)]
  exact ha
inductive Splitting (K : Type*) [Field K] [NumberField K] (p : ℕ) (v : ℂ) : Prop where
  | inert (hv : v = -1) (h : Prime (rational K p))
  | ram (hv : v = 0) (P : Ideal (𝓞 K)) (hn : absNorm P = p) (he : rational K p = P * P)
  | split (hv : v = 1) (P Q : Ideal (𝓞 K)) (hn : absNorm P = p) (hm : absNorm Q = p)
      (hd : P ≠ Q) (he : rational K p = P * Q)
include O in
lemma OrderData.splitting [NeZero N] (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    {p : ℕ} (ht : p.Prime) : Splitting K p (ψ p) := by
  cases O.prime_pattern hp hs ho _ ht with
  | empty h hn => exact .inert h (O.inert ht hn)
  | single h P hn hu =>
    obtain ⟨Q,hq,he⟩ := O.complement_norm ht hn
    rw [hu _ hq] at he
    exact .ram h P hn he
  | double h P Q hn hm hd => exact .split h P Q hn hm hd (O.distinct_product ht hn hm hd)
end GLPrime.Registry
end
end

end Ogp01AnglesFixedProof
end SignedDelta
