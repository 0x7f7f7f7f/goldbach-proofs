import Mathlib

/-! A nonzero tangent functional on an infinite set of matrices.
    Only the Noetherian property of the ring of restricted polynomials is used.
    The point need not be chosen in advance. -/
noncomputable section
open scoped Classical
namespace ABEG.Germ

variable {K G E : Type} [Field K]

def atPoint (A : Subalgebra K (G → K)) (x : G) : A →ₐ[K] K :=
  (Pi.evalAlgHom K (fun _ : G => K) x).comp A.val

def finiteSupport (A : Subalgebra K (G → K)) : Ideal A := by
  refine ⟨⟨⟨{f | (Function.support f.val).Finite},?_⟩,?_⟩,?_⟩
  · intro f g hf hg
    exact (Set.Finite.union hf hg).subset (Function.support_add f.val g.val)
  · simp
  · intro f g hg
    exact Set.Finite.subset hg (Function.support_mul_subset_right f.val g.val)

theorem generic_point [Infinite G] (A : Subalgebra K (G → K)) [IsNoetherianRing A] :
    ∃ x : G, ∀ f : A, (Function.support f.val).Finite → f.val x = 0 := by
  let J := finiteSupport A
  obtain ⟨s,hs,he⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian J)
  have h (f : A) (hf : f ∈ s) : (Function.support f.val).Finite :=
    (show f ∈ J by rw [← he]; exact Submodule.subset_span hf)
  obtain ⟨x,hx⟩ := (hs.biUnion h).exists_notMem
  refine ⟨x,?_⟩
  have hle : J ≤ RingHom.ker (atPoint A x) := by
    rw [← he]
    apply Submodule.span_le.mpr
    intro f hf
    change f.val x = 0
    exact by_contra fun hn => hx <| Set.mem_iUnion.mpr ⟨f,Set.mem_iUnion.mpr ⟨hf,hn⟩⟩
  exact fun _ hf => hle hf

theorem cotangent [Infinite G] (A : Subalgebra K (G → K)) [IsNoetherianRing A]
    (sep : ∀ x y : G, x ≠ y → ∃ f : A, f.val x ≠ f.val y) :
    ∃ x : G, let m := RingHom.ker (atPoint A x)
             ∃ f ∈ m, f ∉ m • m := by
  obtain ⟨x,hx⟩ := generic_point A
  refine ⟨x,?_⟩
  let m := RingHom.ker (atPoint A x)
  change ∃ f ∈ m, f ∉ m • m
  by_contra! h
  obtain ⟨r,h1,h0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    m m (IsNoetherian.noetherian m) (fun f hf => h f hf)
  have hr : Function.support r.val ⊆ {x} := by
    intro y hy
    by_contra hn
    obtain ⟨f,hf⟩ := sep y x hn
    have hm : f - algebraMap K A (f.val x) ∈ m := by
      change f.val x - f.val x = 0
      rw [sub_self]
    have he := congrArg (atPoint A y) (h0 _ hm)
    change r.val y * (f.val y - f.val x) = 0 at he
    exact (mul_ne_zero hy (sub_ne_zero.mpr hf)) he
  change r.val x - 1 = 0 at h1
  exact zero_ne_one ((hx r ((Set.finite_singleton x).subset hr)).symm.trans
    (sub_eq_zero.mp h1))

structure Tangent (A : Subalgebra K (G → K)) (x : G) where
  D : (G → K) →ₗ[K] K
  const : ∀ c : K, D (fun _ => c) = 0
  mul : ∀ f ∈ A, ∀ g ∈ A, D (f*g) = f x * D g + g x * D f

set_option maxHeartbeats 800000 in
theorem nontrivial [Infinite G] (A : Subalgebra K (G → K)) [IsNoetherianRing A]
    (sep : ∀ x y : G, x ≠ y → ∃ f : A, f.val x ≠ f.val y) :
    ∃ (x : G) (T : Tangent A x), ∃ f ∈ A, T.D f ≠ 0 := by
  obtain ⟨x,f,hf,hf'⟩ := cotangent A sep
  let m := RingHom.ker (atPoint A x)
  obtain ⟨L,hL,h0⟩ := Submodule.exists_le_ker_of_notMem
    (show f ∉ (m • m : Ideal A).restrictScalars K from hf')
  let p : A →ₗ[K] A := LinearMap.id - (Algebra.linearMap K A).comp (atPoint A x).toLinearMap
  have hp (u : A) : p u = u - algebraMap K A (u.val x) := rfl
  have hm (u : A) : p u ∈ m := by
    change u.val x - u.val x = 0
    rw [sub_self]
  obtain ⟨D,hD⟩ := LinearMap.exists_extend (p := A.toSubmodule) (L.comp p)
  have hd (u : A) : D u.val = L (p u) := DFunLike.congr_fun hD u
  have hc (c : K) : D (fun _ => c) = 0 := by
    change D (algebraMap K A c).val = _
    rw [hd,hp,show (algebraMap K A c).val x = c from rfl,sub_self,map_zero]
  have hmul (u v : A) : D (u*v).val = u.val x * D v.val + v.val x * D u.val := by
    have he : p (u*v) = p u * p v + (u.val x) • p v + (v.val x) • p u := by
      simp only [hp,Algebra.smul_def,Subalgebra.coe_mul,Pi.mul_apply,map_mul]
      ring
    have hz : L (p u * p v) = 0 := h0 (show p u * p v ∈ m • m from Ideal.mul_mem_mul (hm u) (hm v))
    rw [hd,he,map_add,map_add,hz,zero_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hd,hd]
  refine ⟨x,⟨D,hc,fun u hu v hv => hmul ⟨u,hu⟩ ⟨v,hv⟩⟩,f.val,f.property,?_⟩
  change D f.val ≠ 0
  change f.val x = 0 at hf
  rwa [hd,hp,hf,map_zero,sub_zero]

variable [AddCommGroup E] [Module K E]

def coord (u : G → E) : Module.Dual K E →ₗ[K] (G → K) where
  toFun p x := p (u x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def functions (K : Type) [Field K] [Module K E] (u : G → E) : Subalgebra K (G → K) :=
  Algebra.adjoin K (LinearMap.range (coord (K := K) u) : Set (G → K))

theorem entry (u : G → E) (p : Module.Dual K E) : (fun x => p (u x)) ∈ functions K u :=
  Algebra.subset_adjoin ⟨p,rfl⟩

theorem at_some_matrix [Infinite G] [FiniteDimensional K E]
    (u : G → E) (hu : Function.Injective u) :
    ∃ (x : G) (T : Tangent (functions K u) x) (p : Module.Dual K E),
      T.D (fun y => p (u y)) ≠ 0 := by
  let A := functions K u
  have hfg : A.FG := by
    obtain ⟨s,hs,he⟩ := Submodule.fg_def.mp
      ((Submodule.fg_iff_finiteDimensional (LinearMap.range (coord (K := K) u))).mpr inferInstance)
    apply Subalgebra.fg_def.mpr
    exact ⟨s,hs,by unfold A functions; rw [← he,Algebra.adjoin_span]⟩
  let _ := isNoetherianRing_of_fg hfg
  have sep (x y : G) (hxy : x ≠ y) : ∃ f : A, f.val x ≠ f.val y := by
    obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one K (sub_ne_zero.mpr (hu.ne hxy))
    refine ⟨⟨_,entry u p⟩,fun he => (zero_ne_one : (0 : K) ≠ 1) ?_⟩
    change p (u x) = p (u y) at he
    rwa [map_sub,he,sub_self] at hp
  obtain ⟨x,T,f,hf,hn⟩ := nontrivial A sep
  refine ⟨x,T,?_⟩
  by_contra! hn'
  apply hn
  clear hn
  change f ∈ Algebra.adjoin K (LinearMap.range (coord (K := K) u) : Set (G → K)) at hf
  induction hf using Algebra.adjoin_induction with
  | mem v hv => obtain ⟨p,rfl⟩ := hv; exact hn' p
  | algebraMap c => exact T.const c
  | add a b _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | mul a b h1 h2 ha hb => rw [T.mul a h1 b h2,ha,hb,mul_zero,mul_zero,add_zero]

end ABEG.Germ
