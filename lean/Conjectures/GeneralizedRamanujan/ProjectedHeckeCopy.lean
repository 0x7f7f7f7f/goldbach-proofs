import Mathlib
import Conjectures.GeneralizedRamanujan.NeutralHeckeEmbedding
import Conjectures.GeneralizedRamanujan.FullBundleProjection

open ResearchSupport.Defs.Ramanujan.C3

theorem phCoset {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (K : Subgroup A) (ho : IsOpen (K : Set A)) (hc : IsCompact (K : Set A)) (a : A) :
    ∃ (d : ℕ) (t : Fin d → A), 0 < d ∧ StableCosets t K ∧ ∀ i, ∃ k ∈ K, t i = k*a := by
  classical
  let _ : DiscreteTopology (A ⧸ K) := QuotientGroup.discreteTopology ho
  let q : A → A ⧸ K := QuotientGroup.mk
  let S : Set (A ⧸ K) := (fun k : A => q (k*a)) '' (K : Set A)
  have hs : S.Finite := isCompact_iff_finite.mp
    (hc.image (show Continuous (fun k : A => q (k*a)) from
      QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)))
  let _ : Fintype S := hs.fintype
  let d := Fintype.card S
  let e : Fin d ≃ S := (Fintype.equivFin S).symm
  have hrep (i : Fin d) : ∃ k ∈ K, q (k*a) = (e i).val := (e i).property
  choose k hk he using hrep
  let t : Fin d → A := fun i => k i * a
  have hd : 0 < d := Fintype.card_pos_iff.mpr
    ⟨⟨q (1*a), 1, K.one_mem, rfl⟩⟩
  refine ⟨d, t, hd, ?_, fun i => ⟨k i, hk i, rfl⟩⟩
  intro b hb
  have perm (i : Fin d) : ∃ j, q (t j) = q (b * t i) := by
    have hi : q (b * t i) ∈ S :=
      ⟨b * k i, K.mul_mem hb (hk i), congrArg q (mul_assoc b (k i) a)⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨_, hi⟩
    exact ⟨j, (he j).trans (congrArg Subtype.val hj)⟩
  choose p hp using perm
  have inj : Function.Injective p := by
    intro i j hij
    have hq : q (b*t i) = q (b*t j) := by rw [← hp, ← hp, hij]
    have hm : (b*t i)⁻¹ * (b*t j) ∈ K := QuotientGroup.eq.mp hq
    have hm' : (t i)⁻¹ * t j ∈ K := by
      simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hm
    apply e.injective
    apply Subtype.ext
    rw [← he, ← he]
    exact QuotientGroup.eq.mpr hm'
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj), fun i => ?_⟩
  exact ⟨(t (p i))⁻¹ * (b*t i), QuotientGroup.eq.mp (hp i),
    (mul_inv_cancel_left (t (p i)) (b*t i)).symm⟩
open ResearchSupport.Defs.Ramanujan.C3 ResearchSupport.Defs.Ramanujan.C3.GroupModel

theorem phOrth {A V W : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [AddCommGroup W] [Module ℂ W]
    (K : Subgroup A) (π : A →* Module.End ℂ V) (hf : FiniteDimensional ℂ (fixedSpace π K))
    (f : fixedSpace π K →ₗ[ℂ] W) (hn : ∃ x, f x ≠ 0) :
    ∃ y : fixedSpace π K, y.val ≠ 0 ∧
      ∀ x : fixedSpace π K, f x = 0 → inner ℂ y.val x.val = 0 := by
  letI : FiniteDimensional ℂ (fixedSpace π K) := hf
  obtain ⟨z,hz⟩ := hn
  have hk : (LinearMap.ker f)ᗮ ≠ ⊥ := by
    intro h
    have ht : LinearMap.ker f = ⊤ := Submodule.orthogonal_eq_bot_iff.mp h
    exact hz (LinearMap.mem_ker.mp (show z ∈ LinearMap.ker f by rw [ht]; exact Submodule.mem_top))
  obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨y, fun h => hy0 (Subtype.ext h), ?_⟩
  intro x hx
  exact ((LinearMap.ker f).mem_orthogonal' y).mp hy x (LinearMap.mem_ker.mpr hx)
open ResearchSupport.Defs.Ramanujan.C3
theorem Conjectures.GeneralizedRamanujan.ProjectedHeckeCopy : (by
  classical
  exact ∀ (A V W I : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [AddCommGroup W] [Module ℂ W] (K : Subgroup A) (π : A →* Module.End ℂ V), IsOpen (K : Set A) → IsCompact (K : Set A) → ResearchSupport.Defs.Ramanujan.C3.GroupModel.SmoothAdmissibleUnitary π → ∀ (j : ResearchSupport.Defs.Ramanujan.C3.GroupModel.fixedSpace π K →ₗ[ℂ] W) (T : I → Module.End ℂ W) (c : I → ℂ) (P : Module.End ℂ W), ResearchSupport.Defs.Ramanujan.C3.SpannedByJoint T → ResearchSupport.Defs.Ramanujan.C3.JointProjection T c P → (∃ x, P (j x) ≠ 0) → (∀ (d : ℕ) (t : Fin d → A) (h : ResearchSupport.Defs.Ramanujan.C3.StableCosets t K), ∃ S : Module.End ℂ W, (∀ i, Commute S (T i)) ∧ ∀ x, j (ResearchSupport.Defs.Ramanujan.C3.heckeFixed π h x) = S (j x)) → Function.Injective (P.comp j) ∧ ∀ (d : ℕ) (t : Fin d → A) (h : ResearchSupport.Defs.Ramanujan.C3.StableCosets t K), ∃ S : Module.End ℂ W, (∀ i, Commute S (T i)) ∧ ∀ x, P (j (ResearchSupport.Defs.Ramanujan.C3.heckeFixed π h x)) = S (P (j x))) := by
  classical
  intro A V W I _ _ _ _ _ _ _ K π ho hc hu j T c P hs hp hn ht
  have lift (d : ℕ) (t : Fin d → A) (h : StableCosets t K) :
      ∃ S : Module.End ℂ W, (∀ i, Commute S (T i)) ∧ ∀ x, P (j (heckeFixed π h x)) = S (P (j x)) := by
    obtain ⟨S,hS,hj⟩ := ht d t h
    refine ⟨S,hS,fun x => ?_⟩
    rw [hj]
    exact DFunLike.congr_fun (projectCommutes T hs c P hp S hS).eq (j x)
  refine ⟨?_,lift⟩
  obtain ⟨y,hy,orth⟩ := phOrth K π (hu.2.2.2.2 K ho hc) (P.comp j) hn
  let Z : Submodule ℂ V := ⨅ a : A, LinearMap.ker ((innerSL ℂ y.val).toLinearMap.comp (π a))
  have mem (v : V) : v ∈ Z ↔ ∀ a, inner ℂ y.val (π a v) = 0 := by
    unfold Z
    rw [Submodule.mem_iInf]
    simp only [LinearMap.mem_ker]; rfl
  have hZ : Z = ⊥ := by
    apply (hu.1.2 Z (by
      intro a v hv
      rw [mem] at hv ⊢
      intro b
      change ∀ g, inner ℂ y.val (π g v) = 0 at hv
      simpa only [map_mul,Module.End.mul_apply] using hv (b*a))).resolve_right
    intro e
    have h : y.val ∈ Z := e.symm ▸ Submodule.mem_top
    apply hy
    exact inner_self_eq_zero.mp (by simpa using (mem _).mp h 1 : inner ℂ y.val y.val = 0)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change P (j x) = 0 at hx
  have hz : x.val ∈ Z := by
    rw [mem]
    intro a
    obtain ⟨d,t,hd,hst,hk⟩ := phCoset K ho hc a
    obtain ⟨S,_,hS⟩ := lift d t hst
    have e := orth (heckeFixed π hst x) (by change P (j _) = 0; rw [hS,hx,map_zero])
    change inner ℂ y.val (∑ i, π (t i) x.val) = 0 at e
    have he (i : Fin d) : inner ℂ y.val (π (t i) x.val) = inner ℂ y.val (π a x.val) := by
      obtain ⟨k,hk',eq⟩ := hk i
      rw [eq,map_mul,Module.End.mul_apply]
      simpa only [y.property k hk'] using hu.2.2.1 k y.val (π a x.val)
    rw [inner_sum] at e
    simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast hd.ne')
  apply Subtype.ext
  rw [hZ] at hz
  exact hz
