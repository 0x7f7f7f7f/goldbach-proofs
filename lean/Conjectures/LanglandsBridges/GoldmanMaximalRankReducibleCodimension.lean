import Mathlib

section
namespace GoldmanRank
open Module

private theorem comp_bound {V W U : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] U) :
    finrank ℂ (LinearMap.range f) + finrank ℂ (LinearMap.range g) ≤
      finrank ℂ (LinearMap.range (g.comp f)) + finrank ℂ W := by
  have hker : finrank ℂ (LinearMap.ker (g.comp f)) ≤
      finrank ℂ (LinearMap.ker g) + finrank ℂ (LinearMap.ker f) := by
    have h := f.lift_rank_comap_le (LinearMap.ker g)
    simp only [← Submodule.finrank_eq_rank, Cardinal.lift_natCast] at h
    exact_mod_cast h
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  have h₃ := (g.comp f).finrank_range_add_finrank_ker
  omega

theorem restrict_bound {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : V →ₗ[ℂ] V) (A ω : V →ₗ[ℂ] Module.Dual ℂ V) (h : ℕ)
    (hp : Module.finrank ℂ ↥(LinearMap.range P) + h = Module.finrank ℂ V)
    (ha : ∀ u v, A u v = ω (P u) (P v)) :
    Module.finrank ℂ ↥(LinearMap.range ω) ≤ Module.finrank ℂ ↥(LinearMap.range A) + 2*h := by
  have hA : A = P.dualMap.comp (ω.comp P) :=
    LinearMap.ext fun u => LinearMap.ext fun v => ha u v
  have h₁ := comp_bound P ω
  have h₂ := comp_bound (ω.comp P) P.dualMap
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq, ← hA] at h₂
  omega

end GoldmanRank
end

section
namespace GoldmanRank

theorem rank_pull {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (d : V →ₗ[ℂ] W) (ω : V →ₗ[ℂ] Module.Dual ℂ V) (Ω : W →ₗ[ℂ] Module.Dual ℂ W)
    (hi : Function.Injective Ω) (hp : ∀ u v, ω u v = Ω (d u) (d v)) :
    Module.finrank ℂ ↥(LinearMap.range ω) ≤ Module.finrank ℂ W ∧
      (Function.Surjective d ↔ Module.finrank ℂ ↥(LinearMap.range ω) = Module.finrank ℂ W) := by
  have hker : LinearMap.ker d ≤ LinearMap.ker ω := by
    intro u hu
    rw [LinearMap.mem_ker] at hu ⊢
    ext v
    rw [hp,hu,map_zero]
    rfl
  have hdim := Submodule.finrank_mono hker
  have hd := d.finrank_range_add_finrank_ker
  have hw := ω.finrank_range_add_finrank_ker
  have hle := (LinearMap.range d).finrank_le
  refine ⟨by omega, ?_, ?_⟩
  · intro hs
    have he : LinearMap.ker d = LinearMap.ker ω := by
      apply le_antisymm hker
      intro u hu
      rw [LinearMap.mem_ker] at hu ⊢
      apply hi
      rw [map_zero]
      ext w
      obtain ⟨v,rfl⟩ := hs w
      rw [← hp,hu]
      rfl
    have hd' : Module.finrank ℂ (LinearMap.range d) = Module.finrank ℂ W := by
      rw [LinearMap.range_eq_top.mpr hs, finrank_top]
    rw [he] at hd
    omega
  · intro he
    apply LinearMap.range_eq_top.mp
    exact Submodule.eq_top_of_finrank_eq (by omega)

end GoldmanRank
end

section
namespace GoldmanRank

theorem vertical {V U : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (x : V →ₗ[ℂ] U) (a : V →ₗ[ℂ] Module.Dual ℂ U) (ω : V →ₗ[ℂ] Module.Dual ℂ V)
    (ha : ∀ u v, ω u v = a u (x v) - a v (x u)) (hx : Function.Surjective x) :
    2 * Module.finrank ℂ ↥(Submodule.map a (LinearMap.ker x)) ≤
      Module.finrank ℂ ↥(LinearMap.range ω) := by
  let K := LinearMap.ker x
  let f := ω.comp K.subtype
  let d := K.subtype.dualMap.comp (LinearMap.range ω).subtype
  have hr : Module.finrank ℂ (Submodule.map a K) = Module.finrank ℂ (LinearMap.range f) := by
    have hf : f = x.dualMap.comp (a.comp K.subtype) := by
      ext u v
      change ω u.val v = a u.val (x v)
      rw [ha, show x u.val = 0 from u.property, map_zero, sub_zero]
    rw [hf, LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
    exact (Submodule.equivMapOfInjective x.dualMap
      (LinearMap.dualMap_injective_of_surjective hx) _).finrank_eq
  -- Restriction to K contains the full transpose image, by skew-symmetry.
  have him : LinearMap.range f.dualMap ≤ LinearMap.range d := by
    rintro _ ⟨φ, rfl⟩
    obtain ⟨v, rfl⟩ := (Module.evalEquiv ℂ V).surjective φ
    refine ⟨⟨ω (-v), -v, rfl⟩, ?_⟩
    ext u
    change ω (-v) u.val = ω u.val v
    rw [map_neg, LinearMap.neg_apply, ha, ha, neg_sub]
  -- Every functional coming from K vanishes on K.
  have hker : LinearMap.range f ≤
      Submodule.map (LinearMap.range ω).subtype (LinearMap.ker d) := by
    rintro _ ⟨u,rfl⟩
    refine ⟨⟨ω u.val, u.val, rfl⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
    ext v
    change ω u.val v.val = 0
    rw [ha, show x u.val = 0 from u.property, show x v.val = 0 from v.property,
      map_zero, map_zero, sub_zero]
  have hi := Submodule.finrank_mono him
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range] at hi
  have hk := (Submodule.finrank_mono hker).trans (Submodule.finrank_map_le _ _)
  rw [two_mul, hr]
  exact (Nat.add_le_add hi hk).trans_eq d.finrank_range_add_finrank_ker

end GoldmanRank
end

theorem Conjectures.LanglandsBridges.GoldmanMaximalRankReducibleCodimension : (by
  classical
  exact
    ∀ (X Y V U W : Type*) [TopologicalSpace X] [IrreducibleSpace X] [TopologicalSpace Y]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (g : ℕ) (e6 : Bool) (S : Set Y) (f : X → Y)
      (d : X → V →ₗ[ℂ] W) (x : X → V →ₗ[ℂ] U)
      (a : X → V →ₗ[ℂ] Module.Dual ℂ U)
      (ω : X → V →ₗ[ℂ] Module.Dual ℂ V) (Ω : X → W →ₗ[ℂ] Module.Dual ℂ W)
      (codim : Set X → ℕ),
      let N := (g-1) * (if e6 then 78 else 28)
      let c := if e6 then 36 else 10
      let rank := fun A : V →ₗ[ℂ] Module.Dual ℂ V => Module.finrank ℂ ↥(LinearMap.range A)
      let good := f ⁻¹' S
      let high := {p : X | 2*N ≤ rank (ω p)}
      let sm := {p : X | p ∈ good ∧ Function.Surjective (d p)}
      2 ≤ g → Module.finrank ℂ W = 2*N → codim Set.univ = 0 →
      Continuous f → IsOpen S → (IsConnected S → IsIrreducible S) →
      (∀ n, IsOpen {p : X | n ≤ rank (ω p)}) →
      (∀ p u v, ω p u v = a p u (x p v) - a p v (x p u)) →
      (∀ p, (p ∈ good → Function.Injective (Ω p) ∧
        ∀ u v, ω p u v = Ω p (d p u) (d p v))) →
      (∀ Z : Set X, (IsOpen Z → Z ⊆ sm → IsOpen (f '' Z))) →
      (∀ Z : Set X, (IsClosed Z → IsIrreducible Z → Disjoint Z good →
        ∃ R : Set X, R ⊆ Z ∧ Z ⊆ closure R ∧
          ∀ p, (p ∈ R → ∃ (P : V →ₗ[ℂ] V) (A : V →ₗ[ℂ] Module.Dual ℂ V),
            Module.finrank ℂ ↥(LinearMap.range P) + codim Z = Module.finrank ℂ V ∧
            (∀ u v, A u v = ω p (P u) (P v)) ∧ rank A ≤ 2*g*c))) →
      (∀ p, rank (ω p) ≤ 2*N) ∧ 6 ≤ N - g*c ∧
      (∀ Z : Set X, (IsClosed Z → IsIrreducible Z → Disjoint Z good →
        (Z ∩ high).Nonempty → N - g*c ≤ codim Z)) ∧
      (∀ p, (p ∈ good → (p ∈ sm ↔ rank (ω p) = 2*N))) ∧
      (∀ p, (Function.Surjective (x p) →
        N ≤ Module.finrank ℂ ↥(Submodule.map (a p) (LinearMap.ker (x p))) →
        p ∈ high)) ∧
      (high.Nonempty → Dense good ∧ IsOpen sm ∧ Dense sm ∧
        (f '' sm).Nonempty ∧ IsOpen (f '' sm) ∧
        (IsConnected S → S ⊆ closure (f '' sm)))) := by
  classical
  intro X Y V U W _ _ _ _ _ _ _ _ _ _ _ _ g e6 S f d x a ω Ω codim N c rank good high sm
    hg hdim hcod hf hS hcon hopen hω hp hmap hred
  have hgopen : IsOpen good := hS.preimage hf
  have hhopen : IsOpen high := hopen (2*N)
  have hgap : 6 ≤ N - g*c := by
    unfold N c
    cases e6 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have bound (Z : Set X) (hcl : IsClosed Z) (hir : IsIrreducible Z)
      (hdis : Disjoint Z good) (hz : (Z ∩ high).Nonempty) : N - g*c ≤ codim Z := by
    obtain ⟨R, _, hr, hR⟩ := hred Z hcl hir hdis
    obtain ⟨p,hpZ,hpH⟩ := hz
    obtain ⟨q,hqh,hqR⟩ := mem_closure_iff.mp (hr hpZ) high hhopen hpH
    obtain ⟨P,A,hP,ha,hB⟩ := hR q hqR
    have hl : rank (ω q) ≤ rank A + 2*codim Z :=
      GoldmanRank.restrict_bound P A (ω q) _ hP ha
    change 2*N ≤ rank (ω q) at hqh
    rw [Nat.mul_assoc] at hB
    omega
  have existsGood (hne : high.Nonempty) : good.Nonempty := by
    by_contra hempty
    have hd : Disjoint (Set.univ : Set X) good := Set.disjoint_left.mpr
      (fun p _ hpg => hempty ⟨p,hpg⟩)
    have hb := bound Set.univ isClosed_univ (IrreducibleSpace.isIrreducible_univ X)
      hd (by simpa using hne)
    omega
  have localRank (p : X) (h : p ∈ good) :
      rank (ω p) ≤ 2*N ∧ (Function.Surjective (d p) ↔ rank (ω p) = 2*N) := by
    rw [← hdim]
    exact GoldmanRank.rank_pull (d p) (ω p) (Ω p) (hp p h).1 (hp p h).2
  have upper (p : X) : rank (ω p) ≤ 2*N := by
    by_contra! he
    have hg' := existsGood ⟨p, he.le⟩
    obtain ⟨q,hq,hhigh⟩ := nonempty_preirreducible_inter hgopen (hopen (2*N+1))
      hg' ⟨p,he⟩
    exact Nat.not_succ_le_self _ (le_trans hhigh (localRank q hq).1)
  have eq (p : X) (h : p ∈ good) : p ∈ sm ↔ rank (ω p) = 2*N :=
    (and_iff_right h).trans (localRank p h).2
  refine ⟨upper, hgap, bound, eq, ?_, ?_⟩
  · intro p hx hn
    exact le_trans (Nat.mul_le_mul_left 2 hn)
      (GoldmanRank.vertical (x p) (a p) (ω p) (hω p) hx)
  · intro hne
    have hg' := existsGood hne
    have heq : sm = good ∩ high := by
      ext p
      exact ⟨fun h => ⟨h.1, ((eq p h.1).mp h).ge⟩,
        fun h => (eq p h.1).mpr (le_antisymm (upper p) h.2)⟩
    have hs : IsOpen sm := heq.symm ▸ hgopen.inter hhopen
    have hs' : sm.Nonempty := heq.symm ▸ nonempty_preirreducible_inter hgopen hhopen hg' hne
    have hi : IsOpen (f '' sm) := hmap sm hs (Set.Subset.refl sm)
    refine ⟨hgopen.dense hg', hs, hs.dense hs', hs'.image f, hi, ?_⟩
    intro hc y hy
    apply mem_closure_iff.mpr
    intro o ho hyo
    obtain ⟨p,hp'⟩ := hs'
    obtain ⟨z,_,hz⟩ := (hcon hc).2 o (f '' sm) ho hi ⟨y,hy,hyo⟩
      ⟨f p, hp'.1, ⟨p,hp',rfl⟩⟩
    exact ⟨z,hz⟩
