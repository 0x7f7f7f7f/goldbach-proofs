import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.CategoryTheory.Iso

open CategoryTheory

set_option maxHeartbeats 900000 in

theorem Conjectures.LanglandsBridges.HorizontalTrialityPullbackViaMovingAbelCharts : (by
  classical
  exact
    ∀ (k I V : Type) [Field k] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (ev : I → Module.Dual k V),
      (∀ x : V, ((∀ i, ev i x = 0) → x = 0)) →
      let spans := fun s : Finset I =>
        ∀ w : Module.Dual k V, ∃ a : I → k, ∑ i ∈ s, a i • ev i = w
      ∀ (A B : Type) [CategoryTheory.Category.{0} A] [CategoryTheory.Category.{0} B]
        (D E : Finset I → Type) [∀ s, CategoryTheory.Category.{0} (D s)]
        [∀ s, CategoryTheory.Category.{0} (E s)],
        let H := fun {C : Type} [CategoryTheory.Category.{0} C] (a b : C) => Quiver.Hom a b
        let c := fun {C : Type} [CategoryTheory.Category.{0} C]
          {a b d : C} (f : H a b) (g : H b d) => CategoryTheory.CategoryStruct.comp f g
        let iso := fun {C : Type} [CategoryTheory.Category.{0} C] (a b : C) =>
          CategoryTheory.Iso a b
        ∀ (R : CategoryTheory.Functor A B)
          (T : CategoryTheory.Functor A A) (T' : CategoryTheory.Functor B B)
          (j : ∀ s, CategoryTheory.Functor (D s) (E s))
          (e : ∀ s, CategoryTheory.Functor (D s) A)
          (e' : ∀ s, CategoryTheory.Functor (E s) B)
          (X Y : A) (a : iso X (T.obj X)) (b : iso Y (T.obj Y))
          (f : iso (R.obj X) (R.obj Y))
          (t : ∀ U : A, iso (R.obj (T.obj U)) (T'.obj (R.obj U)))
          (q : ∀ s, ∀ M : D s, iso (R.obj ((e s).obj M)) ((e' s).obj ((j s).obj M))),
          (∀ U V : A, ∀ g : H U V,
            c (R.map (T.map g)) (t V).hom = c (t U).hom (T'.map (R.map g))) →
          c (c (R.map a.hom) (t X).hom) (T'.map f.hom) =
            c (c f.hom (R.map b.hom)) (t Y).hom →
          Function.Injective (fun h : H Y Y => R.map h) →
          Function.Injective (fun h : H Y (T.obj Y) => R.map h) →
          (∀ s, ∀ M N : D s, Function.Bijective (fun h : H M N => (j s).map h)) →
          (∀ s, ∀ M N : D s, ∀ h : H M N,
            c (R.map ((e s).map h)) (q s N).hom =
              c (q s M).hom ((e' s).map ((j s).map h))) →
          (∀ s, (spans s →
            ∃ (M N : D s) (u : iso ((e s).obj M) X) (v : iso ((e s).obj N) Y)
              (g : iso ((j s).obj M) ((j s).obj N)),
              c (c (R.map u.hom) f.hom) (R.map v.inv) =
                c (c (q s M).hom ((e' s).map g.hom)) (q s N).inv)) →
          (∃ s, spans s) ∧
          (∃! h : iso X Y, R.map h.hom = f.hom) ∧
          (∀ h : iso X Y, (R.map h.hom = f.hom →
            c a.hom (T.map h.hom) = c h.hom b.hom))) := by
  classical
  intro k I V _ _ _ _ ev hsep spans A B _ _ D E _ _ H c iso R T T' j e e' X Y a b f t q
    hnat hret hyy hyt hfull hsq hchart
  -- Separation means that the span has zero annihilator in V.
  let W := Submodule.span k (Set.range ev)
  have hz : W.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact hsep x fun i =>
      (Submodule.mem_dualCoannihilator x).mp hx (ev i) (Submodule.subset_span ⟨i,rfl⟩)
  have htop : W = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W),
      hz, Submodule.dualAnnihilator_bot]
  obtain ⟨U,hu,_,hspan,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn k (Set.range ev)
  choose pick hpick using fun y : ↥U => (hu y.property : ∃ i, ev i = y.val)
  let s : Finset I := Finset.univ.image pick
  have hs : spans s := by
    intro w
    apply (Submodule.mem_span_image_finset_iff_exists_fun' k).mp
    have incl : (U : Set (Module.Dual k V)) ⊆ ev '' (s : Set I) := by
      intro y hy
      exact ⟨pick ⟨y,hy⟩, Finset.mem_image.mpr ⟨⟨y,hy⟩, Finset.mem_univ _, rfl⟩,
        hpick ⟨y,hy⟩⟩
    apply Submodule.span_mono incl
    rw [hspan, show Submodule.span k (Set.range ev) = ⊤ from htop]
    exact Submodule.mem_top
  refine ⟨⟨s, hs⟩, ?_, ?_⟩
  · obtain ⟨M,N,u,v,g,hg⟩ := hchart s hs
    obtain ⟨α, hα⟩ := (hfull s M N).2 g.hom
    obtain ⟨β, hβ⟩ := (hfull s N M).2 g.inv
    dsimp only at hα hβ
    have hab : α ≫ β = 𝟙 M := by
      apply (hfull s M M).1
      dsimp only
      rw [Functor.map_comp, hα, hβ, Iso.hom_inv_id, (j s).map_id]
    have hba : β ≫ α = 𝟙 N := by
      apply (hfull s N N).1
      dsimp only
      rw [Functor.map_comp, hα, hβ, Iso.inv_hom_id, (j s).map_id]
    let isoMN : M ≅ N := ⟨α,β,hab,hba⟩
    let h := u.symm.trans (((e s).mapIso isoMN).trans v)
    have he : R.map ((e s).map α) = (R.map u.hom ≫ f.hom) ≫ R.map v.inv := by
      have hq := hsq s M N α
      dsimp only [c] at hg hq
      rw [hα] at hq
      rw [hg, ← cancel_mono (q s N).hom, hq, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hh : R.map h.hom = f.hom := by
      change R.map (u.inv ≫ (e s).map α ≫ v.hom) = _
      rw [R.map_comp, R.map_comp, he, Category.assoc, ← R.map_comp, Iso.inv_hom_id,
        R.map_id, Category.comp_id, ← Category.assoc, ← R.map_comp, Iso.inv_hom_id,
        R.map_id, Category.id_comp]
    refine ⟨h, hh, ?_⟩
    intro h' hh'
    apply Iso.ext
    apply (cancel_epi h.inv).mp
    apply hyy
    dsimp only
    rw [R.map_comp, R.map_comp, hh, hh']
  · intro h hh
    apply (cancel_epi h.inv).mp
    apply hyt
    dsimp only [c] at hnat hret ⊢
    rw [R.map_comp, R.map_comp, R.map_comp, R.map_comp, ← cancel_mono (t Y).hom,
      Category.assoc, Category.assoc, hnat, hh, ← Category.assoc (R.map a.hom),
      hret, Category.assoc (f.hom)]
    simp only [Category.assoc]
