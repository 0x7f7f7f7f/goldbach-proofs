import Mathlib

theorem Conjectures.LanglandsBridges.DanusScalingHomologyBound : (by
  classical
  exact
    ∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (d : Module.End k V) (e : Module.End k W) (f : V →ₗ[k] W),
      d*d = 0 → e*e = 0 → LinearMap.range d = LinearMap.ker d →
      (∀ x, f (d x) = e (f x)) →
      Module.finrank k (LinearMap.ker e ⧸
        (LinearMap.range e).comap (LinearMap.ker e).subtype) ≤
        Module.finrank k (LinearMap.ker f) + Module.finrank k (W ⧸ LinearMap.range f)) := by
  classical
  intro k V W _ _ _ _ _ _ _ d e f _ he hd hf
  have hle : LinearMap.range e ≤ LinearMap.ker e := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun he x)
  have hhom := ((LinearMap.range e).comap (LinearMap.ker e).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at hhom
  let F := f.comp (LinearMap.range d).subtype
  have hr : LinearMap.range F ≤ LinearMap.range e := by
    rintro _ ⟨⟨_,x,rfl⟩,rfl⟩
    exact ⟨f x,(hf x).symm⟩
  have hk : (LinearMap.ker F).map (LinearMap.range d).subtype ≤ LinearMap.ker f := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have hrk := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at hrk
  have hrr := Submodule.finrank_mono hr
  have hrF := F.finrank_range_add_finrank_ker
  have hrd := d.finrank_range_add_finrank_ker
  rw [← hd] at hrd
  have hre := e.finrank_range_add_finrank_ker
  have hrf := f.finrank_range_add_finrank_ker
  have hq := (LinearMap.range f).finrank_quotient_add_finrank
  omega
