import Mathlib

theorem Conjectures.LanglandsBridges.DanusInertiaColumnsTrace : (by
  classical
  exact
    ∀ (k V W U : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      [AddCommGroup U] [Module k U] [FiniteDimensional k U]
      (i : U →ₗ[k] W) (B : Module.End k U) (p : W →ₗ[k] V) (T : Module.End k V) (F : Module.End k W)
      (q : k), Function.Injective i → Function.Surjective p → Function.Exact i p →
      F.comp i = i.comp (q • B) → p.comp F = T.comp p →
      ∀ n : ℕ, LinearMap.trace k W (F^n) =
        LinearMap.trace k V (T^n) + q^n * LinearMap.trace k U (B^n)) := by
  classical
  intro k V W U _ _ _ _ _ _ _ _ _ _ i B p T F q hi hp hex hF hT n
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hsub := Module.End.commute_pow_left_of_commute hF n
  have hquot := Module.End.commute_pow_left_of_commute hT.symm n
  let a := (T ^ n).comp p
  have hmem (w : W) : (F ^ n - s.comp a) w ∈ LinearMap.range i := by
    rw [← LinearMap.exact_iff.mp hex, LinearMap.mem_ker]
    change p ((F ^ n) w - s (a w)) = 0
    rw [map_sub, show p (s (a w)) = a w from DFunLike.congr_fun hs _]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hquot.symm w)
  let r := (F ^ n - s.comp a).codRestrictOfInjective i hi hmem
  have hr : i.comp r = F ^ n - s.comp a :=
    LinearMap.codRestrictOfInjective_comp _ _ _ _
  have hri : r.comp i = (q • B) ^ n := by
    apply LinearMap.ext
    intro u
    apply hi
    change (i.comp r) (i u) = (i.comp ((q • B) ^ n)) u
    rw [hr, ← hsub]
    simp [a, hex.apply_apply_eq_zero]
  have has : a.comp s = T ^ n := by
    rw [show a = (T ^ n).comp p from rfl, LinearMap.comp_assoc, hs, LinearMap.comp_id]
  have hsplit : F ^ n = s.comp a + i.comp r := by
    rw [hr, add_sub_cancel]
  rw [hsplit, map_add, LinearMap.trace_comp_comm' a, LinearMap.trace_comp_comm' r,
    has, hri, smul_pow, map_smul, smul_eq_mul]
