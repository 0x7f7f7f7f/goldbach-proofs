import Mathlib
import Conjectures.LanglandsBridges.PrescribedJointEigenvector

theorem Conjectures.LanglandsBridges.DanusDenseExcursionEigenline : (by
  classical
  exact
    ∀ (k X W Γ I : Type) [Field k] [TopologicalSpace k] [T2Space k]
      [IsTopologicalRing k] [TopologicalSpace Γ]
      (e : k ≃+* ℂ) (ι : W → Γ) (r : I → ℕ)
      (V : Submodule k (X → k)) [FiniteDimensional k V]
      (f : V) (D : Finset X) (m : X → ℕ)
      (A : ∀ i, (Fin (r i) → Γ) → Module.End k V)
      (c : ∀ i, (Fin (r i) → Γ) → k),
      DenseRange ι → f ≠ 0 → (∀ x, f.val x ≠ 0 → x ∈ D) →
      (∀ x ∈ D, 0 < m x) →
      (fun x => e.symm (star (e (f.val x)))) ∈ V →
      (∀ i j g h, Function.Commute (A i g) (A j h)) →
      (∀ i v x, Continuous (fun g => (A i g v).val x)) →
      (∀ i, Continuous (c i)) →
      let L := fun v : V => ∑ x ∈ D, v.val x * f.val x / (m x : k)
      (∀ i (w : Fin (r i) → W) v, L (A i (ι ∘ w) v) = c i (ι ∘ w) * L v) →
      (∃ v, L v ≠ 0) ∧
      (∀ i g v, L (A i g v) = c i g * L v) ∧
      ∃ v : V, v ≠ 0 ∧ ∀ i g, A i g v = c i g • v) := by
  classical
  intro k X W Γ I _ _ _ _ _ e ι r V _ f D m A c hd hf hsup hm hv hc hA hcont L hl
  have ne : ∃ v, L v ≠ 0 := by
    let v : V := ⟨_,hv⟩
    refine ⟨v,?_⟩
    intro h
    have h0 := congrArg (fun t => (e t).re) h
    change (e (L v)).re = (e 0).re at h0
    let z := fun x => e (f.val x)
    let a := fun x => (Complex.normSq (z x)) / (m x : ℝ)
    have hcalc : (e (L v)).re = ∑ x ∈ D, a x := by
      unfold L
      rw [map_sum,Complex.re_sum]
      apply Finset.sum_congr rfl
      intro x hx
      change (e (e.symm (star (z x)) * f.val x / (m x : k))).re = _
      rw [map_div₀,map_mul,e.apply_symm_apply,map_natCast]
      change ((star (z x) * z x) / (m x : ℂ)).re = _
      rw [show star (z x) * z x = (Complex.normSq (z x) : ℂ) by rw [mul_comm]; exact Complex.mul_conj _]
      simp [a, ← Complex.ofReal_natCast,← Complex.ofReal_div]
    rw [hcalc,map_zero,Complex.zero_re] at h0
    apply (ne_of_gt (show (∑ x ∈ D, a x) > 0 from ?_)) h0
    have hh : ∃ x, f.val x ≠ 0 := by
      by_contra! h
      exact hf (Subtype.ext (funext h))
    obtain ⟨x,hx⟩ := hh
    apply Finset.sum_pos'
    · exact fun y _ => div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)
    · have hzx : z x ≠ 0 := by simpa [z] using hx
      exact ⟨x,hsup x hx,div_pos (Complex.normSq_pos.mpr hzx) (by exact_mod_cast hm x (hsup x hx))⟩
  have all (i : I) (g : Fin (r i) → Γ) (v : V) : L (A i g v) = c i g * L v := by
    have den : DenseRange (fun w : Fin (r i) → W => ι ∘ w) :=
      DenseRange.piMap (f := fun _ => ι) (fun _ => hd)
    have cl : Continuous (fun t => L (A i t v)) := by
      unfold L
      exact continuous_finsetSum _ (fun x _ => ((hA i v x).mul continuous_const).div_const _)
    exact congrFun (den.equalizer cl ((hcont i).mul continuous_const) (funext fun w => hl i w v)) g
  refine ⟨ne,all,?_⟩
  let φ : V →ₗ[k] k :=
    { toFun := L
      map_add' := by intros; simp [L,add_mul,add_div,Finset.sum_add_distrib]
      map_smul' := by intros; simp [L,Finset.mul_sum,mul_assoc,mul_div_assoc] }
  have hφ : φ ≠ 0 := by
    obtain ⟨v,hv⟩ := ne
    intro e
    exact hv (DFunLike.congr_fun e v)
  obtain ⟨v,hn,hv⟩ := (Conjectures.LanglandsBridges.PrescribedJointEigenvector k V
    (Σ i, Fin (r i) → Γ) (fun p => A p.1 p.2) (fun p => c p.1 p.2) φ
    (fun i j => hc _ _ _ _) hφ (fun p v => all _ _ _)).1
  exact ⟨v,hn,fun i g => hv ⟨i,g⟩⟩
