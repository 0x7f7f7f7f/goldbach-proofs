import Conjectures.LanglandsBridges.SecondaryFlagCharacterIdealGrowth.Power

namespace FlagGrowth

open Module

variable {k J V Γ : Type} [Field k] [AddCommGroup J] [Module k J]
  [AddCommGroup V] [Module k V] {H : Submodule k J} {f : J →ₗ[k] V}

-- 同时记录对原子空间的保持性与对子商的作用。
def descends (H : Submodule k J) (f : J →ₗ[k] V) (T : End k J) (S : End k V) : Prop :=
  ∀ x ∈ H, T x ∈ H ∧ f (T x) = S (f x)

theorem descends.mul {A B : End k J} {a b : End k V}
    (hA : descends H f A a) (hB : descends H f B b) : descends H f (A*B) (a*b) := by
  intro x hx
  obtain ⟨h, e⟩ := hB x hx
  obtain ⟨h', e'⟩ := hA (B x) h
  exact ⟨h', e'.trans (congrArg a e)⟩

theorem descends.prod {n : ℕ} {A : Fin n → End k J} {a : Fin n → End k V}
    (h : ∀ i, descends H f (A i) (a i)) :
    descends H f (List.ofFn A).prod (List.ofFn a).prod := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    exact fun _ hx => ⟨hx, rfl⟩
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    exact (h 0).mul (ih (fun i => h i.succ))

theorem descends.linear {I : Type} [Fintype I] (w : I → k)
    {A : I → End k J} {a : I → End k V} (h : ∀ i, descends H f (A i) (a i)) :
    descends H f (∑ i, w i • A i) (∑ i, w i • a i) := by
  intro x hx
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  exact ⟨H.sum_mem (fun i _ => H.smul_mem _ (h i x hx).1),
    Finset.sum_congr rfl (fun i _ => congrArg (fun y => w i • y) (h i x hx).2)⟩

theorem descends.alt {d : ℕ} {R : Γ → End k J} {ρ : Γ → End k V}
    (h : ∀ g, descends H f (R g) (ρ g)) (x : Fin d → Γ) (y : Fin (d+1) → Γ) :
    descends H f (groupAlt R x y) (groupAlt ρ x y) := by
  unfold groupAlt altSum
  refine descends.linear _ (fun σ => ?_)
  exact (h (y 0)).mul (descends.prod fun i => (h (x (σ i))).mul (h (y i.succ)))

-- 子商中非零的算子不可能来自原表示中的零算子。
theorem descends.nonzero {T : End k J} {S : End k V} (h : descends H f T S)
    (surj : ∀ y, ∃ x ∈ H, f x = y) (nz : S ≠ 0) : T ≠ 0 := by
  intro he
  apply nz
  apply LinearMap.ext
  intro v
  obtain ⟨x, hx, rfl⟩ := surj v
  rw [← (h x hx).2, he]
  simp

end FlagGrowth
