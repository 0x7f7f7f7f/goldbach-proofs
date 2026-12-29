import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitFactor
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitDetect

/-! Detection of arbitrary nonzero subquotients on Iwahori fixed vectors. -/

namespace LiuSplit

open LiuInert.Inert (Scale)

variable {k H V : Type} [NontriviallyNormedField k] [Group H] [AddCommGroup V] [Module ℂ V]
  {n q : ℕ} {ord : k → ℤ} {π : k} {g : H →* Mat k n} {α : Fin n → ℂ}
  {ρ : H →* Module.End ℂ V} {W : Submodule ℂ (H → ℂ)} {p : (H → ℂ) →ₗ[ℂ] V}
  {x : Fin n → ℝ} {r : ℝ} {w : Equiv.Perm (Idx n)}

lemma Presents.transport (d : Presents g q ord α ρ W p) {u : H → ℂ} (hu : u ∈ W)
    (hp : p u ≠ 0) (a : H) : rt a u ∈ W ∧ p (rt a u) ≠ 0 := by
  refine ⟨(d.stable _ hu a).1, ?_⟩
  intro h
  apply hp
  have he := (d.stable _ (d.stable _ hu a).1 a⁻¹).2
  rwa [← rt_mul, inv_mul_cancel, rt_one, h, map_zero] at he

lemma Within.sub_one {A : Mat k n} (ha : Within ord x 0 A) (s : Scale k q ord π) :
    Within ord x 0 (A-1) := by
  rw [sub_eq_add_neg]
  apply ha.add s
  intro i j h
  rw [Matrix.neg_apply, neg_ne_zero] at h
  rw [Matrix.neg_apply, ord_neg_eq s h]
  exact within_one s x _ _ h

lemma fixed_conj {u : H → ℂ} {a b : H} (h : rt (a⁻¹*b*a) u = u) :
    rt b (rt a u) = rt a u := by
  have he := congrArg (rt a) h
  rwa [← rt_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, rt_mul] at he

/-- After adapting the frame to h, all operators with upper triangular
leading term fix the translated lift. -/
lemma fixed_of_band (s : Scale k q ord π) (hg : model g) (hs : HasShear g)
    (hd : HasDiag g) (hr : 0 ≤ r) {u : H → ℂ} {h a b : H}
    (hu : ∀ z ∈ level s g x, atFlag g (plus s g x r hr) h z → rt z u = u)
    (ha : a ∈ level s g x) (hw : Signed w) (he : TriFrame (g (h*a)) w)
    (hb : Band ord x r w 0 (g b - 1)) : rt b (rt a⁻¹ u) = rt a⁻¹ u := by
  apply fixed_conj
  rw [inv_inv]
  have hlev := (level s g x).mul_mem ((level s g x).mul_mem ha (hb.level s hg hr))
    ((level s g x).inv_mem ha)
  apply hu _ hlev
  obtain ⟨v, c, hv, hc, hbc⟩ := hb.factor s hg hw hr hs hd
  refine ⟨(h*a)*v*(h*a)⁻¹, a*c*a⁻¹, TriFrame.conj hg hw he hv,
    level_conj_plus ha hc, ?_⟩
  rw [hbc]
  simp [mul_assoc]

/-- The minimal-depth argument uses no assumptions on the inducing
parameters. Exactness on the quotient is handled by finite orbit sums. -/
theorem detection [LocallyCompactSpace k] (s : Scale k q ord π) (hg : model g)
    (hs : HasShear g) (hd : HasDiag g) (hel : Eliminates s g) (hn : Normalizes s g) :
    Detection s g := by
  intro V _ _ α ρ W p d v hv
  obtain ⟨x, r, hr, u, h, hu, hp, hu', hm⟩ := detecting_lift s d hv
  obtain ⟨a, w, ha, hw, he⟩ := hel x h
  obtain ⟨y, t, ht, ht', hy, hbound⟩ := perturb x r hr hw
  obtain ⟨hw₁, hw₂⟩ := d.transport hu hp a⁻¹
  have hfix (b : H) (hb : Within ord y t (g b - 1)) : rt b (rt a⁻¹ u) = rt a⁻¹ u := by
    apply fixed_of_band s hg hs hd hr hu' ha hw he
    exact ⟨fun i j h => (hbound i j _ (hb i j h)).1, fun i j h =>
      (hbound i j _ (hb i j h.1)).2 h.2⟩
  have hmin := hm y t ht _ hw₁ hw₂ (fun b hb => hfix b hb.1.within)
  have hzero : r = 0 := le_antisymm (le_of_not_gt fun h => (ht' h).not_ge hmin) hr
  obtain ⟨hzero', hreg⟩ := hy hzero
  subst t
  obtain ⟨c, hc⟩ := hn y hreg
  obtain ⟨hc₁, hc₂⟩ := d.transport hw₁ hw₂ c
  exact ⟨_, hc₁, hc₂, fun b hb => fixed_conj (hfix _ ((hc b hb).1.sub_one s))⟩

end LiuSplit
