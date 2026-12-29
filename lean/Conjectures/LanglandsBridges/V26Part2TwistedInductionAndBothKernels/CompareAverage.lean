import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.CompareOrder
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitOrbit
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitFrame

/-! Finite averaging of lifts and the effect on a leading frame. -/
noncomputable section

namespace LiuSplit

open LiuInert.Inert (Scale)

variable {k H V : Type} [NontriviallyNormedField k] [Group H] [AddCommGroup V] [Module ℂ V]
  {n q : ℕ} {ord : k → ℤ} {π : k} {g : H →* Mat k n} {α β : Fin n → ℂ}
  {ρ : H →* Module.End ℂ V} {W W' : Submodule ℂ (H → ℂ)} {p p' : (H → ℂ) →ₗ[ℂ] V}

/-- Averaging over the finite orbit of one smooth lift gives an invariant
lift of any Iwahori-fixed vector, with its image unchanged. -/
theorem iw_lift [LocallyCompactSpace k] (s : Scale k q ord π) (hg : model g)
    (d : Presents g q ord α ρ W p) (v : V) (hv : ∀ a, Iw g a → ρ a v = v) :
    ∃ u ∈ W, p u = v ∧ IwFixed g u := by
  classical
  obtain ⟨u, hu, hpu⟩ := d.onto v
  let J := level s g (std n)
  let O := orbit J u
  let : Fintype O := (finite_level_orbit s (d.induced _ hu).2 (std n)).fintype
  have : Nonempty O := ⟨⟨u, ⟨1, rt_one u⟩⟩⟩
  have hm (y : O) : y.val ∈ W ∧ p y.val = v := by
    obtain ⟨a, ha⟩ := y.property
    rw [← ha]
    obtain ⟨hw, he⟩ := d.stable _ hu a.val
    exact ⟨hw, by rw [he, hpu, hv _ ((iw_eq_level s hg _).mpr a.property)]⟩
  let c := (Fintype.card O : ℂ)⁻¹
  refine ⟨c • ∑ y : O, y.val, W.smul_mem c (W.sum_mem fun y _ => (hm y).1), ?_, ?_⟩
  · rw [map_smul, map_sum]
    simp only [fun y => (hm y).2, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') v
  · intro a ha
    have mem (b : H) (hb : b ∈ J) (y : O) : rt b y.val ∈ O := by
      obtain ⟨t, ht⟩ := y.property
      rw [← ht]
      exact ⟨⟨b*t.val, J.mul_mem hb t.property⟩, rt_mul _ _ _⟩
    have ha' := (iw_eq_level s hg _).mp ha
    let perm : Equiv.Perm O := {
      toFun y := ⟨rt a y.val, mem _ ha' y⟩
      invFun y := ⟨rt a⁻¹ y.val, mem _ (J.inv_mem ha') y⟩
      left_inv y := Subtype.ext (by simp [← rt_mul])
      right_inv y := Subtype.ext (by simp [← rt_mul]) }
    funext h
    simp only [rt, Pi.smul_apply, Finset.sum_apply]
    exact congrArg (c • ·) (Equiv.sum_comp perm (fun y => y.val h))

namespace Compare

variable {u v : H → ℂ} {m : ℕ}

lemma fixed_smul (hu : IwFixed g u) (c : ℂ) : IwFixed g (c • u) := by
  intro a ha
  change c • rt a u = _
  rw [hu _ ha]

lemma fixed_sub (hu : IwFixed g u) (hv : IwFixed g v) : IwFixed g (u - v) := by
  intro a ha
  change rt a u - rt a v = _
  rw [hu _ ha, hv _ ha]

def onImage (ρ : H →* Module.End ℂ V) (a : Fin m → H) : Module.End ℂ V :=
  (m : ℂ)⁻¹ • ∑ j, ρ (a j)

lemma avg_mem (d : Presents g q ord α ρ W p) (a : Fin m → H) (hu : u ∈ W) :
    avg a u ∈ W :=
  W.smul_mem _ (W.sum_mem fun j _ => (d.stable u hu (a j)).1)

lemma avg_map (d : Presents g q ord α ρ W p) (a : Fin m → H) (hu : u ∈ W) :
    p (avg a u) = onImage ρ a (p u) := by
  simp only [avg, map_smul, map_sum, onImage, LinearMap.smul_apply, LinearMap.sum_apply,
    fun j => (d.stable u hu (a j)).2]

/-- Subtraction of a diagonal multiple makes all evaluations vanish up to
and including the original leading frame. It suffices to cancel at one
representative, since two representatives differ by a left Borel action. -/
lemma deeper_avg (hg : model g) (pa : Presents g q ord α ρ W p) (hu : u ∈ W)
    {w : Equiv.Perm (Idx n)} (hl : Leads g u w) (a : Fin m → H) (d : Fin n → ℤ)
    (hcalc : ∀ z h, Signed z → TriFrame (g h) z →
      (∀ z' h', Signed z' → TriFrame (g h') z' → Before z' z → u h' = 0) →
      ∃ c : ℝ, 0 < c ∧ avg a u h = (c : ℂ) * spec α z d * u h) :
    ∃ c : ℝ, 0 < c ∧ Deeper g (avg a u - ((c : ℂ) * spec α w d) • u) w := by
  obtain ⟨h, hh, _⟩ := hl.2.1
  obtain ⟨c, hc, he⟩ := hcalc w h hl.1 hh hl.2.2
  let y := avg a u - ((c : ℂ) * spec α w d) • u
  have hzero : y h = 0 := sub_eq_zero.mpr he
  have hy : y ∈ W := W.sub_mem (avg_mem pa _ hu) (W.smul_mem _ hu)
  refine ⟨c, hc, ?_⟩
  intro z b hz hb hzb
  rcases hzb with hzw | rfl
  · have e := hl.2.2 z b hz hb hzw
    obtain ⟨c', _, he'⟩ := hcalc z b hz hb (fun z' b' hz' hb' he =>
      hl.2.2 z' b' hz' hb' (before_trans he hzw))
    change avg a u b - ((c : ℂ) * spec α w d) * u b = 0
    rw [he', e, mul_zero, mul_zero, sub_zero]
  · have e := (pa.induced _ hy).1 (b*h⁻¹) (TriFrame.related hg hz hb hh) h
    simpa only [inv_mul_cancel_right, hzero, mul_zero] using e

end Compare
end LiuSplit
