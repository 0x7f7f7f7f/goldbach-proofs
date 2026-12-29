import Mathlib

namespace Gr

theorem affMin {m : ℕ} (S : AffineSubspace ℚ (Fin m → ℚ))
    (h : (S : Set (Fin m → ℚ)).Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, (∑ i, (x i)^2) ≤ ∑ i, (y i)^2 := by
  let B : LinearMap.BilinForm ℚ (Fin m → ℚ) := dotProductBilin ℚ ℚ
  have refl : B.IsRefl := by
    intro x y hxy
    exact (dotProduct_comm y x).trans hxy
  have hc : IsCompl S.direction (B.orthogonal S.direction) := by
    apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint refl).mpr
    exact Submodule.disjoint_def.mpr fun x hx hy => dotProduct_self_eq_zero.mp (hy x hx)
  obtain ⟨a, ha⟩ := h
  have ha' : a ∈ S.direction ⊔ B.orthogonal S.direction := by
    rw [hc.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, x, hx, e⟩ := Submodule.mem_sup.mp ha'
  have hxs : x ∈ S := by
    have hh := AffineSubspace.vadd_mem_of_mem_direction (S.direction.neg_mem hu)
      (show a ∈ S from ha)
    change -u + a ∈ S at hh
    simpa only [← e, neg_add_cancel_left] using hh
  refine ⟨x, hxs, fun y hy => ?_⟩
  have ho : dotProduct (y - x) x = 0 := hx _ (AffineSubspace.vsub_mem_direction hy hxs)
  have hn : 0 ≤ dotProduct (y - x) (y - x) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [sub_dotProduct] at ho
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm x y] at hn
  simp only [sq]
  change dotProduct x x ≤ dotProduct y y
  linarith

end Gr


namespace Gr

theorem cross {m : ℕ} (E : Finset (Fin m × Fin m)) (x y : Fin m → ℚ)
    (hx : ¬ ∀ e ∈ E, x e.2 + 1 ≤ x e.1)
    (hy : ∀ e ∈ E, y e.2 + 1 ≤ y e.1)
    (hle : (∑ i, (x i)^2) ≤ ∑ i, (y i)^2) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      let z := t • x + (1-t) • y
      (∀ e ∈ E, z e.2 + 1 ≤ z e.1) ∧
      (∃ e ∈ E, z e.2 + 1 = z e.1) ∧ (∑ i, (z i)^2) ≤ ∑ i, (y i)^2 := by
  classical
  let B := E.filter (fun e => x e.1 < x e.2 + 1)
  let gap := fun (e : Fin m × Fin m) => y e.1 - y e.2 - 1
  let step := fun (e : Fin m × Fin m) => y e.1 - y e.2 - x e.1 + x e.2
  let r := fun e => gap e / step e
  have ne : B.Nonempty := by
    push Not at hx
    obtain ⟨e, he, h⟩ := hx
    exact ⟨e, Finset.mem_filter.mpr ⟨he, h⟩⟩
  have pos (e) (he : e ∈ B) : 0 < step e := by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp he
    dsimp [step]
    linarith [hy e ha]
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image B r ne
  let t := r e
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp he
  have ht : 0 ≤ t := div_nonneg (by dsimp [gap]; linarith [hy e ha]) (pos e he).le
  have hu : t ≤ 1 := by
    apply (div_le_iff₀ (pos e he)).mpr
    dsimp [gap, step]
    linarith
  refine ⟨t, ht, hu, ?_, ?_, ?_⟩
  · intro f hf
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases bad : x f.1 < x f.2 + 1
    · have hB : f ∈ B := Finset.mem_filter.mpr ⟨hf,bad⟩
      have h : t * step f ≤ gap f := (le_div_iff₀ (pos f hB)).mp (hmin f hB)
      dsimp [gap, step] at h
      linarith
    · linarith [mul_le_mul_of_nonneg_left (le_of_not_gt bad) ht,
        mul_le_mul_of_nonneg_left (hy f hf) (sub_nonneg.mpr hu)]
  · refine ⟨e, ha, ?_⟩
    have h : t * step e = gap e := div_mul_cancel₀ _ (pos e he).ne'
    dsimp [gap,step] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ ≤ ∑ i, (t * (x i)^2 + (1-t) * (y i)^2) := by
        apply Finset.sum_le_sum
        intro i _
        linarith [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (x i - y i))]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith [mul_le_mul_of_nonneg_left hle ht]

end Gr


namespace Gr
variable {m : ℕ}

theorem clearSpan (L : Submodule ℤ (Fin m → ℤ)) {x : Fin m → ℚ}
    (hx : x ∈ Submodule.span ℚ ((fun w : Fin m → ℤ => fun i => (w i : ℚ)) '' (L : Set (Fin m → ℤ)))) :
    ∃ (w : Fin m → ℤ) (d : ℤ), 0 < d ∧ w ∈ L ∧ ∀ i, x i = (w i : ℚ) / d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨w, 1, by decide, hw, by simp⟩
  | zero => exact ⟨0, 1, by decide, L.zero_mem, by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨w,d,hd,hw,ex⟩ := ix
    obtain ⟨v,k,hk,hv,ey⟩ := iy
    refine ⟨k • w + d • v, d*k, mul_pos hd hk, L.add_mem (L.smul_mem _ hw) (L.smul_mem _ hv), ?_⟩
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ex, ey, Int.cast_add, Int.cast_mul]
    field_simp
  | smul a x _ ix =>
    obtain ⟨w,d,hd,hw,ex⟩ := ix
    have ha := a.den_pos
    refine ⟨a.num • w, (a.den : ℤ)*d, mul_pos (by exact_mod_cast ha) hd, L.smul_mem _ hw, ?_⟩
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, ex, Int.cast_mul, Int.cast_natCast]
    conv_lhs => lhs; rw [← Rat.num_div_den a]
    rw [div_mul_div_comm]

theorem scaled_mem (L : Submodule ℤ (Fin m → ℤ)) {v : Fin m → ℤ} (hv : v ∈ L) (k : ℤ) :
    (fun i => (v i : ℚ) / k) ∈
      Submodule.span ℚ ((fun w : Fin m → ℤ => fun i => (w i : ℚ)) '' (L : Set (Fin m → ℤ))) := by
  let S := Submodule.span ℚ ((fun w : Fin m → ℤ => fun i => (w i : ℚ)) '' (L : Set (Fin m → ℤ)))
  have hm : (fun i => (v i : ℚ)) ∈ S := Submodule.subset_span ⟨v, hv, rfl⟩
  simpa only [Pi.smul_def, smul_eq_mul, div_eq_inv_mul] using S.smul_mem ((k : ℚ)⁻¹) hm

theorem scaled_ok (v : Fin m → ℤ) {k : ℤ} (hk : 0 < k) (e : Fin m × Fin m) :
    ((v e.2 : ℚ) / k + 1 ≤ (v e.1 : ℚ) / k) ↔ v e.2 + k ≤ v e.1 := by
  have hk' : 0 < (k : ℚ) := by exact_mod_cast hk
  rw [le_div_iff₀ hk', add_mul, div_mul_cancel₀ _ hk'.ne', one_mul]
  exact_mod_cast Iff.rfl

theorem scaled_energy (v : Fin m → ℤ) (k : ℤ) :
    (∑ i, ((v i : ℚ) / k)^2) = ((∑ i, (v i)^2 : ℤ) : ℚ) / (k:ℚ)^2 := by
  simp only [div_pow, ← Finset.sum_div, Int.cast_sum, Int.cast_pow]

theorem liftGoal (m : ℕ) (L : Submodule ℤ (Fin m → ℤ)) (E : Set (Fin m × Fin m))
    (h : ∃ x : Fin m → ℚ, x ∈ Submodule.span ℚ ((fun w : Fin m → ℤ => fun i => (w i : ℚ)) '' (L : Set (Fin m → ℤ))) ∧
      (∀ e ∈ E, x e.2 + 1 ≤ x e.1) ∧
      ∀ y : Fin m → ℚ, y ∈ Submodule.span ℚ ((fun w : Fin m → ℤ => fun i => (w i : ℚ)) '' (L : Set (Fin m → ℤ))) →
        (∀ e ∈ E, y e.2 + 1 ≤ y e.1) → (∑ i, (x i)^2) ≤ ∑ i, (y i)^2) :
    let ok := fun (w : Fin m → ℤ) (d : ℤ) =>
      0 < d ∧ w ∈ L ∧ ∀ e ∈ E, w e.2 + d ≤ w e.1
    let energy := fun w : Fin m → ℤ => ∑ i, (w i)^2
    (∃ w d, ok w d) →
    ∃ w d, ok w d ∧ ∀ v k, ok v k → energy w * k^2 ≤ energy v * d^2 := by
  intro ok energy _
  obtain ⟨x,hx,he,ho⟩ := h
  obtain ⟨w,d,hd,hw,ex⟩ := clearSpan L hx
  refine ⟨w,d,⟨hd,hw,?_⟩,?_⟩
  · intro e hE
    apply (scaled_ok w hd e).mp
    rw [← ex, ← ex]
    exact he e hE
  · intro v k hv
    obtain ⟨hk,hv,he'⟩ := hv
    have hmin := ho _ (scaled_mem L hv k) (fun e hE => (scaled_ok v hk e).mpr (he' e hE))
    simp only [ex, scaled_energy, div_le_div_iff₀ (show (0 : ℚ) < d^2 by positivity)
      (show (0 : ℚ) < k^2 by positivity)] at hmin
    unfold energy
    exact_mod_cast hmin

end Gr

namespace Gr
variable {m : ℕ}
abbrev Vec (m : ℕ) := Fin m → ℚ
def eng (x : Vec m) := ∑ i, (x i)^2
def good (S : AffineSubspace ℚ (Vec m)) (E : Finset (Fin m × Fin m)) (x : Vec m) :=
  x ∈ S ∧ ∀ e ∈ E, x e.2 + 1 ≤ x e.1

def sliceG (S : AffineSubspace ℚ (Vec m)) (e : Fin m × Fin m) :
    AffineSubspace ℚ (Vec m) where
  carrier := {x | x ∈ S ∧ x e.2 + 1 = x e.1}
  smul_vsub_vadd_mem' c x y z hx hy hz := by
    refine ⟨S.smul_vsub_vadd_mem c hx.1 hy.1 hz.1, ?_⟩
    change (c • (x - y) + z : Vec m) e.2 + 1 = (c • (x - y) + z : Vec m) e.1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← hx.2, ← hy.2, ← hz.2]
    ring

theorem joinG (S : AffineSubspace ℚ (Vec m)) {x y : Vec m} (hx : x ∈ S) (hy : y ∈ S) (t : ℚ) :
    t • x + (1-t) • y ∈ S := by
  have h : t • (x-y) + y ∈ S := S.smul_vsub_vadd_mem t hx hy hy
  rw [smul_sub] at h
  rwa [sub_smul, one_smul, ← add_sub_assoc, add_sub_right_comm]

theorem finiteG
    (am : ∀ S : AffineSubspace ℚ (Vec m), (S : Set (Vec m)).Nonempty →
      ∃ x ∈ S, ∀ y ∈ S, eng x ≤ eng y)
    (cr : ∀ (E : Finset (Fin m × Fin m)) (x y : Vec m),
      (¬ ∀ e ∈ E, x e.2 + 1 ≤ x e.1) → (∀ e ∈ E, y e.2 + 1 ≤ y e.1) →
      eng x ≤ eng y → ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      let z := t • x + (1-t) • y
      (∀ e ∈ E, z e.2 + 1 ≤ z e.1) ∧ (∃ e ∈ E, z e.2 + 1 = z e.1) ∧ eng z ≤ eng y)
    (E : Finset (Fin m × Fin m)) (S : AffineSubspace ℚ (Vec m)) :
    ∃ F : Finset (Vec m), ∀ y, good S E y → ∃ x ∈ F, good S E x ∧ eng x ≤ eng y := by
  classical
  induction E using Finset.strongInductionOn generalizing S with
  | _ E ih =>
    by_cases hs : (S : Set (Vec m)).Nonempty
    · obtain ⟨x,hx,hmin⟩ := am S hs
      by_cases he : ∀ e ∈ E, x e.2 + 1 ≤ x e.1
      · exact ⟨{x}, fun y hy => ⟨x, Finset.mem_singleton_self _, ⟨hx,he⟩, hmin y hy.1⟩⟩
      have all (e : Fin m × Fin m) (h : e ∈ E) :=
        ih (E.erase e) (Finset.erase_ssubset h) (sliceG S e)
      choose! F hF using all
      refine ⟨E.biUnion F, ?_⟩
      intro y hy
      obtain ⟨t, _, _, hz⟩ := cr E x y he hy.2 (hmin y hy.1)
      let z := t • x + (1-t) • y
      obtain ⟨hf, ⟨e,hem,heq⟩, hle⟩ := hz
      have hgz : good (sliceG S e) (E.erase e) z :=
        ⟨⟨joinG S hx hy.1 t, heq⟩, fun j hj => hf j (Finset.mem_erase.mp hj).2⟩
      obtain ⟨u,hu,⟨hus,hut⟩,hul⟩ := hF e hem z hgz
      change u ∈ S ∧ u e.2 + 1 = u e.1 at hus
      refine ⟨u, Finset.mem_biUnion.mpr ⟨e, hem, hu⟩, ⟨hus.1, ?_⟩, hul.trans hle⟩
      intro j hj
      by_cases h : j = e
      · subst j; exact hus.2.le
      · exact hut j (Finset.mem_erase.mpr ⟨h,hj⟩)
    · exact ⟨∅, fun y hy => (hs ⟨y,hy.1⟩).elim⟩

theorem extractG (E : Finset (Fin m × Fin m)) (S : AffineSubspace ℚ (Vec m))
    (h : ∃ F : Finset (Vec m), ∀ y, good S E y → ∃ x ∈ F, good S E x ∧ eng x ≤ eng y)
    (h0 : ∃ y, good S E y) : ∃ x, good S E x ∧ ∀ y, good S E y → eng x ≤ eng y := by
  classical
  obtain ⟨F,hF⟩ := h
  obtain ⟨y,hy⟩ := h0
  obtain ⟨z,hz,hg,_⟩ := hF y hy
  obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image (F.filter (good S E)) eng
      ⟨z,Finset.mem_filter.mpr ⟨hz,hg⟩⟩
  refine ⟨w, (Finset.mem_filter.mp hw).2, ?_⟩
  intro v hv
  obtain ⟨u,hu,hg',hle⟩ := hF v hv
  exact (hmin u (Finset.mem_filter.mpr ⟨hu,hg'⟩)).trans hle
end Gr


theorem Conjectures.GeneralizedRamanujan.OptimalIntegralGrading : (by
  classical
  exact ∀ (m : ℕ) (L : Submodule ℤ (Fin m → ℤ)) (E : Set (Fin m × Fin m)),
    let ok := fun (w : Fin m → ℤ) (d : ℤ) =>
      0 < d ∧ w ∈ L ∧ ∀ e ∈ E, w e.2 + d ≤ w e.1
    let energy := fun w : Fin m → ℤ => ∑ i, (w i)^2
    (∃ w d, ok w d) →
    ∃ w d, ok w d ∧ ∀ v k, ok v k → energy w * k^2 ≤ energy v * d^2) := by

  classical
  intro m L E ok energy h
  refine Gr.liftGoal m L E ?_ h
  obtain ⟨w,d,hd,hw,he⟩ := h
  let S := Submodule.span ℚ ((fun w : Fin m → ℤ => fun i => (w i : ℚ)) '' (L : Set (Fin m → ℤ)))
  let D := E.toFinset
  have h0 : ∃ y, Gr.good S.toAffineSubspace D y :=
    ⟨_, Gr.scaled_mem L hw d, fun e hem => (Gr.scaled_ok w hd e).mpr (he e (Set.mem_toFinset.mp hem))⟩
  obtain ⟨x,⟨hx,hg⟩,hm⟩ := Gr.extractG D S.toAffineSubspace
    (Gr.finiteG Gr.affMin Gr.cross D S.toAffineSubspace) h0
  exact ⟨x,hx,fun e hem => hg e (Set.mem_toFinset.mpr hem),
    fun y hy hE => hm y ⟨hy,fun e hem => hE e (Set.mem_toFinset.mp hem)⟩⟩
