import Mathlib



theorem Conjectures.AiFoundations.PositiveQuadratureRecovery :
  (by
  classical
  exact ∀ (X : Type) [Fintype X] (V : Submodule ℝ (X → ℝ)) (g u : X → ℝ),
    g ∈ V → (∀ i, 0 ≤ u i) →
    ((∀ h ∈ V, (∀ i, h i ≤ g i + u i) → (∑ i, g i) ≤ ∑ i, h i → h = g) ↔
      ∃ w : X → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, 0 < w i ↔ u i = 0) ∧
      (∀ h ∈ V, ∑ i, w i * h i = ∑ i, h i) ∧
      (∀ h ∈ V, (∀ i, 0 < w i → h i = 0) → h = 0))) := by
  classical
  intro X _ V g u hg hu
  constructor
  · intro unique
    have dir (h : X → ℝ) (hh : h ∈ V) (ha : ∀ i, u i = 0 → h i ≤ 0)
        (hb : 0 ≤ ∑ i, h i) : h = 0 := by
      have small (i : X) : ∃ t : ℝ, 0 < t ∧ |h i| * t < (if u i = 0 then 1 else u i) := by
        apply exists_pos_mul_lt
        split
        · exact one_pos
        · exact lt_of_le_of_ne (hu i) (Ne.symm ‹_›)
      choose t ht hlt using small
      let S := insert (1:ℝ) (Finset.univ.image t)
      have hS : S.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
      let s := S.min' hS
      have hs : 0 < s := by
        have m := S.min'_mem hS
        rcases Finset.mem_insert.mp m with e|m
        · exact lt_of_lt_of_eq one_pos e.symm
        · obtain ⟨i,_,e⟩ := Finset.mem_image.mp m
          exact lt_of_lt_of_eq (ht i) e
      have fit (i : X) : s * h i ≤ u i := by
        by_cases z : u i = 0
        · rw [z]
          exact mul_nonpos_of_nonneg_of_nonpos hs.le (ha i z)
        have b : s ≤ t i := Finset.min'_le S _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
        calc
          s * h i ≤ s * |h i| := mul_le_mul_of_nonneg_left (le_abs_self _) hs.le
          _ = |h i| * s := mul_comm _ _
          _ ≤ |h i| * t i := mul_le_mul_of_nonneg_left b (abs_nonneg _)
          _ ≤ u i := by simpa [z] using (hlt i).le
      have e := unique (g + s • h) (V.add_mem hg (V.smul_mem s hh))
        (fun i => add_le_add_right (fit i) (g i)) (by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          exact le_add_of_nonneg_right (mul_nonneg hs.le hb))
      funext i
      have hi : g i + s * h i = g i := congrFun e i
      exact (mul_eq_zero.mp (add_eq_left.mp hi)).resolve_left hs.ne'
    let B : V →ₗ[ℝ] (Option X → ℝ) :=
      { toFun := fun h i => match i with
          | none => ∑ j, h.val j
          | some j => if u j = 0 then -h.val j else 0
        map_add' := by
          intro a b
          funext i
          cases i with
          | none => simp [Finset.sum_add_distrib]
          | some j => by_cases z : u j = 0 <;> simp [z,add_comm]
        map_smul' := by
          intro a h
          funext i
          cases i with
          | none => simp [Finset.mul_sum]
          | some j => by_cases z : u j = 0 <;> simp [z] }
    have dis : Disjoint (B.range : Set (Option X → ℝ)) (stdSimplex ℝ (Option X)) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨h,rfl⟩ hx
      have zero : h.val = 0 := dir _ h.property (by
        intro i z
        have b := hx.1 (some i)
        simpa [B,z] using b) (hx.1 none)
      have z : h = 0 := Subtype.ext zero
      have e := hx.2
      simp [z] at e
    obtain ⟨l,a,b,low,ab,high⟩ := geometric_hahn_banach_closed_compact
      B.range.convex B.range.closed_of_finiteDimensional
      (convex_stdSimplex ℝ (Option X)) (isCompact_stdSimplex ℝ (Option X)) dis
    have ha : 0 < a := by simpa using low 0 B.range.zero_mem
    have vanish (h : V) : l (B h) = 0 := by
      by_contra ne
      have lt := low ((a / l (B h)) • B h)
        (B.range.smul_mem _ (LinearMap.mem_range.mpr ⟨h,rfl⟩))
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ a ne] at lt
      exact (lt_irrefl a) lt
    let c := fun i : Option X => l (Pi.single i 1)
    have cp (i) : 0 < c i := (ha.trans ab).trans (high _ (single_mem_stdSimplex ℝ i))
    have value (x : Option X → ℝ) : l x = ∑ i, c i * x i := by
      have decomp : (∑ i, x i • (Pi.single i 1 : Option X → ℝ)) = x := by
        funext j
        simp [Finset.sum_apply,Pi.single_apply]
      calc
        l x = l (∑ i, x i • (Pi.single i 1 : Option X → ℝ)) := congrArg l decomp.symm
        _ = _ := by simp [map_sum, c, mul_comm]
    let w := fun i => if u i = 0 then c (some i) / c none else 0
    have pos (i) : 0 < w i ↔ u i = 0 := by
      by_cases z : u i = 0
      · exact iff_of_true (by simpa [w,z] using div_pos (cp (some i)) (cp none)) z
      · simp [w,z]
    have nn (i) : 0 ≤ w i := by
      by_cases z : u i = 0
      · exact ((pos i).mpr z).le
      · simp [w,z]
    have quad (h : X → ℝ) (hh : h ∈ V) : ∑ i, w i * h i = ∑ i, h i := by
      have z := vanish ⟨h,hh⟩
      rw [value,Fintype.sum_option] at z
      have neg : (∑ i, c (some i) * B ⟨h,hh⟩ (some i)) = -(c none * ∑ i, w i * h i) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases e : u i = 0
        · simp [w,B,e,← mul_assoc,mul_div_cancel₀ _ (cp none).ne']
        · simp [w,B,e]
      rw [neg,← sub_eq_add_neg] at z
      exact (mul_left_cancel₀ (cp none).ne' (sub_eq_zero.mp z)).symm
    refine ⟨w,nn,pos,quad,?_⟩
    intro h hh hz
    apply dir _ hh (fun i e => (hz i ((pos i).mpr e)).le)
    rw [← quad h hh,Finset.sum_eq_zero]
    · intro i _
      rcases (nn i).eq_or_lt with e|e
      · rw [← e, zero_mul]
      · rw [hz i e,mul_zero]
  · rintro ⟨w,nn,pos,quad,inj⟩ h hh fit obj
    have hm := V.sub_mem hg hh
    have hn (i : X) (_ : i ∈ (Finset.univ : Finset X)) : 0 ≤ w i * (g-h) i := by
      rcases (nn i).eq_or_lt with e|e
      · rw [← e,zero_mul]
      · exact mul_nonneg (nn i) (sub_nonneg.mpr (by simpa [(pos i).mp e] using fit i))
    have zero : ∑ i, w i * (g-h) i = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg hn)
      rw [quad _ hm]
      simpa [Finset.sum_sub_distrib] using sub_nonpos.mpr obj
    have eq := inj _ hm (fun i hi => (mul_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg hn).mp zero i (Finset.mem_univ i))).resolve_left hi.ne')
    exact (sub_eq_zero.mp eq).symm
