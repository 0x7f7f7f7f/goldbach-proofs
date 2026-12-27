import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.MicroBlocks
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.ProductGrid
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.SupplyLaw

section

/-! Exact subdivision of half-open multiplicative cubes. -/

noncomputable section
namespace Cubic81.LogGrid
open Semi Finset Real
open scoped Classical BigOperators

variable {v w x y : Space} {r δ : ℝ} {m k : ℕ} {p q : Digits}

def corner (v : Space) (δ : ℝ) (p : Digits) : Space :=
  fun i => v i * exp (p i * δ)

def slab (v : Space) (δ : ℝ) (p : Digits) : Set Space :=
  cell (corner v δ p) δ

lemma solid_one : solid 1 := fun _ => one_ne_zero

lemma solid_corner (hv : solid v) (δ : ℝ) (p : Digits) : solid (corner v δ p) :=
  fun i => mul_ne_zero (hv i) (exp_pos _).ne'

lemma mem_slab :
    y ∈ slab v δ p ↔
      ∀ i, ∃ s ∈ Set.Ico (p i * δ) ((p i + 1)*δ), y i = v i * exp s := by
  unfold slab cell
  apply forall_congr'
  intro i
  constructor
  · rintro ⟨s,⟨hs,hu⟩,he⟩
    refine ⟨p i * δ+s,⟨le_add_of_nonneg_right hs,?_⟩,?_⟩
    · rw [add_mul,one_mul]
      exact add_lt_add_right hu _
    rw [he,corner,exp_add,mul_assoc]
  rintro ⟨s,⟨hs,hu⟩,he⟩
  refine ⟨s-p i*δ,⟨sub_nonneg.mpr hs,?_⟩,?_⟩
  · rw [add_mul,one_mul] at hu
    linarith only [hu]
  rw [he,corner,mul_assoc,← exp_add,add_sub_cancel]

lemma slab_sub (v : Space) (hδ : 0 ≤ δ) (hp : p ∈ digits m) :
    slab v δ p ⊆ cell v (m*δ) := by
  intro y hy i
  obtain ⟨s,hs,he⟩ := mem_slab.mp hy i
  refine ⟨s,⟨le_trans (by positivity) hs.1, hs.2.trans_le ?_⟩,he⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast mem_digits.mp hp i) hδ

lemma slab_of_mem (hδ : 0 < δ) (hy : y ∈ cell v (m*δ)) :
    ∃ p ∈ digits m, y ∈ slab v δ p := by
  choose s hs he using hy
  let p : Digits := fun i => ⌊s i/δ⌋₊
  have hq (i) := div_nonneg (hs i).1 hδ.le
  refine ⟨p,mem_digits.mpr fun i => ?_,mem_slab.mpr fun i => ⟨s i,⟨?_,?_⟩,he i⟩⟩
  · exact (Nat.floor_lt (hq i)).mpr ((div_lt_iff₀ hδ).mpr (hs i).2)
  · exact (le_div_iff₀ hδ).mp (Nat.floor_le (hq i))
  exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)

lemma slab_unique (hv : solid v) (hδ : 0 < δ)
    (hp : y ∈ slab v δ p) (hq : y ∈ slab v δ q) : p = q := by
  funext i
  obtain ⟨s,hs,he⟩ := mem_slab.mp hp i
  obtain ⟨t,ht,hf⟩ := mem_slab.mp hq i
  have hh := exp_injective (mul_left_cancel₀ (hv i) (he.symm.trans hf))
  subst t
  have h₁ : (p i:ℝ) < q i+1 := lt_of_mul_lt_mul_right (hs.1.trans_lt ht.2) hδ.le
  have h₂ : (q i:ℝ) < p i+1 := lt_of_mul_lt_mul_right (ht.1.trans_lt hs.2) hδ.le
  norm_cast at h₁ h₂
  omega

lemma corner_first (v : Space) (δ : ℝ) (k : ℕ) (p q : Digits) :
    corner v δ (first k p+q) = corner (corner v (k*δ) p) δ q := by
  ext i
  rw [corner,corner,corner,mul_assoc,← exp_add,Pi.add_apply,first]
  push_cast
  ring_nf

lemma slab_first (v : Space) (δ : ℝ) (k : ℕ) (p q : Digits) :
    slab v δ (first k p+q) = slab (corner v (k*δ) p) δ q := by
  rw [slab,corner_first]; rfl

lemma slab_coupled {a : Digits} (hδ : 0 < δ)
    (ha : a ∈ digits 2) (hx : x ∈ slab (1:Space) δ p)
    (hy : y ∈ slab v δ q) {z : Space} (hz : z ∈ slab v δ (a+p+q)) (i : Fin 3) :
    ∃ s t : ℝ, x i*y i = v i*exp s ∧ z i = v i*exp t ∧ |s-t| ≤ 2*δ := by
  obtain ⟨u,⟨hu,hu'⟩,eu⟩ := mem_slab.mp hx i
  obtain ⟨w,⟨hw,hw'⟩,ew⟩ := mem_slab.mp hy i
  obtain ⟨t,⟨ht,ht'⟩,et⟩ := mem_slab.mp hz i
  refine ⟨u+w,t,?_,et,?_⟩
  · rw [eu,ew,Pi.one_apply,one_mul,exp_add]
    ring
  simp only [Pi.add_apply,Nat.cast_add] at ht ht'
  have hb : (a i:ℝ) ≤ 1 := by
    exact_mod_cast (show a i ≤ 1 from Nat.le_of_lt_succ (mem_digits.mp ha i))
  rw [abs_le]
  constructor <;> linarith only [hu,hu',hw,hw',ht,ht',
    mul_le_mul_of_nonneg_right hb hδ.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (a i)) hδ.le]

end Cubic81.LogGrid

end
end

section

/-! Quantitative bounds for the lengths and volumes of the cells. -/

noncomputable section
namespace Cubic81.LogGrid
open Semi Finset Real
open scoped Classical BigOperators

variable {v w : Space} {r s δ : ℝ} {m : ℕ} {p : Digits}

def tiny (r : ℝ) : Prop := 0 < r ∧ r ≤ 10^(-30:ℤ)

lemma exp_tiny (hr : r ≤ 1002 * (10:ℝ)^(-30:ℤ)) :
    exp (6*r) ≤ 1+1/10^24 := by
  have hi := mul_le_mul_of_nonneg_right (add_one_le_exp (-(6*r))) (exp_pos (6*r)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hi
  norm_num at hr
  linarith only [hi,mul_le_mul_of_nonneg_right hr (exp_pos (6*r)).le]

lemma exp_step (_hr : 0 ≤ r) : r ≤ exp r-1 ∧ exp r-1 ≤ r*exp r := by
  have hi := mul_le_mul_of_nonneg_right (add_one_le_exp (-r)) (exp_pos r).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hi
  exact ⟨by linarith only [add_one_le_exp r],by linarith only [hi]⟩

lemma corner_lower (v : Space) (hδ : 0 ≤ δ) (p : Digits) (i : Fin 3) :
    |v i| ≤ |corner v δ p i| := by
  rw [corner,abs_mul,abs_of_pos (exp_pos _)]
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_exp_iff.mpr (by positivity))

lemma corner_upper (v : Space) (hδ : 0 ≤ δ) (hp : p ∈ digits m) (i : Fin 3) :
    |corner v δ p i| ≤ |v i| * exp (m*δ) := by
  rw [corner,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (mem_digits.mp hp i).le) hδ)

lemma side_bounds (v : Space) (hδ : 0 ≤ δ) (hp : p ∈ digits m) (i : Fin 3) :
    |v i| * δ ≤ right (corner v δ p) δ i - left (corner v δ p) δ i ∧
    right (corner v δ p) δ i - left (corner v δ p) δ i ≤ |v i| * δ * exp (2*(m*δ)) := by
  rw [side_eq]
  refine ⟨mul_le_mul (corner_lower v hδ p i) (exp_step hδ).1 hδ (abs_nonneg _),?_⟩
  have hm : 1 ≤ (m:ℝ) := by
    exact_mod_cast (show 1 ≤ m by have := mem_digits.mp hp i; omega)
  apply (mul_le_mul (corner_upper v hδ hp i) (exp_step hδ).2
    (sub_nonneg.mpr (one_le_exp_iff.mpr hδ)) (by positivity)).trans
  rw [mul_mul_mul_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [le_mul_of_one_le_left hδ hm])) (by positivity)

def simpleVol (v : Space) (r : ℝ) := (∏ i, |v i|) * r^3 / 9

lemma simple_nonneg (v : Space) (hr : 0 ≤ r) : 0 ≤ simpleVol v r := by
  unfold simpleVol
  positivity

lemma simple_product (v : Space) (r : ℝ) :
    simpleVol v r = (∏ i, (|v i| * r))/9 := by
  simp [simpleVol,prod_mul_distrib]

lemma volume_squeeze (hv : solid v) (hδ : 0 ≤ δ) (hp : p ∈ digits m) :
    simpleVol v δ ≤ vol (slab v δ p) ∧
      vol (slab v δ p) ≤ simpleVol v δ * exp (6*(m*δ)) := by
  rw [slab,cell_eq_box (solid_corner hv _ _),box_volume _ (side_nonneg _ hδ),simple_product]
  constructor
  · exact div_le_div_of_nonneg_right (prod_le_prod₀ (fun i _ => by positivity)
      (fun i _ => (side_bounds v hδ hp i).1)) (by norm_num)
  apply (div_le_div_of_nonneg_right (prod_le_prod₀ (fun i _ => sub_nonneg.mpr
    (side_nonneg (corner v δ p) hδ i)) (fun i _ => (side_bounds v hδ hp i).2))
    (by norm_num : (0:ℝ) ≤ 9)).trans
  rw [prod_mul_distrib (f:=fun i => |v i| * δ),prod_const,card_univ,Fintype.card_fin,
    ← exp_nat_mul]
  push_cast
  rw [show 3*(2*(m*δ)) = 6*((m:ℝ)*δ) by ring]
  exact le_of_eq (by ring)

lemma cell_squeeze (hv : solid v) (hr : 0 ≤ r) :
    simpleVol v r ≤ vol (cell v r) ∧ vol (cell v r) ≤ simpleVol v r * exp (6*r) := by
  have h := volume_squeeze (v:=v) hv hr (p:=0) (m:=1)
    (mem_digits.mpr fun _ => by simp)
  have hc : corner v r 0 = v := by ext; simp [corner]
  simpa only [slab,hc,Nat.cast_one,one_mul] using h

lemma scale_simple (v : Space) (δ : ℝ) (m : ℕ) :
    simpleVol v δ * m^3 = simpleVol v (m*δ) := by
  unfold simpleVol
  ring

lemma volume_compare (hv : solid v) (hδ : 0 ≤ δ) (hp : p ∈ digits m)
    (ht : (m:ℝ)*δ ≤ 1002 * (10:ℝ)^(-30:ℤ)) :
    vol (slab v δ p) * (m:ℝ)^3 ≤ (1+1/10^24) * vol (cell v (m*δ)) ∧
    vol (cell v (m*δ)) ≤ (1+1/10^24) * (vol (slab v δ p) * (m:ℝ)^3) := by
  have h := volume_squeeze hv hδ hp
  have hy := cell_squeeze hv (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hδ)
  have hs := simple_nonneg v hδ
  have he := exp_tiny ht
  rw [← scale_simple] at hy
  constructor
  · apply (mul_le_mul_of_nonneg_right h.2 (by positivity : 0 ≤ (m:ℝ)^3)).trans
    rw [mul_comm (simpleVol v δ),mul_assoc]
    exact mul_le_mul he hy.1 (by positivity) (by positivity)
  apply hy.2.trans
  rw [mul_comm]
  exact mul_le_mul he (mul_le_mul_of_nonneg_right h.1 (by positivity)) (by positivity)
    (by positivity)

end Cubic81.LogGrid

end
end

section

/-! The regular windows used for the two independent factors. -/

noncomputable section
namespace Cubic81.LogGrid
open Semi Finset Real MeasureTheory
open scoped Classical BigOperators ENNReal

variable {v w : Space} {r t : ℝ} {V : Finset Space}

structure Regular (W : Set Space) : Prop where
  bounded : Bornology.IsBounded W
  boundary : volume (frontier W) = 0
  away : ∀ x ∈ closure W, solid x

theorem box_frontier (pos : Fin 3 → Prop) (a b : Space) :
    volume (frontier (Semi.box pos a b)) = 0 := by
  let I := Set.pi Set.univ (fun i => Set.Ioo (a i) (b i))
  have ho : IsOpen I := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hl : I ⊆ Semi.box pos a b := by
    intro x hx
    refine mem_box.mpr fun i => ?_
    have h := hx i (Set.mem_univ i)
    split
    · exact ⟨h.1.le,h.2⟩
    exact ⟨h.1,h.2.le⟩
  have hu := box_sub pos a b
  have hc : closure (Semi.box pos a b) ⊆ Set.Icc a b := closure_minimal hu isClosed_Icc
  have hL := interior_maximal hl ho
  have hi : volume I = volume (Set.Icc a b) := by
    rw [Real.volume_Icc_pi]
    simp [I,volume_pi_pi,Real.volume_Ioo]
  apply measure_mono_null (Set.sdiff_subset_sdiff hc hL)
  rw [measure_sdiff (hl.trans hu) ho.measurableSet.nullMeasurableSet
    (hi.symm ▸ isCompact_Icc.measure_lt_top.ne),hi,tsub_self]

theorem cell_regular (hv : solid v) (r : ℝ) : Regular (cell v r) := by
  refine ⟨cell_bounded hv r,?_,?_⟩
  · rw [cell_eq_box hv]
    exact box_frontier _ _ _
  intro x hx i
  rw [cell_eq_box hv] at hx
  have h := closure_minimal (box_sub _ _ _) isClosed_Icc hx
  by_cases hpos : 0 < v i
  · have h₁ := h.1 i
    simp only [left,hpos,ite_true] at h₁
    exact (hpos.trans_le h₁).ne'
  have h₂ := h.2 i
  simp only [right,hpos,ite_false] at h₂
  exact (h₂.trans_lt (lt_of_le_of_ne (le_of_not_gt hpos) (hv i))).ne

theorem patch_regular (hv : ∀ v ∈ V, solid v) (r : ℝ) : Regular (patch V r) := by
  induction V using Finset.induction_on with
  | empty =>
    simp only [patch,notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty]
    constructor
    · exact Bornology.isBounded_empty
    · simp
    · simp
  | insert v V h ih =>
    have hu := cell_regular (hv v (mem_insert_self _ _)) r
    have hw := ih fun w hw => hv w (mem_insert_of_mem hw)
    have he : patch (insert v V) r = cell v r ∪ patch V r := by
      simp [patch]
    rw [he]
    refine ⟨hu.bounded.union hw.bounded,
      measure_mono_null (frontier_union_subset _ _) (measure_union_null
        (measure_mono_null Set.inter_subset_left hu.boundary)
        (measure_mono_null Set.inter_subset_right hw.boundary)),?_⟩
    rw [closure_union]
    exact fun x hx => hx.elim (hu.away x) (hw.away x)

lemma cube_cell (r : ℝ) : cube (exp r - 1) = cell 1 r := by
  rw [cell_eq_box solid_one]
  ext x
  simp [mem_cube,mem_box,left,right]

structure Layout (t r : ℝ) (V : Finset Space) : Prop where
  small : tiny r
  solid : ∀ v ∈ V, LogGrid.solid v
  separate : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u (1002*r)) (cell v (1002*r))
  inside : patch V (1002*r) ⊆ body t
  large : 7.9 ≤ vol (patch V (1000*r))

theorem Layout.window (h : Layout t r V) :
    GoodWindow t (exp r - 1) (patch V (1000*r)) := by
  have hr := h.small.1
  have hw := patch_regular h.solid (1000*r)
  refine ⟨sub_pos.mpr (one_lt_exp_iff.mpr hr),?_,hw.bounded,hw.boundary,hw.away,
    lt_of_lt_of_le (by norm_num) h.large,?_⟩
  · have hx := h.small.2
    have ht := exp_tiny (show r ≤ 1002 * (10:ℝ)^(-30:ℤ) by linarith only [hr,hx])
    linarith only [ht,exp_le_exp.mpr (show r ≤ 6*r by linarith only [hr])]
  intro x hx y hy
  obtain ⟨v,hv,hy⟩ := mem_patch.mp hy
  rw [cube_cell] at hx
  have hm := cell_mul hx hy
  rw [one_mul] at hm
  exact h.inside (mem_patch.mpr ⟨v,hv,cell_mono v (by linarith only [hr]) hm⟩)

end Cubic81.LogGrid

end
end
