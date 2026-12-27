import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.SupplyLaw

section

/-! Rectangular cells in each of the eight real orthants. -/

noncomputable section
namespace Cubic81.LogGrid
open Semi Finset Real
open scoped Classical BigOperators

def solid (v : Space) : Prop := ∀ i, v i ≠ 0

def cell (v : Space) (r : ℝ) : Set Space :=
  {y | ∀ i, ∃ s ∈ Set.Ico (0:ℝ) r, y i = v i * exp s}

def patch (V : Finset Space) (r : ℝ) : Set Space := ⋃ v ∈ V, cell v r

def left (v : Space) (r : ℝ) : Space :=
  fun i => if 0 < v i then v i else v i * exp r

def right (v : Space) (r : ℝ) : Space :=
  fun i => if 0 < v i then v i * exp r else v i

variable {v w : Space} {r t : ℝ} {V : Finset Space}

theorem cell_mono (v : Space) (h : r ≤ t) : cell v r ⊆ cell v t := by
  intro y hy i
  obtain ⟨s,hs,he⟩ := hy i
  exact ⟨s,⟨hs.1,hs.2.trans_le h⟩,he⟩

theorem mem_patch : w ∈ patch V r ↔ ∃ v ∈ V, w ∈ cell v r := by simp [patch]

theorem solid_mul (hv : solid v) (hw : solid w) : solid (v * w) :=
  fun i => mul_ne_zero (hv i) (hw i)

theorem cell_mul {x y : Space} (hx : x ∈ cell v r) (hy : y ∈ cell w t) :
    x*y ∈ cell (v*w) (r+t) := by
  intro i
  obtain ⟨s,hs,he⟩ := hx i
  obtain ⟨a,ha,hu⟩ := hy i
  refine ⟨s+a,⟨add_nonneg hs.1 ha.1,add_lt_add hs.2 ha.2⟩,?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,he,hu,exp_add]
  ring

end Cubic81.LogGrid

end
end

section

/-! Exact volume and support formulae for logarithmic cells. -/

noncomputable section
namespace Cubic81.LogGrid
open Semi Finset Real MeasureTheory
open scoped Classical BigOperators ENNReal

variable {v w : Space} {r t : ℝ} {V : Finset Space}

lemma positive_cell {x y : ℝ} (hx : 0 < x) :
    (∃ u ∈ Set.Ico (0:ℝ) r, y = x * exp u) ↔ x ≤ y ∧ y < x * exp r := by
  constructor
  · rintro ⟨u,⟨hu,hr⟩,rfl⟩
    exact ⟨le_mul_of_one_le_right hx.le (one_le_exp_iff.mpr hu),
      mul_lt_mul_of_pos_left (exp_lt_exp.mpr hr) hx⟩
  rintro ⟨hl,hr⟩
  have h : 0 < y / x := div_pos (hx.trans_le hl) hx
  refine ⟨log (y/x),⟨log_nonneg ((one_le_div hx).mpr hl),?_⟩,?_⟩
  · rw [log_lt_iff_lt_exp h,div_lt_iff₀ hx,mul_comm]
    exact hr
  rw [exp_log h,mul_div_cancel₀ _ hx.ne']

theorem cell_eq_box (hv : solid v) (r : ℝ) :
    cell v r = box (fun i => 0 < v i) (left v r) (right v r) := by
  ext y
  rw [mem_box]
  apply forall_congr'
  intro i
  dsimp only [left,right]
  split
  · rename_i h
    exact positive_cell h
  rename_i h
  have hn : v i < 0 := lt_of_le_of_ne (le_of_not_gt h) (hv i)
  have he := positive_cell (r:=r) (y := -y i) (neg_pos.mpr hn)
  rw [neg_le_neg_iff,neg_mul,neg_lt_neg_iff,and_comm (a := y i ≤ v i)] at he
  simpa [neg_mul] using he

theorem side_eq (v : Space) (r : ℝ) (i : Fin 3) :
    right v r i - left v r i = |v i| * (exp r - 1) := by
  dsimp only [right,left]
  split
  · rename_i h
    rw [abs_of_pos h]; ring
  rename_i h
  rw [abs_of_nonpos (le_of_not_gt h)]
  ring

theorem side_nonneg (v : Space) (hr : 0 ≤ r) (i : Fin 3) :
    left v r i ≤ right v r i := by
  rw [← sub_nonneg,side_eq]
  exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (one_le_exp_iff.mpr hr))

theorem cell_bounded (hv : solid v) (r : ℝ) : Bornology.IsBounded (cell v r) :=
  (cell_eq_box hv r).symm ▸ box_bounded _ _ _

theorem cell_measurable (hv : solid v) (r : ℝ) : MeasurableSet (cell v r) := by
  rw [cell_eq_box hv,Semi.box]
  apply MeasurableSet.pi Set.countable_univ
  intro i _
  split
  · exact measurableSet_Ico
  exact measurableSet_Ioc

theorem box_volume (b : Fin 3 → Prop) {x y : Space} (h : ∀ i, x i ≤ y i) :
    vol (box b x y) = (∏ i, (y i - x i))/9 := by
  rw [vol,measureReal_def,Semi.box,volume_pi_pi,ENNReal.toReal_prod]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  split <;> simp [Real.volume_Ico,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (h i))]

theorem cell_volume (hv : solid v) (hr : 0 ≤ r) :
    vol (cell v r) = (∏ i, |v i|) * (exp r-1)^3 / 9 := by
  rw [cell_eq_box hv,box_volume _ (side_nonneg v hr)]
  simp only [side_eq,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem cell_vol_pos (hv : solid v) (hr : 0 < r) : 0 < vol (cell v r) := by
  rw [cell_volume hv hr.le]
  have hn : 0 < exp r - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hr)
  have ht : 0 < ∏ i, |v i| := prod_pos fun i _ => abs_pos.mpr (hv i)
  positivity

theorem patch_volume (hv : ∀ v ∈ V, solid v)
    (hd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u r) (cell v r)) :
    vol (patch V r) = ∑ v ∈ V, vol (cell v r) := by
  unfold vol patch
  rw [measureReal_biUnion_finset (f:=fun v => cell v r)
    (fun u hu v hv' h => hd u hu v hv' h)
    (fun u hu => cell_measurable (hv u hu) r)
    (fun u hu => (cell_bounded (hv u hu) r).measure_lt_top.ne),sum_div]

end Cubic81.LogGrid

end
end

section

/-! A finite logarithmic grid filling most of the real embedding window. -/

open Finset Real Set MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology
noncomputable section
namespace Cubic81.LogGrid
open Semi

private abbrev GridIndex := Fin 3 → Bool × ℤ

private def sign (b : Bool) : ℝ := if b then 1 else -1

private def corner (r : ℝ) (k : GridIndex) : Space :=
  fun i => sign (k i).1 * exp (r * (k i).2)

private def cellIndex (r : ℝ) (y : Space) : GridIndex :=
  fun i => (decide (0 < y i), ⌊log |y i| / r⌋)

private lemma corner_solid (r : ℝ) (k : GridIndex) : solid (corner r k) := by
  intro i
  apply mul_ne_zero _ (exp_pos _).ne'
  cases (k i).1 <;> simp [sign]

private lemma cell_at_index {r : ℝ} {y : Space} (hr : 0 < r) (hy : solid y) :
    y ∈ cell (corner r (cellIndex r y)) r := by
  intro i
  let L := log |y i|
  let j : ℤ := ⌊L/r⌋
  have hlow : (j:ℝ) * r ≤ L := (le_div_iff₀ hr).mp (Int.floor_le _)
  have hhigh : L < ((j:ℝ)+1) * r := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)
  refine ⟨L-r*j,⟨by linarith, by linarith⟩,?_⟩
  change y i = sign (decide (0 < y i)) * exp (r*j) * exp (L-r*j)
  rw [mul_assoc, ← exp_add, show r*(j:ℝ)+(L-r*j) = L by ring, exp_log (abs_pos.mpr (hy i))]
  by_cases hp : 0 < y i
  · simp [sign,hp,abs_of_pos hp]
  · simp [sign,hp,abs_of_nonpos (le_of_not_gt hp)]

private lemma index_of_cell {r : ℝ} {y : Space} {k : GridIndex} (hr : 0 < r)
    (hy : y ∈ cell (corner r k) r) : cellIndex r y = k := by
  funext i
  obtain ⟨s, hs, h⟩ := hy i
  have he : y i = sign (k i).1 * exp (r * (k i).2 + s) := by
    rw [h,corner,exp_add,mul_assoc]
  have habs : |y i| = exp (r * (k i).2 + s) := by
    rw [he, abs_mul, abs_of_pos (exp_pos _)]
    cases (k i).1 <;> simp [sign]
  apply Prod.ext
  · change decide (0 < y i) = (k i).1
    rw [he]
    cases (k i).1 <;> simp [sign, (exp_pos _).le, exp_pos]
  · change ⌊log |y i| / r⌋ = (k i).2
    rw [habs, log_exp, Int.floor_eq_iff]
    exact ⟨(le_div_iff₀ hr).mpr (by linarith [hs.1]),
      (div_lt_iff₀ hr).mpr (by linarith [hs.2])⟩

private lemma corners_disjoint {r : ℝ} (hr : 0 < r) {k l : GridIndex} (h : k ≠ l) :
    Disjoint (cell (corner r k) r) (cell (corner r l) r) := by
  apply Set.disjoint_left.mpr
  intro y hy hz
  exact h ((index_of_cell hr hy).symm.trans (index_of_cell hr hz))

private lemma coord_zero_volume (i : Fin 3) :
    volume {y : Space | y i = 0} = 0 := by
  let s (j : Fin 3) : Set ℝ := if j = i then {0} else Set.univ
  have he : {y : Space | y i = 0} = Set.pi Set.univ s := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hy j
      by_cases h : j = i
      · simp [s,h,hy]
      · simp [s,h]
    · intro hy
      simpa [s] using hy i
  rw [he, volume_pi_pi]
  apply prod_eq_zero (mem_univ i)
  simp [s]

private lemma null_nonsolid : volume {y : Space | ¬solid y} = 0 := by
  have h : {y : Space | ¬solid y} = ⋃ i : Fin 3, {y : Space | y i = 0} := by
    ext y
    simp [solid]
  rw [h, measure_iUnion_null_iff]
  exact coord_zero_volume

private lemma dist_in_cell {v x y : Space} {r B : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ cell v r) (hy : y ∈ cell v r) (hB : 0 ≤ B) (hxy : ‖y‖ ≤ B) :
    dist x y ≤ B * (exp r - 1) := by
  have h₀ := sub_nonneg.mpr (one_le_exp_iff.mpr hr)
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (mul_nonneg hB h₀)]
  intro i
  obtain ⟨a, ha, hxa⟩ := hx i
  obtain ⟨b, hb, hyb⟩ := hy i
  have hv : |v i| ≤ B := by
    calc
      |v i| ≤ |v i| * exp b := le_mul_of_one_le_right (abs_nonneg _) (one_le_exp_iff.mpr hb.1)
      _ = |y i| := by rw [hyb,abs_mul,abs_of_pos (exp_pos _)]
      _ ≤ ‖y‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm y i
      _ ≤ B := hxy
  have hdiff : |exp a - exp b| ≤ exp r - 1 := by
    rw [abs_le]
    have hₐ := one_le_exp_iff.mpr ha.1
    have hᵦ := one_le_exp_iff.mpr hb.1
    have hra := exp_le_exp.mpr ha.2.le
    have hrb := exp_le_exp.mpr hb.2.le
    constructor <;> linarith
  rw [Real.norm_eq_abs, Pi.sub_apply, hxa, hyb, ← mul_sub, abs_mul]
  exact mul_le_mul hv hdiff (abs_nonneg _) hB

private lemma volume_narrow {r : ℝ} (hr : 0 < r) (hsmall : r ≤ 0.00000001)
    {V : Finset Space} (hv : ∀ v ∈ V, solid v)
    (hd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u (1002*r)) (cell v (1002*r))) :
    (0.997:ℝ)^3 * vol (patch V (1002*r)) ≤ vol (patch V (1000*r)) := by
  have hwide := show 0 ≤ 1002*r by positivity
  have hnarrow := show 0 ≤ 1000*r by positivity
  have hh : 1002*r < 1 := by linarith
  have hexp := Real.exp_bound_div_one_sub_of_interval hwide hh
  have hl : (0.997:ℝ) * (exp (1002*r)-1) ≤ exp (1000*r)-1 := by
    have hquot : exp (1002*r)-1 ≤ (1002*r)/(1-1002*r) := by
      apply (le_div_iff₀ (sub_pos.mpr hh)).mpr
      have h := (le_div_iff₀ (sub_pos.mpr hh)).mp hexp
      linarith
    have hs : (0.997:ℝ) * (1002*r)/(1-1002*r) ≤ 1000*r := by
      apply (div_le_iff₀ (sub_pos.mpr hh)).mpr
      have hb : (0.997:ℝ)*1002 ≤ 1000*(1-1002*r) := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hb hr.le]
    have he : 1000*r ≤ exp (1000*r)-1 := by linarith [add_one_le_exp (1000*r)]
    exact (mul_le_mul_of_nonneg_left hquot (by norm_num)).trans
      ((by rw [← mul_div_assoc]; exact hs : (0.997:ℝ) * ((1002*r)/(1-1002*r)) ≤ 1000*r).trans he)
  have hd' (u : Space) (hu : u ∈ V) (v : Space) (hv' : v ∈ V) (hne : u ≠ v) :
      Disjoint (cell u (1000*r)) (cell v (1000*r)) :=
    (hd u hu v hv' hne).mono (cell_mono u (by linarith)) (cell_mono v (by linarith))
  rw [patch_volume hv hd, patch_volume hv hd', mul_sum]
  refine sum_le_sum fun v hv' => ?_
  rw [cell_volume (hv v hv') hwide,cell_volume (hv v hv') hnarrow]
  have hp := pow_le_pow_left₀
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.997) (sub_nonneg.mpr (one_le_exp_iff.mpr hwide))) hl 3
  rw [mul_pow] at hp
  simpa only [mul_div_assoc, mul_left_comm]
    using div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (prod_nonneg fun i _ => abs_nonneg (v i))) (by norm_num : (0:ℝ) ≤ 9)

set_option maxHeartbeats 500000 in
theorem exists_patch {t cap : ℝ} (ht : t^3 = 3*t+1) (hcap : 0 < cap) :
    ∃ r : ℝ, ∃ V : Finset Space, 0 < r ∧ r ≤ cap ∧ (∀ v ∈ V, solid v) ∧
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u (1002*r)) (cell v (1002*r))) ∧
      patch V (1002*r) ⊆ body t ∧ 7.9 ≤ vol (patch V (1000*r)) := by
  let a : Space := fun _ => 0.9999
  let B := realMap t '' Set.Icc (-a) a
  let U := equiv ht '' Metric.ball (0:Space) 1
  let A := B \ {y : Space | ¬solid y}
  have hcompact : IsCompact B := isCompact_Icc.image (equiv ht).continuous
  have hU : IsOpen U := (equiv ht).toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hBU : B ⊆ U := by
    rintro y ⟨x, hx, rfl⟩
    refine ⟨x, ?_, equiv_apply ht x⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)]
    intro i
    rw [Real.norm_eq_abs, abs_lt]
    have hxl := hx.1 i
    have hxu := hx.2 i
    change -(0.9999:ℝ) ≤ x i at hxl
    change x i ≤ (0.9999:ℝ) at hxu
    exact ⟨by linarith,by linarith⟩
  have hUbody : U ⊆ body t := by
    rintro y ⟨x, hx, rfl⟩
    refine ⟨x, ⟨fun i => ?_, fun i => ?_⟩, (equiv_apply ht x).symm⟩
    all_goals
      have hi := (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)).mp
        (by simpa [Metric.mem_ball] using hx : ‖x‖ < 1) i
      rw [Real.norm_eq_abs, abs_lt] at hi
      first | exact hi.1.le | exact hi.2.le
  have hmass : ENNReal.ofReal (9*7.99) < volume A := by
    have he : vol B = (2*0.9999:ℝ)^3 := by
      rw [vol_image ht,Semi.volume_real_Icc]
      norm_num [a,sup_eq_left]
    have hB₀ : volume B ≠ ∞ := hcompact.measure_lt_top.ne
    rw [measure_sdiff_null null_nonsolid]
    have hreal : (9*7.99:ℝ) < (volume B).toReal := by
      change (9*7.99:ℝ) < volume.real B
      have hh : volume.real B / 9 = (2*0.9999:ℝ)^3 := he
      norm_num at hh ⊢
      linarith
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal |>.trans_eq
      (ENNReal.ofReal_toReal hB₀)
  obtain ⟨δ, hδ, hinside⟩ := hcompact.exists_thickening_subset_open hU hBU
  obtain ⟨L,hL⟩ := isBounded_iff_forall_norm_le.mp hcompact.isBounded
  let C := max L 1
  have hC : 0 ≤ C := (zero_le_one : (0:ℝ) ≤ 1).trans (le_max_right _ _)
  have hcont : Continuous (fun r : ℝ => C * (exp (1002*r)-1)) := by fun_prop
  have hlim : Tendsto (fun r : ℝ => C * (exp (1002*r)-1)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero,exp_zero,sub_self] using (hcont.continuousAt (x := (0:ℝ))).tendsto
  obtain ⟨ε,hε,htiny⟩ := Metric.eventually_nhds_iff_ball.mp (hlim.eventually (gt_mem_nhds hδ))
  let r := min cap (min ε 0.00000001) / 2
  have hr : 0 < r := div_pos (lt_min hcap (lt_min hε (by norm_num))) (by norm_num)
  have hr' : r ≤ cap := (half_le_self (le_of_lt (lt_min hcap (lt_min hε (by norm_num))))).trans (min_le_left _ _)
  have hrε : r < ε := (half_lt_self (lt_min hcap (lt_min hε (by norm_num)))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hrsmall : r ≤ 0.00000001 := (half_le_self (le_of_lt (lt_min hcap (lt_min hε (by norm_num))))).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  let q := 1002*r
  have hq : 0 < q := by dsimp [q]; positivity
  have hdist : C * (exp q-1) < δ :=
    htiny r (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hr] using hrε)
  let J := {k : GridIndex // (cell (corner q k) q ∩ A).Nonempty}
  let cells (F : Finset J) := patch (F.image (fun j => corner q j.val)) q
  have hmono : Monotone cells := by
    intro F G hFG y hy
    obtain ⟨v,hv,hy'⟩ := mem_patch.mp hy
    exact mem_patch.mpr ⟨v,image_subset_image hFG hv,hy'⟩
  have hfull : A ⊆ ⋃ F : Finset J, cells F := by
    intro y hy
    have hs : solid y := by
      by_contra h
      exact hy.2 h
    let j : J := ⟨cellIndex q y, ⟨y, cell_at_index hq hs, hy⟩⟩
    refine mem_iUnion.mpr ⟨{j}, mem_patch.mpr ⟨corner q j.val, ?_, cell_at_index hq hs⟩⟩
    exact mem_image.mpr ⟨j, mem_singleton_self _, rfl⟩
  have hbig : ENNReal.ofReal (9*7.99) < ⨆ F : Finset J, volume (cells F) := by
    rw [← hmono.measure_iUnion]
    exact hmass.trans_le (measure_mono hfull)
  obtain ⟨F,hF⟩ : ∃ F : Finset J, ENNReal.ofReal (9*7.99) < volume (cells F) := by
    by_contra! h
    exact hbig.not_ge (iSup_le h)
  let V := F.image (fun j => corner q j.val)
  have hv : ∀ v ∈ V, solid v := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact corner_solid q j.val
  have hd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u q) (cell v q) := by
    intro u hu v hv' hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv'
    exact corners_disjoint hq (fun h => hne (congrArg (corner q) h))
  have hsub : patch V q ⊆ body t := by
    intro y hy
    obtain ⟨v,hv',hy'⟩ := mem_patch.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv'
    obtain ⟨z,hz,hza⟩ := j.property
    refine hUbody (hinside (Metric.mem_thickening_iff.mpr ⟨z,hza.1,?_⟩))
    exact (dist_in_cell hq.le hy' hz hC ((hL z hza.1).trans (le_max_left _ _))).trans_lt hdist
  have hfin : volume (patch V q) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (measure_mono hsub)
    exact (isCompact_Icc.image (equiv ht).continuous).measure_lt_top.ne
  have hvol : 7.99 ≤ vol (patch V q) := by
    change ENNReal.ofReal (9*7.99) < volume (patch V q) at hF
    have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).mpr hF
    rw [ENNReal.toReal_ofReal (by norm_num)] at hh
    change (9*7.99:ℝ) < volume.real (patch V q) at hh
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 9)).mpr (by linarith)
  have hn := volume_narrow hr hrsmall hv hd
  refine ⟨r,V,hr,hr',hv,hd,hsub,?_⟩
  have hn' := mul_le_mul_of_nonneg_left hvol (by norm_num : (0:ℝ) ≤ 0.997^3)
  norm_num at hn'
  linarith only [hn,hn']

end Cubic81.LogGrid

end
end
