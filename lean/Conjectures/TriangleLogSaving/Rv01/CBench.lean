import Conjectures.TriangleLogSaving.Rv01.CArc

section PartFund
noncomputable section
namespace TriangleRv01.Rising
open Osc MeasureTheory Filter
variable {K : ℕ} {S : Spec K} {b : Base} {j k l : ℝ}

structure Reserve (g : Grid K) (b : Base) : Prop where
  rate : g.fieldRate ≤ b.w 1
  count : countRate g ≤ b.w 1
  khin : kh 32 ≤ b.w 1
  large : b.w 10000000 ≤ K

structure Bench (S : Spec K) (b : Base) (j : ℝ) : Prop where
  cell : Cell S j
  site : ∀ z ∈ tile j 4, Site K S.c z
  armed : Armed S b
  fund : Fund b
  reserve : Reserve S.g b

lemma Bench.ae (h : Bench S b j) :
    ∀ᵐ p ∂rays j (horizon b), Point S b p ∧ p.1 ∈ tile j 4 := by
  filter_upwards [rays_ae j (horizon b)] with p hp
  exact ⟨⟨h.armed,h.reserve.rate,h.site _ hp.1,hp.2⟩,hp.1⟩
end TriangleRv01.Rising
end
end PartFund

section PartStill
noncomputable section
namespace TriangleRv01.Rising
open Osc Complex Finset MeasureTheory
variable {K r : ℕ} {S : Spec K} {b : Base} {z : ℂ} {j : ℝ}

lemma Bench.still (h : Bench S b j) (ha : S.amp j ≤ b.w (-2279999))
    (hz : z ∈ tile j 4) (hr : 0 < r) (hu : r < S.g.stop ∨ r ∈ S.g.right) :
    ‖S.raw (Many.silent z) r‖ ≤ b.w (-2279997) := by
  have hs := h.site z hz
  have hh := S.aligned (p := Many.silent z) hs (tile_center (S:=S) (p:=Many.silent z) hs hz)
  have hf := Many.silent_tame h.armed.toRich hz hs.thin
  have hc : loadRow (Many.silent z) ≤ b.w 1100000000000 := by
    simp only [loadRow,Many.silent_arrow,norm_zero,mul_zero,add_zero];exact b.ge (by decide)
  let s : Scale := ⟨b,1,le_rfl⟩
  have he := h.armed.toReady.err (s := s) hc (by decide : (0:ℤ) ≤ 1)
  simp only [Scale.w,s,one_pow,mul_one] at he
  rcases hu with hl|hu
  · exact (hh.bottom hf hr hl).trans
      (b.add_le he (b.mul_le ha le_rfl (b.nn _) (k := -2279998) le_rfl) (by decide) (by decide))
  have ht := hh.top hf hu
  rw [Many.silent_zero,smul_zero,sub_zero] at ht
  exact ht.trans (he.trans (b.le (by decide)))

def Spec.changes (S : Spec K) (z : ℂ) :=
  responseRow S.g S.wing z true
lemma changes_le {A : ℝ} (_hr : 0 < r) (hh : ‖S.raw (Many.silent z) r‖ ≤ A) (t : ℝ) :
    ‖S.changes z r t‖ ≤ S.g.stake A r := by
  simp only [Spec.raw,leg,Prod.norm_def,max_le_iff,norm_conj] at hh
  apply (oscillate_le ..).trans
  rw [norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (S.g.rise_nn _),← mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add hh.2.1.1 hh.2.1.2)
    (S.g.rise_nn _)).trans_eq (by unfold Grid.stake;ring)
end TriangleRv01.Rising
end
end PartStill

section PartQuiet
noncomputable section
namespace TriangleRv01.Rising
open scoped Classical
open Osc Complex Finset MeasureTheory
open PrimeRows (X)
variable {K r : ℕ} {S : Spec K} {b : Base} {z : ℂ} {j : ℝ}

lemma Bench.silent_var (h : Bench S b j) :
    (∑ r ∈ Many.axes S.g.Q K, S.g.stake (b.w (-2279997)) r ^ 2) ≤ b.w (-1079995) ^ 2 := by
  have hh := S.g.total_cost.trans (b.mul_le b.w2 h.armed.log.le S.g.logpos.le (k := 2400001) le_rfl)
  have ht := b.mul_le b.w2 le_rfl (b.nn (-2279997)) (k := -2279996) le_rfl
  rw [S.g.stake_sq,b.pow]
  exact b.mul_le ((pow_le_pow_left₀ (mul_nonneg zero_le_two (b.nn _)) ht 2).trans_eq
    (b.pow _ _)) hh (sum_nonneg fun _ _ => sq_nonneg _) (by decide)

lemma Bench.silent_mom (h : Bench S b j) (ha : S.amp j ≤ b.w (-2279999))
    (hz : z ∈ tile j 4) :
    Mom (law K) 32 (total (Many.axes S.g.Q K) (S.changes z)) (b.w (-1079994)) := by
  have he : Set.InjOn (ix K) (Many.axes S.g.Q K:Set ℕ) := ix_inj.mono (by exact Many.axes_odd S.g.lo)
  have hs : ∀ r ∈ Many.axes S.g.Q K, ∀ t, ‖S.changes z r t‖ ≤ S.g.stake (b.w (-2279997)) r := by
    intro r hr
    have hp := (Many.axes_mem.mp hr).1.le
    exact changes_le hp (h.still ha hz hp
      (or_iff_not_imp_left.mpr fun hn => (S.g.right_iff _).mpr ⟨hr,le_of_not_gt hn⟩))

  have ht := Many.generic_khin (f := S.changes z) (b := b) (i := -1079995)
    (A := S.g.stake (b.w (-2279997))) he (fun _ _ => oscillate_cont _ _)
    (fun _ _ => oscillate_neg _ _) hs h.silent_var
  exact ht.weak (b.mul_le h.reserve.khin le_rfl (b.nn (-1079995)) (k := -1079994) (by decide))

lemma Bench.quiet (h : Bench S b j) (ha : S.amp j ≤ b.w (-2279999))
    (hz : z ∈ tile j 4) :
    Mom (law K) 32 (fun x => deriv (S.bright x) z) (b.w (-1079992)) := by
  let w := chart (Real.log K) S.c z
  have hn := S.g.stop_gt
  have hh := changes_le (by decide : 0 < 1) (h.still ha hz (by decide) (.inl hn)) 0
  rw [Grid.stake,S.g.rise_one,mul_one] at hh
  have he := b.lift_add (h.armed.rem w (h.cell.close _ hz) true)
    (hh.trans (b.mul_le b.w2 le_rfl (b.nn _) (k := -2279996) le_rfl))
    (k := -2279995) (by decide) le_rfl
  have hm := ((Mom.const (by decide : 1 ≤ 32) he).add (h.silent_mom ha hz)).weak
    (b.add (k := -1079993) (by decide) le_rfl)
  have hx := hm.const_mul (S.g.gain:ℂ)
  rw [norm_real,Real.norm_eq_abs,abs_of_pos S.g.gain_pos] at hx
  have hy := hx.weak (b.mul_le h.armed.period le_rfl (b.nn _) (k := -1079992) le_rfl)
  refine hy.eq_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Spec.scale_der]
  exact congrArg ((S.g.gain:ℂ) * ·) (S.split (h.site _ hz) true x).symm
end TriangleRv01.Rising
end
end PartQuiet

section PartBoundLoop
noncomputable section
namespace TriangleRv01.Rising
open Osc MeasureTheory Complex Metric
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j : ℝ} {z : ℂ}

def Spec.loopCost (S : Spec K) (j : ℝ) (x : X K) := Many.edgeCost j (deriv (S.bright x))
lemma Bench.loop_mom (h : Bench S b j) (ha : S.amp j ≤ b.w (-2279999)) :
    Mom (law K) 32 (S.loopCost j) (b.w (-1079991)) := by
  let F (x : X K) (t : ℝ) := ‖deriv (S.bright x) (Many.loop j t)‖
  have hc : Continuous (Function.uncurry F) := by
    have hu := h.cell.pack.derivs.comp_continuous
      (f := fun p : X K × ℝ => (p.1,Many.loop j p.2))
      (continuous_fst.prodMk ((Many.loop_ct j).comp continuous_snd)) (fun p => ⟨Set.mem_univ _,Many.loop_in _ _⟩)
    exact hu.norm
  have he := (Mom.integral (F := F) (μ := law K) (ν := Many.loopLaw) (by decide : 1 ≤ 32)
    (b.nn (-1079992)) hc.aestronglyMeasurable (Filter.Eventually.of_forall
      fun t => (h.quiet ha (Many.loop_in j t)).to_norm))
  exact he.weak (b.mul_le le_rfl
    (Many.loop_vol.trans (h.fund.num (by norm_num))) measureReal_nonneg le_rfl)
end TriangleRv01.Rising
end
end PartBoundLoop

section PartRare
noncomputable section
namespace TriangleRv01.Rising
open Osc Complex Finset MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j : ℝ}

lemma Bench.rare (h : Bench S b j) (z : ℂ) :
    Mom (law K) 2 (fun x => Many.nearZero (b.w (-1030000)) (S.bright x z).re) (b.w (-510000)) := by
  let d := b.w (-1030000)
  obtain ⟨p,hp⟩ := S.patches z
  have hcost : (p.ids.card:ℝ)⁻¹ ≤ b.w (-2000000) := by
    rw [← b.inv]
    apply (inv_le_inv₀ (Nat.cast_pos.mpr (card_pos.mpr p.ne)) (b.p _)).mpr
    apply le_of_mul_le_mul_left _ (b.p 2)
    rw [b.prod]
    have hn := (pow_le_pow_left₀ S.g.gain_pos.le h.armed.period 2).trans_eq (b.pow _ _)
    exact ((b.le (by decide)).trans h.reserve.large).trans
      (hp.trans (mul_le_mul_of_nonneg_right hn (by positivity)))
  have hm : Continuous (fun x => Many.nearZero d (S.bright x z).re) := (Many.nearZero_cont d).comp p.f
  apply Mom.from_mono (by decide) (b.nn _) hm.aestronglyMeasurable (cube_int (hm.pow 2))
  · exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs,sq_abs];exact le_rfl
  rw [b.pow]
  exact (Many.probability p (b.p _)).trans (b.add_le
    (b.mul_le (h.fund.num (by norm_num)) le_rfl (b.nn _) (k := -1029999) le_rfl)
    hcost (by decide) (by decide))
end TriangleRv01.Rising
end
end PartRare
