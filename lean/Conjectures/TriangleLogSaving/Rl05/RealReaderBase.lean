import Conjectures.TriangleLogSaving.Rl05.Core

noncomputable section
namespace Twist.RL

open Osc Many MeasureTheory Finset Filter Topology
open PrimeRows (X)
open scoped Classical ComplexConjugate

variable {K : ℕ} {S : Many.Spec K} {b : Base} {T l w : ℝ} {j k : ℤ}
variable {F : X K → ℂ → ℂ} {f : ℂ → ℂ} {A : ℝ}

def onlyReal (f : ℂ → ℂ) (z : ℂ) := if z.im = 0 then f z else 0

lemma onlyReal_dom (f : ℂ → ℂ) (z : ℂ) : ‖onlyReal f z‖ ≤ ‖f z‖ := by
  unfold onlyReal
  split <;> simp

lemma onlyReal_limit (a c : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    Tendsto (fun n : ℕ => screen a c (fun y => f y * taper ((n:ℝ)+1) y) z) atTop
      (𝓝 (onlyReal (screen a c f) z)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases hz : z.im = 0
  · exact Eventually.of_forall fun n => by simp [onlyReal,hz,taper,cut,screen]
  obtain ⟨m,hm⟩ := exists_nat_gt (2 / |z.im|)
  filter_upwards [eventually_ge_atTop m] with n hn
  have ht : 2 ≤ |((n:ℝ)+1)*z.im| := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),← div_le_iff₀ (abs_pos.mpr hz)]
    exact hm.le.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
  simp [onlyReal,hz,taper,cut_off ht,screen]

lemma real_meas (hp : Pack (tile j 4) F) (ht : Table (tile j 4) F)
    (hm : Mild f A) (hs : tsupport f ⊆ interior (tile j 4)) (a c : ℝ) :
    AEStronglyMeasurable (tally (tile j 4) F (onlyReal (screen a c f))) (law K) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n : ℕ => tally (tile j 4) F
      (screen a c (fun y => f y * taper ((n:ℝ)+1) y))) ?_ ?_
  · intro n
    exact hp.screen_meas ht (hm.mul (taper_mild (by simp)))
      (tsupport_mul_subset_left.trans hs) a c
  exact Eventually.of_forall (ht.limit (fun z _ => onlyReal_limit a c f z))

lemma real_mom (h : Venue F T l A) (hj : j ∈ indices T)
    (hw : Weigh j w f) (hm : Mild f (smoothBudget w)) (a c : ℝ) :
    Mom (law K) 4 (tally (tile j 4) F (onlyReal (screen a c f))) A := by
  have he := real_meas (h.pack _ hj) (h.table _ hj) hm hw.test.sub a c
  obtain ⟨C,hc,hcnt⟩ := h.count _ hj
  have hd := (h.table _ hj).dominated (by positivity : (0:ℝ) ≤ 10^12)
    (fun z _ => (onlyReal_dom (screen a c f) z).trans ((screen_dom a c f z).trans (hw.dom z)))
  exact (hcnt.to_norm.scale_major (by positivity) he (Eventually.of_forall hd)).weak hc

lemma screen_zero (f : ℂ → ℂ) : screen 0 0 f = f := by
  funext z
  simp [screen]

lemma wave_mom (h : Many.Hall S b T l) (hk : k ∈ indices T) (hw : 2 ≤ w) :
    Mom (law K) 4 (waveAt S T w k) (b.w 3) := by
  have hh := real_mom h.venue hk (weigh_piece _ h.large hw)
    (piece_mild _ h.large (by linarith)) 0 0
  rw [screen_zero] at hh
  exact hh

lemma diag_mom (h : Many.Hall S b T l) (hk : k ∈ indices T) (hw : 2 ≤ w) :
    Mom (law K) 4 (diagAt S T w k) (b.w 3) := by
  have hh := real_mom h.venue hk (Osc.weigh_diag _ h.large hw)
    (diag_mild _ h.large (by linarith)) 0 0
  rw [screen_zero] at hh
  exact hh

lemma wave_wall (h : Many.Hall S b T l) (hk : k ∈ indices T) (hw : 2 ≤ w) (x : X K) :
    ‖waveAt S T w k x‖ ≤ 10^12 * wall S k x :=
  (h.bench hk).cell.table.dominated (by positivity)
    (fun z _ => (onlyReal_dom _ z).trans ((weigh_piece k h.large hw).dom z)) x

lemma diag_wall (h : Many.Hall S b T l) (hk : k ∈ indices T) (hw : 2 ≤ w) (x : X K) :
    ‖diagAt S T w k x‖ ≤ 10^12 * wall S k x :=
  (h.bench hk).cell.table.dominated (by positivity)
    (fun z _ => (onlyReal_dom _ z).trans ((Osc.weigh_diag k h.large hw).dom z)) x

lemma real_gather (h : Venue F T l A) {g : ℝ → ℂ → ℂ} (hw : ∀ j, Weigh j l (g j))
    (ho : ∀ z ∉ slab T l, f z = 0)
    (he : ∀ j z, g j z = (bell (z.re-j):ℂ) * f z) (a c : ℝ) (x : X K) :
    tally (slab T l) F (onlyReal (screen a c f)) x =
      ∑ i ∈ indices T, tally (tile i 4) F (onlyReal (screen a c (g i))) x := by
  have hh (i : ℤ) (hi : i ∈ indices T) :
      tally (tile i 4) F (onlyReal (screen a c (g i))) x =
        trace (F x) (onlyReal (screen a c (g i))) (h.finite x).toFinset := by
    rw [(h.table _ hi).eq]
    apply trace_sets
    intro z _ hz
    have hn : g i z ≠ 0 := by intro hf; exact hz (by simp [onlyReal,screen,hf])
    exact ⟨fun _ => by_contra fun ht => hn (by rw [he,ho _ ht,mul_zero]),
      fun _ => interior_subset ((hw i).test.sub (subset_tsupport _ hn))⟩
  rw [sum_congr rfl hh,tally,finsum_mem_eq_finite_toFinset_sum _ (h.finite x)]
  unfold trace
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  have hp := (h.finite x).mem_toFinset.mp hz
  have ht : (∑ i ∈ indices T, (bell (z.re-i):ℂ)) = 1 := by
    simpa only [add_zero] using bell_partition ((slab_mem h.large h.freq).mp hp.1).1
      (t := 0) (by norm_num)
  have ht' (i : ℤ) : onlyReal (screen a c (g i)) z =
      (bell (z.re-i):ℂ)*onlyReal (screen a c f) z := by
    unfold onlyReal screen
    rw [he]
    split_ifs <;> simp
  simp only [ht',← mul_sum,← sum_mul,ht,one_mul]

def realCharge (F : X K → ℂ → ℂ) (T l a c : ℝ) :=
  Osc.score (tally (slab T l) F (onlyReal (screen a c (window T l))))
    (tally (slab T l) F (onlyReal (screen a c (fun z => (squareWindow T l z:ℂ)))))

lemma real_window (h : Venue F T l A) (a c : ℝ) :
    Mom (law K) 4 (tally (slab T l) F (onlyReal (screen a c (window T l)))) (seats T A) := by
  have hh := Mom.sum (indices T) (fun j : ℤ =>
    tally (tile j 4) F (onlyReal (screen a c (piece j T l)))) (fun _ => A)
    (by decide : 1 ≤ 4) fun j hj => real_mom h hj (weigh_piece j h.large h.freq)
      (piece_mild _ h.large (by linarith [h.freq])) a c
  exact hh.eq_ae (Eventually.of_forall fun x => (real_gather h (g := fun j => piece j T l)
    (fun _ => weigh_piece _ h.large h.freq) (fun _ hz => window_off h.large h.freq hz)
    (fun j => piece_as j T l) a c x).symm)

lemma real_square (h : Venue F T l A) (a c : ℝ) :
    Mom (law K) 4 (tally (slab T l) F (onlyReal
      (screen a c (fun z => (squareWindow T l z:ℂ))))) (seats T A) := by
  have hh := Mom.sum (indices T) (fun j : ℤ =>
    tally (tile j 4) F (onlyReal (screen a c (Osc.diag j T l)))) (fun _ => A)
    (by decide : 1 ≤ 4) fun j hj => real_mom h hj (Osc.weigh_diag j h.large h.freq)
      (diag_mild _ h.large (by linarith [h.freq])) a c
  exact hh.eq_ae (Eventually.of_forall fun x => (real_gather h (g := fun j => Osc.diag j T l)
    (f := fun z => (squareWindow T l z:ℂ))
    (fun _ => Osc.weigh_diag _ h.large h.freq)
    (fun z hz => by simp [squareWindow,window_off h.large h.freq hz])
    (fun j => diag_as j T l) a c x).symm)

lemma real_raw_int (h : Many.Hall S b T l) (a c : ℝ) :
    Integrable (realCharge S.unheld T l a c) (law K) :=
  score_int (real_window h.free_venue a c).short (real_square h.free_venue a c)

lemma real_bound (h : Many.Hall S b T l) (hf : Venue F T l (b.w 3)) (a c : ℝ) :
    |∫ x, realCharge F T l a c x ∂law K| ≤ b.w 4800020 := by
  have hx : seats T (b.w 3) ≤ b.w 2400005 :=
    b.sum_bound h.count (fun _ _ => le_rfl) le_rfl
  exact score_bound ((real_window hf a c).weak hx) ((real_square hf a c).weak hx)

lemma real_raw_bound (h : Many.Hall S b T l) (a c : ℝ) :
    |∫ x, realCharge S.unheld T l a c x ∂law K| ≤ b.w 4800020 :=
  real_bound h h.free_venue a c

lemma real_clear (h : Venue F T l A) {a c : ℝ} (he : Clear T l a c) (f : ℂ → ℂ) (x : X K) :
    tally (slab T l) F (onlyReal (screen a c f)) x =
      tally (slab T l) F (onlyReal (screen 0 0 f)) x := by
  rw [screen_zero]
  simp only [tally,finsum_mem_eq_finite_toFinset_sum _ (h.finite x)]
  exact sum_congr rfl fun z hz => by
    rw [onlyReal,onlyReal,screen,ite_eq_left (he z ((h.finite x).mem_toFinset.mp hz).1)]

lemma realCharge_eq (h : Many.Hall S b T l) {a c : ℝ} (he : Clear T l a c) :
    realCharge S.bright T l a c = fullAt S T l := by
  funext x
  have hp := real_gather h.venue (g := fun j => piece j T l)
    (fun _ => weigh_piece _ h.large h.freq) (fun _ hz => window_off h.large h.freq hz)
    (fun j => piece_as j T l) 0 0 x
  have hd := real_gather h.venue (g := fun j => Osc.diag j T l)
    (f := fun z => (squareWindow T l z:ℂ)) (fun _ => Osc.weigh_diag _ h.large h.freq)
    (fun z hz => by simp [squareWindow,window_off h.large h.freq hz])
    (fun j => diag_as j T l) 0 0 x
  unfold realCharge Osc.score fullAt rowAt
  rw [real_clear h.venue he,real_clear h.venue he (fun z => (squareWindow T l z:ℂ)),hp,hd,
    ← Complex.re_sum,sum_sub_distrib]
  simp only [screen_zero,← mul_sum,← sum_mul,← map_sum,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.sub_re,Complex.ofReal_re]
  rfl

lemma real_rehold (S : Many.Spec K) (x y : X K) (T l a c : ℝ) :
    realCharge S.unheld T l a c (renew (axes S.g.Q K) x y) =
      realCharge (S.rehold x).bright T l a c y := by
  simp only [realCharge,Osc.score,S.rehold_tally]

lemma total_raw (h : Many.Hall S b T l) (R : Ruler b) {v : ℝ} (hv : v ∈ Set.Icc (1:ℝ) 2)
    {a c : ℝ} (he : Clear T (R.L*v) a c) :
    total S T R.L v = bump v * ∫ x, realCharge S.unheld T (R.L*v) a c x ∂law K := by
  have ht := retune h R.pulse hv
  have hu : (∫ x, realCharge S.unheld T (R.L*v) a c x ∂law K) = ∫ x, ∫ y,
      realCharge S.unheld T (R.L*v) a c (renew (axes S.g.Q K) x y) ∂law K ∂law K :=
    choose_int _ (real_raw_int ht a c)
  rw [total,hu]
  simp_rw [real_rehold,fun x => realCharge_eq (ht.rehold x) he]

end Twist.RL
end
