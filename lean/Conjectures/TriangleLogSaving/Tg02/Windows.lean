import Conjectures.TriangleLogSaving.Tg02.Kernel

/-! Window construction, the weighted pair bound and a summable majorant. -/


noncomputable section
open Finset Real
open AnalyticNumberTheory.RiemannZeta
namespace TG02

def Win (T : ℝ) (V : Finset ℝ) :=
  ∀ v, v ∈ V ↔ riemannZeta (z v) = 0 ∧ T < v ∧ v ≤ 2*T

def Near (T : ℝ) (U : Finset ℝ) :=
  ∀ u, u ∈ U ↔ riemannZeta (z u) = 0 ∧ T-1 ≤ u ∧ u ≤ 2*T+1

def neighbors (U : Finset ℝ) (v D : ℝ) := (U.erase v).filter (fun u => |u-v| ≤ D)
def mass (S : Finset ℝ) := ∑ u ∈ S, w u
def pairs (V U : Finset ℝ) (D : ℝ) := ∑ v ∈ V, w v * mass (neighbors U v D)
def energy (T : ℝ) (V : Finset ℝ) := ∑ v ∈ V, w v * row T v
def tail (v u : ℝ) := w u * (1 / (1 + (v-u)^2))

variable {T C : ℝ} {V U : Finset ℝ}

lemma mass_nn (S : Finset ℝ) : 0 ≤ mass S := sum_nonneg fun u _ => w_nonneg u

lemma mass_mono {S S' : Finset ℝ} (h : S ⊆ S') : mass S ≤ mass S' :=
  sum_le_sum_of_subset_of_nonneg h (fun u _ _ => w_nonneg u)

lemma win_pos (H : Large T) (hV : Win T V) {v : ℝ} (hv : v ∈ V) : 0 < v :=
  H.pos.trans ((hV v).mp hv).2.1

lemma mem_of_close (hV : Win T V) (hU : Near T U) {v u D : ℝ}
    (hv : v ∈ V) (hu : w u ≠ 0) (he : u ≠ v) (hd : |v-u| ≤ D) (hD : D ≤ 1) :
    u ∈ neighbors U v D := by
  obtain ⟨_, h₁, h₂⟩ := (hV v).mp hv
  have hm : 0 < m u := Nat.pos_of_ne_zero fun e => hu (by simp [w, e])
  have hh := abs_le.mp (hd.trans hD)
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨he, (hU u).mpr
    ⟨(pos_iff _).mp hm, by linarith, by linarith⟩⟩, by rwa [abs_sub_comm]⟩

private lemma pos_spec (rh : RiemannHypothesis) (Y u : ℝ) :
    u ∈ AM110Seed.positiveOrdinates rh Y ↔ u ∈ Set.Ioc 0 Y ∧ 0 < m u := by
  rw [AM110Seed.positiveOrdinates_spec, m, z_eq]
  rfl

lemma make_win (rh : RiemannHypothesis) (H : Large T) : ∃ V, Win T V := by
  refine ⟨(AM110Seed.positiveOrdinates rh (2*T)).filter (T < ·), fun v => ?_⟩
  rw [mem_filter, pos_spec, Set.mem_Ioc, pos_iff]
  exact ⟨fun ⟨⟨⟨_, h⟩, e⟩, l⟩ => ⟨e,l,h⟩, fun ⟨e,l,h⟩ => ⟨⟨⟨H.pos.trans l,h⟩,e⟩,l⟩⟩

lemma make_near (rh : RiemannHypothesis) (H : Large T) : ∃ U, Near T U := by
  refine ⟨(AM110Seed.positiveOrdinates rh (2*T+1)).filter (T-1 ≤ ·), fun u => ?_⟩
  rw [mem_filter, pos_spec, Set.mem_Ioc, pos_iff]
  exact ⟨fun ⟨⟨⟨_, h⟩, e⟩, l⟩ => ⟨e,l,h⟩, fun ⟨e,l,h⟩ =>
    ⟨⟨⟨by linarith [H.big],h⟩,e⟩,l⟩⟩

private lemma pairs_le {S : Finset ℝ} (hv : V ⊆ S) (hu : U ⊆ S) (D : ℝ) :
    pairs V U D ≤ AM110Proof.pairs S w D := by
  let F (v u : ℝ) := if |v-u| ≤ D then w v * w u else 0
  have hF (v u) : 0 ≤ F v u := by
    unfold F
    split
    · exact mul_nonneg (w_nonneg _) (w_nonneg _)
    · exact le_rfl
  calc
    _ ≤ ∑ v ∈ V, ∑ u ∈ S, F v u := by
      refine sum_le_sum fun v _ => ?_
      rw [mass, mul_sum]
      have hs : neighbors U v D ⊆ S := fun u e =>
        hu (mem_erase.mp (mem_filter.mp e).1).2
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f := F v) (fun u _ _ => hF v u))
      exact le_of_eq (sum_congr rfl fun u e => (ite_eq_left (show |v-u| ≤ D by
        rw [abs_sub_comm]; exact (mem_filter.mp e).2)).symm)
    _ ≤ ∑ v ∈ S, ∑ u ∈ S, F v u := sum_le_sum_of_subset_of_nonneg hv
      (fun v _ _ => sum_nonneg fun u _ => hF v u)

private lemma log_scale (H : Large T) : log (3*T) ≤ 2*log T := by
  have ht := H.pos
  have h := log_le_log (show 0 < (3:ℝ) by norm_num) (show 3 ≤ T by linarith [H.big])
  rw [log_mul (by norm_num) ht.ne']
  linarith

private lemma tail_estimate (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, Large T → ∀ v : ℝ, T < v → v ≤ 2*T →
      ∃ s, HasSum (tail v) s ∧ s ≤ A * log T := by
  obtain ⟨c, hc, h⟩ := tsum_criticalStripZeros_inv_one_add_sq_le
  refine ⟨2*c, by positivity, fun T H v hl hu => ?_⟩
  have hv := H.pos.trans hl
  have hlog : log (|v|+2) ≤ 2*log T :=
    (log_le_log (by positivity) (show |v|+2 ≤ 3*T by rw [abs_of_pos hv]; linarith [H.big])).trans
      (log_scale H)
  refine ⟨_, ?_, (h v).trans ((mul_le_mul_of_nonneg_left hlog hc.le).trans_eq (by ring))⟩
  apply lift_heights rh (f := fun u => 1 / (1 + (v-u)^2))
  exact (summable_criticalStripZeros_inv_one_add_sq v).hasSum.congr_fun fun ρ => by
    rw [← mul_div_assoc, mul_one]

structure Bounds (C T : ℝ) (V U : Finset ℝ) : Prop where
  size : mass V ≤ C * T * log T
  count : ∀ D : ℝ, 0 ≤ D → D ≤ 1 →
    pairs V U D ≤ C * (1 + D * log T) * (T * log T)
  far : ∀ v ∈ V, ∃ s, HasSum (tail v) s ∧ s ≤ C * log T

/-- One constant works for every radius up to one and every admissible window. -/
theorem uniform_bounds (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, Large T → ∀ V U, Win T V → Near T U → Bounds C T V U := by
  obtain ⟨A, hA, htail⟩ := tail_estimate rh
  obtain ⟨B, hB, hcount⟩ := AM110Proof.count_upper
  obtain ⟨P, hP, hpair⟩ := Conjectures.TriangleLogSaving.Am110a rh
  let C := A + 6*B + 12*P*B
  have hCA : A ≤ C := by unfold C; nlinarith
  have hCB : 6*B ≤ C := by unfold C; nlinarith
  have hCP : 12*P*B ≤ C := by unfold C; linarith
  refine ⟨C, hA.trans_le hCA, fun T H V U hV hU => ?_⟩
  have ht := H.pos
  have hl := H.lp
  obtain ⟨S, hS, hbound⟩ := hpair (3*T) (by linarith [H.big])
  change ∀ u, u ∈ S ↔ u ∈ Set.Ioc 0 (3*T) ∧ 0 < m u at hS
  have hv : V ⊆ S := by
    intro v e
    obtain ⟨hz, _, hi⟩ := (hV v).mp e
    exact (hS v).mpr ⟨⟨win_pos H hV e, by linarith⟩, (pos_iff v).mpr hz⟩
  have hu : U ⊆ S := by
    intro u e
    obtain ⟨hz, lo, hi⟩ := (hU u).mp e
    exact (hS u).mpr ⟨⟨by linarith [H.big], by linarith [H.big]⟩, (pos_iff u).mpr hz⟩
  have hs : mass S ≤ 6*B*T*log T := by
    have he : S = AM110Seed.positiveOrdinates rh (3*T) := by
      ext u
      rw [hS, pos_spec]
    have hw : w = fun u => (AM110Seed.ord u : ℝ) := by
      funext u
      rw [w, m, z_eq]
      rfl
    rw [mass, he, hw, AM110Proof.ordinates_mass]
    exact (hcount _ (by linarith [H.big])).trans
      ((mul_le_mul_of_nonneg_left (log_scale H) (by positivity : 0 ≤ B*(3*T))).trans_eq (by ring))
  constructor
  · exact (mass_mono hv).trans (hs.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB ht.le) hl.le))
  · intro D hd hd1
    have hx := hbound D hd (by linarith)
    change AM110Proof.pairs S w D ≤ P * (1 + D * log (3*T)) * mass S at hx
    have hh : 1 + D*log (3*T) ≤ 2*(1 + D*log T) := by
      linarith only [mul_le_mul_of_nonneg_left (log_scale H) hd]
    calc
      _ ≤ _ := (pairs_le hv hu D).trans hx
      _ ≤ P * (2*(1+D*log T)) * (6*B*T*log T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hh hP.le) hs (mass_nn S) (by positivity)
      _ = 12*P*B * (1+D*log T) * (T*log T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCP (by positivity))
        (by positivity)
  · intro v e
    obtain ⟨s, hs', h⟩ := htail T H v ((hV v).mp e).2.1 ((hV v).mp e).2.2
    exact ⟨s, hs', h.trans (mul_le_mul_of_nonneg_right hCA hl.le)⟩

end TG02
