import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Splitting
import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Steps
import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Coloring

/-
SPDX-License-Identifier: Apache-2.0
A branching choice of real crossing times. Once the first n choices are made,
later changes can be kept arbitrarily small, uniformly by level.
-/
namespace SepDims359
open Set Filter Topology PiNat
open scoped Cardinal

noncomputable section

def rad (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

theorem rad_zero : Tendsto rad atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem rad_le {i j : ℕ} (h : i ≤ j) : rad j ≤ rad i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem rad_step (i : ℕ) : rad (i+1) + rad (i+1) = rad i := by
  unfold rad
  rw [pow_succ]
  ring

def rate (i k : ℕ) := rad (i+1) * rad k

theorem rate_pos (i k : ℕ) : 0 < rate i k := mul_pos (rad_pos _) (rad_pos _)

theorem rate_le (i k : ℕ) : rate i k ≤ rad i :=
  (show rate i k ≤ rad (i+1) from mul_le_of_le_one_right (rad_pos _).le
    (by simpa [rad] using rad_le (Nat.zero_le k))).trans (rad_le i.le_succ)

section
variable (a : ℕ → Pt → ℝ)
    (jump : ∀ n (x : Pt), dist (a (n+1) x) (a n x) ≤ rate n (x n))

include jump in
theorem time_bound (x : Pt) (m b : ℕ) (h : ∀ k ≥ m, b ≤ x k) {n : ℕ} (mn : m ≤ n) :
    dist (a n x) (a m x) ≤ (rad m - rad n) * rad b := by
  induction n,mn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have j : dist (a (n+1) x) (a n x) ≤ rad (n+1) * rad b :=
      (jump n x).trans (mul_le_mul_of_nonneg_left (rad_le (h n hn)) (rad_pos _).le)
    calc
      _ ≤ _ := dist_triangle _ (a n x) _
      _ ≤ rad (n+1) * rad b + (rad m - rad n) * rad b := add_le_add j ih
      _ = _ := by rw [← rad_step n]; ring

include jump in
theorem time_converges (x : Pt) : ∃ t, Tendsto (fun i => a i x) atTop (𝓝 t) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε ep
  obtain ⟨m,hm⟩ := (rad_zero.eventually (gt_mem_nhds ep)).exists
  refine ⟨m,fun n hn => (time_bound a jump x m 0 (fun _ _ => Nat.zero_le _) hn).trans_lt ?_⟩
  rw [show rad 0 = 1 by simp [rad],mul_one]
  exact (sub_lt_self _ (rad_pos _)).trans hm

include jump in
theorem time_tail {t : Pt → ℝ} (lim : ∀ x, Tendsto (fun i => a i x) atTop (𝓝 (t x)))
    (x : Pt) (m b : ℕ) (h : ∀ k ≥ m, b ≤ x k) :
    dist (t x) (a m x) ≤ rad m * rad b := by
  apply le_of_tendsto ((lim x).dist (tendsto_const_nhds (x := a m x)))
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (time_bound a jump x m b h hn).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (rad_pos _).le) (rad_pos _).le)

include jump in
theorem time_map (same : ∀ i x y, y ∈ cylinder x i → a i y = a i x) :
    ∃ t : C(Pt,ℝ), (∀ x, Tendsto (fun i => a i x) atTop (𝓝 (t x))) ∧
      ∀ x m r, (∀ y ∈ cylinder x m, t y = r) → a m x = r := by
  choose f hf using time_converges a jump
  have uf : TendstoUniformly a f atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε ep
    filter_upwards [rad_zero.eventually (gt_mem_nhds ep)] with i hi
    intro x
    have h := time_tail a jump hf x i 0 (fun _ _ => Nat.zero_le _)
    rw [show rad 0 = 1 by simp [rad],mul_one] at h
    exact h.trans_lt hi
  have ca (i : ℕ) : Continuous (a i) := continuous_locally fun x =>
    (show ∀ᶠ y in 𝓝 x, y ∈ cylinder x i from cylinder_mem _ _).mono fun y hy => same _ _ _ hy
  refine ⟨⟨f,uf.continuous (Eventually.frequently (Eventually.of_forall ca))⟩,hf,?_⟩
  intro x m r const
  have zero : dist r (a m x) ≤ 0 := by
    have l : Tendsto (fun i => rad m * rad i) atTop (𝓝 0) := by
      simpa only [mul_zero] using rad_zero.const_mul (rad m)
    apply ge_of_tendsto' l
    intro b
    let y (i : ℕ) := if i < m then x i else b
    have mem : y ∈ cylinder x m := fun i hi => ite_eq_left hi
    have e : f y = r := const y mem
    have h := time_tail a jump hf y m b (fun k hk => by simp [y,not_lt.mpr hk])
    rwa [e,same _ _ _ mem] at h
  exact (dist_le_zero.mp zero).symm

end

theorem range_of_varying (f : C(Pt,ℝ))
    (vary : ∀ x m r, (∀ y ∈ cylinder x m, f y = r) → False) :
    #(range f) = 𝔠 := by
  let R := {z : Pt × Pt | f z.1 ≠ f z.2}
  have o : IsOpen R := isOpen_ne_fun (f.continuous.comp continuous_fst)
    (f.continuous.comp continuous_snd)
  have d : Dense R := by
    rw [dense_iff_inter_open]
    rintro U op ⟨⟨x,y⟩,xy⟩
    obtain ⟨V,W,ov,_,xv,yw,sub⟩ := isOpen_prod_iff.mp op x y xy
    obtain ⟨m,dis⟩ := exists_disjoint_cylinder ov.isClosed_compl
      (show x ∉ Vᶜ from not_not.mpr xv)
    by_contra ne
    apply vary x m (f y)
    intro z hz
    by_contra nz
    have zv : z ∈ V := Classical.byContradiction fun h => disjoint_left.mp dis h hz
    exact ne ⟨(z,y),sub ⟨zv,yw⟩,nz⟩
  obtain ⟨g,pairs⟩ := Splitting.pairs (fun _ => R) (fun _ => o) (fun _ => d)
  have inj : Function.Injective (fun u => (⟨f (g u),mem_range_self _⟩ : range f)) :=
    fun u v eq => Classical.byContradiction fun ne => pairs u v ne 0 (congrArg Subtype.val eq)
  have lo := Cardinal.mk_le_of_injective inj
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool,
    Cardinal.mk_nat, Cardinal.two_power_aleph0] at lo
  exact le_antisymm (Cardinal.mk_range_le.trans pt_card.le) lo

theorem good_time (D : Coloring) (p : Pt) (a : ℕ → Pt → ℝ)
    (same : ∀ i x y, y ∈ cylinder x i → a i y = a i x)
    (jump : ∀ n (x : Pt), dist (a (n+1) x) (a n x) ≤ rate n (x n))
    (safe : ∀ n x, p ∉ D.K (a n x)) :
    ∃ x t, p ∉ D.K t ∧ Tendsto (fun i => a i x) atTop (𝓝 t) := by
  obtain ⟨t,lim,constant⟩ := time_map a jump same
  by_contra fail
  have bad (x : Pt) : p ∈ D.K (t x) := by
    by_contra no
    exact fail ⟨x,t x,no,lim x⟩
  have size : #(range t) = 𝔠 := by
    apply range_of_varying
    intro x m r h
    exact safe m x (by rw [constant x m r h,← h x (self_mem_cylinder x m)]; exact bad x)
  obtain ⟨x,hx⟩ := D.spare t size
  exact Set.notMem_empty _ (hx ▸ bad x)

end
end SepDims359
