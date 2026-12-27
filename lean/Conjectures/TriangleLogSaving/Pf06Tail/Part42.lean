import Conjectures.TriangleLogSaving.Pf06Tail.Part41
import Conjectures.TriangleLogSaving.Pf06Tail.Part22

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

structure PoolControl (X : ℕ) (T : Finset ℕ) (W B : ℝ) : Prop where
  room : BiasRoom (L X) W T.card
  rare : ∀ w : Pattern, signedOn T w → ((rareLinks (primes X) T W w).card:ℝ) ≤ B
  cost : ∀ w : Pattern, signedOn T w →
    (∑ e ∈ links (primes X), biasCost (L X) W (sync T w e)) ≤ 73*(size X:ℝ)^2/W

variable {X : ℕ} {T Q : Finset ℕ} {η W B : ℝ}

theorem full_control (a : 0 < η) (v : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ T : Finset ℕ, FullPool η X T →
      PoolControl X T (saving (columnPower η) X) ((X:ℝ)^(1-columnPower η)) := by
  let b := columnPower η
  have p := columnPower_pos a
  filter_upwards [good_logs,eventually_size,pool_room a v,rare_power p,pool_order a,
    F_top.eventually (eventually_ge_atTop 1)] with X g z r h u l
  intro T o
  obtain ⟨m,k,y,i,t,q,n,d⟩ := o
  have w := r T.card m
  refine ⟨w,?_,fun _ j => moderate_sum g.1 i t q n (pool_y g.2.2 g.2.1 n v d) z.2.2.1 w j⟩
  intro f j
  obtain ⟨e,co,hi,no,c,s⟩ := u T.card y m n d
  have y' : (e:ℝ) ≤ 2*L X := (le_mul_of_one_le_right (Nat.cast_nonneg _) l).trans c
  refine h q co hi no j s w.wp (w.detection _ y') c ?_
  have t' : log 2 ≤ log (saving b X) := Real.log_le_log (by norm_num) (by
    exact (show (2:ℝ) ≤ 100 by norm_num).trans w.wide)
  rw [log_mul (by norm_num) w.wp.ne',saving,log_exp]
  rw [saving,log_exp] at t'
  unfold b at t'
  linarith

def Pruned (X : ℕ) (T Q : Finset ℕ) (W B : ℝ) :=
  Q ⊆ primes X ∧ ((primes X \ Q).card:ℝ) ≤ B ∧
  ∀ e ∈ links Q, |sync T 1 e| *W ≤ 1

theorem PoolControl.prune (s : PoolControl X T W B) : ∃ Q : Finset ℕ, Pruned X T Q W B := by
  let D := (rareLinks (primes X) T W 1).image Prod.fst
  refine ⟨primes X \ D,sdiff_subset,?_,?_⟩
  · have t : primes X \ (primes X \ D) ⊆ D := by
      intro i h
      have y := mem_sdiff.mp h
      exact of_not_not (fun a => y.2 (mem_sdiff.mpr ⟨y.1,a⟩))
    exact (Nat.cast_le.mpr ((card_le_card t).trans card_image_le)).trans (s.rare _ (signedOn.ones T))
  · intro e j
    by_contra! v
    have t := (mem_sdiff.mp (mem_links.mp j).1).2
    exact t (mem_image_of_mem Prod.fst (mem_filter.mpr ⟨links_mono sdiff_subset j,v⟩))

theorem PoolControl.subcost (s : PoolControl X T W B) {E : Edges} (o : E ⊆ links (primes X))
    {w : Pattern} (a : signedOn T w) :
    (∑ e ∈ E, biasCost (L X) W (sync T w e)) ≤ 73*(size X:ℝ)^2/W :=
  (sum_le_sum_of_subset_of_nonneg o
    (fun _ _ _ => biasCost_nonneg s.room.lp.le _ _)).trans (s.cost w a)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {η : ℝ}

theorem enough_prefix (a : 0 < η) (v : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∃ y : ℕ, 1 ≤ y ∧ y ≤ X ∧ log y ≤ slope η * F X ∧
      2 * L X^(2+η) ≤ (y.primeCounting:ℝ) := by
  let c := slope η
  have p : 0 < c := by unfold c slope; positivity
  have t := (tendsto_nat_floor_atTop.comp (saving_large p))
  filter_upwards [good_logs,slope_room a,size_of_saving (half_pos a),
    t.eventually (prime_lower (by norm_num : (1:ℝ)/2 < 1)),
    (saving_large p).eventually (eventually_ge_atTop 2)] with X g u q r b
  let y := ⌊saving c X⌋₊
  have x : 0 < X := by linarith [g.1]
  have s : 2 ≤ y := Nat.le_floor (by exact_mod_cast b)
  have py : (0:ℝ) < y := by positivity
  have l := g.2.1
  have f := g.2.2
  have h : log y ≤ c*F X := (Real.log_le_iff_le_exp py).mpr (Nat.floor_le (exp_pos _).le)
  have z : y ≤ X := by
    exact_mod_cast (Real.log_le_log_iff py (by positivity : 0 < (X:ℝ))).mp (h.trans u.2.2.2.1)
  refine ⟨y,by omega,z,h,?_⟩
  change 1/2*(y:ℝ) ≤ y.primeCounting * log y at r
  have w : saving c X = L X^(2+η) * saving (η/2) X := by
    rw [← saving_log l,saving,saving,saving,← exp_add]
    unfold c slope
    congr 1
    ring
  have i : saving c X ≤ 2*y := by linarith [Nat.lt_floor_add_one (saving c X)]
  rw [w] at i
  have j : log y ≤ 4*F X := h.trans
    (mul_le_mul_of_nonneg_right (by unfold c slope;linarith) f.le)
  have o : 0 < log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  apply le_of_mul_le_mul_right _ o
  linarith only [r,i,mul_le_mul_of_nonneg_left j (Real.rpow_pos_of_pos l (2+η)).le,
    mul_le_mul_of_nonneg_left q (Real.rpow_pos_of_pos l (2+η)).le,
    mul_pos f (Real.rpow_pos_of_pos l (2+η))]

theorem full_prefix (a : 0 < η) (v : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, L X^(2+η) ≤ (k:ℝ) → (k:ℝ) ≤ 2*L X^(2+η) →
      FullPool η X (pool k) := by
  filter_upwards [good_logs,enough_prefix a v,F_top.eventually (eventually_ge_atTop 32),
    (saving_large (by linarith : 0 < 2+η)).eventually (eventually_ge_atTop 2)]
    with X g t r i
  intro k n m
  obtain ⟨y,h,z,l,u⟩ := t
  have j : k ≤ y.primeCounting := by exact_mod_cast m.trans u
  have d := valid_count j
  refine ⟨?_,k,y,(fun b e => (d b e).trans z),Subset.rfl,
    (fun _ p => test_info (dvd_refl _) d p),h,l⟩
  rw [saving_log g.2.1] at i
  have q := (Nat.cast_le (α := ℝ)).mpr (pool_card k)
  push_cast at q
  change 16 * L X^(2+η) ≤ ((pool k).card:ℝ) * F X
  linarith only [q,n,i,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) (pool k).card)]

def longPrefix (η : ℝ) (X : ℕ) := ⌈L X^(2+η)⌉₊

theorem standard_pool (a : 0 < η) (v : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, FullPool η X (pool (longPrefix η X)) := by
  filter_upwards [full_prefix a v,L_top.eventually (eventually_ge_atTop 1)] with X g l
  have h := Real.one_le_rpow l (by linarith : 0 ≤ 2+η)
  have c := Nat.ceil_lt_add_one (show 0 ≤ L X^(2+η) by linarith)
  exact g _ (Nat.le_ceil _) (by unfold longPrefix;linarith)

end
end GoldbachResearchTail.PF06.Balance
