import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesRegion

/-! Triangular elimination of all visible tuples by the number of marked factors.
No multiplicity from partitions of equal size enters the recursion. -/
namespace AdjacentPair.Shares
open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section

variable {n k : ℕ}

/-- On a strictly sorted tuple the only way of marking n out of n+1
shares while leaving the largest share unmarked is the initial embedding. -/
theorem initial_embedding {x : Fin (n+1) → ℝ} (hx : StrictMono x)
    (hs : ∑ i, x i = 1) {t : Fin n ↪o Fin (n+1)}
    (ht : StrictMono (complete (x ∘ t))) : t = Fin.castSuccOrderEmb := by
  let u := univ.map t.toEmbedding
  have hu : u.card = n := by simp [u]
  have huc : uᶜ.card = 1 := by simp [Finset.card_compl,hu]
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp huc
  have hsum : (∑ i, (x ∘ t) i) + x j = 1 := by
    have h := Finset.sum_add_sum_compl u x
    rw [hj,sum_singleton,hs] at h
    simpa [u,Function.comp] using h
  have htj (i : Fin n) : t i < j := by
    apply hx.lt_iff_lt.mp
    have h := ht (Fin.castSucc_lt_last i)
    simpa [complete, ← sub_eq_iff_eq_add'.mpr hsum.symm] using h
  have hj' : j = Fin.last n := by
    by_contra hne
    have hl : Fin.last n ∈ u := by
      by_contra h
      have hm := Finset.mem_compl.mpr h
      rw [hj, mem_singleton] at hm
      exact hne hm.symm
    obtain ⟨i,_,h⟩ := mem_map.mp hl
    exact (not_lt.mpr (Fin.le_last j)) (h ▸ htj i)
  refine (Finset.orderEmbOfFin_unique' hu ?_).trans
    (Finset.orderEmbOfFin_unique' hu ?_).symm
  · exact fun i => mem_map.mpr ⟨i,mem_univ _,rfl⟩
  · intro i
    by_contra h
    have hm := Finset.mem_compl.mpr h
    rw [hj,hj',mem_singleton] at hm
    exact (Fin.castSucc_lt_last i).ne hm

def available (n : ℕ) : Set (Fin n → ℝ) :=
  domain (1/9) n ∩ region n

theorem measurableSet_available (n : ℕ) : MeasurableSet (available n) :=
  (measurableSet_domain _ _).inter (isOpen_region _).measurableSet

/-- The cost prescribed at the first row where all marked shares are singletons. -/
def subtractLower (g : Weight) (n : ℕ) (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  (available n).indicator (fun z => f z - (1 + g (n+1) (complete z)))

def step (g : Weight) (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Weight :=
  g + lift (subtractLower g n f)

theorem step_small {g : Weight} {f : (Fin n → ℝ) → ℝ} (hk : k ≤ n)
    (x : Fin k → ℝ) : step g n f k x = g k x := by simp [step,lift,not_lt.mpr hk]

theorem step_current {g : Weight} {f : (Fin n → ℝ) → ℝ}
    {z : Fin n → ℝ} (hz : z ∈ domain (1/9) n) :
    1 + step g n f (n+1) (complete z) =
      if z ∈ region n then f z else 1 + g (n+1) (complete z) := by
  have he : complete z ∘ Fin.castSuccOrderEmb = z := by
    funext i
    simp [complete]
  simp only [step, Pi.add_apply, lift, Nat.lt_succ_self, ite_true]
  rw [Finset.sum_eq_single_of_mem Fin.castSuccOrderEmb (mem_univ _), he]
  · by_cases hx : z ∈ region n
    · rw [subtractLower, Set.indicator_of_mem (show z ∈ available n from ⟨hz,hx⟩)]
      simp [hx]
      ring
    · rw [subtractLower, Set.indicator_of_notMem
        (show z ∉ available n from fun h => hx h.2)]
      simp [hx]
  · intro t _ ht
    rw [subtractLower, Set.indicator_of_notMem]
    exact fun h => ht (initial_embedding hz.1 (sum_complete z) h.1.1)

theorem realizable_step {g : Weight} (hg : Realizable g)
    {f : (Fin n → ℝ) → ℝ} (hm : Measurable f) {C : ℝ}
    (hC : ∀ z ∈ domain (1/9) n, |f z| ≤ C) : Realizable (step g n f) := by
  refine hg.add (Local.realize ?_)
  obtain ⟨hgm,D,hD⟩ := hg.1 (n+1)
  refine local_of_measurable (C := |C| + (1+|D|)) ?_ ?_ ?_
  · exact (hm.sub (measurable_const.add
      (hgm.comp continuous_complete.measurable))).indicator (measurableSet_available n)
  · intro z
    by_cases hz : z ∈ available n
    · rw [subtractLower, Set.indicator_of_mem hz]
      have h := abs_add_le (1 : ℝ) (g (n+1) (complete z))
      rw [abs_one] at h
      exact (abs_sub _ _).trans (add_le_add ((hC _ hz.1).trans (le_abs_self C))
        (h.trans (add_le_add le_rfl ((hD _).trans (le_abs_self D)))))
    · rw [subtractLower, Set.indicator_of_notMem hz,abs_zero]
      positivity
  · exact fun z h => (Set.mem_of_indicator_ne_zero h).2

/-- The prescribed two-factor value. -/
def pair (x : ℝ) : ℝ :=
  (if 37/100 ≤ x then 13*x - 21/5 else 0) -
    19/2 * max (x - 2/5) 0 - 2 * max (x - 9/20) 0

/-- The prescribed three-factor value. The unmarked factor has share 1-x-y. -/
def triple (x y : ℝ) : ℝ :=
  let z := 1 - x - y
  if y ≤ 1/4 ∧ z < 3/5 then 5*y - 5/4
  else if 7/25 ≤ y ∧ y < 39/100 ∧ x < 7/25 ∧ 2/5 < z then
    9/4 - 55/8*x - 17/4*y + 37/4 * max (x-9/40) 0 +
      19/4 * max (y-7/20) 0 + 15/2 * max (47/100-z) 0 - 9/2 * max (z-27/50) 0
  else 0

theorem pair_meas : Measurable (fun z : Fin 1 → ℝ => pair (z 0)) := by
  have h : Measurable (fun z : Fin 1 → ℝ =>
      if 37/100 ≤ z 0 then 13*z 0 - 21/5 else 0) :=
    Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 0))
      (by fun_prop) measurable_const
  unfold pair
  exact (h.sub (by fun_prop)).sub (by fun_prop)

theorem triple_meas : Measurable (fun z : Fin 2 → ℝ => triple (z 0) (z 1)) := by
  unfold triple
  dsimp only
  apply Measurable.ite
  · rw [Set.ofPred_and]
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_lt (by fun_prop) measurable_const)
  · fun_prop
  apply Measurable.ite
  · simp only [Set.ofPred_and]
    repeat' apply MeasurableSet.inter
    all_goals first | apply measurableSet_le <;> fun_prop | apply measurableSet_lt <;> fun_prop
  · fun_prop
  · exact measurable_const

theorem domain_bounds {z : Fin n → ℝ} (hz : z ∈ domain (1/9) n) (i : Fin n) :
    0 ≤ z i ∧ z i ≤ 1 :=
  let h := mem_domain_box (by norm_num : (0:ℝ) ≤ 1/9) hz
  ⟨h.1 i,h.2 i⟩

theorem pair_bound (z : Fin 1 → ℝ) (hz : z ∈ domain (1/9) 1) : |pair (z 0)| ≤ 40 := by
  obtain ⟨h0,h1⟩ := domain_bounds hz 0
  unfold pair
  rw [abs_le]
  split_ifs <;> constructor <;> linarith [le_max_left (z 0 - 2/5) 0,
    le_max_left (z 0 - 9/20) 0,
    show max (z 0 - 2/5) 0 ≤ 1 by exact max_le (by linarith) zero_le_one,
    show max (z 0 - 9/20) 0 ≤ 1 by exact max_le (by linarith) zero_le_one]

theorem triple_bound (z : Fin 2 → ℝ) (hz : z ∈ domain (1/9) 2) :
    |triple (z 0) (z 1)| ≤ 80 := by
  obtain ⟨hx,hx'⟩ := domain_bounds hz 0
  obtain ⟨hy,hy'⟩ := domain_bounds hz 1
  have hb (x : ℝ) (h : x ≤ 2) : max x 0 ≤ 2 := max_le h (by norm_num)
  unfold triple
  dsimp only
  rw [abs_le]
  split_ifs
  · constructor <;> linarith
  · constructor <;> linarith [hb (z 0 - 9/40) (by linarith), hb (z 1 - 7/20) (by linarith),
      hb (47/100 - (1 - z 0 - z 1)) (by linarith), hb (1 - z 0 - z 1 - 27/50) (by linarith),
      le_max_right (z 0 - 9/40) 0, le_max_right (z 1 - 7/20) 0,
      le_max_right (47/100 - (1 - z 0 - z 1)) 0, le_max_right (1 - z 0 - z 1 - 27/50) 0]
  · norm_num

def oneMark : Weight := step 0 1 (fun z => pair (z 0))
def twoMarks : Weight := step oneMark 2 (fun z => triple (z 0) (z 1))
def threeMarks : Weight := step twoMarks 3 (fun _ => 0)
def fourMarks : Weight := step threeMarks 4 (fun _ => 0)
def fiveMarks : Weight := step fourMarks 5 (fun _ => 0)

theorem realizable_oneMark : Realizable oneMark :=
  realizable_step realizable_zero pair_meas pair_bound

theorem realizable_twoMarks : Realizable twoMarks :=
  realizable_step realizable_oneMark triple_meas triple_bound

theorem realizable_zero_step {g : Weight} (hg : Realizable g) (n : ℕ) :
    Realizable (step g n (fun _ => 0)) :=
  realizable_step hg measurable_const (C := 0) (fun _ _ => by simp)

theorem realizable_fiveMarks : Realizable fiveMarks :=
  realizable_zero_step (realizable_zero_step (realizable_zero_step realizable_twoMarks 3) 4) 5

/-- Only the seven integrals at the endpoint are needed. -/
theorem witness_of_fiveMarks (h : charge (fiveMarks + 1) < 1) : Witness :=
  witness_of_charge realizable_fiveMarks h

theorem first_visible {z : Fin 1 → ℝ} (hz : z ∈ domain (1/9) 1) :
    z ∈ region 1 := by
  have h : z 0 < 1 - z 0 := by
    simpa only [complete, Fin.snoc_castSucc, Fin.snoc_last, Fin.sum_univ_one] using hz.1 (Fin.castSucc_lt_last (0 : Fin 1))
  have h' : 1/9 < z 0 := by simpa [complete] using hz.2 (Fin.castSucc 0)
  exact mem_region_short (by decide) (by decide)
    (fun i => by rw [Subsingleton.elim i 0]; constructor <;> linarith)
    (by simp; linarith)

theorem pair_score {z : Fin 1 → ℝ} (hz : z ∈ domain (1/9) 1) :
    (fiveMarks + 1) 2 (complete z) = pair (z 0) := by
  rw [Pi.add_apply, Pi.add_apply, Pi.one_apply, Pi.one_apply,
    fiveMarks, step_small (by decide), fourMarks, step_small (by decide), threeMarks,
    step_small (by decide), twoMarks, step_small (by decide), oneMark, add_comm, step_current hz]
  simp [first_visible hz]

theorem triple_visible {z : Fin 2 → ℝ} (hz : z ∈ domain (1/9) 2)
    (hwall : z 0 + z 1 ≠ 5/9)
    (hu : 27 * z 0 < 1 + 18 * (1 - z 0 - z 1)) : z ∈ region 2 := by
  have hx : 1/9 < z 0 := by simpa [complete] using hz.2 (Fin.castSucc 0)
  have hxy : z 0 < z 1 := by
    simpa only [complete, Fin.snoc_castSucc] using hz.1 (Fin.castSucc_lt_castSucc_iff.mpr (show (0 : Fin 2) < 1 by decide))
  have hy : z 1 < 1 - (z 0 + z 1) := by
    simpa only [complete, Fin.snoc_castSucc, Fin.snoc_last, Fin.sum_univ_two] using hz.1 (Fin.castSucc_lt_last (1 : Fin 2))
  have hpos : ∀ i, 0 < z i ∧ z i < 1 := by
    intro i
    fin_cases i <;> simp <;> constructor <;> linarith
  rcases lt_or_gt_of_ne hwall with hw | hw
  · exact mem_region_short (by decide) (by decide) hpos (by rw [Fin.sum_univ_two]; exact hw)
  refine mem_region_long (t := {0}) (by decide) (by decide) hpos (by simp) (by decide) ?_
  simp only [LongInside, Fin.sum_univ_two, sum_singleton, mem_singleton, forall_eq]
  split_ands <;> linarith

theorem triple_score {z : Fin 2 → ℝ} (hz : z ∈ domain (1/9) 2)
    (hwall : z 0 + z 1 ≠ 5/9)
    (hu : 27 * z 0 < 1 + 18 * (1 - z 0 - z 1)) :
    (fiveMarks + 1) 3 (complete z) = triple (z 0) (z 1) := by
  rw [Pi.add_apply, Pi.add_apply, Pi.one_apply, Pi.one_apply,
    fiveMarks, step_small (by decide), fourMarks, step_small (by decide),
    threeMarks, step_small (by decide), twoMarks, add_comm, step_current hz]
  simp [triple_visible hz hwall hu]

/-- Marking a single position is the same as choosing its index. -/
def singleIndex (k : ℕ) : (Fin 1 ↪o Fin k) ≃ Fin k where
  toFun t := t 0
  invFun i := .ofStrictMono (fun _ => i) (fun a b h =>
    False.elim ((ne_of_lt h) (Subsingleton.elim a b)))
  left_inv t := by ext i; rw [Subsingleton.elim i 0]; rfl
  right_inv _ := rfl

theorem oneMark_eq {x : Fin k → ℝ} (hk : 1 < k) (hx : ∀ i, 1/9 < x i)
    (hu : ∀ i, x i < 1/2) :
    oneMark k x = ∑ i, (pair (x i) - 1) := by
  simp only [oneMark, step, Pi.add_apply, Pi.zero_apply, zero_add, lift, hk, ite_true]
  apply Fintype.sum_equiv (singleIndex k)
  intro t
  have hz : x ∘ t ∈ domain (1/9) 1 := by
    have h0 : complete (x ∘ t) 0 = x (t 0) := by
      simpa using (show complete (x ∘ t) (Fin.castSucc 0) = x (t 0) by simp [complete])
    have h1 : complete (x ∘ t) 1 = 1 - x (t 0) := by
      change complete (x ∘ t) (Fin.last 1) = _
      simp only [complete, Fin.snoc_last, Fin.sum_univ_one, Function.comp_apply]
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp at h ⊢
      rw [h0,h1]
      linarith [hu (t 0)]
    · intro i
      fin_cases i
      · exact (show 1/9 < complete (x ∘ t) 0 by rw [h0]; exact hx _)
      · rw [show (⟨1,by decide⟩ : Fin 2) = 1 by rfl, h1]
        linarith [hu (t 0)]
  rw [subtractLower, Set.indicator_of_mem (show x ∘ t ∈ available 1 from ⟨hz,first_visible hz⟩)]
  simp [singleIndex]
  rfl

theorem triple_hidden {z : Fin 2 → ℝ} (hz : z ∈ domain (1/9) 2)
    (hu : 1 + 18 * (1 - z 0 - z 1) ≤ 27 * z 0) :
    (fiveMarks + 1) 3 (complete z) = pair (1 - z 0 - z 1) - 2 := by
  have hx : 1/9 < z 0 := by simpa [complete] using hz.2 (Fin.castSucc 0)
  have hxy : z 0 < z 1 := by
    simpa only [complete, Fin.snoc_castSucc] using hz.1
      (Fin.castSucc_lt_castSucc_iff.mpr (show (0 : Fin 2) < 1 by decide))
  have hy : z 1 < 1 - (z 0 + z 1) := by
    simpa only [complete, Fin.snoc_castSucc, Fin.snoc_last, Fin.sum_univ_two] using
      hz.1 (Fin.castSucc_lt_last (1 : Fin 2))
  have hr : z ∉ region 2 := by
    rintro ⟨b,⟨δ,hδ,_,_,_,h⟩,hb⟩
    have hc : b.col.contains z := fun i => ⟨(hb i).1.le,(hb i).2.le⟩
    rcases h with hs | ⟨t,⟨i,hi⟩,_,hl⟩
    · have h := hs _ hc
      change 2 * (∑ i, z i) + δ ≤ 1 + 1/9 at h
      rw [Fin.sum_univ_two] at h
      linarith
    · have h := (hl _ hc).2.2.2.2.2.1
      change 2 * (∑ i, z i) - 1 + 3 * (∑ i ∈ t, z i) - 1 + δ ≤ 1/9 at h
      rw [Fin.sum_univ_two] at h
      let tt : Finset (Fin 2) := t
      let ii : Fin 2 := i
      change 2 * (z 0 + z 1) - 1 + 3 * (∑ i ∈ tt, z i) - 1 + δ ≤ 1/9 at h
      have hl' : z ii ≤ ∑ i ∈ tt, z i := single_le_sum (f := z)
        (fun j _ => (domain_bounds hz j).1) hi
      have hz' : z 0 ≤ z ii := by
        have hf := hz.1.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.zero_le ii))
        simpa only [complete, Fin.snoc_castSucc] using hf
      linarith
  have h0 : complete z 0 = z 0 := by simp [complete]
  have h1 : complete z 1 = z 1 := by
    change complete z (Fin.castSucc 1) = _
    simp only [complete, Fin.snoc_castSucc]
  have h2 : complete z 2 = 1 - z 0 - z 1 := by
    change complete z (Fin.last 2) = _
    rw [complete, Fin.snoc_last, Fin.sum_univ_two]
    ring
  have h3 : ∀ i, complete z i < 1/2 := by
    intro i
    have h := hz.1.monotone (Fin.le_last i)
    change complete z i ≤ complete z 2 at h
    linarith
  have hp (t : ℝ) (ht : t < 37/100) : pair t = 0 := by
    simp [pair,not_le.mpr ht,max_eq_right (show t - 2/5 ≤ 0 by linarith),
      max_eq_right (show t - 9/20 ≤ 0 by linarith)]
  rw [Pi.add_apply, Pi.add_apply, Pi.one_apply, Pi.one_apply,
    fiveMarks, step_small (by decide), fourMarks, step_small (by decide),
    threeMarks, step_small (by decide), twoMarks, add_comm, step_current hz,
    ite_eq_right_of_eq_false _ _ (eq_false hr), oneMark_eq (by decide) hz.2 h3, Fin.sum_univ_three, h0,h1,h2,
    hp (z 0) (by linarith), hp (z 1) (by linarith)]
  ring

end
end AdjacentPair.Shares
