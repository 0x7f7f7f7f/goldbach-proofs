import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesMass

/-! A bounded pointwise limit of scores can be used with a strict cost inequality.
The conclusion always supplies a finite list of rational rectangles. -/
namespace AdjacentPair.Shares
open Filter Finset MeasureTheory
open scoped Classical Topology
noncomputable section

abbrev Weight := (k : ℕ) → (Fin k → ℝ) → ℝ

def Bounded (f : Weight) : Prop :=
  ∀ k, Measurable (f k) ∧ ∃ C : ℝ, ∀ x, |f k x| ≤ C

def charge (f : Weight) : ℝ :=
  ∑ d ∈ Icc 1 7, ∫ z in domain (1/9) d, |f (d+1) (complete z)| / ∏ i, complete z i

def correction (cs : List Column) : Weight :=
  fun _ x => score cs x - 1

/-- Approximation relative to every fixed bounded measurable background. -/
def Realizable (f : Weight) : Prop :=
  Bounded f ∧ ∀ g : Weight, Bounded g → charge (f + g) < 1 →
    ∃ (cs : List Column) (δ : ℝ), 0 < δ ∧ (∀ c ∈ cs, admitted δ c) ∧
      charge (correction cs + g) < 1

theorem Bounded.add {f g : Weight} (hf : Bounded f) (hg : Bounded g) :
    Bounded (f + g) := by
  intro k
  obtain ⟨hm,C,hC⟩ := hf k
  obtain ⟨hn,D,hD⟩ := hg k
  exact ⟨hm.add hn,C + D,fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem bounded_const (a : ℝ) : Bounded (fun _ _ => a) :=
  fun _ => ⟨measurable_const,|a|,fun _ => le_rfl⟩

theorem bounded_correction (cs : List Column) : Bounded (correction cs) := by
  intro k
  obtain ⟨C,_,hC⟩ := score_bound cs k
  exact ⟨(measurable_score cs).sub measurable_const,C+|1|,
    fun x => (abs_sub _ _).trans (add_le_add (hC x) le_rfl)⟩

theorem correction_append (cs ds : List Column) :
    correction (cs ++ ds) = correction cs + correction ds := by
  funext k x
  simp [correction, score]

theorem realizable_correction {cs : List Column} {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ c ∈ cs, admitted δ c) : Realizable (correction cs) :=
  ⟨bounded_correction _, fun _ _ h => ⟨cs,δ,hδ,hc,h⟩⟩

theorem realizable_zero : Realizable 0 := by
  rw [show (0 : Weight) = correction [] by funext k x; simp [correction, score_nil]]
  exact realizable_correction (δ := 1) zero_lt_one (by simp)

theorem Realizable.add {f g : Weight} (hf : Realizable f) (hg : Realizable g) :
    Realizable (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro v hv h
  rw [add_assoc] at h
  obtain ⟨cs, δ, hδ, hc, hc'⟩ := hf.2 (g+v) (hg.1.add hv) h
  rw [add_left_comm] at hc'
  obtain ⟨ds, ε, hε, hd, hd'⟩ := hg.2 (correction cs + v) ((bounded_correction _).add hv) hc'
  refine ⟨ds ++ cs, min ε δ, lt_min hε hδ, ?_, ?_⟩
  · intro c hmem
    rcases List.mem_append.mp hmem with h' | h'
    · exact admitted_mono (min_le_left _ _) (hd c h')
    · exact admitted_mono (min_le_right _ _) (hc c h')
  · rw [correction_append, add_assoc]
    exact hd'

theorem charge_tendsto {F : ℕ → Weight} {f : Weight}
    (hm : ∀ m, Bounded (F m))
    (hb : ∀ k, ∃ C : ℝ, ∀ m x, |F m k x| ≤ C)
    (ht : ∀ k x, Tendsto (fun m => F m k x) atTop (𝓝 (f k x))) :
    Tendsto (fun m => charge (F m)) atTop (𝓝 (charge f)) := by
  unfold charge
  refine tendsto_finsetSum _ fun d _ => ?_
  obtain ⟨C, hC⟩ := hb (d+1)
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have hs : (0:ℝ) < 1/9 := by norm_num
  refine tendsto_integral_of_dominated_convergence (fun _ => C / (1/9)^(d+1)) ?_
    (integrableOn_const (volume_domain_ne_top hs.le d)) ?_ ?_
  · intro m
    apply Measurable.aestronglyMeasurable
    refine (((hm m (d+1)).1.comp continuous_complete.measurable).abs.div ?_)
    exact Finset.measurable_fun_prod _ fun i _ =>
      ((continuous_apply i).comp continuous_complete).measurable
  · intro m
    filter_upwards [ae_restrict_mem (measurableSet_domain (1/9) d)] with z hz
    have hp := pow_pos hs (d+1)
    rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos (hp.trans_le (prod_lower hs hz))]
    exact div_le_div₀ hc (hC _ _) hp (prod_lower hs hz)
  · exact Eventually.of_forall fun z => (ht (d+1) (complete z)).abs.div_const _

theorem realizable_limit {F : ℕ → Weight} {f : Weight}
    (hf : ∀ m, Realizable (F m))
    (hb : ∀ k, ∃ C : ℝ, ∀ m x, |F m k x| ≤ C)
    (ht : ∀ k x, Tendsto (fun m => F m k x) atTop (𝓝 (f k x))) :
    Realizable f := by
  constructor
  · intro k
    obtain ⟨C,hC⟩ := hb k
    refine ⟨measurable_of_tendsto_metrizable (f := fun m => F m k)
      (fun m => ((hf m).1 k).1) (tendsto_pi_nhds.mpr (ht k)), C, ?_⟩
    exact fun x => le_of_tendsto (ht k x).abs (Eventually.of_forall fun m => hC m x)
  · intro g hg h
    have hlim : Tendsto (fun m => charge (F m + g)) atTop (𝓝 (charge (f+g))) := by
      refine charge_tendsto (fun m => (hf m).1.add hg) ?_ (fun k x => (ht k x).add_const _)
      intro k
      obtain ⟨C,hC⟩ := hb k
      obtain ⟨D,hD⟩ := (hg k).2
      exact ⟨C+D, fun m x => (abs_add_le _ _).trans (add_le_add (hC m x) (hD x))⟩
    obtain ⟨m,hm⟩ := (hlim.eventually (gt_mem_nhds h)).exists
    exact (hf m).2 g hg hm

theorem witness_of_charge {f : Weight} (hf : Realizable f)
    (h : charge (f + 1) < 1) : Witness := by
  obtain ⟨cs,δ,hδ,hc,hcost⟩ := hf.2 1 (bounded_const 1) h
  apply witness_of_endpoint cs hδ hc
  simpa [charge, mass, correction] using hcost

variable {n : ℕ}

def lift (f : (Fin n → ℝ) → ℝ) : Weight := fun k x =>
  if n < k then ∑ t : Fin n ↪o Fin k, f (x ∘ t) else 0

/-- Any real multiple can be inserted before lifting to all possible marked positions. -/
def Local (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ a : ℝ, Realizable (lift (fun x => a * f x))

theorem Local.realize {f : (Fin n → ℝ) → ℝ} (h : Local f) :
    Realizable (lift f) := by simpa using h 1

theorem local_zero : Local (n := n) (fun _ => 0) := by
  intro a
  convert realizable_zero using 1
  funext k x
  simp [lift]

theorem local_box {c : Column} {δ : ℝ} (hp : 0 < δ) (hc : admitted δ c) :
    Local ({x | c.contains x}.indicator (fun _ => (1:ℝ))) := by
  intro a
  let c' := {c with price := a}
  have hr := realizable_correction (cs := [c']) hp (by simp; exact hc)
  convert hr using 1
  funext k x
  by_cases h : c.n < k
  · simp only [lift, correction, score_cons, score_nil, add_sub_cancel_right, marks, c',
      h, ite_true, true_and, Set.indicator, Set.mem_ofPred_eq, Finset.mul_sum, Column.contains]
    refine sum_congr rfl fun t _ => ?_
    congr 2
  · simp [lift, correction, score, marks, c', h]

theorem Local.add {f g : (Fin n → ℝ) → ℝ} (hf : Local f) (hg : Local g) :
    Local (fun x => f x + g x) := by
  intro a
  convert (hf a).add (hg a) using 1
  funext k x
  by_cases h : n < k <;> simp [lift,h, mul_add, Finset.sum_add_distrib]

theorem Local.mul {f : (Fin n → ℝ) → ℝ} (hf : Local f) (a : ℝ) :
    Local (fun x => a * f x) := by
  intro b
  simpa only [mul_assoc] using hf (b*a)

theorem Local.sub {f g : (Fin n → ℝ) → ℝ} (hf : Local f) (hg : Local g) :
    Local (fun x => f x - g x) := by simpa [sub_eq_add_neg] using hf.add (hg.mul (-1))

theorem local_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ}
    (hf : ∀ i ∈ s, Local (f i)) : Local (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (local_zero (n := n))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem local_limit {F : ℕ → (Fin n → ℝ) → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : ∀ m, Local (F m)) {C : ℝ}
    (hb : ∀ m x, |F m x| ≤ C)
    (ht : ∀ x, Tendsto (fun m => F m x) atTop (𝓝 (f x))) : Local f := by
  intro a
  refine realizable_limit (fun m => hf m a) ?_ ?_
  · intro k
    have hc : 0 ≤ C := (abs_nonneg _).trans (hb 0 0)
    refine ⟨∑ _t : Fin n ↪o Fin k, |a| * C, ?_⟩
    intro m x
    unfold lift
    split
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro t _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb m _) (abs_nonneg a)
    · rw [abs_zero]
      exact sum_nonneg fun _ _ => mul_nonneg (abs_nonneg a) hc
  · intro k x
    by_cases h : n < k
    · simp only [lift, h, ite_true]
      exact tendsto_finsetSum _ fun t _ => (ht (x ∘ t)).const_mul a
    · simpa only [lift, h, ite_false] using
        (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))

end
end AdjacentPair.Shares
