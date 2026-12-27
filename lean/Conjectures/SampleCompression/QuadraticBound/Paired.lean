import Conjectures.SampleCompression.QuadraticBound.Separation
import Conjectures.SampleCompression.QuadraticBound.Contraction

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Paired

open Finset Real SampleCompression.Compactness SampleCompression.Potential
open SampleCompression.MenuSeed SampleCompression.Separation
open SampleCompression.Contraction
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} {S : Sample X} {m n : ℕ}

section Basics

def law {A : Type} [Fintype A] (p : Law A) : Score.Law A := ⟨p.prob, p.nonneg, p.total⟩

def row (h : ↥H) (x : ↥S) : Bool := h.val x.val.1

abbrev Pairs (S : Sample X) (m : ℕ) := Fin m → Bool → ↥S

def matching (P : Finset ↥S) (f : Table S n → ↥H → ↥H) : Prop :=
  (∀ r h, trace P (f r h) = trace P h) ∧
  (∀ r h i, row (f r h) (r i) = row h (r i))

theorem first_matching [Finite X] {rank : (X → Bool) → ℕ}
    (inj : Set.InjOn rank H) (P : Finset ↥S) :
    matching P (first (n := n) inj P) := by
  constructor
  · intro r h
    funext x
    by_cases hx : x ∈ P
    · simp only [trace, truncate, ite_eq_left hx]
      exact first_agrees inj P r h x (mem_union_left _ hx)
    · simp [trace, truncate, hx]
  · intro r h i
    exact first_agrees inj P r h (r i) (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))

theorem matching.restrict {P : Finset ↥S} {f : Table S (n + m) → ↥H → ↥H}
    (hf : matching P f) (r : Table S m) :
    matching P (fun w : Table S n => f (Fin.append w r)) :=
  ⟨fun w h => hf.1 _ h, fun w h i => by
    simpa only [Fin.append_left] using hf.2 (Fin.append w r) h (Fin.castAdd m i)⟩

theorem matching.complete {P : Finset ↥S} {f : Table S (n + m) → ↥H → ↥H}
    (hf : matching P f) (suffix : Table S m → Table S n) :
    matching P (fun r => f (Fin.append (suffix r) r)) :=
  ⟨fun r h => hf.1 _ h, fun r h i => by
    simpa only [Fin.append_right] using
      hf.2 (Fin.append (suffix r) r) h (Fin.natAdd n i)⟩

def slots (m : ℕ) : Fin (2 * m) ≃ Fin m × Bool :=
  Fintype.equivOfCardEq (by simp [Nat.mul_comm])

def flat (w : Pairs S m) : Table S (2 * m) :=
  fun j => w (slots m j).1 (slots m j).2

def pairedTrace (w : Pairs S m) (g : ↥H) := Score.readings w (row g)

variable [Fintype ↥H]

theorem paired_entropy_le (p : Law ↥H) (w : Pairs S m) :
    entropy (push p.prob (pairedTrace w)) ≤ entropy (push p.prob (reading (flat w))) := by
  let restore : (Fin (2 * m) → Bool) → Fin m → Bool → Bool :=
    fun a j b => a ((slots m).symm (j, b))
  have he : restore ∘ (reading (flat w) : ↥H → _) = pairedTrace w := by
    funext g j b
    simp [restore, reading, flat, pairedTrace, Score.readings, row]
  have h := entropy_push (Prices.push_nonneg p.nonneg (reading (flat w))) restore
  rw [push_comp, he] at h
  exact h

def mismatch (q : Law ↥H) (g : ↥H → ↥H) (x : ↥S) : ℝ :=
  ∑ h, q.prob h * (if row (g h) x = row h x then 0 else 1)

def cost (q : Law ↥H) (a : ↥S → ℝ) (g : ↥H → ↥H) : ℝ :=
  ∑ x, a x * mismatch q g x

theorem cost_rows (q : Law ↥H) (a : ↥S → ℝ) (g : ↥H → ↥H) :
    cost q a g = ∑ h, q.prob h *
      ∑ x : ↥S, if (g h).val x.val.1 = h.val x.val.1 then 0 else a x := by
  simp only [cost, mismatch, row, mul_sum, mul_ite, mul_zero, mul_one]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun x _ => ?_
  by_cases e : (g h).val x.val.1 = h.val x.val.1 <;> simp [e, mul_comm]

theorem cost_le_one (q : Law ↥H) (α : Law ↥S) (g : ↥H → ↥H) :
    cost q α.prob g ≤ 1 := by
  rw [cost_rows]
  apply le_trans _ q.total.le
  refine sum_le_sum fun h _ => mul_le_of_le_one_right (q.nonneg h) ?_
  refine le_trans (sum_le_sum fun x _ => ?_) α.total.le
  split
  · exact α.nonneg x
  · exact le_rfl

theorem cost_normalize (q : Law ↥H) (a : ↥S → ℝ) (ha : ∀ x, 0 ≤ a x)
    (g : ↥H → ↥H) :
    mass a * cost q (normLaw a) g = cost q a g := by
  simp only [cost, mul_sum, ← mul_assoc, mass_mul_normLaw ha]

end Basics

section OneStage

variable [Fintype ↥H]

def transition (f : Table S m → ↥H → ↥H) (w : Pairs S m) : Kernel ↥H ↥H :=
  fun h =>
    let g := fun b => f (Score.kept b w) h
    { prob := push (Score.fair (Fin m)).prob g
      nonneg := Prices.push_nonneg (Score.fair (Fin m)).nonneg g
      total := by
        change mass (push _ _) = 1
        rw [mass_push]
        exact (Score.fair (Fin m)).total }

theorem transition_keeps (q : Law ↥H) {P : Finset ↥S} {f : Table S m → ↥H → ↥H}
    (hf : matching P f) (w : Pairs S m) :
    MenuSeed.Retains q (transition f w) (trace P) := by
  intro h g _ hp
  have hne : Score.push (Score.fair (Fin m)) (fun b => f (Score.kept b w) h) g ≠ 0 := hp.ne'
  obtain ⟨b, _, rfl⟩ := Score.push_support _ _ _ hne
  exact hf.1 _ _

theorem transition_movement (q : Law ↥H) (f : Table S m → ↥H → ↥H)
    (w : Pairs S m) (x : ↥S) :
    movement q (transition f w) x =
      avg (Score.fair (Fin m)) (fun b => mismatch q (f (Score.kept b w)) x) := by
  unfold movement avg mismatch
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin m → Bool)))]
  refine sum_congr rfl fun h _ => ?_
  have e := push_sum (Score.fair (Fin m)).prob (fun b => f (Score.kept b w) h)
    (fun g => if row g x = row h x then 0 else 1)
  simp only [transition, row, mul_sum, sum_mul] at e ⊢
  have e2 := congrArg (q.prob h * ·) e
  simp only [mul_sum] at e2
  refine Eq.trans ?_ (Eq.trans e2 ?_)
  · refine sum_congr rfl fun i _ => ?_
    by_cases eq : i.val x.val.1 = h.val x.val.1 <;> simp [eq, mul_comm, mul_assoc, mul_left_comm]
  · refine sum_congr rfl fun i _ => ?_
    by_cases eq : (f (Score.kept i w) h).val x.val.1 = h.val x.val.1 <;> simp [eq, mul_comm, mul_assoc, mul_left_comm]

def chooseRow (f : Table S m → ↥H → ↥H) (h : ↥H) (r : Table S m) :
    Score.Law ↥H := law (atom (f r h))

theorem stage_entropy (f : Table S m → ↥H → ↥H) (w : Pairs S m) (h : ↥H) :
    Score.entropy (Score.tableJoint (chooseRow f h) row w) =
      entropy (push (transition f w h).prob (pairedTrace w)) := by
  have eq : Score.traceMass (Score.tableJoint (chooseRow f h) row w) =
      push (transition f w h).prob (pairedTrace w) := by
    funext z
    change _ = push (push (Score.fair (Fin m)).prob
      (fun b => f (Score.kept b w) h)) (pairedTrace w) z
    rw [push_comp]
    unfold Score.traceMass push mass
    refine sum_congr rfl fun b _ => ?_
    simp only [Score.tableJoint, Score.observed, Score.push, chooseRow, law, atom, cut,
      pairedTrace, Function.comp_apply]
    rw [sum_eq_single (f (Score.kept b w) h)]
    · simp [mul_ite] <;> exact if_congr Iff.rfl rfl rfl
    · intro g _ hg
      simp [hg]
    · simp
  simp only [Score.entropy, eq, entropy]

theorem stage_cost (q : Law ↥H) (α : Law ↥S) (f : Table S m → ↥H → ↥H) :
    (∑ h, q.prob h * Score.expectedRisk (law α) (chooseRow f h) row (row h)) =
      avg (Score.iid (Fin m) (law α)) (fun r => cost q α.prob (f r)) := by
  have err (h : ↥H) (r : Table S m) :
      (∑ g, (chooseRow f h r).prob g * Score.risk (law α) (row h) (row g)) =
        Score.risk (law α) (row h) (row (f r h)) := by
    simp [chooseRow, law, atom, ite_mul]
  simp only [Score.expectedRisk, err, avg, cost_rows, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  refine sum_congr rfl fun h _ => ?_
  simp only [law, Score.risk, row, ite_not, mul_ite, mul_one, mul_zero, mul_sum, mul_left_comm]
  apply sum_congr rfl; intro i _
  by_cases e : (f r h).val i.val.1 = h.val i.val.1 <;> simp [e, mul_comm, mul_assoc, mul_left_comm]

def gamma (q : Law ↥H) (α : Law ↥S) (f : Table S m → ↥H → ↥H) : ℝ :=
  avg (Score.iid (Fin m) (Score.iid Bool (law α))) (fun w =>
    ∑ h, q.prob h * entropy (push (transition f w h).prob (pairedTrace w)))

theorem gamma_lower (q : Law ↥H) (α : Law ↥S) {P : Finset ↥S}
    {f : Table S m → ↥H → ↥H} (hf : matching P f) :
    (m : ℝ) * log 2 *
      avg (Score.iid (Fin m) (law α)) (fun r => cost q α.prob (f r)) ≤ gamma q α f := by
  have paired := Score.averaged_paired_stage (law q) (fun _ => law α) (chooseRow f) row row
    (by
      intro h _ r _ g hg i
      by_cases he : g = f r h
      · rw [he]
        exact hf.2 _ _ _
      · simp [chooseRow, law, atom, he] at hg)
  rw [Fintype.card_fin] at paired
  rw [← stage_cost q α f]
  apply le_trans paired
  unfold Score.condEntropy gamma avg
  simp only [mul_sum, stage_entropy]
  rw [sum_comm]
  simp only [law, mul_left_comm, le_refl]

end OneStage

section Prices

def jointPrice (p : Score.Law (Pairs S m)) (v : Pairs S m → ↥S → ℝ)
    (r : Table S m) (x : ↥S) : ℝ :=
  avg p fun w => avg (Score.fair (Fin m)) fun b =>
    if Score.kept b w = r then v w x else 0

private theorem avg_right {A : Type} [Fintype A] (p : Score.Law A) (f : A → ℝ) (c : ℝ) :
    avg p (fun a => f a * c) = avg p f * c := by
  simp only [avg, sum_mul, mul_assoc]

theorem jointPrice_dot (p : Score.Law (Pairs S m)) (v : Pairs S m → ↥S → ℝ)
    (d : Table S m → ↥S → ℝ) :
    (∑ r, ∑ x, jointPrice p v r x * d r x) =
      avg p (fun w => ∑ x, v w x *
        avg (Score.fair (Fin m)) (fun b => d (Score.kept b w) x)) := by
  have collapse (w : Pairs S m) (b : Fin m → Bool) :
      (∑ r, ∑ x, (if Score.kept b w = r then v w x else 0) * d r x) =
        ∑ x, v w x * d (Score.kept b w) x := by
    rw [sum_comm]
    simp [ite_mul]
  calc
    _ = avg p (fun w => avg (Score.fair (Fin m)) (fun b =>
        ∑ r, ∑ x, (if Score.kept b w = r then v w x else 0) * d r x)) := by
      simp only [jointPrice, avg_sum, avg_right]
    _ = _ := by simp only [collapse, avg_sum, avg_mul]

theorem jointPrice_nonneg (p : Score.Law (Pairs S m)) (v : Pairs S m → ↥S → ℝ)
    (hv : ∀ w x, 0 ≤ v w x) (r : Table S m) (x : ↥S) : 0 ≤ jointPrice p v r x := by
  unfold jointPrice
  refine le_avg _ fun w => le_avg _ fun _ => ?_
  split
  · exact hv w x
  · exact le_rfl

theorem jointPrice_mass (p : Score.Law (Pairs S m)) (v : Pairs S m → ↥S → ℝ)
    {B : ℝ} (h : ∀ w, (∑ x, v w x) ≤ B) : (∑ r, mass (jointPrice p v r)) ≤ B := by
  have id := jointPrice_dot p v (fun _ _ => 1)
  simp only [mul_one, avg_const] at id
  exact id.trans_le (avg_le p h)

theorem block_prices [Fintype ↥H] {q : Law ↥H} {P : Finset ↥S}
    {D L : ℝ} (hd : 0 < D) (no : NoTest q P (2 * m) D L) (α : Law ↥S) :
    ∃ z : Table S m → ↥S → ℝ, (∀ r x, 0 ≤ z r x) ∧ (∑ r, mass (z r)) ≤ L * D ∧
      ∀ f : Table S m → ↥H → ↥H, matching P f →
        (m : ℝ) * log 2 *
          avg (Score.iid (Fin m) (law α)) (fun r => cost q α.prob (f r)) ≤
          L + ∑ r, cost q (z r) (f r) := by
  obtain ⟨v, hv⟩ := table_prices hd no
  let p := Score.iid (Fin m) (Score.iid Bool (law α))
  let V : Pairs S m → ↥S → ℝ := fun w => v (flat w)
  refine ⟨jointPrice p V, jointPrice_nonneg _ _ (fun w => (hv (flat w)).1),
    jointPrice_mass _ _ (fun w => (hv (flat w)).2.1), ?_⟩
  intro f hf
  apply (gamma_lower q α hf).trans
  have upper (w : Pairs S m) :
      (∑ h, q.prob h * entropy (push (transition f w h).prob (pairedTrace w))) ≤
        L + ∑ x, V w x * movement q (transition f w) x := by
    have h₁ := sum_le_sum (s := univ) fun h _ =>
      mul_le_mul_of_nonneg_left (paired_entropy_le (transition f w h) w) (q.nonneg h)
    apply (h₁.trans ((hv (flat w)).2.2 _ (transition_keeps q hf w))).trans
    exact add_le_add le_rfl (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (sub_le_self _ (by positivity)) ((hv (flat w)).1 x))
  have h₂ := avg_le_avg p upper
  rw [avg_add, avg_const] at h₂
  apply h₂.trans
  have dot := jointPrice_dot p V (fun r x => mismatch q (f r) x)
  simp only [cost, dot, transition_movement, le_refl]

end Prices

section Recursion

variable [Fintype ↥H]

theorem weighted_suffix (q : Law ↥H) (α : Law ↥S) (f : Table S n → ↥H → ↥H)
    {M T : ℝ} (select : ∀ β : Law ↥S, ∃ w, M * cost q β.prob (f w) ≤ T)
    (z : ↥S → ℝ) (hz : ∀ x, 0 ≤ z x) :
    ∃ w, M * cost q z (f w) ≤ mass z * T := by
  rcases (mass_nonneg hz).eq_or_lt with hzero | hp
  · obtain ⟨w, _⟩ := select α
    refine ⟨w, ?_⟩
    rw [← cost_normalize q z hz, ← hzero, zero_mul, mul_zero, zero_mul]
  · obtain ⟨w, hw⟩ := select (normalized z hz hp)
    refine ⟨w, ?_⟩
    rw [← cost_normalize q z hz, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hw hp.le

def budget (M L : ℝ) (n : ℕ) : ℝ := 2 * L + M / 2 ^ n

theorem budget_step (M L : ℝ) (n : ℕ) :
    L + (1 / 2) * budget M L n = budget M L (n + 1) := by
  unfold budget
  rw [pow_succ]
  ring

private theorem exists_le_avg {A : Type} [Fintype A] (p : Score.Law A) (f : A → ℝ) :
    ∃ a, f a ≤ avg p f := by
  obtain ⟨a, _, h⟩ := exists_ge_avg p (fun a => -f a)
  exact ⟨a, by simpa [avg, mul_neg, sum_neg_distrib] using h⟩

private theorem pay_stage {A : Type} [Fintype A]
    (p : Score.Law A) (c b z : A → ℝ)
    {M D L : ℝ} {n : ℕ} (hM : 0 < M) (hL : 0 ≤ L)
    (hscale : 2 * (L * D) ≤ M)
    (hmass : (∑ r, z r) ≤ L * D)
    (hstep : M * avg p c ≤ L + ∑ r, b r)
    (hrec : ∀ r, M * b r ≤ z r * budget M L n) :
    ∃ r, M * c r ≤ budget M L (n + 1) := by
  have hT : 0 ≤ budget M L n := by unfold budget; positivity
  have hz : (∑ r, z r) ≤ M / 2 := by linarith only [hscale, hmass]
  have bound := sum_le_sum (s := univ) fun r _ => hrec r
  rw [← mul_sum, ← sum_mul] at bound
  have spend : (∑ r, b r) ≤ 1 / 2 * budget M L n := by
    apply le_of_mul_le_mul_left _ hM
    exact (bound.trans (mul_le_mul_of_nonneg_right hz hT)).trans_eq (by ring)
  obtain ⟨r, hr⟩ := exists_le_avg p c
  exact ⟨r, (mul_le_mul_of_nonneg_left hr hM.le).trans
    (hstep.trans ((add_le_add le_rfl spend).trans_eq (budget_step _ _ _)))⟩

theorem recursive_list {q : Law ↥H} {P : Finset ↥S}
    {D L : ℝ} (hd : 0 < D) (no : NoTest q P (2 * m) D L)
    (hL : 0 ≤ L) (hm : 0 < (m : ℝ) * log 2)
    (hscale : 2 * (L * D) ≤ (m : ℝ) * log 2)
    (n : ℕ) (f : Table S (m * n) → ↥H → ↥H) (hf : matching P f)
    (α : Law ↥S) :
    ∃ w, (m : ℝ) * log 2 * cost q α.prob (f w) ≤ budget ((m : ℝ) * log 2) L n := by
  induction n generalizing α with
  | zero =>
    let w : Table S (m * 0) := Fin.elim0
    refine ⟨w, ?_⟩
    have hc := mul_le_mul_of_nonneg_left (cost_le_one q α (f w)) hm.le
    simp only [budget, pow_zero, div_one]
    linarith only [hc, hL]
  | succ n ih =>
    obtain ⟨z, hz, hmass, step⟩ := block_prices hd no α
    let M := (m : ℝ) * log 2
    have get (r : Table S m) : ∃ w : Table S (m * n),
        M * cost q (z r) (f (Fin.append w r)) ≤ mass (z r) * budget M L n :=
      weighted_suffix q α (fun w => f (Fin.append w r)) (ih _ (hf.restrict r)) (z r) (hz r)
    let suffix := fun r => (get r).choose
    let g := fun r => f (Fin.append (suffix r) r)
    have hrec : ∀ r, M * cost q (z r) (g r) ≤ mass (z r) * budget M L n :=
      fun r => (get r).choose_spec
    obtain ⟨r, hr⟩ := pay_stage (Score.iid (Fin m) (law α))
      (fun r => cost q α.prob (g r)) (fun r => cost q (z r) (g r)) (fun r => mass (z r))
      hm hL hscale hmass (step g (hf.complete suffix)) hrec
    exact ⟨Fin.append (suffix r) r, hr⟩

end Recursion

section Terminal

variable [Finite X] [Fintype ↥H] {q : Law ↥H} {P : Finset ↥S}
variable {rank : (X → Bool) → ℕ} (inj : Set.InjOn rank H)

theorem weighted_of_budget {D L ε : ℝ} (hd : 0 < D)
    (no : NoTest q P (2 * m) D L) (hL : log 2 ≤ L)
    (hscale : 2 * (L * D) ≤ (m : ℝ) * log 2)
    (hlength : m ≤ 2 ^ n) (hε : 3 * L ≤ ε * ((m : ℝ) * log 2)) :
    Weighted inj P q (m * n) ε := by
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have hl := hlog.trans_le hL
  have hm : 0 < (m : ℝ) * log 2 := lt_of_lt_of_le (by positivity) hscale
  have hlen : (m : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hlength
  have tail : (m : ℝ) * log 2 / 2 ^ n ≤ log 2 := by
    rw [div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n), mul_comm (log 2)]
    exact mul_le_mul_of_nonneg_right hlen hlog.le
  intro α
  obtain ⟨w, hw⟩ := recursive_list hd no hl.le hm hscale n _ (first_matching inj P) α
  refine ⟨w, ?_⟩
  rw [← cost_rows]
  apply le_of_mul_le_mul_left _ hm
  unfold budget at hw
  linarith only [hw, tail, hL, hε]

def blockSize (C D : ℝ) : ℕ := ⌈C * D * log D⌉₊

def stages (m : ℕ) : ℕ := 1 + Nat.clog 2 (2 * m)

theorem stages_enough (m : ℕ) : m ≤ 2 ^ stages m := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (2 * m)
  unfold stages
  rw [pow_add, pow_one]
  omega

theorem block_size_budget {ζ C D : ℝ} (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (hC : 4 / (ζ * log 2) ≤ C) (hd : 2 ≤ D) :
    2 * (log D * D) ≤ (blockSize C D : ℝ) * log 2 ∧
    3 * log D ≤ ζ / D * ((blockSize C D : ℝ) * log 2) := by
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have hd' : 0 < D := by linarith only [hd]
  have hL : 0 < log D := Real.log_pos (by linarith only [hd])
  have h1 := (div_le_iff₀ (mul_pos hz hlog)).mp hC
  have h2 : C * D * log D ≤ (blockSize C D : ℝ) := Nat.le_ceil _
  have h3 : 4 * (log D * D) ≤ ζ * ((blockSize C D : ℝ) * log 2) := by
    calc
      _ ≤ C * (ζ * log 2) * (log D * D) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hL.le hd'.le)
      _ = ζ * ((C * D * log D) * log 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hlog.le) hz.le
  constructor
  · have h4 := mul_le_of_le_one_left
      (mul_nonneg (Nat.cast_nonneg (blockSize C D)) hlog.le) hz'
    linarith only [h3, h4, mul_pos hL hd']
  · rw [div_mul_eq_mul_div, le_div_iff₀ hd']
    linarith only [h3, mul_pos hL hd']

theorem paired_weighted {ζ C D : ℝ} (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (hC : 4 / (ζ * log 2) ≤ C) (hd : 2 ≤ D)
    (no : NoTest q P (2 * blockSize C D) D (log D)) :
    Weighted inj P q (blockSize C D * stages (blockSize C D)) (ζ / D) := by
  obtain ⟨hscale, hε⟩ := block_size_budget hz hz' hC hd
  exact weighted_of_budget inj (by linarith only [hd]) no
    (Real.log_le_log (by norm_num) hd) hscale (stages_enough _) hε

theorem paired_loads {ζ C D : ℝ} (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (hC : 4 / (ζ * log 2) ≤ C) (hd : 2 ≤ D) (hn : S.Nonempty)
    (no : NoTest q P (2 * blockSize C D) D (log D)) :
    ∃ mixLaw : Law (Table S (blockSize C D * stages (blockSize C D))),
      Loads inj P q mixLaw (ζ / D) :=
  weighted_to_load0 inj P q hn (paired_weighted inj hz hz' hC hd no)

theorem block_upper {C D : ℝ} (hc : 0 ≤ C) (hd : 2 ≤ D) :
    (blockSize C D : ℝ) ≤ (C + 1) * D * log D := by
  have hd' : 0 < D := by linarith only [hd]
  have lb : 1 / 2 ≤ log 2 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at ht
    linarith only [ht]
  have hL : 1 / 2 ≤ log D := lb.trans (Real.log_le_log (by norm_num) hd)
  have h : 1 ≤ D * log D := by
    linarith only [mul_le_mul hd hL (by norm_num) hd'.le]
  have h₁ : 0 < log D := by linarith only [hL]
  unfold blockSize
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ C * D * log D), h]

theorem stages_upper {D : ℝ} (hd : 2 ≤ D) (hsize : 2 * (m : ℝ) ≤ D ^ 3) :
    (stages m : ℝ) ≤ 5 * log D / log 2 := by
  have hd' : 0 < D := by linarith only [hd]
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  have hL := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hd
  have hl := h₂.trans_le hL
  let N := ⌈3 * log D / log 2⌉₊
  have hN : 3 * log D ≤ (N : ℝ) * log 2 :=
    (div_le_iff₀ h₂).mp (Nat.le_ceil _)
  have hpow : D ^ 3 ≤ (2 : ℝ) ^ N := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    norm_num
    exact hN
  have hclog : Nat.clog 2 (2 * m) ≤ N :=
    Nat.clog_le_of_le_pow (by exact_mod_cast hsize.trans hpow)
  have hr : (stages m : ℝ) ≤ 1 + (N : ℝ) := by
    unfold stages
    exact_mod_cast Nat.add_le_add_left hclog 1
  have hs : (N : ℝ) < 3 * log D / log 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hs' : ((N : ℝ) - 1) * log 2 < 3 * log D :=
    (lt_div_iff₀ h₂).mp (by linarith only [hs])
  exact (le_div_iff₀ h₂).mpr (by
    linarith only [hs', hL, mul_le_mul_of_nonneg_right hr h₂.le])

theorem paired_lengths {C D : ℝ} (hc : 0 ≤ C) (hd : 2 ≤ D) (hlarge : 2 * (C + 1) ≤ D) :
    ((2 * blockSize C D : ℕ) : ℝ) ≤ 2 * (C + 1) * D * log D ∧
    ((blockSize C D * stages (blockSize C D) : ℕ) : ℝ) ≤
      (5 * (C + 1) / log 2) * D * (log D) ^ 2 := by
  have hd' : 0 < D := by linarith only [hd]
  have hl : 0 < log D := Real.log_pos (by linarith only [hd])
  have hm := block_upper hc hd
  have h3 : 2 * (blockSize C D : ℝ) ≤ D ^ 3 := by
    have hu : log D ≤ D := by linarith only [Real.log_le_sub_one_of_pos hd']
    calc
      _ ≤ 2 * (C + 1) * (D * log D) := by linarith only [hm]
      _ ≤ D * (D * D) :=
        mul_le_mul hlarge (mul_le_mul_of_nonneg_left hu hd'.le) (by positivity) hd'.le
      _ = _ := by ring
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]
  constructor
  · linarith only [hm]
  · refine (mul_le_mul hm (stages_upper hd h3) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    ring

end Terminal

end SampleCompression.Paired
