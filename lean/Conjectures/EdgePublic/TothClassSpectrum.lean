import Mathlib

/-!
## The transposition sum on class functions

The normalization and eigenvalue are those of §17.1, formula (64), in
EDGE-Public, Tóth cycles on periodic lattices, revision 31ec557648be,
papers/toth-cycles-periodic-lattices/paper.md.

We use an elementary triangularization. A coloring fixed by a permutation
is constant along its cycles. Recoloring a single vertex relates the counts
at two adjacent color contents. The strictly increasing statistic for these
moves is the sum of squares of the color multiplicities. Self-adjointness
then turns the triangular family into an orthogonal eigenbasis.
-/

noncomputable section

open scoped Classical RealInnerProductSpace
open Finset Equiv

namespace ClassSpectrum

abbrev G (n : ℕ) := Perm (Fin n)
abbrev Word (n : ℕ) := Fin n → Fin n
abbrev Profile (n : ℕ) := Fin n → ℕ
abbrev Shape (n : ℕ) := {a : Profile n // Antitone a ∧ ∑ i, a i = n}

variable {n : ℕ}

def score (b : Profile n) := ∑ i, b i ^ 2

def content (w : Word n) (r : Fin n) : ℕ := #{i | w i = r}

def wt (p : Prop) : ℝ := if p then 1 else 0

def fixed (b : Profile n) (σ : G n) (w : Word n) : Prop :=
  content w = b ∧ w ∘ σ = w

def rows (b : Profile n) (σ : G n) := ∑ w, wt (fixed b σ w)

lemma content_sum (w : Word n) (r : Fin n) :
    content w r = ∑ i, if w i = r then 1 else 0 := by
  simp [content]

lemma wt_sum (w : Word n) (r : Fin n) : ∑ i, wt (w i = r) = (content w r : ℝ) := by
  rw [content_sum, Nat.cast_sum]
  exact sum_congr rfl fun i _ => by by_cases h : w i = r <;> simp [wt, h]

lemma mass (w : Word n) : ∑ r, content w r = n := by
  simp only [content_sum]
  rw [sum_comm]
  simp

lemma content_right (w : Word n) (τ : G n) : content (w ∘ τ) = content w := by
  funext r
  simp only [content_sum, Function.comp_apply]
  exact Equiv.sum_comp τ (fun i => if w i = r then 1 else 0)

lemma content_left (w : Word n) (τ : G n) : content (τ ∘ w) = content w ∘ τ.symm := by
  funext r
  simp only [content_sum, Function.comp_apply, ← Equiv.eq_symm_apply]

lemma rows_perm (b : Profile n) (τ : G n) : rows (b ∘ τ) = rows b := by
  funext σ
  unfold rows
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) τ) _ _ fun w => ?_
  change wt (fixed (b ∘ τ) σ w) = wt (fixed b σ (τ ∘ w))
  have h : (τ ∘ w) ∘ σ = τ ∘ w ↔ w ∘ σ = w :=
    ⟨fun h => funext fun i => τ.injective (congrFun h i),
     fun h => congrArg (τ ∘ ·) h⟩
  have h' : content w ∘ τ.symm = b ↔ content w = b ∘ τ := by
    constructor
    · intro he
      funext r
      simpa using congrFun he (τ r)
    · intro he
      funext r
      simp [he]
  simp only [fixed, content_left, h, h']

lemma rows_central (b : Profile n) (σ τ : G n) :
    rows b (τ*σ*τ⁻¹) = rows b σ := by
  unfold rows
  refine Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl _)) _ _ fun w => ?_
  change wt (fixed b (τ*σ*τ⁻¹) w) = wt (fixed b σ (w ∘ τ))
  have h : w ∘ (τ*σ*τ⁻¹ : G n) = w ↔ (w ∘ τ) ∘ σ = w ∘ τ := by
    constructor
    · intro he
      funext i
      simpa using congrFun he (τ i)
    · intro he
      funext i
      simpa using congrFun he (τ⁻¹ i)
  simp only [fixed, content_right, h]

def defect (b : Profile n) (σ : G n) (w : Word n) (i j : Fin n) : Prop :=
  content w = b ∧ w ∘ σ = w ∘ swap i j

def edge (b : Profile n) (r s : Fin n) (σ : G n) :=
  ∑ w, ∑ i, ∑ j, wt (defect b σ w i j ∧ w i = s ∧ w j = r)

lemma edge_symm (b : Profile n) (r s : Fin n) : edge b r s = edge b s r := by
  funext σ
  unfold edge
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [defect, defect, swap_comm i j, show (w j = s ∧ w i = r) ↔ (w i = r ∧ w j = s) from and_comm]

lemma fixed_swap (b : Profile n) (σ : G n) (w : Word n) (i j : Fin n) :
    fixed b (σ * swap i j) w ↔ defect b σ w i j := by
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext k
    simpa using congrFun h (swap i j k)
  · intro h
    funext k
    simpa using congrFun h (swap i j k)

lemma edge_diag (b : Profile n) (s : Fin n) (σ : G n) :
    edge b s s σ = (b s : ℝ)^2 * rows b σ := by
  unfold edge rows
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have he (i j : Fin n) : (defect b σ w i j ∧ w i = s ∧ w j = s) ↔
      (fixed b σ w ∧ w i = s ∧ w j = s) := by
    by_cases hi : w i = s <;> by_cases hj : w j = s
    · have hw : w ∘ swap i j = w := by
        funext k
        by_cases h : k = i
        · simp [h, hi, hj]
        by_cases h' : k = j
        · simp [h', hi, hj]
        simp [swap_apply_of_ne_of_ne h h']
      simp only [defect, fixed, hw]
    all_goals simp [*]
  simp only [he]
  by_cases h : fixed b σ w
  · have hw : ∑ i, wt (w i = s) = (b s : ℝ) := by rw [wt_sum, h.1]
    have hd (i j : Fin n) : wt (fixed b σ w ∧ w i = s ∧ w j = s) =
        wt (w i = s) * wt (w j = s) := by
      by_cases hi : w i = s <;> simp [wt, h, hi]
    simp only [hd, ← mul_sum, ← sum_mul, hw, sq, show wt (fixed b σ w) = 1 by simp [wt, h],
      mul_one]
  · simp [wt, h]

lemma endpoints (b : Profile n) (σ : G n) :
    (∑ r, ∑ s, edge b r s σ) = ∑ i, ∑ j, rows b (σ * swap i j) := by
  unfold edge rows
  have hcomm {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
      ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
    rw [sum_comm (s := (univ : Finset γ))]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [hcomm (fun i j w => wt (fixed b (σ * swap i j) w))]
  rw [hcomm (fun r s w => ∑ i, ∑ j, wt (defect b σ w i j ∧ w i = s ∧ w j = r))]
  refine sum_congr rfl fun w _ => ?_
  rw [hcomm (fun r s i => ∑ j, wt (defect b σ w i j ∧ w i = s ∧ w j = r))]
  refine sum_congr rfl fun i _ => ?_
  rw [hcomm (fun r s j => wt (defect b σ w i j ∧ w i = s ∧ w j = r))]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : defect b σ w i j
  · have he (r s) : wt (defect b σ w i j ∧ w i = s ∧ w j = r) =
        if w i = s then wt (w j = r) else 0 := by
      by_cases hs : w i = s <;> simp [wt, hs, h]
    simp only [he]
    simp [wt, fixed_swap, h]
    rw [sum_eq_single (w j)]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  · simp [wt, fixed_swap, h]

/-! Mark two successive recolorings. Moving the first one across the
permutation gives a mark in the adjacent content. -/

def raise (b : Profile n) (r s : Fin n) : Profile n :=
  fun i => if i = r then b i + 1 else if i = s then b i - 1 else b i

lemma content_update (w : Word n) {r s : Fin n} (hrs : r ≠ s)
    {i : Fin n} (hi : w i = s) : content (Function.update w i r) = raise (content w) r s := by
  funext k
  have h : content (Function.update w i r) k + (if s = k then 1 else 0) =
      content w k + (if r = k then 1 else 0) := by
    rw [content_sum, content_sum, ← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ (fun j => if w j = k then (1:ℕ) else 0) (mem_univ i)]
    have he : ∑ j ∈ univ.erase i, (if Function.update w i r j = k then 1 else 0 : ℕ) =
        ∑ j ∈ univ.erase i, (if w j = k then 1 else 0 : ℕ) :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [he, hi, Function.update_self]
    omega
  by_cases hr : k = r
  · subst k
    simpa [raise, Ne.symm hrs] using h
  by_cases hs : k = s
  · subst k
    simp [hrs] at h
    simp only [raise, hr, ite_false, ite_true]
    omega
  simpa [raise, hr, hs, Ne.symm hr, Ne.symm hs] using h

lemma raise_inverse {b : Profile n} {r s : Fin n} (hrs : r ≠ s) (hs : 0 < b s) :
    raise (raise b r s) s r = b := by
  funext i
  by_cases hi : i = s
  · subst i
    simp [raise, Ne.symm hrs, Nat.sub_add_cancel hs]
  by_cases hj : i = r
  · subst i
    simp [raise, hrs]
  simp [raise, hi, hj]

def marked (b : Profile n) (r s : Fin n) (σ : G n) (w : Word n) (i j : Fin n) : Prop :=
  content w = b ∧ w i = s ∧ Function.update w i r j = r ∧
    w ∘ σ = Function.update (Function.update w i r) j s

def markedSet (b : Profile n) (r s : Fin n) (σ : G n) :=
  univ.filter fun z : Word n × Fin n × Fin n => marked b r s σ z.1 z.2.1 z.2.2

def markedCount (b : Profile n) (r s : Fin n) (σ : G n) : ℝ :=
  (markedSet b r s σ).card

lemma mark_move_le (b : Profile n) {r s : Fin n} (hrs : r ≠ s) (σ : G n) :
    markedCount b r s σ ≤ markedCount (raise b r s) s r σ := by
  let shift := fun z : Word n × Fin n × Fin n =>
    (Function.update z.1 z.2.1 r, z.2.2, σ.symm z.2.1)
  let back := fun z : Word n × Fin n × Fin n =>
    (Function.update z.1 (σ z.2.2) s, σ z.2.2, z.2.1)
  have hback : Set.LeftInvOn back shift ↑(markedSet b r s σ) := by
    rintro ⟨w,i,j⟩ hz
    have hi : w i = s := (mem_filter.mp hz).2.2.1
    simp only [back, shift, Equiv.apply_symm_apply, Function.update_idem]
    rw [← hi, Function.update_eq_self]
  have hmap : Set.MapsTo shift ↑(markedSet b r s σ) ↑(markedSet (raise b r s) s r σ) := by
    rintro ⟨w,i,j⟩ hz
    obtain ⟨hw,hi,hj,he⟩ := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change marked (raise b r s) s r σ (Function.update w i r) j (σ.symm i)
    dsimp only at hw hi hj he
    refine ⟨by rw [content_update w hrs hi, hw], hj, ?_, ?_⟩
    · rw [← he, Function.comp_apply, Equiv.apply_symm_apply, hi]
    · rw [← he, Function.update_comp_equiv]
  exact Nat.cast_le.mpr (card_le_card_of_injOn shift hmap hback.injOn)

lemma mark_move {b : Profile n} {r s : Fin n} (hrs : r ≠ s) (hs : 0 < b s) (σ : G n) :
    markedCount b r s σ = markedCount (raise b r s) s r σ := by
  apply le_antisymm (mark_move_le b hrs σ)
  have h := mark_move_le (raise b r s) (Ne.symm hrs) σ
  rwa [raise_inverse hrs hs] at h

lemma mark_weight (b : Profile n) {r s : Fin n} (hrs : r ≠ s) (σ : G n) (w : Word n)
    (i j : Fin n) :
    wt (marked b r s σ w i j) = wt (defect b σ w i j ∧ w i = s ∧ w j = r) +
      (if i = j then wt (fixed b σ w ∧ w i = s) else 0) := by
  by_cases hi : w i = s
  · by_cases hij : i = j
    · subst j
      have h : Function.update (Function.update w i r) i s = w := by
        rw [Function.update_idem, ← hi, Function.update_eq_self]
      simp [marked, h, wt, fixed, hi, Ne.symm hrs]
    · rw [ite_eq_right hij, add_zero]
      by_cases hj : w j = r
      · have h : Function.update (Function.update w i r) j s = w ∘ swap i j := by
          funext k
          by_cases hki : k = i
          · simp [hki, hij, hj]
          by_cases hkj : k = j
          · simp [hkj, hi]
          simp [hki, hkj, swap_apply_of_ne_of_ne hki hkj]
        simp [marked, defect, hi, hj, h, Ne.symm hij]
      · simp [marked, Ne.symm hij, hj, wt]
  · simp [wt, hi, marked]

lemma mark_eq (b : Profile n) {r s : Fin n} (hrs : r ≠ s) (σ : G n) :
    markedCount b r s σ = edge b r s σ + b s * rows b σ := by
  have h : markedCount b r s σ =
      ∑ z : Word n × Fin n × Fin n, wt (marked b r s σ z.1 z.2.1 z.2.2) := by
    unfold markedCount markedSet wt
    rw [sum_boole]
  rw [h]
  simp only [Fintype.sum_prod_type, mark_weight b hrs, sum_add_distrib, sum_ite_eq,
    mem_univ, ite_true, edge, rows, mul_sum]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : fixed b σ w
  · simp only [hw, true_and, show wt True = 1 by simp [wt], mul_one]
    rw [wt_sum, hw.1]
  · simp [wt, hw]

lemma mark_zero {b : Profile n} {s : Fin n} (hs : b s = 0) (r : Fin n) (σ : G n) :
    markedCount b r s σ = 0 := by
  have h : markedSet b r s σ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨w,i,j⟩ hz
    obtain ⟨hw,hi,_⟩ := (mem_filter.mp hz).2
    have hc : 0 < content w s := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    dsimp only at hw
    rw [hw, hs] at hc
    exact lt_irrefl _ hc
  simp [markedCount, h]

lemma symmetric_sum (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ r, ∑ s, f r s) = ∑ s, (f s s + 2 * ∑ r ∈ Iio s, f r s) := by
  let h (s r : Fin n) := if r < s then f r s else 0
  have he (r s : Fin n) : f r s =
      (if r = s then f s s else 0) + h s r + h r s := by
    rcases lt_trichotomy r s with h' | h' | h'
    · simp [h, h', h'.ne, not_lt_of_ge h'.le]
    · simp [h, h']
    · simp [h, h', h'.ne', not_lt_of_ge h'.le, hf r s]
  have hs (s : Fin n) : ∑ r, h s r = ∑ r ∈ Iio s, f r s := by
    have hc : (univ.filter fun r => r < s) = Iio s := by ext; simp
    rw [← hc, sum_filter]
  rw [sum_comm]
  calc
    _ = ∑ s, ∑ r, ((if r = s then f s s else 0) + h s r + h r s) :=
      sum_congr rfl fun s _ => sum_congr rfl fun r _ => he _ _
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, two_mul]
      rw [sum_comm (f := fun s r => h r s), add_assoc]
      simp only [hs]

def raw (f : G n → ℝ) (σ : G n) :=
  ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else f (σ*swap i j)

lemma raw_formula (f : G n → ℝ) (σ : G n) :
    raw f σ = (∑ i : Fin n, ∑ j : Fin n, f (σ*swap i j)) - n * f σ := by
  have he (i j : Fin n) : (if i = j then 0 else f (σ*swap i j)) =
      f (σ*swap i j) - (if i = j then f σ else 0) := by
    by_cases h : i = j <;> simp [h, show Equiv.refl (Fin n) = (1 : G n) from rfl]
  simp [raw, he, sum_sub_distrib]

def eig (b : Profile n) : ℝ :=
  ∑ i, (b i : ℝ) * ((b i : ℝ) - 2 * (i.val+1:ℝ) + 1)

lemma row_expansion (b : Profile n) (hb : ∑ i, b i = n) (σ : G n) :
    raw (rows b) σ = eig b * rows b σ + 2 * ∑ s, ∑ r ∈ Iio s, markedCount b r s σ := by
  have he (s : Fin n) :
      ∑ r ∈ Iio s, markedCount b r s σ =
      (∑ r ∈ Iio s, edge b r s σ) + s.val * (b s * rows b σ) := by
    rw [sum_congr (s₁ := Iio s) (s₂ := Iio s) (g := fun r => edge b r s σ + b s * rows b σ)
      rfl (fun r hr => mark_eq b (mem_Iio.mp hr).ne σ), sum_add_distrib, sum_const,
      Fin.card_Iio, nsmul_eq_mul]
  have hm : (n:ℝ) = ∑ i, (b i : ℝ) := by rw [← Nat.cast_sum, hb]
  rw [raw_formula, ← endpoints, symmetric_sum (fun r s => edge b r s σ)
    (fun r s => congrFun (edge_symm b r s) σ), hm, sum_mul, ← sum_sub_distrib, eig,
    sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [he, edge_diag]
  ring

/-! The row functions above any score form an invariant subspace. -/

def high (n d : ℕ) : Submodule ℝ (G n → ℝ) :=
  Submodule.span ℝ {f | ∃ a : Shape n, d < score a.val ∧ f = rows a.val}

lemma rows_high {b : Profile n} (hb : ∑ i, b i = n) {d : ℕ} (hd : d < score b) :
    rows b ∈ high n d := by
  let e := Tuple.sort (fun i => OrderDual.toDual (b i))
  have ha : Antitone (b ∘ e) := fun _ _ h => Tuple.monotone_sort
    (fun i => OrderDual.toDual (b i)) h
  have hm : ∑ i, (b ∘ e) i = n := (Equiv.sum_comp e b).trans hb
  have he : score (b ∘ e) = score b := Equiv.sum_comp e (fun i => b i ^ 2)
  exact Submodule.subset_span ⟨⟨b ∘ e, ha, hm⟩, he.symm ▸ hd, (rows_perm b e).symm⟩

lemma raise_data {b : Profile n} {r s : Fin n} (hrs : r ≠ s) (hs : 0 < b s)
    (hr : b s ≤ b r) :
    (∑ i, raise b r s i) = ∑ i, b i ∧ score b < score (raise b r s) := by
  have hm (i : Fin n) : raise b r s i + (if i = s then 1 else 0) =
      b i + (if i = r then 1 else 0) := by
    by_cases hi : i = s
    · simp [hi, raise, Ne.symm hrs, Nat.sub_add_cancel hs]
    by_cases hj : i = r <;> simp [hi, hj, raise, hrs]
  have hq (i : Fin n) : raise b r s i ^ 2 + (if i = s then 2 * b s else 0) =
      b i ^ 2 + (if i = r then 2*b r + 1 else 0) + (if i = s then 1 else 0) := by
    by_cases hi : i = s
    · subst i
      simp [raise, Ne.symm hrs]
      nlinarith [Nat.sub_add_cancel hs]
    by_cases hj : i = r
    · subst i
      simp [raise, hrs]
      ring
    simp [raise, hi, hj]
  have h1 := sum_congr (s₁ := univ) rfl (fun i _ => hm i)
  have h2 := sum_congr (s₁ := univ) rfl (fun i _ => hq i)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h1 h2
  unfold score
  omega

lemma marked_high {b : Profile n} {r s : Fin n} (hrs : r ≠ s) (hr : b s ≤ b r)
    (hb : ∑ i, b i = n) {d : ℕ} (hd : d ≤ score b) :
    markedCount b r s ∈ high n d := by
  by_cases hs : b s = 0
  · rw [show markedCount b r s = 0 from funext (mark_zero hs r)]
    exact Submodule.zero_mem _
  have hs' := Nat.pos_of_ne_zero hs
  let c := raise b r s
  obtain ⟨hm,hq⟩ := raise_data hrs hs' hr
  have hc : c s ≤ c r := by simp [c, raise, Ne.symm hrs]; omega
  have hi := marked_high (b := c) hrs hc (hm.trans hb) (hd.trans hq.le)
  have hrow := rows_high (b := c) (hm.trans hb) (lt_of_le_of_lt hd hq)
  have he : markedCount b r s =
      markedCount c r s + ((c r : ℝ) - c s) • rows c := by
    funext σ
    rw [mark_move hrs hs', mark_eq _ (Ne.symm hrs), edge_symm]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mark_eq _ hrs, c]
    ring
  rw [he]
  exact Submodule.add_mem _ hi (Submodule.smul_mem _ _ hrow)
termination_by b s
decreasing_by
  simp [raise, Ne.symm hrs]
  omega

lemma rows_triangular (a : Shape n) :
    raw (rows a.val) - eig a.val • rows a.val ∈ high n (score a.val) := by
  have he : raw (rows a.val) - eig a.val • rows a.val =
      (2:ℝ) • ∑ s, ∑ r ∈ Iio s, markedCount a.val r s := by
    funext σ
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, row_expansion _ a.property.2,
      Finset.sum_apply]
    ring
  rw [he]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ =>
    Submodule.sum_mem _ fun r hr => ?_)
  have hl := mem_Iio.mp hr
  exact marked_high hl.ne (a.property.1 hl.le) a.property.2 le_rfl

/-! Representatives and separation. Use one cycle on each nonempty color
fiber. Any coloring that it fixes is obtained by coalescing some fibers. -/

lemma finite_shapes (n : ℕ) : Finite (Shape n) := by
  have hb (a : Shape n) (i : Fin n) : a.val i < n + 1 := by
    apply Nat.lt_succ_of_le
    exact (single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq
      a.property.2
  let f := fun (a : Shape n) (i : Fin n) => (⟨a.val i, hb a i⟩ : Fin (n+1))
  exact Finite.of_injective f fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

abbrev Blocks (a : Shape n) := Σ r, Fin (a.val r)

def layout (a : Shape n) : Fin n ≃ Blocks a :=
  Fintype.equivOfCardEq (by simp [Blocks, Fintype.card_sigma, a.property.2])

def label (a : Shape n) : Word n := fun i => (layout a i).1

def rotate (a : Shape n) : Perm (Blocks a) :=
  Equiv.sigmaCongrRight fun i => finRotate (a.val i)

def sample (a : Shape n) : G n :=
  (layout a).trans ((rotate a).trans (layout a).symm)

lemma sample_action (a : Shape n) (i : Fin n) :
    layout a (sample a i) = rotate a (layout a i) := by
  simp [sample]

lemma label_content (a : Shape n) : content (label a) = a.val := by
  funext r
  rw [content_sum]
  trans ∑ p : Blocks a, if p.1 = r then (1:ℕ) else 0
  · exact Equiv.sum_comp (layout a) (fun p : Blocks a => if p.1 = r then (1:ℕ) else 0)
  rw [Fintype.sum_sigma, sum_eq_single r]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

lemma label_fixed (a : Shape n) : fixed a.val (sample a) (label a) := by
  refine ⟨label_content a, ?_⟩
  funext i
  rw [Function.comp_apply, label, sample_action]
  rfl

lemma rotate_constant {m : ℕ} (f : Fin m → Fin n) (h : ∀ i, f (finRotate m i) = f i)
    (i j : Fin m) : f i = f j := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have he (i : Fin (m+1)) : f i = f 0 := by
      induction i using Fin.induction with
      | zero => rfl
      | succ k ih =>
        have ht : finRotate (m+1) k.castSucc = k.succ := finRotate_of_lt k.isLt
        rw [← ht, h, ih]
    exact (he i).trans (he j).symm

lemma fiber_constant {a : Shape n} {w : Word n} (hw : w ∘ sample a = w)
    {i j : Fin n} (hij : label a i = label a j) : w i = w j := by
  let f := w ∘ (layout a).symm
  have ht (z : Blocks a) : f (rotate a z) = f z := by
    have h := congrFun hw ((layout a).symm z)
    simpa [f, sample] using h
  have he (p q : Blocks a) (h : p.1 = q.1) : f p = f q := by
    obtain ⟨r,u⟩ := p
    obtain ⟨s,v⟩ := q
    dsimp at h
    subst s
    exact rotate_constant (fun k => f ⟨r,k⟩) (fun k => ht ⟨r,k⟩) u v
  simpa [f] using he (layout a i) (layout a j) hij

lemma rows_self (a : Shape n) : rows a.val (sample a) ≠ 0 := by
  apply ne_of_gt
  have h : (0:ℝ) < wt (fixed a.val (sample a) (label a)) := by
    simp [wt, label_fixed]
  exact h.trans_le (single_le_sum (f := fun w => wt (fixed a.val (sample a) w))
    (fun _ _ => by unfold wt; split <;> norm_num) (mem_univ _))

lemma by_fibers {M : Type} [AddCommMonoid M] (w : Word n) (g : ℕ → M) :
    ∑ i, g (content w (w i)) = ∑ r, content w r • g (content w r) := by
  rw [← sum_fiberwise univ w]
  refine sum_congr rfl fun r _ => ?_
  calc
    _ = ∑ _i ∈ univ.filter (fun i => w i = r), g (content w r) :=
      sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := sum_const _

lemma score_content (w : Word n) : ∑ i, content w (w i) = score (content w) := by
  simpa [score, sq] using by_fibers w (fun k => k)

lemma count_large (w : Word n) (k : ℕ) (hk : 0 < k) :
    ∑ i, (if k ≤ content w (w i) then (content w (w i) : ℝ)⁻¹ else 0) =
      (#{r | k ≤ content w r} : ℝ) := by
  rw [by_fibers w (fun j => if k ≤ j then (j:ℝ)⁻¹ else 0),
    ← sum_boole (fun r => k ≤ content w r)]
  refine sum_congr rfl fun r _ => ?_
  rw [nsmul_eq_mul]
  by_cases h : k ≤ content w r
  · have hpos : 0 < (content w r : ℝ) := by exact_mod_cast (hk.trans_le h)
    simp [h, hpos.ne']
  · simp [h]

lemma anti_le {a b : Profile n} (ha : Antitone a) (hb : Antitone b)
    (h : ∀ k, 0 < k → #{i | k ≤ a i} = #{i | k ≤ b i}) : a ≤ b := by
  intro i
  by_contra! ht
  have hsub : Iic i ⊆ univ.filter (fun j => a i ≤ a j) :=
    fun j hj => mem_filter.mpr ⟨mem_univ _, ha (mem_Iic.mp hj)⟩
  have hsub' : univ.filter (fun j => a i ≤ b j) ⊆ Iio i := by
    intro j hj
    exact mem_Iio.mpr (lt_of_not_ge fun hji =>
      ht.not_ge ((mem_filter.mp hj).2.trans (hb hji)))
  have hc := (card_le_card hsub).trans ((h _ (Nat.zero_le _ |>.trans_lt ht)).trans_le
    (card_le_card hsub'))
  rw [Fin.card_Iic, Fin.card_Iio] at hc
  omega

lemma ordered_eval {a b : Shape n} (h : rows a.val (sample b) ≠ 0) :
    a = b ∨ score b.val < score a.val := by
  obtain ⟨w, hw⟩ : ∃ w, fixed a.val (sample b) w := by
    by_contra! hh
    exact h (sum_eq_zero fun i _ => by simp [wt, hh])
  have hle (i : Fin n) :
      content (label b) (label b i) ≤ content w (w i) := by
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, fiber_constant hw.2 (mem_filter.mp hj).2⟩
  have hc := sum_le_sum (s := univ) (fun i _ => hle i)
  have he := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => hle i))
  rw [score_content, score_content, label_content, hw.1] at hc he
  rcases hc.eq_or_lt with heq | hlt
  · have hs (k : ℕ) (hk : 0 < k) : #{i | k ≤ a.val i} = #{i | k ≤ b.val i} := by
      have ht (i) := he.mp heq i (mem_univ _)
      apply Nat.cast_injective (R := ℝ)
      rw [← hw.1, ← label_content b, ← count_large _ _ hk, ← count_large _ _ hk]
      simp only [label_content b, hw.1, ht]
    exact Or.inl (Subtype.ext (le_antisymm (anti_le a.property.1 b.property.1 hs)
      (anti_le b.property.1 a.property.1 (fun k hk => (hs k hk).symm))))
  · exact Or.inr hlt

/-! For the dimension bound, encode a cycle partition by the column lengths
of its diagram, including the cycles of length one. -/

def col (m : Multiset ℕ) (j : ℕ) := m.countP (fun t => j < t)

lemma col_cons (m : Multiset ℕ) (t j : ℕ) :
    col (t ::ₘ m) j = col m j + if j < t then 1 else 0 :=
  Multiset.countP_cons _ _ _

lemma col_anti (m : Multiset ℕ) : Antitone (col m) := by
  induction m using Multiset.induction_on with
  | empty => intro i j _; simp [col]
  | cons t m ih =>
    intro i j hij
    rw [col_cons, col_cons]
    have := ih hij
    split_ifs <;> omega

lemma col_sum (m : Multiset ℕ) (hm : ∀ t ∈ m, t ≤ n) :
    ∑ i : Fin n, col m i.val = m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp [col]
  | cons t m ih =>
    have ht := hm t (Multiset.mem_cons_self _ _)
    have h : ∑ i : Fin n, (if i.val < t then (1:ℕ) else 0) = t := by
      rcases ht.eq_or_lt with h | h
      · subst t
        simp
      · let s : Fin n := ⟨t,h⟩
        have he : (univ.filter (fun i : Fin n => i.val < t)) = Iio s := by
          ext i
          simp [s, Fin.lt_def]
        rw [← card_filter, he, Fin.card_Iio]
    simp only [col_cons, sum_add_distrib, ih (fun i hi => hm i (Multiset.mem_cons_of_mem hi)),
      h, Multiset.sum_cons, add_comm]

lemma col_step (m : Multiset ℕ) (j : ℕ) :
    col m j = m.count (j+1) + col m (j+1) := by
  induction m using Multiset.induction_on with
  | empty => simp [col]
  | cons t m ih =>
    rw [col_cons, col_cons, Multiset.count_cons, ih]
    split_ifs <;> omega

lemma part_bound (σ : G n) : ∀ t ∈ σ.partition.parts, t ≤ n := by
  intro t ht
  simpa only [σ.partition.parts_sum, Fintype.card_fin] using Multiset.le_sum_of_mem ht

def encode (σ : G n) : Shape n :=
  ⟨fun i => col σ.partition.parts i.val,
   (fun _ _ h => col_anti _ h),
   (col_sum _ (part_bound σ)).trans (by rw [σ.partition.parts_sum, Fintype.card_fin])⟩

lemma conj_of_encode {σ τ : G n} (h : encode σ = encode τ) : IsConj σ τ := by
  have he (j : ℕ) : col σ.partition.parts j = col τ.partition.parts j := by
    rcases lt_or_ge j n with hj | hj
    · exact congrArg (fun a : Shape n => a.val ⟨j,hj⟩) h
    · have hz (π : G n) : col π.partition.parts j = 0 :=
        Multiset.countP_eq_zero.mpr fun t ht => not_lt.mpr ((part_bound π _ ht).trans hj)
      rw [hz, hz]
  refine Perm.partition_eq_of_isConj.mpr (Nat.Partition.ext (Multiset.ext.mpr ?_))
  rintro (_ | j)
  · rw [Multiset.count_eq_zero_of_notMem (fun h => (σ.partition.parts_pos h).false),
      Multiset.count_eq_zero_of_notMem (fun h => (τ.partition.parts_pos h).false)]
  · have h' := he j
    rw [col_step, col_step τ.partition.parts, he (j+1)] at h'
    exact Nat.add_right_cancel h'

def Central (f : G n → ℝ) : Prop := ∀ σ τ : G n, f (τ*σ*τ⁻¹) = f σ

lemma central_conj {f : G n → ℝ} (hf : Central f) {σ τ : G n} (h : IsConj σ τ) :
    f σ = f τ := by
  obtain ⟨π, rfl⟩ := isConj_iff.mp h
  exact (hf _ _).symm

lemma represents (σ : G n) : ∃ a : Shape n, IsConj (sample a) σ := by
  let _ := finite_shapes n
  have hi : Function.Injective (fun a : Shape n => encode (sample a)) := by
    intro a b h
    have hc := conj_of_encode h
    have he (u : Shape n) := central_conj (f := rows u.val) (rows_central _) hc
    have h₁ : rows a.val (sample b) ≠ 0 := by rw [← he a]; exact rows_self _
    have h₂ : rows b.val (sample a) ≠ 0 := by rw [he b]; exact rows_self _
    rcases ordered_eval h₁ with h' | hl
    · exact h'
    rcases ordered_eval h₂ with h' | hl'
    · exact h'.symm
    · exact (hl.not_ge hl'.le).elim
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hi (encode σ)
  exact ⟨a, conj_of_encode ha⟩

def table (a b : Shape n) : ℝ := rows a.val (sample b)

lemma table_independent (n : ℕ) : LinearIndependent ℝ (table (n := n)) := by
  rw [linearIndependent_iff']
  intro s g he i hi
  by_contra hn
  let T := s.filter fun a => g a ≠ 0
  obtain ⟨a,ha,hmax⟩ := exists_max_image T (fun a => score a.val)
    ⟨i, mem_filter.mpr ⟨hi, hn⟩⟩
  have hv := congrFun he a
  rw [Finset.sum_apply, sum_eq_single_of_mem a (mem_filter.mp ha).1] at hv
  · exact mul_ne_zero (mem_filter.mp ha).2 (rows_self a) hv
  · intro b hb hba
    by_cases hz : g b = 0
    · simp [hz]
    have ht : rows b.val (sample a) = 0 := by
      by_contra h
      exact ((ordered_eval h).resolve_left hba).not_ge (hmax b (mem_filter.mpr ⟨hb,hz⟩))
    simp [table, ht]

def family (a : Shape n) := rows a.val

lemma family_independent (n : ℕ) : LinearIndependent ℝ (family (n := n)) := by
  let eval : (G n → ℝ) →ₗ[ℝ] (Shape n → ℝ) :=
    ⟨⟨fun f a => f (sample a), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact LinearIndependent.of_comp eval (table_independent n)

lemma family_span [Fintype (Shape n)] {f : G n → ℝ} (hf : Central f) :
    f ∈ Submodule.span ℝ (Set.range (family (n := n))) := by
  have hn : Nonempty (Shape n) := ⟨encode (1 : G n)⟩
  have hs := (table_independent n).span_eq_top_of_card_eq_finrank
    (Module.finrank_pi ℝ).symm
  have h : (fun a => f (sample a)) ∈ Submodule.span ℝ (Set.range (table (n := n))) := by
    rw [hs]
    exact Submodule.mem_top
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
  refine ⟨c, ?_⟩
  funext σ
  obtain ⟨a,ha⟩ := represents σ
  have he (b : Shape n) : family b σ = table b a :=
    (central_conj (f := rows b.val) (rows_central _) ha).symm
  have heval := congrFun hc a
  rw [Finset.sum_apply] at heval
  rw [Finset.sum_apply, ← central_conj hf ha]
  simpa only [Pi.smul_apply, he] using heval

lemma family_central {f : G n → ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range (family (n := n)))) : Central f := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨a, rfl⟩ := h
    exact rows_central _
  | zero => exact fun _ _ => rfl
  | add _ _ _ _ hf hg => exact fun σ τ => congrArg₂ (· + ·) (hf σ τ) (hg σ τ)
  | smul c _ _ hf => exact fun σ τ => congrArg (c • ·) (hf σ τ)

def action (n : ℕ) : (G n → ℝ) →ₗ[ℝ] (G n → ℝ) where
  toFun := raw
  map_add' f g := by
    funext σ
    simp only [Pi.add_apply, raw_formula, sum_add_distrib]
    ring
  map_smul' c f := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, raw_formula, RingHom.id_apply, mul_sub, mul_sum]
    ring

lemma dual (f g : G n → ℝ) : (∑ σ, raw f σ * g σ) = ∑ σ, f σ * raw g σ := by
  have hcomm (F : G n → Fin n → Fin n → ℝ) :
      ∑ σ, ∑ i, ∑ j, F σ i j = ∑ i, ∑ j, ∑ σ, F σ i j := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [raw, sum_mul, mul_sum]
  rw [hcomm (fun σ i j => (if i = j then 0 else f (σ*swap i j)) * g σ),
    hcomm (fun σ i j => f σ * (if i = j then 0 else g (σ*swap i j)))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · refine Fintype.sum_equiv (Equiv.mulRight (swap i j : G n)) _ _ fun σ => ?_
    simp [h, mul_assoc]

/-! A general real symmetric triangular family. Degeneracies of the
diagonal entries cause no difficulty, because every earlier subspace is
invariant and its orthogonal complement is invariant too. -/

section Symmetric

open InnerProductSpace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

lemma gs_eigen (T : E →ₗ[ℝ] E) (ht : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (f : ι → E) (d : ι → ℝ)
    (h : ∀ i, T (f i) - d i • f i ∈ span ℝ (f '' Set.Iio i)) (i : ι) :
    T (gramSchmidtNormed ℝ f i) = d i • gramSchmidtNormed ℝ f i := by
  let S := span ℝ (f '' Set.Iio i)
  let g := gramSchmidt ℝ f
  have hs : S = span ℝ (g '' Set.Iio i) := (span_gramSchmidt_Iio ℝ f i).symm
  have hstable : ∀ v ∈ S, T v ∈ S := by
    intro v hv
    change v ∈ span ℝ (f '' Set.Iio i) at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j,hj,rfl⟩ := hv
      have hsub : span ℝ (f '' Set.Iio j) ≤ S :=
        span_mono (Set.image_mono (Set.Iio_subset_Iio (le_of_lt hj)))
      have hf : f j ∈ S := subset_span ⟨_, hj, rfl⟩
      exact (sub_add_cancel (T (f j)) (d j • f j)) ▸
        S.add_mem (hsub (h j)) (S.smul_mem (d j) hf)
    | zero => rw [map_zero]; exact S.zero_mem
    | add _ _ _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | smul c _ _ hx => rw [map_smul]; exact S.smul_mem c hx
  have hdiff : f i - g i ∈ S := by
    rw [hs, sub_eq_iff_eq_add'.mpr (gramSchmidt_def'' ℝ f i)]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (subset_span ⟨j, mem_Iio.mp hj, rfl⟩)
  have hperp : ∀ v ∈ S, ⟪g i, v⟫ = 0 := by
    rw [hs]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j,hj,rfl⟩ := hv
      exact gramSchmidt_orthogonal ℝ f (ne_of_gt hj)
    | zero => exact inner_zero_right _
    | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c _ _ hx => rw [inner_smul_right, hx, mul_zero]
  have herr : T (g i) - d i • g i ∈ S := by
    have he := S.sub_mem (h i) (S.sub_mem (hstable _ hdiff) (S.smul_mem (d i) hdiff))
    rw [map_sub, smul_sub] at he
    convert he using 1
    abel
  have hg : T (g i) = d i • g i := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left, ht, real_inner_smul_left, hperp _ herr, hperp _ (hstable _ herr)]
    ring
  unfold gramSchmidtNormed
  rw [map_smul, hg, smul_comm]

end Symmetric

section Ordering

open InnerProductSpace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]

lemma descending (m : ι → ℕ) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, Antitone (m ∘ e) := by
  let b := (Fintype.equivFin ι).symm
  let u := fun j => OrderDual.toDual (m (b j))
  exact ⟨(Tuple.sort u).trans b, fun _ _ h => Tuple.monotone_sort u h⟩

lemma diagonalize (T : E →ₗ[ℝ] E) (ht : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (f : ι → E) (hf : LinearIndependent ℝ f) (m : ι → ℕ) (d : ι → ℝ)
    (h : ∀ i, T (f i) - d i • f i ∈ span ℝ {v | ∃ j, m i < m j ∧ v = f j}) :
    ∃ u : ι → E, Orthonormal ℝ u ∧ span ℝ (Set.range u) = span ℝ (Set.range f) ∧
      ∀ i, T (u i) = d i • u i := by
  obtain ⟨e, he⟩ := descending m
  let g := f ∘ e
  have hg : LinearIndependent ℝ g := hf.comp _ e.injective
  have htri (i) : T (g i) - (d ∘ e) i • g i ∈ span ℝ (g '' Set.Iio i) := by
    refine span_mono (s := {v | ∃ j, m (e i) < m j ∧ v = f j}) ?_ (h _)
    rintro _ ⟨j,hj,rfl⟩
    refine ⟨e.symm j, ?_, by simp [g]⟩
    change e.symm j < i
    apply lt_of_not_ge
    intro hij
    have hu := he hij
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hu
    exact hj.not_ge hu
  let v := gramSchmidtNormed ℝ g
  have hv : Orthonormal ℝ v := gramSchmidtNormed_orthonormal hg
  refine ⟨v ∘ e.symm, hv.comp _ e.symm.injective, ?_, fun i => ?_⟩
  · rw [e.symm.surjective.range_comp v, span_gramSchmidtNormed_range, span_gramSchmidt]
    rw [show Set.range g = Set.range f from e.surjective.range_comp f]
  · simpa only [v, Function.comp_apply, Equiv.apply_symm_apply] using
      gs_eigen T ht g (d ∘ e) htri (e.symm i)

end Ordering

/-! Apply the symmetric triangular argument to the counting inner product,
then change the normalization to uniform probability. -/

abbrev Space (n : ℕ) := EuclideanSpace ℝ (G n)

def eu (n : ℕ) : (G n → ℝ) ≃ₗ[ℝ] Space n :=
  (WithLp.linearEquiv 2 ℝ (G n → ℝ)).symm

def walk (n : ℕ) : Space n →ₗ[ℝ] Space n := (eu n).conj (action n)

lemma dot (x y : Space n) :
    ⟪x, y⟫ = ∑ σ, (eu n).symm x σ * (eu n).symm y σ := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun _ _ => Real.inner_apply _ _

lemma symmetric_walk (x y : Space n) : ⟪walk n x, y⟫ = ⟪x, walk n y⟫ := by
  simp only [dot, walk, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact dual _ _

def lifted (a : Shape n) : Space n := eu n (family a)

lemma lifted_independent (n : ℕ) : LinearIndependent ℝ (lifted (n := n)) :=
  (family_independent n).map' (eu n).toLinearMap
    (LinearMap.ker_eq_bot.mpr (eu n).injective)

lemma lifted_triangular (a : Shape n) :
    walk n (lifted a) - eig a.val • lifted a ∈ Submodule.span ℝ
      {v | ∃ b : Shape n, score a.val < score b.val ∧ v = lifted b} := by
  have h := Submodule.mem_map_of_mem (f := (eu n).toLinearMap) (rows_triangular a)
  rw [high, Submodule.map_span] at h
  have hsub : (eu n).toLinearMap '' {f | ∃ b : Shape n,
      score a.val < score b.val ∧ f = rows b.val} ⊆
      {v | ∃ b : Shape n, score a.val < score b.val ∧ v = lifted b} := by
    rintro _ ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨b,hb,rfl⟩
  have hm := Submodule.span_mono (R := ℝ) hsub h
  rw [walk, lifted, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
    ← map_smul, ← map_sub]
  exact hm

lemma lifted_span (x : Space n) :
    x ∈ Submodule.span ℝ (Set.range (lifted (n := n))) ↔
      (eu n).symm x ∈ Submodule.span ℝ (Set.range (family (n := n))) := by
  rw [show lifted (n := n) = (eu n).toLinearMap ∘ family from rfl,
    Set.range_comp, ← Submodule.map_span]
  constructor
  · rintro ⟨f,hf,rfl⟩
    change (eu n).symm (eu n f) ∈ _
    rwa [LinearEquiv.symm_apply_apply]
  · exact fun h => ⟨_, h, (eu n).apply_symm_apply x⟩

lemma counting_system (n : ℕ) [Fintype (Shape n)] :
    ∃ u : Shape n → G n → ℝ,
      (∀ a, Central (u a)) ∧
      (∀ a b, (∑ σ, u a σ * u b σ) = if a = b then 1 else 0) ∧
      (∀ f, Central f → ∀ σ, f σ = ∑ a, (∑ τ, f τ * u a τ) * u a σ) ∧
      ∀ a, raw (u a) = eig a.val • u a := by
  obtain ⟨v, hv, hs, he⟩ := diagonalize (walk n) symmetric_walk lifted
    (lifted_independent n) (fun a => score a.val) (fun a => eig a.val) lifted_triangular
  let u := fun a => (eu n).symm (v a)
  refine ⟨u, fun a => ?_, fun a b => ?_, fun f hf σ => ?_, fun a => ?_⟩
  · apply family_central
    apply (lifted_span _).mp
    rw [← hs]
    exact Submodule.subset_span ⟨a, rfl⟩
  · exact (dot (v a) (v b)).symm.trans (orthonormal_iff_ite.mp hv a b)
  · have hm : eu n f ∈ Submodule.span ℝ (Set.range v) := by
      rw [hs, lifted_span, LinearEquiv.symm_apply_apply]
      exact family_span hf
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
    have hcoeff (a) : (∑ τ, f τ * u a τ) = c a := by
      have hi := hv.inner_right_fintype c a
      rw [hc, real_inner_comm, dot, LinearEquiv.symm_apply_apply] at hi
      exact hi
    have hrec := congrArg (eu n).symm hc
    rw [map_sum, LinearEquiv.symm_apply_apply] at hrec
    have hval := congrFun hrec σ
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at hval
    simp only [hcoeff]
    exact hval.symm
  · have ht := he a
    rw [walk, LinearEquiv.conj_apply_apply] at ht
    have hu := congrArg (eu n).symm ht
    rw [LinearEquiv.symm_apply_apply, map_smul] at hu
    exact hu

def meanDot (f g : G n → ℝ) : ℝ :=
  (∑ σ, f σ * g σ) / (Fintype.card (G n) : ℝ)

lemma normalize_dot {c : ℝ} (hc : c * c = (Fintype.card (G n) : ℝ))
    (f g : G n → ℝ) : meanDot (c • f) (c • g) = ∑ σ, f σ * g σ := by
  have hp : (Fintype.card (G n) : ℝ) ≠ 0 := by positivity
  have he (σ : G n) : (c • f) σ * (c • g) σ = c*c * (f σ * g σ) := by
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  simp only [meanDot, he, ← mul_sum, hc]
  exact mul_div_cancel_left₀ _ hp

lemma normalize_term {c : ℝ} (hc : c * c = (Fintype.card (G n) : ℝ))
    (f g : G n → ℝ) (σ : G n) :
    meanDot f (c • g) * (c • g) σ = (∑ τ, f τ * g τ) * g σ := by
  have hp : (Fintype.card (G n) : ℝ) ≠ 0 := by positivity
  have he (τ : G n) : f τ * (c • g) τ = c * (f τ * g τ) := by
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  unfold meanDot
  simp only [he, ← mul_sum]
  rw [Pi.smul_apply, smul_eq_mul]
  field_simp
  rw [← hc]
  ring

theorem uniform_system (n : ℕ) :
    ∃ u : Shape n → G n → ℝ,
      (∀ a, Central (u a)) ∧
      (∀ a b, meanDot (u a) (u b) = if a = b then 1 else 0) ∧
      (∀ f, Central f → ∃ s : Finset (Shape n), ∀ σ,
        f σ = ∑ a ∈ s, meanDot f (u a) * u a σ) ∧
      ∀ a σ, raw (u a) σ = eig a.val * u a σ := by
  let _ := finite_shapes n
  let _ := Fintype.ofFinite (Shape n)
  obtain ⟨v, hc, ho, hr, he⟩ := counting_system n
  let c := Real.sqrt (Fintype.card (G n))
  have hsq : c*c = (Fintype.card (G n) : ℝ) := Real.mul_self_sqrt (by positivity)
  refine ⟨fun a => c • v a, fun a σ τ => ?_, fun a b => ?_, fun f hf => ?_, fun a σ => ?_⟩
  · exact congrArg (c • ·) (hc a σ τ)
  · exact (normalize_dot hsq _ _).trans (ho _ _)
  · refine ⟨univ, fun σ => ?_⟩
    simp only [normalize_term hsq]
    exact hr f hf σ
  · have hu : action n (c • v a) = eig a.val • (c • v a) := by
      rw [map_smul, show action n (v a) = _ from he a, smul_comm]
    exact congrFun hu σ

end ClassSpectrum
end

theorem Conjectures.EdgePublic.TothClassSpectrum : (by
  classical
  exact (∀ n : ℕ, 2 ≤ n →
let G := Equiv.Perm (Fin n)
let A := {a : Fin n → ℕ // Antitone a ∧ ∑ i, a i = n}
let central := fun (f : G → ℝ) => ∀ σ τ : G, f (τ*σ*τ⁻¹) = f σ
let ip := fun (f g : G → ℝ) => (∑ σ, f σ*g σ)/(Fintype.card G : ℝ)
∃ u : A → G → ℝ,
 (∀ a, central (u a)) ∧
 (∀ a b, ip (u a) (u b) = if a = b then 1 else 0) ∧
 (∀ f, central f → ∃ s : Finset A, ∀ σ, f σ = ∑ a ∈ s, ip f (u a)*u a σ) ∧
 ∀ (a : A) (σ : G),
 (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else u a (σ*Equiv.swap i j)) =
 (∑ i, (a.val i : ℝ)*((a.val i : ℝ)-2*(i.val+1:ℝ)+1))*u a σ)) := by
  intro n _
  exact ClassSpectrum.uniform_system n
