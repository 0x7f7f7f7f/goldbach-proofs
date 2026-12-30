import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LatticeNashFlows
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25

open Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LatticeNashFlows
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion

/-!
# Section 15.9 eq (Q25): Box-Reconnection Total Variation Bound

Pure Mathlib finitary proof of the total-variation comparison between `avg d l a`
and the `k`-cutpoint box-reconnected law `σ * liftPerm (t + z) τ`, valid for EVERY
bounded observable `F : Equiv.Perm (X d l) → ℝ` with `|F σ| ≤ 1`.
-/

section LiftPermAndSwapWords

open Classical in
/-- Lift a permutation `τ : Equiv.Perm (Fin k)` along an injection `t : Fin k → X d l`
so that `t i ↦ t (τ i)` and vertices outside `Set.range t` are fixed. -/
noncomputable def liftPerm {d l k : ℕ} (t : Fin k → X d l) (ht : Function.Injective t)
    (τ : Equiv.Perm (Fin k)) : Equiv.Perm (X d l) where
  toFun x := if h : ∃ i, t i = x then t (τ (Classical.choose h)) else x
  invFun x := if h : ∃ i, t i = x then t (τ⁻¹ (Classical.choose h)) else x
  left_inv x := by
    dsimp only
    by_cases h : ∃ i, t i = x
    · rw [dif_pos h]
      set i := Classical.choose h
      have hi : t i = x := Classical.choose_spec h
      have h2 : ∃ j, t j = t (τ i) := ⟨τ i, rfl⟩
      rw [dif_pos h2]
      have hch2 : Classical.choose h2 = τ i := ht (Classical.choose_spec h2)
      rw [hch2]; simp [hi]
    · rw [dif_neg h, dif_neg h]
  right_inv x := by
    dsimp only
    by_cases h : ∃ i, t i = x
    · rw [dif_pos h]
      set i := Classical.choose h
      have hi : t i = x := Classical.choose_spec h
      have h2 : ∃ j, t j = t (τ⁻¹ i) := ⟨τ⁻¹ i, rfl⟩
      rw [dif_pos h2]
      have hch2 : Classical.choose h2 = τ⁻¹ i := ht (Classical.choose_spec h2)
      rw [hch2]; simp [hi]
    · rw [dif_neg h, dif_neg h]

lemma liftPerm_apply_mem {d l k : ℕ} {t : Fin k → X d l} (ht : Function.Injective t)
    (τ : Equiv.Perm (Fin k)) (i : Fin k) :
    liftPerm t ht τ (t i) = t (τ i) := by
  classical
  change (if h : ∃ j, t j = t i then t (τ (Classical.choose h)) else t i) = t (τ i)
  have h : ∃ j, t j = t i := ⟨i, rfl⟩
  rw [dif_pos h]
  have hch : Classical.choose h = i := ht (Classical.choose_spec h)
  rw [hch]

lemma liftPerm_apply_not_mem {d l k : ℕ} {t : Fin k → X d l} (ht : Function.Injective t)
    (τ : Equiv.Perm (Fin k)) {x : X d l} (hx : ∀ i, t i ≠ x) :
    liftPerm t ht τ x = x := by
  classical
  change (if h : ∃ j, t j = x then t (τ (Classical.choose h)) else x) = x
  have h : ¬ ∃ j, t j = x := fun ⟨j, hj⟩ => hx j hj
  rw [dif_neg h]

lemma liftPerm_one {d l k : ℕ} {t : Fin k → X d l} (ht : Function.Injective t) :
    liftPerm t ht 1 = 1 := by
  apply Equiv.ext; intro x
  by_cases h : ∃ i, t i = x
  · rcases h with ⟨i, rfl⟩
    rw [liftPerm_apply_mem]; simp
  · push Not at h
    rw [liftPerm_apply_not_mem ht 1 h]; rfl

lemma liftPerm_mul {d l k : ℕ} {t : Fin k → X d l} (ht : Function.Injective t)
    (τ₁ τ₂ : Equiv.Perm (Fin k)) :
    liftPerm t ht (τ₁ * τ₂) = liftPerm t ht τ₁ * liftPerm t ht τ₂ := by
  apply Equiv.ext; intro x
  by_cases h : ∃ i, t i = x
  · rcases h with ⟨i, rfl⟩
    rw [Equiv.Perm.mul_apply, liftPerm_apply_mem, liftPerm_apply_mem, liftPerm_apply_mem]; rfl
  · push Not at h
    rw [Equiv.Perm.mul_apply, liftPerm_apply_not_mem ht (τ₁ * τ₂) h,
        liftPerm_apply_not_mem ht τ₂ h, liftPerm_apply_not_mem ht τ₁ h]

lemma liftPerm_swap {d l k : ℕ} {t : Fin k → X d l} (ht : Function.Injective t)
    (i j : Fin k) :
    liftPerm t ht (Equiv.swap i j) = Equiv.swap (t i) (t j) := by
  apply Equiv.ext; intro x
  by_cases h : ∃ a, t a = x
  · rcases h with ⟨a, rfl⟩
    rw [liftPerm_apply_mem]
    by_cases hai : a = i
    · subst hai; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases haj : a = j
      · subst haj; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj,
            Equiv.swap_apply_of_ne_of_ne (fun h' => hai (ht h')) (fun h' => haj (ht h'))]
  · push Not at h
    rw [liftPerm_apply_not_mem ht _ h]
    exact (Equiv.swap_apply_of_ne_of_ne (fun h' => h i h'.symm) (fun h' => h j h'.symm)).symm

lemma liftPerm_trans {d l k : ℕ} {t : Fin k → X d l} (ht : Function.Injective t)
    (z : X d l) (τ : Equiv.Perm (Fin k)) :
    liftPerm (fun i => t i + z) (fun _ _ h => ht (add_right_cancel h)) τ =
      Equiv.addRight z * liftPerm t ht τ * (Equiv.addRight z)⁻¹ := by
  apply Equiv.ext; intro w
  set x := w - z
  have hw : w = x + z := by simp [x, sub_add_cancel]
  have hinv : ((Equiv.addRight z)⁻¹ : Equiv.Perm (X d l)) (x + z) = x := by
    apply (Equiv.symm_apply_eq (Equiv.addRight z)).mpr; rfl
  have ht' : Function.Injective (fun i => t i + z) := fun _ _ h => ht (add_right_cancel h)
  rw [hw, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv]
  change liftPerm (fun i => t i + z) ht' τ (x + z) = liftPerm t ht τ x + z
  by_cases h : ∃ i, t i = x
  · rcases h with ⟨i, hi⟩
    rw [← hi, liftPerm_apply_mem ht' τ i, liftPerm_apply_mem ht τ i]
  · push Not at h
    have h' : ∀ i, t i + z ≠ x + z := fun i heq => h i (add_right_cancel heq)
    rw [liftPerm_apply_not_mem ht' τ h', liftPerm_apply_not_mem ht τ h]

/-- Every permutation on `Fin k` is a product of at most `k` distinct-pair transpositions. -/
lemma perm_eq_prod_swaps {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    ∃ L : List (Fin k × Fin k),
      L.length ≤ k ∧
      (∀ p ∈ L, p.1 ≠ p.2) ∧
      (L.map (fun p => Equiv.swap p.1 p.2)).prod = τ := by
  suffices hgen : ∀ (m : ℕ) (σ : Equiv.Perm (Fin k)),
      (univ.filter (fun i : Fin k => σ i ≠ i)).card ≤ m →
      ∃ L : List (Fin k × Fin k),
        L.length ≤ m ∧
        (∀ p ∈ L, p.1 ≠ p.2) ∧
        (L.map (fun p => Equiv.swap p.1 p.2)).prod = σ by
    have hcard : (univ.filter (fun i : Fin k => τ i ≠ i)).card ≤ k :=
      (card_filter_le _ _).trans (by simp)
    exact hgen k τ hcard
  intro m
  induction m with
  | zero =>
    intro σ hcard
    have hemp : univ.filter (fun i : Fin k => σ i ≠ i) = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have h1 : σ = 1 := by
      apply Equiv.ext; intro i; by_contra hne
      have : i ∈ univ.filter (fun x : Fin k => σ x ≠ x) := mem_filter.mpr ⟨mem_univ i, hne⟩
      rw [hemp] at this; exact notMem_empty i this
    exact ⟨[], le_rfl, (fun _ h => by cases h), by simp [h1]⟩
  | succ m ih =>
    intro σ hcard
    by_cases h0 : (univ.filter (fun i : Fin k => σ i ≠ i)).card = 0
    · obtain ⟨L, hlen, hne, hprod⟩ := ih σ (by omega)
      exact ⟨L, by omega, hne, hprod⟩
    · have hne_set : (univ.filter (fun i : Fin k => σ i ≠ i)).Nonempty := card_pos.mp (by omega)
      rcases hne_set with ⟨i, hi⟩
      have hσi : σ i ≠ i := (mem_filter.mp hi).2
      set j := σ i
      set σ' : Equiv.Perm (Fin k) := Equiv.swap i j * σ
      have hsub : univ.filter (fun x : Fin k => σ' x ≠ x) ⊆
          (univ.filter (fun x : Fin k => σ x ≠ x)).erase i := by
        intro x hx
        have hx' : σ' x ≠ x := (mem_filter.mp hx).2
        have hxi : x ≠ i := by
          intro heq; subst heq; apply hx'
          simp [σ', j, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        have hσx : σ x ≠ x := by
          intro heq; apply hx'
          have hxj : x ≠ j := by
            intro heqj; subst heqj; exact hσi (σ.injective heq)
          simp only [σ', Equiv.Perm.mul_apply, heq]
          exact Equiv.swap_apply_of_ne_of_ne hxi hxj
        exact mem_erase.mpr ⟨hxi, mem_filter.mpr ⟨mem_univ x, hσx⟩⟩
      have hcard' : (univ.filter (fun x : Fin k => σ' x ≠ x)).card ≤ m := by
        have h1 := card_le_card hsub
        rw [card_erase_of_mem hi] at h1; omega
      obtain ⟨L', hlen', hne', hprod'⟩ := ih σ' hcard'
      refine ⟨(i, j) :: L', by simp; omega, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hσi.symm
        · exact hne' p hmem
      · simp only [List.map_cons, List.prod_cons, hprod']
        dsimp only [σ']
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- Any two vertices in `box d l 0 r` (`r ≤ l + 3`) have torus distance `≤ r`. -/
lemma torusDist_le_of_mem_box {d l r : ℕ} (hr : r ≤ l + 3) {x y : X d l}
    (hx : x ∈ box d l 0 r) (hy : y ∈ box d l 0 r) :
    torusDist d (l + 3) x y ≤ r := by
  have hx' : ∀ i : Fin d, (x i).val < r := by
    intro i; have := (mem_filter.mp hx).2 i; simpa using this
  have hy' : ∀ i : Fin d, (y i).val < r := by
    intro i; have := (mem_filter.mp hy).2 i; simpa using this
  unfold torusDist
  refine Finset.sup_le fun i _ => ?_
  unfold zmodDist
  have hsub_val : ∀ a b : ZMod (l + 3), b.val ≤ a.val → (a - b).val = a.val - b.val := by
    intro a b hle
    have hlt : a.val - b.val < l + 3 := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a)
    have hcast : ((a.val - b.val : ℕ) : ZMod (l + 3)) = a - b := by
      rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [← hcast, ZMod.val_natCast_of_lt hlt]
  by_cases hle : (y i).val ≤ (x i).val
  · have h1 := hsub_val (x i) (y i) hle
    exact (min_le_left _ _).trans (by have := hx' i; omega)
  · have h2 := hsub_val (y i) (x i) (by omega)
    have hneg : -(x i - y i) = y i - x i := by ring
    rw [hneg]
    exact (min_le_right _ _).trans (by have := hy' i; omega)

/-- Realizing `liftPerm t ht τ` for `t i ∈ box d l 0 r` as a word of length `≤ 2 d k r`
supported in an edge set `S` of size `≤ 4 d^2 k r`. -/
lemma liftPerm_word_spec {d l k r : ℕ} (hr : r ≤ l + 3)
    {t : Fin k → X d l} (ht : Function.Injective t) (htbox : ∀ i, t i ∈ box d l 0 r)
    (τ : Equiv.Perm (Fin k)) :
    ∃ (w : List (E d l)) (S : Finset (E d l)),
      w.length ≤ 2 * d * k * r ∧
      S.card ≤ 4 * d ^ 2 * k * r ∧
      (w.map (step d l)).prod = liftPerm t ht τ ∧
      (∀ e ∈ w, e ∈ S) ∧
      (∀ e ∉ S, ∀ e' ∈ w, step d l e * step d l e' = step d l e' * step d l e) := by
  obtain ⟨L, hLlen, hLne, hLprod⟩ := perm_eq_prod_swaps τ
  suffices hgen : ∀ (M : List (Fin k × Fin k)), (∀ p ∈ M, p.1 ≠ p.2) →
      ∃ (w : List (E d l)) (S : Finset (E d l)),
        w.length ≤ 2 * d * M.length * r ∧
        S.card ≤ 4 * d ^ 2 * M.length * r ∧
        (w.map (step d l)).prod = liftPerm t ht (M.map (fun p => Equiv.swap p.1 p.2)).prod ∧
        (∀ e ∈ w, e ∈ S) ∧
        (∀ e ∉ S, ∀ e' ∈ w, step d l e * step d l e' = step d l e' * step d l e) by
    obtain ⟨w, S, hwlen, hScard, hprod, hsub, hcomm⟩ := hgen L hLne
    rw [hLprod] at hprod
    refine ⟨w, S, ?_, ?_, hprod, hsub, hcomm⟩
    · calc w.length ≤ 2 * d * L.length * r := hwlen
        _ ≤ 2 * d * k * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left (2 * d) hLlen)
    · calc S.card ≤ 4 * d ^ 2 * L.length * r := hScard
        _ ≤ 4 * d ^ 2 * k * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left (4 * d ^ 2) hLlen)
  intro M
  induction M with
  | nil =>
    intro _
    refine ⟨[], ∅, by simp, by simp, by simp [liftPerm_one], (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | cons p rest ih =>
    intro hne
    have hpne : p.1 ≠ p.2 := hne p List.mem_cons_self
    have hrest_ne : ∀ q ∈ rest, q.1 ≠ q.2 := fun q hq => hne q (List.mem_cons_of_mem p hq)
    obtain ⟨w₂, S₂, hw2, hS2, hprod2, hsub2, hcomm2⟩ := ih hrest_ne
    have htxy : t p.1 ≠ t p.2 := fun h => hpne (ht h)
    obtain ⟨_, hlen1, hprod1, hsub1, hcomm1, hScard1⟩ := swapWord_spec (d := d) (l := l) htxy
    have hdist : torusDist d (l + 3) (t p.1) (t p.2) ≤ r :=
      torusDist_le_of_mem_box hr (htbox p.1) (htbox p.2)
    refine ⟨swapWord (t p.1) (t p.2) ++ w₂, pathEdges (t p.1) (t p.2) ∪ S₂, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      have h1 : (swapWord (t p.1) (t p.2)).length ≤ 2 * d * r :=
        hlen1.trans (Nat.mul_le_mul_left (2 * d) hdist)
      calc (swapWord (t p.1) (t p.2)).length + w₂.length
          ≤ 2 * d * r + 2 * d * rest.length * r := Nat.add_le_add h1 hw2
        _ = 2 * d * (rest.length + 1) * r := by ring
    · simp only [List.length_cons]
      have h1 : (pathEdges (t p.1) (t p.2)).card ≤ 4 * d ^ 2 * r :=
        hScard1.trans (Nat.mul_le_mul_left (4 * d ^ 2) hdist)
      calc (pathEdges (t p.1) (t p.2) ∪ S₂).card
          ≤ (pathEdges (t p.1) (t p.2)).card + S₂.card := card_union_le _ _
        _ ≤ 4 * d ^ 2 * r + 4 * d ^ 2 * rest.length * r := Nat.add_le_add h1 hS2
        _ = 4 * d ^ 2 * (rest.length + 1) * r := by ring
    · rw [List.map_append, List.prod_append, hprod1, hprod2, List.map_cons, List.prod_cons,
          liftPerm_mul, liftPerm_swap]
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact mem_union_left S₂ (hsub1 e h1)
      · exact mem_union_right _ (hsub2 e h2)
    · intro e heS e' he'
      have he1 : e ∉ pathEdges (t p.1) (t p.2) := fun h => heS (mem_union_left S₂ h)
      have he2 : e ∉ S₂ := fun h => heS (mem_union_right _ h)
      rcases List.mem_append.mp he' with h1 | h2
      · exact hcomm1 e he1 e' h1
      · exact hcomm2 e he2 e' h2

end LiftPermAndSwapWords

/-! ## Section 2: `seqAvg` Cauchy-Schwarz & Word-Translation Total-Variation Bound -/

section SeqAvgReconnectionTV

/-- Cauchy-Schwarz inequality for bounded functions under `seqAvg d l u`. -/
lemma seqAvg_cs_sq {d l : ℕ} {u B : ℝ} (hu : 0 ≤ u) (hB : 0 ≤ B)
    (φ : ∀ n : ℕ, (Fin n → E d l) → ℝ) (hφ : ∀ n e, |φ n e| ≤ B) :
    (seqAvg d l u φ) ^ 2 ≤ seqAvg d l u (fun n e => (φ n e) ^ 2) := by
  have hsum1 := summable_seqAvg_of_bounded d l u φ hB hφ
  have hsum2 := summable_seqAvg_of_bounded d l u (fun n e => (φ n e) ^ 2) (mul_nonneg hB hB)
    (fun n e => by rw [abs_pow, sq]; exact mul_le_mul (hφ n e) (hφ n e) (abs_nonneg _) hB)
  have hsum0 := summable_seqAvg_of_bounded d l u (fun _ _ => (1 : ℝ)) zero_le_one (fun _ _ => by norm_num)
  have hfin : ∀ N : ℕ,
      (Real.exp (-(d : ℝ) * V d l * u) *
        ∑ n ∈ Finset.range N, u ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, φ n e) ^ 2 ≤
      (Real.exp (-(d : ℝ) * V d l * u) *
        ∑ n ∈ Finset.range N, u ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, (φ n e) ^ 2) *
      (Real.exp (-(d : ℝ) * V d l * u) *
        ∑ n ∈ Finset.range N, u ^ n / (n.factorial : ℝ) * ∑ _e : Fin n → E d l, (1 : ℝ)) := by
    intro N
    have hcoeff_nn : ∀ n : ℕ, 0 ≤ Real.exp (-(d : ℝ) * V d l * u) * (u ^ n / (n.factorial : ℝ)) :=
      fun n => by positivity
    have hcs_n : ∀ n : ℕ,
        (∑ e : Fin n → E d l, φ n e) ^ 2 ≤
        (∑ e : Fin n → E d l, (φ n e) ^ 2) * (∑ _e : Fin n → E d l, (1 : ℝ)) := fun n => by
      have := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n → E d l)) (fun e => φ n e) (fun _ => (1 : ℝ))
      simpa using this
    set a : ℕ → ℝ := fun n => Real.sqrt (Real.exp (-(d : ℝ) * V d l * u) * (u ^ n / (n.factorial : ℝ))) *
      Real.sqrt (∑ e : Fin n → E d l, (φ n e) ^ 2)
    set b : ℕ → ℝ := fun n => Real.sqrt (Real.exp (-(d : ℝ) * V d l * u) * (u ^ n / (n.factorial : ℝ))) *
      Real.sqrt (∑ _e : Fin n → E d l, (1 : ℝ))
    have hterm : ∀ n : ℕ,
        |Real.exp (-(d : ℝ) * V d l * u) * (u ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, φ n e)| ≤
        a n * b n := fun n => by
      have h1 : |∑ e : Fin n → E d l, φ n e| ≤
          Real.sqrt (∑ e : Fin n → E d l, (φ n e) ^ 2) * Real.sqrt (∑ _e : Fin n → E d l, (1 : ℝ)) := by
        rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (hcs_n n)
      have h2 : a n * b n = (Real.exp (-(d : ℝ) * V d l * u) * (u ^ n / (n.factorial : ℝ))) *
          (Real.sqrt (∑ e : Fin n → E d l, (φ n e) ^ 2) * Real.sqrt (∑ _e : Fin n → E d l, (1 : ℝ))) := by
        dsimp only [a, b]
        calc _ = (Real.sqrt (Real.exp (-(d : ℝ) * V d l * u) * (u ^ n / (n.factorial : ℝ))) *
                  Real.sqrt (Real.exp (-(d : ℝ) * V d l * u) * (u ^ n / (n.factorial : ℝ)))) *
                 (Real.sqrt (∑ e : Fin n → E d l, (φ n e) ^ 2) * Real.sqrt (∑ _e : Fin n → E d l, (1 : ℝ))) := by ring
          _ = _ := by rw [Real.mul_self_sqrt (hcoeff_nn n)]
      rw [h2, ← mul_assoc, abs_mul, abs_of_nonneg (hcoeff_nn n)]
      exact mul_le_mul_of_nonneg_left h1 (hcoeff_nn n)
    have habs_le : |Real.exp (-(d : ℝ) * V d l * u) *
          ∑ n ∈ Finset.range N, u ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, φ n e| ≤
        ∑ n ∈ Finset.range N, a n * b n := by
      rw [Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => hterm n)
    have hsq1 : (Real.exp (-(d : ℝ) * V d l * u) *
          ∑ n ∈ Finset.range N, u ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, φ n e) ^ 2 ≤
        (∑ n ∈ Finset.range N, a n * b n) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    have hcs_outer := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b
    have ha_sq : ∑ n ∈ Finset.range N, (a n) ^ 2 =
        Real.exp (-(d : ℝ) * V d l * u) *
        ∑ n ∈ Finset.range N, u ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, (φ n e) ^ 2 := by
      rw [Finset.mul_sum]; apply sum_congr rfl; intro n _
      dsimp only [a]; rw [mul_pow, Real.sq_sqrt (hcoeff_nn n),
        Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), mul_assoc]
    have hb_sq : ∑ n ∈ Finset.range N, (b n) ^ 2 =
        Real.exp (-(d : ℝ) * V d l * u) *
        ∑ n ∈ Finset.range N, u ^ n / (n.factorial : ℝ) * ∑ _e : Fin n → E d l, (1 : ℝ) := by
      rw [Finset.mul_sum]; apply sum_congr rfl; intro n _
      dsimp only [b]; rw [mul_pow, Real.sq_sqrt (hcoeff_nn n),
        Real.sq_sqrt (sum_nonneg fun _ _ => zero_le_one), mul_assoc]
    rw [ha_sq, hb_sq] at hcs_outer
    exact hsq1.trans hcs_outer
  have ht1 : Filter.Tendsto (fun N => (Real.exp (-(d : ℝ) * V d l * u) *
      ∑ n ∈ Finset.range N, u ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, φ n e) ^ 2)
      Filter.atTop (nhds ((seqAvg d l u φ) ^ 2)) :=
    (hsum1.hasSum.tendsto_sum_nat.const_mul _).pow 2
  have ht2 : Filter.Tendsto (fun N =>
      (Real.exp (-(d : ℝ) * V d l * u) *
        ∑ n ∈ Finset.range N, u ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, (φ n e) ^ 2) *
      (Real.exp (-(d : ℝ) * V d l * u) *
        ∑ n ∈ Finset.range N, u ^ n / (n.factorial : ℝ) * ∑ _e : Fin n → E d l, (1 : ℝ)))
      Filter.atTop (nhds (seqAvg d l u (fun n e => (φ n e) ^ 2) * seqAvg d l u (fun _ _ => (1 : ℝ)))) :=
    (hsum2.hasSum.tendsto_sum_nat.const_mul _).mul (hsum0.hasSum.tendsto_sum_nat.const_mul _)
  have hlim := le_of_tendsto_of_tendsto ht1 ht2 (Filter.Eventually.of_forall hfin)
  rwa [seqAvg_const, mul_one] at hlim

/-- Sum linearity of `seqAvg` over a finite index set `s`. -/
lemma seqAvg_sum {ι : Type*} {d l : ℕ} (u : ℝ) (s : Finset ι)
    (φ : ι → ∀ n : ℕ, (Fin n → E d l) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ i ∈ s, ∀ n e, |φ i n e| ≤ B) :
    seqAvg d l u (fun n e => ∑ i ∈ s, φ i n e) = ∑ i ∈ s, seqAvg d l u (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [seqAvg]
  | insert a t ha ih =>
    have hbd_t : ∀ i ∈ t, ∀ n e, |φ i n e| ≤ B := fun i hi => hbd i (mem_insert_of_mem hi)
    have hbd_sum : ∀ n e, |∑ i ∈ t, φ i n e| ≤ (t.card : ℝ) * B := fun n e => by
      calc |∑ i ∈ t, φ i n e| ≤ ∑ i ∈ t, |φ i n e| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ t, B := sum_le_sum fun i hi => hbd_t i hi n e
        _ = (t.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
    have hrew : (fun n e => ∑ i ∈ insert a t, φ i n e) =
        fun n e => φ a n e + ∑ i ∈ t, φ i n e := by
      funext n e; exact sum_insert ha
    rw [hrew, sum_insert ha, ← ih hbd_t]
    exact seqAvg_add d l u (B := max B ((t.card : ℝ) * B)) (le_trans hB (le_max_left _ _))
      (fun n e => (hbd a (mem_insert_self a t) n e).trans (le_max_left _ _))
      (fun n e => (hbd_sum n e).trans (le_max_right _ _))

/-- Translation of a word conjugates its `step` product by `Equiv.addRight z`. -/
lemma list_prod_transEdge {d l : ℕ} (z : X d l) (w : List (E d l)) :
    ((w.map (transEdge z)).map (step d l)).prod =
      Equiv.addRight z * (w.map (step d l)).prod * (Equiv.addRight z)⁻¹ := by
  induction w with
  | nil => simp only [List.map_nil, List.prod_nil, mul_one, mul_inv_cancel]
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, ih, step_transEdge]
    group

/-- Number of translations `δ : X d l` where `S` and `S.image (transEdge δ)` intersect is `≤ S.card ^ 2`. -/
lemma card_overlap_trans_le {d l : ℕ} (S : Finset (E d l)) :
    (univ.filter (fun δ : X d l => ¬ Disjoint S (S.image (transEdge δ)))).card ≤ S.card ^ 2 := by
  classical
  have hsub : univ.filter (fun δ : X d l => ¬ Disjoint S (S.image (transEdge δ))) ⊆
      (S ×ˢ S).image (fun p : E d l × E d l => p.1.1 - p.2.1) := by
    intro δ hδ
    have hnd := (mem_filter.mp hδ).2
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨e₁, he₁S, he₁im⟩
    rcases mem_image.mp he₁im with ⟨e₂, he₂S, heq⟩
    refine mem_image.mpr ⟨(e₁, e₂), mem_product.mpr ⟨he₁S, he₂S⟩, ?_⟩
    have h1 : e₂.1 + δ = e₁.1 := congrArg Prod.fst heq
    rw [← h1, add_sub_cancel_left]
  calc _ ≤ ((S ×ˢ S).image (fun p : E d l × E d l => p.1.1 - p.2.1)).card := card_le_card hsub
    _ ≤ (S ×ˢ S).card := card_image_le
    _ = S.card ^ 2 := by rw [card_product, sq]

/-- Core Q25 word-reconnection total-variation bound: for ANY word `(w, S)` satisfying
the support and commutation hypotheses, ANY `0 < u ≤ a`, and ANY bounded observable `|F| ≤ 1`,
averaging `F (σ * (addRight z * π_w * (addRight z)⁻¹))` over uniform `z : X d l` differs from
`avg d l a F` by at most `2 * |S| * u + |S| / √(V * u^|w| / |w|!)`. -/
theorem avg_word_reconnect_diff_le {d l : ℕ} (S : Finset (E d l)) (w : List (E d l))
    (hw_sub : ∀ e ∈ w, e ∈ S)
    (hcomm : ∀ e ∉ S, ∀ e' ∈ w, step d l e * step d l e' = step d l e' * step d l e)
    {a u : ℝ} (hu_pos : 0 < u) (hua : u ≤ a)
    (F : Equiv.Perm (X d l) → ℝ) (hF : ∀ σ, |F σ| ≤ 1) :
    let π_w := (w.map (step d l)).prod
    |(1 / (V d l : ℝ)) * ∑ z : X d l,
        avg d l a (fun σ => F (σ * (Equiv.addRight z * π_w * (Equiv.addRight z)⁻¹))) -
      avg d l a F| ≤
      2 * (S.card : ℝ) * u +
      (S.card : ℝ) / Real.sqrt ((V d l : ℝ) * (u ^ w.length / (w.length.factorial : ℝ))) := by
  classical
  intro π_w
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hc_pos : 0 < u ^ w.length / (w.length.factorial : ℝ) := by
    have := Nat.factorial_pos w.length; positivity
  set c_w : ℝ := u ^ w.length / (w.length.factorial : ℝ)
  set p_av : ℝ := Real.exp (-(S.card : ℝ) * u)
  have hpav_pos : 0 < p_av := Real.exp_pos _
  have hpav_le1 : p_av ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) S.card])
  -- Split `a = u + (a - u)` via `avg_split_left`, putting the suffix `net` on the right:
  let H (σ₁ : Equiv.Perm (X d l)) : ℝ := avg d l (a - u) (fun σ₂ => F (σ₂ * σ₁))
  have hH_bd : ∀ σ₁, |H σ₁| ≤ 1 := fun σ₁ => by
    dsimp only [H]
    exact (avg_abs_le d l (by linarith) _).trans
      ((avg_mono d l (a - u) (by linarith) _ (fun _ => 1) fun σ₂ => hF (σ₂ * σ₁)).trans_eq
        (avg_const d l (a - u) 1))
  have hsplit_F : ∀ ρ : Equiv.Perm (X d l),
      avg d l a (fun σ => F (σ * ρ)) = seqAvg d l u (fun n e => H (net d l n e * ρ)) := fun ρ => by
    have h1 : a = u + (a - u) := by ring
    conv_lhs => rw [h1]
    rw [avg_split_left d l hu_pos.le (by linarith) (fun σ => F (σ * ρ)), avg_eq_seqAvg]
    apply congrArg (seqAvg d l u); funext n e
    dsimp only [H]; apply congrArg (avg d l (a - u)); funext σ₂; rw [mul_assoc]
  -- Translated edge sets `S_z` and words `w_z`:
  let S_z (z : X d l) : Finset (E d l) := S.image (transEdge z)
  let w_z (z : X d l) : List (E d l) := w.map (transEdge z)
  have hSz_card : ∀ z, (S_z z).card = S.card := fun z =>
    card_image_of_injective S (transEdge_bijective z).1
  have hwz_len : ∀ z, (w_z z).length = w.length := fun z => List.length_map _
  have hwz_sub : ∀ z, ∀ e ∈ w_z z, e ∈ S_z z := fun z e he => by
    rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    exact mem_image.mpr ⟨e₀, hw_sub e₀ he₀, rfl⟩
  have hwz_comm : ∀ z, ∀ e ∉ S_z z, ∀ e' ∈ w_z z,
      step d l e * step d l e' = step d l e' * step d l e := fun z e he e' he' => by
    rcases List.mem_map.mp he' with ⟨e₀', he₀', rfl⟩
    set e₀ := transEdge (-z) e
    have he_eq : e = transEdge z e₀ := by unfold e₀ transEdge; ext <;> simp
    have he0_not : e₀ ∉ S := fun h => he (mem_image.mpr ⟨e₀, h, he_eq.symm⟩)
    have hst1 : step d l e = Equiv.addRight z * step d l e₀ * (Equiv.addRight z)⁻¹ := by
      rw [he_eq, step_transEdge]
    have hst2 : step d l (transEdge z e₀') = Equiv.addRight z * step d l e₀' * (Equiv.addRight z)⁻¹ :=
      step_transEdge z e₀'
    rw [hst1, hst2]
    have hc := hcomm e₀ he0_not e₀' he₀'
    calc (Equiv.addRight z * step d l e₀ * (Equiv.addRight z)⁻¹) *
            (Equiv.addRight z * step d l e₀' * (Equiv.addRight z)⁻¹)
        = Equiv.addRight z * (step d l e₀ * step d l e₀') * (Equiv.addRight z)⁻¹ := by group
      _ = Equiv.addRight z * (step d l e₀' * step d l e₀) * (Equiv.addRight z)⁻¹ := by rw [hc]
      _ = _ := by group
  -- Step 1: Word-insertion replacement error for each `z` is `≤ |S| * u`:
  let indW (z : X d l) (L : List (E d l)) : ℝ := if L = w_z z then 1 / c_w else 0
  have hindW_bd : ∀ z L, |indW z L| ≤ 1 / c_w := fun z L => by
    dsimp only [indW]; split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_zero]; positivity
  have hrep_z : ∀ z : X d l,
      |avg d l a (fun σ => F (σ * (Equiv.addRight z * π_w * (Equiv.addRight z)⁻¹))) -
        seqAvg d l u (fun n e => indW z (subseqIn (S_z z) n e) * H (net d l n e))| ≤
      (S.card : ℝ) * u := by
    intro z
    rw [hsplit_F]
    have hins := seqAvg_word_insert (S_z z) (w_z z) (hwz_sub z) (hwz_comm z) hu_pos.le H
    rw [hwz_len z, list_prod_transEdge z w] at hins
    have hscaled : seqAvg d l u (fun n e => indW z (subseqIn (S_z z) n e) * H (net d l n e)) =
        seqAvg d l u (fun n e => if subseqIn (S_z z) n e = [] then
          H (net d l n e * (Equiv.addRight z * π_w * (Equiv.addRight z)⁻¹)) else 0) := by
      have hrew : (fun n e => indW z (subseqIn (S_z z) n e) * H (net d l n e)) =
          fun n e => (1 / c_w) * (if subseqIn (S_z z) n e = w_z z then H (net d l n e) else 0) := by
        funext n e; dsimp only [indW]; split_ifs <;> ring
      rw [hrew, seqAvg_mul_const, hins, ← mul_assoc, one_div_mul_cancel hc_pos.ne', one_mul]
    rw [hscaled, ← seqAvg_sub d l u (B := 1) zero_le_one
        (fun n e => hH_bd _) (fun n e => by split_ifs; exact hH_bd _; simp)]
    have hsub_eq : (fun n e => H (net d l n e * (Equiv.addRight z * π_w * (Equiv.addRight z)⁻¹)) -
          if subseqIn (S_z z) n e = [] then
            H (net d l n e * (Equiv.addRight z * π_w * (Equiv.addRight z)⁻¹)) else 0) =
        fun n e => if subseqIn (S_z z) n e ≠ [] then
          H (net d l n e * (Equiv.addRight z * π_w * (Equiv.addRight z)⁻¹)) else 0 := by
      funext n e; by_cases h : subseqIn (S_z z) n e = [] <;> simp [h]
    rw [hsub_eq]
    have hle_ind : ∀ n e,
        |if subseqIn (S_z z) n e ≠ [] then
          H (net d l n e * (Equiv.addRight z * π_w * (Equiv.addRight z)⁻¹)) else 0| ≤
        if subseqIn (S_z z) n e ≠ [] then (1 : ℝ) else 0 := fun n e => by
      split_ifs; exact hH_bd _; simp
    have hpos_ub := seqAvg_le_seqAvg d l hu_pos.le (B := 1) zero_le_one
      (fun n e => by split_ifs; exact hH_bd _; simp)
      (fun n e => by split_ifs <;> norm_num)
      (fun n e => (le_abs_self _).trans (hle_ind n e))
    have hneg_ub := seqAvg_le_seqAvg d l hu_pos.le (B := 1) zero_le_one
      (fun n e => by rw [abs_neg]; split_ifs; exact hH_bd _; simp)
      (fun n e => by split_ifs <;> norm_num)
      (fun n e => (neg_le_abs _).trans (hle_ind n e))
    have hnotav := seqAvg_not_avoid_le (S_z z) hu_pos.le
    rw [hSz_card z] at hnotav
    have heq_ne : (fun n e => if subseqIn (S_z z) n e ≠ [] then (1 : ℝ) else 0) =
        fun n e => if subseqIn (S_z z) n e = [] then 0 else 1 := by
      funext n e; by_cases h : subseqIn (S_z z) n e = [] <;> simp [h]
    rw [heq_ne] at hpos_ub hneg_ub
    rw [abs_le]
    refine ⟨?_, hpos_ub.trans hnotav⟩
    have hneg' : -seqAvg d l u (fun n e => if subseqIn (S_z z) n e ≠ [] then
        H (net d l n e * (Equiv.addRight z * π_w * (Equiv.addRight z)⁻¹)) else 0) =
        seqAvg d l u (fun n e => -(if subseqIn (S_z z) n e ≠ [] then
          H (net d l n e * (Equiv.addRight z * π_w * (Equiv.addRight z)⁻¹)) else 0)) := by
      rw [← neg_one_mul, ← seqAvg_mul_const]; apply congrArg (seqAvg d l u); funext n e; ring
    linarith [hneg'.symm ▸ hneg_ub, hnotav]
  -- Step 2: Centered indicator `φ_z L := indW z L - p_av` has mean `0` and second moment `≤ 1 / c_w`:
  let φ_z (z : X d l) (L : List (E d l)) : ℝ := indW z L - p_av
  have hφ_bd : ∀ z L, |φ_z z L| ≤ 1 / c_w + 1 := fun z L => by
    dsimp only [φ_z]
    calc |indW z L - p_av| ≤ |indW z L| + |p_av| := abs_sub _ _
      _ ≤ 1 / c_w + 1 := (add_le_add (hindW_bd z L) (by rw [abs_of_pos hpav_pos]; exact hpav_le1))
  have hφ_mean : ∀ z : X d l, seqAvg d l u (fun n e => φ_z z (subseqIn (S_z z) n e)) = 0 := fun z => by
    have h1 := seqAvg_word_insert (S_z z) (w_z z) (hwz_sub z) (hwz_comm z) hu_pos.le (fun _ => (1 : ℝ))
    rw [hwz_len z, seqAvg_avoid_eq (S_z z) u, hSz_card z] at h1
    have h2 : seqAvg d l u (fun n e => indW z (subseqIn (S_z z) n e)) = p_av := by
      have hrew : (fun n e => indW z (subseqIn (S_z z) n e)) =
          fun n e => (1 / c_w) * (if subseqIn (S_z z) n e = w_z z then (1 : ℝ) else 0) := by
        funext n e; dsimp only [indW]; split_ifs <;> ring
      rw [hrew, seqAvg_mul_const, h1, ← mul_assoc, one_div_mul_cancel hc_pos.ne', one_mul]
    rw [seqAvg_sub d l u (B := max (1 / c_w) 1) (le_trans zero_le_one (le_max_right _ _))
        (fun n e => (hindW_bd z _).trans (le_max_left _ _))
        (fun _ _ => by rw [abs_of_pos hpav_pos]; exact hpav_le1.trans (le_max_right _ _)),
        h2, seqAvg_const, sub_self]
  have hφ_sq : ∀ z : X d l, seqAvg d l u (fun n e => (φ_z z (subseqIn (S_z z) n e)) ^ 2) ≤ 1 / c_w := fun z => by
    have h1 := seqAvg_word_insert (S_z z) (w_z z) (hwz_sub z) (hwz_comm z) hu_pos.le (fun _ => (1 : ℝ))
    rw [hwz_len z, seqAvg_avoid_eq (S_z z) u, hSz_card z] at h1
    have hind_sq : seqAvg d l u (fun n e => (indW z (subseqIn (S_z z) n e)) ^ 2) = p_av / c_w := by
      have hrew : (fun n e => (indW z (subseqIn (S_z z) n e)) ^ 2) =
          fun n e => (1 / c_w ^ 2) * (if subseqIn (S_z z) n e = w_z z then (1 : ℝ) else 0) := by
        funext n e; dsimp only [indW]; split_ifs <;> ring
      rw [hrew, seqAvg_mul_const, h1]
      dsimp only [c_w, p_av]
      have hfac : (w.length.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have huw : u ^ w.length ≠ 0 := pow_ne_zero _ hu_pos.ne'
      field_simp [hfac, huw]
    have hmean_ind : seqAvg d l u (fun n e => indW z (subseqIn (S_z z) n e)) = p_av := by
      have hrew : (fun n e => indW z (subseqIn (S_z z) n e)) =
          fun n e => (1 / c_w) * (if subseqIn (S_z z) n e = w_z z then (1 : ℝ) else 0) := by
        funext n e; dsimp only [indW]; split_ifs <;> ring
      rw [hrew, seqAvg_mul_const, h1, ← mul_assoc, one_div_mul_cancel hc_pos.ne', one_mul]
    have hexp : (fun n e => (φ_z z (subseqIn (S_z z) n e)) ^ 2) =
        fun n e => (indW z (subseqIn (S_z z) n e)) ^ 2 -
          (2 * p_av * indW z (subseqIn (S_z z) n e) - p_av ^ 2) := by
      funext n e; dsimp only [φ_z]; ring
    rw [hexp, seqAvg_sub d l u (B := max ((1 / c_w) ^ 2) (2 * (1 / c_w) + 1)) (by positivity)
        (fun n e => by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (hindW_bd z _) 2).trans (le_max_left _ _))
        (fun n e => by
          calc |2 * p_av * indW z (subseqIn (S_z z) n e) - p_av ^ 2|
              ≤ |2 * p_av * indW z (subseqIn (S_z z) n e)| + |p_av ^ 2| := abs_sub _ _
            _ ≤ 2 * (1 / c_w) + 1 := by
                have h1' : |2 * p_av * indW z (subseqIn (S_z z) n e)| ≤ 2 * (1 / c_w) := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hpav_pos]
                  have h2p : 2 * p_av ≤ 2 := by linarith
                  exact (mul_le_mul h2p (hindW_bd z _) (abs_nonneg _) (by norm_num))
                have h2' : |p_av ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
                linarith
            _ ≤ _ := le_max_right _ _),
        seqAvg_sub d l u (B := max (2 * (1 / c_w)) 1) (le_trans zero_le_one (le_max_right _ _))
        (fun n e => by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hpav_pos]
          have h2p : 2 * p_av ≤ 2 := by linarith
          exact (mul_le_mul h2p (hindW_bd z _) (abs_nonneg _) (by norm_num)).trans (le_max_left _ _))
        (fun _ _ => by rw [abs_of_nonneg (sq_nonneg _)]; exact (by nlinarith : p_av ^ 2 ≤ 1).trans (le_max_right _ _)),
        seqAvg_mul_const (c := 2 * p_av), hmean_ind, hind_sq, seqAvg_const]
    have hdiv : p_av / c_w ≤ 1 / c_w := div_le_div_of_nonneg_right hpav_le1 hc_pos.le
    nlinarith [sq_nonneg p_av]
  -- Step 3: Variance of `G n e := (1 / V) * ∑ z, φ_z z (subseqIn (S_z z) n e)` is `≤ S.card^2 / (V * c_w)`:
  let G (n : ℕ) (e : Fin n → E d l) : ℝ :=
    (1 / (V d l : ℝ)) * ∑ z : X d l, φ_z z (subseqIn (S_z z) n e)
  have hG_bd : ∀ n e, |G n e| ≤ 1 / c_w + 1 := fun n e => by
    dsimp only [G]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (V d l : ℝ)) * |∑ z : X d l, φ_z z (subseqIn (S_z z) n e)|
        ≤ (1 / (V d l : ℝ)) * ∑ z : X d l, |φ_z z (subseqIn (S_z z) n e)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (V d l : ℝ)) * ∑ _z : X d l, (1 / c_w + 1) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => hφ_bd z _) (by positivity)
      _ = 1 / c_w + 1 := by
          rw [sum_const, card_univ, card_X, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul]
  have hG_sq : seqAvg d l u (fun n e => (G n e) ^ 2) ≤ (S.card : ℝ) ^ 2 / ((V d l : ℝ) * c_w) := by
    have hexp : (fun n e => (G n e) ^ 2) = fun n e =>
        (1 / (V d l : ℝ) ^ 2) * ∑ z₁ : X d l, ∑ z₂ : X d l,
          φ_z z₁ (subseqIn (S_z z₁) n e) * φ_z z₂ (subseqIn (S_z z₂) n e) := by
      funext n e; dsimp only [G]; rw [mul_pow, sq (∑ z : X d l, _), sum_mul]
      simp_rw [mul_sum]; ring
    rw [hexp, seqAvg_mul_const]
    have hB_prod : 0 ≤ (1 / c_w + 1) ^ 2 := sq_nonneg _
    have hprod_bd : ∀ z₁ z₂ n e, |φ_z z₁ (subseqIn (S_z z₁) n e) * φ_z z₂ (subseqIn (S_z z₂) n e)| ≤
        (1 / c_w + 1) ^ 2 := fun z₁ z₂ n e => by
      rw [abs_mul, sq]
      exact mul_le_mul (hφ_bd z₁ _) (hφ_bd z₂ _) (abs_nonneg _) (by positivity)
    rw [seqAvg_sum u univ (fun z₁ n e => ∑ z₂ : X d l, φ_z z₁ (subseqIn (S_z z₁) n e) * φ_z z₂ (subseqIn (S_z z₂) n e))
        (B := (V d l : ℝ) * (1 / c_w + 1) ^ 2) (by positivity) (fun z₁ _ n e => by
          calc |∑ z₂ : X d l, φ_z z₁ (subseqIn (S_z z₁) n e) * φ_z z₂ (subseqIn (S_z z₂) n e)|
              ≤ ∑ z₂ : X d l, |φ_z z₁ (subseqIn (S_z z₁) n e) * φ_z z₂ (subseqIn (S_z z₂) n e)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _z₂ : X d l, (1 / c_w + 1) ^ 2 := sum_le_sum fun z₂ _ => hprod_bd z₁ z₂ n e
            _ = (V d l : ℝ) * (1 / c_w + 1) ^ 2 := by rw [sum_const, card_univ, card_X, nsmul_eq_mul])]
    have hcov_bd : ∀ z₁ z₂ : X d l,
        seqAvg d l u (fun n e => φ_z z₁ (subseqIn (S_z z₁) n e) * φ_z z₂ (subseqIn (S_z z₂) n e)) ≤
        if Disjoint (S_z z₁) (S_z z₂) then (0 : ℝ) else 1 / c_w := by
      intro z₁ z₂
      by_cases hdisj : Disjoint (S_z z₁) (S_z z₂)
      · rw [if_pos hdisj, seqAvg_disjoint_indep hdisj u (φ_z z₁) (φ_z z₂) (B := 1 / c_w + 1) (by positivity)
            (hφ_bd z₁) (hφ_bd z₂), hφ_mean z₁, zero_mul]
      · rw [if_neg hdisj]
        have hpt : ∀ n e, φ_z z₁ (subseqIn (S_z z₁) n e) * φ_z z₂ (subseqIn (S_z z₂) n e) ≤
            (1 / 2 : ℝ) * ((φ_z z₁ (subseqIn (S_z z₁) n e)) ^ 2 + (φ_z z₂ (subseqIn (S_z z₂) n e)) ^ 2) :=
          fun n e => by nlinarith [sq_nonneg (φ_z z₁ (subseqIn (S_z z₁) n e) - φ_z z₂ (subseqIn (S_z z₂) n e))]
        have hle := seqAvg_le_seqAvg d l hu_pos.le (B := (1 / c_w + 1) ^ 2) hB_prod
          (fun n e => hprod_bd z₁ z₂ n e)
          (fun n e => by
            rw [abs_of_nonneg (by positivity)]
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hφ_bd z₁ (subseqIn (S_z z₁) n e)) 2
            have h2 := pow_le_pow_left₀ (abs_nonneg _) (hφ_bd z₂ (subseqIn (S_z z₂) n e)) 2
            rw [sq_abs] at h1 h2; linarith)
          hpt
        rw [seqAvg_mul_const, seqAvg_add d l u (B := (1 / c_w + 1) ^ 2) hB_prod
            (fun n e => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd z₁ _) 2)
            (fun n e => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd z₂ _) 2)] at hle
        linarith [hφ_sq z₁, hφ_sq z₂]
    have hsum_bd : ∑ z₁ : X d l, seqAvg d l u (fun n e => ∑ z₂ : X d l,
          φ_z z₁ (subseqIn (S_z z₁) n e) * φ_z z₂ (subseqIn (S_z z₂) n e)) ≤
        (V d l : ℝ) * ((S.card : ℝ) ^ 2 * (1 / c_w)) := by
      calc ∑ z₁ : X d l, seqAvg d l u (fun n e => ∑ z₂ : X d l,
              φ_z z₁ (subseqIn (S_z z₁) n e) * φ_z z₂ (subseqIn (S_z z₂) n e))
          = ∑ z₁ : X d l, ∑ z₂ : X d l,
              seqAvg d l u (fun n e => φ_z z₁ (subseqIn (S_z z₁) n e) * φ_z z₂ (subseqIn (S_z z₂) n e)) := by
            apply sum_congr rfl; intro z₁ _
            exact seqAvg_sum u univ (fun z₂ n e => φ_z z₁ (subseqIn (S_z z₁) n e) * φ_z z₂ (subseqIn (S_z z₂) n e))
              hB_prod (fun z₂ _ => hprod_bd z₁ z₂)
        _ ≤ ∑ z₁ : X d l, ∑ z₂ : X d l, (if Disjoint (S_z z₁) (S_z z₂) then (0 : ℝ) else 1 / c_w) :=
            sum_le_sum fun z₁ _ => sum_le_sum fun z₂ _ => hcov_bd z₁ z₂
        _ ≤ ∑ _z₁ : X d l, ((S.card : ℝ) ^ 2 * (1 / c_w)) := by
            apply sum_le_sum; intro z₁ _
            have hshift : ∑ z₂ : X d l, (if Disjoint (S_z z₁) (S_z z₂) then (0 : ℝ) else 1 / c_w) =
                ∑ δ : X d l, if ¬ Disjoint S (S.image (transEdge δ)) then 1 / c_w else (0 : ℝ) := by
              rw [← Equiv.sum_comp (Equiv.addLeft z₁)]
              apply sum_congr rfl; intro δ _
              have hdisj_iff : Disjoint (S_z z₁) (S_z (z₁ + δ)) ↔ Disjoint S (S.image (transEdge δ)) := by
                have him : S_z (z₁ + δ) = (S.image (transEdge δ)).image (transEdge z₁) := by
                  ext e; simp only [S_z, mem_image]
                  constructor
                  · rintro ⟨a, ha, rfl⟩
                    refine ⟨transEdge δ a, ⟨a, ha, rfl⟩, ?_⟩
                    unfold transEdge; ext <;> simp [add_comm, add_assoc]
                  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
                    refine ⟨a, ha, ?_⟩
                    unfold transEdge; ext <;> simp [add_comm, add_assoc]
                rw [him, Finset.disjoint_left, Finset.disjoint_left]
                constructor
                · intro h e he1 he2; exact h (mem_image.mpr ⟨e, he1, rfl⟩) (mem_image.mpr ⟨e, he2, rfl⟩)
                · intro h e he1 he2
                  rcases mem_image.mp he1 with ⟨a, ha, rfl⟩
                  rcases mem_image.mp he2 with ⟨b, hb, hab⟩
                  exact h ha (((transEdge_bijective z₁).1 hab) ▸ hb)
              by_cases h : Disjoint S (S.image (transEdge δ))
              · simp [Equiv.coe_addLeft, hdisj_iff.mpr h, h]
              · simp [Equiv.coe_addLeft, (mt hdisj_iff.mp) h, h]
            rw [hshift, ← sum_filter, sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_overlap_trans_le S) (by positivity)
        _ = (V d l : ℝ) * ((S.card : ℝ) ^ 2 * (1 / c_w)) := by
            rw [sum_const, card_univ, card_X, nsmul_eq_mul]
    calc (1 / (V d l : ℝ) ^ 2) * ∑ z₁ : X d l, seqAvg d l u (fun n e => ∑ z₂ : X d l,
            φ_z z₁ (subseqIn (S_z z₁) n e) * φ_z z₂ (subseqIn (S_z z₂) n e))
        ≤ (1 / (V d l : ℝ) ^ 2) * ((V d l : ℝ) * ((S.card : ℝ) ^ 2 * (1 / c_w))) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = (S.card : ℝ) ^ 2 / ((V d l : ℝ) * c_w) := by field_simp [hV_pos.ne', hc_pos.ne']
  -- Step 4: Bound `|seqAvg u (G * H)| ≤ seqAvg u |G| ≤ |S| / √(V * c_w)` by Cauchy-Schwarz:
  have hGH_le : |seqAvg d l u (fun n e => G n e * H (net d l n e))| ≤
      (S.card : ℝ) / Real.sqrt ((V d l : ℝ) * c_w) := by
    have hpt_bd : ∀ n e, |G n e * H (net d l n e)| ≤ |G n e| := fun n e => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hH_bd _)
    have hpos_ub := seqAvg_le_seqAvg d l hu_pos.le (B := 1 / c_w + 1) (by positivity)
      (fun n e => (hpt_bd n e).trans (hG_bd n e))
      (fun n e => by rw [abs_abs]; exact hG_bd n e)
      (fun n e => (le_abs_self _).trans (hpt_bd n e))
    have hneg_ub := seqAvg_le_seqAvg d l hu_pos.le (B := 1 / c_w + 1) (by positivity)
      (fun n e => by rw [abs_neg]; exact (hpt_bd n e).trans (hG_bd n e))
      (fun n e => by rw [abs_abs]; exact hG_bd n e)
      (fun n e => (neg_le_abs _).trans (hpt_bd n e))
    have habs_GH : |seqAvg d l u (fun n e => G n e * H (net d l n e))| ≤
        seqAvg d l u (fun n e => |G n e|) := by
      rw [abs_le]
      refine ⟨?_, hpos_ub⟩
      have hneg' : -seqAvg d l u (fun n e => G n e * H (net d l n e)) =
          seqAvg d l u (fun n e => -(G n e * H (net d l n e))) := by
        rw [← neg_one_mul, ← seqAvg_mul_const]; apply congrArg (seqAvg d l u); funext n e; ring
      linarith [hneg'.symm ▸ hneg_ub]
    have hcs := seqAvg_cs_sq hu_pos.le (by positivity : (0 : ℝ) ≤ 1 / c_w + 1)
      (fun n e => |G n e|) (fun n e => by rw [abs_abs]; exact hG_bd n e)
    simp_rw [sq_abs] at hcs
    have hnn : 0 ≤ seqAvg d l u (fun n e => |G n e|) := by
      rw [← seqAvg_const d l u 0]
      exact seqAvg_le_seqAvg d l hu_pos.le (B := 1 / c_w + 1) (by positivity)
        (fun _ _ => by rw [abs_zero]; positivity)
        (fun n e => by rw [abs_abs]; exact hG_bd n e) (fun _ _ => abs_nonneg _)
    have hsq_rhs : ((S.card : ℝ) / Real.sqrt ((V d l : ℝ) * c_w)) ^ 2 =
        (S.card : ℝ) ^ 2 / ((V d l : ℝ) * c_w) := by
      rw [div_pow, Real.sq_sqrt (mul_pos hV_pos hc_pos).le]
    have hsr := Real.sqrt_le_sqrt ((hcs.trans hG_sq).trans_eq hsq_rhs.symm)
    rw [Real.sqrt_sq hnn, Real.sqrt_sq (by positivity)] at hsr
    exact habs_GH.trans hsr
  -- Step 5: Assemble the three pieces via triangle inequality!
  have havg_rep : (1 / (V d l : ℝ)) * ∑ z : X d l,
        seqAvg d l u (fun n e => indW z (subseqIn (S_z z) n e) * H (net d l n e)) -
      p_av * avg d l a F =
      seqAvg d l u (fun n e => G n e * H (net d l n e)) := by
    have hF_eq : avg d l a F = seqAvg d l u (fun n e => H (net d l n e)) := by
      have := hsplit_F 1; simpa using this
    rw [hF_eq, ← seqAvg_mul_const]
    rw [← seqAvg_sum u univ (fun z n e => indW z (subseqIn (S_z z) n e) * H (net d l n e))
        (B := 1 / c_w) (by positivity)
        (fun z _ n e => by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hH_bd _)).trans (hindW_bd z _)),
        ← seqAvg_mul_const,
        ← seqAvg_sub d l u (B := max (1 / c_w) 1) (le_trans zero_le_one (le_max_right _ _))
        (fun n e => by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc (1 / (V d l : ℝ)) * |∑ z : X d l, indW z (subseqIn (S_z z) n e) * H (net d l n e)|
              ≤ (1 / (V d l : ℝ)) * ∑ z : X d l, (1 / c_w) :=
                mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => by
                  rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hH_bd _)).trans (hindW_bd z _)))
                  (by positivity)
            _ = 1 / c_w := by rw [sum_const, card_univ, card_X, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul]
            _ ≤ _ := le_max_left _ _)
        (fun n e => by
          rw [abs_mul, abs_of_pos hpav_pos]
          exact ((mul_le_of_le_one_right hpav_pos.le (hH_bd _)).trans hpav_le1).trans (le_max_right _ _))]
    apply congrArg (seqAvg d l u); funext n e
    dsimp only [G, φ_z]
    rw [sum_sub_distrib, sum_const, card_univ, card_X, nsmul_eq_mul, mul_sub,
        ← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul, sub_mul, mul_assoc, sum_mul]
  have hT1 : |(1 / (V d l : ℝ)) * ∑ z : X d l,
        avg d l a (fun σ => F (σ * (Equiv.addRight z * π_w * (Equiv.addRight z)⁻¹))) -
      (1 / (V d l : ℝ)) * ∑ z : X d l,
        seqAvg d l u (fun n e => indW z (subseqIn (S_z z) n e) * H (net d l n e))| ≤
      (S.card : ℝ) * u := by
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (V d l : ℝ)) * |∑ z : X d l, _|
        ≤ (1 / (V d l : ℝ)) * ∑ z : X d l, |avg d l a (fun σ => F (σ * (Equiv.addRight z * π_w * (Equiv.addRight z)⁻¹))) -
            seqAvg d l u (fun n e => indW z (subseqIn (S_z z) n e) * H (net d l n e))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (V d l : ℝ)) * ∑ _z : X d l, ((S.card : ℝ) * u) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => hrep_z z) (by positivity)
      _ = (S.card : ℝ) * u := by
          rw [sum_const, card_univ, card_X, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul]
  have hT3 : |p_av * avg d l a F - avg d l a F| ≤ (S.card : ℝ) * u := by
    have hFavg : |avg d l a F| ≤ 1 :=
      (avg_abs_le d l (by linarith) F).trans
        ((avg_mono d l a (by linarith) _ (fun _ => 1) hF).trans_eq (avg_const d l a 1))
    have he : 1 - p_av ≤ (S.card : ℝ) * u := by
      have := Real.add_one_le_exp (-(S.card : ℝ) * u); dsimp only [p_av]; linarith
    have heq : p_av * avg d l a F - avg d l a F = -(1 - p_av) * avg d l a F := by ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_right (by linarith) hFavg).trans he
  have hsplit_tri :
      (1 / (V d l : ℝ)) * ∑ z : X d l,
          avg d l a (fun σ => F (σ * (Equiv.addRight z * π_w * (Equiv.addRight z)⁻¹))) -
        avg d l a F =
      ((1 / (V d l : ℝ)) * ∑ z : X d l,
          avg d l a (fun σ => F (σ * (Equiv.addRight z * π_w * (Equiv.addRight z)⁻¹))) -
        (1 / (V d l : ℝ)) * ∑ z : X d l,
          seqAvg d l u (fun n e => indW z (subseqIn (S_z z) n e) * H (net d l n e))) +
      ((1 / (V d l : ℝ)) * ∑ z : X d l,
          seqAvg d l u (fun n e => indW z (subseqIn (S_z z) n e) * H (net d l n e)) -
        p_av * avg d l a F) +
      (p_av * avg d l a F - avg d l a F) := by ring
  rw [hsplit_tri]
  calc |(_ + _) + _| ≤ |_ + _| + |p_av * avg d l a F - avg d l a F| := abs_add_le _ _
    _ ≤ (|_| + |_|) + |p_av * avg d l a F - avg d l a F| := (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ((S.card : ℝ) * u + (S.card : ℝ) / Real.sqrt ((V d l : ℝ) * c_w)) + (S.card : ℝ) * u := by
        rw [havg_rep]; linarith [hT1, hGH_le, hT3]
    _ = 2 * (S.card : ℝ) * u + (S.card : ℝ) / Real.sqrt ((V d l : ℝ) * c_w) := by ring

end SeqAvgReconnectionTV

/-! ## Section 3: Box-Cutpoint Averaging & Q25 Theorem -/

section BoxCutpointQ25

/-- Type of injective `k`-tuples of relative cutpoints inside `box d l 0 r`. -/
abbrev BoxInj (d l r k : ℕ) : Type := Fin k ↪ { x : X d l // x ∈ box d l 0 r }

/-- Uniform average over all injective `k`-tuples in `box d l 0 r`. -/
noncomputable def boxInjAvg (d l r k : ℕ) (f : BoxInj d l r k → ℝ) : ℝ :=
  (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * ∑ t : BoxInj d l r k, f t

/-- Shifted cutpoint map `i ↦ (t i).1 + z`. -/
def shiftedCut {d l r k : ℕ} (t : BoxInj d l r k) (z : X d l) : Fin k → X d l :=
  fun i => (t i).1 + z

lemma shiftedCut_injective {d l r k : ℕ} (t : BoxInj d l r k) (z : X d l) :
    Function.Injective (shiftedCut t z) := fun _ _ h =>
  t.injective (Subtype.ext (add_right_cancel h))

lemma card_boxInj_pos {d l r k : ℕ} (hr : r ≤ l + 3) (hkr : k ≤ r ^ d) :
    0 < Fintype.card (BoxInj d l r k) := by
  rw [Fintype.card_embedding_eq, Fintype.card_coe, card_box d l 0 r hr, Fintype.card_fin]
  exact Nat.descFactorial_pos.mpr hkr

/-- Section 15.9 eq (Q25) total-variation bound: averaging over uniform `z : X d l`,
uniform `t : BoxInj d l r k`, and uniform `τ : Equiv.Perm (Fin k)` changes `avg d l a F`
by at most `2 * S_bd * u + S_bd / √(V * u^K_bd / K_bd!)` for ANY `|F| ≤ 1` and `0 < u ≤ min 1 a`. -/
theorem avg_box_reconnect_diff_le_Q25 {d l r k : ℕ} (hr : r ≤ l + 3) (hkr : k ≤ r ^ d)
    {a u : ℝ} (hu_pos : 0 < u) (hu1 : u ≤ 1) (hua : u ≤ a)
    (F : Equiv.Perm (X d l) → ℝ) (hF : ∀ σ, |F σ| ≤ 1) :
    let K_bd : ℕ := 2 * d * k * r
    let S_bd : ℕ := 4 * d ^ 2 * k * r
    |(1 / (V d l : ℝ)) * ∑ z : X d l,
        boxInjAvg d l r k (fun t =>
          (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
            avg d l a (fun σ => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))) -
      avg d l a F| ≤
      2 * (S_bd : ℝ) * u +
      (S_bd : ℝ) / Real.sqrt ((V d l : ℝ) * (u ^ K_bd / (K_bd.factorial : ℝ))) := by
  intro K_bd S_bd
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hBI_pos : (0 : ℝ) < (Fintype.card (BoxInj d l r k) : ℝ) := Nat.cast_pos.mpr (card_boxInj_pos hr hkr)
  have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hK_cpos : 0 < u ^ K_bd / (K_bd.factorial : ℝ) := by
    have := Nat.factorial_pos K_bd; positivity
  -- Swap `∑ z` inside `boxInjAvg` and `∑ τ` abstractly (zero `Fintype` unfolding!):
  let G (z : X d l) (t : BoxInj d l r k) (τ : Equiv.Perm (Fin k)) : ℝ :=
    avg d l a (fun σ => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))
  have hswap_gen : ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C]
      (cA cB cC : ℝ) (g : A → B → C → ℝ),
      cA * ∑ z : A, cB * ∑ t : B, cC * ∑ τ : C, g z t τ =
      cB * ∑ t : B, cC * ∑ τ : C, cA * ∑ z : A, g z t τ := by
    intro A B C _ _ _ cA cB cC g
    calc cA * ∑ z : A, cB * ∑ t : B, cC * ∑ τ : C, g z t τ
        = cA * (cB * ∑ z : A, ∑ t : B, cC * ∑ τ : C, g z t τ) := by rw [← mul_sum]
      _ = cB * (cA * ∑ t : B, ∑ z : A, cC * ∑ τ : C, g z t τ) := by rw [sum_comm]; ring
      _ = cB * ∑ t : B, cA * ∑ z : A, cC * ∑ τ : C, g z t τ := by rw [mul_sum]
      _ = cB * ∑ t : B, cC * ∑ τ : C, cA * ∑ z : A, g z t τ := by
          congr 1; apply sum_congr rfl; intro t _
          rw [← mul_sum, sum_comm, ← mul_assoc, mul_comm cA cC, mul_assoc, mul_sum]
  have hswap : (1 / (V d l : ℝ)) * ∑ z : X d l,
        boxInjAvg d l r k (fun t => (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k), G z t τ) -
      avg d l a F =
      boxInjAvg d l r k (fun t =>
        (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
          ((1 / (V d l : ℝ)) * ∑ z : X d l, G z t τ - avg d l a F)) := by
    unfold boxInjAvg
    rw [hswap_gen (X d l) (BoxInj d l r k) (Equiv.Perm (Fin k))
        (1 / (V d l : ℝ)) (1 / (Fintype.card (BoxInj d l r k) : ℝ)) (1 / (k.factorial : ℝ)) G]
    have hconst_bi : (1 / (Fintype.card (BoxInj d l r k) : ℝ)) *
        ∑ _t : BoxInj d l r k, ((1 / (k.factorial : ℝ)) * ∑ _τ : Equiv.Perm (Fin k), avg d l a F) =
        avg d l a F := by
      simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hBI_pos.ne', hkfac_pos.ne']
    conv_lhs => rw [← hconst_bi]
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1; apply sum_congr rfl; intro t _
    rw [← mul_sub, ← sum_sub_distrib]
  -- Bound each `(t, τ)` fiber uniformly:
  have hfiber : ∀ (t : BoxInj d l r k) (τ : Equiv.Perm (Fin k)),
      |(1 / (V d l : ℝ)) * ∑ z : X d l,
          avg d l a (fun σ => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ)) -
        avg d l a F| ≤
      2 * (S_bd : ℝ) * u +
      (S_bd : ℝ) / Real.sqrt ((V d l : ℝ) * (u ^ K_bd / (K_bd.factorial : ℝ))) := by
    intro t τ
    let t0 : Fin k → X d l := fun i => (t i).1
    have ht0_inj : Function.Injective t0 := fun _ _ h => t.injective (Subtype.ext h)
    have ht0_box : ∀ i, t0 i ∈ box d l 0 r := fun i => (t i).2
    obtain ⟨w, S, hwlen, hScard, hprod, hsub, hcomm⟩ := liftPerm_word_spec hr ht0_inj ht0_box τ
    have hrew : ∀ z : X d l,
        liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ =
        Equiv.addRight z * (w.map (step d l)).prod * (Equiv.addRight z)⁻¹ := fun z => by
      rw [hprod]; exact liftPerm_trans ht0_inj z τ
    simp_rw [hrew]
    have hbd := avg_word_reconnect_diff_le S w hsub hcomm hu_pos hua F hF
    have hScard_R : (S.card : ℝ) ≤ (S_bd : ℝ) := by exact_mod_cast hScard
    have hc_mono : u ^ K_bd / (K_bd.factorial : ℝ) ≤ u ^ w.length / (w.length.factorial : ℝ) := by
      have hpow : u ^ K_bd ≤ u ^ w.length := pow_le_pow_of_le_one hu_pos.le hu1 hwlen
      have hfac : (w.length.factorial : ℝ) ≤ (K_bd.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hwlen
      exact div_le_div₀ (by positivity) hpow (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac
    have hsr_mono : Real.sqrt ((V d l : ℝ) * (u ^ K_bd / (K_bd.factorial : ℝ))) ≤
        Real.sqrt ((V d l : ℝ) * (u ^ w.length / (w.length.factorial : ℝ))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hc_mono hV_pos.le)
    have hdiv_le : (S.card : ℝ) / Real.sqrt ((V d l : ℝ) * (u ^ w.length / (w.length.factorial : ℝ))) ≤
        (S_bd : ℝ) / Real.sqrt ((V d l : ℝ) * (u ^ K_bd / (K_bd.factorial : ℝ))) := by
      exact div_le_div₀ (Nat.cast_nonneg _) hScard_R (Real.sqrt_pos.mpr (mul_pos hV_pos hK_cpos)) hsr_mono
    have hterm1 : 2 * (S.card : ℝ) * u ≤ 2 * (S_bd : ℝ) * u := by nlinarith
    exact hbd.trans (add_le_add hterm1 hdiv_le)
  rw [hswap]; unfold boxInjAvg
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * |∑ t : BoxInj d l r k, _|
      ≤ (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * ∑ t : BoxInj d l r k,
          |(1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k), _| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * ∑ _t : BoxInj d l r k,
          (2 * (S_bd : ℝ) * u + (S_bd : ℝ) / Real.sqrt ((V d l : ℝ) * (u ^ K_bd / (K_bd.factorial : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum; intro t _
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc (1 / (k.factorial : ℝ)) * |∑ τ : Equiv.Perm (Fin k), _|
            ≤ (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
                |(1 / (V d l : ℝ)) * ∑ z : X d l,
                    avg d l a (fun σ => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ)) -
                  avg d l a F| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (k.factorial : ℝ)) * ∑ _τ : Equiv.Perm (Fin k),
                (2 * (S_bd : ℝ) * u + (S_bd : ℝ) / Real.sqrt ((V d l : ℝ) * (u ^ K_bd / (K_bd.factorial : ℝ)))) :=
              mul_le_mul_of_nonneg_left (sum_le_sum fun τ _ => hfiber t τ) (by positivity)
          _ = _ := by
              rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
                  ← mul_assoc, one_div_mul_cancel hkfac_pos.ne', one_mul]
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hBI_pos.ne', one_mul]

end BoxCutpointQ25

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
