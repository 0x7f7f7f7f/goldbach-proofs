import Mathlib
import Conjectures.LanglandsBridges.OrthogonalBoundedWidthWitness.Tensor

/- 用删格递推给标准杨表计数，再由左平移矩阵的三角性给出所需的维数下界。 -/

section
/- 令 xᵢ 为第 i 行长度加上该行下面的行数。非法删格要么权重为零，要么使两个 xᵢ 相等。 -/
namespace OW.Count
open Finset
open scoped Classical

variable {r : ℕ}

def good (l : Fin r → ℕ) (i : Fin r) : Prop :=
  0 < l i ∧ ∀ j : Fin r, i < j → l j < l i

abbrev Corner (l : Fin r → ℕ) := {i // good l i}

def down (l : Fin r → ℕ) (i j : Fin r) : ℕ :=
  if j = i then l j - 1 else l j

def shift (i : Fin r) : ℕ := r - 1 - i.val

def top (l : Fin r → ℕ) (i : Fin r) : ℕ := l i + shift i

lemma down_self (l : Fin r → ℕ) (i : Fin r) : down l i i = l i - 1 := by
  simp [down]

lemma down_other (l : Fin r → ℕ) {i j : Fin r} (h : j ≠ i) : down l i j = l j := by
  simp [down, h]

lemma down_le (l : Fin r → ℕ) (i j : Fin r) : down l i j ≤ l j := by
  unfold down
  split <;> omega

lemma down_anti {l : Fin r → ℕ} (ha : Antitone l) {i : Fin r} (hi : good l i) :
    Antitone (down l i) := by
  intro a b hab
  rcases hab.eq_or_lt with he | ht
  · rw [he]
  by_cases he : a = i
  · subst a
    rw [down_self, down_other _ ht.ne']
    have := hi.2 b ht
    omega
  · rw [down_other _ he]
    exact (down_le _ _ _).trans (ha hab)

lemma down_size {l : Fin r → ℕ} {i : Fin r} (hi : good l i) :
    (∑ j, down l i j) + 1 = ∑ j, l j := by
  rw [← add_sum_erase _ (fun j => down l i j) (mem_univ i),
    ← add_sum_erase _ l (mem_univ i), down_self]
  have hs : (∑ j ∈ univ.erase i, down l i j) = ∑ j ∈ univ.erase i, l j :=
    sum_congr rfl fun j h => down_other _ (mem_erase.mp h).1
  rw [hs]
  have := hi.1
  omega

lemma size_zero {l : Fin r → ℕ} (h : (∑ j, l j) = 0) : l = 0 := by
  funext i
  have hle := single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ i)
  change l i = 0
  omega

lemma exists_corner {l : Fin r → ℕ} (hn : 0 < ∑ j, l j) : Nonempty (Corner l) := by
  let s := univ.filter (fun i => 0 < l i)
  have hs : s.Nonempty := by
    by_contra he
    have hall : l = 0 := by
      funext i
      change l i = 0
      by_contra hh
      exact he ⟨i, mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hh⟩⟩
    simp [hall] at hn
  have hp := (mem_filter.mp (s.max'_mem hs)).2
  refine ⟨⟨s.max' hs, hp, ?_⟩⟩
  intro j hj
  by_contra! h
  exact (not_le_of_gt hj) (s.le_max' j (mem_filter.mpr ⟨mem_univ _, hp.trans_le h⟩))

lemma top_down {l : Fin r → ℕ} {i : Fin r} (hi : good l i) :
    top (down l i) = down (top l) i := by
  funext j
  by_cases h : j = i
  · subst j
    rw [down_self]
    unfold top
    rw [down_self]
    have := hi.1
    omega
  · simp only [top, down, ite_eq_right h]

lemma collision {l : Fin r → ℕ} (ha : Antitone l) {i : Fin r} (hi : ¬good l i)
    (hp : 0 < top l i) :
    ∃ j : Fin r, i ≠ j ∧ down (top l) i i = down (top l) i j := by
  have hi' : i.val + 1 < r := by
    by_contra hh
    apply hi
    constructor
    · unfold top shift at hp
      omega
    · intro j hj
      omega
  let j : Fin r := ⟨i.val + 1, hi'⟩
  have hv : j.val = i.val + 1 := rfl
  have hij : i < j := by omega
  have he : l j = l i := by
    refine (ha hij.le).eq_or_lt.resolve_right ?_
    intro hs
    exact hi ⟨Nat.zero_le _ |>.trans_lt hs, fun k hk => (ha (show j ≤ k by omega)).trans_lt hs⟩
  refine ⟨j, hij.ne, ?_⟩
  rw [down_self, down_other _ hij.ne']
  unfold top shift
  omega

end OW.Count

/- 对降阶乘行列式逐项求和。删一格乘以原行权重，所有行相加正好产生总格数因子。 -/
namespace OW.Count
open Finset
open scoped Classical

variable {r : ℕ}

def mat (x : Fin r → ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => ((x i).descFactorial (shift j) : ℤ)

def den (l : Fin r → ℕ) : ℕ := ∏ i, (top l i).factorial

def alt (l : Fin r → ℕ) : ℤ := (mat (top l)).det

lemma det_zero_shape : alt (0 : Fin r → ℕ) = den (0 : Fin r → ℕ) := by
  have htri : (mat (top (0 : Fin r → ℕ))).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hj : shift i < shift j := by unfold shift; omega
    simp [mat, top, Nat.descFactorial_of_lt hj]
  unfold alt den
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [mat, top, Nat.descFactorial_self]

lemma den_pos (l : Fin r → ℕ) : 0 < den l :=
  Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

lemma top_pos {l : Fin r → ℕ} {i : Fin r} (hi : good l i) : 0 < top l i :=
  Nat.add_pos_left hi.1 _

lemma den_step {l : Fin r → ℕ} {i : Fin r} (hi : good l i) :
    top l i * den (down l i) = den l := by
  unfold den
  rw [top_down hi, ← mul_prod_erase _ (fun j => (down (top l) i j).factorial) (mem_univ i),
    ← mul_prod_erase _ (fun j => (top l j).factorial) (mem_univ i), ← mul_assoc]
  congr 1
  · rw [down_self]
    generalize hh : top l i = m
    have h := top_pos hi
    rw [hh] at h
    cases m with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  · exact prod_congr rfl fun j h => congrArg Nat.factorial (down_other _ (mem_erase.mp h).1)

lemma falling_step (x y : ℕ) :
    (x : ℤ) * ((x - 1).descFactorial y : ℤ) =
      ((x : ℤ) - (y : ℤ)) * (x.descFactorial y : ℤ) := by
  have hy : ((x : ℤ) - (y : ℤ)) * (x.descFactorial y : ℤ) =
      (x.descFactorial (y + 1) : ℤ) := by
    by_cases hh : y ≤ x
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hh]
    · rw [Nat.descFactorial_of_lt (not_le.mp hh),
        Nat.descFactorial_of_lt (show x < y + 1 by omega)]
      simp
  rw [hy]
  cases x with
  | zero => simp
  | succ x =>
    rw [Nat.succ_descFactorial_succ, Nat.cast_mul]
    rfl

lemma falling_term (x : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    (x i : ℤ) * (∏ k, mat (down x i) k (σ k)) =
      ((x i : ℤ) - (shift (σ i) : ℤ)) * ∏ k, mat x k (σ k) := by
  rw [← mul_prod_erase _ (fun k => mat (down x i) k (σ k)) (mem_univ i),
    ← mul_prod_erase _ (fun k => mat x k (σ k)) (mem_univ i),
    ← mul_assoc, ← mul_assoc]
  congr 1
  · simp only [mat, Matrix.of_apply, down_self]
    exact falling_step _ _
  · apply prod_congr rfl
    intro k hk
    simp only [mat, Matrix.of_apply, down_other _ (mem_erase.mp hk).1]

lemma det_step (x : Fin r → ℕ) :
    (∑ i, (x i : ℤ) * (mat (down x i)).det) =
      ((∑ i, (x i : ℤ)) - (∑ i : Fin r, (shift i : ℤ))) * (mat x).det := by
  simp_rw [← Matrix.det_transpose (mat _), Matrix.det_apply', Matrix.transpose_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro σ _
  rw [← Equiv.sum_comp σ (fun i => (shift i : ℤ)), ← sum_sub_distrib, sum_mul]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_left_comm, falling_term, mul_left_comm]

lemma alt_recurrence {l : Fin r → ℕ} (ha : Antitone l) :
    ((∑ j, l j : ℕ) : ℤ) * alt l =
      ∑ i : Corner l, (top l i.val : ℤ) * alt (down l i.val) := by
  have hs : (∑ i, (top l i : ℤ)) - (∑ i : Fin r, (shift i : ℤ)) = ((∑ j, l j : ℕ) : ℤ) := by
    simp [top, sum_add_distrib]
  unfold alt
  rw [← hs, ← det_step]
  let f := fun i : Fin r => (top l i : ℤ) * (mat (down (top l) i)).det
  calc
    (∑ i, f i) = ∑ i ∈ univ.filter (good l), f i := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro i _ hi
      have hnot : ¬good l i := fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
      by_cases hz : top l i = 0
      · simp [f, hz]
      obtain ⟨j, hij, he⟩ := collision ha hnot (Nat.pos_of_ne_zero hz)
      have hd : (mat (down (top l) i)).det = 0 := by
        apply Matrix.det_zero_of_row_eq hij
        funext k
        simp only [mat, Matrix.of_apply, he]
      simp [f, hd]
    _ = ∑ i : Corner l, f i.val :=
      sum_subtype _ (by simp) _
    _ = _ := by
      refine sum_congr rfl ?_
      intro i _
      rw [top_down i.property]

end OW.Count

/- 把最大编号填进指定角格。可从编号恢复角格和原表，故得不交并的计数下界。 -/
namespace OW.Count
open Finset
open scoped Classical
noncomputable section

variable {r : ℕ} {l : Fin r → ℕ}

lemma box_ext {a b : Box l} (h : a.1 = b.1) (h' : a.2.val = b.2.val) : a = b := by
  obtain ⟨i, j⟩ := a
  obtain ⟨i', j'⟩ := b
  change i = i' at h
  subst i'
  exact congrArg (Sigma.mk i) (Fin.ext h')

def lastBox (i : Corner l) : Box l :=
  ⟨i.val, ⟨l i.val - 1, by have := i.property.1; omega⟩⟩

def inside (i : Corner l) (a : Box l) : Prop := a.2.val < down l i.val a.1

lemma outside_last (i : Corner l) : ¬inside i (lastBox i) := by
  simp [inside, lastBox, down_self]

lemma outside_eq {i : Corner l} {a : Box l} (h : ¬inside i a) : a = lastBox i := by
  unfold inside at h
  have he : a.1 = i.val := by
    by_contra e
    rw [down_other _ e] at h
    exact h a.2.isLt
  apply box_ext he
  change a.2.val = l i.val - 1
  rw [congrArg (down l i.val) he, down_self] at h
  have ht := a.2.isLt
  have he' := congrArg l he
  omega

def toSmall {i : Corner l} (a : Box l) (h : inside i a) : Box (down l i.val) :=
  ⟨a.1, ⟨a.2.val, h⟩⟩

def enlarge (i : Corner l) (a : Box (down l i.val)) : Box l :=
  ⟨a.1, ⟨a.2.val, a.2.isLt.trans_le (down_le _ _ _)⟩⟩

def label (i : Corner l) (t : Tableau (down l i.val)) (a : Box l) : ℕ :=
  if h : inside i a then (t.val (toSmall a h)).val else ∑ j, down l i.val j

lemma label_inside {i : Corner l} (t : Tableau (down l i.val)) {a : Box l} (h : inside i a) :
    label i t a < ∑ j, down l i.val j := by
  unfold label
  rw [dite_eq_left h]
  exact (t.val (toSmall a h)).isLt

lemma label_outside {i : Corner l} (t : Tableau (down l i.val)) {a : Box l} (h : ¬inside i a) :
    label i t a = ∑ j, down l i.val j := by
  unfold label
  rw [dite_eq_right h]

lemma label_inj (i : Corner l) (t : Tableau (down l i.val)) : Function.Injective (label i t) := by
  intro a b hab
  by_cases ha : inside i a
  · by_cases hb : inside i b
    · unfold label at hab
      rw [dite_eq_left ha, dite_eq_left hb] at hab
      have he : toSmall a ha = toSmall b hb := t.val.injective (Fin.ext hab)
      exact congrArg (enlarge i) he
    · exact False.elim ((label_inside t ha).ne (hab.trans (label_outside t hb)))
  · by_cases hb : inside i b
    · exact False.elim ((label_inside t hb).ne (hab.symm.trans (label_outside t ha)))
    · exact (outside_eq ha).trans (outside_eq hb).symm

def place (i : Corner l) (t : Tableau (down l i.val)) (a : Box l) : Fin (∑ j, l j) :=
  ⟨label i t a, by
    rw [← down_size i.property]
    by_cases h : inside i a
    · exact Nat.lt_succ_of_lt (label_inside t h)
    · rw [label_outside t h]
      exact Nat.lt_succ_self _⟩

lemma place_bij (i : Corner l) (t : Tableau (down l i.val)) : Function.Bijective (place i t) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun _ _ h => label_inj i t (congrArg Fin.val h), by simp [Box, Fintype.card_sigma]⟩

lemma place_mono {i : Corner l} (t : Tableau (down l i.val)) {a b : Box l} (ha : inside i a)
    (hlt : ∀ hb : inside i b, t.val (toSmall a ha) < t.val (toSmall b hb)) :
    place i t a < place i t b := by
  change label i t a < label i t b
  by_cases hb : inside i b
  · unfold label
    rw [dite_eq_left ha, dite_eq_left hb]
    exact hlt hb
  · rw [label_outside t hb]
    exact label_inside t ha

def put (ha : Antitone l) (i : Corner l) (t : Tableau (down l i.val)) : Tableau l := by
  refine ⟨Equiv.ofBijective (place i t) (place_bij i t), ?_, ?_⟩
  · intro a b hrow hlt
    have h : inside i a := by
      have hb := b.2.isLt
      have he := congrArg l hrow
      unfold inside down
      split <;> omega
    exact place_mono t h (fun hb => t.property.1 _ _ hrow hlt)
  · intro a b hcol hlt
    have h : inside i a := by
      have hb := b.2.isLt
      unfold inside
      by_cases hi : a.1 = i.val
      · have hj := i.property.2 b.1 (hi ▸ hlt)
        rw [congrArg (down l i.val) hi, down_self]
        omega
      · rw [down_other _ hi]
        exact hcol ▸ (hb.trans_le (ha hlt.le))
    exact place_mono t h (fun hb => t.property.2 _ _ hcol hlt)

lemma put_eq {ha : Antitone l} {i j : Corner l}
    {t : Tableau (down l i.val)} {u : Tableau (down l j.val)}
    (h : put ha i t = put ha j u) (a : Box l) : label i t a = label j u a :=
  congrArg (fun v : Tableau l => (v.val a).val) h

lemma put_inj (ha : Antitone l) :
    Function.Injective (fun w : (Σ i : Corner l, Tableau (down l i.val)) => put ha w.1 w.2) := by
  rintro ⟨i, t⟩ ⟨j, u⟩ h
  change put ha i t = put ha j u at h
  have he : i = j := by
    have hh := put_eq h (lastBox i)
    rw [label_outside t (outside_last i)] at hh
    have hh' : ¬inside j (lastBox i) := by
      intro hinside
      have hl := label_inside u hinside
      have hi := down_size i.property
      have hj := down_size j.property
      omega
    exact Subtype.ext (congrArg Sigma.fst (outside_eq hh'))
  subst j
  have ht : t = u := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    have hh := put_eq h (enlarge i a)
    have hin : inside i (enlarge i a) := a.2.isLt
    unfold label at hh
    rw [dite_eq_left hin, dite_eq_left hin] at hh
    exact Fin.ext hh
  subst u
  rfl

lemma table_sum (ha : Antitone l) :
    (∑ i : Corner l, Nat.card (Tableau (down l i.val))) ≤ Nat.card (Tableau l) := by
  have h := Nat.card_le_card_of_injective _ (put_inj ha)
  rw [Nat.card_sigma] at h
  exact h

lemma table_zero : 0 < Nat.card (Tableau (0 : Fin r → ℕ)) := by
  have h : Nonempty (Tableau (0 : Fin r → ℕ)) := by
    let e : Box (0 : Fin r → ℕ) ≃ Fin (∑ i, (0 : Fin r → ℕ) i) :=
      Fintype.equivOfCardEq (by simp [Box])
    refine ⟨⟨e, ?_, ?_⟩⟩ <;> intro a <;> exact Fin.elim0 a.2
  exact Nat.card_pos

end
end OW.Count

/- 用正整行列式作为放大因子，按格数归纳。再按每组 r 个因子估计阶乘，消去公共项。 -/
namespace OW.Count
open Finset
open scoped Classical

variable {r : ℕ}

lemma alt_scaled (n : ℕ) (l : Fin r → ℕ) (ha : Antitone l) (hs : ∑ j, l j = n) :
    0 < alt l ∧ (n.factorial : ℤ) * alt l ≤ (den l : ℤ) * Nat.card (Tableau l) := by
  induction n generalizing l with
  | zero =>
    have he := size_zero hs
    subst l
    rw [det_zero_shape]
    have hp : 0 < (den (0 : Fin r → ℕ) : ℤ) := by exact_mod_cast den_pos _
    refine ⟨hp, ?_⟩
    have h : (1 : ℤ) ≤ Nat.card (Tableau (0 : Fin r → ℕ)) := by
      exact_mod_cast (show 1 ≤ Nat.card (Tableau (0 : Fin r → ℕ)) from table_zero)
    simpa using mul_le_mul_of_nonneg_left h hp.le
  | succ n ih =>
    have hstep := alt_recurrence ha
    rw [hs] at hstep
    have hprev (i : Corner l) : ∑ j, down l i.val j = n := by
      have h := down_size i.property
      omega
    have hp (i : Corner l) := ih _ (down_anti ha i.property) (hprev i)
    constructor
    · have hne : Nonempty (Corner l) := exists_corner (by omega)
      have hpos : 0 < ((n + 1 : ℕ) : ℤ) * alt l := by
        rw [hstep]
        apply Finset.sum_pos _ univ_nonempty
        intro i _
        exact mul_pos (by exact_mod_cast top_pos i.property) (hp i).1
      exact pos_of_mul_pos_right hpos (by positivity)
    · calc
        ((n + 1).factorial : ℤ) * alt l =
            (n.factorial : ℤ) * (((n + 1 : ℕ) : ℤ) * alt l) := by
              rw [Nat.factorial_succ, Nat.cast_mul, mul_comm _ (n.factorial : ℤ), mul_assoc]
        _ = ∑ i : Corner l, (n.factorial : ℤ) * ((top l i.val : ℤ) * alt (down l i.val)) := by
              rw [hstep, mul_sum]
        _ ≤ ∑ i : Corner l, (den l : ℤ) * Nat.card (Tableau (down l i.val)) := by
              refine sum_le_sum ?_
              intro i _
              rw [mul_left_comm]
              refine (mul_le_mul_of_nonneg_left (hp i).2 (by positivity :
                (0 : ℤ) ≤ top l i.val)).trans_eq ?_
              rw [← mul_assoc, ← Nat.cast_mul, den_step i.property]
        _ ≤ _ := by
              rw [← mul_sum]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast table_sum ha) (by positivity)

theorem tableau_factorial {l : Fin r → ℕ} (ha : Antitone l) :
    (∑ j, l j).factorial ≤ den l * Nat.card (Tableau l) := by
  have h := alt_scaled _ l ha rfl
  have hp : (1 : ℤ) ≤ alt l := h.1
  have hl : ((∑ j, l j).factorial : ℤ) * 1 ≤ (den l : ℤ) * Nat.card (Tableau l) :=
    (mul_le_mul_of_nonneg_left hp (by positivity)).trans h.2
  rw [mul_one] at hl
  exact_mod_cast hl

lemma block_factorial (r k : ℕ) :
    r ^ (r * k) * k.factorial ^ r ≤ (r * (k + 1)).factorial := by
  induction k with
  | zero => simpa using (show 1 ≤ r.factorial from Nat.factorial_pos r)
  | succ k ih =>
    have hh : (r * (k + 1)) ^ r ≤ (r * (k + 1) + 1).ascFactorial r :=
      (Nat.pow_le_pow_left (Nat.le_succ _) r).trans (Nat.pow_succ_le_ascFactorial _ _)
    calc
      r ^ (r * (k + 1)) * (k + 1).factorial ^ r =
          r ^ (r * k) * k.factorial ^ r * (r * (k + 1)) ^ r := by
            rw [Nat.factorial_succ, mul_pow, mul_pow, Nat.mul_succ, pow_add]
            ring
      _ ≤ (r * (k + 1)).factorial * (r * (k + 1) + 1).ascFactorial r := Nat.mul_le_mul ih hh
      _ = _ := by rw [Nat.factorial_mul_ascFactorial, Nat.mul_succ r (k + 1)]

lemma bound_den {l : Fin r → ℕ} {n k : ℕ} (hk : k ≤ n) (hr : r ≤ n)
    (ht : ∀ i, top l i ≤ k + 2 * r) :
    den l ≤ k.factorial ^ r * (n + 1) ^ (4 * r * r) := by
  have h : k + 2 * r ≤ (n + 1) ^ 2 := by
    cases n with
    | zero => omega
    | succ n => nlinarith
  have h' : (k + 1).ascFactorial (2 * r) ≤ (n + 1) ^ (4 * r) := by
    apply (Nat.ascFactorial_le_pow_add _ _).trans
    refine (Nat.pow_le_pow_left h (2 * r)).trans_eq ?_
    rw [← pow_mul, show 2 * (2 * r) = 4 * r by omega]
  calc
    den l ≤ ∏ _i : Fin r, (k.factorial * (n + 1) ^ (4 * r)) := by
      refine prod_le_prod ?_
      intro i _
      refine (Nat.factorial_le (ht i)).trans ?_
      rw [← Nat.factorial_mul_ascFactorial]
      exact Nat.mul_le_mul_left _ h'
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← pow_mul]

lemma estimate {n k t d : ℕ} (hr : 2 ≤ r)
    (hn : r * (k + 1) ≤ n) (hn' : n ≤ r * k + r * (r + 1))
    (hd : d ≤ k.factorial ^ r * (n + 1) ^ (4 * r * r))
    (ht : n.factorial ≤ d * t) :
    r ^ n ≤ t * (n + 1) ^ (4 * r * r + r * (r + 1)) := by
  have hrn : r ≤ n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans hn
  have hh : r ^ n ≤ r ^ (r * k) * (n + 1) ^ (r * (r + 1)) := by
    apply (Nat.pow_le_pow_right (by omega : 0 < r) hn').trans
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.factorial_pos k) r)
  calc
    r ^ n * k.factorial ^ r ≤ (r ^ (r * k) * (n + 1) ^ (r * (r + 1))) * k.factorial ^ r :=
      Nat.mul_le_mul_right _ hh
    _ = (r ^ (r * k) * k.factorial ^ r) * (n + 1) ^ (r * (r + 1)) := mul_right_comm _ _ _
    _ ≤ (d * t) * (n + 1) ^ (r * (r + 1)) :=
      Nat.mul_le_mul_right _ (((block_factorial r k).trans (Nat.factorial_le hn)).trans ht)
    _ ≤ ((k.factorial ^ r * (n + 1) ^ (4 * r * r)) * t) * (n + 1) ^ (r * (r + 1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
    _ = _ := by rw [pow_add]; ring

end OW.Count

namespace OW
open OW.Count Finset

theorem count_bound :
    ∀ r : ℕ, 2 ≤ r → ∃ C : ℕ, ∀ (M : ℕ) (l : Fin r → ℕ),
      r < M → Antitone l → (∀ i, l i ≤ M) →
      (∀ i : Fin r, M ≤ l i + (i.val + 1)) →
      r ^ (∑ i, l i) ≤ Nat.card (Tableau l) * ((∑ i, l i) + 1) ^ C := by
  intro r hr
  refine ⟨4 * r * r + r * (r + 1), ?_⟩
  intro M l hm ha hb hc
  let k := M - r - 1
  have hk : M = k + (r + 1) := by unfold k; omega
  have hlo : r * (k + 1) ≤ ∑ i, l i := by
    calc
      _ = ∑ _i : Fin r, (k + 1) := by simp
      _ ≤ _ := by
        refine sum_le_sum ?_
        intro i _
        have := hc i
        omega
  have hhi : ∑ i, l i ≤ r * k + r * (r + 1) := by
    calc
      _ ≤ ∑ _i : Fin r, M := sum_le_sum fun i _ => hb i
      _ = _ := by simp [hk, mul_add]
  refine estimate hr hlo hhi ?_ (tableau_factorial ha)
  have hrn : r ≤ ∑ i, l i := (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans hlo
  have hkn : k ≤ ∑ i, l i :=
    (Nat.le_succ k).trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < r)).trans hlo)
  refine bound_den hkn hrn ?_
  intro i
  unfold Count.top Count.shift
  have := hb i
  omega

end OW
end

-- 按首个不同标签排序，左平移系数矩阵呈三角形。
section
namespace OW

variable {r : ℕ} {l : Fin r → ℕ} {E : Type} [Field E]

theorem box_eq_of_coords {a b : Box l} (hr : a.1 = b.1) (hc : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,m⟩
  dsimp only at hr hc
  subst k
  rw [Fin.ext hc]

theorem y_support {g : Equiv.Perm (Box l)} (hn : y E l g ≠ 0) :
    ∃ s t : Equiv.Perm (Box l),
      (∀ b, (s b).1 = b.1) ∧ (∀ b, (t b).2.val = b.2.val) ∧ s * t = g := by
  classical
  unfold y at hn
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  exact ⟨s, t, by_contra fun h => ht (ite_eq_right h)⟩

theorem y_row_col {s t : Equiv.Perm (Box l)}
    (hs : ∀ b, (s b).1 = b.1) (ht : ∀ b, (t b).2.val = b.2.val) :
    y E l (s * t) = (((Equiv.Perm.sign t : ℤˣ) : ℤ) : E) := by
  classical
  have uniq (p q : Equiv.Perm (Box l))
      (hp : ∀ b, (p b).1 = b.1) (hq : ∀ b, (q b).2.val = b.2.val)
      (h : p * q = s * t) : q = t := by
    apply Equiv.Perm.ext
    intro b
    have he : p (q b) = s (t b) := DFunLike.congr_fun h b
    exact box_eq_of_coords ((hp _).symm.trans ((congrArg Sigma.fst he).trans (hs _)))
      ((hq _).trans (ht _).symm)
  unfold y
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · exact ite_eq_left ⟨hs, ht, rfl⟩
    · intro q _ hq
      exact ite_eq_right fun h => hq (uniq s q h.1 h.2.1 h.2.2)
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ite_eq_right fun h => hp ?_
    have he := h.2.2
    rw [uniq p q h.1 h.2.1 he] at he
    exact mul_right_cancel he

theorem y_one (E : Type) [Field E] {r : ℕ} (l : Fin r → ℕ) : y E l 1 = 1 := by
  have h := y_row_col (E := E) (l := l) (s := 1) (t := 1)
    (fun _ => rfl) (fun _ => rfl)
  simpa using h

namespace StdRows

def weight (b : Box l) : ℤ := (b.1.val : ℤ) - (b.2.val : ℤ)

def key (e : Tableau l) : Lex (Fin (∑ i, l i) → ℤ) :=
  toLex (fun i => weight (e.val.symm i))

theorem first_move {e f : Tableau l} (h : e ≠ f) :
    ∃ i, e.val.symm i ≠ f.val.symm i ∧ ∀ j < i, e.val.symm j = f.val.symm j := by
  let S := {i | e.val.symm i ≠ f.val.symm i}
  have hS : S.Nonempty := by
    by_contra hempty
    apply h
    apply Subtype.ext
    have heq : e.val.symm = f.val.symm := by
      apply Equiv.ext
      intro i
      exact not_not.mp fun hh => hempty ⟨i,hh⟩
    exact congrArg Equiv.symm heq
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min S hS
  exact ⟨i, hi, fun j hj => not_not.mp fun hn => hmin j hn hj⟩

theorem key_lt {e f : Tableau l} {s t : Equiv.Perm (Box l)}
    (hs : ∀ b, (s b).1 = b.1) (ht : ∀ b, (t b).2.val = b.2.val)
    (hef : ∀ i, s (t (f.val.symm i)) = e.val.symm i) (hne : e ≠ f) :
    key f < key e := by
  obtain ⟨i, hi, hsmall⟩ := first_move hne
  refine ⟨i, fun j hj => congrArg weight (hsmall j hj).symm, ?_⟩
  let a := e.val.symm i
  let c := f.val.symm i
  let b := t c
  have hr : b.1 = a.1 := (hs b).symm.trans (congrArg Sigma.fst (hef i))
  have hc : b.2.val = c.2.val := ht c
  have fixed (j) (hj : j < i) : t (f.val.symm j) = f.val.symm j := by
    have he := (hef j).trans (hsmall j hj)
    exact box_eq_of_coords ((hs _).symm.trans (congrArg Sigma.fst he)) (ht _)
  have col : a.2.val ≤ c.2.val := by
    by_contra! h
    have hem : e.val b < i := (e.property.1 b a hr (hc.trans_lt h)).trans_eq
      (e.val.apply_symm_apply i)
    have he : f.val.symm (e.val b) = b :=
      (hsmall _ hem).symm.trans (e.val.symm_apply_apply b)
    have htb := fixed _ hem
    rw [he] at htb
    have hbc : b = c := t.injective htb
    exact hem.ne (f.val.symm.injective (he.trans hbc))
  have row : c.1 ≤ a.1 := by
    by_contra! h
    have hfm : f.val b < i := (f.property.2 b c hc (hr.trans_lt h)).trans_eq
      (f.val.apply_symm_apply i)
    have htb := fixed _ hfm
    rw [f.val.symm_apply_apply] at htb
    have hbc : b = c := t.injective htb
    exact h.ne (hr.symm.trans (congrArg Sigma.fst hbc))
  change weight c < weight a
  unfold weight
  have hne' : a ≠ c := hi
  have hdis : a.1 ≠ c.1 ∨ a.2.val ≠ c.2.val := by
    by_contra! hn
    exact hne' (box_eq_of_coords hn.1 hn.2)
  omega

def labelling (d : Box l ≃ Fin (∑ i, l i)) (e : Tableau l) : Equiv.Perm (Box l) :=
  e.val.trans d.symm

theorem triangular (d : Box l ≃ Fin (∑ i, l i)) {e f : Tableau l}
    (hne : e ≠ f) (hy : y E l ((labelling d e)⁻¹ * labelling d f) ≠ 0) :
    key f < key e := by
  obtain ⟨s,t,hs,ht,hg⟩ := y_support hy
  refine key_lt hs ht (fun i => ?_) hne
  change (s * t) (f.val.symm i) = _
  rw [hg]
  change e.val.symm (d (d.symm (f.val (f.val.symm i)))) = _
  rw [f.val.apply_symm_apply, d.apply_symm_apply]

noncomputable def translate (E : Type) [Field E] {r : ℕ} (l : Fin r → ℕ)
    (s t : Equiv.Perm (Box l)) : E := y E l (s⁻¹ * t)

theorem independent (E : Type) [Field E] (d : Box l ≃ Fin (∑ i, l i)) :
    LinearIndependent E ((translate E l) ∘ (labelling d)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  by_contra hne
  let S := Finset.univ.filter (fun e => g e ≠ 0)
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  obtain ⟨f, hf, hmax⟩ := S.exists_max_image key hS
  have hev := congrFun hg (labelling d f)
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem f (Finset.mem_univ _)] at hev
  · apply (Finset.mem_filter.mp hf).2
    simpa [Function.comp_apply, Pi.smul_apply, translate, y_one] using hev
  · intro e _ he
    rw [Pi.smul_apply]
    by_cases hz : g e = 0
    · rw [hz, zero_smul]
    have hle := hmax e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    have hz' : y E l ((labelling d e)⁻¹ * labelling d f) = 0 := by
      by_contra hn
      exact (not_lt_of_ge hle) (triangular d he hn)
    exact (congrArg (g e • ·) hz').trans (smul_zero _)

end StdRows

theorem tableau_le_dimSpecht (r : ℕ) (E : Type) [Field E] [CharZero E] (l : Fin r → ℕ)
    (_hl : Antitone l) : Nat.card (Tableau l) ≤ dimSpecht E l := by
  classical
  let d : Box l ≃ Fin (∑ i, l i) :=
    Fintype.equivFinOfCardEq (by simp only [Box, Fintype.card_sigma, Fintype.card_fin])
  have := Module.Finite.span_of_finite E (Set.finite_range (StdRows.translate E l))
  rw [Nat.card_eq_fintype_card, ← finrank_span_eq_card (StdRows.independent E d)]
  exact Submodule.finrank_mono (Submodule.span_mono
    (Set.range_comp_subset_range (StdRows.labelling d) (StdRows.translate E l)))

end OW
end
