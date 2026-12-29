import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Coordinates
import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Words

section
/- A row packs the 27 entries at six bits each. Digit zero denotes a
   missing pair. Digits 2t+1 and 2t+2 denote the third index t with
   negative and positive sign respectively. The digit values are checked
   below against the cubic tensor, independently of their construction. -/

namespace EPR.GB

def row (i : U) : ℕ :=
  match i.val with
  | 0 => 2970919093596726437637628482740784218608966303744
  | 1 => 1956011605975649224951501760323904846216332050432
  | 2 => 1860306068567139385830754659508292799530362994688
  | 3 => 1395858160910942300733074875264126026192997318656
  | 4 => 1279201547117711413694710103196173284744334671872
  | 5 => 18917774878666282063611085203735667787549376512
  | 6 => 929138247988103989429770116062685417764391223296
  | 7 => 639674575305775349011864163112490013479910244352
  | 8 => 11618688275465552149314143392744554098603327488
  | 9 => 548066946963595824764677963284653957417565118464
  | 10 => 274031622334111946082612710216200611673753521472
  | 11 => 7139722974905601342941024220681467473468534784
  | 12 => 5709039771817079513197479153839876903494749440
  | 13 => 114291336422435162772499632407051499953393664
  | 14 => 89241092709987796797652193893593807840349312
  | 15 => 182687705602145215142479143313517276159006474294
  | 16 => 1427248543416744962083483602762871199909281843
  | 17 => 44602085895746617676691848022955607246766130
  | 18 => 1421019164334038162394254318182539464989696
  | 19 => 348959567277422665156651723017091379544111
  | 20 => 11144247516660738608541566777041000336110
  | 21 => 4112335412075355447001953993627699776
  | 22 => 2660078584473566086371772274369253418
  | 23 => 22067261651191607128405220546054567
  | 24 => 10141283684235567652596088944548
  | 25 => 79228181772667403116007224993
  | _ => 2475880082137642928434922848

def tag (i j : U) : ℕ := (row i / 64 ^ j.val) % 64

def mate (i j : U) : U := Sparse.digit ((tag i j - 1) / 2)

def sign (i j : U) : Bool := tag i j % 2 == 0

/- For each output coordinate keep the descending pair with the
   smallest possible first index. -/
def pivot (t : U) : U × U :=
  match t.val with
  | 0 => (22, 20)
  | 1 => (21, 20)
  | 2 => (21, 19)
  | 3 => (21, 17)
  | 4 => (21, 16)
  | 5 => (21, 15)
  | 6 => (18, 17)
  | 7 => (18, 16)
  | 8 => (18, 15)
  | 9 => (16, 14)
  | 10 => (16, 13)
  | 11 => (15, 14)
  | 12 => (15, 13)
  | 13 => (15, 12)
  | 14 => (15, 11)
  | 15 => (13, 12)
  | 16 => (13, 10)
  | 17 => (11, 10)
  | 18 => (15, 8)
  | 19 => (10, 8)
  | 20 => (9, 8)
  | 21 => (15, 5)
  | 22 => (10, 5)
  | 23 => (9, 5)
  | 24 => (7, 5)
  | 25 => (6, 5)
  | _ => (6, 4)

def pSign (t : U) : Bool := sign (pivot t).1 (pivot t).2

def marked (i j : U) : Bool :=
  !(tag i j == 0) && (pivot (mate i j) == (i,j))

def bad (i j : U) : Bool := decide (j ≤ i) && !marked i j

abbrev Term := Bool × U × U

def rhs (i j : U) : List Term :=
  if i = j then []
  else if tag i j = 0 then [(false, j, i)]
  else
    let t := mate i j
    let a := (pivot t).1
    let b := (pivot t).2
    let s := sign i j == pSign t
    [(false, j, i), (s, a, b), (s, b, a)]

def checkRow (i j : U) : Bool :=
  Sparse.isolates i j (mate i j) &&
    decide (Sparse.slice i j (mate i j) =
      if tag i j = 0 then 0 else if sign i j then 1 else -1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem rows_correct : ∀ i j : U, checkRow i j = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem pivots_correct : ∀ t : U,
    tag (pivot t).1 (pivot t).2 ≠ 0 ∧ mate (pivot t).1 (pivot t).2 = t := by
  decide +kernel

theorem diag_tag : ∀ i : U, tag i i = 0 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem decreases : ∀ i j : U, bad i j = true →
    (rhs i j).all (fun p => decide (p.2.1.val < i.val)) = true := by
  decide +kernel

theorem first_lt {i j : U} (h : bad i j = true) {p : Term} (hp : p ∈ rhs i j) :
    p.2.1.val < i.val :=
  of_decide_eq_true (List.all_eq_true.mp (decreases i j h) _ hp)

end EPR.GB
end

section
/- The rewriting rules are short lists of signed terms. Evaluation into
   any abelian group retains multiplicities, so coefficients need not be
   collected while constructing a reduction certificate. -/

namespace EPR.GB

variable {α β M : Type} [AddCommGroup M]

def signed (s : Bool) (x : M) : M := if s then x else -x

abbrev Terms (α : Type) := List (Bool × α)

def value (xs : Terms α) (f : α → M) : M :=
  (xs.map fun p => signed p.1 (f p.2)).sum

def scale (s : Bool) (xs : Terms α) : Terms α :=
  xs.map fun p => (s == p.1, p.2)

def expand (xs : Terms α) (g : α → Terms β) : Terms β :=
  xs.flatMap fun p => scale p.1 (g p.2)

theorem signed_signed (s t : Bool) (x : M) :
    signed (s == t) x = signed s (signed t x) := by
  cases s <;> cases t <;> simp [signed]

theorem value_nil (f : α → M) : value [] f = 0 := rfl

theorem value_cons (s : Bool) (x : α) (xs : Terms α) (f : α → M) :
    value ((s, x) :: xs) f = signed s (f x) + value xs f := by
  simp only [value, List.map_cons, List.sum_cons]

theorem value_append (xs ys : Terms α) (f : α → M) :
    value (xs ++ ys) f = value xs f + value ys f := by
  simp only [value, List.map_append, List.sum_append]

theorem value_congr (xs : Terms α) {f g : α → M} (h : ∀ p ∈ xs, f p.2 = g p.2) :
    value xs f = value xs g := by
  unfold value
  congr 1
  exact List.map_congr_left fun p hp => congrArg _ (h p hp)

theorem value_add (xs : Terms α) (f g : α → M) :
    value xs (fun a => f a + g a) = value xs f + value xs g := by
  induction xs with
  | nil => simp [value]
  | cons p xs ih =>
    obtain ⟨s, a⟩ := p
    rw [value_cons, value_cons, value_cons, ih]
    cases s <;> simp [signed] <;> abel

theorem value_signed (s : Bool) (xs : Terms α) (f : α → M) :
    value xs (fun a => signed s (f a)) = signed s (value xs f) := by
  induction xs with
  | nil => simp [value, signed]
  | cons p xs ih =>
    obtain ⟨t,a⟩ := p
    rw [value_cons, value_cons, ih]
    cases s <;> cases t <;> simp [signed] <;> abel

theorem value_scale (s : Bool) (xs : Terms α) (f : α → M) :
    value (scale s xs) f = signed s (value xs f) := by
  rw [← value_signed]
  unfold value scale
  simp only [List.map_map, Function.comp_def, signed_signed]
  congr 1
  apply List.map_congr_left
  intro p _
  cases s <;> cases p.1 <;> simp [signed]

theorem value_expand (xs : Terms α) (g : α → Terms β) (f : β → M) :
    value (expand xs g) f = value xs (fun a => value (g a) f) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨s, a⟩ := p
    rw [show expand ((s, a) :: xs) g = scale s (g a) ++ expand xs g from rfl,
      value_append, value_scale, value_cons, ih]

theorem value_comm (xs : Terms α) (ys : Terms β) (f : α → β → M) :
    value xs (fun x => value ys (f x)) = value ys (fun y => value xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [value, signed]
  | cons p xs ih =>
    obtain ⟨s, a⟩ := p
    simp only [value_cons, value_add, value_signed]
    rw [ih]

end EPR.GB
end

section
/- At each length-three overlap we compare two explicit sequences of
   reductions. The depth is only a bound on the certificate. Validity
   needs equality of signed sums, even if some words are still reducible. -/

namespace EPR.GB

abbrev Triple := U × U × U

def code (w : Triple) : ℕ := 729 * w.1.val + 27 * w.2.1.val + w.2.2.val

def left (i j k : U) (f : Triple → Terms Triple) : Terms Triple :=
  expand (rhs i j) fun p => f (p.1, p.2, k)

def right (i j k : U) (f : Triple → Terms Triple) : Terms Triple :=
  expand (rhs j k) fun p => f (i, p.1, p.2)

def reduce : ℕ → Triple → Terms Triple
  | 0, w => [(true,w)]
  | n+1, (i,j,k) =>
    if bad i j then left i j k (reduce n)
    else if bad j k then right i j k (reduce n)
    else [(true,(i,j,k))]

def discrepancy (i j k : U) : Terms Triple :=
  left i j k (reduce 5) ++ scale false (right i j k (reduce 5))

def entries (s : Bool) (l : Terms Triple) : List ℕ :=
  l.filterMap fun p => if p.1 == s then some (code p.2) else none

def sorted (l : List ℕ) : List ℕ :=
  Sparse.arrange (fun i j => decide (i ≤ j)) 7 l

def trial (i j k : U) : Bool :=
  if bad i j && bad j k then
    let d := discrepancy i j k
    sorted (entries true d) == sorted (entries false d)
  else true

end EPR.GB
end

section
/- Equivalence between the abstract tensor equations and the oriented
   quadratic rules. Each pivot recovers its own common anticommutator. -/

noncomputable section
namespace EPR.GB

variable {K D : Type} [Field K] [Ring D] [Algebra K D]

def pairProduct (X : U → D) (p : U × U) : D := X p.1 * X p.2

def anti (X : U → D) (i j : U) : D := X i * X j + X j * X i

def pivotValue (X : U → D) (t : U) : D :=
  signed (pSign t) (anti X (pivot t).1 (pivot t).2)

def correction (X : U → D) (i j : U) : D :=
  if tag i j = 0 then 0 else signed (sign i j) (pivotValue X (mate i j))

def Rules (X : U → D) : Prop :=
  ∀ i j, bad i j = true → X i * X j = value (rhs i j) (pairProduct X)

theorem signed_twice (s : Bool) (x : D) : signed s (signed s x) = x := by
  cases s <;> simp [signed]

theorem tensor_sum (K : Type) [Field K] [Algebra K D] (p : U → D) (i j : U) :
    (∑ t : U, (C i j t : K) • p t) =
      if tag i j = 0 then 0 else signed (sign i j) (p (mate i j)) := by
  have h := rows_correct i j
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Finset.sum_eq_single_of_mem (mate i j) (Finset.mem_univ _)]
  · rw [Sparse.C_tag, ← Sparse.slice_eq, h.2]
    by_cases he : tag i j = 0
    · simp [he]
    · cases sign i j <;> simp [he, signed]
  · intro t _ ht
    rw [Sparse.isolated h.1 ht, zero_smul]

theorem recover_pivot {X p : U → D}
    (h : ∀ i j, anti X i j = if tag i j = 0 then 0 else signed (sign i j) (p (mate i j)))
    (t : U) : pivotValue X t = p t := by
  rw [pivotValue, h, ite_eq_right (pivots_correct t).1, (pivots_correct t).2]
  exact signed_twice _ _

theorem anti_correct {X : U → D} (hX : Letters K X) (i j : U) :
    anti X i j = correction X i j := by
  obtain ⟨p, hp⟩ := hX
  have h : ∀ i j, anti X i j =
      if tag i j = 0 then 0 else signed (sign i j) (p (mate i j)) :=
    fun i j => (hp i j).trans (tensor_sum K p i j)
  rw [h, correction, recover_pivot h]

theorem off_diagonal (X : U → D) {i j : U} (hne : i ≠ j) :
    value (rhs i j) (pairProduct X) + X j * X i = correction X i j := by
  by_cases hz : tag i j = 0
  · simp [rhs, hne, hz, value, signed, pairProduct, correction]
  · simp only [rhs, hne, hz, ite_false, value_cons, value_nil, pairProduct, correction,
      pivotValue, anti, signed_signed]
    cases hs : sign i j <;> cases ht : pSign (mate i j) <;> simp [signed] <;> abel

theorem rules_of_letters [CharZero K] {X : U → D} (hX : Letters K X) : Rules X := by
  intro i j _
  have h := anti_correct hX i j
  by_cases he : i = j
  · subst j
    have h₂ : (2 : K) • (X i * X i) = 0 := by
      rw [two_smul]
      exact h.trans (by simp [correction, diag_tag])
    have hz := (smul_eq_zero.mp h₂).resolve_left two_ne_zero
    simp [hz, rhs, value]
  · exact add_right_cancel (h.trans (off_diagonal X he).symm)

theorem marked_correct (X : U → D) {i j : U} (hm : marked i j = true) :
    anti X i j = correction X i j := by
  simp only [marked, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    beq_iff_eq] at hm
  rw [correction, ite_eq_right hm.1, pivotValue, pSign, hm.2]
  exact (signed_twice _ _).symm

theorem letters_of_rules (K : Type) [Field K] [Algebra K D]
    {X : U → D} (hX : Rules X) : Letters K X := by
  refine ⟨pivotValue X, ?_⟩
  have hle : ∀ i j : U, j ≤ i → anti X i j = ∑ t : U, (C i j t : K) • pivotValue X t := by
    intro i j hj
    rw [tensor_sum]
    change anti X i j = correction X i j
    cases hm : marked i j with
    | true => exact marked_correct X hm
    | false =>
      have hi : bad i j = true := by simp [bad, hj, hm]
      by_cases he : i = j
      · subst j
        have hz := hX i i hi
        simp [rhs, value] at hz
        simp [anti, hz, correction, diag_tag]
      · rw [anti, hX i j hi, off_diagonal X he]
  intro i j
  rcases le_total j i with h | h
  · exact hle i j h
  · rw [add_comm]
    simp only [C₁₂ i j]
    exact hle j i h

end EPR.GB
end
end

section
/- Check all 27 possible first indices in small batches. The final
   theorem includes every triple, including repeated indices. -/

namespace EPR.GB

def checkFirst (i : U) : Bool :=
  Sparse.indices.all fun j =>
    if bad i j then Sparse.indices.all (trial i j) else true

def batch0 : List U := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem pass0 : batch0.all checkFirst = true := by decide +kernel

def batch1 : List U := [15, 16, 17, 18]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem pass1 : batch1.all checkFirst = true := by decide +kernel

def batch2 : List U := [19, 20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem pass2 : batch2.all checkFirst = true := by decide +kernel

def batch3 : List U := [21, 22]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem pass3 : batch3.all checkFirst = true := by decide +kernel

def batch4 : List U := [23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem pass4 : batch4.all checkFirst = true := by decide +kernel

def batch5 : List U := [24]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem pass5 : batch5.all checkFirst = true := by decide +kernel

def batch6 : List U := [25]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem pass6 : batch6.all checkFirst = true := by decide +kernel

def batch7 : List U := [26]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem pass7 : batch7.all checkFirst = true := by decide +kernel

theorem indices_mem (i : U) : i ∈ Sparse.indices :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

theorem all_pass : Sparse.indices.all checkFirst = true := by
  rw [show Sparse.indices =
    batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 by
      decide +kernel]
  simp only [List.all_append, pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7,
    Bool.true_and]

theorem checked (i j k : U) : trial i j k = true := by
  by_cases hi : bad i j = true
  · have h := List.all_eq_true.mp all_pass i (indices_mem i)
    have he := List.all_eq_true.mp h j (indices_mem j)
    rw [ite_eq_left hi] at he
    exact List.all_eq_true.mp he k (indices_mem k)
  · simp [trial, hi]

end EPR.GB
end

section
/- Soundness of the finite overlap tests. The values may be arbitrary
   linear combinations, so the argument applies inside any context. -/

namespace EPR.GB

variable {M : Type} [AddCommGroup M]

def decode (n : ℕ) : Triple :=
  (Sparse.digit (n / 729), Sparse.digit (n / 27), Sparse.digit n)

theorem decode_code (w : Triple) : decode (code w) = w := by
  obtain ⟨i,j,k⟩ := w
  simp only [decode, code, Prod.mk.injEq]
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> simp only [Sparse.digit] <;> omega

theorem value_entries (l : Terms Triple) (f : Triple → M) :
    value l f = ((entries true l).map (f ∘ decode)).sum -
      ((entries false l).map (f ∘ decode)).sum := by
  induction l with
  | nil => simp [entries, value]
  | cons p l ih =>
    obtain ⟨s,w⟩ := p
    rw [value_cons, ih]
    cases s <;> simp [signed, entries, decode_code] <;> abel

theorem sorted_sum (l : List ℕ) (f : ℕ → M) :
    ((sorted l).map f).sum = (l.map f).sum :=
  ((Sparse.arrange_perm (fun i j : ℕ => decide (i ≤ j)) 7 l).map f).sum_eq

theorem trial_eq {i j k : U} (h : trial i j k = true)
    (hi : bad i j = true) (hj : bad j k = true) (f : Triple → M) :
    value (left i j k (reduce 5)) f = value (right i j k (reduce 5)) f := by
  simp only [trial, hi, hj, Bool.true_and, ite_true, beq_iff_eq] at h
  have hz : value (discrepancy i j k) f = 0 := by
    rw [value_entries, ← sorted_sum, h, sorted_sum, sub_self]
  rw [discrepancy, value_append, value_scale, show signed false
    (value (right i j k (reduce 5)) f) = -value (right i j k (reduce 5)) f from rfl,
    ← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

theorem left_lt {i j : U} (k : U) (hi : bad i j = true) {p : Term}
    (hp : p ∈ rhs i j) : code (p.2.1,p.2.2,k) < code (i,j,k) := by
  have h := first_lt hi hp
  simp only [code]
  omega

theorem right_lt {j k : U} (i : U) (hj : bad j k = true) {p : Term}
    (hp : p ∈ rhs j k) : code (i,p.2.1,p.2.2) < code (i,j,k) := by
  have h := first_lt hj hp
  simp only [code]
  omega

def LV (i j k : U) (f : Triple → M) : M := value (rhs i j) fun p => f (p.1, p.2, k)
def RV (i j k : U) (f : Triple → M) : M := value (rhs j k) fun p => f (i, p.1, p.2)

def Below (r : ℕ) (f : Triple → M) : Prop :=
  ∀ i j k, code (i,j,k) < r →
    (bad i j = true → f (i,j,k) = LV i j k f) ∧
    (bad j k = true → f (i,j,k) = RV i j k f)

theorem reduce_value {r : ℕ} {f : Triple → M} (h : Below r f)
    (n : ℕ) (w : Triple) (hw : code w < r) : value (reduce n w) f = f w := by
  induction n generalizing w with
  | zero => simp [reduce, value, signed]
  | succ n ih =>
    obtain ⟨i,j,k⟩ := w
    rw [reduce]
    split
    · rename_i hi
      rw [left, value_expand, (h i j k hw).1 hi]
      apply value_congr
      intro p hp
      exact ih _ ((left_lt k hi hp).trans hw)
    · split
      · rename_i hj
        rw [right, value_expand, (h i j k hw).2 hj]
        apply value_congr
        intro p hp
        exact ih _ ((right_lt i hj hp).trans hw)
      · simp [value, signed]

theorem diamond_of_trial {i j k : U} (h : trial i j k = true)
    (hi : bad i j = true) (hj : bad j k = true)
    {f : Triple → M} (hf : Below (code (i,j,k)) f) : LV i j k f = RV i j k f := by
  have he := trial_eq h hi hj f
  rw [left, right, value_expand, value_expand] at he
  refine Eq.trans ?_ (he.trans ?_)
  · symm
    apply value_congr
    intro p hp
    exact reduce_value hf _ _ (left_lt k hi hp)
  · apply value_congr
    intro p hp
    exact reduce_value hf _ _ (right_lt i hj hp)

end EPR.GB
end

section
/- Reduction decreases the base-27 value at fixed length. No order on
   words of different lengths is needed. -/

namespace EPR.GB

def key : List U → ℕ
  | [] => 0
  | i :: w => i.val * 27 ^ w.length + key w

theorem key_append (p s : List U) :
    key (p ++ s) = key p * 27 ^ s.length + key s := by
  induction p with
  | nil => simp [key]
  | cons i p ih =>
    rw [List.cons_append, key, List.length_append, pow_add, ih, key]
    ring

theorem context_lt (p s : List U) {l r : List U}
    (hl : l.length = r.length) (hk : key l < key r) :
    key (p ++ l ++ s) < key (p ++ r ++ s) := by
  rw [key_append, key_append p l, key_append (p ++ r), key_append p r, hl]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right
    (Nat.add_lt_add_left hk _) (by positivity)) _

theorem pair_lt (p s : List U) {i j : U} (h : bad i j = true) {t : Term}
    (ht : t ∈ rhs i j) :
    key (p ++ t.2.1 :: t.2.2 :: s) < key (p ++ i :: j :: s) := by
  have hf := first_lt h ht
  have he : key [t.2.1,t.2.2] < key [i,j] := by simp [key]; omega
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    context_lt p s (l := [t.2.1,t.2.2]) (r := [i,j]) rfl he

theorem triple_lt (p s : List U) {i j k u v w : U} (h : code (i,j,k) < code (u,v,w)) :
    key (p ++ i :: j :: k :: s) < key (p ++ u :: v :: w :: s) := by
  have he : key [i,j,k] < key [u,v,w] := by simp [key, code] at h ⊢; omega
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    context_lt p s (l := [i,j,k]) (r := [u,v,w]) rfl he

def Normal : List U → Prop
  | [] => True
  | [_] => True
  | i :: j :: s => bad i j = false ∧ Normal (j :: s)

structure Cut (w : List U) where
  pre : List U
  i : U
  j : U
  post : List U
  decomp : w = pre ++ i :: j :: post
  red : bad i j = true

theorem not_normal (p s : List U) {i j : U} (h : bad i j = true) :
    ¬ Normal (p ++ i :: j :: s) := by
  induction p with
  | nil => simp [Normal, h]
  | cons a p ih =>
    rw [List.cons_append]
    cases hp : p ++ i :: j :: s with
    | nil => simp at hp
    | cons b l => rw [hp] at ih; exact fun he => ih he.2

theorem normal_iff (w : List U) : Normal w ↔ ¬ Nonempty (Cut w) := by
  constructor
  · rintro hn ⟨⟨p,i,j,s,rfl,h⟩⟩
    exact not_normal p s h hn
  · intro hn
    induction w with
    | nil => exact True.intro
    | cons i w ih =>
      cases w with
      | nil => exact True.intro
      | cons j s =>
        rw [Normal]
        constructor
        · cases h : bad i j with
          | false => rfl
          | true => exact (hn ⟨⟨[],i,j,s,rfl,h⟩⟩).elim
        · apply ih
          rintro ⟨⟨p,u,v,t,he,h⟩⟩
          exact hn ⟨⟨i::p,u,v,t,congrArg (List.cons i) he,h⟩⟩

end EPR.GB
end

section
/- A local confluence argument for linear rewriting. The hypothesis on
   smaller words suffices at a genuine overlap. Reductions at separated
   positions commute by distributivity of the two finite signed sums. -/

namespace EPR.GB

variable {M : Type} [AddCommGroup M]

def run (f : List U → M) (p : List U) (i j : U) (s : List U) : M :=
  value (rhs i j) fun t => f (p ++ t.1 :: t.2 :: s)

def obey (f : List U → M) (w : List U) : Prop :=
  ∀ p i j s, w = p ++ i :: j :: s → bad i j = true → f w = run f p i j s

def lower (f : List U → M) (w : List U) : Prop :=
  ∀ v, key v < key w → obey f v

theorem overlap (check : ∀ i j k : U, trial i j k = true)
    {f : List U → M} {p s : List U} {i j k : U}
    (hi : bad i j = true) (hj : bad j k = true)
    (ih : lower f (p ++ i :: j :: k :: s)) :
    run f p i j (k :: s) = run f (p ++ [i]) j k s := by
  let g : Triple → M := fun z => f (p ++ z.1 :: z.2.1 :: z.2.2 :: s)
  have hg : Below (code (i,j,k)) g := by
    intro a b c h
    have he := ih _ (triple_lt p s h)
    constructor
    · exact fun h' => he p a b (c::s) rfl h'
    · intro h'
      have hz := he (p ++ [a]) b c s (by simp) h'
      simpa only [List.append_assoc, List.cons_append, List.nil_append, g, RV, run] using hz
  simpa only [List.append_assoc, List.cons_append, List.nil_append, g, LV, RV, run] using
    diamond_of_trial (check i j k) hi hj hg

theorem separated {f : List U → M} {p m s : List U} {i j a b : U}
    (hi : bad i j = true) (ha : bad a b = true)
    (ih : lower f (p ++ i :: j :: (m ++ a :: b :: s))) :
    run f p i j (m ++ a :: b :: s) = run f (p ++ i :: j :: m) a b s := by
  let g : (U × U) → (U × U) → M :=
    fun x y => f (p ++ x.1 :: x.2 :: (m ++ y.1 :: y.2 :: s))
  refine Eq.trans ?_ ((value_comm (rhs i j) (rhs a b) g).trans ?_)
  · apply value_congr
    intro t ht
    have he := ih _ (pair_lt p (m ++ a :: b :: s) hi ht)
      (p ++ t.2.1 :: t.2.2 :: m) a b s (by simp) ha
    simpa only [run, g, List.append_assoc, List.cons_append] using he
  · symm
    apply value_congr
    intro t ht
    have hlt := pair_lt (p ++ i :: j :: m) s ha ht
    simp only [List.append_assoc, List.cons_append] at hlt
    have he := ih _ hlt p i j (m ++ t.2.1 :: t.2.2 :: s) rfl hi
    simpa only [run, g, List.append_assoc, List.cons_append] using he

theorem prefix_runs (check : ∀ i j k : U, trial i j k = true)
    {f : List U → M} {p s t : List U} {i j a b : U}
    (hi : bad i j = true) (ha : bad a b = true)
    (ih : lower f (p ++ i :: j :: s)) (m : List U)
    (he : i :: j :: s = m ++ a :: b :: t) :
    run f p i j s = run f (p ++ m) a b t := by
  cases m with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [List.append_nil]
  | cons x m =>
    cases m with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact overlap check hi ha ih
    | cons y m =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact separated hi ha ih

theorem compare_runs (check : ∀ i j k : U, trial i j k = true)
    {f : List U → M} {p q s t : List U} {i j a b : U}
    (hi : bad i j = true) (ha : bad a b = true)
    (ih : lower f (p ++ i :: j :: s))
    (he : p ++ i :: j :: s = q ++ a :: b :: t) :
    run f p i j s = run f q a b t := by
  have ih' := ih
  rw [he] at ih'
  rcases List.append_eq_append_iff.mp he with ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
  · exact prefix_runs check hi ha ih m hm
  · exact (prefix_runs check ha hi ih' m hm).symm

end EPR.GB
end

section
/- Extend an arbitrary function on normal words to a functional on all
   words satisfying every local rewriting rule, at every position. -/

noncomputable section
namespace EPR.GB
open scoped Classical

variable {M : Type} [AddCommGroup M]

def normalize (f : List U → M) (w : List U) : M :=
  if h : Nonempty (Cut w) then
    let c := Classical.choice h
    run (fun y => if key y < key w then normalize f y else 0) c.pre c.i c.j c.post
  else f w
termination_by key w

theorem normalize_normal (f : List U → M) {w : List U} (hw : Normal w) :
    normalize f w = f w := by
  rw [normalize, dite_eq_right ((normal_iff w).mp hw)]

theorem normalize_cut (f : List U → M) {w : List U} (h : Nonempty (Cut w)) :
    let c := Classical.choice h
    normalize f w = run (normalize f) c.pre c.i c.j c.post := by
  let c := Classical.choice h
  rw [normalize, dite_eq_left h]
  apply value_congr
  intro p hp
  have hk : key (c.pre ++ p.2.1 :: p.2.2 :: c.post) < key w := by
    exact (pair_lt c.pre c.post c.red hp).trans_eq (congrArg key c.decomp.symm)
  exact ite_eq_left hk

theorem normalize_obey (check : ∀ i j k : U, trial i j k = true) (f : List U → M)
    (w : List U) : obey (normalize f) w := by
  induction w using (measure key).wf.induction with
  | h w ih =>
    intro p i j s hw hi
    have h : Nonempty (Cut w) := ⟨⟨p,i,j,s,hw,hi⟩⟩
    let c := Classical.choice h
    have hlow : lower (normalize f) w := ih
    rw [c.decomp] at hlow
    exact (normalize_cut f h).trans
      (compare_runs check c.red hi hlow (c.decomp.symm.trans hw))

end EPR.GB
end
end

section
/- On the space of functionals respecting the relations, appending a
   letter to the argument defines a linear action. This model detects
   every normal word separately and is valid in the universal algebra. -/

noncomputable section
namespace EPR.GB

variable {K D T α : Type} [Field K] [Ring D] [Algebra K D] [AddCommGroup T] [Module K T]

theorem value_map {N : Type} [AddCommGroup N] [Module K N] (F : T →ₗ[K] N)
    (xs : Terms α) (f : α → T) : F (value xs f) = value xs (fun i => F (f i)) := by
  induction xs with
  | nil => rw [value_nil, value_nil, map_zero]
  | cons p xs ih =>
    obtain ⟨s,a⟩ := p
    rw [value_cons, value_cons, map_add, ih]
    cases s <;> simp [signed]

def coherent (K : Type) [Field K] : Submodule K (List U → K) := by
  refine ⟨⟨⟨{f | ∀ w, obey f w}, ?_⟩, ?_⟩, ?_⟩
  · intro f g hf hg w p i j s he h
    change f w + g w = value (rhs i j) (fun t =>
      f (p ++ t.1 :: t.2 :: s) + g (p ++ t.1 :: t.2 :: s))
    rw [hf w p i j s he h, hg w p i j s he h, value_add]
    rfl
  · intro w p i j s _ _
    simp [run, value, signed]
  · intro a f hf w p i j s he h
    change a * f w = value (rhs i j) (fun t => a * f (p ++ t.1 :: t.2 :: s))
    rw [hf w p i j s he h]
    exact value_map (LinearMap.mulLeft K a) _ _

def shift (K : Type) [Field K] (i : U) : Module.End K ↥(coherent K) where
  toFun f := ⟨fun w => f.val (w ++ [i]), by
    intro w p a b s he h
    have h' := f.property (w ++ [i]) p a b (s ++ [i]) (by simp [he]) h
    simpa only [run, List.append_assoc, List.cons_append] using h'⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sample (f : ↥(coherent K)) (w : List U) : Module.End K ↥(coherent K) →ₗ[K] K where
  toFun L := (L f).val w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sample_pair (f : ↥(coherent K)) (p : List U) (t : U × U) :
    sample f p (pairProduct (shift K) t) = f.val (p ++ [t.1, t.2]) := by
  change f.val ((p ++ [t.1]) ++ [t.2]) = _
  rw [List.append_assoc]
  rfl

theorem shift_rules (K : Type) [Field K] : Rules (shift K) := by
  intro i j h
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext p
  change sample f p (pairProduct (shift K) (i,j)) =
    sample f p (value (rhs i j) (pairProduct (shift K)))
  rw [value_map (sample f p) (rhs i j) (pairProduct (shift K))]
  simp only [sample_pair]
  exact f.property _ p i j [] rfl h

theorem sample_word (f : ↥(coherent K)) (p w : List U) :
    sample f p (word (shift K) w) = f.val (p ++ w) := by
  induction w generalizing p with
  | nil => simp only [word, List.map_nil, List.prod_nil, List.append_nil]; rfl
  | cons i w ih =>
    rw [word_cons]
    change sample f (p ++ [i]) (word (shift K) w) = _
    rw [ih, List.append_assoc]
    rfl

theorem detector (check : ∀ i j k : U, trial i j k = true)
    (X : U → D) (hX : Universal K X) (w : List U) :
    ∃ L : D →ₗ[K] K, ∀ v, Normal v → L (word X v) = if v = w then 1 else 0 := by
  let δ : List U → K := fun z => if z = w then 1 else 0
  let f : ↥(coherent K) := ⟨normalize δ, normalize_obey check δ⟩
  obtain ⟨F, hF⟩ := hX.2 _ (shift K) (letters_of_rules K (shift_rules K))
  refine ⟨(sample f []).comp F.toLinearMap, ?_⟩
  intro v hv
  have hm : F (word X v) = word (shift K) v := by
    have hfun : F ∘ X = shift K := by funext i; exact hF i
    rw [word, word, map_list_prod, List.map_map, hfun]
  change sample f [] (F (word X v)) = _
  rw [hm, sample_word, List.nil_append]
  exact normalize_normal δ hv

end EPR.GB
end
end

section
/- Normal words span each length component. Conversely, the coordinate
   detectors from the dual action prove independence, even across lengths. -/

noncomputable section
namespace EPR.GB

abbrev NW (n : ℕ) := {w : List U // w.length = n ∧ Normal w}

theorem finite_pack (n : ℕ) (P : List U → Prop) :
    Finite {w : List U // w.length = n ∧ P w} := by
  have hs : {w : List U | w.length = n ∧ P w} ⊆
      Set.range (fun c : Fin n → U => List.ofFn c) := by
    rintro w ⟨rfl, _⟩
    exact ⟨w.get, List.ofFn_get w⟩
  exact ((Set.finite_range _).subset hs).to_subtype

variable {K D : Type} [Field K] [Ring D] [Algebra K D]

theorem value_mem {α : Type} (N : Submodule K D) (xs : Terms α) (f : α → D)
    (h : ∀ p ∈ xs, f p.2 ∈ N) : value xs f ∈ N := by
  induction xs with
  | nil => rw [value_nil]; exact N.zero_mem
  | cons p xs ih =>
    obtain ⟨s,a⟩ := p
    rw [value_cons]
    apply N.add_mem
    · have ha : f a ∈ N := h _ List.mem_cons_self
      cases s
      · exact N.neg_mem ha
      · exact ha
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem word_run [CharZero K] {X : U → D} (hX : Letters K X)
    (p : List U) {i j : U} (s : List U) (h : bad i j = true) :
    word X (p ++ i :: j :: s) = run (word X) p i j s := by
  let F := (LinearMap.mulLeft K (word X p)).comp (LinearMap.mulRight K (word X s))
  rw [word_append, word_cons, word_cons, ← mul_assoc (X i), rules_of_letters hX i j h]
  change F (value (rhs i j) (pairProduct X)) = _
  rw [value_map F]
  apply value_congr
  intro t _
  change word X p * (X t.2.1 * X t.2.2 * word X s) = _
  rw [word_append, word_cons, word_cons, mul_assoc (X t.2.1)]

theorem span_words [CharZero K] {X : U → D} (hX : Letters K X) (n : ℕ) :
    words K X n = Submodule.span K (Set.range (fun w : NW n => word X w.val)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    induction w using (measure key).wf.induction with
    | h w ih =>
      by_cases h : Normal w
      · exact Submodule.subset_span ⟨⟨w, hw, h⟩, rfl⟩
      rw [normal_iff, not_not] at h
      obtain ⟨⟨p,i,j,s,rfl,hi⟩⟩ := h
      rw [word_run hX p s hi]
      apply value_mem
      intro t ht
      exact ih _ (pair_lt p s hi ht) (by simpa only [List.length_append, List.length_cons] using hw)
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact Submodule.subset_span ⟨w.val, w.property.1, rfl⟩

theorem independent_of_check (check : ∀ i j k : U, trial i j k = true)
    (X : U → D) (hX : Universal K X) :
    LinearIndependent K (fun w : {w : List U // Normal w} => word X w.val) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨L, hL⟩ := detector check X hX i.val
  have he := congrArg L hg
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi] at he
  · simpa only [map_smul, hL i.val i.property, ite_true, smul_eq_mul, mul_one] using he
  · intro j _ hji
    have hne : j.val ≠ i.val := fun h => hji (Subtype.ext h)
    rw [map_smul, hL j.val j.property, ite_eq_right hne, smul_zero]

theorem dim_words_of_check [CharZero K] (check : ∀ i j k : U, trial i j k = true)
    (X : U → D) (hX : Universal K X) (n : ℕ) :
    Module.finrank K ↥(words K X n) = Nat.card (NW n) := by
  have : Finite (NW n) := finite_pack n Normal
  let := Fintype.ofFinite (NW n)
  let f : NW n → {w : List U // Normal w} := fun w => ⟨w.val,w.property.2⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun z : {w : List U // Normal w} => z.val) he)
  have hli : LinearIndependent K (fun w : NW n => word X w.val) :=
    (independent_of_check check X hX).comp f hf
  rw [span_words hX.1, finrank_span_eq_card hli, Nat.card_eq_fintype_card]

end EPR.GB
end
end

section
noncomputable section
namespace EPR

variable {K D : Type} [Field K] [Ring D] [Algebra K D]

theorem gb_independent (X : U → D) (hX : Universal K X) :
    LinearIndependent K (fun w : {w : List U // GB.Normal w} => word X w.val) :=
  GB.independent_of_check GB.checked X hX

theorem gb_dim [CharZero K] (X : U → D) (hX : Universal K X) (n : ℕ) :
    Module.finrank K ↥(words K X n) = Nat.card (GB.NW n) :=
  GB.dim_words_of_check GB.checked X hX n

end EPR
end
end

section
/- Counting normal words by their first letter gives 27 states. A
   predecessor i admits a successor j precisely when bad i j is false. -/

noncomputable section
namespace EPR.GB

abbrev Pack (P : List U → Prop) (n : ℕ) := {w : List U // w.length = n ∧ P w}

def count (P : List U → Prop) (n : ℕ) : ℤ := Nat.card (Pack P n)

theorem count_zero {P : List U → Prop} (h : P []) : count P 0 = 1 := by
  let e : Pack P 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨[],rfl,h⟩
      left_inv := fun x => Subtype.ext (List.length_eq_zero_iff.mp x.property.1).symm
      right_inv := fun _ => rfl }
  simp [count, Nat.card_congr e]

theorem count_succ (P : List U → Prop) (n : ℕ) :
    count P (n+1) = ∑ i : U, count (fun s => P (i :: s)) n := by
  let A := fun i : U => Pack (fun s => P (i :: s)) n
  have hA : ∀ i, Finite (A i) := fun i => finite_pack n (fun s => P (i :: s))
  let f : (Σ i, A i) → Pack P (n+1) := fun x =>
    ⟨x.1 :: x.2.val, by rw [List.length_cons, x.2.property.1], x.2.property.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,⟨l,hl⟩⟩ ⟨j,⟨s,hs⟩⟩ he
      have h : i :: l = j :: s := congrArg Subtype.val he
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      rfl
    · rintro ⟨w,hw,hP⟩
      cases w with
      | nil => simp at hw
      | cons i s =>
        rw [List.length_cons, Nat.succ.injEq] at hw
        exact ⟨⟨i,⟨s,hw,hP⟩⟩,rfl⟩
  unfold count
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma, Nat.cast_sum]

def states (n : ℕ) (i : U) : ℤ := count (fun s => Normal (i :: s)) n

def transition (a : U → ℤ) (i : U) : ℤ := ∑ j : U, if bad i j then 0 else a j

theorem states_zero (i : U) : states 0 i = 1 := count_zero (P := fun s => Normal (i :: s)) True.intro

theorem states_succ (n : ℕ) (i : U) : states (n+1) i = transition (states n) i := by
  rw [states, count_succ, transition]
  apply Finset.sum_congr rfl
  intro j _
  cases h : bad i j with
  | false => simp [Normal, h, states]
  | true => simp [Normal, h, count, Pack]

theorem total_zero : count Normal 0 = 1 := count_zero True.intro

theorem total_succ (n : ℕ) : count Normal (n+1) = ∑ i, states n i := count_succ Normal n

end EPR.GB
end
end

section
/- The first eighteen state vectors. Every row after the first is
   checked by the transition rule, as are the initial scalar equations
   and the single vector equation that propagates the recurrence. -/

namespace EPR

def gbDen : ℕ → ℤ
  | 0 => 1
  | 1 => -10
  | 2 => 28
  | 3 => -28
  | 4 => 10
  | 5 => -1
  | _ => 0

namespace GB

def table : ℕ → List ℕ
  | 0 =>
    [1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1,
      1, 1, 1]
  | 1 =>
    [26, 25, 24, 23, 22, 21,
      22, 20, 18, 19, 18, 16,
      14, 15, 12, 17, 12, 9,
      11, 7, 6, 10, 5, 3,
      2, 1, 0]
  | 2 =>
    [352, 327, 303, 280, 258, 237,
      258, 216, 177, 197, 179, 142,
      110, 127, 83, 162, 81, 45,
      72, 27, 21, 62, 12, 3,
      1, 0, 0]
  | 3 =>
    [3380, 3053, 2750, 2470, 2212, 1975,
      2212, 1738, 1324, 1541, 1362, 985,
      696, 858, 486, 1200, 453, 198,
      414, 99, 78, 352, 25, 1,
      0, 0, 0]
  | 4 =>
    [26482, 23429, 20679, 18209, 15997, 14022,
      15997, 12047, 8748, 10506, 9144, 6222,
      4164, 5364, 2820, 7944, 2511, 969,
      2406, 456, 378, 2054, 79, 0,
      0, 0, 0]
  | 5 =>
    [184145, 160716, 140037, 121828, 105831, 91809,
      105831, 77787, 55017, 67281, 58137, 38289,
      24981, 32925, 16797, 50193, 14526, 5373,
      14391, 2511, 2133, 12337, 378, 0,
      0, 0, 0]
  | 6 =>
    [1199108, 1038392, 898355, 776527, 670696, 578887,
      670696, 487078, 340252, 419797, 361660, 234682,
      151564, 201757, 101842, 311467, 86845, 31750,
      87451, 14848, 12715, 75114, 2133, 0,
      0, 0, 0]
  | 7 =>
    [7554508, 6516116, 5617761, 4841234, 4170538, 3591651,
      4170538, 3012764, 2093625, 2592967, 2231307, 1439146,
      925922, 1237389, 622323, 1919840, 527610, 192261,
      534872, 89962, 77247, 459758, 12715, 0,
      0, 0, 0]
  | 8 =>
    [46877546, 40361430, 34743669, 29902435, 25731897, 22140246,
      25731897, 18548595, 12863319, 15955628, 13724321, 8831206,
      5673977, 7593817, 3814265, 11804481, 3226527, 1174554,
      3279393, 549720, 472473, 2819635, 77247, 0,
      0, 0, 0]
  | 9 =>
    [289020732, 248659302, 213915633, 184013198, 158281301, 136141055,
      158281301, 114000809, 78997244, 98045181, 84320860, 54210410,
      34812112, 46616593, 23404030, 72516379, 19781104, 7198468,
      20124637, 3369355, 2896882, 17305002, 472473, 0,
      0, 0, 0]
  | 10 =>
    [1777363329, 1528704027, 1314788394, 1130775196, 972493895, 836352840,
      972493895, 700211785, 485073486, 602166604, 517845744, 332817895,
      213684923, 286201302, 143664300, 445329365, 121387440, 44168349,
      123539663, 20674357, 17777475, 106234661, 2896882, 0,
      0, 0, 0]
  | 11 =>
    [10919282478, 9390578451, 8075790057, 6945014861, 5972520966, 5136168126,
      5972520966, 4299815286, 2978388960, 3697648682, 3179802938, 2043404461,
      1311873794, 1757203159, 882008192, 2734473573, 745156989, 271123038,
      758468529, 126909018, 109131543, 652233868, 17777475, 0,
      0, 0, 0]
  | 12 =>
    [67058012932, 57667434481, 49591644424, 42646629563, 36674108597, 31537940471,
      36674108597, 26401772345, 18287215259, 22704123663, 19524320725, 12546162116,
      8054485384, 10788958957, 5415274033, 16789847152, 4574854822, 1664520433,
      4656805504, 779142886, 670011343, 4004571636, 109131543, 0,
      0, 0, 0]
  | 13 =>
    [411763063934, 354095629453, 304503985029, 261857355466, 225183246869, 193645306398,
      225183246869, 162107365927, 112282210197, 139403242264, 119878921539, 77031924418,
      49453118309, 66242965461, 33248885319, 103089074387, 28088416335, 10219662912,
      28592079815, 4783714522, 4113703179, 24587508179, 670011343, 0,
      0, 0, 0]
  | 14 =>
    [2528261574190, 2174165944737, 1869661959708, 1607804604242, 1382621357373, 1188976050975,
      1382621357373, 995330744577, 689403227982, 855927502313, 736048580774, 472968061300,
      303636021452, 406725095839, 204144170672, 632959506387, 172458530730, 62747017038,
      175552090857, 29371222701, 25257519522, 150964582678, 4113703179, 0,
      0, 0, 0]
  | 15 =>
    [15523458852409, 13349292907672, 11479630947964, 9871826343722, 8489204986349, 7300228935374,
      8489204986349, 6111252884399, 4232873605442, 5255325382086, 4519276801312, 2903978041829,
      1864293439603, 2497252945990, 1253424173092, 3886317294925, 1058875402486, 385259118937,
      1077872082235, 180335805379, 155078285857, 926907499557, 25257519522, 0,
      0, 0, 0]
  | 16 =>
    [95312969390081, 81963676482409, 70484045534445, 60612219190723, 52123014204374, 44822785269000,
      52123014204374, 37522556333626, 25989453792810, 32267230951540, 27747954150228, 17830150368895,
      11446580127980, 15332897422905, 7695903008898, 23861636855303, 6501387430569, 2365451192550,
      6618030926663, 1107243304936, 952165019079, 5691123427106, 155078285857, 0,
      0, 0, 0]
  | 17 =>
    [585213597484270, 503249921001861, 432765875467416, 372153656276693, 320030642072319, 275207856803319,
      320030642072319, 230385071534319, 159572832472509, 198117840582779, 170369886432551, 109475451152074,
      70280916873866, 94142553729169, 47252116442063, 146508249577248, 39917892587994, 14523640963641,
      40634085515400, 6798366732042, 5846201712963, 34942962088294, 952165019079, 0,
      0, 0, 0]

  | _ => []

def tab (n : ℕ) (i : U) : ℤ := ((table n)[i.val]?.getD 0 : ℕ)

def stepTab (n : ℕ) (i : U) : ℤ :=
  (Sparse.indices.map fun j => if bad i j then 0 else tab n j).sum

def totalTab : ℕ → ℤ
  | 0 => 1
  | n+1 => (Sparse.indices.map (tab n)).sum

def initialConvolution (n : ℕ) : ℤ :=
  (List.ofFn fun i : Fin (n+1) => gbDen i.val * totalTab (n - i.val)).sum

def recurrence (x : ℕ → ℤ) (n : ℕ) : ℤ :=
  x (n+5) - 10 * x (n+4) + 28 * x (n+3) - 28 * x (n+2) + 10 * x (n+1) - x n

theorem tab_zero : ∀ i : U, tab 0 i = 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem tab_succ : ∀ n : Fin 17, ∀ i : U, tab (n.val+1) i = stepTab n.val i := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem tab_recurrence : ∀ i : U, recurrence (fun n => tab n i) 12 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem tab_initial : ∀ n : Fin 18,
    initialConvolution n.val = (Nat.choose 17 n.val : ℤ) := by
  decide +kernel

end GB
end EPR
end

section
/- Propagate the verified vector recurrence by the transition matrix.
   The finite table is used only for its initial conditions. -/

noncomputable section
namespace EPR.GB

theorem indices_sum (f : U → ℤ) : (Sparse.indices.map f).sum = ∑ i, f i := by
  rw [Sparse.indices, List.map_ofFn, Fin.sum_ofFn]
  rfl

theorem states_tab (n : ℕ) (hn : n ≤ 17) (i : U) : states n i = tab n i := by
  induction n generalizing i with
  | zero => rw [states_zero, tab_zero]
  | succ n ih =>
    have he : tab (n+1) i = stepTab n i := tab_succ ⟨n,by omega⟩ i
    rw [states_succ, he, stepTab, indices_sum, transition]
    simp only [ih (by omega : n ≤ 17)]

theorem count_tab (n : ℕ) (hn : n ≤ 17) : count Normal n = totalTab n := by
  cases n with
  | zero => exact total_zero
  | succ n =>
    rw [total_succ, totalTab, indices_sum]
    simp only [states_tab n (by omega)]

def defect (n : ℕ) (i : U) : ℤ := recurrence (fun m => states m i) n

theorem defect_init (i : U) : defect 12 i = 0 := by
  unfold defect recurrence
  dsimp only
  rw [states_tab (12+5) (by decide), states_tab (12+4) (by decide),
    states_tab (12+3) (by decide), states_tab (12+2) (by decide),
    states_tab (12+1) (by decide), states_tab 12 (by decide)]
  exact tab_recurrence i

theorem defect_succ (n : ℕ) (i : U) :
    defect (n+1) i = transition (defect n) i := by
  unfold defect recurrence
  change states ((n+5)+1) i - 10 * states ((n+4)+1) i +
    28 * states ((n+3)+1) i - 28 * states ((n+2)+1) i +
    10 * states ((n+1)+1) i - states (n+1) i = _
  rw [states_succ (n+5), states_succ (n+4), states_succ (n+3),
    states_succ (n+2), states_succ (n+1), states_succ n]
  simp only [transition, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases h : bad i j <;> simp

theorem defect_zero (n : ℕ) (hn : 12 ≤ n) (i : U) : defect n i = 0 := by
  induction n, hn using Nat.le_induction generalizing i with
  | base => exact defect_init i
  | succ n _ ih => simp [defect_succ, transition, ih]

theorem scalar_recurrence (n : ℕ) (hn : 12 ≤ n) :
    recurrence (count Normal) (n+1) = 0 := by
  change count Normal ((n+5)+1) - 10 * count Normal ((n+4)+1) +
    28 * count Normal ((n+3)+1) - 28 * count Normal ((n+2)+1) +
    10 * count Normal ((n+1)+1) - count Normal (n+1) = 0
  rw [total_succ (n+5), total_succ (n+4), total_succ (n+3),
    total_succ (n+2), total_succ (n+1), total_succ n]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero (fun i _ => defect_zero n hn i)

theorem initial_values (n : ℕ) (hn : n ≤ 17) :
    (∑ i ∈ Finset.range (n+1), gbDen i * count Normal (n-i)) = (Nat.choose 17 n : ℤ) := by
  have he : initialConvolution n = (Nat.choose 17 n : ℤ) := tab_initial ⟨n,by omega⟩
  rw [← he, initialConvolution, Fin.sum_ofFn, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [count_tab _ (by omega)]

end EPR.GB
end
end

section
/- Coefficient form of the Hilbert series identity. -/

noncomputable section
namespace EPR
namespace GB

theorem den_vanish {i : ℕ} (hi : 6 ≤ i) : gbDen i = 0 := by
  rw [show i = i - 6 + 6 by omega]
  rfl

theorem long_sum (f : ℕ → ℤ) (m : ℕ) :
    (∑ i ∈ Finset.range (m+6+1), gbDen i * f (m+6-i)) = recurrence f (m+1) := by
  have ht : (∑ i ∈ Finset.range 6, gbDen i * f (m+6-i)) =
      ∑ i ∈ Finset.range (m+6+1), gbDen i * f (m+6-i) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    rw [den_vanish (Nat.le_of_not_lt fun h => hi (Finset.mem_range.mpr h)), zero_mul]
  rw [← ht]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gbDen, recurrence]
  rw [Nat.sub_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
    show m + 6 - 5 = m + 1 by omega]
  ring

theorem count_convolution (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), gbDen i * count Normal (n-i)) = (Nat.choose 17 n : ℤ) := by
  by_cases hn : n ≤ 17
  · exact initial_values n hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 6 ≤ n)
  rw [Nat.add_comm] at hm
  have h : 12 ≤ m := by omega
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, hm, long_sum]
  exact scalar_recurrence m h

end GB

theorem gb_convolution {K D : Type} [Field K] [CharZero K] [Ring D] [Algebra K D]
    (X : U → D) (hX : Universal K X) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), gbDen i * (Module.finrank K ↥(words K X (n-i)) : ℤ)) =
      (Nat.choose 17 n : ℤ) := by
  simp only [gb_dim X hX]
  exact GB.count_convolution n

end EPR
end
end
