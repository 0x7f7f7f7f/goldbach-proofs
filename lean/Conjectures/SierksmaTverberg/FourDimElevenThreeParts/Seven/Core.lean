import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Base.Recovery

/-!
# Seven-row classification by a packed compatibility graph

The rows are the same words and use the same edge predicate as in SevenScan.
Every compressed word, lane, adjacency mask and extra permutation cut is checked
in the kernel. The finite inputs in Cases42, Cases52, Cases63 and Cases64 are
untrusted. Each module ends in the original statement about Lists.
-/

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Seven.Fast
open ElevenGeom.Recovery

variable {m d : ℕ} {C : Type}

/- Every allowed word of length m is determined by all but its last
trit. Keep one bit at offset 4i for each compressed word i. -/
structure Sheet where
  count : ℕ
  magic : ℕ
  words : ℕ
  init : ℕ
  admissible : ℕ
  links : ℕ

def ix (x : ℕ) : ℕ := x / 3
def pos (i : ℕ) : ℕ := 4*i
def word (T : Sheet) (i : ℕ) : ℕ := (T.words >>> (10*i)) % 1024
def adj (T : Sheet) (i : ℕ) : ℕ :=
  (T.links >>> (pos T.count * (i/4) + i % 4)) &&& T.init
def usable (T : Sheet) (j : ℕ) : ℕ :=
  (T.admissible >>> (pos T.count * j)) &&& T.init

def Base (T : Sheet) (m : ℕ) : Prop :=
  ∀ x ∈ book m, ix x < T.count ∧ word T (ix x) = x ∧ T.init.testBit (pos (ix x)) = true ∧
    ∀ j ∈ List.range (m-1), slot x (j+1) ≤ slot x j →
      (usable T j).testBit (pos (ix x)) = true

def Edges (T : Sheet) (m d : ℕ) : Prop :=
  ∀ x ∈ book m, ∀ y ∈ book m, edge m d x y = true →
    (adj T (ix x)).testBit (pos (ix y)) = true

def baseCheck (T : Sheet) (m : ℕ) : Bool :=
  (book m).all fun x => decide (ix x < T.count) && (word T (ix x) == x) &&
    T.init.testBit (pos (ix x)) &&
    (List.range (m-1)).all fun j =>
      decide (slot x (j+1) > slot x j) || (usable T j).testBit (pos (ix x))

lemma base_ok {T : Sheet} (h : baseCheck T m = true) : Base T m := by
  simp only [baseCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.or_eq_true] at h
  intro x hx
  obtain ⟨⟨⟨hi,hw⟩,hb⟩,he⟩ := h x hx
  exact ⟨hi,hw,hb,fun j hj hj' => (he j hj).resolve_left (not_lt.mpr hj')⟩

/- Extract a bit index by multiplying its isolated square into a small
reversed table. Soundness does not require this heuristic to be correct:
the recursion must actually exhaust the mask before the fuel runs out. -/
def pick (T : Sheet) (w : ℕ) : ℕ :=
  let a := w - (w &&& (w-1))
  ((T.magic * (a*a)) >>> (8*(T.count-1))) % 256

def each (T : Sheet) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, w => w == 0
  | k+1, w =>
    if w == 0 then true else
      let i := pick T w
      f i && each T f k (w ^^^ (1 <<< pos i))

lemma each_ok {T : Sheet} {f : ℕ → Bool} (k w i : ℕ)
    (h : each T f k w = true) (hi : w.testBit (pos i) = true) :
    f i = true := by
  induction k generalizing w with
  | zero =>
    rw [each, beq_iff_eq] at h
    simp [h] at hi
  | succ k ih =>
    have hne : w ≠ 0 := by intro h0; simp [h0] at hi
    simp only [each, ite_eq_right (show ¬(w == 0) = true by simpa using hne),
      Bool.and_eq_true] at h
    by_cases e : pick T w = i
    · exact e ▸ h.1
    · apply ih _ h.2
      have hp : pos (pick T w) ≠ pos i := by simpa [pos] using e
      simp [Nat.shiftLeft_eq, hp, hi]

def allow (T : Sheet) : List ℕ → ℕ → ℕ
  | [], w => w
  | j::js, w => allow T js (w &&& usable T j)

lemma allow_ok {T : Sheet} {x w : ℕ} (hb : Base T m) (hx : x ∈ book m)
    (js : List ℕ) (hs : js ⊆ List.range (m-1)) (hf : fits js x = true)
    (hw : w.testBit (pos (ix x)) = true) :
    (allow T js w).testBit (pos (ix x)) = true := by
  simp only [fits, List.all_eq_true, decide_eq_true_eq] at hf
  induction js generalizing w with
  | nil => exact hw
  | cons j js ih =>
    refine ih (fun k hk => hs (List.mem_cons_of_mem _ hk)) ?_
      (fun k hk => hf k (List.mem_cons_of_mem _ hk))
    rw [Nat.testBit_and, hw, Bool.true_and]
    exact (hb x hx).2.2.2 _ (hs List.mem_cons_self) (hf _ List.mem_cons_self)

def descend (T : Sheet) (leaf : List ℕ → Bool) :
    ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, seen, _, _ => leaf seen
  | k+1, seen, ties, w => each T (fun i =>
      let x := word T i
      descend T leaf k (x::seen) (tight ties x) (w &&& adj T i))
    T.count (allow T ties w)

lemma descend_ok {T : Sheet} (hb : Base T m) (he : Edges T m d)
    (leaf : List ℕ → Bool) (seen js xs : List ℕ) (w : ℕ)
    (h : descend T leaf xs.length seen js w = true)
    (hs : xs ⊆ book m) (hj : js ⊆ List.range (m-1))
    (hw : ∀ x ∈ xs, w.testBit (pos (ix x)) = true)
    (hp : xs.Pairwise (fun a b => edge m d a b = true))
    (hg : growing js xs) : leaf (xs.reverse ++ seen) = true := by
  induction xs generalizing seen js w with
  | nil => exact h
  | cons x xs ih =>
    rw [growing] at hg
    rw [List.pairwise_cons] at hp
    rw [List.length_cons, descend] at h
    have hx := hs List.mem_cons_self
    have e := each_ok _ _ (ix x) h
      (allow_ok hb hx js hj hg.1 (hw _ List.mem_cons_self))
    simp only [(hb x hx).2.1] at e
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ih _ _ _ e (fun a ha => hs (List.mem_cons_of_mem _ ha))
      (fun j hj' => hj (List.mem_filter.mp hj').1) ?_ hp.2 hg.2
    intro y hy
    have hy' := List.mem_cons_of_mem x hy
    rw [Nat.testBit_and, hw _ hy', Bool.true_and]
    exact he x hx y (hs hy') (hp.1 y hy)

end ElevenGeom.Seven.Fast
end

noncomputable section
namespace ElevenGeom.Seven.Fast

variable {T : Sheet} {m d : ℕ}

/- The entries in a vector occupy disjoint four-bit lanes. Each coordinate
adds at most 2, so a six-coordinate sum has no carries between lanes. -/
def lane (v i : ℕ) : ℕ := (v >>> pos i) % 16

lemma lane_div (v i : ℕ) : lane v i = v / 16^i % 16 := by
  rw [lane, pos, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

lemma div_add_aux (x y i : ℕ) (h : ∀ j < i, lane x j + lane y j < 16) :
    (x+y) / 16^i = x / 16^i + y / 16^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e := h i (Nat.lt_succ_self i)
    rw [lane_div, lane_div] at e
    simp only [pow_succ, ← Nat.div_div_eq_div_mul, ih (fun j hj => h j (by omega))]
    omega

lemma lane_add (x y i : ℕ) (h : ∀ j ≤ i, lane x j + lane y j < 16) :
    lane (x+y) i = lane x i + lane y i := by
  have e := h i le_rfl
  rw [lane_div, lane_div] at e
  rw [lane_div, lane_div, lane_div, div_add_aux x y i (fun j hj => h j hj.le)]
  omega

lemma lane_sum {n k : ℕ} (f : ℕ → ℕ) (hn : n ≤ 6)
    (hf : ∀ j < n, ∀ i < k, lane (f j) i ≤ 2) :
    ∀ i < k, lane (totalN n f) i = totalN n (fun j => lane (f j) i) ∧
      lane (totalN n f) i ≤ 2*n := by
  induction n with
  | zero => simp [totalN, lane]
  | succ n ih =>
    specialize ih (by omega) (fun j hj => hf j (by omega))
    intro i hi
    have z : ∀ j < k, lane (totalN n f) j + lane (f n) j ≤ 2*(n+1) := by
      intro j hj
      have a := hf n (by omega) j hj
      have b := (ih j hj).2
      omega
    rw [totalN, totalN, lane_add _ _ i (fun j hj => by
      have a := z j (by omega)
      omega)]
    exact ⟨by rw [(ih i hi).1], z i hi⟩

lemma lane_bit (x i b : ℕ) (hb : b < 4) :
    (lane x i).testBit b = x.testBit (b + pos i) := by
  change ((x >>> pos i) % 2^4).testBit b = _
  rw [Nat.testBit_mod_two_pow]
  simp [hb, Nat.add_comm]

def differs (x y : ℕ) : ℕ :=
  let z := x ^^^ y
  z ||| (z >>> 1) ||| (z >>> 2) ||| (z >>> 3)

lemma differs_false {x y i : ℕ} (e : lane x i = lane y i) :
    (differs x y).testBit (pos i) = false := by
  have f (b : ℕ) (hb : b < 4) :
      (x ^^^ y).testBit (b + pos i) = false := by
    rw [Nat.testBit_xor, ← lane_bit x i b hb, ← lane_bit y i b hb, e]
    simp
  have z := f 0 (by decide)
  rw [zero_add] at z
  simp only [differs, Nat.testBit_or, Nat.testBit_shiftRight, z, f 1 (by decide),
    f 2 (by decide), f 3 (by decide), Bool.or_self]

lemma upper_true {x i : ℕ} (e : 8 ≤ lane x i) :
    (x >>> 3).testBit (pos i) = true := by
  rw [Nat.testBit_shiftRight, ← lane_bit x i 3 (by decide), Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]
  have h : lane x i < 16 := Nat.mod_lt _ (by decide)
  norm_num
  omega

structure Planes where
  sums : ℕ
  gaps : ℕ

def slice (T : Sheet) (v j a : ℕ) : ℕ :=
  (v >>> (pos T.count * (3*j+a))) % (2 ^ pos T.count)

def sumVal (x y : ℕ) := (x+y+2) % 3
def gapVal (x y : ℕ) := if x = y then 0 else 1

def checkPlanes (T : Sheet) (P : Planes) (m d : ℕ) : Bool :=
  (List.range T.count).all fun i =>
    (lane (T.init*m) i == m) && (lane (T.init*(8-d)) i == 8-d) &&
    (List.range m).all fun j => (List.range 3).all fun a =>
      let b := slot (word T i) j
      (lane (slice T P.sums j a) i == sumVal a b) &&
      (lane (slice T P.gaps j a) i == gapVal a b)

def vector (T : Sheet) (v m x : ℕ) : ℕ :=
  totalN m (fun j => slice T v j (slot x j))

def assembled (T : Sheet) (P : Planes) (m d x : ℕ) : ℕ :=
  let bad := differs (vector T P.sums m x) (T.init*m) ||| (2 ^ pos (ix x + 1) - 1)
  let ok := (vector T P.gaps m x + T.init*(8-d)) >>> 3
  (T.init ^^^ bad) &&& T.init &&& ok

def checkEdges (T : Sheet) (P : Planes) (m d : ℕ) : Bool :=
  (book m).all fun x => assembled T P m d x == adj T (ix x)

lemma vector_ok {v : ℕ} (x : ℕ) (hm : m ≤ 6) (f : ℕ → ℕ → ℕ)
    (hf : ∀ a b, f a b ≤ 2)
    (h : ∀ i < T.count, ∀ j < m, ∀ a < 3,
        lane (slice T v j a) i = f a (slot (word T i) j)) :
    ∀ i < T.count, lane (vector T v m x) i =
      totalN m (fun j => f (slot x j) (slot (word T i) j)) := by
  have e (i : ℕ) (hi : i < T.count) (j : ℕ) (hj : j < m) :
      lane (slice T v j (slot x j)) i = f (slot x j) (slot (word T i) j) :=
    h i hi j hj _ (Nat.mod_lt _ (by decide))
  intro i hi
  refine (lane_sum _ hm ?_ i hi).1.trans ?_
  · intro j hj a ha
    rw [e a ha j hj]
    exact hf _ _
  rw [totalN_eq,totalN_eq]
  exact Finset.sum_congr rfl (fun j _ => e i hi j j.isLt)

lemma packed_ok (P : Planes) (hm : m ≤ 6) (hd : d ≤ 8)
    (hb : Base T m) (hp : checkPlanes T P m d = true)
    (he : checkEdges T P m d = true) : Edges T m d := by
  simp only [checkPlanes, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hp
  simp only [checkEdges, List.all_eq_true, beq_iff_eq] at he
  intro x hx y hy hxy
  have e := vector_ok (T := T) (v := P.sums) x hm sumVal
    (fun a b => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
    (fun i hi j hj a ha => ((hp i hi).2 j hj a ha).1)
  have g := vector_ok (T := T) (v := P.gaps) x hm gapVal
    (by intros; unfold gapVal; split <;> decide)
    (fun i hi j hj a ha => ((hp i hi).2 j hj a ha).2)
  have iy := (hb y hy).1
  have wy := (hb y hy).2.1
  have by' := (hb y hy).2.2.1
  simp only [edge, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hxy
  have lt : ix x < ix y := by
    have ne : ix x ≠ ix y := by
      intro eq
      have w := (hb x hx).2.1
      rw [eq, wy] at w
      exact hxy.1.1.ne w.symm
    unfold ix at ne ⊢
    omega
  have sm : lane (vector T P.sums m x) (ix y) = lane (T.init*m) (ix y) := by
    rw [e _ iy, wy, (hp _ iy).1.1]
    exact hxy.1.2
  have bound (i : ℕ) (hi : i < T.count) : lane (vector T P.gaps m x) i ≤ m := by
    rw [g i hi, totalN_eq]
    refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℕ)) ?_) ?_
    · intros; unfold gapVal; split <;> decide
    simp
  have ok : 8 ≤ lane (vector T P.gaps m x + T.init*(8-d)) (ix y) := by
    rw [lane_add, g _ iy, wy, (hp _ iy).1.2]
    · change 8 ≤ gapN m x y + (8-d)
      omega
    · intro i hi
      have hi' := hi.trans_lt iy
      rw [(hp i hi').1.2]
      have hh := bound i hi'
      omega
  have ord : (2 ^ pos (ix x + 1) - 1).testBit (pos (ix y)) = false := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_false_iff_not]
    unfold pos
    omega
  rw [← he x hx]
  simp only [assembled, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, by', ord,
    differs_false sm, upper_true ok]
  rfl

end ElevenGeom.Seven.Fast
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Seven.Fast
open ElevenGeom.Recovery
variable {C : Type} {m d : ℕ}

/- Put a later row in position i and swap two columns which earlier
rows did not distinguish. The first changed key cannot decrease. -/
def SwapMin (U : Plane m) : Prop :=
  ∀ i k, i ≤ k → ∀ p q : Fin m,
    (∀ a, a < i → U a p = U a q) →
    index (U i) ≤ index (U k ∘ Equiv.swap p q)

lemma minimal_swaps [Fintype C] (z : C → Nine.B → K) (hm : Fintype.card C = m)
    (hpos : 0 < m) :
    ∃ (f : Fin m ≃ C) (r : Equiv.Perm Nine.B),
      Reduced (label z f r) ∧ SwapMin (label z f r) := by
  let f₀ : Fin m ≃ C := Fintype.equivOfCardEq (by simp [hm])
  let F := fun a : (Fin m ≃ C) × Equiv.Perm Nine.B => objective (label z a.1 a.2)
  obtain ⟨⟨f,r⟩,_,h⟩ := exists_min_image univ F ⟨(f₀, Equiv.refl _),mem_univ _⟩
  have hmin : SwapMin (label z f r) := by
    intro i k hik p q eq
    by_contra! hh
    apply not_lt_of_ge (h ((Equiv.swap p q).trans f, (Equiv.swap i k).trans r) (mem_univ _))
    refine ⟨i,?_,?_⟩
    · intro a ha
      change index (label z f r ((Equiv.swap i k) a) ∘ Equiv.swap p q) =
        index (label z f r a)
      rw [Equiv.swap_apply_of_ne_of_ne ha.ne (ha.trans_le hik).ne]
      congr 1
      funext j
      change label z f r a (Equiv.swap p q j) = label z f r a j
      by_cases e : j=p
      · rw [e, Equiv.swap_apply_left]; exact (eq a ha).symm
      by_cases e' : j=q
      · rw [e', Equiv.swap_apply_right]; exact eq a ha
      rw [Equiv.swap_apply_of_ne_of_ne e e']
    · change index (label z f r ((Equiv.swap i k) i) ∘ Equiv.swap p q) < index (label z f r i)
      rwa [Equiv.swap_apply_left]
  refine ⟨f,r,⟨?_,?_⟩,hmin⟩
  · intro i k hik
    let p : Fin m := ⟨0,hpos⟩
    simpa using hmin i k hik p p (fun _ _ => rfl)
  · intro i p q hpq he
    by_contra! hh
    exact (not_lt_of_ge (hmin i i le_rfl p q he)) (swap_key _ p q hpq hh)

lemma swap_delta (u : Fin m → K) (p q : Fin m) (hpq : p < q)
    (s : ℕ) (hs : mark (u p) + s ≤ mark (u q)) :
    index (u ∘ Equiv.swap p q) + s*(3^q.val - 3^p.val) ≤ index u := by
  let G := fun i => mark (u i) * 3^i.val
  let H := fun i => mark (u (Equiv.swap p q i)) * 3^i.val
  have eq (i : Fin m) : H i + ((if p=i then G p else 0) + if q=i then G q else 0) =
      G i + ((if p=i then H p else 0) + if q=i then H q else 0) := by
    by_cases a : i=p
    · subst i; simp [hpq.ne', add_comm]
    by_cases b : i=q
    · subst i; simp [hpq.ne, add_comm]
    simp [G,H,Ne.symm a,Ne.symm b,Equiv.swap_apply_of_ne_of_ne a b]
  have v := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at v
  have hkey : H p + H q + s*(3^q.val - 3^p.val) ≤ G p + G q := by
    simp only [G,H,Equiv.swap_apply_left,Equiv.swap_apply_right]
    have hh : (3:ℕ)^p.val ≤ 3^q.val := (Nat.pow_lt_pow_right (by decide) hpq).le
    have e := Nat.sub_add_cancel hh
    have prod := Nat.mul_le_mul_right (3^q.val-3^p.val) hs
    nlinarith
  change (∑ i, H i) + s*(3^q.val - 3^p.val) ≤ ∑ i, G i
  omega

structure Rule where
  p : ℕ
  q : ℕ
  weak : ℕ
  strong : ℕ

def checkRules (m : ℕ) (R : List Rule) : Bool :=
  R.all fun r => decide (r.p < r.q) && decide (r.q < m) &&
    (book m).all fun y =>
      (!(r.weak.testBit (pos (ix y))) || decide (slot y r.p + 1 ≤ slot y r.q)) &&
      (!(r.strong.testBit (pos (ix y))) || decide (slot y r.p + 2 ≤ slot y r.q))

def Rules (m : ℕ) (R : List Rule) : Prop :=
  ∀ r ∈ R, r.p < r.q ∧ r.q < m ∧ ∀ y ∈ book m,
    (r.weak.testBit (pos (ix y)) = true → slot y r.p + 1 ≤ slot y r.q) ∧
    (r.strong.testBit (pos (ix y)) = true → slot y r.p + 2 ≤ slot y r.q)

lemma rules_ok {R : List Rule} (h : checkRules m R = true) : Rules m R := by
  simp only [checkRules, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  intro r hr
  obtain ⟨⟨hp,hq⟩,ha⟩ := h r hr
  refine ⟨hp,hq,fun y hy => ?_⟩
  exact ⟨fun w => (ha y hy).1.resolve_left (by simp [w]),
    fun w => (ha y hy).2.resolve_left (by simp [w])⟩

def keep (R : List Rule) (x : ℕ) : List Rule :=
  R.filter fun r => slot x r.p == slot x r.q

def shift (r : Rule) (a : ℕ) : ℕ := a * (3^r.q - 3^r.p)
def obey (r : Rule) (x y : ℕ) : Prop :=
  ∀ a : ℕ, slot y r.p + a ≤ slot y r.q → x + shift r a ≤ y

def legal : List Rule → List ℕ → Prop
  | _, [] => True
  | R, x::xs => (∀ y ∈ xs, ∀ r ∈ R, obey r x y) ∧ legal (keep R x) xs

lemma path {n : ℕ} (x : Fin n → ℕ) (R : List Rule)
    (h : ∀ i k : Fin n, i < k → ∀ r ∈ R,
      (∀ a : Fin n, a < i → slot (x a) r.p = slot (x a) r.q) → obey r (x i) (x k)) :
    legal R (List.ofFn x) := by
  induction n generalizing R with
  | zero => simp [legal]
  | succ n ih =>
    rw [List.ofFn_succ, legal]
    constructor
    · intro y hy r hr
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
      exact h 0 j.succ (Fin.succ_pos _) r hr (fun a ha => False.elim (Fin.not_lt_zero a ha))
    · apply ih
      intro i k hik r hr he
      obtain ⟨hr,hd⟩ := List.mem_filter.mp hr
      apply h i.succ k.succ (Fin.succ_lt_succ_iff.mpr hik) r hr
      intro a ha
      cases a using Fin.cases with
      | zero => exact eq_of_beq hd
      | succ b => exact he b (Fin.succ_lt_succ_iff.mp ha)

lemma legal_codes {U : Plane m} (hu : SwapMin U) {R : List Rule} (hr : Rules m R) :
    legal R (codes U) := by
  apply path
  intro i k hik r h e a ha
  obtain ⟨hlt,hq,_⟩ := hr r h
  let p : Fin m := ⟨r.p,hlt.trans hq⟩
  let q : Fin m := ⟨r.q,hq⟩
  have eq (j : Nine.B) (hj : j < i) : U j p = U j q := by
    rw [← decode (U j) p, ← decode (U j) q, px, px, show p.val=r.p from rfl,
      show q.val=r.q from rfl, e j hj]
  have hmk : mark (U k p) + a ≤ mark (U k q) := by
    rw [← slot_index, ← slot_index (U k) q]
    exact ha
  exact (Nat.add_le_add_right (hu i k hik.le p q eq) _).trans
    (swap_delta (U k) p q hlt a hmk)

def restrict (w mask b : ℕ) : ℕ :=
  w ^^^ (w &&& mask &&& (2 ^ pos (ix b) - 1))

lemma restrict_ok {y w mask b : ℕ} (h : w.testBit (pos (ix y)) = true)
    (e : mask.testBit (pos (ix y)) = true → b ≤ y) :
    (restrict w mask b).testBit (pos (ix y)) = true := by
  simp only [restrict, Nat.testBit_xor, Nat.testBit_and, h, Nat.testBit_two_pow_sub_one]
  cases hm : mask.testBit (pos (ix y)) with
  | false => rfl
  | true =>
    have hh := e hm
    have hp : ¬pos (ix y) < pos (ix b) := by unfold pos ix; omega
    rw [decide_eq_false hp]
    rfl

def prune (x : ℕ) : List Rule → ℕ → ℕ
  | [], w => w
  | r::rs, w =>
    let v := restrict w r.weak (x + shift r 1)
    prune x rs (restrict v r.strong (x + shift r 2))

lemma prune_ok {x y w : ℕ} (R : List Rule) (hr : Rules m R) (hy : y ∈ book m)
    (h : w.testBit (pos (ix y)) = true) (e : ∀ r ∈ R, obey r x y) :
    (prune x R w).testBit (pos (ix y)) = true := by
  induction R generalizing w with
  | nil => exact h
  | cons r rs ih =>
    have a := e _ List.mem_cons_self
    have b := (hr _ List.mem_cons_self).2.2 y hy
    exact ih (fun s hs => hr s (List.mem_cons_of_mem _ hs))
      (restrict_ok (restrict_ok h (fun u => a 1 (b.1 u))) (fun u => a 2 (b.2 u)))
      (fun s hs => e s (List.mem_cons_of_mem _ hs))

end ElevenGeom.Seven.Fast
end

noncomputable section
namespace ElevenGeom.Seven.Fast
open ElevenGeom.Recovery
variable {C : Type} {m d : ℕ} {T : Sheet} {R : List Rule}

abbrev Runner := List ℕ → List ℕ → ℕ → Bool

def Covers (m d k : ℕ) (leaf : List ℕ → Bool) (run : Runner) : Prop :=
  ∀ (seen js xs : List ℕ) (w : ℕ),
    run seen js w = true → seen ⊆ book m → xs ⊆ book m →
    seen.length + k = 7 → xs.length = k → js ⊆ List.range (m-1) →
    (∀ x ∈ xs, w.testBit (pos (ix x)) = true) →
    xs.Pairwise (fun a b => edge m d a b = true) →
    growing js xs → leaf (xs.reverse ++ seen) = true

lemma covers_simple (hb : Base T m) (he : Edges T m d)
    (k : ℕ) (leaf : List ℕ → Bool) : Covers m d k leaf (descend T leaf k) := by
  intro seen js xs w h _ hs _ hk hj hw hp hg
  subst k
  exact descend_ok hb he _ _ _ _ _ h hs hj hw hp hg

def front (T : Sheet) (tail : Runner) : ℕ → List Rule → Runner
  | 0, _, seen, ties, w => tail seen ties w
  | k+1, R, seen, ties, w => each T (fun i =>
      let x := word T i
      front T tail k (keep R x) (x::seen) (tight ties x) (prune x R (w &&& adj T i)))
    T.count (allow T ties w)

lemma front_ok {k : ℕ} {leaf : List ℕ → Bool} {tail : Runner}
    (hb : Base T m) (he : Edges T m d) (hc : Covers m d k leaf tail)
    (p : ℕ) (R : List Rule) (seen js xs : List ℕ) (w : ℕ)
    (h : front T tail p R seen js w = true)
    (hr : Rules m R) (hl : legal R xs)
    (ha : seen ⊆ book m) (hs : xs ⊆ book m)
    (hn : seen.length + (p+k) = 7) (hx : xs.length = p+k)
    (hj : js ⊆ List.range (m-1)) (hw : ∀ x ∈ xs, w.testBit (pos (ix x)) = true)
    (hp : xs.Pairwise (fun a b => edge m d a b = true)) (hg : growing js xs) :
    leaf (xs.reverse ++ seen) = true := by
  induction p generalizing R seen js xs w with
  | zero => exact hc seen js xs w h ha hs (by omega) (by omega) hj hw hp hg
  | succ p ih =>
    cases xs with
    | nil => rw [List.length_nil] at hx; omega
    | cons x xs =>
      rw [growing] at hg
      rw [List.pairwise_cons] at hp
      rw [List.length_cons] at hx
      rw [legal] at hl
      rw [front] at h
      have hxb := hs List.mem_cons_self
      have e := each_ok _ _ (ix x) h
        (allow_ok hb hxb js hj hg.1 (hw _ List.mem_cons_self))
      simp only [(hb x hxb).2.1] at e
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      refine ih _ _ _ _ _ e (fun r hh => hr r (List.mem_filter.mp hh).1) hl.2
        (List.cons_subset.mpr ⟨hxb,ha⟩) (fun a h' => hs (List.mem_cons_of_mem _ h'))
        (by rw [List.length_cons]; omega) (by omega)
        (fun j hj' => hj (List.mem_filter.mp hj').1) ?_ hp.2 hg.2
      intro y hy
      have hy' := List.mem_cons_of_mem x hy
      refine prune_ok R hr (hs hy') ?_ (hl.1 y hy)
      rw [Nat.testBit_and, hw _ hy', Bool.true_and]
      exact he x hxb y (hs hy') (hp.1 y hy)

def search (T : Sheet) (R : List Rule) (m p : ℕ) (tail : Runner) : Bool :=
  front T tail p R [] (List.range (m-1)) T.init

lemma search_ok [Fintype C] {L p k : ℕ} {z : C → Nine.B → K}
    {ref : List ℕ} {lookup : List ℕ → Tag} {tail : Runner}
    (h : SevenFrame L z) (hm : Fintype.card C = m) (hpos : 0 < m)
    (hd : d ≤ 2 ∨ d+L ≤ 2*m)
    (hb : Base T m) (he : Edges T m d) (hr : Rules m R)
    (hc : Covers m d k (inspect m ref lookup) tail) (hpk : p+k=7)
    (hs : search T R m p tail = true) :
    Lists m ref z := by
  obtain ⟨f,r,hred,hmin⟩ := minimal_swaps z hm hpos
  have hi := in_book h f r
  have e := front_ok hb he hc p R [] (List.range (m-1)) _ _ hs hr (legal_codes hmin hr)
    (List.nil_subset _) hi (by simp [hpk]) (by rw [codes,List.length_ofFn,hpk])
    (List.Subset.refl _) (fun x hx => (hb x (hi hx)).2.2.1)
    (linked h hd f r hred) (ties _ hred)
  have hv := valid_leaf h f r
  simp only [List.append_nil,inspect, checksum_ok h, hv.1, hv.2, Bool.and_self, ite_true] at e
  exact conform_sound f r e

end ElevenGeom.Seven.Fast
end

namespace ElevenGeom.Seven
open ElevenGeom.Seven.Fast

def planes4 : Planes := ⟨
  0x222222222111111111222222222111111111000000000111111111000000000222222222000222111000222111000222111222111000222111000222111000111000222111000222111000222021021021021021021021021021210210210210210210210210210102102102102102102102102102201012120012120201120201012120201012201012120012120201012120201120201012201012120,
  0x111111111111111111111111111000000000111111111111111111111111111000000000000111111000111111000111111111000111111000111111000111111111000111111000111111000011011011011011011011011011101101101101101101101101101110110110110110110110110110101011110011110101110101011011110101110101011101011110110101011101011110011110101⟩

end ElevenGeom.Seven

namespace ElevenGeom.Seven
open ElevenGeom.Seven.Fast

def rules4 : List Rule := [
  ⟨0, 1, 0x100010100010100100100100010, 0x100000100000100000000⟩,
  ⟨0, 2, 0x101010000011100000110001000, 0x1000000010000000100000000⟩,
  ⟨0, 3, 0x101011110010100001000000000, 0x1010100000000000000000000⟩,
  ⟨1, 2, 0x11001000011001000011001000, 0x1000000001000000001000000⟩,
  ⟨1, 3, 0x11011011001001001000000000, 0x1001001000000000000000000⟩,
  ⟨2, 3, 0x111111000000111000000000, 0x111000000000000000000⟩]

set_option maxHeartbeats 8000000 in
lemma checkedRules4 : checkRules 4 rules4 = true := by decide +kernel

end ElevenGeom.Seven

namespace ElevenGeom.Seven
open ElevenGeom.Seven.Fast

def planes5 : Planes := ⟨
  0x222222222222222222222222222111111111111111111111111111222222222222222222222222222111111111111111111111111111000000000000000000000000000111111111111111111111111111000000000000000000000000000222222222222222222222222222000000000222222222111111111000000000222222222111111111000000000222222222111111111222222222111111111000000000222222222111111111000000000222222222111111111000000000111111111000000000222222222111111111000000000222222222111111111000000000222222222000222111000222111000222111000222111000222111000222111000222111000222111000222111222111000222111000222111000222111000222111000222111000222111000222111000222111000111000222111000222111000222111000222111000222111000222111000222111000222111000222021021021021021021021021021021021021021021021021021021021021021021021021021021021210210210210210210210210210210210210210210210210210210210210210210210210210210210102102102102102102102102102102102102102102102102102102102102102102102102102102102120201012201012120012120201201012120012120201120201012012120201120201012201012120012120201120201012201012120120201012201012120012120201201012120012120201120201012201012120012120201120201012012120201120201012201012120120201012201012120012120201,
  0x111111111111111111111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000111111111111111111111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000000000000111111111111111111000000000111111111111111111000000000111111111111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111111111111000000000111111111111111111000000000111111111111111111000000000000111111000111111000111111000111111000111111000111111000111111000111111000111111111000111111000111111000111111000111111000111111000111111000111111000111111000111111111000111111000111111000111111000111111000111111000111111000111111000111111000011011011011011011011011011011011011011011011011011011011011011011011011011011011101101101101101101101101101101101101101101101101101101101101101101101101101101101110110110110110110110110110110110110110110110110110110110110110110110110110110110110101011101011110011110101101011110011110101110101011011110101110101011101011110101011110011110101110101011011110101110101011101011110110101011101011110011110101011110101110101011101011110110101011101011110011110101101011110011110101110101011⟩

end ElevenGeom.Seven

namespace ElevenGeom.Seven
open ElevenGeom.Seven.Fast

def rules5 : List Rule := [
  ⟨0, 1, 0x100100010100010100010100100100010100010100100100100010010100100100100010100010100, 0x100000000000000100000100000000000100000100000100000000000100000100000000000000100⟩,
  ⟨0, 2, 0x110001000101010000011100000101010000011100000110001000011100000110001000101010000, 0x100000000001000000010000000001000000010000000100000000010000000100000000001000000⟩,
  ⟨0, 3, 0x110101011001010100000000000101011110010100001000000000011110101100001010000000000, 0x100001010000000000000000000001010100000000000000000000010100001000000000000000000⟩,
  ⟨0, 4, 0x110101011101011110011110101001010100010100001100001010000000000000000000000000000, 0x100001010001010100010100001000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 2, 0x11001000011001000011001000011001000011001000011001000011001000011001000011001000, 0x1000000001000000001000000001000000001000000001000000001000000001000000001000000⟩,
  ⟨1, 3, 0x11011011001001001000000000011011011001001001000000000011011011001001001000000000, 0x1001001000000000000000000001001001000000000000000000001001001000000000000000000⟩,
  ⟨1, 4, 0x11011011011011011011011011001001001001001001001001001000000000000000000000000000, 0x1001001001001001001001001000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 3, 0x111111000000111000000000000111111000000111000000000000111111000000111000000000, 0x111000000000000000000000000111000000000000000000000000111000000000000000000⟩,
  ⟨2, 4, 0x111111000111111000111111000000111000000111000000111000000000000000000000000000, 0x111000000111000000111000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 4, 0x111111111111111111000000000000000000111111111000000000000000000000000000, 0x111111111000000000000000000000000000000000000000000000000000000⟩]

set_option maxHeartbeats 8000000 in
lemma checkedRules5 : checkRules 5 rules5 = true := by decide +kernel

end ElevenGeom.Seven

namespace ElevenGeom.Seven
open ElevenGeom.Seven.Fast

def planes6 : Planes := ⟨
  0x222222222222222222222222222222222222222222222222222222222222222222222222222222222111111111111111111111111111111111111111111111111111111111111111111111111111111111222222222222222222222222222222222222222222222222222222222222222222222222222222222111111111111111111111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000000000000000000000000000000000000000000000000000000000111111111111111111111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000000000000000000000000000000000000000000000000000000000222222222222222222222222222222222222222222222222222222222222222222222222222222222000000000000000000000000000222222222222222222222222222111111111111111111111111111000000000000000000000000000222222222222222222222222222111111111111111111111111111000000000000000000000000000222222222222222222222222222111111111111111111111111111222222222222222222222222222111111111111111111111111111000000000000000000000000000222222222222222222222222222111111111111111111111111111000000000000000000000000000222222222222222222222222222111111111111111111111111111000000000000000000000000000111111111111111111111111111000000000000000000000000000222222222222222222222222222111111111111111111111111111000000000000000000000000000222222222222222222222222222111111111111111111111111111000000000000000000000000000222222222222222222222222222000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222111111111000000000222222222000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222111000222021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021021210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210210102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102012120201120201012201012120120201012201012120012120201201012120012120201120201012120201012201012120012120201201012120012120201120201012012120201120201012201012120201012120012120201120201012012120201120201012201012120120201012201012120012120201201012120012120201120201012012120201120201012201012120120201012201012120012120201012120201120201012201012120120201012201012120012120201201012120012120201120201012120201012201012120012120201201012120012120201120201012012120201120201012201012120120201012201012120012120201201012120012120201120201012012120201120201012201012120201012120012120201120201012012120201120201012201012120120201012201012120012120201012120201120201012201012120120201012201012120012120201201012120012120201120201012,
  0x111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000000000000000000000000000000000000000000000000000000000111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111111111111111111111111111111111111111111111111111111000000000000000000000000000111111111111111111111111111111111111111111111111111111000000000000000000000000000111111111111111111111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000111111111111111111111111111111111111111111111111111111000000000000000000000000000111111111111111111111111111111111111111111111111111111000000000000000000000000000111111111111111111111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000111111111111111111111111111111111111111111111111111111000000000000000000000000000111111111111111111111111111111111111111111111111111111000000000000000000000000000000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000111111111111111111000000000000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000111111000011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011011101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110110011110101110101011101011110110101011101011110011110101101011110011110101110101011110101011101011110011110101101011110011110101110101011011110101110101011101011110101011110011110101110101011011110101110101011101011110110101011101011110011110101110101011101011110011110101101011110011110101110101011011110101110101011101011110101011110011110101110101011011110101110101011101011110110101011101011110011110101011110101110101011101011110110101011101011110011110101101011110011110101110101011101011110011110101110101011011110101110101011101011110110101011101011110011110101011110101110101011101011110110101011101011110011110101101011110011110101110101011110101011101011110011110101101011110011110101110101011011110101110101011101011110⟩

end ElevenGeom.Seven

namespace ElevenGeom.Seven
open ElevenGeom.Seven.Fast

def rules6 : List Rule := [
  ⟨0, 1, 0x10100100100100010100010100100100010100010100010100100100010100010100100100100010100100010100010100010100100100010100010100100100100010010100100100100010100010100100010100010100100100100010010100100100100010100010100100100010100010100010100100, 0x100000100000000000000100100000000000000100000100000000000100000100000100000000100000000000000100000100000000000100000100000100000000000100000100000000000000100000000100000100000100000000000100000100000000000000100100000000000000100000100000⟩,
  ⟨0, 2, 0x11100000110001000101010000110001000101010000011100000101010000011100000110001000110001000101010000011100000101010000011100000110001000011100000110001000101010000101010000011100000110001000011100000110001000101010000110001000101010000011100000, 0x10000000100000000001000000100000000001000000010000000001000000010000000100000000100000000001000000010000000001000000010000000100000000010000000100000000001000000001000000010000000100000000010000000100000000001000000100000000001000000010000000⟩,
  ⟨0, 3, 0x11110101100001010000000000110101011001010100000000000101011110010100001000000000110101011001010100000000000101011110010100001000000000011110101100001010000000000101011110010100001000000000011110101100001010000000000110101011001010100000000000, 0x10100001000000000000000000100001010000000000000000000001010100000000000000000000100001010000000000000000000001010100000000000000000000010100001000000000000000000001010100000000000000000000010100001000000000000000000100001010000000000000000000⟩,
  ⟨0, 4, 0x11110101110101011101011110100001010001010100010100001000000000000000000000000000110101011101011110011110101001010100010100001100001010000000000000000000000000000101011110011110101110101011010100001100001010001010100000000000000000000000000000, 0x10100001100001010001010100000000000000000000000000000000000000000000000000000000100001010001010100010100001000000000000000000000000000000000000000000000000000000001010100010100001100001010000000000000000000000000000000000000000000000000000000⟩,
  ⟨0, 5, 0x11110101110101011101011110110101011101011110011110101101011110011110101110101011100001010001010100010100001001010100010100001100001010010100001100001010001010100000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x10100001100001010001010100100001010001010100010100001001010100010100001100001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 2, 0x11001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000011001000, 0x1000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000⟩,
  ⟨1, 3, 0x11011011001001001000000000011011011001001001000000000011011011001001001000000000011011011001001001000000000011011011001001001000000000011011011001001001000000000011011011001001001000000000011011011001001001000000000011011011001001001000000000, 0x1001001000000000000000000001001001000000000000000000001001001000000000000000000001001001000000000000000000001001001000000000000000000001001001000000000000000000001001001000000000000000000001001001000000000000000000001001001000000000000000000⟩,
  ⟨1, 4, 0x11011011011011011011011011001001001001001001001001001000000000000000000000000000011011011011011011011011011001001001001001001001001001000000000000000000000000000011011011011011011011011011001001001001001001001001001000000000000000000000000000, 0x1001001001001001001001001000000000000000000000000000000000000000000000000000000001001001001001001001001001000000000000000000000000000000000000000000000000000000001001001001001001001001001000000000000000000000000000000000000000000000000000000⟩,
  ⟨1, 5, 0x11011011011011011011011011011011011011011011011011011011011011011011011011011011001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 3, 0x111111000000111000000000000111111000000111000000000000111111000000111000000000000111111000000111000000000000111111000000111000000000000111111000000111000000000000111111000000111000000000000111111000000111000000000000111111000000111000000000, 0x111000000000000000000000000111000000000000000000000000111000000000000000000000000111000000000000000000000000111000000000000000000000000111000000000000000000000000111000000000000000000000000111000000000000000000000000111000000000000000000⟩,
  ⟨2, 4, 0x111111000111111000111111000000111000000111000000111000000000000000000000000000000111111000111111000111111000000111000000111000000111000000000000000000000000000000111111000111111000111111000000111000000111000000111000000000000000000000000000, 0x111000000111000000111000000000000000000000000000000000000000000000000000000000000111000000111000000111000000000000000000000000000000000000000000000000000000000000111000000111000000111000000000000000000000000000000000000000000000000000000⟩,
  ⟨2, 5, 0x111111000111111000111111000111111000111111000111111000111111000111111000111111000000111000000111000000111000000111000000111000000111000000111000000111000000111000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x111000000111000000111000000111000000111000000111000000111000000111000000111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 4, 0x111111111111111111000000000000000000111111111000000000000000000000000000000000000111111111111111111000000000000000000111111111000000000000000000000000000000000000111111111111111111000000000000000000111111111000000000000000000000000000, 0x111111111000000000000000000000000000000000000000000000000000000000000000000000000111111111000000000000000000000000000000000000000000000000000000000000000000000000111111111000000000000000000000000000000000000000000000000000000⟩,
  ⟨3, 5, 0x111111111111111111000000000111111111111111111000000000111111111111111111000000000000000000111111111000000000000000000111111111000000000000000000111111111000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x111111111000000000000000000111111111000000000000000000111111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
  ⟨4, 5, 0x111111111111111111111111111111111111111111111111111111000000000000000000000000000000000000000000000000000000111111111111111111111111111000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x111111111111111111111111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩]

set_option maxHeartbeats 8000000 in
lemma checkedRules6 : checkRules 6 rules6 = true := by decide +kernel

end ElevenGeom.Seven
