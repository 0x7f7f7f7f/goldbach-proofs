import Mathlib

namespace E7SliceSub
noncomputable section

abbrev V := Fin 7 → ℤ
abbrev I := Fin 126
abbrev J := Fin 7 ⊕ I

def B (x y : V) : ℤ := (∑ i, x i * y i) -
  (x 0 * (y 1 + y 2 + y 4) + x 2 * y 3 + x 4 * y 5 + x 5 * y 6)
def ht (x : V) : ℤ := ∑ i, x i
def e (i j : Fin 7) : ℤ := if i = j then 1 else 0
def marked (i : Fin 7) := i = 1 ∨ i = 4 ∨ i = 6
instance (i : Fin 7) : Decidable (marked i) := by unfold marked; infer_instance

def norm (x : V) : ℤ :=
  x 0*x 0+x 1*x 1+x 2*x 2+x 3*x 3+x 4*x 4+x 5*x 5+x 6*x 6 -
  (x 0*(x 1+x 2+x 4)+x 2*x 3+x 4*x 5+x 5*x 6)
def weight (x : V) : ℤ := x 0+x 1+x 2+x 3+x 4+x 5+x 6
def code (x : V) : ℤ :=
  x 0*1000000+x 1*100000+x 2*10000+x 3*1000+x 4*100+x 5*10+x 6

lemma norm_eq (x : V) : norm x = B x x := by
  simp [norm, B, Fin.sum_univ_succ]
  ring
lemma weight_eq (x : V) : weight x = ht x := by
  simp [weight, ht, Fin.sum_univ_succ]
  ring
lemma ht_plus (u v : V) : ht (u + v) = ht u + ht v := by
  simp [ht, Finset.sum_add_distrib]
lemma ht_minus (u : V) : ht (-u) = -ht u := by simp [ht]
lemma ht_e (i : Fin 7) : ht (e i) = 1 := by simp [ht, e]
lemma norm_e (i : Fin 7) : norm (e i) = 1 := by fin_cases i <;> decide
lemma norm_neg (x : V) : norm (-x) = norm x := by simp [norm]; ring

-- A strictly ordered list witnesses exhaustion by cardinality.
set_option maxHeartbeats 1800000 in
def book : List V := [
  ![-4,-2,-3,-2,-3,-2,-1],
  ![-4,-2,-3,-1,-3,-2,-1],
  ![-4,-2,-2,-1,-3,-2,-1],
  ![-3,-2,-2,-1,-3,-2,-1],
  ![-3,-2,-2,-1,-2,-2,-1],
  ![-3,-2,-2,-1,-2,-1,-1],
  ![-3,-2,-2,-1,-2,-1,0],
  ![-3,-1,-2,-1,-3,-2,-1],
  ![-3,-1,-2,-1,-2,-2,-1],
  ![-3,-1,-2,-1,-2,-1,-1],
  ![-3,-1,-2,-1,-2,-1,0],
  ![-2,-1,-2,-1,-2,-2,-1],
  ![-2,-1,-2,-1,-2,-1,-1],
  ![-2,-1,-2,-1,-2,-1,0],
  ![-2,-1,-2,-1,-1,-1,-1],
  ![-2,-1,-2,-1,-1,-1,0],
  ![-2,-1,-2,-1,-1,0,0],
  ![-2,-1,-1,-1,-2,-2,-1],
  ![-2,-1,-1,-1,-2,-1,-1],
  ![-2,-1,-1,-1,-2,-1,0],
  ![-2,-1,-1,-1,-1,-1,-1],
  ![-2,-1,-1,-1,-1,-1,0],
  ![-2,-1,-1,-1,-1,0,0],
  ![-2,-1,-1,0,-2,-2,-1],
  ![-2,-1,-1,0,-2,-1,-1],
  ![-2,-1,-1,0,-2,-1,0],
  ![-2,-1,-1,0,-1,-1,-1],
  ![-2,-1,-1,0,-1,-1,0],
  ![-2,-1,-1,0,-1,0,0],
  ![-1,-1,-1,-1,-1,-1,-1],
  ![-1,-1,-1,-1,-1,-1,0],
  ![-1,-1,-1,-1,-1,0,0],
  ![-1,-1,-1,-1,0,0,0],
  ![-1,-1,-1,0,-1,-1,-1],
  ![-1,-1,-1,0,-1,-1,0],
  ![-1,-1,-1,0,-1,0,0],
  ![-1,-1,-1,0,0,0,0],
  ![-1,-1,0,0,-1,-1,-1],
  ![-1,-1,0,0,-1,-1,0],
  ![-1,-1,0,0,-1,0,0],
  ![-1,-1,0,0,0,0,0],
  ![-1,0,-1,-1,-1,-1,-1],
  ![-1,0,-1,-1,-1,-1,0],
  ![-1,0,-1,-1,-1,0,0],
  ![-1,0,-1,-1,0,0,0],
  ![-1,0,-1,0,-1,-1,-1],
  ![-1,0,-1,0,-1,-1,0],
  ![-1,0,-1,0,-1,0,0],
  ![-1,0,-1,0,0,0,0],
  ![-1,0,0,0,-1,-1,-1],
  ![-1,0,0,0,-1,-1,0],
  ![-1,0,0,0,-1,0,0],
  ![-1,0,0,0,0,0,0],
  ![0,-1,0,0,0,0,0],
  ![0,0,-1,-1,0,0,0],
  ![0,0,-1,0,0,0,0],
  ![0,0,0,-1,0,0,0],
  ![0,0,0,0,-1,-1,-1],
  ![0,0,0,0,-1,-1,0],
  ![0,0,0,0,-1,0,0],
  ![0,0,0,0,0,-1,-1],
  ![0,0,0,0,0,-1,0],
  ![0,0,0,0,0,0,-1],
  ![0,0,0,0,0,0,1],
  ![0,0,0,0,0,1,0],
  ![0,0,0,0,0,1,1],
  ![0,0,0,0,1,0,0],
  ![0,0,0,0,1,1,0],
  ![0,0,0,0,1,1,1],
  ![0,0,0,1,0,0,0],
  ![0,0,1,0,0,0,0],
  ![0,0,1,1,0,0,0],
  ![0,1,0,0,0,0,0],
  ![1,0,0,0,0,0,0],
  ![1,0,0,0,1,0,0],
  ![1,0,0,0,1,1,0],
  ![1,0,0,0,1,1,1],
  ![1,0,1,0,0,0,0],
  ![1,0,1,0,1,0,0],
  ![1,0,1,0,1,1,0],
  ![1,0,1,0,1,1,1],
  ![1,0,1,1,0,0,0],
  ![1,0,1,1,1,0,0],
  ![1,0,1,1,1,1,0],
  ![1,0,1,1,1,1,1],
  ![1,1,0,0,0,0,0],
  ![1,1,0,0,1,0,0],
  ![1,1,0,0,1,1,0],
  ![1,1,0,0,1,1,1],
  ![1,1,1,0,0,0,0],
  ![1,1,1,0,1,0,0],
  ![1,1,1,0,1,1,0],
  ![1,1,1,0,1,1,1],
  ![1,1,1,1,0,0,0],
  ![1,1,1,1,1,0,0],
  ![1,1,1,1,1,1,0],
  ![1,1,1,1,1,1,1],
  ![2,1,1,0,1,0,0],
  ![2,1,1,0,1,1,0],
  ![2,1,1,0,1,1,1],
  ![2,1,1,0,2,1,0],
  ![2,1,1,0,2,1,1],
  ![2,1,1,0,2,2,1],
  ![2,1,1,1,1,0,0],
  ![2,1,1,1,1,1,0],
  ![2,1,1,1,1,1,1],
  ![2,1,1,1,2,1,0],
  ![2,1,1,1,2,1,1],
  ![2,1,1,1,2,2,1],
  ![2,1,2,1,1,0,0],
  ![2,1,2,1,1,1,0],
  ![2,1,2,1,1,1,1],
  ![2,1,2,1,2,1,0],
  ![2,1,2,1,2,1,1],
  ![2,1,2,1,2,2,1],
  ![3,1,2,1,2,1,0],
  ![3,1,2,1,2,1,1],
  ![3,1,2,1,2,2,1],
  ![3,1,2,1,3,2,1],
  ![3,2,2,1,2,1,0],
  ![3,2,2,1,2,1,1],
  ![3,2,2,1,2,2,1],
  ![3,2,2,1,3,2,1],
  ![4,2,2,1,3,2,1],
  ![4,2,3,1,3,2,1],
  ![4,2,3,2,3,2,1]]

def radical : List V := [
  ![0,0,0,0,0,0,1],
  ![0,0,0,0,0,1,1],
  ![0,0,0,0,1,1,1],
  ![1,0,0,0,1,1,1],
  ![1,0,1,0,1,1,1],
  ![1,1,0,0,1,1,1],
  ![1,0,1,1,1,1,1],
  ![1,1,1,0,1,1,1],
  ![1,1,1,1,1,1,1],
  ![2,1,1,0,1,1,1],
  ![2,1,1,0,2,1,1],
  ![2,1,1,1,1,1,1],
  ![2,1,1,0,2,2,1],
  ![2,1,1,1,2,1,1],
  ![2,1,2,1,1,1,1],
  ![2,1,1,1,2,2,1],
  ![2,1,2,1,2,1,1],
  ![2,1,2,1,2,2,1],
  ![3,1,2,1,2,1,1],
  ![3,1,2,1,2,2,1],
  ![3,2,2,1,2,1,1],
  ![3,1,2,1,3,2,1],
  ![3,2,2,1,2,2,1],
  ![3,2,2,1,3,2,1],
  ![4,2,2,1,3,2,1],
  ![4,2,3,1,3,2,1],
  ![4,2,3,2,3,2,1]]

def countTwo (x : V) : ℕ :=
  ∑ i : Fin 7, if norm (x + -e i) = 1 then 1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
lemma listed : ∀ x ∈ book, norm x = 1 ∧ weight x ≠ 0 ∧
    (weight x = 1 → ∃ i : Fin 7, x = e i) ∧
    (weight x = 2 → countTwo x = 2) ∧
    (0 < x 6 → x ∈ radical) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma distinctBook : book.Nodup := by
  have h : (book.map code).IsChain (· < ·) := by decide +kernel
  exact List.Nodup.of_map code (List.isChain_iff_pairwise.mp h).nodup

structure Roots (a : I → V) : Prop where
  inj : Function.Injective a
  range_iff : ∀ x, x ∈ Set.range a ↔ B x x = 1

variable {a : I → V}
lemma Roots.root (d : Roots a) (i : I) : norm (a i) = 1 :=
  (norm_eq _).trans ((d.range_iff _).mp ⟨i, rfl⟩)

set_option maxRecDepth 4096 in
lemma Roots.mem (d : Roots a) (x : V) (hx : norm x = 1) : x ∈ book := by
  have sub : book.toFinset ⊆ Finset.univ.image a := by
    intro u hu
    have h := (listed u (List.mem_toFinset.mp hu)).1
    obtain ⟨i, rfl⟩ := (d.range_iff u).mpr ((norm_eq u).symm.trans h)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [List.toFinset_card_of_nodup distinctBook, Finset.card_image_of_injective _ d.inj]
    rw [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by decide +kernel))
  rw [← List.mem_toFinset, eq]
  obtain ⟨i, rfl⟩ := (d.range_iff x).mpr ((norm_eq x).symm.trans hx)
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

lemma Roots.simple (d : Roots a) {x : V} (hn : norm x = 1) (h : ht x = 1) :
    ∃ i, x = e i :=
  (listed x (d.mem x hn)).2.2.1 ((weight_eq x).trans h)

lemma Roots.pos (d : Roots a) (i : I) (hp : ∀ j, 0 ≤ a i j) : 1 ≤ ht (a i) := by
  have h := (listed _ (d.mem _ (d.root i))).2.1
  rw [weight_eq] at h
  have : 0 ≤ ht (a i) := Finset.sum_nonneg fun j _ => hp j
  omega

variable {F : Type} [Field F]
abbrev Row (F : Type) := J → F
def H (r : Row F) (i : Fin 7) := r (.inl i)
def atR (a : I → V) (r : Row F) (x : V) : F :=
  ∑ i, if a i = x then r (.inr i) else 0

lemma Roots.eval (d : Roots a) (r : Row F) (i : I) :
    atR a r (a i) = r (.inr i) := by simp [atR, d.inj.eq_iff]

lemma Roots.off (d : Roots a) (r : Row F) (x : V) (hx : norm x ≠ 1) :
    atR a r x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hn : a i ≠ x := by intro h; exact hx ((congrArg norm h).symm.trans (d.root i))
  simp [hn]

def mat (a : I → V) (p : I × F) : Matrix J J F :=
  let u := a p.1
  let s := p.2
  (1 : Matrix J J F) + Matrix.of (fun i j : J =>
    match i, j with
    | Sum.inl _, Sum.inl _ => (0 : F)
    | Sum.inl q, Sum.inr v =>
        if a v = -u then s * ((B u (e q) + B (e q) u : ℤ) : F) else 0
    | Sum.inr w, Sum.inl q => if a w = u then s * (u q : F) else 0
    | Sum.inr w, Sum.inr v =>
        if a v = -u ∧ a w = u then s ^ 2 else
        if a w = u + a v then s else 0)

def step (a : I → V) (r : Row F) (p : I × F) := Matrix.vecMul r (mat a p)
def pair (h : Fin 7 → F) (x : V) : F :=
  ∑ i, h i * ((B x (e i) + B (e i) x : ℤ) : F)

lemma Roots.stepH (d : Roots a) (r : Row F) (p : I × F) (q : Fin 7) :
    H (step a r p) q = H r q + atR a r (a p.1) * (p.2 * (a p.1 q : F)) := by
  rw [d.eval]
  unfold H step mat
  dsimp only
  rw [Matrix.vecMul_add, Matrix.vecMul_one]
  simp [Matrix.vecMul,
    dotProduct, Fintype.sum_sum_type, d.inj.eq_iff, mul_ite]

lemma Roots.stepR (d : Roots a) (r : Row F) (p : I × F) (x : V) (hx : norm x = 1) :
    atR a (step a r p) x = atR a r x +
      if x = -a p.1 then pair (H r) (a p.1) * p.2 + atR a r (a p.1) * p.2 ^ 2
      else atR a r (a p.1 + x) * p.2 := by
  obtain ⟨i, rfl⟩ := (d.range_iff x).mpr ((norm_eq x).symm.trans hx)
  rw [d.eval, d.eval, d.eval]
  unfold step mat
  dsimp only
  rw [Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply]
  congr 1
  unfold Matrix.vecMul dotProduct
  rw [Fintype.sum_sum_type]
  split_ifs with h
  · have hn (j : I) : a j ≠ 0 := by
      intro hz
      have hh := d.root j
      rw [hz] at hh
      exact absurd hh (by decide)
    simp [h, hn, d.inj.eq_iff, pair, H, Finset.mul_sum, mul_assoc, mul_comm]
  · simp [h, atR, mul_ite, ite_mul, Finset.sum_mul]


-- The positive coordinates stay fixed. The negative simple coordinates
-- sum to the quadratic form of the Cartan coordinates.
def High (a : I → V) (r : Row F) : Prop :=
  ∀ x, 1 ≤ ht x → atR a r x = if norm x = 1 ∧ ht x = 1 then 1 else 0

def energy (h : Fin 7 → F) : F := (∑ i, h i * h i) -
  (h 0 * (h 1 + h 2 + h 4) + h 2 * h 3 + h 4 * h 5 + h 5 * h 6)

def balanced (a : I → V) (r : Row F) : Prop :=
  ∑ i, atR a r (-e i) = energy (H r)

lemma Roots.highStep (d : Roots a) (r : Row F) (p : I × F)
    (hp : 1 ≤ ht (a p.1)) (hr : High a r) : High a (step a r p) := by
  intro x h
  by_cases hx : norm x = 1
  · have hne : x ≠ -a p.1 := by
      intro he
      rw [he, ht_minus] at h
      omega
    have hg : 1 < ht (a p.1 + x) := by rw [ht_plus]; omega
    rw [d.stepR r p x hx, ite_eq_right hne, hr x h, hr _ hg.le, ite_eq_right (by omega : ¬
      (norm (a p.1 + x) = 1 ∧ ht (a p.1 + x) = 1))]
    simp
  · rw [d.off _ _ hx, ite_eq_right (fun h => hx h.1)]

set_option maxHeartbeats 1200000 in
lemma energy_move (h : Fin 7 → F) (s : F) (j : Fin 7) :
    energy (fun i => h i + s * (e j i : F)) = energy h + (pair h (e j) * s + s ^ 2) := by
  fin_cases j <;> simp [energy, pair, B, e, Fin.sum_univ_succ] <;> ring

lemma Roots.balanceSimple (d : Roots a) (r : Row F) (p : I × F)
    (hr : High a r) (hb : balanced a r) (j : Fin 7) (hj : a p.1 = e j) :
    balanced a (step a r p) := by
  have ha : atR a r (a p.1) = 1 := by rw [hj, hr _ (ht_e j).ge]; simp [norm_e, ht_e]
  have hH : H (step a r p) = fun i => H r i + p.2 * (e j i : F) := by
    ext i
    rw [d.stepH, ha, one_mul, hj]
  have hn (i : Fin 7) : norm (e j + -e i) ≠ 1 := by
    intro hh
    have h := (listed _ (d.mem _ hh)).2.1
    rw [weight_eq, ht_plus, ht_minus, ht_e, ht_e] at h
    omega
  have he (i : Fin 7) : e i = e j ↔ i = j := by
    refine ⟨fun h => ?_, by rintro rfl; rfl⟩
    by_contra hne
    have := congrFun h j
    simp [e, hne] at this
  unfold balanced at *
  rw [hH, energy_move, ← hb]
  simp_rw [fun i => d.stepR r p (-e i) (by rw [norm_neg, norm_e]), ha, hj,
    neg_inj, he, fun i => d.off r _ (hn i)]
  simp [Finset.sum_add_distrib]

variable [CharP F 2]

lemma Roots.balanceStep (d : Roots a) (r : Row F) (p : I × F) (hp : 1 ≤ ht (a p.1))
    (hr : High a r) (hb : balanced a r) : balanced a (step a r p) := by
  by_cases hu : ht (a p.1) = 1
  · obtain ⟨j, hj⟩ := d.simple (d.root _) hu
    exact d.balanceSimple r p hr hb j hj
  have ha : atR a r (a p.1) = 0 := by rw [hr _ hp]; simp [hu]
  have hH : H (step a r p) = H r := by ext i; simp [d.stepH, ha]
  have hR (i : Fin 7) : atR a (step a r p) (-e i) = atR a r (-e i) +
      ((if norm (a p.1 + -e i) = 1 then 1 else 0 : ℕ) : F) *
        (if ht (a p.1) = 2 then p.2 else 0) := by
    have hn : -e i ≠ -a p.1 := fun h => hu ((congrArg ht (neg_inj.mp h)).symm.trans (ht_e i))
    have hv : ht (a p.1 + -e i) = ht (a p.1) - 1 := by
      rw [ht_plus, ht_minus, ht_e, sub_eq_add_neg]
    rw [d.stepR _ _ _ (by rw [norm_neg, norm_e]), ite_eq_right hn, hr (a p.1 + -e i) (by omega), hv]
    have he : ht (a p.1) - 1 = 1 ↔ ht (a p.1) = 2 := by omega
    simp only [he]
    by_cases h : norm (a p.1 + -e i) = 1 <;> simp [h, ite_mul]
  unfold balanced at *
  simp_rw [hR]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum, hH, hb]
  change energy _ + (countTwo (a p.1) : F) * _ = _
  split
  · rename_i h
    have hc := (listed _ (d.mem _ (d.root p.1))).2.2.2.1 ((weight_eq _).trans h)
    simp [hc, CharTwo.two_eq_zero]
  · simp

def run (a : I → V) (r : Row F) (l : List (I × F)) := l.foldl (step a) r

omit [CharP F 2] in
lemma run_eq (a : I → V) (r : Row F) (l : List (I × F)) :
    run a r l = Matrix.vecMul r (l.map (mat a)).prod := by
  induction l generalizing r with
  | nil => simp [run]
  | cons p l ih =>
    change run a (step a r p) l = _
    rw [ih]
    simp [step, Matrix.vecMul_vecMul]

def xi (a : I → V) : Row F
  | .inl _ => 0
  | .inr i => if ht (a i) = 1 then 1 else 0

def Low (a : I → V) (r : Row F) : Prop := ∀ x, x 6 < 0 → atR a r x = 0

omit [CharP F 2] in
lemma Roots.initial (d : Roots a) :
    High a (xi a : Row F) ∧ balanced a (xi a : Row F) ∧ Low a (xi a : Row F) := by
  have h (x : V) : atR a (xi a : Row F) x = if norm x = 1 ∧ ht x = 1 then 1 else 0 := by
    by_cases hn : norm x = 1
    · obtain ⟨i, rfl⟩ := (d.range_iff x).mpr ((norm_eq x).symm.trans hn)
      rw [d.eval]
      simp [xi, hn]
    · simp [d.off _ _ hn, hn]
  refine ⟨fun x _ => h x, ?_, ?_⟩
  · simp [balanced, h, ht_minus, ht_e, energy, H, xi]
  · intro x hx
    rw [h]
    split
    · rename_i hc
      obtain ⟨i, rfl⟩ := d.simple hc.1 hc.2
      simp [e] at hx
      split at hx <;> omega
    · rfl

lemma Roots.parabolic (d : Roots a) (l : List (I × F)) (r : Row F)
    (hr : High a r) (hb : balanced a r) (hl : Low a r) (h6 : H r 6 = 0)
    (hp : ∀ p ∈ l, (∀ j, 0 ≤ a p.1 j) ∧ a p.1 6 = 0) :
    High a (run a r l) ∧ balanced a (run a r l) ∧ Low a (run a r l) ∧ H (run a r l) 6 = 0 := by
  induction l generalizing r with
  | nil => exact ⟨hr,hb,hl,h6⟩
  | cons p l ih =>
    obtain ⟨⟨htp, hu⟩,hs⟩ := List.forall_mem_cons.mp hp
    have hh := d.pos p.1 htp
    refine ih _ (d.highStep _ _ hh hr) (d.balanceStep _ _ hh hr hb) ?_ ?_ hs
    · intro x hx
      by_cases hn : norm x = 1
      · have hne : x ≠ -a p.1 := by intro he; simp [he, hu] at hx
        rw [d.stepR _ _ _ hn, ite_eq_right hne, hl _ hx, hl (a p.1 + x) (by simpa [hu])]
        simp
      · exact d.off _ _ hn
    · simp [d.stepH, hu, h6]

structure Coeff (F : Type) where
  b : F
  c2 : F
  c6 : F
  c10 : F
  c18 : F

def kind (x : V) : ℕ :=
  if weight x = 1 then 1 else
  if ∃ q, marked q ∧ x = -(e q) then 2 else
  if x = ![-2,-1,-1,0,-1,0,0] then 6 else
  if x = ![-2,-1,-1,0,-2,-2,-1] then 10 else
  if x = ![-4,-2,-3,-2,-3,-2,-1] then 18 else 0

def value (c : Coeff F) : ℕ → F
  | 1 => 1
  | 2 => c.c2
  | 6 => c.c6
  | 10 => c.c10
  | 18 => c.c18
  | _ => 0

def target (a : I → V) (c : Coeff F) : Row F
  | .inl i => if marked i then c.b else 0
  | .inr i => value c (kind (a i))

omit [CharP F 2] in
lemma Roots.see (d : Roots a) (c : Coeff F) (x : V) (hx : norm x = 1) :
    atR a (target a c) x = value c (kind x) := by
  obtain ⟨i, rfl⟩ := (d.range_iff x).mpr ((norm_eq x).symm.trans hx)
  rw [d.eval]
  rfl

lemma Roots.firstEq (d : Roots a) (c : Coeff F) (hb : balanced a (target a c)) :
    c.c2 = c.b ^ 2 := by
  unfold balanced at hb
  simp_rw [fun i => d.see c (-e i) (by rw [norm_neg, norm_e])] at hb
  have hs (i : Fin 7) : kind (-e i) = if marked i then 2 else 0 := by fin_cases i <;> decide
  simp [hs, energy, H, target, marked, Fin.sum_univ_succ, value, CharTwo.add_self_eq_zero] at hb
  simpa only [pow_two] using hb

def Rad (a : I → V) (l : List (I × F)) : Prop := ∀ p ∈ l, 0 < a p.1 6

lemma Roots.radInfo (d : Roots a) (x : V) (hn : norm x = 1) (hp : 0 < x 6) :
    x ∈ radical ∧ x 6 = 1 ∧ 1 ≤ ht x ∧ (x 5 = 0 ∨ x 5 = 1 ∨ x 5 = 2) := by
  have hr := (listed _ (d.mem _ hn)).2.2.2.2 hp
  have h : ∀ u ∈ radical, u 6 = 1 ∧ 1 ≤ weight u ∧
      (u 5 = 0 ∨ u 5 = 1 ∨ u 5 = 2) := by decide +kernel
  rw [← weight_eq]
  exact ⟨hr, h x hr⟩

omit [CharP F 2] in
lemma Roots.top (d : Roots a) {r : Row F} (hr : High a r) (x : V) (hp : 0 < x 6) :
    atR a r x = if x = e 6 then 1 else 0 := by
  by_cases hn : norm x = 1
  · rw [hr _ (d.radInfo x hn hp).2.2.1]
    have iff : ht x = 1 ↔ x = e 6 := by
      refine ⟨fun h => ?_, fun h => h.symm ▸ ht_e 6⟩
      obtain ⟨i, rfl⟩ := d.simple hn h
      by_cases hi : i = 6
      · rw [hi]
      · simp [e, hi] at hp
    simp [iff, hn]
  · have ne : x ≠ e 6 := fun h => hn (h.symm ▸ norm_e 6)
    simp [d.off _ _ hn, ne]

omit [CharP F 2] in
lemma Roots.radStep (d : Roots a) {r : Row F} (hr : High a r) (p : I × F)
    (hp : 0 < a p.1 6) : High a (step a r p) :=
  d.highStep _ _ (d.radInfo _ (d.root _) hp).2.2.1 hr

lemma Roots.finishBalance (d : Roots a) (l : List (I × F)) (r : Row F)
    (hr : High a r) (hb : balanced a r) (hl : Rad a l) : balanced a (run a r l) := by
  induction l generalizing r with
  | nil => exact hb
  | cons p l ih =>
    obtain ⟨hp, hs⟩ := List.forall_mem_cons.mp hl
    exact ih _ (d.radStep hr p hp)
      (d.balanceStep _ _ (d.radInfo _ (d.root _) hp).2.2.1 hr hb) hs

def bump (w : V → F) (t : V) (s : F) (x : V) := w x + if x = t then s else 0

def params (a : I → V) : List (I × F) → V → F
  | [] => fun _ => 0
  | p :: l => bump (params a l) (a p.1) p.2

lemma recover {x y z : F} (h : x = y + z) : y = x + z := by
  rw [h, add_assoc, CharTwo.add_self_eq_zero]
  simp

lemma Roots.pullH (d : Roots a) (c : Coeff F) (l : List (I × F)) (r : Row F)
    (hr : High a r) (hl : Rad a l) (he : run a r l = target a c) (i : Fin 7) :
    H r i = (if marked i then c.b else 0) + params a l (e 6) * (e 6 i : F) := by
  induction l generalizing r with
  | nil =>
    change r = _ at he
    simp [he, H, target, params]
  | cons p l ih =>
    obtain ⟨hp, hs⟩ := List.forall_mem_cons.mp hl
    have hh := ih _ (d.radStep hr p hp) hs he
    rw [d.stepH, d.top hr _ hp] at hh
    rw [recover hh.symm, params, bump]
    by_cases h : a p.1 = e 6
    · simp [h, add_mul, add_assoc]
    · simp [h, Ne.symm h]

lemma Roots.pullZ (d : Roots a) (c : Coeff F) (l : List (I × F)) (r : Row F)
    (hr : High a r) (hl : Rad a l) (he : run a r l = target a c)
    (x : V) (hn : norm x = 1) (hz : x 6 = 0) :
    atR a r x = value c (kind x) + params a l (e 6 - x) := by
  induction l generalizing r with
  | nil =>
    change r = _ at he
    simp [he, d.see c x hn, params]
  | cons p l ih =>
    obtain ⟨hp, hs⟩ := List.forall_mem_cons.mp hl
    have hh := ih _ (d.radStep hr p hp) hs he
    have hne : x ≠ -a p.1 := by
      intro h
      rw [h, Pi.neg_apply] at hz
      omega
    rw [d.stepR _ _ _ hn, ite_eq_right hne, d.top hr (a p.1 + x) (by simpa [hz] using hp)] at hh
    rw [recover hh.symm, params, bump]
    have h : e 6 - x = a p.1 ↔ a p.1 + x = e 6 := sub_eq_iff_eq_add.trans eq_comm
    simp [h, ite_mul, add_assoc]

set_option maxHeartbeats 800000 in
lemma pairing (c : Coeff F) (w : F) (u : V) :
    pair (fun i => (if marked i then c.b else 0) + w * (e 6 i : F)) u =
      w * (u 5 : F) := by
  simp [pair, B, e, marked, Fin.sum_univ_succ, CharTwo.sub_eq_add]
  ring_nf
  simp [CharTwo.two_eq_zero]

-- Linear monomials carry the index of their slice coefficient.
def keys (t : V) : List (V × ℕ) → List ℕ
  | [] => []
  | (u,k)::l => if u = t then k :: keys t l else keys t l

def mates (t : V) : List (V × V) → List V
  | [] => []
  | (x,y)::l =>
    if x = t then y :: mates t l else if y = t then x :: mates t l else mates t l

def lin (c : Coeff F) (w : V → F) : List (V × ℕ) → F
  | [] => 0
  | (x,k)::l => w x * value c k + lin c w l

def quad (w : V → F) : List (V × V) → F
  | [] => 0
  | (x,y)::l => w x * w y + quad w l

omit [CharP F 2] in
lemma bumpLin (c : Coeff F) (w : V → F) (t : V) (s : F) (l : List (V × ℕ)) :
    lin c (bump w t s) l = lin c w l + ((keys t l).map (value c)).sum * s := by
  induction l with
  | nil => simp [lin, keys]
  | cons p l ih =>
    obtain ⟨x,k⟩ := p
    rw [lin, lin, ih]
    by_cases h : x = t <;> simp [bump, keys, h] <;> ring

omit [CharP F 2] in
lemma bumpQuad (w : V → F) (t : V) (s : F) (l : List (V × V))
    (h : ∀ p ∈ l, p.1 ≠ p.2) :
    quad (bump w t s) l = quad w l + ((mates t l).map w).sum * s := by
  induction l with
  | nil => simp [quad, mates]
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hne, hl⟩ := List.forall_mem_cons.mp h
    change x ≠ y at hne
    rw [quad, quad, ih hl]
    by_cases hx : x = t
    · subst x
      simp [bump, mates, Ne.symm hne]
      ring
    · by_cases hy : y = t <;> simp [bump, mates, hx, hy] <;> ring

def linearKey (v t : V) : ℕ := if norm (t + -v) = 1 then kind (t + -v) else 0

def neighbor (v t : V) : List V :=
  if t = v then (if t 5 = 1 then [e 6] else [])
  else if norm (t + -v) = 1 ∧ norm (e 6 - (t + -v)) = 1 then [e 6 - (t + -v)] else []

-- The two tables certify the change of a polynomial under each possible step.
def Good (v : V) (k : ℕ) (sq : Bool) (l : List (V × ℕ)) (q : List (V × V)) : Prop :=
  norm v = 1 ∧ v 6 = 1 ∧ kind (-v) = k ∧ (sq = true ↔ v = e 6) ∧
  (∀ p ∈ q, p.1 ≠ p.2) ∧
  ∀ t ∈ radical,
    keys t l = (if linearKey v t = 0 then [] else [linearKey v t]) ∧
    mates t q = neighbor v t

def polynomial (c : Coeff F) (w : V → F) (k : ℕ) (sq : Bool)
    (l : List (V × ℕ)) (q : List (V × V)) :=
  value c k + lin c w l + quad w q + if sq then w (e 6) ^ 2 else 0

def delta (c : Coeff F) (w : V → F) (v t : V) (s : F) : F :=
  (value c (linearKey v t) + ((neighbor v t).map w).sum) * s +
  if v = e 6 ∧ t = e 6 then s ^ 2 else 0

lemma bumpPoly (c : Coeff F) (w : V → F) (v t : V) (s : F) (k : ℕ) (sq : Bool)
    (l : List (V × ℕ)) (q : List (V × V)) (g : Good v k sq l q) (htm : t ∈ radical) :
    polynomial c (bump w t s) k sq l q =
      polynomial c w k sq l q + delta c w v t s := by
  obtain ⟨_,_,_,hs,hq,h⟩ := g
  obtain ⟨hl,hm⟩ := h t htm
  have hk : ((keys t l).map (value c)).sum = value c (linearKey v t) := by
    rw [hl]
    by_cases h0 : linearKey v t = 0
    · simp [h0, value]
    · simp [h0]
  have hsq : (if sq then bump w t s (e 6) ^ 2 else 0) =
      (if sq then w (e 6) ^ 2 else 0) + if v = e 6 ∧ t = e 6 then s ^ 2 else 0 := by
    by_cases ht : t = e 6
    · by_cases hv : v = e 6 <;> simp [hs, ht, hv, bump, CharTwo.add_sq]
    · simp [ht, bump, Ne.symm ht]
  unfold polynomial delta
  rw [bumpLin, bumpQuad _ _ _ _ hq, hk, hm, hsq]
  ring

omit [CharP F 2] in
lemma paramsOff (a : I → V) (d : Roots a) (l : List (I × F)) (x : V) (h : norm x ≠ 1) :
    params a l x = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have ne : x ≠ a p.1 := fun he => h ((congrArg norm he).trans (d.root _))
    simp [params, bump, ih, ne]

set_option maxHeartbeats 900000 in
lemma Roots.negativeStep (d : Roots a) (c : Coeff F) (l : List (I × F)) (r : Row F)
    (p : I × F) (hr : High a r) (hp : 0 < a p.1 6) (hl : Rad a l)
    (he : run a (step a r p) l = target a c)
    (v : V) (hn : norm v = 1) (hv : v 6 = 1) :
    atR a (step a r p) (-v) = atR a r (-v) + delta c (params a l) v (a p.1) p.2 := by
  obtain ⟨_,hu,_,hf⟩ := d.radInfo _ (d.root _) hp
  rw [d.stepR _ _ _ (by rw [norm_neg, hn])]
  congr 1
  by_cases heq : a p.1 = v
  · subst v
    have hH := funext (d.pullH c (p :: l) r hr (List.forall_mem_cons.mpr ⟨hp,hl⟩) he)
    rw [ite_eq_left rfl, hH, pairing, d.top hr _ hp]
    have h0 : norm (0 : V) ≠ 1 := by decide
    by_cases ht : a p.1 = e 6
    · simp [delta, linearKey, neighbor, ht, h0, value, e]
    · rcases hf with hf | hf | hf <;>
        simp [delta, linearKey, neighbor, ht, Ne.symm ht, h0, value, hf, params, bump,
          CharTwo.two_eq_zero]
  · rw [ite_eq_right (fun h => heq (neg_inj.mp h).symm)]
    have hs : ¬ (v = e 6 ∧ a p.1 = e 6) := fun h => heq (h.2.trans h.1.symm)
    have hz : (a p.1 + -v) 6 = 0 := by simp [hu,hv]
    by_cases hq : norm (a p.1 + -v) = 1
    · have hx := d.pullZ c (p :: l) r hr (List.forall_mem_cons.mpr ⟨hp,hl⟩) he _ hq hz
      have ne : e 6 - (a p.1 + -v) ≠ a p.1 := by
        intro hh
        -- Equality would force the two roots at the ends to coincide.
        have hnorm : norm (a p.1 + -v) = 1 := hq
        have h1 := d.root p.1
        have h2 := norm_e 6
        have hxv : e 6 = a p.1 + (a p.1 + -v) := sub_eq_iff_eq_add.mp hh
        rw [hxv] at h2
        unfold norm at h1 h2 hn hnorm
        simp only [Pi.add_apply, Pi.neg_apply] at h2 hnorm
        have bad : (2 : ℤ) = 0 := by linear_combination h2 + hn - 2 * h1 - 2 * hnorm
        omega
      rw [hx]
      by_cases hq' : norm (e 6 - (a p.1 + -v)) = 1
      · simp [params, bump, ne, delta, linearKey, neighbor, heq, hs, hq, hq']
      · simp [params, bump, ne, delta, linearKey, neighbor, heq, hs, hq, hq',
          paramsOff a d l _ hq']
    · simp [d.off _ _ hq, delta, linearKey, neighbor, heq, hs, hq, value]

lemma Roots.equation (d : Roots a) (c : Coeff F) (l : List (I × F)) (r : Row F)
    (hr : High a r) (hl : Rad a l) (he : run a r l = target a c)
    {v : V} {k : ℕ} {sq : Bool} {ls : List (V × ℕ)} {q : List (V × V)}
    (g : Good v k sq ls q) :
    atR a r (-v) = polynomial c (params a l) k sq ls q := by
  have hn := g.1
  have hv := g.2.1
  induction l generalizing r with
  | nil =>
    change r = _ at he
    have ll (xs : List (V × ℕ)) : lin c (fun _ => 0) xs = 0 := by
      induction xs with
      | nil => rfl
      | cons p l ih => obtain ⟨x,k⟩ := p; simp [lin, ih]
    have qq (xs : List (V × V)) : quad (fun _ => (0 : F)) xs = 0 := by
      induction xs with
      | nil => rfl
      | cons p l ih => obtain ⟨x,y⟩ := p; simp [quad, ih]
    rw [he, d.see _ _ (by rw [norm_neg, hn]), g.2.2.1]
    simp [polynomial, params, ll, qq]
  | cons p l ih =>
    obtain ⟨hp,hs⟩ := List.forall_mem_cons.mp hl
    have hh := ih _ (d.radStep hr p hp) hs he
    rw [d.negativeStep c l r p hr hp hs he v hn hv] at hh
    rw [params, bumpPoly _ _ _ _ _ _ _ _ _ g (d.radInfo _ (d.root _) hp).1]
    exact recover hh.symm

-- The radical roots in increasing height order.
def u0 : V := ![0,0,0,0,0,0,1]
def u1 : V := ![0,0,0,0,0,1,1]
def u2 : V := ![0,0,0,0,1,1,1]
def u3 : V := ![1,0,0,0,1,1,1]
def u4 : V := ![1,0,1,0,1,1,1]
def u5 : V := ![1,1,0,0,1,1,1]
def u6 : V := ![1,0,1,1,1,1,1]
def u7 : V := ![1,1,1,0,1,1,1]
def u8 : V := ![1,1,1,1,1,1,1]
def u9 : V := ![2,1,1,0,1,1,1]
def u10 : V := ![2,1,1,0,2,1,1]
def u11 : V := ![2,1,1,1,1,1,1]
def u12 : V := ![2,1,1,0,2,2,1]
def u13 : V := ![2,1,1,1,2,1,1]
def u14 : V := ![2,1,2,1,1,1,1]
def u15 : V := ![2,1,1,1,2,2,1]
def u16 : V := ![2,1,2,1,2,1,1]
def u17 : V := ![2,1,2,1,2,2,1]
def u18 : V := ![3,1,2,1,2,1,1]
def u19 : V := ![3,1,2,1,2,2,1]
def u20 : V := ![3,2,2,1,2,1,1]
def u21 : V := ![3,1,2,1,3,2,1]
def u22 : V := ![3,2,2,1,2,2,1]
def u23 : V := ![3,2,2,1,3,2,1]
def u24 : V := ![4,2,2,1,3,2,1]
def u25 : V := ![4,2,3,1,3,2,1]
def u26 : V := ![4,2,3,2,3,2,1]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma cert0 : Good u0 2 true [(u1,1)] [] := by
  unfold Good
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma cert1 : Good u1 0 false [(u2,1)] [(u0,u1)] := by
  unfold Good
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma cert2 : Good u2 0 false [(u1,2), (u3,1)] [(u0,u2)] := by
  unfold Good
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma cert3 : Good u3 0 false [(u4,1), (u5,1)] [(u0,u3)] := by
  unfold Good
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma cert4 : Good u4 0 false [(u6,1), (u7,1)] [(u0,u4)] := by
  unfold Good
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma cert5 : Good u5 0 false [(u3,2), (u7,1)] [(u0,u5)] := by
  unfold Good
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma cert6 : Good u6 0 false [(u8,1)] [(u0,u6)] := by
  unfold Good
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma cert8 : Good u8 0 false [(u6,2), (u11,1)] [(u0,u8)] := by
  unfold Good
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma cert11 : Good u11 0 false [(u13,1), (u14,1)] [(u0,u11)] := by
  unfold Good
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma cert12 : Good u12 10 false [(u15,1)] [(u1,u10), (u2,u9), (u3,u7), (u4,u5)] := by
  unfold Good
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma cert13 : Good u13 0 false [(u11,2), (u15,1), (u16,1)] [(u0,u13)] := by
  unfold Good
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma cert14 : Good u14 0 false [(u16,1)] [(u0,u14)] := by
  unfold Good
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma cert26 : Good u26 18 false [] [(u6,u20), (u8,u18), (u11,u16), (u13,u14)] := by
  unfold Good
  decide +kernel

lemma Roots.zeroEquation (d : Roots a) (c : Coeff F) (l : List (I × F)) (r : Row F)
    (hr : High a r) (hl : Rad a l) (he : run a r l = target a c) (hz : Low a r)
    {v : V} {k : ℕ} {sq : Bool} {ls : List (V × ℕ)} {q : List (V × V)}
    (g : Good v k sq ls q) : polynomial c (params a l) k sq ls q = 0 := by
  rw [← d.equation c l r hr hl he g]
  apply hz
  rw [Pi.neg_apply, g.2.1]
  decide

set_option maxHeartbeats 1400000 in
lemma solve (c : Coeff F) (w : V → F) (h0 : w u0 = c.b) (h2 : c.c2 = c.b ^ 2)
    (eqn : ∀ {v : V} {k : ℕ} {sq : Bool} {ls : List (V × ℕ)} {q : List (V × V)},
      Good v k sq ls q → polynomial c w k sq ls q = 0) :
    c.c10 = (w u4) ^ 2 ∧ c.c18 = (w u13) ^ 2 := by
  have hw1 : w u1 = 0 := by
    have h := eqn cert0
    have h6 : e 6 = u0 := by decide
    simp [polynomial, lin, quad, value, h6, h0, h2, add_comm, add_left_comm,
      CharTwo.add_self_eq_zero] at h
    exact h
  have hw2 : w u2 = 0 := by
    simpa [polynomial, lin, quad, value, hw1] using eqn cert1
  have hw3 : w u3 = 0 := by
    simpa [polynomial, lin, quad, value, hw1, hw2] using eqn cert2
  have hw5 : w u5 = w u4 := by
    symm
    simpa [polynomial, lin, quad, value, hw3, CharTwo.add_eq_zero] using eqn cert3
  have hw7 : w u7 = w u0 * w u4 := by
    simpa [polynomial, lin, quad, value, hw3, hw5, CharTwo.add_eq_zero] using eqn cert5
  have hw6 : w u6 = 0 := by
    simpa [polynomial, lin, quad, value, hw7, add_assoc, CharTwo.add_self_eq_zero] using eqn cert4
  have hw8 : w u8 = 0 := by
    simpa [polynomial, lin, quad, value, hw6] using eqn cert6
  have hw11 : w u11 = 0 := by
    simpa [polynomial, lin, quad, value, hw6, hw8] using eqn cert8
  have hw14 : w u14 = w u13 := by
    symm
    simpa [polynomial, lin, quad, value, hw11, CharTwo.add_eq_zero] using eqn cert11
  have hw16 : w u16 = w u0 * w u13 := by
    simpa [polynomial, lin, quad, value, hw14, CharTwo.add_eq_zero] using eqn cert14
  have hw15 : w u15 = 0 := by
    simpa [polynomial, lin, quad, value, hw11, hw16, add_assoc, CharTwo.add_self_eq_zero]
      using eqn cert13
  constructor
  · simpa [polynomial, lin, quad, value, hw1, hw2, hw3, hw5, hw15,
      CharTwo.add_eq_zero, pow_two] using eqn cert12
  · simpa [polynomial, lin, quad, value, hw6, hw8, hw11, hw14,
      CharTwo.add_eq_zero, pow_two] using eqn cert26

omit [CharP F 2] in
lemma params_range {K : Type} [Field K] (inc : K →+* F) (a : I → V)
    (l : List (I × F)) (h : ∀ p ∈ l, p.2 ∈ Set.range inc) (x : V) :
    ∃ y, inc y = params a l x := by
  induction l with
  | nil => exact ⟨0, map_zero inc⟩
  | cons p l ih =>
    obtain ⟨⟨s, hs⟩, hl⟩ := List.forall_mem_cons.mp h
    obtain ⟨y, hy⟩ := ih hl
    by_cases he : x = a p.1
    · exact ⟨y + s, by rw [map_add, hy, hs, params, bump, ite_eq_left he]⟩
    · exact ⟨y, by simp [params, bump, he, hy]⟩

lemma Roots.conclusion (d : Roots a) {K : Type} [Field K] (inc : K →+* F)
    (b c₂ c₆ c₁₀ c₁₈ : K) (U W : List (I × F))
    (hu : ∀ p ∈ U, (∀ i, 0 ≤ a p.1 i) ∧ a p.1 6 = 0)
    (hw : ∀ p ∈ W, 0 < a p.1 6 ∧ p.2 ∈ Set.range inc)
    (he : run a (xi a) (U ++ W) = target a ⟨inc b,inc c₂,inc c₆,inc c₁₀,inc c₁₈⟩) :
    c₂ = b ^ 2 ∧ (∃ y : K, c₁₀ = y ^ 2) ∧ (∃ z : K, c₁₈ = z ^ 2) := by
  let c : Coeff F := ⟨inc b,inc c₂,inc c₆,inc c₁₀,inc c₁₈⟩
  let r := run a (xi a : Row F) U
  have h : run a r W = target a c := by
    unfold run at he
    rw [List.foldl_append] at he
    exact he
  have hl : Rad a W := fun p hp => (hw p hp).1
  have hk : ∀ p ∈ W, p.2 ∈ Set.range inc := fun p hp => (hw p hp).2
  obtain ⟨hi, hb, hz⟩ := d.initial (F := F)
  obtain ⟨hr, hb', hz', hh⟩ := d.parabolic U _ hi hb hz rfl hu
  have hbal := d.finishBalance W r hr hb' hl
  rw [h] at hbal
  have h2 := d.firstEq c hbal
  have h0 : params a W u0 = c.b := by
    have h6 := d.pullH c W r hr hl h 6
    change H r 6 = 0 at hh
    rw [hh] at h6
    have hu0 : e 6 = u0 := by decide
    have he6 : e 6 6 = 1 := rfl
    rw [he6] at h6
    symm
    simpa [marked, hu0, CharTwo.add_eq_zero] using h6.symm
  obtain ⟨h10,h18⟩ := solve c (params a W) h0 h2 (fun g => d.zeroEquation c W r hr hl h hz' g)
  obtain ⟨y,hy⟩ := params_range inc a W hk u4
  obtain ⟨z,hz⟩ := params_range inc a W hk u13
  refine ⟨inc.injective ?_, ⟨y, inc.injective ?_⟩, ⟨z, inc.injective ?_⟩⟩
  · rw [map_pow]
    exact h2
  · rw [map_pow, hy]
    exact h10
  · rw [map_pow, hz]
    exact h18

end

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem e7_minuscule_parabolic_slice_squares_core
    (K : Type) [Field K] [CharP K 2] :
    let E := AlgebraicClosure K
    let inc := algebraMap K E
    let I := Fin 126
    let J := Fin 7 ⊕ I
    let V := Fin 7 → ℤ
    let B := fun x y : V => (∑ i, x i * y i) -
      (x 0 * (y 1 + y 2 + y 4) + x 2 * y 3 + x 4 * y 5 + x 5 * y 6)
    let ht := fun x : V => ∑ i, x i
    let e := fun i : Fin 7 => fun j : Fin 7 => if i = j then (1 : ℤ) else 0
    let marked := fun i : Fin 7 => i = 1 ∨ i = 4 ∨ i = 6
    ∀ a : I → V, (Function.Injective a →
      (∀ x : V, (x ∈ Set.range a ↔ B x x = 1)) →
      let mat := fun p : I × E =>
        let u := a p.1
        let s := p.2
        (1 : Matrix J J E) + Matrix.of (fun i j : J =>
          match i, j with
          | Sum.inl _, Sum.inl _ => (0 : E)
          | Sum.inl q, Sum.inr v =>
              if a v = -u then s * ((B u (e q) + B (e q) u : ℤ) : E) else 0
          | Sum.inr w, Sum.inl q => if a w = u then s * (u q : E) else 0
          | Sum.inr w, Sum.inr v =>
              if a v = -u ∧ a w = u then s ^ 2 else
              if a w = u + a v then s else 0)
      let xi := fun j : J =>
        match j with
        | Sum.inl _ => (0 : E)
        | Sum.inr i => if ht (a i) = 1 then 1 else 0
      let pos := fun p : I × E => ∀ i, 0 ≤ a p.1 i
      ∀ (b c₂ c₆ c₁₀ c₁₈ : K) (U W : List (I × E)),
        ((∀ p ∈ U, pos p ∧ a p.1 6 = 0) →
        (∀ p ∈ W, pos p ∧ 0 < a p.1 6 ∧ p.2 ∈ Set.range inc) →
        let slice := fun j : J =>
          match j with
          | Sum.inl q => if marked q then b else 0
          | Sum.inr i =>
              if ht (a i) = 1 then 1 else
              if ∃ q, marked q ∧ a i = -(e q) then c₂ else
              if a i = ![-2,-1,-1,0,-1,0,0] then c₆ else
              if a i = ![-2,-1,-1,0,-2,-2,-1] then c₁₀ else
              if a i = ![-4,-2,-3,-2,-3,-2,-1] then c₁₈ else 0
        (∀ j : J, inc (slice j) =
          ∑ i : J, xi i * (((U ++ W).map mat).prod : Matrix J J E) i j) →
        c₂ = b ^ 2 ∧ (∃ y : K, c₁₀ = y ^ 2) ∧ (∃ z : K, c₁₈ = z ^ 2))) := by
  intro E inc I' J' V' B' ht' e' marked' a hi hall m x pos b c₂ c₆ c₁₀ c₁₈ U W hu hw slice hs
  have d : Roots a := ⟨hi, hall⟩
  apply d.conclusion inc b c₂ c₆ c₁₀ c₁₈ U W hu (fun p hp => (hw p hp).2)
  have mm : mat a = m := by
    funext p
    refine congrArg (fun M : Matrix J' J' E => 1 + M) ?_
    refine congrArg (fun f : J' → J' → E => Matrix.of f) ?_
    funext i j
    cases i <;> cases j <;> rfl
  have xx : xi a = x := by
    funext i
    cases i <;> rfl
  rw [run_eq, mm, xx]
  funext j
  refine (hs j).symm.trans ?_
  cases j with
  | inl q =>
    simp only [slice, target, marked', marked]
    split_ifs <;> simp
  | inr i =>
    simp only [slice, target, kind, weight_eq]
    change inc (if ht (a i) = 1 then 1 else
        if ∃ q, marked q ∧ a i = -(e q) then c₂ else
        if a i = ![-2,-1,-1,0,-1,0,0] then c₆ else
        if a i = ![-2,-1,-1,0,-2,-2,-1] then c₁₀ else
        if a i = ![-4,-2,-3,-2,-3,-2,-1] then c₁₈ else 0) = _
    split_ifs <;> simp [value]

end E7SliceSub
theorem Conjectures.LanglandsBridges.E7MinusculeParabolicSliceSquares : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharP K 2],
      let E := AlgebraicClosure K
      let inc := algebraMap K E
      let I := Fin 126
      let J := Fin 7 ⊕ I
      let V := Fin 7 → ℤ
      let B := fun x y : V => (∑ i, x i * y i) -
        (x 0 * (y 1 + y 2 + y 4) + x 2 * y 3 + x 4 * y 5 + x 5 * y 6)
      let ht := fun x : V => ∑ i, x i
      let e := fun i : Fin 7 => fun j : Fin 7 => if i = j then (1 : ℤ) else 0
      let marked := fun i : Fin 7 => i = 1 ∨ i = 4 ∨ i = 6
      ∀ a : I → V, (Function.Injective a →
        (∀ x : V, (x ∈ Set.range a ↔ B x x = 1)) →
        let mat := fun p : I × E =>
          let u := a p.1
          let s := p.2
          (1 : Matrix J J E) + Matrix.of (fun i j : J =>
            match i, j with
            | Sum.inl _, Sum.inl _ => (0 : E)
            | Sum.inl q, Sum.inr v =>
                if a v = -u then s * ((B u (e q) + B (e q) u : ℤ) : E) else 0
            | Sum.inr w, Sum.inl q => if a w = u then s * (u q : E) else 0
            | Sum.inr w, Sum.inr v =>
                if a v = -u ∧ a w = u then s ^ 2 else
                if a w = u + a v then s else 0)
        let xi := fun j : J =>
          match j with
          | Sum.inl _ => (0 : E)
          | Sum.inr i => if ht (a i) = 1 then 1 else 0
        let pos := fun p : I × E => ∀ i, 0 ≤ a p.1 i
        ∀ (b c₂ c₆ c₁₀ c₁₈ : K) (U W : List (I × E)),
          ((∀ p ∈ U, pos p ∧ a p.1 6 = 0) →
          (∀ p ∈ W, pos p ∧ 0 < a p.1 6 ∧ p.2 ∈ Set.range inc) →
          let slice := fun j : J =>
            match j with
            | Sum.inl q => if marked q then b else 0
            | Sum.inr i =>
                if ht (a i) = 1 then 1 else
                if ∃ q, marked q ∧ a i = -(e q) then c₂ else
                if a i = ![-2,-1,-1,0,-1,0,0] then c₆ else
                if a i = ![-2,-1,-1,0,-2,-2,-1] then c₁₀ else
                if a i = ![-4,-2,-3,-2,-3,-2,-1] then c₁₈ else 0
          (∀ j : J, inc (slice j) =
            ∑ i : J, xi i * (((U ++ W).map mat).prod : Matrix J J E) i j) →
          c₂ = b ^ 2 ∧ (∃ y : K, c₁₀ = y ^ 2) ∧ (∃ z : K, c₁₈ = z ^ 2)))) := by
  intro K _ _
  exact E7SliceSub.e7_minuscule_parabolic_slice_squares_core K
