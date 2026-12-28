import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesGeometry5

/-! Check many linear forms at once by ordinary natural number arithmetic.
Digits have 24 bits, with the top bit reserved as a sign test. -/
namespace AdjacentPair.Shares.Cone.Packed
open Finset
open scoped Classical
open Five

def digits : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 16777216 * digits n (fun i => f (i+1))

def key (i : ℕ) := 24*i+23

theorem get_digit {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 16777216) (i : ℕ) :
    (digits n f).testBit (key i) = true ↔ i < n ∧ 8388608 ≤ f i := by
  induction n generalizing f i with
  | zero => simp [digits]
  | succ n ih =>
    have h0 := h 0 (Nat.zero_lt_succ n)
    have hh : ∀ i < n, f (i+1) < 16777216 := fun i hi => h _ (by omega)
    cases i with
    | zero =>
      rw [digits]
      let y := f 0 + 16777216 * digits n (fun i => f (i+1))
      have he : y % 2^24 = f 0 := by
        change (f 0 + 16777216 * _) % 16777216 = f 0
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
      have hc : y.testBit 23 = (f 0).testBit 23 := by
        rw [← he,Nat.testBit_mod_two_pow]
        rfl
      rw [show key 0 = 23 by rfl,hc,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
      norm_num
      omega
    | succ i =>
      rw [digits, show key (i+1) = key i + 24 by unfold key;omega, ← Nat.testBit_div_two_pow]
      have he (x : ℕ) : (f 0 + 16777216*x) / 2^24 = x := by
        change (f 0 + 16777216*x) / 16777216 = x
        omega
      rw [he,ih hh,Nat.succ_lt_succ_iff]

theorem digits_cast (n : ℕ) (f : ℕ → ℕ) :
    (digits n f : ℤ) = ∑ i ∈ range n, (f i : ℤ)*16777216^i := by
  induction n generalizing f with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ih,sum_range_succ', add_comm, Finset.mul_sum]
    simp only [pow_zero,mul_one,pow_succ]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

structure Walls where
  n : ℕ
  form : ℕ → Form 5
  base : ℕ
  col : Fin 5 → ℕ

namespace Walls

variable (T : Walls)

def sound : Prop :=
  (∀ i : Fin T.n, ∀ j, -64 ≤ T.form i j ∧ T.form i j < 64) ∧
  T.base = digits T.n (fun _ => 1) ∧
  ∀ j, T.col j = digits T.n (fun i => (64+T.form i j).toNat)

instance : Decidable T.sound := by unfold sound; infer_instance

def mask := T.base * 8388608

def product (p : Five.Point) :=
  T.col 0*(p.x+1) + T.col 1*(p.y+1) + T.col 2*(p.z+1) + T.col 3*(p.w+1) + T.col 4*(p.r+1)

def pos (p : Five.Point) := ((8388607-64*den p)*T.base + T.product p) &&& T.mask

def neg (p : Five.Point) := ((8388607+64*den p)*T.base - T.product p) &&& T.mask

def zero (p : Five.Point) := T.mask ^^^ (T.pos p ||| T.neg p)

theorem product_eq (p : Five.Point) : T.product p = ∑ j, T.col j * coord p j := by
  simp [product,coord,Fin.sum_univ_five]

theorem dot_eq' (p : Five.Point) (i : ℕ) :
    dot (T.form i) p = ∑ j, T.form i j * coord p j := by
  simp [dot,coord,Fin.sum_univ_five]

theorem bound (h : T.sound) (p : Five.Point) (i : ℕ) (hi : i < T.n) :
    -64*(den p:ℤ) ≤ dot (T.form i) p ∧ dot (T.form i) p ≤ 64*(den p:ℤ) := by
  have hd : den p = ∑ i, coord p i := grid.hden p
  rw [T.dot_eq',hd,Nat.cast_sum,Finset.mul_sum,Finset.mul_sum]
  constructor
  · refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (h.1 ⟨i,hi⟩ j).1
  · refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (h.1 ⟨i,hi⟩ j).2.le

theorem base_cast (h : T.sound) : (T.base : ℤ) = ∑ i ∈ range T.n, (16777216:ℤ)^i := by
  simp [h.2.1,digits_cast]

theorem product_cast (h : T.sound) (p : Five.Point) :
    (T.product p:ℤ) = 64*den p*T.base +
      ∑ i ∈ range T.n, dot (T.form i) p * 16777216^i := by
  have hd : den p = ∑ i, coord p i := grid.hden p
  have hc (j : Fin 5) : (T.col j : ℤ) =
      ∑ i ∈ range T.n, (64+T.form i j)*16777216^i := by
    rw [h.2.2,digits_cast]
    refine sum_congr rfl fun i hi => ?_
    have hl : -64 ≤ T.form i j := (h.1 ⟨i,mem_range.mp hi⟩ j).1
    rw [Int.toNat_of_nonneg (by omega)]
  rw [T.product_eq,Nat.cast_sum,T.base_cast h, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [Nat.cast_mul,hc,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [T.dot_eq',hd,Nat.cast_sum,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_mul,←Finset.sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem mask_bit (h : T.sound) (i : ℕ) :
    T.mask.testBit (key i) = true ↔ i < T.n := by
  have he : T.mask = digits T.n (fun _ => 8388608) := by
    apply Int.ofNat_inj.mp
    rw [mask,Nat.cast_mul,T.base_cast h,digits_cast,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [he,get_digit (by intros; norm_num)]
  simp

theorem pos_bit (h : T.sound) (p : Five.Point) (hp : den p < 131072) (i : ℕ) :
    (T.pos p).testBit (key i) = true ↔ i < T.n ∧ 0 < dot (T.form i) p := by
  let d (j : ℕ) := (8388607 + dot (T.form j) p).toNat
  have hd (j : ℕ) (hj : j < T.n) : 0 ≤ 8388607 + dot (T.form j) p ∧ d j < 16777216 := by
    have hb := T.bound h p j hj
    dsimp only [d]
    omega
  have he : (8388607-64*den p)*T.base + T.product p = digits T.n d := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_mul,T.product_cast h,
      T.base_cast h,digits_cast]
    simp only [Nat.cast_ofNat, Finset.mul_sum,←Finset.sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    dsimp only [d]
    rw [Int.toNat_of_nonneg (hd j (mem_range.mp hj)).1]
    ring
  rw [pos,he,Nat.testBit_and,Bool.and_eq_true,T.mask_bit h,get_digit (fun j hj => (hd j hj).2)]
  dsimp only [d]
  omega

theorem neg_bit (h : T.sound) (p : Five.Point) (hp : den p < 131072) (i : ℕ) :
    (T.neg p).testBit (key i) = true ↔ i < T.n ∧ dot (T.form i) p < 0 := by
  let d (j : ℕ) := (8388607 - dot (T.form j) p).toNat
  have hd (j : ℕ) (hj : j < T.n) : 0 ≤ 8388607 - dot (T.form j) p ∧ d j < 16777216 := by
    have hb := T.bound h p j hj
    dsimp only [d]
    omega
  have he : (8388607+64*den p)*T.base - T.product p = digits T.n d := by
    suffices he : (8388607+64*den p)*T.base = digits T.n d + T.product p by omega
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,T.product_cast h,
      T.base_cast h,digits_cast]
    simp only [Nat.cast_ofNat,Finset.mul_sum,←Finset.sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    dsimp only [d]
    rw [Int.toNat_of_nonneg (hd j (mem_range.mp hj)).1]
    ring
  rw [neg,he,Nat.testBit_and,Bool.and_eq_true,T.mask_bit h,get_digit (fun j hj => (hd j hj).2)]
  dsimp only [d]
  omega

theorem zero_bit (h : T.sound) (p : Five.Point) (hp : den p < 131072) (i : ℕ) :
    (T.zero p).testBit (key i) = true ↔ i < T.n ∧ dot (T.form i) p = 0 := by
  rw [zero,Nat.testBit_xor,Nat.testBit_or]
  have hm := T.mask_bit h i
  have hp' := T.pos_bit h p hp i
  have hn' := T.neg_bit h p hp i
  by_cases h' : i < T.n
  · simp [h'] at hm hp' hn'
    rcases lt_trichotomy (dot (T.form i) p) 0 with h₁ | h₁ | h₁
    · simp [hm,h',hn'.mpr h₁,h₁.ne]
    · simp [h₁] at hp' hn'
      simp [hm,h',hp',hn',h₁]
    · simp [hm,h',hp'.mpr h₁,h₁.ne']
  · simp [h'] at hm hp' hn'
    simp [hm,h',hp',hn']

end Walls
def encode (a : Form 5) : ℤ :=
  (a 0 + 2147483648) + 2^32*(a 1 + 2147483648) + 2^64*(a 2 + 2147483648) +
    2^96*(a 3 + 2147483648) + 2^128*(a 4 + 2147483648)

def offset : ℕ := (encode 0).toNat

def Narrow (a : Form 5) := ∀ i, (a i).natAbs ≤ 536870912
instance (a : Form 5) : Decidable (Narrow a) := by unfold Narrow; infer_instance

theorem encode_nonneg {a : Form 5} (ha : Narrow a) : 0 ≤ encode a := by
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  have h4 := ha 4
  norm_num [encode]
  omega

theorem encode_add (a b : Form 5) : encode a + encode b = encode (a+b) + offset := by
  rw [offset, Int.toNat_of_nonneg (encode_nonneg (by simp [Narrow]))]
  simp [encode]
  ring

theorem difference {x y : ℤ} (hx : x.natAbs ≤ 536870912) (hy : y.natAbs ≤ 536870912) :
    -1073741824 ≤ x-y ∧ x-y ≤ 1073741824 := by omega

theorem encode_injective {a b : Form 5} (ha : Narrow a) (hb : Narrow b)
    (he : encode a = encode b) : a = b := by
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  have h4 := ha 4
  have g0 := difference h0 (hb 0)
  clear h0
  have g1 := difference h1 (hb 1)
  clear h1
  have g2 := difference h2 (hb 2)
  clear h2
  have g3 := difference h3 (hb 3)
  clear h3
  have g4 := difference h4 (hb 4)
  clear h4
  norm_num [encode] at he
  have h4' : a 4 = b 4 := by omega
  have h3' : a 3 = b 3 := by omega
  have h2' : a 2 = b 2 := by omega
  have h1' : a 1 = b 1 := by omega
  have h0' : a 0 = b 0 := by omega
  funext i
  fin_cases i <;> first | exact h0' | exact h1' | exact h2' | exact h3' | exact h4'

inductive Program where
  | a (i : ℕ)
  | s (l r : Program)
  | b (i : ℕ) (l r : Program)

namespace Program

def run (p n : ℕ) : Program → Option ℕ
  | .a z => some z
  | .s l r => do
    let x ← l.run p n
    let y ← r.run p n
    return x + y - offset
  | .b i l r => if p.testBit i then if n.testBit i then none else l.run p n else r.run p n

def agrees (T : Walls) : Program → Expr 5 → Bool
  | .a z,.atom f => decide (encode f = z) && decide (∀ j, (f j).natAbs ≤ 131072)
  | .s l r,.add f g => l.agrees T f && r.agrees T g
  | .b i l r,.branch f g h =>
    decide (i % 24 = 23 ∧ i / 24 < T.n ∧ f = T.form (i / 24)) &&
      l.agrees T g && r.agrees T h
  | _,_ => false

def weight : Program → ℕ
  | .a _ => 1
  | .s l r => l.weight + r.weight
  | .b _ l r => max l.weight r.weight

theorem run_sound {T : Walls} {x : Fin 5 → ℝ} {p n : ℕ}
    (hp : ∀ i < T.n, p.testBit (key i) = true → n.testBit (key i) = false →
      0 < Expr.linear (T.form i) x)
    (hn : ∀ i < T.n, p.testBit (key i) = false → Expr.linear (T.form i) x ≤ 0)
    {P : Program} {e : Expr 5} {w : ℕ} (hs : P.agrees T e = true)
    (hm : P.weight ≤ 4096) (hr : P.run p n = some w) :
    ∃ f : Form 5, (∀ j, (f j).natAbs ≤ 131072*P.weight) ∧ encode f = w ∧
      e.eval x = Expr.linear f x := by
  induction P generalizing e w with
  | a z =>
    cases e <;> simp only [agrees,Bool.false_eq_true] at hs
    next f =>
      simp only [run,Option.some.injEq] at hr
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
      exact ⟨f,by simpa [weight] using hs.2,hs.1.trans (by rw [hr]),rfl⟩
  | s l r ih ih' =>
    cases e <;> simp only [agrees,Bool.false_eq_true] at hs
    next g h =>
      rw [weight] at hm
      simp only [Bool.and_eq_true] at hs
      cases hl : l.run p n with
      | none => simp [run,hl] at hr
      | some u =>
        cases ht : r.run p n with
        | none => simp [run,hl,ht] at hr
        | some v =>
          simp [run,hl,ht] at hr
          obtain ⟨f,hf,he,hg⟩ := ih hs.1 (by omega) hl
          obtain ⟨f',hf',he',hg'⟩ := ih' hs.2 (by omega) ht
          have hb (j) : ((f+f') j).natAbs ≤ 131072*(l.weight+r.weight) := by
            simp only [Pi.add_apply]
            have := hf j
            have := hf' j
            omega
          refine ⟨f+f',hb,?_,?_⟩
          · have hh : Narrow (f+f') := fun i => (hb i).trans (by omega)
            have hi := encode_nonneg hh
            have ha := encode_add f f'
            rw [he,he'] at ha
            omega
          · rw [Expr.eval,hg,hg',Expr.linear_add,LinearMap.add_apply]
  | b i l r ih ih' =>
    cases e <;> simp only [agrees,Bool.false_eq_true] at hs
    next f g h =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
      obtain ⟨⟨⟨hi,hi',rfl⟩,hl⟩,ht⟩ := hs
      rw [weight] at hm ⊢
      rw [run] at hr
      have hk : key (i / 24) = i := by unfold key; omega
      specialize hp _ hi'
      specialize hn _ hi'
      rw [hk] at hp hn
      rw [Expr.eval]
      split at hr
      · next hy =>
        split at hr
        · contradiction
        · next hz =>
          obtain ⟨f,hf,he,hg⟩ := ih hl (by omega) hr
          refine ⟨f,fun j => (hf j).trans (by omega),he,?_⟩
          simp only [hp hy (by simpa using hz),↓reduceIte,hg]
      · next hy =>
        obtain ⟨f,hf,he,hg⟩ := ih' ht (by omega) hr
        refine ⟨f,fun j => (hf j).trans (by omega),he,?_⟩
        simp only [not_lt.mpr (hn (by simpa using hy)),↓reduceIte,hg]

end Program
variable {P : Type}

/-- OR of incidence masks. -/
def collect (f : P → ℕ) (l : List P) : ℕ := l.foldr (fun i m => f i ||| m) 0

theorem collect_bit (f : P → ℕ) (l : List P) (j : ℕ) :
    (collect f l).testBit j = true ↔ ∃ i ∈ l, (f i).testBit j = true := by
  induction l with
  | nil => simp [collect]
  | cons i l ih =>
    change (f i ||| collect f l).testBit j = true ↔ _
    simp [Nat.testBit_or,ih]

def Walls.accept (T : Walls) (pt : P → Five.Point) (b : Program) (l : List P) (a : Form 5) :
    Bool :=
  decide (Narrow a) &&
    decide (b.run (collect (fun i => T.pos (pt i)) l) (collect (fun i => T.neg (pt i)) l)
      = some (encode a).toNat)

theorem accepted {T : Walls} (hT : T.sound) {pt : P → Five.Point}
    (hpt : ∀ p, den (pt p) < 131072) {b : Program} {e : Expr 5}
    (hb : b.agrees T e = true) (hM : b.weight ≤ 4096)
    {l : List P} {a : Form 5} (ha : T.accept pt b l a = true)
    {z : Fin 5 → ℝ} (hz : Expr.Fresh z) {u : Fin 5 → P}
    (hu : ∀ i, u i ∈ l) {w : Fin 5 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (he : z = ∑ i, w i • grid.vertex (pt (u i))) : e.eval z = Expr.linear a z := by
  simp only [Walls.accept,Bool.and_eq_true,decide_eq_true_eq] at ha
  let p := collect (fun i => T.pos (pt i)) l
  let n := collect (fun i => T.neg (pt i)) l
  have hp (i : ℕ) (hi : i < T.n) (h : p.testBit (key i) = true)
      (h' : n.testBit (key i) = false) : 0 < Expr.linear (T.form i) z := by
    obtain ⟨r,_,hr⟩ := (collect_bit _ _ _).mp h
    have hd : 0 < dot (T.form i) (pt r) := ((T.pos_bit hT _ (hpt r) _).mp hr).2
    have hn (j) : 0 ≤ dot (T.form i) (pt (u j)) := by
      by_contra! hh
      have hh' : n.testBit (key i) = true := (collect_bit _ _ _).mpr
        ⟨u j,hu j,(T.neg_bit hT _ (hpt _) _).mpr ⟨hi,hh⟩⟩
      simp [h'] at hh'
    refine lt_of_le_of_ne ?_ (Ne.symm (hz _ ⟨grid.vertex (pt r),?_⟩))
    · rw [he,map_sum]
      refine sum_nonneg fun j _ => ?_
      rw [map_smul,smul_eq_mul,Five.dot_eq]
      exact mul_nonneg (hw _) (div_nonneg (by exact_mod_cast hn j) (by positivity))
    · rw [Five.dot_eq]
      exact div_ne_zero (by exact_mod_cast hd.ne') (by exact_mod_cast (grid.hpos _).ne')
  have hn (i : ℕ) (hi : i < T.n) (h : p.testBit (key i) = false) :
      Expr.linear (T.form i) z ≤ 0 := by
    rw [he,map_sum]
    refine sum_nonpos fun j _ => ?_
    rw [map_smul,smul_eq_mul,Five.dot_eq]
    refine mul_nonpos_of_nonneg_of_nonpos (hw _) (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    have hd : dot (T.form i) (pt (u j)) ≤ 0 := by
      by_contra! hh
      have hh' : p.testBit (key i) = true := (collect_bit _ _ _).mpr
        ⟨u j,hu j,(T.pos_bit hT _ (hpt _) _).mpr ⟨hi,hh⟩⟩
      simp [h] at hh'
    exact_mod_cast hd
  obtain ⟨f,hf,hc,hv⟩ := Program.run_sound hp hn hb hM ha.2
  rw [Int.toNat_of_nonneg (encode_nonneg ha.1)] at hc
  have hfa := encode_injective (a := f) (fun j => (hf j).trans (by omega)) ha.1 hc
  exact hfa ▸ hv

end AdjacentPair.Shares.Cone.Packed
