import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Layout1
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Lucas

-- Rational.Integer.Requests
section

/-!
Fixed layout for §7 of Sun--Xie (Hexagon 2612.00568v1).
The number of labels, their positions in equations, and the reciprocal
operands are independent of the promotion step and input.  The input is
read on a raw wire.  Multiplication first forms the ordinary product of
two promoted operands, then removes the two linear terms.
-/

namespace Hqq17.Circuit

variable {σ : Type}

/-- After clearing denominators each reciprocal relation is homogeneous of
degree two. Each constraint has exactly three slots, repetitions allowed. -/
structure Request (σ : Type) where
  reciprocal : Bool
  i : σ
  j : σ
  k : σ
  a : ℤ
  b : ℤ
  c : ℤ

def direct (i j k : σ) (a b c : ℤ) : Request σ := ⟨false, i,j,k,a,b,c⟩
def inverse (i j k : σ) (a b c : ℤ) : Request σ := ⟨true, i,j,k,a,b,c⟩

def Request.holds (z : σ → ℤ) (r : Request σ) : Prop :=
  if r.reciprocal then
    r.a * z r.j * z r.k + r.b * z r.i * z r.k + r.c * z r.i * z r.j = 0
  else
    r.a * z r.i + r.b * z r.j + r.c * z r.k = 0

/-- A fresh group of four rows for a square. -/
def sqBlock (o x : σ) (r : Fin 4 → σ) (M : ℤ) : List (Request σ) :=
  [direct (r 0) x o 1 (-1) M, direct (r 1) x o 1 (-1) (-M),
   direct (r 3) (r 2) o 1 (-1) (-(M^2)), inverse (r 0) (r 1) (r 2) 1 (-1) (-(2*M))]

def sqValues (M x : ℤ) : Fin 4 → ℤ := ![x-M, x+M, x^2-M^2, x^2]

theorem sqBlock_iff {M : ℤ} (hm : M ≠ 0) (o x : σ) (r : Fin 4 → σ)
    (v : σ → ℤ) (ho : v o = 1) :
    (∀ b ∈ sqBlock o x r M, b.holds v) ↔ ∀ i, v (r i) = sqValues M (v x) i := by
  simp only [sqBlock, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, direct, inverse, Request.holds, Bool.false_eq_true, ite_false, ite_true, ho]
  constructor
  · rintro ⟨h₀,h₁,h₃,h₂⟩
    have e₀ : v (r 0) = v x - M := by linarith
    have e₁ : v (r 1) = v x + M := by linarith
    rw [e₀,e₁] at h₂
    have e₂ : v (r 2) = (v x)^2 - M^2 := by
      apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ) ≠ 0) hm)
      linear_combination h₂
    have e₃ : v (r 3) = (v x)^2 := by linarith
    intro i
    fin_cases i
    · exact e₀
    · exact e₁
    · exact e₂
    · exact e₃
  · intro h
    have e₀ : v (r 0) = v x - M := h 0
    have e₁ : v (r 1) = v x + M := h 1
    have e₂ : v (r 2) = (v x)^2 - M^2 := h 2
    have e₃ : v (r 3) = (v x)^2 := h 3
    rw [e₀,e₁,e₂,e₃]
    exact ⟨by ring, by ring, by ring, by ring⟩

theorem good.of_form {D v : ℤ} (k : ℤ) (h : v = 1 + D*k) : good D v :=
  ⟨k, by rw [h]; ring⟩

theorem sq_good {D x : ℤ} (hx : good D x) (i : Fin 4) : good D (sqValues (4*D) x i) := by
  obtain ⟨k,hk⟩ := hx
  rw [show x = 1+D*k by linarith]
  fin_cases i
  · exact good.of_form (k-4) (by change 1+D*k-4*D = _; ring)
  · exact good.of_form (k+4) (by change 1+D*k+4*D = _; ring)
  · exact good.of_form (2*k+D*k^2-16*D) (by change (1+D*k)^2-(4*D)^2 = _; ring)
  · exact good.of_form (2*k+D*k^2) (by change (1+D*k)^2 = _; ring)

/-- Six direct auxiliaries: midpoint, average of squares, product,
sum with offset removed, rescaled target, and their midpoint. -/
abbrev Slot := Fin 6 ⊕ Fin 3 × Fin 4

def aux (r : Slot → σ) (j : Fin 6) := r (.inl j)
def sq (r : Slot → σ) (j : Fin 3) (i : Fin 4) := r (.inr (j,i))

def mulBlock (o x y z : σ) (r : Slot → σ) (M : ℤ) : List (Request σ) :=
  let u := aux r
  let s := sq r
  [direct (u 0) x y 2 (-1) (-1),
   direct (u 1) (s 0 3) (s 1 3) 2 (-1) (-1),
   direct (u 2) (u 1) (s 2 3) 1 1 (-2),
   direct (u 3) o (u 0) 1 1 (-2),
   direct (u 4) z o 1 (-M) (M-1),
   direct (u 5) (u 3) (u 4) 2 (-1) (-1),
   direct (u 5) (u 2) o 2 (-1) (-1)] ++
  sqBlock o x (s 0) M ++ sqBlock o y (s 1) M ++ sqBlock o (u 0) (s 2) M

def promote (D a : ℤ) := 1 + 4*D*a

def mulValues (D a b : ℤ) : Slot → ℤ :=
  let x := promote D a
  let y := promote D b
  let m := 1+2*D*(a+b)
  Sum.elim ![m, 1+4*D*(a+b)+8*D^2*(a^2+b^2), x*y,
    1+4*D*(a+b), 1+16*D^2*(a*b), 1+2*D*(a+b)+8*D^2*(a*b)]
    (fun j => sqValues (4*D) (![x,y,m] j.1) j.2)

theorem mul_good (D a b : ℤ) (i : Slot) : good D (mulValues D a b i) := by
  rcases i with i | ⟨j,k⟩
  · fin_cases i
    · exact good.of_form (2*(a+b)) (by change 1+2*D*(a+b) = _; ring)
    · exact good.of_form (4*(a+b)+8*D*(a^2+b^2))
        (by change 1+4*D*(a+b)+8*D^2*(a^2+b^2) = _; ring)
    · exact good.of_form (4*a+4*b+16*D*a*b)
        (by change (1+4*D*a)*(1+4*D*b) = _; ring)
    · exact good.of_form (4*(a+b)) (by change 1+4*D*(a+b) = _; ring)
    · exact good.of_form (16*D*(a*b)) (by change 1+16*D^2*(a*b) = _; ring)
    · exact good.of_form (2*(a+b)+8*D*(a*b))
        (by change 1+2*D*(a+b)+8*D^2*(a*b) = _; ring)
  · apply sq_good (x := ![promote D a,promote D b,1+2*D*(a+b)] j) _ k
    fin_cases j
    · exact good.of_form (4*a) (by change 1+4*D*a = _; ring)
    · exact good.of_form (4*b) (by change 1+4*D*b = _; ring)
    · exact good.of_form (2*(a+b)) (by change 1+2*D*(a+b) = _; ring)

theorem mul_sound {D : ℤ} (hd : 1 < D) (o x y z : σ) (r : Slot → σ)
    (v : σ → ℤ) (ho : v o = 1) (a b c : ℤ)
    (hx : v x = promote D a) (hy : v y = promote D b) (hz : v z = promote D c)
    (h : ∀ u ∈ mulBlock o x y z r (4*D), u.holds v) :
    a*b = c := by
  have hM : 4*D ≠ 0 := by omega
  simp only [mulBlock, List.forall_mem_append, sqBlock_iff hM _ _ _ v ho] at h
  obtain ⟨⟨⟨h, sx⟩, sy⟩, sm⟩ := h
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, direct, Request.holds, Bool.false_eq_true, ite_false, ho] at h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have hp : v (aux r 2) = v x * v y :=
    product_exact (m := v (aux r 0)) (u := v (sq r 0 3)) (v := v (sq r 1 3))
      (z := v (sq r 2 3)) (w := v (aux r 1))
      (by linarith) (sx 3) (sy 3) (sm 3) (by linarith) (by linarith)
  have hxy : v x * v y = v x + v y - 1 + 4*D*(v z - 1) := by linarith
  rw [hx, hy, hz] at hxy
  unfold promote at hxy
  apply mul_left_cancel₀ (pow_ne_zero 2 hM)
  linear_combination hxy

theorem mul_complete {D : ℤ} (hd : 1 < D) (o x y z : σ) (r : Slot → σ)
    (v : σ → ℤ) (ho : v o = 1) (a b : ℤ)
    (hx : v x = promote D a) (hy : v y = promote D b) (hz : v z = promote D (a*b))
    (hr : ∀ i, v (r i) = mulValues D a b i) :
    ∀ u ∈ mulBlock o x y z r (4*D), u.holds v := by
  have hM : 4*D ≠ 0 := by omega
  simp only [mulBlock, List.forall_mem_append, sqBlock_iff hM _ _ _ v ho]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, direct, Request.holds, Bool.false_eq_true, ite_false, ho, hx, hy, hz,
      aux, sq, hr, mulValues, sqValues, promote, Sum.elim_inl, Sum.elim_inr]
    simp [Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one]
    repeat' first | apply And.intro | ring
  · intro i
    rw [hx, sq, hr]
    rfl
  · intro i
    rw [hy, sq, hr]
    rfl
  · intro i
    rw [aux, hr, sq, hr]
    rfl

end Hqq17.Circuit

end

-- Rational.Integer.Layout
section

/-!
Uniform finite incidence data for the arithmetic reduction. The only
row depending directly on the given input is the distinguished raw
input. Each raw row has its own modulus, so there is no requirement that
all dyadic row depths coincide. The proof works for signed inputs as well.
Source: Sun--Xie, Hexagon 2612.00568v1, Theorem 6.1 and Proposition 7.1.
-/

namespace Hqq17.Circuit

variable {n : ℕ}

abbrev Row (n m : ℕ) := Unit ⊕ Fin n ⊕ Fin n ⊕ Fin m × Slot

section

variable {m : ℕ}

def base : Row n m := .inl ()
def raw (i : Fin n) : Row n m := .inr (.inl i)
def main (i : Fin n) : Row n m := .inr (.inr (.inl i))
def slot (j : Fin m) (u : Slot) : Row n m := .inr (.inr (.inr (j,u)))

def gateValues (D : ℤ) (z : Fin n → ℤ) : Gate (Fin n) → Slot → ℤ
  | .mul i j _ => mulValues D (z i) (z j)
  | .add i j _ => fun _ => 1+2*D*(z i+z j)
  | .const _ _ => fun _ => 1

def gateBlock (D : ℤ) (l : Fin m) : Gate (Fin n) → List (Request (Row n m))
  | .const i c => [direct (main i) base base 1 (-(promote D c)) 0]
  | .add i j k =>
    [direct (slot l (.inl 0)) (main i) (main j) 2 (-1) (-1),
     direct (slot l (.inl 0)) (main k) base 2 (-1) (-1)]
  | .mul i j k => mulBlock base (main i) (main j) (main k) (slot l) (4*D)

def circuit (D : ℤ) (q : Fin n → ℤ) (gs : Fin m → Gate (Fin n)) :=
  ((List.finRange n).map fun i : Fin n =>
    direct (main i : Row n m) (raw i) base (q i) (-(4*D)) (4*D-q i)) ++
  ((List.finRange m).flatMap fun l => gateBlock D l (gs l))

def fill (D : ℤ) (q z : Fin n → ℤ) (gs : Fin m → Gate (Fin n)) : Row n m → ℤ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun i => 1 + q i * z i)
    (Sum.elim (fun i => promote D (z i)) (fun u => gateValues D z (gs u.1) u.2)))

def regular (D : ℤ) (q : Fin n → ℤ) : Row n m → ℤ :=
  Sum.elim (fun _ => D) (Sum.elim q (fun _ => D))

theorem fill_good (D : ℤ) (q z : Fin n → ℤ) (gs : Fin m → Gate (Fin n)) (i : Row n m) :
    good (regular D q i) (fill D q z gs i) := by
  rcases i with ⟨⟩ | i | i | ⟨l,u⟩
  · exact good.of_form 0 (by change (1:ℤ) = 1 + D*0; ring)
  · exact good.of_form (z i) (by rfl)
  · exact good.of_form (4*z i) (by change 1+4*D*z i = 1 + D*(4*z i); ring)
  · change good D (gateValues D z (gs l) u)
    cases gs l with
    | const _ _ => exact good.of_form 0 (by simp [gateValues])
    | add i j _ =>
      exact good.of_form (2*(z i+z j)) (by simp only [gateValues]; ring)
    | mul i j _ => exact mul_good D (z i) (z j) u

theorem gateBlock_sound {D : ℤ} (hd : 1 < D) (g : Gate (Fin n))
    (v : Row n m → ℤ) (ho : v base = 1) (l : Fin m) (z : Fin n → ℤ)
    (hm : ∀ i, v (main i) = promote D (z i))
    (h : ∀ r ∈ gateBlock D l g, r.holds v) : g.holds z := by
  have hn : 4*D ≠ 0 := by omega
  cases g with
  | const i c =>
    simp [gateBlock, direct, Request.holds, ho, hm, promote] at h
    apply mul_left_cancel₀ hn
    linarith
  | add i j k =>
    simp [gateBlock, direct, Request.holds, ho, hm, promote] at h
    apply mul_left_cancel₀ hn
    obtain ⟨h₁,h₂⟩ := h
    linarith
  | mul i j k =>
    exact mul_sound hd base (main i) (main j) (main k) (slot l) v ho
      (z i) (z j) (z k) (hm i) (hm j) (hm k) h

theorem gateBlock_complete {D : ℤ} (hd : 1 < D) (q z : Fin n → ℤ)
    (gs : Fin m → Gate (Fin n)) (l : Fin m) (h : (gs l).holds z) :
    ∀ r ∈ gateBlock D l (gs l), r.holds (fill D q z gs) := by
  cases hg : gs l with
  | const i c =>
    rw [hg] at h
    change z i = c at h
    simp [gateBlock, direct, Request.holds, fill, main, base, h]
  | add i j k =>
    rw [hg] at h
    change z i + z j = z k at h
    simp [gateBlock, direct, Request.holds, fill, slot, main, base, hg, gateValues, promote]
    rw [← h]
    constructor <;> ring
  | mul i j k =>
    rw [hg] at h
    change z i*z j = z k at h
    exact mul_complete hd base (main i) (main j) (main k) (slot l) (fill D q z gs) rfl
      (z i) (z j) rfl rfl (by rw [h]; rfl) (fun u => by
        change gateValues D z (gs l) u = _
        rw [hg]
        rfl)

theorem circuit_spec {D : ℤ} (hd : 1 < D) {q : Fin n → ℤ} (hq : ∀ i, q i ≠ 0)
    (gs : Fin m → Gate (Fin n)) (e : ℤ) (input : Fin n)
    (ok : (Row n m → ℤ) → Prop)
    (forward : ∀ v, (∀ i, good (regular D q i) (v i)) → ok v)
    (backward : ∀ v, ok v → ∀ i, good (q i) (v (raw i))) :
    (∃ z : Fin n → ℤ, z input = e ∧ ∀ l, (gs l).holds z) ↔
    ∃ v : Row n m → ℤ, v base = 1 ∧ v (raw input) = 1+q input*e ∧
      ok v ∧
      ∀ r ∈ circuit D q gs, r.holds v := by
  have split (v : Row n m → ℤ) (ho : v base = 1) :
      (∀ r ∈ circuit D q gs, r.holds v) ↔
      (∀ i, q i * v (main i) + -(4*D) * v (raw i) + (4*D-q i) * 1 = 0) ∧
      (∀ l, ∀ r ∈ gateBlock D l (gs l), r.holds v) := by
    simp only [circuit, List.forall_mem_append, List.forall_mem_map, List.mem_flatMap,
      List.mem_finRange, true_implies, true_and, forall_exists_index,
      direct, Request.holds, Bool.false_eq_true, ite_false, ho]
    exact and_congr_right (fun _ => ⟨fun h l r hr => h r l hr, fun h r l hr => h l r hr⟩)
  constructor
  · rintro ⟨z, h, hg⟩
    refine ⟨fill D q z gs, rfl, by rw [← h]; rfl, forward _ (fill_good _ _ _ _),
      (split _ rfl).mpr ?_⟩
    refine ⟨fun i => ?_, fun l => gateBlock_complete hd q z gs l (hg l)⟩
    change q i * (1+4*D*z i) + -(4*D) * (1+q i*z i) + (4*D-q i)*1 = 0
    ring
  · rintro ⟨v, ho, he, hv, h⟩
    obtain ⟨hl, hg⟩ := (split v ho).mp h
    have hw (i : Fin n) : ∃ z : ℤ, v (raw i) = 1+q i*z := by
      obtain ⟨z, hz⟩ := backward v hv i
      change v (raw i) - 1 = q i*z at hz
      exact ⟨z, by linarith⟩
    choose z hz using hw
    have hm (i : Fin n) : v (main i) = promote D (z i) := by
      have hi := hl i
      rw [hz i] at hi
      apply mul_left_cancel₀ (hq i)
      unfold promote
      linear_combination hi
    refine ⟨z, ?_, fun l => gateBlock_sound hd _ v ho l z hm (hg l)⟩
    apply mul_left_cancel₀ (hq input)
    linarith [hz input]

end

/-- The geometry of the circuit is fixed. The depth moduli and the promotion
step may be chosen later, and the argument works for every such choice. -/
theorem halts_requests :
    ∃ (n m : ℕ) (input : Fin n) (gs : Fin m → Gate (Fin n)),
    ∀ (D : ℤ) (q : Fin n → ℤ), 1 < D → (∀ i, q i ≠ 0) →
    ∀ ok : (Row n m → ℤ) → Prop,
    (∀ v, (∀ i, good (regular D q i) (v i)) → ok v) →
    (∀ v, ok v → ∀ i, good (q i) (v (raw i))) →
    ∀ e, Halts e ↔ ∃ v : Row n m → ℤ, v base = 1 ∧
      v (raw input) = 1+q input*(e:ℤ) ∧
      ok v ∧ ∀ r ∈ circuit D q gs, r.holds v := by
  obtain ⟨n, input, gs, h⟩ := halts_gates
  refine ⟨n, gs.length, input, gs.get, fun D q hd hq ok hf hb e => ?_⟩
  rw [h e, ← circuit_spec hd hq gs.get (e:ℤ) input ok hf hb]
  simp only [List.forall_mem_iff_get]

end Hqq17.Circuit

end

-- Rational.Integer.Output
section

/-!
Conversion of an integral two-root presentation to the mixed source.
Coefficient parameters, including any fixed denominators cleared in the
window, must be primitive recursive *before* choosing the three inputs.
-/

namespace Hqq17

open MvPolynomial Terminal

structure Presentation (ι : Type) where
  f : MvPolynomial (ι ⊕ Fin 3) ℤ
  sign : MvPolynomial (ι ⊕ Fin 3) ℤ × MvPolynomial (ι ⊕ Fin 3) ℤ
  g : MvPolynomial (ι ⊕ Fin 3) ℤ × MvPolynomial (ι ⊕ Fin 3) ℤ
  tests : List (Test (MvPolynomial (ι ⊕ Fin 3) ℤ))

namespace Presentation

variable {ι : Type}

noncomputable def data (p : Presentation ι) := pack p.f p.sign p.g p.tests

/-- Exactly the side conditions of the integral terminal elimination. -/
def Regular (p : Presentation ι) (θ : ι → ℤ) : Prop :=
  ∀ h x l : ℤ, let φ := eval (Sum.elim θ ![h,x,l])
    1 ≤ φ p.f ∧ φ p.data.d ≠ 0 ∧
    ∀ y : ℤ, y^2 = φ p.f → separated y (p.tests.map (testMap φ))

def Accepts (p : Presentation ι) (θ : ι → ℤ) : Prop :=
  ∃ h x l : ℤ, let φ := eval (Sum.elim θ ![h,x,l])
    ∃ y w : ℤ, y^2 = φ p.f ∧ w^2 = lin (pairMap φ p.g) y ∧
    0 ≤ lin (pairMap φ p.sign) y ∧ ∀ u ∈ p.tests, valid y w (testMap φ u)

theorem spec (p : Presentation ι) (θ : ι → ℤ) (hp : p.Regular θ) :
    p.Accepts θ ↔ ∃ h x l : ℤ, ∃ t : ℕ,
      eval (Sum.elim θ ![h,x,l,(t:ℤ)]) (polynomial p.data) = 0 := by
  refine exists_congr fun h => exists_congr fun x => exists_congr fun l => ?_
  let φ := eval (Sum.elim θ ![h,x,l])
  obtain ⟨hf,hd,hc⟩ := hp h x l
  have hd' : (p.data.map φ).d ≠ 0 := hd
  rw [polynomial_spec p.data θ h x l hf hd]
  change _ ↔ (p.data.map φ).accepts
  rw [data,map_pack] at hd' ⊢
  rw [pack_spec _ _ _ _ hd' hc]
  simp only [List.forall_mem_map,φ]

end Presentation

/-- The two inclusions distinguish the congruences needed for constructing
a scale from those actually recovered on an arbitrary integral branch. -/
def WindowRealization : Prop :=
  ∀ (n m : ℕ) (input : Fin n) (gs : Fin m → Circuit.Gate (Fin n)),
    ∃ (D : ℤ) (q : Fin n → ℤ) (ι : Type) (p : Presentation ι) (a : ℕ → ι → ℤ),
    1 < D ∧ (∀ i, q i ≠ 0) ∧ (∀ i, Primrec (fun e => a e i)) ∧
    (∀ e, p.Regular (a e)) ∧
    ∀ e : ℕ,
      let rows := fun (v : Circuit.Row n m → ℤ) =>
        v Circuit.base = 1 ∧ v (Circuit.raw input) = 1+q input*(e:ℤ) ∧
        ∀ r ∈ Circuit.circuit D q gs, r.holds v
      (∀ v, rows v → (∀ i, Circuit.good (Circuit.regular D q i) (v i)) → p.Accepts (a e)) ∧
      (p.Accepts (a e) → ∃ v, rows v ∧ ∀ i, Circuit.good (q i) (v (Circuit.raw i)))

theorem mixed_source_of_window (hw : WindowRealization) :
    ∃ (ι : Type) (P : MvPolynomial (ι ⊕ Fin 4) ℤ) (a : ℕ → ι → ℤ),
      (∀ i, Primrec (fun e => a e i)) ∧ ∀ e, Halts e ↔
      ∃ h x l : ℤ, ∃ t : ℕ, eval (Sum.elim (a e) ![h,x,l,(t:ℤ)]) P = 0 := by
  obtain ⟨n,m,input,gs,hs⟩ := Circuit.halts_requests
  obtain ⟨D,q,ι,p,a,hd,hq,ha,hp,h⟩ := hw n m input gs
  refine ⟨ι, polynomial p.data, a, ha, fun e => ?_⟩
  rw [← p.spec _ (hp e)]
  constructor
  · intro he
    obtain ⟨v,hb,hi,hv,hr⟩ := (hs D q hd hq
      (fun v => ∀ i, Circuit.good (Circuit.regular D q i) (v i))
      (fun _ hv => hv) (fun _ hv i => hv (Circuit.raw i)) e).mp he
    exact (h e).1 v ⟨hb,hi,hr⟩ hv
  · intro he
    obtain ⟨v,⟨hb,hi,hr⟩,hv⟩ := (h e).2 he
    exact (hs D q hd hq (fun v => ∀ i, Circuit.good (q i) (v (Circuit.raw i)))
      (fun _ ht i => ht (Circuit.raw i)) (fun _ ht => ht) e).mpr ⟨v,hb,hi,hv,hr⟩

end Hqq17

end

-- Rational.Integer.Translation
section

/-!
A fixed-degree input binding for the normalized arithmetic of Sun--Xie,
Hexagon 2612.00568v1, §§6--7. This is a variant of the arithmetic step.

Use two points on the same reciprocal conic. The first triple is the
ordinary square triple at x with gauge g. Translate the three entries
by b times the square triple at the given input c. The translated
triple is on the conic precisely when x = c. In particular no exponent
of a variable needs to depend on the input. On a true branch all new
reciprocal operands have gauge g+b, so the scale needs two affine
factors g, g+b and constant factors from the normalized rows.
-/

namespace Hqq17.Circuit

def conic (M u v w : ℤ) := v*w-u*w-2*M*u*v

def ordinate (M x : ℤ) : Fin 3 → ℤ := ![x-M, x+M, x^2-M^2]

def onConic (M : ℤ) (t : Fin 3 → ℤ) := conic M (t 0) (t 1) (t 2) = 0

theorem conic_translate (M x c g b : ℤ) :
    conic M (g*(x-M)+b*(c-M)) (g*(x+M)+b*(c+M))
      (g*(x^2-M^2)+b*(c^2-M^2)) = 2*M*g*b*(x-c)^2 := by
  unfold conic
  ring

theorem onConic_iff {M g b : ℤ} (hm : M ≠ 0) (hg : g ≠ 0) (hb : b ≠ 0)
    (x c : ℤ) :
    onConic M (fun i => g*ordinate M x i + b*ordinate M c i) ↔ x = c := by
  change conic M (g*(x-M)+b*(c-M)) (g*(x+M)+b*(c+M))
      (g*(x^2-M^2)+b*(c^2-M^2)) = 0 ↔ _
  have hn : 2*M*g*b ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hm) hg) hb
  rw [conic_translate, mul_eq_zero, or_iff_right hn, sq_eq_zero_iff, sub_eq_zero]

theorem projective_square {M g x w : ℤ} (hm : M ≠ 0) :
    conic M (x-M*g) (x+M*g) w = 0 ↔ g*w = x^2-M^2*g^2 := by
  have he : conic M (x-M*g) (x+M*g) w = 2*M*(g*w-(x^2-M^2*g^2)) := by
    unfold conic
    ring
  rw [he, mul_eq_zero, or_iff_right (mul_ne_zero (by decide : (2:ℤ) ≠ 0) hm),sub_eq_zero]

/-- Even an unnormalized phase x can be read by the pair of reciprocal
tests. No divisibility by g is needed as a prior condition here. -/
theorem bind_iff {M g b : ℤ} (hm : M ≠ 0) (hg : g ≠ 0) (hb : b ≠ 0)
    (x c w : ℤ) :
    (conic M (x-M*g) (x+M*g) w = 0 ∧
      conic M (x-M*g+b*(c-M)) (x+M*g+b*(c+M)) (w+b*(c^2-M^2)) = 0) ↔
      x = g*c ∧ w = g*(c^2-M^2) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have h := (projective_square hm).mp h₁
    have hh : b*(x-g*c)^2 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ) ≠ 0) hm)
      unfold conic at h₁ h₂
      linear_combination g*h₂ - (g+b)*h₁
    rw [mul_eq_zero,or_iff_right hb,sq_eq_zero_iff,sub_eq_zero] at hh
    refine ⟨hh,mul_left_cancel₀ hg ?_⟩
    rw [h,hh]
    ring
  · rintro ⟨rfl,rfl⟩
    unfold conic
    constructor <;> ring

/-- The marked operands for the extra reciprocal equation occupy three
earlier rows, with their translates added after them. -/
abbrev Ext (σ : Type) := σ ⊕ Fin 3 ⊕ Fin 3

variable {σ : Type}

def original (i : σ) : Ext σ := .inl i
def first (i : Fin 3) : Ext σ := .inr (.inl i)
def second (i : Fin 3) : Ext σ := .inr (.inr i)

def Request.rename {τ : Type} (f : σ → τ) (r : Request σ) : Request τ :=
  ⟨r.reciprocal,f r.i,f r.j,f r.k,r.a,r.b,r.c⟩

theorem Request.holds_rename {τ : Type} (f : σ → τ) (r : Request σ) (v : τ → ℤ) :
    (r.rename f).holds v ↔ r.holds (v ∘ f) := Iff.rfl

/-- The extra six rows take two direct requests and two inverse requests.
Their incidence and coefficients are independent of the given input. -/
def translatedRequests (o x : σ) (M : ℤ) (rs : List (Request σ)) :=
  rs.map (Request.rename original) ++
  [direct (first 0) (original x) (original o) 1 (-1) M,
   direct (first 1) (original x) (original o) 1 (-1) (-M),
   inverse (first 0) (first 1) (first 2) 1 (-1) (-(2*M)),
   inverse (second 0) (second 1) (second 2) 1 (-1) (-(2*M))]

def translated (v : σ → ℤ) (x : σ) (M g b : ℤ) : Ext σ → ℤ :=
  Sum.elim (fun i => g*v i) (Sum.elim (fun i => g*ordinate M (v x) i)
    (fun i => (g+b)*ordinate M (v x) i))

def offsets (M b c : ℤ) (v : Ext σ → ℤ) : Prop :=
  ∀ i, v (second i) = v (first i) + b*ordinate M c i

theorem scaled_request (r : Request σ) (g : ℤ) (hg : g ≠ 0) (v : σ → ℤ) :
    r.holds (fun i => g*v i) ↔ r.holds v := by
  unfold Request.holds
  split
  · rw [show r.a*(g*v r.j)*(g*v r.k) + r.b*(g*v r.i)*(g*v r.k) +
        r.c*(g*v r.i)*(g*v r.j) =
        g^2*(r.a*v r.j*v r.k+r.b*v r.i*v r.k+r.c*v r.i*v r.j) by ring,
        mul_eq_zero, or_iff_right (pow_ne_zero 2 hg)]
  · rw [show r.a*(g*v r.i)+r.b*(g*v r.j)+r.c*(g*v r.k) =
        g*(r.a*v r.i+r.b*v r.j+r.c*v r.k) by ring, mul_eq_zero, or_iff_right hg]

theorem translated_spec {M g b : ℤ} (hm : M ≠ 0) (hg : g ≠ 0) (hb : b ≠ 0)
    (o x : σ) (rs : List (Request σ)) (c : ℤ) (v : σ → ℤ) (ho : v o = 1)
    (w : Ext σ → ℤ) (hw : ∀ i, w (original i) = g*v i) (ht : offsets M b c w) :
    (∀ r ∈ translatedRequests o x M rs, r.holds w) ↔
    (∀ r ∈ rs, r.holds v) ∧ v x = c ∧ w = translated v x M g b := by
  have he : w ∘ original = fun i => g*v i := funext hw
  simp only [translatedRequests, List.forall_mem_append, List.forall_mem_map,
    Request.holds_rename, he, scaled_request _ g hg, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  refine and_congr_right fun _ => ?_
  simp only [direct,inverse,Request.holds,Bool.false_eq_true,ite_false,ite_true,hw,ho,mul_one]
  constructor
  · rintro ⟨h₀,h₁,h₂,h₃⟩
    have e₀ : w (first 0) = g*v x-M*g := by linarith
    have e₁ : w (first 1) = g*v x+M*g := by linarith
    have ec := bind_iff hm hg hb (g*v x) c (w (first 2))
    rw [← e₀,← e₁] at ec
    obtain ⟨hxc,hz⟩ := ec.mp (by
      unfold conic
      rw [ht 0,ht 1,ht 2] at h₃
      change _ ∧ (w (first 1) + b*ordinate M c 1)*(w (first 2) + b*ordinate M c 2) -
        (w (first 0) + b*ordinate M c 0)*(w (first 2) + b*ordinate M c 2) -
        2*M*(w (first 0) + b*ordinate M c 0)*(w (first 1) + b*ordinate M c 1) = 0
      constructor <;> linarith)
    have hx := mul_left_cancel₀ hg hxc
    have hf (i : Fin 3) : w (first i) = g*ordinate M (v x) i := by
      fin_cases i
      · change w (first 0) = g*(v x-M)
        rw [e₀]
        ring
      · change w (first 1) = g*(v x+M)
        rw [e₁]
        ring
      · rw [hx]
        exact hz
    refine ⟨hx,funext fun i => ?_⟩
    rcases i with i | i | i
    · exact hw i
    · exact hf i
    · change w (second i) = (g+b)*ordinate M (v x) i
      rw [ht,hf,hx,add_mul]
  · rintro ⟨_,rfl⟩
    have h₀ (i : Fin 3) : translated v x M g b (first i) = g*ordinate M (v x) i := rfl
    have h₁ (i : Fin 3) : translated v x M g b (second i) =
        (g+b)*ordinate M (v x) i := rfl
    simp only [h₀,h₁,show ordinate M (v x) 0 = v x-M from rfl,
      show ordinate M (v x) 1 = v x+M from rfl,
      show ordinate M (v x) 2 = v x^2-M^2 from rfl]
    repeat' first | apply And.intro | ring

theorem translated_complete {M g b : ℤ} (hm : M ≠ 0) (hg : g ≠ 0) (hb : b ≠ 0)
    (o x : σ) (rs : List (Request σ)) (v : σ → ℤ) (ho : v o = 1)
    (hr : ∀ r ∈ rs, r.holds v) :
    offsets M b (v x) (translated v x M g b) ∧
    ∀ r ∈ translatedRequests o x M rs, r.holds (translated v x M g b) := by
  have ht : offsets M b (v x) (translated v x M g b) :=
    fun i => add_mul g b (ordinate M (v x) i)
  exact ⟨ht, (translated_spec hm hg hb o x rs (v x) v ho _ (fun _ => rfl) ht).mpr
    ⟨hr,rfl,rfl⟩⟩

end Hqq17.Circuit

end

-- Rational.Integer.Phases
section

/-!
The integer arithmetic required of the phases in a fixed template.
All coefficients in the ternary test list are fixed. Only three additive
offsets depend on the given input. Normalizing by g is required on
the original rows, not on the translated triples.
-/

namespace Hqq17.Circuit

variable {n m : ℕ}

theorem main_iff {D : ℤ} (hd : 1 < D) {q : Fin n → ℤ} (hq : ∀ i, q i ≠ 0)
    {gs : Fin m → Gate (Fin n)} (v : Row n m → ℤ) (ho : v base = 1)
    (hr : ∀ r ∈ circuit D q gs, r.holds v) (i : Fin n) (e : ℤ) :
    v (main i) = promote D e ↔ v (raw i) = 1 + q i*e := by
  have h := hr (direct (main i) (raw i) base (q i) (-(4*D)) (4*D-q i))
    (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
  simp only [direct,Request.holds,Bool.false_eq_true,ite_false,ho] at h
  unfold promote
  constructor
  · intro hi
    apply mul_left_cancel₀ (show 4*D ≠ 0 by omega)
    linear_combination q i*hi - h
  · intro hi
    apply mul_left_cancel₀ (hq i)
    linear_combination h + 4*D*hi

/-- Residue information obtained from the phase classes of g and w. -/
def normalized (q : Fin n → ℤ) (g : ℤ) (w : Ext (Row n m) → ℤ) :=
  w (original base) = g ∧ (∀ i, g ∣ w (original i)) ∧
  ∀ i, good (q i) g ∧ good (q i) (w (original (raw i)))

theorem extract {q : Fin n → ℤ} {g : ℤ} (hg : g ≠ 0)
    {w : Ext (Row n m) → ℤ} (hn : normalized q g w) :
    ∃ v : Row n m → ℤ, v base = 1 ∧ (∀ i, good (q i) (v (raw i))) ∧
      ∀ i, w (original i) = g*v i := by
  obtain ⟨ho,hd,hq⟩ := hn
  choose v hv using hd
  refine ⟨v, mul_left_cancel₀ hg (by rw [← hv,ho,mul_one]), fun i => ?_, hv⟩
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hq i
  rw [hv] at hb
  exact ⟨b-a*v (raw i), by linear_combination hb - v (raw i)*ha⟩

def phaseRequests (D : ℤ) (q : Fin n → ℤ) (input : Fin n)
    (gs : Fin m → Gate (Fin n)) :=
  translatedRequests base (main input) (4*D) (circuit D q gs)

/-- This list membership formulation is uniform in the input. -/
def feasible (D b : ℤ) (q : Fin n → ℤ) (input : Fin n)
    (gs : Fin m → Gate (Fin n)) (e g : ℤ) (w : Ext (Row n m) → ℤ) :=
  normalized q g w ∧ offsets (4*D) b (promote D e) w ∧
  ∀ r ∈ phaseRequests D q input gs, r.holds w

theorem phases_complete {D g b : ℤ} (hd : 1 < D) (hg : g ≠ 0) (hb : b ≠ 0)
    {q : Fin n → ℤ} (hq : ∀ i, q i ≠ 0) (hc : ∀ i, good (q i) g)
    {input : Fin n} {gs : Fin m → Gate (Fin n)} {e : ℤ} {v : Row n m → ℤ}
    (ho : v base = 1) (hi : v (raw input) = 1+q input*e)
    (hv : ∀ i, good (q i) (v (raw i))) (hr : ∀ r ∈ circuit D q gs, r.holds v) :
    feasible D b q input gs e g (translated v (main input) (4*D) g b) := by
  obtain ⟨ht,hr'⟩ := translated_complete (show 4*D ≠ 0 by omega) hg hb
    base (main input) (circuit D q gs) v ho hr
  rw [(main_iff hd hq v ho hr input e).mpr hi] at ht
  refine ⟨⟨?_,fun i => ⟨v i,rfl⟩,fun i => ⟨hc i,?_⟩⟩,ht,hr'⟩
  · change g*v base = g
    rw [ho,mul_one]
  · obtain ⟨a,ha⟩ := hc i
    obtain ⟨z,hz⟩ := hv i
    refine ⟨a+g*z,?_⟩
    change g*v (raw i)-1 = _
    linear_combination ha + g*hz

theorem phases_sound {D g b : ℤ} (hd : 1 < D) (hg : g ≠ 0) (hb : b ≠ 0)
    {q : Fin n → ℤ} (hq : ∀ i, q i ≠ 0)
    {input : Fin n} {gs : Fin m → Gate (Fin n)} {e : ℤ} {w : Ext (Row n m) → ℤ}
    (h : feasible D b q input gs e g w) :
    ∃ v : Row n m → ℤ, v base = 1 ∧ v (raw input) = 1+q input*e ∧
      (∀ i, good (q i) (v (raw i))) ∧ (∀ r ∈ circuit D q gs, r.holds v) ∧
      w = translated v (main input) (4*D) g b := by
  obtain ⟨hn,ht,hr⟩ := h
  obtain ⟨v,ho,hv,hw⟩ := extract hg hn
  obtain ⟨hr',hi,he⟩ := (translated_spec (show 4*D ≠ 0 by omega) hg hb
    base (main input) (circuit D q gs) (promote D e) v ho w hw ht).mp hr
  exact ⟨v,ho,(main_iff hd hq v ho hr' input e).mp hi,hv,hr',he⟩

/-- Unconditional fixed-incidence normal form. The cofinal choice of g
can be made after the normalized values have been chosen. -/
theorem halts_phases :
    ∃ (n m : ℕ) (input : Fin n) (gs : Fin m → Gate (Fin n)),
    ∀ (D b : ℤ) (q : Fin n → ℤ), 1 < D → b ≠ 0 → (∀ i, q i ≠ 0) →
    ∀ e : ℕ,
    (Halts e → ∃ v : Row n m → ℤ, (∀ i, good (regular D q i) (v i)) ∧
      ∀ g : ℤ, g ≠ 0 → (∀ i, good (q i) g) →
        feasible D b q input gs e g (translated v (main input) (4*D) g b)) ∧
    (∀ (g : ℤ) (w : Ext (Row n m) → ℤ), g ≠ 0 → feasible D b q input gs e g w → Halts e) := by
  obtain ⟨n,m,input,gs,hs⟩ := halts_requests
  refine ⟨n,m,input,gs,fun D b q hd hb hq e => ⟨?_,?_⟩⟩
  · intro he
    obtain ⟨v,ho,hi,hv,hr⟩ := (hs D q hd hq
      (fun v => ∀ i, good (regular D q i) (v i))
      (fun _ h => h) (fun _ h i => h (raw i)) e).mp he
    exact ⟨v,hv,fun _ hg hc => phases_complete hd hg hb hq hc ho hi
      (fun i => hv (raw i)) hr⟩
  · intro g w hg h
    obtain ⟨v,ho,hi,hv,hr,_⟩ := phases_sound hd hg hb hq h
    exact (hs D q hd hq (fun v => ∀ i, good (q i) (v (raw i)))
      (fun _ h i => h (raw i)) (fun _ h => h) e).mpr ⟨v,ho,hi,hv,hr⟩

end Hqq17.Circuit

end

-- Rational.Integer.Parameters
section

/-!
Fixed-degree implementation of the translated input bindings. The six
parameter coordinates consist of two signed Lucas values for each of
the three translations. The shifts may have either sign.
-/

namespace Hqq17.Lucas

open Primrec

theorem primrec_nat_pair (A : ℤ) : Primrec (fun n : ℕ => (T A n, D A n)) := by
  let step := fun (_ : ℕ) (p : ℤ × ℤ) => (p.1*A+delta A*p.2, p.1+p.2*A)
  have h₁ : Primrec (fun p : ℕ × ℤ × ℤ => p.2.1) := fst.comp snd
  have h₂ : Primrec (fun p : ℕ × ℤ × ℤ => p.2.2) := snd.comp snd
  have hs : Primrec₂ step :=
    (hqqE_prim_add.comp (hqqE_prim_mul.comp h₁ (const A))
      (hqqE_prim_mul.comp (const (delta A)) h₂)).pair
        (hqqE_prim_add.comp h₁ (hqqE_prim_mul.comp h₂ (const A)))
  refine (nat_rec₁ ((1:ℤ),(0:ℤ)) hs).of_eq ?_
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    change step n (Nat.rec ((1:ℤ),(0:ℤ)) step n) = _
    rw [ih,Nat.cast_succ,T_add,D_add,T_one,D_one]
    simp [step]

theorem primrec_pair (A : ℤ) : Primrec (fun n : ℤ => (T A n, D A n)) := by
  have hu := (primrec_nat_pair A).comp hqqE_prim_pos
  have hv := (primrec_nat_pair A).comp hqqE_prim_neg
  have hn := hqqE_prim_mul.comp (const (-1 : ℤ)) (snd.comp hv)
  have ht := hqqE_prim_add.comp
    (hqqE_prim_mul.comp (fst.comp hu) (fst.comp hv))
    (hqqE_prim_mul.comp (hqqE_prim_mul.comp (const (delta A)) (snd.comp hu)) hn)
  have hd := hqqE_prim_add.comp (hqqE_prim_mul.comp (fst.comp hu) hn)
    (hqqE_prim_mul.comp (snd.comp hu) (fst.comp hv))
  refine (ht.pair hd).of_eq fun n => ?_
  simp only [neg_one_mul]
  have he : (n.toNat : ℤ) + -((-n).toNat:ℤ) = n := Int.toNat_sub_toNat_neg n
  have he' := congrArg (fun k => (T A k,D A k)) he
  simp only [T_add,D_add,T_neg,D_neg] at he'
  simpa only [neg_one_mul] using he'

end Hqq17.Lucas

namespace Hqq17.Circuit

open Primrec Lucas

def shift (d b : ℤ) (e : ℕ) (i : Fin 3) := b * ordinate (4*d) (promote d e) i

theorem shift_primrec (d b : ℤ) (i : Fin 3) : Primrec (fun e : ℕ => shift d b e i) := by
  have hc : Primrec (fun e : ℕ => promote d e) :=
    hqqE_prim_add.comp (const 1) (hqqE_prim_mul.comp (const (4*d)) hqqE_prim_cast)
  apply hqqE_prim_mul.comp (const b)
  fin_cases i
  · exact hqqE_prim_add.comp hc (const (-(4*d)))
  · exact hqqE_prim_add.comp hc (const (4*d))
  · exact (hqqE_prim_add.comp (hqqE_prim_mul.comp hc hc) (const (-(4*d)^2))).of_eq
      fun e => by
        change _ = (promote d e)^2-(4*d)^2
        simp only [pow_two,sub_eq_add_neg]

def coefficients (A d b : ℤ) (e : ℕ) (j : Fin 3 × Bool) :=
  if j.2 then T A (shift d b e j.1) else D A (shift d b e j.1)

theorem coefficients_primrec (A d b : ℤ) (j : Fin 3 × Bool) :
    Primrec (fun e => coefficients A d b e j) := by
  rcases j with ⟨i,h⟩
  have hp := (primrec_pair A).comp (shift_primrec d b i)
  cases h
  · exact snd.comp hp
  · exact fst.comp hp

/-- The coefficient of the variable ordinate and that of the half-trace
for each translation. -/
theorem shifted_read (A d b : ℤ) (e : ℕ) (i : Fin 3) (r : ℤ) :
    D A (r+shift d b e i) = T A r*coefficients A d b e (i,false) +
        D A r*coefficients A d b e (i,true) :=
  D_add _ _ _

end Hqq17.Circuit

end

-- Rational.Integer.Binding
section

/-!
Direct constant input port. In place of a variable exponent of a
polynomial expression, put the given coefficient T_A(2c) into the
fast base at three mixed supports. Each corresponding row is a copy
of g. Read the target x using the ordinary measurement with weight one,
so E is congruent to G D_A(x). Then G²(W-1)-2Δ E² is linear in the
second square root W. The three tests force x = g c in the outer box.

This is an alternative to the translated conic. Only multiples of g
are needed on the actual rows, so the scale has the linear factor g,
with no extra translated factor. See Sun--Xie, Hexagon 2612.00568v1,
§§4--6 for the mixed product and scale techniques.
-/

namespace Hqq17

open Lucas Window Circuit MvPolynomial

namespace Binding

def coefficient (A d : ℤ) (e : ℕ) (_ : Unit) := T A (2*promote d e)

theorem primitive (A d : ℤ) (i : Unit) : Primrec (fun e => coefficient A d e i) := by
  have hp : Primrec (fun e : ℕ => promote d e) :=
    hqqE_prim_add.comp (Primrec.const 1)
      (hqqE_prim_mul.comp (Primrec.const (4*d)) hqqE_prim_cast)
  exact Primrec.fst.comp ((primrec_pair A).comp (hqqE_prim_mul.comp (Primrec.const 2) hp))

theorem input_mod (d : ℤ) (e : ℕ) : promote d e ≡ 1 [ZMOD 4] :=
  Int.modEq_iff_dvd.mpr ⟨-d*e,by unfold promote; ring⟩

theorem input_bound {A : ℕ} (ha : 1 < A) {s d : ℤ} {e : ℕ}
    (h : coefficient A d e () ≤ D A s) : 2*|promote d e| < |s| := by
  let c := promote d e
  have hT (u : ℤ) : T A u.natAbs = T A u := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu,T_neg]
  have hm : StrictMono (fun i : ℕ => T A i) := by
    intro i j hij
    change T A i < T A j
    rw [(nat_pair ha i).1,(nat_pair ha j).1]
    exact_mod_cast Pell.strictMono_x ha hij
  have he : (2*c).natAbs < s.natAbs := by
    apply hm.lt_iff_lt.mp
    change T A (2*c).natAbs < T A s.natAbs
    rw [hT,hT]
    exact h.trans_lt (D_lt_T ha s)
  rw [Int.natAbs_mul] at he
  rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs]
  exact_mod_cast he

/-- Interpolation of the constant support value, with G the multiplier
of the measurement E. -/
theorem set_base {A b G J K c : ℤ} (hj : J*(b*G) ≡ 1 [ZMOD K]) :
    A+b*G*boosted K (J*(T A (2*c)-A)) ≡ T A (2*c) [ZMOD K] := by
  let Y := J*(T A (2*c)-A)
  have hb : boosted K Y ≡ Y [ZMOD K] :=
    Int.modEq_iff_dvd.mpr ⟨-(Y^2+1),by unfold boosted; ring⟩
  refine ((hb.mul_left (b*G)).add_left A).trans ?_
  unfold Y
  rw [show b*G*(J*(T A (2*c)-A)) = J*(b*G)*(T A (2*c)-A) by ring]
  refine ((hj.mul_right (T A (2*c)-A)).add_left A).trans ?_
  exact Int.modEq_iff_dvd.mpr ⟨0,by ring⟩

def test (A G E W : ℤ) := G^2*(W-1)-2*delta A*E^2

theorem read {A : ℕ} (ha : 1 < A) {j F m g c x G E : ℤ}
    (hj : j ≠ 0) (hj₂ : 2 ∣ j) (hm : m ≡ g [ZMOD 4*j])
    (hg : g ≡ 1 [ZMOD 4]) (hc : c ≡ 1 [ZMOD 4]) (hx : x ≡ 1 [ZMOD 4])
    (hf : F ≡ T A (2*c) [ZMOD T A j])
    (hu : IsCoprime (T A j) G) (he : E ≡ G*D A x [ZMOD T A j]) :
    T A j ∣ test A G E (T F m) ↔ 2*j ∣ g*c-x := by
  have ht : T A (2*x) = 1+2*delta A*D A x^2 := by
    rw [T_double]
    linear_combination 2*pell A x
  have hr : test A G E (T F m) ≡ G^2*(T F m-T A (2*x)) [ZMOD T A j] := by
    unfold test
    refine (((he.pow 2).mul_left (2*delta A)).sub_left (G^2*(T F m-1))).trans ?_
    rw [ht]
    exact Int.modEq_iff_dvd.mpr ⟨0,by ring⟩
  rw [hr.dvd_iff,(hu.pow_right (n := 2)).dvd_mul_left_iff,
    ← product_read ha hj hj₂ hm hg hc hx hf,Int.modEq_comm,Int.modEq_iff_dvd]

theorem small {d x : ℤ} (hd : d ∣ x) (hs : |x| < |d|) : x = 0 := by
  by_contra h
  rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs] at hs
  exact hs.not_ge (by exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hd h)

theorem two_parents {a b j k x y : ℤ} (hc : IsCoprime a b)
    (ha : a ∣ j) (hb : b ∣ k)
    (hj : 4*j ∣ x-y) (hk : 4*k ∣ x-y)
    (hs : |x|+|y| < |a*b|) : x = y := by
  have hd := hc.mul_dvd (ha.trans (dvd_of_mul_left_dvd hj)) (hb.trans (dvd_of_mul_left_dvd hk))
  have he : |x-y| ≤ |x|+|y| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)
  exact sub_eq_zero.mp (small hd (he.trans_lt hs))

theorem three_parents {a b c i j k g u x : ℤ}
    (hc : IsCoprime a b) (hc' : IsCoprime (a*b) c)
    (ha : a ∣ i) (hb : b ∣ j) (hd : c ∣ k)
    (hi : 2*i ∣ g*u-x) (hj : 2*j ∣ g*u-x) (hk : 2*k ∣ g*u-x)
    (hs : |g| * |u|+|x| < |a*b*c|) : g*u = x := by
  have h := hc.mul_dvd (ha.trans (dvd_of_mul_left_dvd hi)) (hb.trans (dvd_of_mul_left_dvd hj))
  have ht := hc'.mul_dvd h (hd.trans (dvd_of_mul_left_dvd hk))
  have he : |g*u-x| ≤ |g| * |u|+|x| := by
    simpa only [sub_eq_add_neg,abs_neg,abs_mul] using abs_add_le (g*u) (-x)
  exact sub_eq_zero.mp (small ht (he.trans_lt hs))

/-- These comparisons depend only on a lower cutoff for s. -/
theorem large_enough {s C a b c g u x : ℤ} (hs : 2*C+1 < s)
    (hc : 0 ≤ C) (ha : s ≤ a) (hb : s ≤ b) (hd : s ≤ c)
    (hg : |g| ≤ C*s) (hu : |u| ≤ s) (hx : |x| ≤ C*s) :
    |g|+|x| < |a*b| ∧ |g| * |u|+|x| < |a*b*c| := by
  have hs₀ : 0 < s := by linarith
  have hs₁ : 1 ≤ s := by linarith
  have hab : s*s ≤ a*b := mul_le_mul ha hb hs₀.le (hs₀.le.trans ha)
  have habc : s*s*s ≤ a*b*c := mul_le_mul hab hd hs₀.le ((mul_nonneg hs₀.le hs₀.le).trans hab)
  have hh := mul_lt_mul_of_pos_right hs hs₀
  have hh' := mul_lt_mul_of_pos_right hh hs₀
  have ht := mul_le_mul hg hu (abs_nonneg _) (mul_nonneg hc hs₀.le)
  constructor
  · linarith [le_abs_self (a*b)]
  · linarith [le_abs_self (a*b*c), mul_le_mul_of_nonneg_left hs₁ (mul_nonneg hc hs₀.le),
      mul_nonneg hs₀.le hs₀.le]

/-- The three degree-two base comparisons bind the input without
introducing new reciprocal denominators. The fast index has already
been identified with the three copies of the distinguished gauge. -/
theorem simultaneous {A : ℕ} (ha : 1 < A) {F m g c x E : ℤ}
    (j τ G : Fin 3 → ℤ)
    (hj : ∀ i, j i ≠ 0) (h₂ : ∀ i, 2 ∣ j i) (hd : ∀ i, τ i ∣ j i)
    (hτ : Pairwise (fun i k => IsCoprime (τ i) (τ k)))
    (hm : ∀ i, m ≡ g [ZMOD 4*j i])
    (hg : g ≡ 1 [ZMOD 4]) (hc : c ≡ 1 [ZMOD 4]) (hx : x ≡ 1 [ZMOD 4])
    (hf : ∀ i, F ≡ T A (2*c) [ZMOD T A (j i)])
    (hu : ∀ i, IsCoprime (T A (j i)) (G i))
    (he : ∀ i, E ≡ G i*D A x [ZMOD T A (j i)])
    (hs : |g| * |c|+|x| < |τ 0*τ 1*τ 2|) :
    (∀ i, T A (j i) ∣ test A (G i) E (T F m)) ↔ x = g*c := by
  have h (i : Fin 3) := read ha (hj i) (h₂ i) (hm i) hg hc hx (hf i) (hu i) (he i)
  constructor
  · intro ht
    have h₀ := hτ (show (0:Fin 3) ≠ 1 by decide)
    have h₁ := hτ (show (0:Fin 3) ≠ 2 by decide)
    have h₂' := hτ (show (1:Fin 3) ≠ 2 by decide)
    exact (three_parents h₀ (h₁.mul_left h₂') (hd 0) (hd 1) (hd 2)
      ((h 0).mp (ht 0)) ((h 1).mp (ht 1)) ((h 2).mp (ht 2)) hs).symm
  · intro hx' i
    rw [h,hx',sub_self]
    exact dvd_zero _

theorem copies {A : ℕ} (ha : 1 < A) {x y E : ℤ}
    (j τ G : Fin 2 → ℤ)
    (hj : ∀ i, j i ≠ 0) (h₂ : ∀ i, 2 ∣ j i) (hd : ∀ i, τ i ∣ j i)
    (hτ : IsCoprime (τ 0) (τ 1))
    (hx : x ≡ 1 [ZMOD 4]) (hy : y ≡ 1 [ZMOD 4])
    (hu : ∀ i, IsCoprime (T A (j i)) (G i))
    (he : ∀ i, E ≡ G i*(D A x-D A y) [ZMOD T A (j i)])
    (hs : |x|+|y| < |τ 0*τ 1|) :
    (∀ i, T A (j i) ∣ E) ↔ x = y := by
  have h (i : Fin 2) : T A (j i) ∣ E ↔ D A x ≡ D A y [ZMOD T A (j i)] := by
    rw [(he i).dvd_iff,(hu i).dvd_mul_left_iff,Int.modEq_comm,Int.modEq_iff_dvd]
  constructor
  · intro ht
    have hi (i) := affine_dvd ha (hj i) (h₂ i) hx hy ((h i).mp (ht i))
    exact two_parents hτ (hd 0) (hd 1) (hi 0) (hi 1) hs
  · intro hxy i
    rw [h,hxy]

end Binding

/-- One coefficient, with all degrees and all row labels fixed. -/
def DirectWindow : Prop :=
  ∀ (n m : ℕ) (input : Fin n) (gs : Fin m → Gate (Fin n)),
    ∃ (A d : ℤ) (q : Fin n → ℤ) (p : Presentation Unit),
      1 < d ∧ (∀ i, q i ≠ 0) ∧ ∀ e : ℕ,
        let θ := Binding.coefficient A d e
        let rows := fun v : Row n m → ℤ =>
          v base = 1 ∧ v (main input) = promote d e ∧ ∀ r ∈ circuit d q gs, r.holds v
        p.Regular θ ∧
        (∀ v, rows v → (∀ i, good (regular d q i) (v i)) → p.Accepts θ) ∧
        (p.Accepts θ → ∃ v, rows v ∧ ∀ i, good (q i) (v (raw i)))

theorem mixed_source_of_direct_window (hw : DirectWindow) :
    ∃ (ι : Type), Finite ι ∧ ∃ (P : MvPolynomial (ι ⊕ Fin 4) ℤ) (a : ℕ → ι → ℤ),
      (∀ i, Primrec (fun e => a e i)) ∧ ∀ e, Halts e ↔
      ∃ h x l : ℤ, ∃ t : ℕ, eval (Sum.elim (a e) ![h,x,l,(t:ℤ)]) P = 0 := by
  obtain ⟨n,m,input,gs,hs⟩ := halts_requests
  obtain ⟨A,d,q,p,hd,hq,h⟩ := hw n m input gs
  refine ⟨Unit,inferInstance,Terminal.polynomial p.data,Binding.coefficient A d,
    Binding.primitive A d,fun e => ?_⟩
  obtain ⟨hp,hf,hb⟩ := h e
  rw [← p.spec _ hp]
  constructor
  · intro he
    obtain ⟨v,ho,hi,hv,hr⟩ := (hs d q hd hq
      (fun v => ∀ i, good (regular d q i) (v i))
      (fun _ h => h) (fun _ h i => h (raw i)) e).mp he
    exact hf v ⟨ho,(main_iff hd hq v ho hr input e).mpr hi,hr⟩ hv
  · intro he
    obtain ⟨v,⟨ho,hi,hr⟩,hv⟩ := hb he
    exact (hs d q hd hq (fun v => ∀ i, good (q i) (v (raw i)))
      (fun _ h i => h (raw i)) (fun _ h => h) e).mpr
      ⟨v,ho,(main_iff hd hq v ho hr input e).mp hi,hv,hr⟩

end Hqq17

end
