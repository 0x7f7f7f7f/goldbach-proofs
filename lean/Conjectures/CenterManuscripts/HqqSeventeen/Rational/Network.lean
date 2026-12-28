import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Rows
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Readout
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Layout2

-- Rational.Integer.Network
section

/-!
An explicit table layout. There is one primary wire per normalized
unknown, its reciprocal partner, and two primary wires per ordinary
site. Three product sites verify each reciprocal or center identity.
All auxiliary tests have their own dyadic depths. We can therefore
choose the promoted modulus and the gains *after* allocating the sites.
-/

namespace Hqq17.Window.Network

open Incidence Incidence.Plan Lucas

-- The address type is a fixed nested sum of finite products.

variable {σ κ : Type} {n : ℕ}

set_option synthInstance.maxSize 2048 in
abbrev Wire (σ κ : Type) := σ ⊕ σ ⊕ κ ⊕ κ
set_option synthInstance.maxSize 2048 in
abbrev Product (σ κ : Type) := Unit ⊕ σ ⊕ κ
set_option synthInstance.maxSize 2048 in
abbrev Shift (σ κ : Type) := (κ ⊕ σ) × Fin 3 × Bool
set_option synthInstance.maxSize 2048 in
abbrev Row (σ κ : Type) := Node (Product σ κ) (Wire σ κ) (Shift σ κ)
set_option synthInstance.maxSize 2048 in
abbrev Address (σ κ : Type) := Place (Product σ κ) (Wire σ κ) (Shift σ κ) κ σ
set_option synthInstance.maxSize 2048 in
abbrev Aux (σ κ : Type) := Extra (Product σ κ) (Wire σ κ) (Shift σ κ) κ σ

set_option synthInstance.maxSize 2048 in
def val (i : σ) : Wire σ κ := .inl i
set_option synthInstance.maxSize 2048 in
def partner (i : σ) : Wire σ κ := .inr (.inl i)
set_option synthInstance.maxSize 2048 in
def center (j : κ) : Wire σ κ := .inr (.inr (.inl j))
set_option synthInstance.maxSize 2048 in
def quotient (j : κ) : Wire σ κ := .inr (.inr (.inr j))

set_option synthInstance.maxSize 2048 in
theorem center_inj : Function.Injective (center (σ := σ) (κ := κ)) :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))

set_option synthInstance.maxSize 2048 in
def isInput : Product σ κ → Bool := Sum.elim (fun _ => true) (fun _ => false)

set_option synthInstance.maxSize 2048 in
def pin : Address σ κ → Bool := Sum.elim (fun j => isInput j.1) (fun _ => false)

noncomputable scoped instance (priority := high) addressEq : DecidableEq (Address σ κ) :=
  Classical.typeDecidableEq _

set_option synthInstance.maxSize 2048 in
structure Form (ι : Type) where
  arg : ι
  k : ℤ
  b : ℤ

set_option synthInstance.maxSize 2048 in
def Form.eval {ι : Type} (a : Form ι) (v : ι → ℤ) := a.k*v a.arg+a.b

set_option synthInstance.maxSize 2048 in
structure Data (σ κ : Type) where
  input : σ
  select : σ → σ
  operand : κ → σ
  B : κ → ℤ
  plus : κ → Form (Wire σ κ)
  minus : κ → Form (Wire σ κ)

variable (b : σ) (z : Data σ κ)

set_option synthInstance.maxSize 2048 in
def first : Product σ κ → Wire σ κ :=
  Sum.elim (fun _ => val b) (Sum.elim (val ∘ z.select) center)

set_option synthInstance.maxSize 2048 in
def second : Product σ κ → Wire σ κ :=
  Sum.elim (fun _ => val z.input) (Sum.elim partner quotient)

set_option synthInstance.maxSize 2048 in
def target : Product σ κ → Row σ κ :=
  Sum.elim (fun _ => origin) (Sum.elim (fun _ => origin) (primary ∘ center))

set_option synthInstance.maxSize 2048 in
def dest : κ ⊕ Shift σ κ → Row σ κ := Sum.elim (primary ∘ center) shifted

variable (e : Row σ κ ≃ Fin n) (g : Grid n (Address σ κ))

set_option synthInstance.maxSize 2048 in
def slope (j : κ) : ℤ := 2^g.order (e (primary (center j)))

set_option synthInstance.maxSize 2048 in
def depth (i : κ ⊕ σ) := (g.kind (winding i)).exponent

set_option synthInstance.maxSize 2048 in
def term (i : κ ⊕ σ) (j : Fin 3) : Form (Wire σ κ) :=
  match i with
  | .inl k => ![⟨center k,2,0⟩,z.plus k,z.minus k] j
  | .inr k =>
    let C : ℤ := 2*2^(depth g (.inr k))
    ![⟨val b,C,0⟩,⟨val k,C,0⟩,⟨val b,0,0⟩] j

set_option synthInstance.maxSize 2048 in
def formula : κ ⊕ Shift σ κ → Form (Wire σ κ)
  | .inl k => ⟨val (z.operand k),z.B k,1⟩
  | .inr (i,j,h) =>
    let a := term b z g i j
    let k := if h then -a.k else a.k
    ⟨a.arg,k,1-k⟩

set_option synthInstance.maxSize 2048 in
def reflected (v : Wire σ κ → ℤ) (u : Shift σ κ) := (formula b z g (.inr u)).eval v

set_option synthInstance.maxSize 2048 in
def extend (v : Wire σ κ → ℤ) (i : Fin n) :=
  assign v (val b) (first b z) (reflected b z g v) (e.symm i)

set_option synthInstance.maxSize 2048 in
theorem extend_at (v : Wire σ κ → ℤ) (i : Row σ κ) :
    extend b z e g v (e i) = assign v (val b) (first b z) (reflected b z g v) i := by
  simp only [extend,Equiv.symm_apply_apply]

set_option synthInstance.maxSize 2048 in
def output (r : Fin n → ℤ) (i : Wire σ κ) := r (e (primary i))

set_option synthInstance.maxSize 2048 in
def two (i : κ ⊕ σ) (j : Fin 3) (h : Bool) := e (shifted (i,j,h))

set_option synthInstance.maxSize 2048 in
def windingColumn (A : ℤ) (i : κ ⊕ σ) : Column n :=
  let T₀ := term b z g i 0
  let D₁ := term b z g i 1
  let D₂ := term b z g i 2
  let term₁ := Coeff.ordinate A D₁.k D₁.b (two e i 1 false) (two e i 1 true)
  let term₂ := Coeff.ordinate A D₂.k D₂.b (two e i 2 false) (two e i 2 true)
  ⟨Coeff.trace A T₀.k T₀.b (two e i 0 false) (two e i 0 true),
    match i with
    | .inl _ => term₁-term₂
    | .inr _ => term₁⟩

variable [DecidableEq σ] [DecidableEq κ]

set_option synthInstance.maxSize 2048 in
def column (A : ℤ) : Address σ κ → Column n
  | .inl (i,_) => Column.row (e (primary (second z i)))
  | .inr (.inl j) => windingColumn b z e g A (.inl j)
  | .inr (.inr (.inl i)) => Column.row (e i)
  | .inr (.inr (.inr (.inl (i,_)))) =>
    Column.diff (e (left i)) (e (right (val b) (first b z) i))
  | .inr (.inr (.inr (.inr (.inl (a,i,_))))) =>
    if a = (formula b z g i).arg then Column.row (e (dest i)) else Column.diff (e origin) (e origin)
  | .inr (.inr (.inr (.inr (.inr i)))) => windingColumn b z e g A (.inr i)

set_option synthInstance.maxSize 2048 in
def action : Address σ κ → Action n
  | .inl (i,_) => if isInput i then .input else .product (e (target i))
  | .inr (.inl _) => .winding 0
  | .inr (.inr (.inl _)) => .orient
  | .inr (.inr (.inr (.inl _))) => .copy
  | .inr (.inr (.inr (.inr (.inl (a,i,_))))) =>
    let f := formula b z g i
    if a = f.arg then .affine f.k f.b else .copy
  | .inr (.inr (.inr (.inr (.inr i)))) => .winding (depth g (.inr i))

set_option synthInstance.maxSize 2048 in
def Affines (r : Fin n → ℤ) :=
  ∀ i, r (e (dest i)) = (formula b z g i).eval (output e r)

set_option synthInstance.maxSize 2048 in
def Matches (r : Fin n → ℤ) :=
  ∀ i : Copies (Product σ κ) (Wire σ κ),
    r (e (left i)) = r (e (right (val b) (first b z) i))

set_option synthInstance.maxSize 2048 in
theorem assigned (v : Wire σ κ → ℤ) :
    Matches b z e (extend b z e g v) ∧ output e (extend b z e g v) = v := by
  constructor
  · intro i
    rw [extend_at,extend_at]
    exact assign_copy _ _ _ _ _
  · funext i
    rw [output,extend_at]
    rfl

set_option synthInstance.maxSize 2048 in
theorem affines_of_centers {v : Wire σ κ → ℤ}
    (hv : ∀ i, v (center i) = 1+z.B i*v (val (z.operand i))) :
    Affines b z e g (extend b z e g v) := by
  intro i
  rw [extend_at,(assigned b z e g v).2]
  rcases i with i | i
  · change v (center i) = z.B i*v (val (z.operand i))+1
    rw [hv,add_comm]
  · rfl

set_option synthInstance.maxSize 2048 in
theorem rows {r : Fin n → ℤ} (ha : Affines b z e g r) (A : ℤ) (i : κ ⊕ σ) (j : Fin 3) :
    let a := term b z g i j
    let x := a.eval (output e r)
    Coeff.dot A r (Coeff.trace A a.k a.b (two e i j false) (two e i j true)) = D A 2*T A x ∧
    Coeff.dot A r (Coeff.ordinate A a.k a.b (two e i j false) (two e i j true)) = D A 2*D A x := by
  let a := term b z g i j
  let x := output e r a.arg
  have hx : r (two e i j false) = aux a.k x := by
    have h := ha (.inr (i,j,false))
    change r (two e i j false) = a.k*x+(1-a.k) at h
    rw [h,aux];ring
  have hy : r (two e i j true) = 2-aux a.k x := by
    have h := ha (.inr (i,j,true))
    change r (two e i j true) = -a.k*x+(1- -a.k) at h
    rw [h,aux];ring
  exact Coeff.pair A a.k a.b x hx hy

set_option synthInstance.maxSize 2048 in
theorem ordinary_value {r : Fin n → ℤ} (ha : Affines b z e g r) (A K : ℤ) (i : κ) :
    let v := output e r
    (windingColumn b z e g A (.inl i)).value A K r = D A 2 *
      (T A (2*v (center i))+K*(D A ((z.plus i).eval v)-D A ((z.minus i).eval v))) := by
  have h₁ := (rows b z e g ha A (.inl i) 0).1
  have h₂ := (rows b z e g ha A (.inl i) 1).2
  have h₃ := (rows b z e g ha A (.inl i) 2).2
  dsimp only [windingColumn,Column.value]
  rw [Coeff.dot_sub,h₁,h₂,h₃]
  change D A 2*T A (2*output e r (center i)+0)+K*
    (D A 2*D A ((z.plus i).eval (output e r))-D A 2*D A ((z.minus i).eval (output e r))) = _
  rw [add_zero]
  ring

set_option synthInstance.maxSize 2048 in
theorem pure_value {r : Fin n → ℤ} (ha : Affines b z e g r) (A K : ℤ) (i : σ) :
    let v := output e r
    let C : ℤ := 2*2^(depth g (.inr i))
    (windingColumn b z e g A (.inr i)).value A K r = D A 2 *
      (T A (C*v (val b))+K*D A (C*v (val i))) := by
  have h₁ := (rows b z e g ha A (.inr i) 0).1
  have h₂ := (rows b z e g ha A (.inr i) 1).2
  dsimp only [windingColumn,Column.value]
  rw [h₁,h₂]
  let C : ℤ := 2*2^(depth g (.inr i))
  change D A 2*T A (C*output e r (val b)+0)+K*(D A 2*D A (C*output e r (val i)+0)) = _
  rw [add_zero,add_zero]
  ring

variable [Fintype σ] [Fintype κ]

set_option synthInstance.maxSize 2048 in
abbrev Layout : Prop := Allocated center (parents (val b)) n e g

set_option synthInstance.maxSize 2048 in
theorem layout (b : σ) : ∃ (n : ℕ) (e : Row σ κ ≃ Fin n) (g : Grid n (Address σ κ)), Layout b e g :=
  allocate _ center_inj _

set_option synthInstance.maxSize 2048 in
theorem origin_order (hl : Layout b e g) : g.order (e origin) = 0 :=
  hl.ranks _

set_option synthInstance.maxSize 2048 in
theorem origin_parent (hl : Layout b e g) (s : ℤ) : g.parent s (e origin) = s := by
  simp [Grid.parent,origin_order b e g hl,Scale.parent]

set_option synthInstance.maxSize 2048 in
theorem extra_pass (hl : Layout b e g) (j : Aux σ κ) : g.Pass (auxiliary j) := by
  rw [Grid.Pass,hl.programmed,hl.depths]
  constructor
  · intro h
    cases h
  · change 2 ≤ Fintype.card (Mixed (Product σ κ))+2+rank j+2
    omega

set_option synthInstance.maxSize 2048 in
theorem orients (hl : Layout b e g) (A : ℤ) :
    g.Orients (column b z e g A) (action b z e g) := by
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact ⟨orient j,hl.owners _,extra_pass b e g hl (.inl j),rfl,rfl⟩

set_option synthInstance.maxSize 2048 in
theorem primary_order (hl : Layout b e g) (a : Wire σ κ) (i : Wire σ κ ⊕ Shift σ κ) :
    g.order (e (primary a)) ≤ g.order (e (late i)) := by
  rw [hl.ranks,hl.ranks]
  simp only [primary,late,order,Sum.elim_inl,Sum.elim_inr]
  have := rank_lt a
  omega

variable {b z e g}
variable {A l : ℕ} {Q c s E F m C K : ℤ} {r : Fin n → ℤ}

set_option synthInstance.maxSize 2048 in
structure Run (b : σ) (z : Data σ κ) (e : Row σ κ ≃ Fin n) (g : Grid n (Address σ κ))
    (A l : ℕ) (Q c s E F m C K : ℤ) (r : Fin n → ℤ) : Prop where
  layout : Layout b e g
  frame : g.Frame A l Q (T A (2*c)) s E F (column b z e g A) pin r
  oriented : ∀ i, m ≡ r i [ZMOD 4*(g.row l i).index s]
  residues : ∀ i, r i ≡ 1 [ZMOD 4]
  inputClass : c ≡ 1 [ZMOD 4]
  inputBound : |c| ≤ s
  positive : 1 ≤ C
  gain : 1 ≤ K
  size : ∀ i, |r i| ≤ C*s
  levels : ∀ i, |(formula b z g i).k| ≤ K ∧ |(formula b z g i).b| ≤ K
  centers : ∀ i, 4 ∣ z.B i
  room : K*C+K+C < s
  wide : C*C+(C+2^g.cap) < s

namespace Run

variable (w : Run b z e g A l Q c s E F m C K r)
include w

set_option synthInstance.maxSize 2048 in
theorem pos : 1 ≤ s := by nlinarith [w.positive,w.gain,w.room]

set_option synthInstance.maxSize 2048 in
theorem parent4 (i) : g.parent s i ≡ 1 [ZMOD 4] :=
  (Scale.parent_lock w.frame.good (2^g.order i)).of_dvd
    ((dvd_mul_right 4 ((2:ℤ)^l)).trans w.frame.row)

set_option synthInstance.maxSize 2048 in
theorem odd (i) : Odd (r i) := Grid.odd_of_class (by decide : (2:ℤ) ∣ 4) (w.residues i)

set_option synthInstance.maxSize 2048 in
theorem orient (i : Row σ κ) :
    g.Local A l s E F m (Plan.orient i) (action b z e g (Plan.orient i)) := by
  let j : Address σ κ := Plan.orient i
  have hp : g.Pass j := extra_pass b e g w.layout (.inl i)
  have he := w.frame.samples j
  change E ≡ _*(Column.row (e i)).value _ _ _ [ZMOD _] at he
  rw [Column.row_value] at he
  have hm : m ≡ r (e i) [ZMOD 4*(g.row l (g.owner j)).index s] := by
    rw [w.layout.owners]
    exact w.oriented (e i)
  exact (g.local_orient w.frame.base w.frame.large w.frame.odd hp
    (w.frame.units j) he (w.frame.based.inactive j hp.1) (w.odd _) (.inl hm)).mpr hm

set_option synthInstance.maxSize 2048 in
theorem compare (j : Bool → Address σ κ)
    (hp : ∀ i, g.Pass (j i)) (hd : g.owner (j false) ≠ g.owner (j true))
    {x y k d : ℤ} (hx : |x| ≤ C*s) (hy : |y| ≤ C*s) (hk : |k| ≤ K) (hb : |d| ≤ K)
    (h₁ : k*x+d ≡ 1 [ZMOD 4]) (h₂ : y ≡ 1 [ZMOD 4])
    (P : Bool → Prop) (h : ∀ i, P i ↔
      D A (k*x+d) ≡ D A y [ZMOD T A ((g.site (j i)).index s)]) :
    (∀ i, P i) ↔ k*x+d=y := by
  constructor
  · intro ht
    have hl (i) := affine_dvd w.frame.base (g.index_ne w.frame.odd (j i))
      (g.index_even (hp i).2 s) h₁ h₂ ((h i).mp (ht i))
    have hu (i) : g.parent s (g.owner (j i)) ∣ (g.site (j i)).index s := dvd_mul_left _ _
    exact Binding.two_parents (w.frame.parents hd) (hu false) (hu true) (hl false) (hl true)
      (compare_pair w.positive w.gain w.room hx hy hk hb
        (parent_bounds g w.pos _).1 (parent_bounds g w.pos _).1)
  · intro hxy i
    rw [h,hxy]

set_option synthInstance.maxSize 2048 in
theorem copies (u : Copies (Product σ κ) (Wire σ κ)) :
    (∀ i, g.Local A l s E F m (copy u i) (action b z e g (copy u i))) ↔
      r (e (left u)) = r (e (right (val b) (first b z) u)) := by
  let j : Bool → Address σ κ := copy u
  have hp (i) : g.Pass (j i) := extra_pass b e g w.layout (.inr (.inl (u,i)))
  have hd : g.owner (j false) ≠ g.owner (j true) := by
    rw [w.layout.owners,w.layout.owners]
    exact e.injective.ne (by intro h;cases h)
  have h₁ := w.residues (e (left u))
  have h₂ := w.residues (e (right (val b) (first b z) u))
  have h := w.compare j hp hd (w.size (e (left u))) (w.size (e (right (val b) (first b z) u)))
    (show |(1:ℤ)| ≤ K by simpa using w.gain) (show |(0:ℤ)| ≤ K by simp;have := w.gain;omega)
    (by rw [one_mul,add_zero];exact h₁) h₂
    (fun i => g.Local A l s E F m (j i) .copy)
  simp only [one_mul,add_zero] at h
  apply h
  intro i
  have he := w.frame.samples (j i)
  change E ≡ _*(Column.diff (e (left u))
    (e (right (val b) (first b z) u))).value _ _ _ [ZMOD _] at he
  rw [Column.diff_value] at he
  exact g.local_copy w.frame.base w.frame.odd (hp i) (w.frame.units _) he

set_option synthInstance.maxSize 2048 in
theorem term_class (i : κ ⊕ Shift σ κ) :
    (formula b z g i).eval (output e r) ≡ 1 [ZMOD 4] := by
  rcases i with i | i
  · change z.B i*r (e (primary (val (z.operand i))))+1 ≡ 1 [ZMOD 4]
    rw [Int.modEq_comm,Int.modEq_iff_dvd,add_sub_cancel_right]
    exact dvd_mul_of_dvd_left (w.centers _) _
  · rcases i with ⟨i,j,h⟩
    let a := term b z g i j
    let k := if h then -a.k else a.k
    change k*r (e (primary a.arg))+(1-k) ≡ 1 [ZMOD 4]
    have hv := ((w.residues (e (primary a.arg))).mul_left k).add_right (1-k)
    simpa using hv

set_option synthInstance.maxSize 2048 in
theorem affines (hm : Matches b z e r) (i : κ ⊕ Shift σ κ) :
    (∀ a k, g.Local A l s E F m (affine a i k) (action b z e g (affine a i k))) ↔
    r (e (dest i)) = (formula b z g i).eval (output e r) := by
  let f := formula b z g i
  let j (a : Wire σ κ) (k : Bool) : Address σ κ := affine a i k
  have hp (a k) : g.Pass (j a k) :=
    extra_pass b e g w.layout (.inr (.inr (.inl (a,i,k))))
  have hd : g.owner (j f.arg false) ≠ g.owner (j f.arg true) := by
    rw [w.layout.owners,w.layout.owners]
    exact e.injective.ne (by intro h;cases h)
  have hh (k) : g.Local A l s E F m (j f.arg k) (action b z e g (j f.arg k)) ↔
      D A (f.eval (output e r)) ≡ D A (r (e (dest i)))
        [ZMOD T A ((g.site (j f.arg k)).index s)] := by
    have he := w.frame.samples (j f.arg k)
    have he' : column b z e g A (j f.arg k) = Column.row (e (dest i)) := by
      simp only [j,f,affine,auxiliary,column,ite_true]
    have hop : action b z e g (j f.arg k) = .affine f.k f.b := by
      simp only [j,f,affine,auxiliary,action,ite_true]
    rw [he',Column.row_value] at he
    rw [hop]
    have hn := g.short_period w.frame.large w.oriented (j f.arg k)
    have hn' : r (g.owner (j f.arg k)) = output e r f.arg := by
      rw [w.layout.owners]
      cases k
      · rfl
      · exact hm (.inr (.inr f.arg))
    rw [hn'] at hn
    exact g.local_affine w.frame.base w.frame.odd (hp _ _) (w.frame.units _) he
      (w.frame.based.inactive _ (hp _ _).1) hn f.k f.b
  have hu := w.compare (j f.arg) (hp f.arg) hd (w.size (e (primary f.arg)))
    (w.size (e (dest i))) (w.levels i).1 (w.levels i).2 (w.term_class i)
    (w.residues _) (fun k => g.Local A l s E F m (j f.arg k) (action b z e g (j f.arg k))) hh
  constructor
  · exact fun ht => (hu.mp (ht _)).symm
  intro he a k
  by_cases h : a = f.arg
  · subst a
    exact hu.mpr he.symm k
  have he' := w.frame.samples (j a k)
  have hw : column b z e g A (j a k) = Column.diff (e origin) (e origin) := by
    change (if a = f.arg then _ else _) = _
    rw [ite_eq_right h]
  have hop : action b z e g (j a k) = .copy := by
    change (if a = f.arg then _ else _) = _
    rw [ite_eq_right h]
  rw [hw,Column.diff_value] at he'
  change g.Local A l s E F m (j a k) _
  rw [hop]
  exact (g.local_copy w.frame.base w.frame.odd (hp a k) (w.frame.units _) he').mpr (.refl _)

end Run

set_option synthInstance.maxSize 2048 in
def factor (z : Data σ κ) (r : Fin n → ℤ) (e : Row σ κ ≃ Fin n) (c : ℤ) (i : Product σ κ) :=
  if isInput i then c else output e r (second z i)

set_option synthInstance.maxSize 2048 in
def result (z : Data σ κ) (r : Fin n → ℤ) (e : Row σ κ ≃ Fin n) (g : Grid n (Address σ κ))
    (s : ℤ) (i : Product σ κ) :=
  if isInput i then output e r (second z i) else g.parent s (e (target i))

set_option synthInstance.maxSize 2048 in
def Products (b : σ) (z : Data σ κ) (e : Row σ κ ≃ Fin n) (g : Grid n (Address σ κ))
    (c s : ℤ) (r : Fin n → ℤ) :=
  ∀ i, output e r (first b z i)*factor z r e c i = result z r e g s i

namespace Run
variable (w : Run b z e g A l Q c s E F m C K r)
include w

set_option synthInstance.maxSize 2048 in
theorem product_at (hm : Matches b z e r) (i : Product σ κ) (k : Fin 3) :
    let j : Address σ κ := mix (i,k)
    g.Local A l s E F m j (action b z e g j) ↔
      2*(g.site j).index s ∣
        output e r (first b z i)*factor z r e c i-result z r e g s i := by
  intro j
  have hj : g.mixed j := by rw [w.layout.programmed];rfl
  have he := w.frame.samples j
  change E ≡ _*(Column.row (e (primary (second z i)))).value _ _ _ [ZMOD _] at he
  rw [Column.row_value] at he
  have hn := g.short_period w.frame.large w.oriented j
  have hh : r (g.owner j) = r (e (primary (first b z i))) := by
    rw [w.layout.owners]
    exact hm (.inr (.inl (i,k)))
  rw [hh] at hn
  have hact : action b z e g j = if isInput i then .input else .product (e (target i)) := rfl
  rw [hact,factor,result]
  by_cases h : isInput i
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    exact g.local_input w.frame.base w.frame.odd hj (w.frame.units j) he
      (w.frame.based.pinned j hj h) hn (w.residues _) w.inputClass (w.residues _)
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    have hf := w.frame.based.product j hj h (r (e (primary (second z i)))) he
    exact g.local_product w.frame.base w.frame.odd hj _ hf hn
      (w.residues _) (w.residues _) (w.parent4 _)

set_option synthInstance.maxSize 2048 in
theorem products (hm : Matches b z e r) :
    (∀ i : Mixed (Product σ κ), g.Local A l s E F m (mix i) (action b z e g (mix i))) ↔
      Products b z e g c s r := by
  constructor
  · intro h i
    let j (k : Fin 3) : Address σ κ := mix (i,k)
    let τ (k : Fin 3) := g.parent s (g.owner (j k))
    have hh (k) := (w.product_at hm i k).mp (h (i,k))
    have hd (k) : τ k ∣ (g.site (j k)).index s := dvd_mul_left _ _
    have hc : Pairwise (fun a b => IsCoprime (τ a) (τ b)) := by
      intro a b hab
      apply w.frame.parents
      rw [w.layout.owners,w.layout.owners]
      apply e.injective.ne
      intro he
      change active (i,a) = (active (i,b) : Row σ κ) at he
      exact hab (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj he)))
    have h₁ := hc (show (0:Fin 3) ≠ 1 by decide)
    have h₂ := hc (show (0:Fin 3) ≠ 2 by decide)
    have h₃ := hc (show (1:Fin 3) ≠ 2 by decide)
    have hs := w.pos
    have hP : 1 ≤ C+(2:ℤ)^g.cap := by
      have := w.positive
      have : 0 < (2:ℤ)^g.cap := by positivity
      omega
    have hy : |factor z r e c i| ≤ C*s := by
      unfold factor
      split
      · exact w.inputBound.trans (le_mul_of_one_le_left (by omega) w.positive)
      · exact w.size _
    have hz : |result z r e g s i| ≤ (C+2^g.cap)*s := by
      unfold result
      split
      · exact (w.size _).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) (by omega))
      · exact (parent_bounds g hs _).2.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by have := w.positive;omega)) (by omega))
    exact Binding.three_parents h₁ (h₂.mul_left h₃) (hd 0) (hd 1) (hd 2) (hh 0) (hh 1) (hh 2)
      (compare_triple w.positive hP w.wide (w.size _) hy hz
        (parent_bounds g hs _).1 (parent_bounds g hs _).1 (parent_bounds g hs _).1)
  · rintro h ⟨i,k⟩
    apply (w.product_at hm i k).mpr
    rw [h i,sub_self]
    exact dvd_zero _

end Run

set_option synthInstance.maxSize 2048 in
def Halves (z : Data σ κ) (e : Row σ κ ≃ Fin n) (r : Fin n → ℤ) (u v : κ → ℤ) :=
  ∀ i, (z.plus i).eval (output e r) = u i+v i ∧ (z.minus i).eval (output e r) = u i-v i

set_option synthInstance.maxSize 2048 in
def ports (b : σ) (e : Row σ κ ≃ Fin n) (g : Grid n (Address σ κ)) (A F s : ℤ)
    (r : Fin n → ℤ) (u v : κ → ℤ) : κ ⊕ σ → Port :=
  Sum.elim (fun i => ordinaryPort F A (g.parent s (e (primary (center i))))
    (output e r (center i)) (u i) (v i))
    (fun i => purePort F A s (output e r (val b)) (output e r (val i)) (depth g (.inr i)))

variable {u v : κ → ℤ}

set_option synthInstance.maxSize 2048 in
theorem kind_ordinary (hl : Layout b e g) (j : κ) :
    g.kind (ordinary j) = .ordinary := hl.depths _

set_option synthInstance.maxSize 2048 in
theorem owner_ordinary (hl : Layout b e g) (j : κ) :
    g.owner (ordinary j) = e (primary (center j)) := hl.owners _

set_option synthInstance.maxSize 2048 in
theorem owner_pure (hl : Layout b e g) (i : σ) :
    g.owner (Plan.pure i) = e origin := hl.owners _

set_option synthInstance.maxSize 2048 in
theorem kind_pure (hl : Layout b e g) (i : σ) :
    g.Pass (Plan.pure i) := extra_pass b e g hl (.inr (.inr (.inr i)))

set_option synthInstance.maxSize 2048 in
theorem passive (hl : Layout b e g) (i : κ ⊕ σ) : ¬g.mixed (winding i) := by
  rw [hl.programmed]
  cases i <;> intro h <;> cases h

set_option synthInstance.maxSize 2048 in
theorem ordinary_raw (hl : Layout b e g) (A s : ℤ) (j : κ) :
    g.raw A s (ordinary j) = D A (g.parent s (e (primary (center j)))) := by
  rw [Grid.raw,owner_ordinary hl,kind_ordinary hl]
  rfl

set_option synthInstance.maxSize 2048 in
theorem pure_raw (hl : Layout b e g) (A s : ℤ) (j : σ) :
    g.raw A s (Plan.pure j) = T A (2^(depth g (.inr j))*s) := by
  rw [g.raw_eq (kind_pure hl j).2,Grid.site,Label.index]
  change T A (_*g.parent s (g.owner (Plan.pure j))) = _
  rw [owner_pure hl,origin_parent b e g hl]
  rfl

set_option synthInstance.maxSize 2048 in
theorem port_iff (h : g.Frame A l Q (T A (2*c)) s E F (column b z e g A) pin r)
    (hl : Layout b e g) (ha : Affines b z e g r) (hh : Halves z e r u v) (m : ℤ)
    (i : κ ⊕ σ) :
    g.Local A l s E F m (winding i) (action b z e g (winding i)) ↔
      (ports b e g A F s r u v i).test m := by
  have he := h.samples (winding i)
  have hw : column b z e g A (winding i) = windingColumn b z e g A i := by cases i <;> rfl
  have hm : action b z e g (winding i) = .winding (depth g i) := by
    cases i with
    | inl j =>
      have hd : depth g (.inl j) = 0 := by
        change (g.kind (ordinary j)).exponent = 0
        rw [kind_ordinary hl];rfl
      rw [hd];rfl
    | inr j => rfl
  rw [hm]
  rw [hw] at he
  have hp := passive hl i
  have hu := h.units (winding i)
  cases i with
  | inl j =>
    rw [ordinary_value b z e g ha,(hh j).1,(hh j).2] at he
    rw [g.local_winding h.odd hp hu he]
    have hd : depth g (.inl j) = 0 := by
      change (g.kind (ordinary j)).exponent = 0
      rw [kind_ordinary hl];rfl
    rw [hd,sub_add_eq_sub_sub]
    change g.raw A s (ordinary j)^2 ∣ _ - _ - g.raw A s (ordinary j)*_ ↔ _
    rw [ordinary_raw hl]
    rfl
  | inr j =>
    rw [pure_value b z e g ha] at he
    rw [g.local_winding h.odd hp hu he,sub_add_eq_sub_sub]
    change g.raw A s (Plan.pure j)^2 ∣ _ - _ - g.raw A s (Plan.pure j)*_ ↔ _
    rw [pure_raw hl]
    rfl

set_option synthInstance.maxSize 2048 in
def Readings (b : σ) (e : Row σ κ ≃ Fin n) (r : Fin n → ℤ) (v : κ → ℤ) :=
  (∀ i, output e r (val b) ∣ output e r (val i)) ∧ ∀ j, output e r (center j) ∣ v j

set_option synthInstance.maxSize 2048 in
theorem Checks (w : Run b z e g A l Q c s E F m C K r) (hh : Halves z e r u v) :
    (∀ j, g.Local A l s E F m j (action b z e g j)) ↔
    Matches b z e r ∧ Affines b z e g r ∧ Products b z e g c s r ∧
      ∀ i, (ports b e g A F s r u v i).test m := by
  constructor
  · intro ht
    have hm : Matches b z e r := fun i => (w.copies i).mp fun j => ht (copy i j)
    have ha : Affines b z e g r := fun i => (w.affines hm i).mp fun a j => ht (affine a i j)
    exact ⟨hm,ha,(w.products hm).mp (fun i => ht (mix i)),fun i =>
      (port_iff w.frame w.layout ha hh m i).mp (ht (winding i))⟩
  · rintro ⟨hm,ha,hp,hq⟩ (j | i | i | ⟨i,j⟩ | ⟨a,i,j⟩ | i)
    · exact (w.products hm).mpr hp j
    · exact (port_iff w.frame w.layout ha hh m (.inl i)).mpr (hq _)
    · exact w.orient i
    · exact (w.copies i).mpr (hm i) j
    · exact (w.affines hm i).mpr (ha i) a j
    · exact (port_iff w.frame w.layout ha hh m (.inr i)).mpr (hq _)

end Hqq17.Window.Network

end

-- Rational.Integer.Semantics
section

/-!
Soundness and completeness of the assigned ports. Ordinary windings
need the discriminant unit in the forward direction only. In reverse
the three product comparisons first recover the exact factors of the
parents, including the distinguished gauge dividing s.
-/

namespace Hqq17.Window.Network

open Incidence Incidence.Plan Lucas

variable {σ κ : Type} {n A l S : ℕ} {b : σ} {z : Data σ κ}
variable {e : Row σ κ ≃ Fin n} {g : Grid n (Address σ κ)}
variable {Q M L d c s E F m C K : ℤ} {r : Fin n → ℤ} {u v : κ → ℤ}

structure Equations (b : σ) (z : Data σ κ) (e : Row σ κ ≃ Fin n)
    (g : Grid n (Address σ κ)) (c s : ℤ) (x : Wire σ κ → ℤ) : Prop where
  input : x (val z.input) = x (val b)*c
  reciprocal : ∀ i, x (val (z.select i))*x (partner i) = s
  factors : ∀ j, x (center j)*x (quotient j) = g.parent s (e (primary (center j)))

theorem extract {x : Wire σ κ → ℤ} (h : Equations b z e g c s x) (hb : z.select b = b) :
    x (val b) ∣ s := by
  have hh := h.reciprocal b
  rw [hb] at hh
  exact ⟨_,hh.symm⟩

variable [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ]

theorem equations (hl : Layout b e g) :
    Products b z e g c s r ↔ Equations b z e g c s (output e r) := by
  have h := origin_parent b e g hl s
  constructor
  · intro hp
    refine ⟨(hp (.inl ())).symm,fun i => ?_,fun j => hp (.inr (.inr j))⟩
    exact (hp (.inr (.inl i))).trans h
  · rintro he (⟨⟩ | i | j)
    · exact he.input.symm
    · exact (he.reciprocal i).trans h.symm
    · exact he.factors j

theorem pure_index (hl : Layout b e g) (i : σ) :
    (g.site (Plan.pure i)).index s = 2^(depth g (.inr i))*s := by
  change 2^(depth g (.inr i))*g.parent s (g.owner (Plan.pure i)) = _
  rw [owner_pure hl,origin_parent b e g hl]

theorem ordinary_index (hl : Layout b e g) (i : κ) :
    (g.site (ordinary i)).index s = g.parent s (e (primary (center i))) := by
  change 2^(g.kind (ordinary i)).exponent*g.parent s (g.owner (ordinary i)) = _
  rw [kind_ordinary hl,owner_ordinary hl,Depth.exponent,pow_zero,one_mul]

theorem ordinary_base (hl : Layout b e g) {t : ℤ}
    (h : g.Based A Q l pin t s E F) (i : κ) :
    F ≡ (A:ℤ) [ZMOD D A (g.parent s (e (primary (center i))))^2] := by
  have hn : ¬g.mixed (ordinary i) := passive hl (.inl i)
  have hh := h.inactive _ hn
  rw [Grid.modulus,ite_eq_right hn,ordinary_raw hl] at hh
  exact hh

theorem pure_base (hl : Layout b e g) {t : ℤ}
    (h : g.Based A Q l pin t s E F) (i : σ) :
    F ≡ (A:ℤ) [ZMOD T A (2^(depth g (.inr i))*s)^2] := by
  have hn : ¬g.mixed (Plan.pure i) := (kind_pure hl i).1
  have hh := h.inactive _ hn
  rw [Grid.modulus,ite_eq_right hn,pure_raw hl] at hh
  exact hh

theorem ordinary_class (w : Run b z e g A l Q c s E F m C K r)
    (h : Equations b z e g c s (output e r)) (i : κ)
    (hd : IsCoprime (g.parent s (e (primary (center i)))) (delta A)) :
    (ports b e g A F s r u v (.inl i)).localClass :=
  ordinaryPort_exact w.frame.base (g.parent_odd w.frame.odd _) (w.odd _)
    ⟨_,(h.factors i).symm⟩ hd (ordinary_base w.layout w.frame.based i) _ _

theorem pure_class (w : Run b z e g A l Q c s E F m C K r)
    (hb : z.select b = b) (h : Equations b z e g c s (output e r)) (i : σ) :
    (ports b e g A F s r u v (.inr i)).localClass := by
  have hd : 2 ≤ depth g (.inr i) := (kind_pure w.layout i).2
  exact purePort_exact w.frame.base w.frame.odd (w.odd _) (extract h hb)
    (by omega : 0 < depth g (.inr i)) (pure_base w.layout w.frame.based i) _

theorem reverse_ports (w : Run b z e g A l Q c s E F m C K r)
    (hb : z.select b = b) (hm : Matches b z e r)
    (h : Equations b z e g c s (output e r))
    (ht : ∀ i, (ports b e g A F s r u v i).test m) : Readings b e r v := by
  constructor
  · intro i
    have hh := g.short_period w.frame.large w.oriented (Plan.pure i)
    rw [owner_pure w.layout,pure_index w.layout] at hh
    have he : r (e origin) = output e r (val b) := hm (.inl ())
    rw [he] at hh
    obtain ⟨k,hk⟩ := hh.symm.dvd
    have hx := ht (.inr i)
    obtain ⟨_,_,_,hlocal⟩ := pure_class (u := u) (v := v) w hb h i
    have hmk : m = (ports b e g A F s r u v (.inr i)).source +
        (ports b e g A F s r u v (.inr i)).step*k := by
      change m = output e r (val b)+4*(2^(depth g (.inr i))*s)*k
      linarith
    rw [hmk] at hx
    exact ((hlocal k).mp hx).1
  · intro j
    have hh := g.short_period w.frame.large w.oriented (ordinary j)
    rw [owner_ordinary w.layout,ordinary_index w.layout] at hh
    exact ordinary_sound w.frame.base (g.parent_odd w.frame.odd _) (w.odd _)
      ⟨_,(h.factors j).symm⟩ (ordinary_base w.layout w.frame.based j)
      (hh.of_dvd (mul_dvd_mul_right (by decide : (2:ℤ) ∣ 4) _)) (ht (.inl j))

theorem support (hl : Layout b e g) (i : κ ⊕ σ) :
    (ports b e g A F s r u v i).support = g.raw A s (winding i) := by
  cases i with
  | inl j => exact (ordinary_raw hl A s j).symm
  | inr j => exact (pure_raw hl A s j).symm

theorem source (hl : Layout b e g) (hm : Matches b z e r) (i : κ ⊕ σ) :
    (ports b e g A F s r u v i).source = r (g.owner (winding i)) := by
  cases i with
  | inl j =>
    change output e r (center j) = r (g.owner (ordinary j))
    rw [owner_ordinary hl];rfl
  | inr j =>
    change output e r (val b) = r (g.owner (Plan.pure j))
    rw [owner_pure hl]
    exact (hm (.inl ())).symm

theorem step (hl : Layout b e g) (h : 2*g.cap+2 ≤ l) (i : κ ⊕ σ) :
    ∃ k, k ∣ g.dyadic l (g.owner (winding i)) ∧
      (ports b e g A F s r u v i).step = k*g.parent s (g.owner (winding i)) := by
  cases i with
  | inl j =>
    refine ⟨2,dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ 4) _,?_⟩
    change 2*g.parent s (e (primary (center j))) = 2*g.parent s (g.owner (ordinary j))
    rw [owner_ordinary hl]
  | inr j =>
    refine ⟨4*2^(depth g (.inr j)),?_,?_⟩
    · have hd := (g.high h (g.owner (Plan.pure j)) (Plan.pure j)).2
      exact mul_dvd_mul_left _ (pow_dvd_pow _ hd.le)
    · change 4*(2^(depth g (.inr j))*s) = _*g.parent s (g.owner (Plan.pure j))
      rw [owner_pure hl,origin_parent b e g hl,mul_assoc]

/-- Semantic version of a table; the scalar pair u,v can be chosen
from the two affine expressions once the primary rows are known. -/
def Residues (g : Grid n (Address σ κ)) (l : ℕ) (r : Fin n → ℤ) :=
  ∀ i, r i ≡ 1 [ZMOD g.dyadic l i]

def Wide (b : σ) (z : Data σ κ) (g : Grid n (Address σ κ)) (S : ℕ) : Prop :=
  ∃ K : ℤ, 1 ≤ K ∧
    (∀ i, |(formula b z g i).k| ≤ K ∧ |(formula b z g i).b| ≤ K) ∧
    K*g.outer+K+g.outer < S ∧ (g.outer:ℤ)*g.outer+(g.outer+2^g.cap) < S

theorem wide_exists (b : σ) (z : Data σ κ) (g : Grid n (Address σ κ)) :
    ∃ R : ℕ, ∀ S : ℕ, R ≤ S → Wide b z g S := by
  let a (i : κ ⊕ Shift σ κ) := (formula b z g i).k.natAbs+(formula b z g i).b.natAbs
  let K : ℤ := 1+↑(Finset.univ.sup a)
  let V := K*g.outer+K+g.outer
  let W := (g.outer:ℤ)*g.outer+(g.outer+2^g.cap)
  refine ⟨V.natAbs+W.natAbs+1,fun S hs => ⟨K,by unfold K;omega,?_,?_,?_⟩⟩
  · intro i
    have hh : a i ≤ Finset.univ.sup a := Finset.le_sup (f := a) (Finset.mem_univ i)
    change (formula b z g i).k.natAbs+(formula b z g i).b.natAbs ≤ _ at hh
    rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs]
    unfold K
    omega
  · change V < S; omega
  · change W < S; omega

theorem outer_one (g : Grid n (Address σ κ)) : 1 ≤ (g.outer:ℤ) := by
  unfold Grid.outer
  omega

theorem make_run (hl : Layout b e g) (hB : ∀ i, 4 ∣ z.B i)
    (hc : c ≡ 1 [ZMOD 4]) (hs : (S:ℤ) ≤ s) (hw : Wide b z g S)
    (hr : Residues g l r) (hr' : ∀ i, |r i| ≤ g.outer*s)
    (hi : T A (2*c) ≤ D A s)
    (h : g.Frame A l Q (T A (2*c)) s E F (column b z e g A) pin r)
    (hm : ∀ i, m ≡ r i [ZMOD 4*(g.row l i).index s]) :
    ∃ K : ℤ, Run b z e g A l Q c s E F m g.outer K r := by
  obtain ⟨K,hK,hf,h₁,h₂⟩ := hw
  have h' : 2*|c| < |s| := by
    have hT (u : ℤ) : T A u.natAbs = T A u := by
      rw [Int.natCast_natAbs]
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]
      · rw [abs_of_nonpos hu,T_neg]
    have hh : (2*c).natAbs < s.natAbs := by
      apply (T_mono h.base).lt_iff_lt.mp
      change (T A (2*c).natAbs:ℝ) < T A s.natAbs
      rw [hT,hT]
      exact_mod_cast hi.trans_lt (D_lt_T h.base s)
    rw [Int.natAbs_mul] at hh
    rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs]
    exact_mod_cast hh
  rw [abs_of_nonneg (by omega : 0 ≤ s)] at h'
  exact ⟨K,hl,h,hm,fun i => (hr i).of_dvd (dvd_mul_right _ _),hc,by omega,
    outer_one g,hK,hr',hf,hB,h₁.trans_le hs,h₂.trans_le hs⟩

structure Solution (b : σ) (z : Data σ κ) (e : Row σ κ ≃ Fin n) (g : Grid n (Address σ κ))
    (c s : ℤ) (r : Fin n → ℤ) (u v : κ → ℤ) : Prop where
  matched : Matches b z e r
  affine : Affines b z e g r
  equations : Equations b z e g c s (output e r)
  halves : Halves z e r u v
  readings : Readings b e r v

structure Valid (b : σ) (z : Data σ κ) (e : Row σ κ ≃ Fin n) : Prop where
  base : z.select b = b
  centers : ∀ i, 4 ∣ z.B i
  forms : ∀ r, ∃ u v, Halves z e r u v

def Cross (g : Grid n (Address σ κ)) (A s : ℤ) :=
  ∀ i j, i ≠ j → IsCoprime (g.parent s i) (D A (g.depthStep*g.parent s j))

structure Represents (b : σ) (z : Data σ κ) (e : Row σ κ ≃ Fin n) (g : Grid n (Address σ κ))
    (A l : ℕ) (L : ℤ) (S : ℕ) (p : Presentation Unit) : Prop where
  regular : ∀ t, p.Regular (fun _ => t)
  forward : ∀ c s : ℤ, c ≡ 1 [ZMOD 4] → s ≡ 1 [ZMOD L] → (S:ℤ) ≤ s →
    T A S+T A (2*c)+1 ≤ D A s → Cross g A s →
    ∀ r u v, Residues g l r → (∀ i, |r i| ≤ s) → Solution b z e g c s r u v →
      p.Accepts (fun _ => T A (2*c))
  reverse : ∀ c : ℤ, c ≡ 1 [ZMOD 4] → p.Accepts (fun _ => T A (2*c)) →
    ∃ s r u v, 0 < s ∧ s ≡ 1 [ZMOD 4] ∧
      Pairwise (fun i j => IsCoprime (g.parent s i) (g.parent s j)) ∧
      Residues g l r ∧ Solution b z e g c s r u v

theorem realizes {p : Presentation Unit} (hl : Layout b e g) (hz : Valid b z e)
    (h : g.Setup (e origin) A l Q M L d) (hw : Wide b z g S)
    (hp : g.Realizes A Q M l S (g.weights A (column b z e g A)) pin
      (fun j => g.read A l j (action b z e g j)) p) :
    Represents b z e g A l L S p := by
  refine ⟨hp.regular,?_,?_⟩
  · intro c s hc hs hs' ht hx r u v hr hr' hsol
    refine g.encode h hp hs hs' ht hx hr hr' (winding (ρ := Product σ κ)
      (α := Wire σ κ) (δ := Shift σ κ) (κ := κ) (π' := σ)) winding_inj ?_
    intro E F hfr
    have hq (i) : IsCoprime (g.parent s i) Q :=
      (Scale.unit_of_lock (Scale.parent_lock hs _)).of_isCoprime_of_dvd_right h.forward.dyadic
    obtain ⟨m,_,hm⟩ := base_class _ _ r Q hfr.parents hq (g.dyadic_dvd h.rows) hr
    have hhi : T A (2*c) ≤ D A s := by have := T_pos h.base S;omega
    have hsize (i) : |r i| ≤ g.outer*s :=
      (hr' i).trans (le_mul_of_one_le_left (by omega) (outer_one g))
    have hm' (i) : m ≡ r i [ZMOD 4*(g.row l i).index s] := by
      rw [g.period_eq];exact hm i
    obtain ⟨K,w⟩ := make_run hl hz.centers hc hs' hw hr hsize hhi hfr hm'
    refine ⟨ports b e g A F s r u v,?_,?_,support hl,source hl hsol.matched,
      step hl h.large,?_⟩
    · rintro (i|i)
      · exact ordinary_class w hsol.equations i
          ((Scale.unit_of_lock (Scale.parent_lock hs _)).of_isCoprime_of_dvd_right h.delta_dvd)
      · exact pure_class w hz.base hsol.equations i
    · rintro (i|i)
      · exact hsol.readings.2 i
      · exact hsol.readings.1 i
    · intro m' hm'' htest
      obtain ⟨_,w'⟩ := make_run hl hz.centers hc hs' hw hr hsize hhi hfr hm''
      exact (Checks w' hsol.halves).mpr ⟨hsol.matched,hsol.affine,
        (equations hl).mpr hsol.equations,htest⟩
  · intro c hc hy
    obtain ⟨s,E,F,m,r,hs,hi,hfr,hm,hr,hr',hcheck⟩ :=
      g.decode h (orients b z e g hl A) hp (T_pos h.base (2*c)) hy
    obtain ⟨_,w⟩ := make_run hl hz.centers hc hs.le hw hr hr' hi hfr hm
    obtain ⟨u,v,hh⟩ := hz.forms r
    obtain ⟨hm',ha,hp',ht⟩ := (Checks w hh).mp hcheck
    have he := (equations hl).mp hp'
    exact ⟨s,r,u,v,by omega,hfr.good.of_dvd ((dvd_mul_right _ _).trans h.rows),
      hfr.parents,hr,hm',ha,he,hh,reverse_ports w hz.base hm' he ht⟩

/-- All coordinates, lengths, the promotion modulus and the two
progressions are fixed before selecting the actual read coefficients. -/
theorem build (b : σ) (κ : Type) [Fintype κ] [DecidableEq κ] :
    ∃ (n : ℕ) (e : Row σ κ ≃ Fin n) (g : Grid n (Address σ κ))
      (A l : ℕ) (Q M L d : ℤ), Layout b e g ∧ g.Setup (e origin) A l Q M L d ∧
      ∀ z : Data σ κ, Valid b z e →
        ∃ (S : ℕ) (p : Presentation Unit), Represents b z e g A l L S p := by
  obtain ⟨n,e,g,hl⟩ := layout (κ := κ) b
  obtain ⟨A,l,Q,M,L,d,h,hp⟩ := g.setup (e origin) (origin_order b e g hl) pin
  refine ⟨n,e,g,A,l,Q,M,L,d,hl,h,fun z hz => ?_⟩
  obtain ⟨R,hR⟩ := wide_exists b z g
  obtain ⟨S,hS,p,hp'⟩ := hp (column b z e g A) (action b z e g) R
  exact ⟨S,p,realizes hl hz h (hR S hS) hp'⟩

end Hqq17.Window.Network

end

-- Rational.Integer.Centers
section

/-!
The integer part of Sun--Xie, Hexagon 2612.00568v1, Lemmas 6.3 and 6.4.
Three positions have independent gains. The tests below use differences
of two affine reads, so no fourth position is needed.
-/

namespace Hqq17.Centers

def linear (a b c x y z : ℤ) := a*x+b*y+c*z

def numerator (a b c x y z : ℤ) := a*y*z+b*x*z+c*x*y

def center (B x : ℤ) := 1+B*x

/-- Half the difference of the two odd affine reads at x. -/
def directRead (B a b c y z : ℤ) := B*b*y + B*c*z - a

def reciprocalRead (B k a b c v w : ℤ) := b*v + c*w - a*(B-k)

theorem direct_read_iff (B a b c x y z : ℤ) :
    center B x ∣ directRead B a b c y z ↔ center B x ∣ linear a b c x y z := by
  have hc : IsCoprime (center B x) B := by
    unfold center
    rw [add_comm]
    exact IsCoprime.add_one_left_of_dvd (dvd_mul_right _ _)
  have he : directRead B a b c y z = B * linear a b c x y z - center B x * a := by
    unfold directRead linear center
    ring
  rw [he, dvd_sub_left (dvd_mul_right _ _), hc.dvd_mul_left_iff]

/-- Here k = B/A, and the center has been made a divisor of 1+A(s-1). -/
theorem reciprocal_read_iff {A k s x u : ℤ} (a b c v w : ℤ)
    (hx : x*u = s) (hl : center (A*k) x ∣ 1 + A*(s-1)) :
    center (A*k) x ∣ reciprocalRead (A*k) k a b c v w ↔
    center (A*k) x ∣ linear a b c u v w := by
  have he : reciprocalRead (A*k) k a b c v w =
      linear a b c u v w - center (A*k) x * (a*u) + (1+A*(s-1))*(a*k) := by
    unfold reciprocalRead linear center
    rw [← hx]
    ring
  rw [he, dvd_add_left (dvd_mul_of_dvd_left hl _), dvd_sub_left (dvd_mul_right _ _)]

private theorem large {B C x : ℤ} (hB : C+1 < B) (hc : 0 ≤ C) (hx : x ≠ 0) :
    C * |x| < |center B x| := by
  have h₁ := mul_le_mul_of_nonneg_right (show C+2 ≤ B by omega) (abs_nonneg x)
  have h₂ := abs_sub_abs_le_abs_add (B*x) 1
  rw [abs_one, abs_mul, abs_of_nonneg (show 0 ≤ B by omega)] at h₂
  unfold center
  rw [add_comm]
  linarith [Int.one_le_abs hx]

private theorem small {d n : ℤ} (hd : d ∣ n) (hn : |n| < |d|) : n = 0 := by
  by_contra h
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hn
  exact (not_le.mpr hn) (by exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hd h)

private theorem bound_linear {x y z m : ℤ} (a b c : ℤ)
    (hx : |x| ≤ m) (hy : |y| ≤ m) (hz : |z| ≤ m) :
    |linear a b c x y z| ≤ (|a|+|b|+|c|)*m := by
  unfold linear
  rw [add_mul, add_mul]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans ?_) ?_
  · rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

private theorem direct_zero {a b c x y z B : ℤ} (hx : x ≠ 0)
    (hxy : |y| ≤ |x|) (hxz : |z| ≤ |x|)
    (hb : |a|+|b|+|c|+1 < B) (h : center B x ∣ linear a b c x y z) :
    linear a b c x y z = 0 :=
  small h ((bound_linear a b c le_rfl hxy hxz).trans_lt
    (large hb (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]) hx))

/-- Use the center on a maximum-modulus operand, including ties. -/
theorem direct_exact {a b c x y z B C D : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hb : |a|+|b|+|c|+1 < B) (hc : |a|+|b|+|c|+1 < C) (hd : |a|+|b|+|c|+1 < D) :
    (center B x ∣ directRead B a b c y z ∧
     center C y ∣ directRead C b c a z x ∧
     center D z ∣ directRead D c a b x y) ↔ linear a b c x y z = 0 := by
  rw [direct_read_iff, direct_read_iff, direct_read_iff]
  have h₁ : linear b c a y z x = linear a b c x y z := by unfold linear; ring
  have h₂ : linear c a b z x y = linear a b c x y z := by unfold linear; ring
  constructor
  · rintro ⟨h,k,l⟩
    by_cases hxy : |y| ≤ |x|
    · by_cases hxz : |z| ≤ |x|
      · exact direct_zero hx hxy hxz hb h
      · rw [← h₂]
        exact direct_zero hz (by omega) (by omega) (by linarith) l
    · by_cases hyz : |z| ≤ |y|
      · rw [← h₁]
        exact direct_zero hy hyz (by omega) (by linarith) k
      · rw [← h₂]
        exact direct_zero hz (by omega) (by omega) (by linarith) l
  · intro h
    simp [h₁,h₂,h]

theorem clear_reciprocal {s x y z u v w : ℤ} (a b c : ℤ)
    (hx : x*u = s) (hy : y*v = s) (hz : z*w = s) :
    linear a b c u v w * (x*y*z) = s * numerator a b c x y z := by
  unfold linear numerator
  linear_combination a*y*z*hx + b*x*z*hy + c*x*y*hz

def twoTests (B x s δ : ℤ) :=
  IsCoprime (center B x) s ∧ IsCoprime (center (2*B) x) s ∧
  center B x ∣ δ ∧ center (2*B) x ∣ δ

theorem pair_dvd {B x s δ N t : ℤ} (h : twoTests B x s δ) (ht : δ*t = s*N) :
    center B x * center (2*B) x ∣ N := by
  have hco : IsCoprime (center B x) (center (2*B) x) :=
    ⟨2,-1,by unfold center; ring⟩
  obtain ⟨h₁,h₂,d₁,d₂⟩ := h
  apply hco.mul_dvd
  · exact h₁.dvd_of_dvd_mul_left (ht ▸ dvd_mul_of_dvd_left d₁ t)
  · exact h₂.dvd_of_dvd_mul_left (ht ▸ dvd_mul_of_dvd_left d₂ t)

private theorem num_bound {x y z m : ℤ} (a b c : ℤ)
    (hx : |x| ≤ m) (hy : |y| ≤ m) (hz : |z| ≤ m) :
    |numerator a b c x y z| ≤ (|a|+|b|+|c|)*(m*m) := by
  have hm := (abs_nonneg x).trans hx
  have h (i j : ℤ) (hi : |i| ≤ m) (hj : |j| ≤ m) : |i*j| ≤ m*m := by
    rw [abs_mul]
    exact mul_le_mul hi hj (abs_nonneg _) hm
  simp only [numerator, mul_assoc]
  exact bound_linear a b c (h _ _ hy hz) (h _ _ hx hz) (h _ _ hx hy)

private theorem num_zero {a b c x y z B : ℤ}
    (hx : x ≠ 0) (hxy : |y| ≤ |x|) (hxz : |z| ≤ |x|)
    (hb : |a|+|b|+|c|+2 < B)
    (h : center B x * center (2*B) x ∣ numerator a b c x y z) :
    numerator a b c x y z = 0 := by
  apply small h
  apply (num_bound a b c le_rfl hxy hxz).trans_lt
  have ha : 0 ≤ |a|+|b|+|c| := by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have hB := large (B := B) (by linarith) ha hx
  have hB' := large (B := 2*B) (C := 1) (by linarith) (by decide) hx
  rw [one_mul] at hB'
  rw [abs_mul, ← mul_assoc]
  exact (mul_lt_mul_of_pos_right hB (abs_pos.mpr hx)).trans_le
    (mul_le_mul_of_nonneg_left hB'.le (abs_nonneg _))

theorem reciprocal_exact {a b c x y z u v w s B C D : ℤ}
    (hs : s ≠ 0) (hx : x*u = s) (hy : y*v = s) (hz : z*w = s)
    (hb : |a|+|b|+|c|+2 < B) (hc : |a|+|b|+|c|+2 < C) (hd : |a|+|b|+|c|+2 < D)
    (t₁ : twoTests B x s (linear a b c u v w))
    (t₂ : twoTests C y s (linear a b c u v w))
    (t₃ : twoTests D z s (linear a b c u v w)) :
    linear a b c u v w = 0 := by
  have ht := clear_reciprocal a b c hx hy hz
  have nx := left_ne_zero_of_mul (hx.symm ▸ hs : x*u ≠ 0)
  have ny := left_ne_zero_of_mul (hy.symm ▸ hs : y*v ≠ 0)
  have nz := left_ne_zero_of_mul (hz.symm ▸ hs : z*w ≠ 0)
  have h₁ : numerator b c a y z x = numerator a b c x y z := by unfold numerator; ring
  have h₂ : numerator c a b z x y = numerator a b c x y z := by unfold numerator; ring
  have hn : numerator a b c x y z = 0 := by
    by_cases hxy : |y| ≤ |x|
    · by_cases hxz : |z| ≤ |x|
      · exact num_zero nx hxy hxz hb (pair_dvd t₁ ht)
      · rw [← h₂]
        exact num_zero nz (by omega) (by omega) (by linarith) (h₂.symm ▸ pair_dvd t₃ ht)
    · by_cases hyz : |z| ≤ |y|
      · rw [← h₁]
        exact num_zero ny hyz (by omega) (by linarith) (h₁.symm ▸ pair_dvd t₂ ht)
      · rw [← h₂]
        exact num_zero nz (by omega) (by omega) (by linarith) (h₂.symm ▸ pair_dvd t₃ ht)
  rw [hn, mul_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_right (mul_ne_zero (mul_ne_zero nx ny) nz)

end Hqq17.Centers

end

-- Rational.Integer.Tests
section

/-!
Uniform incidence of the ordinary ports. Each request has three
positions and two centers per position. Both gains are used for an
inverse request. A direct request can use just the first one.
All the variables on the right of a center read are ordinates at
fixed affine expressions in one row, as required by Lemma 6.2 of
Sun--Xie, Hexagon 2612.00568v1.
-/

namespace Hqq17.Centers

structure Settings where
  B : ℤ
  k : ℤ
  k' : ℤ

def Ready (u : Settings) (x s : ℤ) : Prop :=
  (∃ A : ℤ, u.B = A*u.k ∧ center u.B x ∣ 1+A*(s-1)) ∧
  (∃ A : ℤ, 2*u.B = A*u.k' ∧ center (2*u.B) x ∣ 1+A*(s-1)) ∧
  IsCoprime (center u.B x) s ∧ IsCoprime (center (2*u.B) x) s

def inversePair (t : Settings) (a b c x v w : ℤ) :=
  center t.B x ∣ reciprocalRead t.B t.k a b c v w ∧
  center (2*t.B) x ∣ reciprocalRead (2*t.B) t.k' a b c v w

theorem inverse_pair {t : Settings} {s x u : ℤ} (ht : Ready t x s)
    (hx : x*u = s) (a b c v w : ℤ) :
    inversePair t a b c x v w ↔ twoTests t.B x s (linear a b c u v w) := by
  obtain ⟨⟨A,ha,h₁⟩,⟨C,hc,h₂⟩,hp,hq⟩ := ht
  have h₃ : center t.B x ∣ reciprocalRead t.B t.k a b c v w ↔
      center t.B x ∣ linear a b c u v w := by
    rw [ha] at h₁ ⊢
    exact reciprocal_read_iff _ _ _ _ _ hx h₁
  have h₄ : center (2*t.B) x ∣ reciprocalRead (2*t.B) t.k' a b c v w ↔
      center (2*t.B) x ∣ linear a b c u v w := by
    rw [hc] at h₂ ⊢
    exact reciprocal_read_iff _ _ _ _ _ hx h₂
  rw [inversePair,h₃,h₄,twoTests,and_iff_right hp,and_iff_right hq]

theorem inverse_iff {s x y z u v w : ℤ} {r t p : Settings}
    (hs : s ≠ 0) (hx : x*u=s) (hy : y*v=s) (hz : z*w=s)
    (hr : Ready r x s) (ht : Ready t y s) (hp : Ready p z s)
    {a b c : ℤ} (h₁ : |a|+|b|+|c|+2 < r.B) (h₂ : |a|+|b|+|c|+2 < t.B)
    (h₃ : |a|+|b|+|c|+2 < p.B) :
    (inversePair r a b c x v w ∧ inversePair t b c a y w u ∧
      inversePair p c a b z u v) ↔ numerator a b c x y z = 0 := by
  rw [inverse_pair hr hx,inverse_pair ht hy,inverse_pair hp hz,
    show linear b c a v w u = linear a b c u v w by unfold linear;ring,
    show linear c a b w u v = linear a b c u v w by unfold linear;ring]
  have he := clear_reciprocal a b c hx hy hz
  constructor
  · rintro ⟨hu,hv,hw⟩
    have hh := reciprocal_exact hs hx hy hz h₁ h₂ h₃ hu hv hw
    rw [hh,zero_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hs
  · intro h
    rw [h,mul_zero] at he
    have hxyz : x*y*z ≠ 0 := mul_ne_zero
      (mul_ne_zero (left_ne_zero_of_mul (hx.symm ▸ hs : x*u ≠ 0))
        (left_ne_zero_of_mul (hy.symm ▸ hs : y*v ≠ 0))) (left_ne_zero_of_mul (hz.symm ▸ hs : z*w ≠ 0))
    rw [(mul_eq_zero.mp he).resolve_right hxyz]
    exact ⟨⟨hr.2.2.1,hr.2.2.2,dvd_zero _,dvd_zero _⟩,
      ⟨ht.2.2.1,ht.2.2.2,dvd_zero _,dvd_zero _⟩,
      ⟨hp.2.2.1,hp.2.2.2,dvd_zero _,dvd_zero _⟩⟩

/-- The two actual affine row reads for each difference. -/
def reads (B k a b c v w : ℤ) (inv : Bool) : ℤ × ℤ :=
  if inv then (2*b*v+1,-2*c*w+2*a*(B-k)+1)
  else (2*B*b*v+1,-2*B*c*w+2*a+1)

theorem halves (B k a b c v w : ℤ) (inv : Bool) :
    let δ := if inv then reciprocalRead B k a b c v w else directRead B a b c v w
    let t := reads B k a b c v w inv
    ∃ u : ℤ, t.1 = u+δ ∧ t.2 = u-δ := by
  cases inv
  · exact ⟨B*b*v-B*c*w+a+1,by simp only [reads,directRead,ite_false,Bool.false_eq_true];ring,
      by simp only [reads,directRead,ite_false,Bool.false_eq_true];ring⟩
  · exact ⟨b*v-c*w+a*(B-k)+1,by simp only [reads,reciprocalRead,ite_true];ring,
      by simp only [reads,reciprocalRead,ite_true];ring⟩

end Hqq17.Centers

namespace Hqq17.Circuit

open Centers

variable {σ : Type}

def position (r : Request σ) : Fin 3 → σ := ![r.i,r.j,r.k]

def requestTests (r : Request σ) (v q : σ → ℤ) (t : Fin 3 → Settings) :=
  if r.reciprocal then
    inversePair (t 0) r.a r.b r.c (v r.i) (q r.j) (q r.k) ∧
    inversePair (t 1) r.b r.c r.a (v r.j) (q r.k) (q r.i) ∧
    inversePair (t 2) r.c r.a r.b (v r.k) (q r.i) (q r.j)
  else
    center (t 0).B (v r.i) ∣ directRead (t 0).B r.a r.b r.c (v r.j) (v r.k) ∧
    center (t 1).B (v r.j) ∣ directRead (t 1).B r.b r.c r.a (v r.k) (v r.i) ∧
    center (t 2).B (v r.k) ∣ directRead (t 2).B r.c r.a r.b (v r.i) (v r.j)

theorem requestTests_iff (r : Request σ) (v q : σ → ℤ) (t : Fin 3 → Settings)
    (hv : ∀ i, v i ≠ 0) {s : ℤ} (hs : s ≠ 0)
    (hr : r.reciprocal → ∀ i, v (position r i)*q (position r i) = s ∧
      Ready (t i) (v (position r i)) s)
    (hb : ∀ i, |r.a|+|r.b|+|r.c|+2 < (t i).B) :
    requestTests r v q t ↔ r.holds v := by
  unfold requestTests Request.holds
  split
  · rename_i h
    exact inverse_iff hs (hr h 0).1 (hr h 1).1 (hr h 2).1
      (hr h 0).2 (hr h 1).2 (hr h 2).2 (hb 0) (hb 1) (hb 2)
  · exact direct_exact (hv _) (hv _) (hv _) (by linarith [hb 0])
      (by linarith [hb 1]) (by linarith [hb 2])

/-- Reciprocal positions never use the unpromoted raw rows. -/
theorem inverse_regular {n m : ℕ} (D : ℤ) (q : Fin n → ℤ)
    (gs : Fin m → Gate (Fin n)) {r : Request (Row n m)}
    (hr : r ∈ circuit D q gs) (ht : r.reciprocal) (i : Fin 3) :
    regular D q (position r i) = D := by
  simp only [circuit,List.mem_append,List.mem_map,List.mem_flatMap] at hr
  rcases hr with ⟨j,_,rfl⟩ | ⟨j,_,h⟩
  · cases ht
  cases hg : gs j with
  | const =>
    rw [hg] at h
    simp only [gateBlock,List.mem_singleton] at h
    subst r
    cases ht
  | add =>
    rw [hg] at h
    simp only [gateBlock,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> cases ht
  | mul =>
    rw [hg] at h
    simp only [gateBlock,mulBlock,sqBlock,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false] at h
    rcases h with (((h | h) | h) | h) <;>
      repeat' first | (rcases h with rfl | h) | (subst r)
    all_goals first | (solve | cases ht) | (fin_cases i <;> rfl)

/-- All promoted values have a common positive multiple which is a unit
at every fixed prime of the promotion step. -/
theorem common_value {D : ℤ} (hd : 1 < D) {n m : ℕ} (q : Fin n → ℤ)
    (v : Row n m → ℤ) (h : ∀ i, good (regular D q i) (v i)) :
    ∃ V : ℤ, 0 < V ∧ IsCoprime V D ∧ ∀ i, regular D q i = D → v i ∣ V := by
  classical
  let S := Finset.univ.filter fun i => regular (m := m) D q i = D
  have hg (i : Row n m) (hi : i ∈ S) : good D (v i) := by
    have ht := h i
    rw [(Finset.mem_filter.mp hi).2] at ht
    exact ht
  refine ⟨∏ i ∈ S, |v i|,?_,?_,?_⟩
  · exact Finset.prod_pos (fun i hi => abs_pos.mpr ((hg i hi).ne hd))
  · exact IsCoprime.prod_left fun i hi =>
      (hg i hi).unit.of_isCoprime_of_dvd_left (abs_dvd_self _)
  · intro i hi
    exact (self_dvd_abs _).trans (Finset.dvd_prod_of_mem (fun j => |v j|)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩))

theorem odd_of_good {d v : ℤ} (hd : 2 ∣ d) (h : good d v) : Odd v := by
  obtain ⟨a,ha⟩ := hd.trans h
  exact ⟨a,by linarith⟩

/-- Gains with disjoint dyadic orders work for every choice of odd
operands, even for repeated positions holding the same integer. -/
theorem separate_gains {i j : ℕ} (hij : i < j) {x B y : ℤ}
    (hb : B ≠ 0) (hx : Odd x) : B*2^i*x ≠ B*2^j*y := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hij
  intro h
  rw [hk,pow_add,pow_succ] at h
  have he : x = 2*(2^k*y) := by
    apply mul_left_cancel₀ (mul_ne_zero hb (pow_ne_zero i (by decide : (2:ℤ) ≠ 0)))
    linear_combination h
  obtain ⟨u,hu⟩ := hx
  omega

theorem gains_injective (rank : σ → ℕ) (hi : Function.Injective rank)
    {B : ℤ} (hb : B ≠ 0) {v : σ → ℤ} (hv : ∀ i, Odd (v i)) :
    Function.Injective fun i => B*2^(rank i)*v i := by
  intro i j h
  rcases lt_trichotomy (rank i) (rank j) with hh | hh | hh
  · exact (separate_gains hh hb (hv i) h).elim
  · exact hi hh
  · exact (separate_gains hh hb (hv j) h.symm).elim

theorem ready {s A A' B k k' x : ℤ} (hb : B = A*k) (hb' : 2*B = A'*k')
    (h : center B x ∣ Scale.parent A s) (h' : center (2*B) x ∣ Scale.parent A' s)
    (hc : IsCoprime (Scale.parent A s) s) (hc' : IsCoprime (Scale.parent A' s) s) :
    Ready ⟨B,k,k'⟩ x s :=
  ⟨⟨A,hb,h⟩,⟨A',hb',h'⟩,hc.of_isCoprime_of_dvd_left h,hc'.of_isCoprime_of_dvd_left h'⟩

end Hqq17.Circuit

end

-- Rational.Integer.Direct
section

/-!
Specialization to the three cyclic readings of each request. Each
position has two ordinary parents. The second parent reads zero for a
direct request. Reciprocal tests use both gains, B and 2B.
-/

namespace Hqq17.Window.Wiring


open Network Circuit Centers

variable {σ ι : Type}

set_option synthInstance.maxSize 2048 in
abbrev Slot (ι : Type) := (ι × Fin 3) × Bool

set_option synthInstance.maxSize 2048 in
def rotate (r : Request σ) (i : Fin 3) : Request σ :=
  ⟨r.reciprocal,position r i,![r.j,r.k,r.i] i,![r.k,r.i,r.j] i,
   ![r.a,r.b,r.c] i,![r.b,r.c,r.a] i,![r.c,r.a,r.b] i⟩

set_option synthInstance.maxSize 2048 in
def gain (t : Settings) (h : Bool) := if h then 2*t.B else t.B
set_option synthInstance.maxSize 2048 in
def shift (t : Settings) (h : Bool) := if h then t.k' else t.k

set_option synthInstance.maxSize 2048 in
def plus (r : Request σ) (t : Settings) (h : Bool) : Form (Wire σ (Slot ι)) :=
  if r.reciprocal then ⟨partner r.j,2*r.b,1⟩
  else if h then ⟨val r.j,0,1⟩ else ⟨val r.j,2*t.B*r.b,1⟩

set_option synthInstance.maxSize 2048 in
def minus (r : Request σ) (t : Settings) (h : Bool) : Form (Wire σ (Slot ι)) :=
  if r.reciprocal then ⟨partner r.k,-2*r.c,2*r.a*(gain t h-shift t h)+1⟩
  else if h then ⟨val r.k,0,1⟩ else ⟨val r.k,-2*t.B*r.c,2*r.a+1⟩

set_option synthInstance.maxSize 2048 in
def reading (r : Request σ) (t : Settings) (h : Bool) (x y : σ → ℤ) :=
  if r.reciprocal then reciprocalRead (gain t h) (shift t h) r.a r.b r.c (y r.j) (y r.k)
  else if h then 0 else directRead t.B r.a r.b r.c (x r.j) (x r.k)

set_option synthInstance.maxSize 2048 in
theorem formulas (r : Request σ) (t : Settings) (h : Bool)
    (v : Wire σ (Slot ι) → ℤ) :
    let d := reading r t h (v ∘ val) (v ∘ partner)
    ∃ u : ℤ, (plus r t h).eval v = u+d ∧ (minus r t h).eval v = u-d := by
  intro d
  by_cases hi : r.reciprocal
  · refine ⟨r.b*v (partner r.j)-r.c*v (partner r.k)+r.a*(gain t h-shift t h)+1,?_,?_⟩ <;>
      simp only [d,plus,minus,reading,ite_eq_left hi,Form.eval,Function.comp_apply,reciprocalRead] <;>
      ring
  cases h
  · refine ⟨t.B*r.b*v (val r.j)-t.B*r.c*v (val r.k)+r.a+1,?_,?_⟩ <;>
      simp [d,plus,minus,reading,hi,Form.eval,directRead] <;> ring
  · exact ⟨1,by simp [d,plus,reading,hi,Form.eval],by simp [d,minus,reading,hi,Form.eval]⟩

set_option synthInstance.maxSize 2048 in
theorem cycle (r : Request σ) (x y : σ → ℤ) (t : Fin 3 → Settings) :
    (∀ i h, Centers.center (gain (t i) h) (x (position r i)) ∣
      reading (rotate r i) (t i) h x y) ↔ requestTests r x y t := by
  by_cases hi : r.reciprocal
  · simp [requestTests,hi,Fin.forall_fin_succ,Bool.forall_bool,reading,rotate,
      position,gain,shift,inversePair]
  · simp [requestTests,hi,Fin.forall_fin_succ,Bool.forall_bool,reading,rotate,
      position,gain]

variable (input : σ) (select : σ → σ) (R : ι → Request σ) (t : ι → Fin 3 → Settings)

set_option synthInstance.maxSize 2048 in
def data : Data σ (Slot ι) where
  input := input
  select := select
  operand := fun ⟨⟨j,i⟩,_⟩ => position (R j) i
  B := fun ⟨⟨j,i⟩,h⟩ => gain (t j i) h
  plus := fun ⟨⟨j,i⟩,h⟩ => plus (rotate (R j) i) (t j i) h
  minus := fun ⟨⟨j,i⟩,h⟩ => minus (rotate (R j) i) (t j i) h

variable {n : ℕ} (e : Network.Row σ (Slot ι) ≃ Fin n)

set_option synthInstance.maxSize 2048 in
theorem halves (r : Fin n → ℤ) :
    ∃ u v, Halves (data input select R t) e r u v := by
  let x := output e r
  let v : Slot ι → ℤ := fun ⟨⟨j,i⟩,h⟩ =>
    reading (rotate (R j) i) (t j i) h (x ∘ val) (x ∘ partner)
  have h (i : Slot ι) : ∃ u, ((data input select R t).plus i).eval x = u+v i ∧
      ((data input select R t).minus i).eval x = u-v i := by
    rcases i with ⟨⟨j,i⟩,h⟩
    exact formulas (rotate (R j) i) (t j i) h x
  choose u hu using h
  exact ⟨u,v,hu⟩

set_option synthInstance.maxSize 2048 in
theorem tests {r : Fin n → ℤ} {u v : Slot ι → ℤ}
    (hh : Halves (data input select R t) e r u v)
    (hc : ∀ i, output e r (Network.center i) = Centers.center ((data input select R t).B i)
      (output e r (val ((data input select R t).operand i)))) :
    (∀ i, output e r (Network.center i) ∣ v i) ↔
      ∀ j, requestTests (R j) (output e r ∘ val) (output e r ∘ partner) (t j) := by
  have hv (j : ι) (i : Fin 3) (h : Bool) :
      v ((j,i),h) = reading (rotate (R j) i) (t j i) h
        (output e r ∘ val) (output e r ∘ partner) := by
    obtain ⟨w,hp,hm⟩ := formulas (rotate (R j) i) (t j i) h (output e r)
    obtain ⟨hp',hm'⟩ := hh ((j,i),h)
    change (plus (rotate (R j) i) (t j i) h).eval (output e r) = _ at hp'
    change (minus (rotate (R j) i) (t j i) h).eval (output e r) = _ at hm'
    rw [hp] at hp'
    rw [hm] at hm'
    omega
  constructor
  · intro hu j
    apply (cycle _ _ _ _).mp
    intro i h
    have hf := hu ((j,i),h)
    rw [hc,hv] at hf
    exact hf
  · rintro hu ⟨⟨j,i⟩,h⟩
    rw [hc,hv]
    exact (cycle _ _ _ _).mpr (hu j) i h

open Incidence

variable {input select R t e}
variable [Fintype ι]

set_option synthInstance.maxSize 2048 in
/-- Double the rank at a paired center and put its partner immediately
after it. The complementary rows receive all their ranks in a disjoint
interval, without a dependent pattern match on the expanded sum type. -/
theorem extend_rank (f : Slot ι → Fin n) (hf : Function.Injective f) :
    ∃ w : Fin n → ℕ, Function.Injective w ∧
      ∀ j h, w (f (j,h)) = 2*rank j+h.toNat := by
  classical
  let a (u : Slot ι) := 2*rank u.1+u.2.toNat
  let H := 2*Fintype.card (ι × Fin 3)
  have hlo (i : Slot ι) : a i < H := by
    have := rank_lt i.1
    unfold a H
    have hh : i.2.toNat ≤ 1 := by cases i.2 <;> decide
    omega
  have hi : Function.Injective a := by
    rintro ⟨j,h⟩ ⟨k,q⟩ he
    have h₁ : rank j = rank k := by
      cases h <;> cases q <;> simp [a,Bool.toNat] at he <;> omega
    have h₂ : j = k := rank_inj h₁
    subst k
    cases h <;> cases q <;> simp [a,Bool.toNat] at he ⊢ <;> omega
  let w (i : Fin n) := if h : ∃ j, f j = i then a h.choose else H+i.val
  have hw (j) : w (f j) = a j := by
    have hh : ∃ k, f k = f j := ⟨j,rfl⟩
    unfold w
    rw [dite_eq_left hh,hf hh.choose_spec]
  refine ⟨w,?_,fun j h => hw (j,h)⟩
  intro i j h
  by_cases h₁ : ∃ k, f k = i
  · obtain ⟨k,rfl⟩ := h₁
    rw [hw] at h
    by_cases h₂ : ∃ u, f u = j
    · obtain ⟨u,rfl⟩ := h₂
      rw [hw] at h
      exact congrArg f (hi h)
    · simp only [w,dite_eq_right h₂] at h
      have := hlo k
      omega
  simp only [w,dite_eq_right h₁] at h
  split at h
  · rename_i h₂
    have := hlo h₂.choose
    omega
  · exact Fin.ext (by omega)

set_option synthInstance.maxSize 2048 in
def loc (e : Network.Row σ (Slot ι) ≃ Fin n) (i : Slot ι) :=
  e (primary (Network.center i))

set_option synthInstance.maxSize 2048 in
theorem loc_injective (e : Network.Row σ (Slot ι) ≃ Fin n) : Function.Injective (loc e) := by
  intro i j h
  exact center_inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (e.injective h))))

set_option synthInstance.maxSize 2048 in
structure Calibrated (R : ι → Request σ) (e : Network.Row σ (Slot ι) ≃ Fin n)
    (g : Grid n (Address σ (Slot ι))) (L : ℤ) (t : ι → Fin 3 → Settings) : Prop where
  big : ∀ j i, |(R j).a|+|(R j).b|+|(R j).c|+2 < (t j i).B
  gains : ∃ (w : Fin n → ℕ) (G : ℤ), Function.Injective w ∧ 1 < G ∧ L ∣ G ∧
    ∀ j i h, gain (t j i) h = G*2^(w (loc e ((j,i),h)))
  slopes : ∀ j i h, gain (t j i) h =
    slope e g ((j,i),h) * shift (t j i) h

variable {g : Grid n (Address σ (Slot ι))} {A l : ℕ} {b : σ} {Q M L d : ℤ}
variable [Fintype σ] [DecidableEq σ] [DecidableEq ι]

set_option synthInstance.maxSize 2048 in
theorem calibrate (R : ι → Request σ) (h : g.Setup (e origin) A l Q M L d) :
    ∃ t : ι → Fin 3 → Settings, Calibrated R e g L t := by
  obtain ⟨w,hw,hpair⟩ := extend_rank (loc e) (loc_injective e)
  let a (j : ι) := (R j).a.natAbs+(R j).b.natAbs+(R j).c.natAbs+3
  let G := L*(2+↑(Finset.univ.sup a):ℤ)
  have hL := h.forward.large
  have hg : 2+(↑(Finset.univ.sup a):ℤ) ≤ G :=
    le_mul_of_one_le_left (by positivity) hL.le
  have hg' : 1 < G :=
    lt_of_lt_of_le (by linarith [Int.natCast_nonneg (Finset.univ.sup a)]) hg
  have hd : L ∣ G := dvd_mul_right _ _
  let B (j : ι) (i : Fin 3) := G*2^(w (loc e ((j,i),false)))
  have he (j i) : 2*B j i = G*2^(w (loc e ((j,i),true))) := by
    unfold B
    rw [hpair,hpair]
    rw [show Bool.toNat false = 0 from rfl,show Bool.toNat true = 1 from rfl,Nat.add_zero]
    rw [pow_succ]
    ring
  have hk (j i q) : slope e g ((j,i),q) ∣ G*2^(w (loc e ((j,i),q))) :=
    dvd_mul_of_dvd_left ((h.forward.slopes (loc e ((j,i),q))).trans hd) _
  choose k hk using hk
  let t (j i) : Settings := ⟨B j i,k j i false,k j i true⟩
  refine ⟨t,fun j i => ?_,⟨w,G,hw,hg',hd,fun j i q => ?_⟩,fun j i q => ?_⟩
  · have hs : a j ≤ Finset.univ.sup a := Finset.le_sup (f := a) (Finset.mem_univ j)
    have hb : G ≤ B j i := le_mul_of_one_le_right (by omega) (one_le_pow₀ (by decide))
    change _ < B j i
    have hv : |(R j).a|+|(R j).b|+|(R j).c|+3 ≤ (↑(Finset.univ.sup a):ℤ) := by
      rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs,Int.abs_eq_natAbs]
      exact_mod_cast hs
    linarith
  · cases q
    · rfl
    · exact he j i
  · cases q
    · exact hk j i false
    · exact (he j i).trans (hk j i true)

set_option synthInstance.maxSize 2048 in
theorem Calibrated.dvd (hc : Calibrated R e g L t) (i : Slot ι) :
    L ∣ (data input select R t).B i := by
  obtain ⟨w,G,_,_,hd,hg⟩ := hc.gains
  rcases i with ⟨⟨j,i⟩,q⟩
  change L ∣ gain (t j i) q
  rw [hg];exact dvd_mul_of_dvd_left hd _

set_option synthInstance.maxSize 2048 in
theorem valid (hc : Calibrated R e g L t) (h : g.Setup (e origin) A l Q M L d)
    (hb : select b = b) : Valid b (data input select R t) e :=
  ⟨hb,fun i => ((dvd_mul_right 4 ((2:ℤ)^l)).trans h.rows).trans
    (h.forward.dyadic.trans (hc.dvd i)),halves _ _ _ _ _⟩

set_option synthInstance.maxSize 2048 in
theorem readings_iff {r : Fin n → ℤ} {u v : Slot ι → ℤ} {c s : ℤ}
    (hc : Calibrated R e g L t) (hl : Layout b e g) (hs : s ≠ 0)
    (hsel : ∀ j, (R j).reciprocal → ∀ i, select (position (R j) i) = position (R j) i)
    (hsep : Pairwise (fun i j => IsCoprime (g.parent s i) (g.parent s j)))
    (hx : ∀ i, output e r (val i) ≠ 0)
    (hcen : ∀ i, output e r (Network.center i) = Centers.center ((data input select R t).B i)
      (output e r (val ((data input select R t).operand i))))
    (he : Equations b (data input select R t) e g c s (output e r))
    (hh : Halves (data input select R t) e r u v) :
    (∀ i, output e r (Network.center i) ∣ v i) ↔
      ∀ j, (R j).holds (output e r ∘ val) := by
  rw [tests _ _ _ _ _ hh hcen]
  apply forall_congr'
  intro j
  refine requestTests_iff _ _ _ _ hx hs (fun hj i => ?_) (hc.big j)
  have hu := he.reciprocal (position (R j) i)
  change output e r (val (select (position (R j) i)))*_ = _ at hu
  rw [hsel j hj i] at hu
  refine ⟨hu,?_⟩
  have hd (q : Bool) :
      Centers.center (gain (t j i) q) (output e r (val (position (R j) i))) ∣
        Scale.parent (slope e g ((j,i),q)) s := by
    have hf := he.factors ((j,i),q)
    rw [hcen] at hf
    exact ⟨_,hf.symm⟩
  have hp (q : Bool) : IsCoprime (Scale.parent (slope e g ((j,i),q)) s) s := by
    have hne : loc e ((j,i),q) ≠ e origin := e.injective.ne (by intro h;cases h)
    have h : IsCoprime (g.parent s (loc e ((j,i),q))) (g.parent s (e origin)) := hsep hne
    rw [origin_parent b e g hl] at h
    exact h
  have h₁ : (t j i).B = slope e g ((j,i),false)*(t j i).k := hc.slopes j i false
  have h₂ : 2*(t j i).B = slope e g ((j,i),true)*(t j i).k' := hc.slopes j i true
  exact Circuit.ready h₁ h₂ (hd false) (hd true) (hp false) (hp true)

set_option synthInstance.maxSize 2048 in
theorem affines_center {r : Fin n → ℤ} (h : Affines b (data input select R t) e g r) :
    ∀ i, output e r (Network.center i) = Centers.center ((data input select R t).B i)
      (output e r (val ((data input select R t).operand i))) := by
  intro i
  rw [Centers.center,add_comm]
  exact h (.inl i)

set_option synthInstance.maxSize 2048 in
theorem wire_odd {r : Fin n → ℤ} (hr : Residues g l r) (i : Wire σ (Slot ι)) :
    Odd (output e r i) := by
  apply Grid.odd_of_class _ (hr (e (primary i)))
  exact dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ 4) _

set_option synthInstance.maxSize 2048 in
theorem wire_ne {r : Fin n → ℤ} (hr : Residues g l r) (i : Wire σ (Slot ι)) :
    output e r i ≠ 0 := by
  obtain ⟨k,hk⟩ := wire_odd (e := e) hr i
  omega

set_option synthInstance.maxSize 2048 in
theorem reverse {S : ℕ} {p : Presentation Unit} {c : ℤ}
    (hc : Calibrated R e g L t) (hl : Layout b e g)
    (hsel : ∀ j, (R j).reciprocal → ∀ i, select (position (R j) i) = position (R j) i)
    (hp : Represents b (data input select R t) e g A l L S p)
    (hc' : c ≡ 1 [ZMOD 4]) (hy : p.Accepts (fun _ => Lucas.T A (2*c))) :
    ∃ y : σ → ℤ, y b = 1 ∧ y input = c ∧ (∀ j, (R j).holds y) ∧
      ∀ i, good (g.dyadic l (e (primary (val i)))) (y i) := by
  obtain ⟨s,r,u,v,hs,_,hsep,hr,hsol⟩ := hp.reverse c hc' hy
  let G := output e r (val b)
  have hG : G ≠ 0 := wire_ne (e := e) hr _
  have hdiv (i : σ) : ∃ x, output e r (val i) = G*x := hsol.readings.1 i
  choose y hy' using hdiv
  have hscale : (output e r ∘ val) = fun i => G*y i := funext hy'
  have htest := (readings_iff hc hl hs.ne' hsel hsep
    (fun i => wire_ne (e := e) hr (val i)) (affines_center hsol.affine) hsol.equations
      hsol.halves).mp hsol.readings.2
  rw [hscale] at htest
  refine ⟨y,?_,?_,fun j => (scaled_request (R j) G hG y).mp (htest j),fun i => ?_⟩
  · apply mul_left_cancel₀ hG
    rw [mul_one]
    exact (hy' b).symm
  · exact mul_left_cancel₀ hG ((hy' input).symm.trans hsol.equations.input)
  · have he : r (e origin) = G := hsol.matched (.inl ())
    have hg := hr (e origin)
    rw [he,Grid.dyadic,origin_order b e g hl,Nat.sub_zero] at hg
    let q := g.dyadic l (e (primary (val i)))
    have hq : q ∣ 4*2^l := g.dyadic_dvd (dvd_refl _) _
    have hx := hr (e (primary (val i)))
    have ha : G*y i ≡ 1 [ZMOD q] := (hy' i) ▸ (show output e r (val i) ≡ 1 [ZMOD q] from hx)
    have hh := ((hg.of_dvd hq).mul_right (y i)).symm.trans ha
    rw [one_mul] at hh
    exact hh.symm.dvd

end Hqq17.Window.Wiring

/-!
The forward supply of arbitrarily large valid rows. The gauge is fixed
before the slow index. This allows every main and center value to be
absorbed by a sufficiently large slow index. Quotient rows are bounded
instead by the lower bound on the gauge.
-/

namespace Hqq17.Window.Wiring


open Network Incidence Incidence.Plan Lucas Circuit

variable {σ ι : Type} [Fintype ι] [Fintype σ] [DecidableEq σ] [DecidableEq ι]
variable {n A l S : ℕ} {b input : σ} {select : σ → σ} {R : ι → Request σ}
variable {t : ι → Fin 3 → Centers.Settings}
variable {e : Network.Row σ (Slot ι) ≃ Fin n} {g : Grid n (Address σ (Slot ι))}
variable {Q M L d c s a H : ℤ}

set_option synthInstance.maxSize 2048 in
def operandAt (b : σ) (z : Data σ (Slot ι)) : Network.Row σ (Slot ι) → σ :=
  Sum.elim (fun _ => b) (Sum.elim (fun _ => b)
    (Sum.elim (Sum.elim (fun _ => b) (Sum.elim (fun _ => b) (Sum.elim z.operand (fun _ => b))))
      (fun _ => b)))

set_option synthInstance.maxSize 2048 in
theorem large_gains (hc : Calibrated R e g L t) (i : Slot ι) :
    1 < (data input select R t).B i := by
  obtain ⟨w,G,_,hG,_,hg⟩ := hc.gains
  rcases i with ⟨⟨j,i⟩,q⟩
  change 1 < gain (t j i) q
  rw [hg]
  exact hG.trans_le (le_mul_of_one_le_right (by omega) (one_le_pow₀ (by decide)))

set_option synthInstance.maxSize 2048 in
theorem center_lower {B y a : ℤ} (hb : 1 < B) (hy : y ≠ 0) (ha : 1 ≤ a) :
    a ≤ |1+B*(a*y)| := by
  have hy' : 1 ≤ |y| := by have := abs_pos.mpr hy; omega
  have h : 2*a ≤ |B*(a*y)| := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by omega : 0 ≤ a),abs_of_nonneg (by omega : 0 ≤ B)]
    exact mul_le_mul (by omega) (le_mul_of_one_le_right (by omega) hy') (by omega) (by omega)
  have hh := abs_add_le (1+B*(a*y)) (-1)
  rw [← sub_eq_add_neg,add_sub_cancel_left,abs_neg,abs_one] at hh
  omega

set_option synthInstance.maxSize 2048 in
theorem quotient_bound {p x u : ℤ} (hp : 0 < p) (hx : H*p ≤ |x|)
    (h : |x*u| ≤ p*s) :
    H * |u| ≤ s := by
  rw [abs_mul] at h
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,mul_comm p H]
  exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans h

set_option synthInstance.maxSize 2048 in
theorem affine_bound {x s k b K : ℤ} (hk : |k| ≤ K) (hb : |b| ≤ K)
    (hs : 2*K ≤ s) (hx : 2*K * |x| ≤ s) :
    |k*x+b| ≤ s := by
  have h := abs_add_le (k*x) b
  rw [abs_mul] at h
  linarith [mul_le_mul_of_nonneg_right hk (abs_nonneg x)]

set_option synthInstance.maxSize 2048 in
theorem bound_family {α : Type} [Fintype α] (v : α → ℤ) :
    ∃ B : ℤ, ∀ i, v i ≤ B := by
  refine ⟨↑(Finset.univ.sup fun i => (v i).natAbs), fun i => ?_⟩
  have h := Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i)
  omega

set_option synthInstance.maxSize 2048 in
theorem supplies (h : g.Setup (e origin) A l Q M L d) (hc : Calibrated R e g L t)
    (z : Data σ (Slot ι)) (hz : z = data input select R t)
    (y : σ → ℤ) (hy : ∀ i, Odd (y i))
    {V : ℤ} (hv : 0 < V) (hd : IsCoprime V d) (C : ℤ) :
    ∃ a : ℤ, C ≤ a ∧ a ≡ 1 [ZMOD Q] ∧
      ∀ T : ℤ, ∃ s : ℤ, T ≤ s ∧ s ≡ 1 [ZMOD L] ∧ V*a ∣ s ∧
        (∀ i, 1+z.B i*(a*y (z.operand i)) ∣ g.parent s (loc e i)) ∧
        Pairwise (fun i j => IsCoprime (g.parent s i) (g.parent s j)) ∧ Cross g A s := by
  subst z
  let z := data input select R t
  obtain ⟨w,G,hw,hG,hg,hg'⟩ := hc.gains
  let Y (i : Fin n) := y (operandAt input z (e.symm i))
  let coeff (i : Fin n) := G*2^(w i)*Y i
  have hY (i) : Odd (Y i) := hy _
  have hn (i) : coeff i ≠ 0 := by
    have hu : Y i ≠ 0 := by obtain ⟨k,hk⟩ := hY i;omega
    exact mul_ne_zero (mul_ne_zero (by omega) (by positivity)) hu
  have hi : Function.Injective coeff := gains_injective w hw (by omega) hY
  obtain ⟨a,ha,hq,hh⟩ := Scale.scales h.base h.forward hv
    (hd.of_isCoprime_of_dvd_right h.multiple) (hd.of_isCoprime_of_dvd_right h.period)
    coeff (fun i _ => hn i)
    (fun _ _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hg _) _)
    (fun _ _ _ _ h' => hi.ne h') C
  refine ⟨a,ha,hq,fun T => ?_⟩
  obtain ⟨s,hs,hL,hd',hh',_,hp,hx⟩ := hh T
  refine ⟨s,hs,hL,hd',fun i => ?_,fun _ _ h => hp _ _ h,hx⟩
  have hh'' := hh' (loc e i) (e.injective.ne (by intro h;cases h))
  have h₁ : Y (loc e i) = y (z.operand i) := by
    unfold Y loc
    rw [Equiv.symm_apply_apply]
    rfl
  have h₂ : z.B i = G*2^(w (loc e i)) := by
    rcases i with ⟨⟨j,i⟩,q⟩
    exact hg' j i q
  change 1+z.B i*(a*y (z.operand i)) ∣ g.parent s (loc e i)
  rw [h₂,show G*2^w (loc e i)*(a*y (z.operand i)) = coeff (loc e i)*a by
    unfold coeff;rw [h₁];ring]
  exact hh''

variable {z : Data σ (Slot ι)}

set_option synthInstance.maxSize 2048 in
theorem extend_classes (hl : Layout b e g) (h : g.Setup (e origin) A l Q M L d)
    (x : Wire σ (Slot ι) → ℤ) (hb : x (val b) ≡ 1 [ZMOD Q])
    (hf : ∀ i, x (Network.first b z i) ≡ 1 [ZMOD Q])
    (hx : ∀ i, x i ≡ 1 [ZMOD g.dyadic l (e (primary i))]) :
    Residues g l (Network.extend b z e g x) := by
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [extend_at]
  have hweak (a : Wire σ (Slot ι)) (i) :
      x a ≡ 1 [ZMOD g.dyadic l (e (late i))] := by
    apply (hx a).of_dvd
    exact mul_dvd_mul_left 4 (pow_dvd_pow (2:ℤ)
      (Nat.sub_le_sub_left (primary_order b e g hl a i) l))
  rcases j with ⟨⟩ | j | j | j | ⟨j,k,p⟩
  · exact hb.of_dvd (g.dyadic_dvd h.rows _)
  · exact (hf j.1).of_dvd (g.dyadic_dvd h.rows _)
  · exact hx j
  · exact hweak j (.inl j)
  · let a := term b z g j k
    let q := if p then -a.k else a.k
    change q*x a.arg+(1-q) ≡ 1 [ZMOD g.dyadic l (e (shifted (j,k,p)))]
    simpa [shifted] using
      ((hweak a.arg (.inr (j,k,p))).mul_left q).add_right (1-q)

set_option synthInstance.maxSize 2048 in
theorem extend_bounds (b : σ) (z : Data σ (Slot ι))
    (e : Network.Row σ (Slot ι) ≃ Fin n) (g : Grid n (Address σ (Slot ι)))
    (x : Wire σ (Slot ι) → ℤ) {K : ℤ} (hk : 1 ≤ K)
    (hf : ∀ i, |(formula b z g i).k| ≤ K ∧ |(formula b z g i).b| ≤ K)
    (hs : 2*K ≤ s) (hx : ∀ i, 2*K * |x i| ≤ s) :
    ∀ i, |Network.extend b z e g x i| ≤ s := by
  have hv (i) : |x i| ≤ s :=
    (le_mul_of_one_le_left (abs_nonneg _) (by omega : 1 ≤ 2*K)).trans (hx i)
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [extend_at]
  rcases j with ⟨⟩ | j | j | j | j
  · exact hv _
  · exact hv _
  · exact hv _
  · exact hv _
  · exact affine_bound (hf (.inr j)).1 (hf (.inr j)).2 hs (hx _)

set_option synthInstance.maxSize 2048 in
/-- Integer reciprocals and center complements are exact quotients.
Their low bits follow by multiplication, and their sizes by division
by the gauge lower bound. -/
theorem fill_wires (h : g.Setup (e origin) A l Q M L d) (hc : Calibrated R e g L t)
    (hb : select b = b) (y : σ → ℤ) (hy : ∀ i, y i ≠ 0) (hyb : y b = 1)
    (hyi : y input = c) (hweak : ∀ i, good (g.dyadic l (e (primary (val i)))) (y i))
    (hstrong : ∀ i, good d (y (select i)))
    {K : ℤ} (hk : 1 ≤ K) (ha : 2*K*2^g.cap ≤ a) (hq : a ≡ 1 [ZMOD Q])
    (hs : 2*K ≤ s) (hL : s ≡ 1 [ZMOD L])
    (hval : ∀ i, 2*K * |a*y i| ≤ s)
    (hcenter : ∀ i, 2*K * |1+(data input select R t).B i*(a*y ((data input select R t).operand i))| ≤ s)
    (hd : ∀ i, a*y (select i) ∣ s)
    (he : ∀ i, 1+(data input select R t).B i*(a*y ((data input select R t).operand i)) ∣
      g.parent s (loc e i)) :
    let z := data input select R t
    ∃ x : Wire σ (Slot ι) → ℤ, (∀ i, x (val i) = a*y i) ∧
      (∀ i, x (Network.center i) = 1+z.B i*x (val (z.operand i))) ∧
      Equations b z e g c s x ∧ (∀ i, 2*K * |x i| ≤ s) ∧
      (∀ i, x (Network.first b z i) ≡ 1 [ZMOD Q]) ∧
      ∀ i, x i ≡ 1 [ZMOD g.dyadic l (e (primary i))] := by
  intro z
  let X (i) := a*y i
  let B (i) := 1+z.B i*X (z.operand i)
  have hd' (i) : ∃ u, s = X (select i)*u := hd i
  have he' (i) : ∃ w, g.parent s (loc e i) = B i*w := he i
  choose u hu using hd'
  choose w hw using he'
  let x : Wire σ (Slot ι) → ℤ := Sum.elim X (Sum.elim u (Sum.elim B w))
  have hqL := h.forward.dyadic
  have hQ : s ≡ 1 [ZMOD Q] := hL.of_dvd hqL
  have hX (i) : X (select i) ≡ 1 [ZMOD Q] := by
    have hy' : y (select i) ≡ 1 [ZMOD Q] := by
      rw [Int.modEq_comm,Int.modEq_iff_dvd]
      exact (hqL.trans h.multiple).trans (hstrong i)
    simpa only [X,one_mul] using hq.mul hy'
  have hB (i) : B i ≡ 1 [ZMOD Q] := by
    rw [Int.modEq_comm,Int.modEq_iff_dvd]
    unfold B
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (hqL.trans (hc.dvd i)) _
  have hXB : X b = a := by simp [X,hyb]
  have hp : 1 ≤ (2:ℤ)^g.cap := one_le_pow₀ (by decide)
  have ha' : 1 ≤ a := by nlinarith
  have hX' (i) : 2*K*2^g.cap ≤ |X i| := by
    have hi : 1 ≤ |y i| := by have := abs_pos.mpr (hy i);omega
    unfold X
    rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ a)]
    exact ha.trans (le_mul_of_one_le_right (by omega) hi)
  have hB' (i) : 2*K*2^g.cap ≤ |B i| :=
    ha.trans (center_lower (large_gains hc i) (hy _) ha')
  have hys : |s| ≤ 2^g.cap*s := by
    rw [abs_of_nonneg (by omega)]
    exact le_mul_of_one_le_left (by omega) hp
  refine ⟨x,fun _ => rfl,fun _ => rfl,⟨?_,fun i => (hu i).symm,fun i => (hw i).symm⟩,
    ?_,?_,?_⟩
  · change X input = X b*c
    rw [hXB]
    exact congrArg (a*·) hyi
  · rintro (i | i | i | i)
    · exact hval i
    · exact quotient_bound (u := u i) (by omega : 0 < (2:ℤ)^g.cap) (hX' (select i))
        (by rw [← hu i];exact hys)
    · exact hcenter i
    · exact quotient_bound (u := w i) (by omega : 0 < (2:ℤ)^g.cap) (hB' i)
        (by rw [← hw i];exact (parent_bounds g (by omega) (loc e i)).2)
  · rintro (⟨⟩ | i | i)
    · change X b ≡ _ [ZMOD Q]
      rw [hXB];exact hq
    · exact hX i
    · exact hB i
  · rintro (i | i | i | i)
    · have hy' : y i ≡ 1 [ZMOD g.dyadic l (e (primary (val i)))] := by
        rw [Int.modEq_comm,Int.modEq_iff_dvd]
        exact hweak i
      change a*y i ≡ 1 [ZMOD g.dyadic l (e (primary (val i)))]
      simpa only [one_mul] using (hq.of_dvd (g.dyadic_dvd h.rows (e (primary (val i))))).mul hy'
    · have hh := ((hX i).mul_right (u i)).symm
      rw [one_mul,← hu i] at hh
      exact (hh.trans hQ).of_dvd (g.dyadic_dvd h.rows _)
    · exact (hB i).of_dvd (g.dyadic_dvd h.rows _)
    · have hh := ((hB i).mul_right (w i)).symm
      rw [one_mul,← hw i] at hh
      exact (hh.trans (Scale.parent_lock hQ (2^g.order (loc e i)))).of_dvd (g.dyadic_dvd h.rows _)

set_option synthInstance.maxSize 2048 in
theorem forward {p : Presentation Unit} (hc : Calibrated R e g L t)
    (h : g.Setup (e origin) A l Q M L d) (hl : Layout b e g)
    (hb : select b = b)
    (hsel : ∀ j, (R j).reciprocal → ∀ i, select (position (R j) i) = position (R j) i)
    (hp : Represents b (data input select R t) e g A l L S p)
    (hc' : c ≡ 1 [ZMOD 4]) (y : σ → ℤ) (hyb : y b = 1)
    (hyi : y input = c) (htest : ∀ j, (R j).holds y)
    (hweak : ∀ i, good (g.dyadic l (e (primary (val i)))) (y i))
    (hstrong : ∀ i, good d (y (select i)))
    {V : ℤ} (hv : 0 < V) (hd : IsCoprime V d) (hV : ∀ i, y (select i) ∣ V) :
    p.Accepts (fun _ => T A (2*c)) := by
  let z := data input select R t
  obtain ⟨R₀,hR₀⟩ := wide_exists b z g
  obtain ⟨K,hK,hf,_,_⟩ := hR₀ R₀ le_rfl
  have hy (i) : Odd (y i) := odd_of_good (dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ 4) _) (hweak i)
  have hy' (i) : y i ≠ 0 := by obtain ⟨k,hk⟩ := hy i;omega
  obtain ⟨a,ha,hq,hscale⟩ := supplies h hc z rfl y hy hv hd (2*K*2^g.cap)
  have hK' : 0 < K := by omega
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  obtain ⟨B,hB⟩ := bound_family (fun i => 2*K * |a*y i|)
  obtain ⟨B',hB'⟩ := bound_family (fun i => 2*K * |1+z.B i*(a*y (z.operand i))|)
  obtain ⟨s,hs,hL,hd',he,hsep,hcross⟩ :=
    hscale (max (max B B') (max (max (2*K) S) (T A S+T A (2*c)+1)))
  have hs₀ : 2*K ≤ s := by omega
  have hs₁ : T A S+T A (2*c)+1 ≤ D A s := by
    apply le_trans (b := s) (by omega)
    obtain ⟨u,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ s)
    rw [(nat_pair h.base u).2]
    exact_mod_cast Pell.yn_ge_n h.base u
  have hv' (i) : a*y (select i) ∣ s := by
    rw [mul_comm]
    exact (mul_dvd_mul_right (hV i) a).trans hd'
  obtain ⟨x,hx,hcen,heq,hsize,hfirst,hw⟩ := fill_wires h hc hb y hy' hyb hyi hweak hstrong
    hK ha hq hs₀ hL (fun i => (hB i).trans (by omega)) (fun i => (hB' i).trans (by omega)) hv' he
  let r := Network.extend b z e g x
  have hbase : x (val b) = a := by rw [hx,hyb,mul_one]
  have hr : Residues g l r := extend_classes hl h x (by rw [hbase];exact hq) hfirst hw
  have hbound : ∀ i, |r i| ≤ s := extend_bounds b z e g x hK hf hs₀ hsize
  obtain ⟨hm,ho⟩ := assigned b z e g x
  change output e r = x at ho
  obtain ⟨u,v,hh⟩ := halves input select R t e r
  have haff : Affines b z e g r := affines_of_centers b z e g hcen
  have heq' : Equations b z e g c s (output e r) := by rw [ho];exact heq
  have ht : (output e r ∘ val) = fun i => a*y i := by rw [ho];exact funext hx
  refine hp.forward c s hc' hL (by omega) hs₁ hcross r u v hr hbound
    ⟨hm,haff,heq',hh,fun i => ?_,?_⟩
  · rw [ho,hbase,hx]
    exact dvd_mul_right _ _
  · apply (readings_iff hc hl (by omega : s ≠ 0) hsel hsep
      (fun i => wire_ne (e := e) hr (val i)) (affines_center haff) heq' hh).mpr
    rw [ht]
    exact fun j => (scaled_request (R j) a ha'.ne' y).mpr (htest j)

end Hqq17.Window.Wiring

/-!
Closing the direct integer window. The cardinality of the incidence
table is fixed by the gate list before the promotion and the individual
raw row moduli are chosen. Only the input half-trace depends on e.
-/

namespace Hqq17

open Circuit Window

private theorem enumerate_requests {n m : ℕ} (gs : Fin m → Gate (Fin n))
    (d : ℤ) (q : Fin n → ℤ) :
    ∃ R : Fin (circuit 1 (fun _ => 1) gs).length → Request (Row n m),
      ∀ r, r ∈ circuit d q gs ↔ ∃ i, R i = r := by
  have h (l : List (Fin m)) :
      (l.flatMap (fun j => gateBlock d j (gs j))).length =
      (l.flatMap (fun j => gateBlock 1 j (gs j))).length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,ih]
      cases gs i <;> rfl
  have hh : (circuit d q gs).length = (circuit 1 (fun _ => 1) gs).length := by
    simp only [circuit,List.length_append,List.length_map,h]
  let f := finCongr hh.symm
  refine ⟨fun i => (circuit d q gs).get (f i),fun r => ?_⟩
  rw [List.mem_iff_get]
  exact ⟨fun ⟨i,hi⟩ => ⟨f.symm i,by simpa only [f.apply_symm_apply] using hi⟩,
    fun ⟨i,hi⟩ => ⟨f i,hi⟩⟩

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
theorem direct_window : DirectWindow := by
  intro n m input gs
  let ι := Fin (circuit 1 (fun _ => 1) gs).length
  let b := (base : Row n m)
  obtain ⟨N,e,g,A,l,Q,M,L,d,hl,h,hbuild⟩ := Network.build b (Wiring.Slot ι)
  let q (i : Fin n) := g.dyadic l (e (Incidence.primary (Network.val (raw i))))
  have hq (i) : q i ≠ 0 := by unfold q Grid.dyadic;positivity
  obtain ⟨R,hR⟩ := enumerate_requests gs d q
  let select (i : Row n m) := if regular d q i = d then i else b
  have hb : select b = b := by simp [select]
  have hreg (i) : regular d q (select i) = d := by
    unfold select
    split
    · assumption
    · rfl
  have hs (j) (hj : (R j).reciprocal) (i) :
      select (position (R j) i) = position (R j) i := by
    have he := inverse_regular d q gs ((hR _).mpr ⟨j,rfl⟩) hj i
    exact ite_eq_left he
  obtain ⟨t,hc⟩ := Wiring.calibrate R h
  let z := Wiring.data (main input) select R t
  obtain ⟨S,p,hp⟩ := hbuild z (Wiring.valid hc h hb)
  refine ⟨A,d,q,p,h.promote,hq,fun k => ⟨hp.regular _,?_,?_⟩⟩
  · intro y hy hy'
    obtain ⟨V,hV,hd,hv⟩ := common_value h.promote q y hy'
    have hy₁ (i) : good (g.dyadic l (e (Incidence.primary (Network.val i)))) (y i) := by
      by_cases he : regular d q i = d
      · have hi := hy' i
        rw [he] at hi
        exact ((g.dyadic_dvd h.rows _).trans (h.forward.dyadic.trans h.multiple)).trans hi
      rcases i with ⟨⟩ | i | i | i
      · exact (he rfl).elim
      · exact hy' (raw i)
      · exact (he rfl).elim
      · exact (he rfl).elim
    have hy₂ (i) : good d (y (select i)) := by
      have hi := hy' (select i)
      rw [hreg i] at hi
      exact hi
    exact Wiring.forward hc h hl hb hs hp (Binding.input_mod d k) y hy.1 hy.2.1
      (fun j => hy.2.2 _ ((hR _).mpr ⟨j,rfl⟩)) hy₁ hy₂ hV hd (fun i => hv _ (hreg i))
  · intro ht
    obtain ⟨y,hy,hi,hr,hw⟩ :=
      Wiring.reverse hc hl hs hp (Binding.input_mod d k) ht
    refine ⟨y,⟨hy,hi,fun r hmem => ?_⟩,fun i => hw (raw i)⟩
    obtain ⟨j,rfl⟩ := (hR _).mp hmem
    exact hr j

open MvPolynomial in
theorem mixed_source :
    ∃ (ι : Type), Finite ι ∧ ∃ (P : MvPolynomial (ι ⊕ Fin 4) ℤ) (a : ℕ → ι → ℤ),
      (∀ i, Primrec (fun e => a e i)) ∧ ∀ e, Halts e ↔
      ∃ h x l : ℤ, ∃ t : ℕ, eval (Sum.elim (a e) ![h,x,l,(t:ℤ)]) P = 0 :=
  mixed_source_of_direct_window direct_window

end Hqq17

end
