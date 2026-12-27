import Conjectures.SampleCompression.QuadraticBound.Driving

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.UniformDriving

open Finset Real SampleCompression.Potential SampleCompression.Coupling
open SampleCompression.FirstWindow SampleCompression.Driving
open scoped Classical

variable {n m j : ℕ} {S A : Type} {B : ℝ}

abbrev Word (n m : ℕ) := Fin m → Coin n

def blank (hn : 0 < n) : Coin n := (⟨0,hn⟩, false)

def law (hn : 0 < n) (m : ℕ) : Law (Word n m) where
  prob _ := (Fintype.card (Word n m) : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    haveI : Nonempty (Word n m) := ⟨fun _ => blank hn⟩
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

def draw (hn : 0 < n) (j : ℕ) (w : Word n m) : Coin n :=
  if h : j < m then w ⟨j,h⟩ else blank hn

def past (hn : 0 < n) (j : ℕ) (w : Word n m) : Word n m :=
  fun i => if i.val < j then w i else blank hn

theorem remember (hn : 0 < n) (j : ℕ) (w : Word n m) :
    past hn j (past hn (j+1) w) = past hn j w := by
  funext i
  by_cases h : i.val < j
  · simp [past, h, Nat.lt_succ_of_lt h]
  · simp [past, h]

theorem record (hn : 0 < n) (j : ℕ) (w : Word n m) :
    draw hn j (past hn (j+1) w) = draw hn j w := by
  by_cases h : j < m <;> simp [draw, past, h]

private def swapAt (_hj : j < m) (a b : Coin n) : Word n m ≃ Word n m :=
  Equiv.piCongrRight (fun i : Fin m =>
    if i.val = j then Equiv.swap a b else Equiv.refl _)

private theorem swap_past (hn : 0 < n) (hj : j < m) (a b : Coin n) (w : Word n m) :
    past hn j (swapAt hj a b w) = past hn j w := by
  funext i
  by_cases h : i.val < j
  · simp [past, h, swapAt, ne_of_lt h]
  · simp [past, h]

private theorem swap_draw (hn : 0 < n) (hj : j < m) (a b : Coin n) (w : Word n m) :
    draw hn j (swapAt hj a b w) = Equiv.swap a b (draw hn j w) := by
  simp [draw, hj, swapAt]

theorem fair (hn : 0 < n) (hj : j < m) (h : Word n m)
    (hh : 0 < (observed (law hn m) (past hn j)).prob h) :
    push (given (law hn m) (past hn j) h).prob (draw hn j) = QueryScale.prob := by
  let q := given (law hn m) (past hn j) h
  have inv (a b : Coin n) (w : Word n m) : q.prob (swapAt hj a b w) = q.prob w := by
    unfold q
    rw [given_positive _ _ _ hh, given_positive _ _ _ hh]
    simp only [cut, swap_past, law]
    by_cases eq : past hn j w = h <;> simp [eq]
  have flat (a b : Coin n) : push q.prob (draw hn j) a = push q.prob (draw hn j) b := by
    refine Fintype.sum_equiv (swapAt hj a b) _ _ fun w => ?_
    have eq : Equiv.swap a b (draw hn j w) = b ↔ draw hn j w = a := by
      rw [← (Equiv.swap a b).injective.eq_iff (a := draw hn j w) (b := a),
        Equiv.swap_apply_left]
    simp only [cut, swap_draw, eq, inv]
  funext a
  have eq : (∑ _ : Coin n, push q.prob (draw hn j) a) = 1 := by
    refine Eq.trans ?_ ((mass_push q.prob (draw hn j)).trans q.total)
    exact sum_congr rfl fun b _ => flat a b
  simp only [sum_const, card_univ, nsmul_eq_mul, Coin, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at eq
  change push q.prob (draw hn j) a = _
  refine mul_left_cancel₀ (by positivity : (n:ℝ)*2 ≠ 0) ?_
  rw [eq, QueryScale.prob]
  have hh' : (n:ℝ) ≠ 0 := by positivity
  field_simp

section Split

def join (h : Word n j) (g : Word n (m-j)) : Word n m :=
  fun i => if hi : i.val < j then h ⟨i.val,hi⟩ else g ⟨i.val-j, by omega⟩

def split (hj : j ≤ m) : Word n m ≃ Word n j × Word n (m-j) where
  toFun w := (fun i => w ⟨i.val, by omega⟩, fun i => w ⟨j+i.val, by omega⟩)
  invFun t := join t.1 t.2
  left_inv w := by
    funext i
    dsimp only [join]
    split <;> congr 2
    omega
  right_inv t := by
    apply Prod.ext
    · funext i
      simp [join]
    · funext i
      simp [join]

theorem independent (hn : 0 < n) (hj : j ≤ m) (h : Word n j) (g : Word n (m-j)) :
    (law hn m).prob (join h g) = (law hn j).prob h * (law hn (m-j)).prob g := by
  simp only [law, Fintype.card_congr (split (n := n) hj), Fintype.card_prod,
    Nat.cast_mul, mul_inv]

theorem draw_before (hn : 0 < n) (hj : j ≤ m) (h : Word n j) (g : Word n (m-j))
    {i : ℕ} (hi : i < j) : draw hn i (join h g : Word n m) = draw hn i h := by
  simp [draw, hi, hi.trans_le hj, join]

theorem draw_after (hn : 0 < n) (h : Word n j) (g : Word n (m-j))
    {i : ℕ} (hi : i < m-j) : draw hn (j+i) (join h g : Word n m) = draw hn i g := by
  simp [draw, hi, show j+i < m by omega, join]

end Split

section Machines

variable (hn : 0 < n) (step : S → Coin n → S) (x : S)

def run (w : Word n m) : ℕ → S
  | 0 => x
  | i+1 => step (run w i) (draw hn i w)

theorem run_past (w : Word n m) {i j : ℕ} (hi : i ≤ j) :
    run hn step x (past hn j w) i = run hn step x w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run, run, ih (Nat.le_of_succ_le hi)]
    congr 1
    by_cases hm : i < m <;> simp [draw, past, hm, show i < j from hi]

theorem run_before (hj : j ≤ m) (h : Word n j) (g : Word n (m-j))
    {i : ℕ} (hi : i ≤ j) :
    run hn step x (join h g : Word n m) i = run hn step x h i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run, run, ih (Nat.le_of_succ_le hi), draw_before hn hj _ _ hi]

theorem run_after (hj : j ≤ m) (h : Word n j) (g : Word n (m-j))
    {i : ℕ} (hi : i ≤ m-j) :
    run hn step x (join h g : Word n m) (j+i) =
      run hn step (run hn step x h j) g i := by
  induction i with
  | zero => exact run_before hn step x hj h g le_rfl
  | succ i ih =>
    rw [← Nat.add_assoc, run, run, ih (Nat.le_of_succ_le hi), draw_after hn h g hi]

def skeleton (cuts : Finset ℕ) (w : Word n m) : ↥cuts → S :=
  fun i => run hn step x w i.val

def boundary (cuts : Finset ℕ) (valid : ∀ i ∈ cuts, i ≤ m) (hj : j ∈ cuts) :
    Boundary (law hn m) (skeleton hn step x cuts) where
  H := Word n j
  G := Word n (m-j)
  V := ↥cuts → Option S
  split := split (valid j hj)
  first := law hn j
  last := law hn (m-j)
  independent := independent hn (valid j hj)
  trace h c := if c.val ≤ j then some (run hn step x h c.val) else none
  restricts := by
    intro h g h' g' e
    funext c
    by_cases hc : c.val ≤ j
    · simp only [ite_eq_left hc]
      have eq : run hn step x (join h g : Word n m) c.val =
          run hn step x (join h' g' : Word n m) c.val := congrFun e c
      rw [run_before hn step x (valid j hj) h g hc,
        run_before hn step x (valid j hj) h' g' hc] at eq
      exact congrArg some eq
    · simp [hc]
  continues := by
    intro h h' e g
    funext c
    change run hn step x (join h g : Word n m) c.val =
      run hn step x (join h' g : Word n m) c.val
    rcases le_total c.val j with hc|hc
    · rw [run_before hn step x (valid j hj) h g hc,
        run_before hn step x (valid j hj) h' g hc]
      simpa [hc] using congrFun e c
    · have eq : run hn step x h j = run hn step x h' j := by
        simpa using congrFun e ⟨j,hj⟩
      have hi : c.val - j ≤ m-j := Nat.sub_le_sub_right (valid _ c.property) _
      rw [← Nat.add_sub_of_le hc, run_after hn step x (valid j hj) h g hi,
        run_after hn step x (valid j hj) h' g hi, eq]

end Machines

def basic (hn : 0 < n) (hj : j ≤ m) : Boundary (law hn m) (fun _ => ()) where
  H := Word n j
  G := Word n (m-j)
  V := Unit
  split := split hj
  first := law hn j
  last := law hn (m-j)
  independent := independent hn hj
  trace _ := ()
  restricts _ _ _ _ _ := rfl
  continues _ _ _ _ := rfl

section Physical

variable [Fintype A]

structure Machine (n : ℕ) (A : Type) [Fintype A] (B : ℝ) where
  State : Type
  start : State
  next : State → Coin n → State
  tick : State → Tick n A B
  correct : ∀ x ω, (tick (next x ω)).now = (tick x).next ω

namespace Machine

variable (M : Machine n A B) (hn : 0 < n)

def initial : Law A := (M.tick M.start).now

def atTime (w : Word n m) (i : ℕ) := (M.tick (run hn M.next M.start w i)).now

def stream (x : M.State) (hj : j ≤ m) :
    Stream (law hn m) n B j (M.tick x).now
      (fun w => (M.tick (run hn M.next x w j)).now) where
  H := Word n m
  hist := past hn
  draw := draw hn
  old := past hn
  fresh := draw hn
  remember i _ := remember hn i
  record i _ := record hn i
  fair i hi := fair hn (hi.trans_le hj)
  tick i w := M.tick (run hn M.next x w i)
  initial _ := rfl
  move i _ w := by
    rw [run_past hn M.next x w le_rfl, run_past hn M.next x w le_rfl, run, M.correct]
  final w := by rw [run_past hn M.next x w le_rfl]

theorem after (hj : j ≤ m) (h : Word n j) (g : Word n (m-j))
    {l : ℕ} (hjl : j ≤ l) (hl : l ≤ m) :
    M.atTime hn (join h g : Word n m) l =
      (M.tick (run hn M.next (run hn M.next M.start h j) g (l-j))).now := by
  have e := run_after hn M.next M.start hj h g (Nat.sub_le_sub_right hl j)
  rw [Nat.add_sub_of_le hjl] at e
  exact congrArg (fun x => (M.tick x).now) e

def restart (h : Word n j) {l : ℕ} (hjl : j ≤ l) (hl : l ≤ m)
    (result : Word n (m-j) → Law A)
    (he : ∀ g, result g = M.atTime hn (join h g : Word n m) l) :
    Stream (law hn (m-j)) n B (l-j) (M.atTime hn h j) result := by
  have eq : result = fun g =>
      (M.tick (run hn M.next (run hn M.next M.start h j) g (l-j))).now :=
    funext fun g => (he g).trans (M.after hn (hjl.trans hl) h g hjl hl)
  rw [eq]
  exact M.stream hn _ (Nat.sub_le_sub_right hl j)

theorem positive (hp : Cross.positive M.initial) (hr : 2*(12*B) ≤ 1/2)
    (w : Word n m) (hj : j ≤ m) : Cross.positive (M.atTime hn w j) := by
  intro a
  obtain ⟨s, hs⟩ := (M.stream hn M.start hj).likelihood le_rfl a
  exact (hs.compare (hp a) hr w).1

end Machine

variable {I : Type} [LinearOrder I] {hn : 0 < n} {M : Machine n A B}
variable {P : Word n m → Path I A} {cuts : Finset ℕ}

def exitView (X : Path I A) (k : I) (a : A) :=
  if X.time a ≤ k then some (X.time a, X.why a) else none

structure Schedule (M : Machine n A B) (hn : 0 < n) (P : Word n m → Path I A)
    (cuts : Finset ℕ) where
  left : I → ℕ
  right : I → ℕ
  ordered : ∀ k, left k ≤ right k
  within : ∀ i ∈ cuts, i ≤ m
  recorded : ∀ k, right k ∈ cuts
  before : ∀ w k, (P w).before k = M.atTime hn w (left k)
  after : ∀ w k, (P w).after k = M.atTime hn w (right k)
  final : ∀ w, (P w).final = M.atTime hn w m
  known : ∀ k w w', past hn (right k) w = past hn (right k) w' →
    ∀ a, exitView (P w) k a = exitView (P w') k a

namespace Schedule

variable (d : Schedule M hn P cuts)

theorem bounded (k : I) : d.right k ≤ m := d.within _ (d.recorded k)

theorem start_bounded (k : I) : d.left k ≤ m := (d.ordered k).trans (d.bounded k)

def window (hp : Cross.positive M.initial) (hr : 2*(12*B) ≤ 1/2) (k : I) {V : ℝ}
    (pay : ((d.right k - d.left k : ℕ) : ℝ) * (2*(12*B))^2 ≤ V) :
    InWindow (law hn m) P k n B V where
  b := basic hn (d.start_bounded k)
  prior h := M.atTime hn h (d.left k)
  fixed h g := by
    rw [d.before]
    exact congrArg (fun x => (M.tick x).now)
      (run_before hn M.next M.start (d.start_bounded k) h g le_rfl)
  positive := by
    intro h _
    exact M.positive hn hp hr h le_rfl
  m := d.right k - d.left k
  pay := pay
  drive h _ := M.restart hn h (d.ordered k) (d.bounded k) _ (fun _ => d.after _ k)

variable (step : S → Coin n → S) (x : S)

private theorem past_eq (k : I) {w v : Word n m}
    (e : (boundary hn step x cuts d.within (d.recorded k)).past w =
      (boundary hn step x cuts d.within (d.recorded k)).past v) :
    past hn (d.right k) w = past hn (d.right k) v := by
  funext i
  by_cases h : i.val < d.right k
  · simp only [past, ite_eq_left h]
    exact congrFun e (⟨i.val, h⟩ : Fin (d.right k))
  · simp [past, h]

private theorem visible (k : I) {w v : Word n m}
    (e : past hn (d.right k) w = past hn (d.right k) v)
    (a : A) (h : (P w).time a ≤ k) :
    (P w).time a = (P v).time a ∧ (P w).why a = (P v).why a := by
  have eq := d.known k w v e a
  by_cases h' : (P v).time a ≤ k
  · simpa [exitView, h, h'] using eq
  · simp [exitView, h, h'] at eq

theorem revealed (k : I) :
    Known (boundary hn step x cuts d.within (d.recorded k)) P k := by
  constructor
  · intro w v e a
    have e' := d.past_eq step x k e
    have same (i : ℕ) (h : i ≤ d.right k) :
        M.atTime hn w i = M.atTime hn v i := by
      unfold Machine.atTime
      rw [← run_past hn M.next M.start w h, e', run_past hn M.next M.start v h]
    rw [Path.mark, Path.mark, d.before, d.before, d.after, d.after,
      same _ (d.ordered k), same _ le_rfl]
  · intro w v e a
    have e' := d.past_eq step x k e
    constructor
    · intro h
      by_contra! h'
      exact (not_lt.mpr h) ((d.visible k e'.symm a h'.le).1.symm.trans_lt h')
    · intro h
      by_contra! h'
      exact (not_lt.mpr h) ((d.visible k e' a h'.le).1.symm.trans_lt h')
  · intro w v e a
    have e' := d.past_eq step x k e
    exact ⟨fun h => (d.visible k e' a h.le).1.symm.trans h,
      fun h => (d.visible k e'.symm a h.le).1.symm.trans h⟩
  · intro w v e a h
    exact (d.visible k (d.past_eq step x k e) a h.le).2

def beyond (k : I) {V : ℝ}
    (pay : ((m - d.right k : ℕ) : ℝ) * moment n B ≤ V) :
    Beyond (law hn m) (skeleton hn step x cuts) P k n B V where
  b := boundary hn step x cuts d.within (d.recorded k)
  known := d.revealed step x k
  prior h := M.atTime hn h (d.right k)
  fixed h g := by
    rw [d.after]
    exact congrArg (fun y => (M.tick y).now)
      (run_before hn M.next M.start (d.bounded k) h g le_rfl)
  m := m - d.right k
  pay := pay
  drive h _ := M.restart hn h (d.bounded k) le_rfl _ (fun _ => d.final _)

include d in
def stream : Stream (law hn m) n B m M.initial (fun w => (P w).final) := by
  simp only [d.final]
  exact M.stream hn M.start le_rfl

end Schedule

section Final

open SampleCompression.BinaryTrace SampleCompression.TransferLaw
open SampleCompression.Teaching.TraceEntropy

variable {T C Z : Type} [Fintype I] [Fintype S] [Fintype T] [Fintype Z]
variable [DecidableEq T] [DecidableEq Z] {z : A → Z} {column : C → A → Bool}
variable {mark : Word n m → Option I} {X : Word n m → Permanent.Run I A T (List C)}
variable {budget : Permanent.Budget I} {θ Vw Vs Vf : ℝ}

theorem uniform_columns (step : S → Coin n → S) (x : S)
    (d : Schedule M hn (fun w => (X w).path) cuts)
    (ref : (↥cuts → S) → I → A → ℝ) (hp : Cross.positive M.initial)
    (ht : 0 < θ) (hN : 2 * (lengthBound budget θ : ℝ) ≤ budget.N)
    (hη : 0 < budget.η) (hd : 0 < budget.δ) (hB : 0 < B) (hr : 2*(12*B) ≤ 1/2)
    (hw : 0 ≤ Vw) (hm : 0 < log 2 - 2*Vw) (hf : 0 ≤ Vf)
    (stops : ∀ w k, mark w = some k →
      Early budget M.initial (ref (skeleton hn step x cuts w)) z column θ k (X w))
    (window : ∀ k, ((d.right k - d.left k : ℕ) : ℝ) * (2*(12*B))^2 ≤ Vw)
    (pay : m*(2*(12*B))^2 ≤ Vs)
    (suffix : ∀ k, ((m - d.right k : ℕ) : ℝ) * moment n B ≤ Vf) :
    ∃ (reject : (↥cuts → S) → I → Bool) (choose : (↥cuts → S) → I → List C),
      rejected (law hn m) (skeleton hn step x cuts) mark reject ≤
        allowance budget (2*(12*B)) (12*B) Vw Vs Vf ∧
      (∀ u k, (choose u k).length ≤ lengthBound budget θ) ∧
      ∀ u k, 0 < weight (law hn m) (skeleton hn step x cuts) mark u k →
        reject u k = false →
        (∃ w, 0 < (law hn m).prob w ∧ skeleton hn step x cuts w = u ∧
          mark w = some k ∧ (X w).table = choose u k) ∧
        budget.a / 68 ≤ cond (mean (law hn m) (skeleton hn step x cuts) mark X u k) z
          (answers column (lengthBound budget θ) (choose u k)) :=
  driven_columns ref hp ht hN hη hd hB hr hw hm hf (fun w _ => stops w)
    (fun k => d.window hp hr k (window k)) d.stream pay
    (fun k => d.beyond step x k (suffix k))

end Final
end Physical

end SampleCompression.UniformDriving
end
