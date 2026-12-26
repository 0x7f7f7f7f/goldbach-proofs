import Conjectures.Goldbach.LiLiuRampFloor.Finite.Sieve
import Conjectures.Goldbach.LiLiuRampFloor.Finite.Tables

section

/-!
A single large window may be checked in short modulus ranges. Each range
proves the guard-bit comparisons and the value of the selected fields.
The separate budget check then reads only the packed vector of extrema.
All hints disappear from the conclusion by function extensionality.
-/

namespace CentralRamp.Kernel2.Calc.Packed
noncomputable section

def hinted (values d : Nat) : Nat := fieldAt 64 values (d/2)

def agree (b : Packed) (G : Shared) (values d : Nat) : Prop :=
  b.lane G d ∧
  (positiveMask.testBit d = true → d^3 ≤ b.A →
    hinted values d = (b.extrema G).lower d) ∧
  (negativeMask.testBit d = true → hinted values d = (b.extrema G).upper d)

instance (b : Packed) (G : Shared) (values d : Nat) :
    Decidable (b.agree G values d) := by
  unfold agree
  infer_instance

def chunk (b : Packed) (G : Shared) (values start width : Nat) : Prop :=
  ∀ i < width, b.agree G values (start+i)

instance (b : Packed) (G : Shared) (values start width : Nat) :
    Decidable (b.chunk G values start width) := by
  unfold chunk
  infer_instance

theorem append_chunk {b : Packed} {G : Shared} {values m n : Nat}
    (l : b.chunk G values 0 m) (r : b.chunk G values m n) :
    b.chunk G values 0 (m+n) := by
  intro i hi
  by_cases h : i < m
  · exact l i h
  · have h' := r (i-m) (by omega)
    rw [show m+(i-m) = 0+i by omega] at h'
    exact h'

def predict (b : Packed) (G : Shared) (values : Nat) : Extrema where
  lower d :=
    if d < b.K+1 ∧ positiveMask.testBit d = true ∧ d^3 ≤ b.A then hinted values d
    else (b.extrema G).lower d
  upper d :=
    if d < b.K+1 ∧ negativeMask.testBit d = true then hinted values d
    else (b.extrema G).upper d

def priced (b : Packed) (G : Shared) (values : Nat) : Prop :=
  b.layout G ∧ check (dyadic b.bits) b.A b.B b.K (b.predict G values) = true

instance (b : Packed) (G : Shared) (values : Nat) :
    Decidable (b.priced G values) := by
  unfold priced
  infer_instance

theorem accepts_of_chunks {b : Packed} {G : Shared} {values : Nat}
    (hc : b.chunk G values 0 (b.K+1)) (hp : b.priced G values) : b.accepts G := by
  have ok (d : Nat) (hd : d < b.K+1) : b.agree G values d := by
    simpa only [Nat.zero_add] using hc d hd
  have hl : (b.predict G values).lower = (b.extrema G).lower := by
    funext d
    simp only [predict]
    split
    · rename_i h
      exact (ok d h.1).2.1 h.2.1 h.2.2
    · rfl
  have hu : (b.predict G values).upper = (b.extrema G).upper := by
    funext d
    simp only [predict]
    split
    · rename_i h
      exact (ok d h.1).2.2 h.2
    · rfl
  have he : b.predict G values = b.extrema G := by
    change Extrema.mk (b.predict G values).lower (b.predict G values).upper = _
    rw [hl, hu]
  obtain ⟨layout_ok, cost⟩ := hp
  rw [he] at cost
  exact ⟨layout_ok, fun d hd => (ok d hd).1, cost⟩

end
end CentralRamp.Kernel2.Calc.Packed

end

section

/-!
Prefix differences for several adjacent windows. Endpoints are in odd
index coordinates. A closed check can request an entire strip of moduli
for all tickets, keeping the same initial segment computation for each modulus.
-/

namespace CentralRamp.Kernel2.Calc
noncomputable section
namespace Slide

structure Grid where
  page : Shared
  cuts : Nat
  count : Nat

namespace Grid

def atCut (g : Grid) (i : Nat) := fieldAt 32 g.cuts i
def span (g : Grid) (i : Nat) := g.atCut (i+1) - g.atCut i
def startBits (g : Grid) (i : Nat) := g.page.bits >>> (g.atCut i - g.page.start)

def ordered (g : Grid) : Prop :=
  g.page.start ≤ g.atCut 0 ∧ g.atCut g.count ≤ g.page.start+g.page.width ∧
    ∀ i < g.count, g.atCut i ≤ g.atCut (i+1)

instance (g : Grid) : Decidable g.ordered := by unfold ordered; infer_instance

def widths (g : Grid) (a n : Nat) : List Nat :=
  (List.range n).map (fun i => g.span (a+i))

def bin (g : Grid) (d i : Nat) : Nat × Nat :=
  binWeight 12 (g.atCut i) (g.span i)
    (histogram 6 (g.startBits i) (g.atCut i) (g.span i) d)

/-- The step depends on the grid and modulus only. In particular, the
terminal index does not enter the function passed to the recursor. -/
def running (g : Grid) (d n : Nat) : Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat) (0,0)
    (fun i prev =>
      let z := g.bin d i
      (prev.1+z.1, prev.2+z.2)) n

theorem running_succ (g : Grid) (d i : Nat) :
    g.running d (i+1) =
      let prev := g.running d i
      let z := g.bin d i
      (prev.1+z.1, prev.2+z.2) := rfl

def between (g : Grid) (d a b : Nat) : Nat × Nat :=
  let l := g.running d a
  let r := g.running d b
  (r.1-l.1, r.2-l.2)

end Grid

structure Job where
  A : Nat
  B : Nat
  K : Nat
  code : Nat
  values : Nat
  leftOuter : Nat
  leftInner : Nat
  rightInner : Nat
  rightOuter : Nat

namespace Job

def ticket (t : Job) (g : Grid) : Packed :=
  ⟨t.A, t.B, t.K, g.widths t.leftInner (t.rightInner-t.leftInner),
    g.widths t.leftOuter (t.rightOuter-t.leftOuter), t.code, 12⟩

def fits (t : Job) (g : Grid) : Prop :=
  t.leftOuter ≤ t.leftInner ∧ t.leftInner ≤ t.rightInner ∧ t.rightInner ≤ t.rightOuter ∧
  t.rightOuter ≤ g.count ∧ g.atCut t.leftOuter = left t.A ∧
  g.atCut t.leftInner = left t.B ∧ g.atCut t.rightInner = right t.A ∧
  g.atCut t.rightOuter = right t.B

instance (t : Job) (g : Grid) : Decidable (t.fits g) := by unfold fits; infer_instance

def row (t : Job) (g : Grid) (d : Nat) : Prop :=
  let i := indexAt t.code d
  let v := Packed.hinted t.values d
  d < t.K+1 →
    (positiveMask.testBit d = true → d^3 ≤ t.A →
      let z := (g.between d t.leftInner t.rightInner).1
      CentralRamp.Tile.Calc.minFlags d z i ∧ v = fieldAt 64 z i) ∧
    (negativeMask.testBit d = true →
      let z := (g.between d t.leftOuter t.rightOuter).2
      CentralRamp.Tile.Calc.maxFlags d z i ∧ v = fieldAt 64 z i)

instance (t : Job) (g : Grid) (d : Nat) : Decidable (t.row g d) := by
  unfold row
  infer_instance

def priced (t : Job) (g : Grid) : Prop :=
  t.fits g ∧ (t.ticket g).priced g.page t.values

instance (t : Job) (g : Grid) : Decidable (t.priced g) := by unfold priced; infer_instance

end Job

def checked (g : Grid) (ts : List Job) (d : Nat) : Prop :=
  ts.all (fun t => decide (t.row g d)) = true

instance (g : Grid) (ts : List Job) : DecidablePred (checked g ts) := by
  intro d
  unfold checked
  infer_instance

def header (g : Grid) (ts : List Job) (K : Nat) : Prop :=
  g.ordered ∧ ts.all (fun t => decide (t.K ≤ K ∧ t.priced g)) = true

instance (g : Grid) (ts : List Job) (K : Nat) : Decidable (header g ts K) := by
  unfold header
  infer_instance

theorem header_append {g : Grid} {xs ys : List Job} {K : Nat}
    (hx : header g xs K) (hy : header g ys K) : header g (xs ++ ys) K := by
  refine ⟨hx.1, ?_⟩
  rw [List.all_append, Bool.and_eq_true]
  exact ⟨hx.2,hy.2⟩

def certified (g : Grid) (ts : List Job) (K : Nat) : Prop :=
  header g ts K ∧ CentralRamp.Tile.Calc.slice (checked g ts) 0 (K+1)

theorem certify {g : Grid} {ts : List Job} {K : Nat} (h : header g ts K)
    (hr : CentralRamp.Tile.Calc.slice (checked g ts) 0 (K+1)) : certified g ts K :=
  ⟨h,hr⟩

def covers : List Job → Nat → Nat → Bool
  | [], a, b => decide (b < a)
  | t :: ts, a, b => decide (t.A ≤ a) && covers ts (t.B+1) b

/-- Concatenated sieve pages, interpreted only in the real bridge. -/
abbrev Page := CentralRamp.Tile.Calc.Built

def direct (r u w : Nat) : Shared := ⟨u,w,wideSieve rootMask r u w⟩

theorem direct_ok (r u w : Nat) (h : r ≤ 22361 ∧ 1 ≤ u ∧ r ≤ u ∧ 2*(u+w) ≤ (2*r+1)^2) :
    Page (direct r u w) :=
  CentralRamp.Tile.Calc.Built.checked (r := r) ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,rfl⟩

/-- A computed bitmap and its proof are stored in the same declaration.
The first projection can be read cheaply in each modulus batch. -/
def stored {r u w z : Nat} (he : wideSieve rootMask r u w = z)
    (h : r ≤ 22361 ∧ 1 ≤ u ∧ r ≤ u ∧ 2*(u+w) ≤ (2*r+1)^2) :
    {g : Shared // Page g} :=
  ⟨⟨u,w,z⟩, CentralRamp.Tile.Calc.Built.checked (r := r) ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,he⟩⟩

theorem Page.join {l r : Shared} (hl : Page l) (hr : Page r)
    (he : r.start = l.start+l.width) : Page (l.concat r) :=
  CentralRamp.Tile.Calc.Built.join hl hr he

def combinePages (l r : {g : Shared // Page g})
    (he : r.val.start = l.val.start+l.val.width) : {g : Shared // Page g} :=
  ⟨l.val.concat r.val, Page.join l.property r.property he⟩

def Section (a b : Nat) : Prop :=
  ∃ (g : Grid) (ts : List Job) (K : Nat), Page g.page ∧ certified g ts K ∧ covers ts a b = true

end Slide
end
end CentralRamp.Kernel2.Calc

end
