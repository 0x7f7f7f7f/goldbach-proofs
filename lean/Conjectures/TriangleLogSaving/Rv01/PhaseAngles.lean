import Conjectures.TriangleLogSaving.Rv01.PhaseSplit
import Conjectures.TriangleLogSaving.Rv01.PhaseFreeze

noncomputable section
namespace TriangleRv01.Circle.Plan
open PrimeRows Low Finset
open scoped Classical
variable {c : Case} (a : Plan c) {r k l n q : ℕ}

def above (q : ℕ) (hq : c.adjacent q) : Setup c :=
  { a.e with q := q, adjacent := hq }

def bottom (x : Point c) (l : ℕ) :=
  Many.biasAngle a.e.q (a.e.theta x) l

def wheel (_a : Plan c) (q : ℕ) (x : Point c) (k : ℕ) :=
  if q=c.p then 2*Real.pi*((k:ℝ)*Low.value x c.p) else 0

lemma prime_insert : P c.p = insert c.p (P a.e.q) := by
  ext l
  rw [mem_insert,mem_prime,mem_prime,a.prev]
  constructor
  · intro hl
    by_cases he : l=c.p
    · exact Or.inl he
    exact Or.inr ⟨hl.1,by omega⟩
  rintro (h|hl)
  · exact h.symm ▸ ⟨a.e.legal.prime,le_rfl⟩
  exact ⟨hl.1,by omega⟩

lemma bias_step (x : Point c) (n : ℕ) :
    Many.biasAngle c.p (a.e.theta x) n =
    2*Real.pi*((n.factorization c.p:ℝ)*Low.value x c.p) + a.bottom x n := by
  let F := fun l : ℕ => a.e.theta x l (n.factorization l)
  rw [bottom,Many.biasAngle,Many.biasAngle,sum_coe_sort (P c.p) F,
    sum_coe_sort (P a.e.q) F,a.prime_insert,sum_insert a.p_out]
  exact congrArg (· + _) (a.e.high_theta x a.e.legal.next _)

lemma bias_low (x : Point c) : a.bottom x (smooth a.e.q n) = a.bottom x n := by
  unfold bottom Many.biasAngle
  exact sum_congr rfl fun p _ => by rw [s_fact,if_pos p.property]

lemma angle_full (hq : c.adjacent q) (x : Point c) (y : X c.K)
    (hr : r ∈ a.rows) (hk : k ∈ a.e.layers) (hl : l ∈ a.low)
    (h : Real.log l + strip c r k ≤ c.H) :
    c.phase q a.e.twist ((a.above q hq).freeze x y) (r*c.p^k*l) =
      a.bottom x l + (a.wheel q x k + 2*Real.pi*a.angleAt q r k y) := by
  have hn := a.triple_range hr hk hl h
  have hx := (a.above q hq).phase_eq x y hn
  change c.phase q a.e.twist ((a.above q hq).freeze x y) (r*c.p^k*l) =
      Many.phase q (a.e.theta x) y (r*c.p^k*l) at hx
  rw [hx,Many.phase,Pi.add_apply,Many.spinAngle]
  obtain ⟨hf,hs,hv,_⟩ := a.factors hr hk hl
  have ht := a.bias_low (n:=r*c.p^k*l) x
  rw [hs] at ht
  rcases hq with he|he
  · have hu := rr a.e.q_le (mem_Icc.mp hn).1
    rw [hf,a.e.row_rest (a.row_mem hr).1 (a.row_mem hr).2.2 hk] at hu
    rw [he,a.bias_step,← hu,hv,← ht,wheel,angleAt,if_pos rfl,if_pos rfl,atLine]
    ring
  have hq' : q = a.e.q := he.trans a.prev.symm
  have hp : a.e.q ≠ c.p := fun hu => a.p_out (hu.symm ▸ a.e.p_mem)
  rw [hq',hf,wheel,angleAt,if_neg hp,if_neg hp,atLine,zero_add,ht]
  exact add_comm _ _

end TriangleRv01.Circle.Plan
end
