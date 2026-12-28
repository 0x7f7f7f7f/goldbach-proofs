import Conjectures.TriangleLogSaving.Rv01.CLowTaylor

noncomputable section
namespace TriangleRv01.Low
open Finset Osc PrimeRows Real
open scoped Classical
variable {c : Case}

structure Setup (c : Case) where
  legal : c.Legal
  center : ℝ
  q : ℕ
  adjacent : c.adjacent q
  twist : Many.Tune
  α : ℝ
  range : α ∈ Set.Icc (0:ℝ) (3/5)

abbrev Point (c : Case) := Small c → ℝ

def value (x : Point c) (l : ℕ) : ℝ :=
  if h : l ∈ P c.p then x ⟨l,h⟩ else 0

lemma value_small (x : Point c) (l : Small c) : value x l.val = x l := by
  simp [value,l.property]

lemma cis_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    cis (∑ i ∈ s, f i) = ∏ i ∈ s, cis (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [cis_zero]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,cis_add,ih]

lemma cis_pow (z : ℝ) (k : ℕ) : cis (k*z) = (cis z)^k := by
  induction k with
  | zero => simp [cis_zero]
  | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,cis_add,ih,pow_succ]

namespace Setup
variable (e : Setup c)

include e in
lemma p_mem : c.p ∈ P c.p := mem_prime.mpr ⟨e.legal.prime,le_rfl⟩

lemma q_le : e.q ≤ c.p := by rcases e.adjacent with h|h <;> omega

lemma Q_le : c.Q ≤ e.q := by
  have := e.legal.next
  rcases e.adjacent with h|h <;> omega

lemma twists : c.S ⊆ P e.q := by
  intro l hl
  obtain ⟨hp,hq⟩ := e.legal.ps l hl
  exact mem_prime.mpr ⟨hp,hq.trans e.Q_le⟩

def theta (x : Point c) : Many.Tune :=
  fun l k => 2*Real.pi*((k:ℝ)*value x l) + Many.modify c.S e.twist l k

def phase (x : Point c) (s : ℝ) (l : ℕ) :=
  2*Real.pi*value x l - (e.center+s)*Real.log l

lemma high_theta (x : Point c) {l : ℕ} (hl : c.Q < l) (k : ℕ) :
    e.theta x l k = 2*Real.pi*(k*value x l) := by
  have hh : l ∉ c.S := fun h => (not_le.mpr hl) (e.legal.ps _ h).2
  simp [theta,Many.modify,hh]

def β (l : ℕ) : ℝ :=
  if l = c.p then (if e.q = c.p then e.α else 0) else Many.decay l

lemma β_nn (l : ℕ) : 0 ≤ e.β l := by
  rw [β]
  split
  · split
    · exact e.range.1
    exact le_rfl
  exact Many.decay_nn _

lemma β_le (l : Small c) : e.β l.val ≤ bare c l := by
  rw [β,bare]
  split
  · split
    · exact e.range.2
    norm_num
  exact le_rfl

lemma β_bound {l : ℕ} (hp : l.Prime) : e.β l ≤ 4/5 := by
  rw [β]
  split
  · split
    · exact e.range.2.trans (by norm_num)
    norm_num
  rw [Many.decay,inv_le_comm₀ (sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)) (by norm_num),
    Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
  exact le_trans (by norm_num : ((4:ℝ)/5)⁻¹ ^ 2 ≤ 2) (by exact_mod_cast hp.two_le)

def core (l k : ℕ) := (e.β l:ℂ)^k * cis (Many.modify c.S e.twist l k)
def unitTerm (k : ℕ) : ℂ := if k=0 then 1 else 0
def high (l k : ℕ) := if l ≤ c.Q then unitTerm k else e.core l k
def undo (l k : ℕ) := if c.Q < l ∧ k=1 then -(e.β l:ℂ) else unitTerm k

lemma unit_le {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : ‖unitTerm k‖ ≤ r^k := by
  by_cases h : k = 0
  · simp [unitTerm,h]
  simpa only [unitTerm,ite_eq_right h,norm_zero] using pow_nonneg hr k

lemma core_le (l : Small c) (k : ℕ) : ‖e.core l k‖ ≤ bare c l ^ k := by
  rw [core,norm_mul,cis_norm,mul_one,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (e.β_nn _)]
  exact pow_le_pow_left₀ (e.β_nn _) (e.β_le l) k

lemma high_le (l : Small c) (k : ℕ) : ‖e.high l k‖ ≤ bare c l ^ k := by
  rw [high]
  split
  · exact unit_le ((e.β_nn _).trans (e.β_le l)) _
  exact e.core_le l k

lemma undo_le (l : Small c) (k : ℕ) : ‖e.undo l k‖ ≤ bare c l ^ k := by
  rw [undo]
  split
  · rename_i h
    rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg (e.β_nn _),h.2,pow_one]
    exact e.β_le l
  exact unit_le ((e.β_nn _).trans (e.β_le l)) _

def tape (f : ℕ → ℕ → ℂ) (hf : ∀ l : Small c, ∀ k, ‖f l k‖ ≤ bare c l ^ k) :
    Tape c where
  a i := (∏ l : Small c, f l (i l)) * cis (-e.center*Real.log (Many.part i))
  le i := by
    rw [norm_mul,cis_norm,mul_one,norm_prod]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hf l _)

def main := e.tape e.core e.core_le
def remote := e.tape e.high e.high_le
def inverse := e.tape e.undo e.undo_le

def atom (f : ℕ → ℕ → ℂ) (x : Point c) (s : ℝ) (l k : ℕ) :=
  f l k * cis ((k:ℝ)*e.phase x s l)

def factor (f : ℕ → ℕ → ℂ) (x : Point c) (s : ℝ) (l : ℕ) :=
  ∑ k : Fin (depth c+1), e.atom f x s l k

lemma term_tape (f : ℕ → ℕ → ℂ) (hf : ∀ l : Small c, ∀ k, ‖f l k‖ ≤ bare c l ^ k)
    (x : Point c) (s : ℝ) (i : Index c) :
    ((e.tape f hf).full x).term s i = ∏ l : Small c, e.atom f x s l (i l) := by
  simp only [Many.Sound.term,Tape.full,sound,tape,Many.part_log_sum,Finset.mul_sum,cis_sum,
    wave,powers,← Finset.prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  rw [atom,phase,value_small,mul_assoc,mul_assoc,mul_assoc,← cis_add,← cis_add]
  congr 2
  ring

lemma val_tape (f : ℕ → ℕ → ℂ) (hf : ∀ l : Small c, ∀ k, ‖f l k‖ ≤ bare c l ^ k)
    (x : Point c) (s : ℝ) :
    ((e.tape f hf).full x).val s = ∏ l ∈ P c.p, e.factor f x s l := by
  rw [← Finset.prod_coe_sort]
  simp only [factor,Many.Sound.val,e.term_tape,Fintype.prod_sum]

end Setup
end TriangleRv01.Low
