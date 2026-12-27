import Conjectures.GaussianBeal.FourPrimePair.Sieve

namespace Gaussian47

def gates : List Gate :=
  [⟨5,2,1,7,83⟩, ⟨5,3,3,7,83⟩, ⟨13,5,10,5,32⟩, ⟨13,8,2,5,32⟩,
   ⟨17,4,1,5,25⟩, ⟨17,13,13,5,25⟩, ⟨29,12,27,4,15⟩, ⟨29,17,24,4,15⟩,
   ⟨37,6,6,4,12⟩, ⟨37,31,1,4,12⟩, ⟨41,9,10,3,11⟩, ⟨41,32,33,3,11⟩,
   ⟨53,23,10,3,8⟩, ⟨53,30,35,3,8⟩, ⟨61,11,57,3,7⟩, ⟨61,50,44,3,7⟩,
   ⟨73,27,35,3,6⟩, ⟨73,46,4,3,6⟩, ⟨89,34,80,2,5⟩]

theorem gates_ok : gates.all GateOK = true := by decide +kernel

def point (k : ℕ) : GaussianInt :=
  ⟨((k % 600 : ℕ) : ℤ) - 251, ((k / 600 : ℕ) : ℤ) - 163⟩

theorem point_pos {b : GaussianInt} (hb : b.norm.natAbs ≤ 26880) : point (pos b) = b := by
  obtain ⟨hr,hr',hi,hi'⟩ := b_box hb
  apply Zsqrtd.ext <;> simp only [point, pos] <;> omega

def quotient (b c : GaussianInt) : GaussianInt :=
  let d := c.re*c.re + c.im*c.im
  ⟨(b.re*c.re + b.im*c.im)/d, (b.im*c.re - b.re*c.im)/d⟩

def blocked (r : ℕ) (z : GaussianInt) (k : ℕ) : Bool :=
  let b := point k
  let c := rhs r z b
  decide (c = 0) || decide (b = c * quotient b c)

def lead : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, s =>
    let k := 1 <<< n
    let t := s >>> k
    if t == 0 then lead n s else k + lead n t

/- Use the high bits to propose at most two exceptions. The equalities
below check coverage even if the proposed indices were arbitrary. -/
def finish (r : ℕ) (z : GaussianInt) (s : ℕ) : Bool :=
  let i := lead 18 s
  let j := lead 18 (s - 2^i)
  s == 0 || (blocked r z i &&
    (s == 2^i || (blocked r z j && s == (2^i ||| 2^j))))

theorem finished {r k s : ℕ} {z : GaussianInt} (f : finish r z s = true)
    (h : s.testBit k = true) : blocked r z k = true := by
  simp only [finish, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at f
  rcases f with h0 | ⟨hi, hs | ⟨hj, hs⟩⟩
  · simp [h0] at h
  · rw [hs, Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact h ▸ hi
  · rw [hs, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow,
      decide_eq_true_eq, decide_eq_true_eq] at h
    rcases h with h|h
    · exact h ▸ hi
    · exact h ▸ hj

def check (q r : ℕ) (z : GaussianInt) : Bool := finish r z (run q r z gates valid)

theorem reject {q r : ℕ} {z a b c : GaussianInt} (pass : check q r z = true)
    (hb : b.norm.natAbs ≤ 26880) (hc : 2 ≤ c.norm.natAbs) (bc : IsCoprime b c)
    (eqz : c = rhs r z b) : a ^ 4 + b ^ q ≠ c ^ r := by
  subst c
  intro he
  obtain ⟨hr,hr',hi,hi'⟩ := b_box hb
  have hv : valid.testBit (pos b) = true := valid_bit (by omega) (by omega)
  have bad := finished pass (run_bit hb he gates_ok hv)
  simp only [blocked, point_pos hb, Bool.or_eq_true, decide_eq_true_eq] at bad
  rcases bad with e | e
  · rw [e] at hc
    exact (by decide : ¬ (2 : ℕ) ≤ (0 : GaussianInt).norm.natAbs) hc
  · exact G33.forbid hc bc ⟨_,e⟩

end Gaussian47
