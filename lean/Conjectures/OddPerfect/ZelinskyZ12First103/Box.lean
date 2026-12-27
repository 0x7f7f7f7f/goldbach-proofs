import Conjectures.OddPerfect.ZelinskyZ01

namespace Conjectures.OddPerfect.ZelinskyZ12First103

namespace Screen103
def leastPower (R p : ℕ) := p ^ (Nat.log p (2*R-1) + 1)

theorem leastPower_bounds {R p k : ℕ} (hR : 0 < R) (hp : 1 < p)
    (hk : 2*R ≤ p ^ k) : 2*R ≤ leastPower R p ∧ leastPower R p ≤ p^k := by
  constructor
  · have ht := Nat.lt_pow_succ_log_self hp (2*R-1)
    change 2*R - 1 < leastPower R p at ht
    omega
  · apply Nat.pow_le_pow_right (by omega)
    exact Nat.log_lt_of_lt_pow (by omega) (by omega)

/-- The upper estimate for a component and for the combined error in Z01. -/
theorem screen_exact {n R p : ℕ} (hn : 2 ≤ n)
    (hpr : 2*n ≤ ∑ d ∈ n.divisors, d ∧
      ∀ d ∈ n.properDivisors, (∑ t ∈ d.divisors, t) < 2*d)
    (hr : R = ∏ q ∈ n.primeFactors, q)
    (hb : ∀ q ∈ n.primeFactors, 2*R ≤ q^(n.factorization q+1))
    (hg : R = 2*R.totient + 3) (hp : p ∈ n.primeFactors) :
    (3 : ℚ) < (∑ q ∈ n.primeFactors, (R : ℚ) / leastPower R q) +
      ((p : ℚ) - 1) * R / leastPower R p := by
  have hR : 0 < R := by omega
  have he (q : ℕ) (hq : q ∈ n.primeFactors) :=
    leastPower_bounds hR (Nat.prime_of_mem_primeFactors hq).one_lt (hb q hq)
  have hdiv (q : ℕ) (hq : q ∈ n.primeFactors) (x : ℚ) (hx : 0 ≤ x) :
      x / ↑(q^(n.factorization q+1) : ℕ) ≤ x / (leastPower R q : ℚ) := by
    apply div_le_div_of_nonneg_left hx
    · exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2*R) (he q hq).1
    · exact_mod_cast (he q hq).2
  have h := ((Conjectures.OddPerfect.ZelinskyZ01.2 n hn).2 hpr).2 p hp
  have hgap : (R : ℚ) - 2*R.totient = 3 := by
    have hh : (R : ℚ) = 2*R.totient + 3 := by exact_mod_cast hg
    linarith
  simp only [← hr, hgap] at h
  refine h.trans_le (add_le_add (Finset.sum_le_sum fun q hq => hdiv q hq _ (by positivity))
    (hdiv p hp _ ?_))
  have h1 : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  exact mul_nonneg (sub_nonneg.mpr h1.le) (by positivity)

def inBox (p : ℕ) (b : ℕ × ℕ) := b.1 ≤ p ∧ p ≤ b.2

def boxPower (lo : ℕ) (b : ℕ × ℕ) : ℕ :=
  (max 1 b.1) ^ (Nat.log b.2 (2*lo-1) + 1)

/-- A rounded-up upper bound for scale times the normalized component. -/
def boxCost (scale lo hi : ℕ) (b : ℕ × ℕ) : ℕ :=
  let z := boxPower lo b
  min ((scale+1)/2) ((scale*hi+z-1)/z)

/-- Each interval can supply the marked prime for the strict inequality in Z01. -/
def checkBox (scale lo hi : ℕ) (B : List (ℕ × ℕ)) : Bool :=
  let cost := boxCost scale lo hi
  let sum := (B.map cost).sum
  B.any fun b => decide (sum + (b.2-1)*cost b ≤ 3*scale)

theorem boxPower_le {lo R p : ℕ} {b : ℕ × ℕ}
    (hp : 1 < p) (hb : inBox p b) (hlo : lo ≤ R) :
    boxPower lo b ≤ leastPower R p := by
  apply (Nat.pow_le_pow_left (max_le hp.le hb.1) _).trans
  apply Nat.pow_le_pow_right (by omega)
  have he : Nat.log b.2 (2*lo-1) ≤ Nat.log p (2*R-1) :=
    (Nat.log_anti_left hp hb.2).trans (Nat.log_monotone (by omega))
  exact Nat.succ_le_succ he

private theorem round_up (x d : ℕ) (hd : 0 < d) : x ≤ ((x+d-1)/d)*d := by
  have h := Nat.div_add_mod (x+d-1) d
  have ht := Nat.mod_lt (x+d-1) hd
  rw [Nat.mul_comm]
  omega

theorem scaled_boxCost {scale lo hi R p : ℕ} {b : ℕ × ℕ}
    (hp : 1 < p) (hb : inBox p b) (hlo : lo ≤ R) (hhi : R ≤ hi) :
    (scale : ℚ) * ((R : ℚ) / leastPower R p) ≤ boxCost scale lo hi b := by
  have hd : 0 < boxPower lo b := pow_pos (by omega : 0 < max 1 b.1) _
  have he := boxPower_le hp hb hlo
  have ht : 2*R ≤ leastPower R p := by
    have hx : 2*R-1 < leastPower R p := Nat.lt_pow_succ_log_self hp _
    omega
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by exact_mod_cast hd.trans_le he : (0 : ℚ) < leastPower R p)).mpr
  suffices scale * R ≤ boxCost scale lo hi b * leastPower R p by exact_mod_cast this
  unfold boxCost
  dsimp only
  rw [min_def]
  split
  · calc
      _ ≤ ((scale+1)/2 * 2) * R := Nat.mul_le_mul_right R (by omega)
      _ = (scale+1)/2 * (2*R) := Nat.mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  · exact (Nat.mul_le_mul_left scale hhi).trans
      ((round_up _ _ hd).trans (Nat.mul_le_mul_left _ he))

private theorem box_sum {scale lo hi R : ℕ} {l : List ℕ} {B : List (ℕ × ℕ)}
    (hlo : lo ≤ R) (hhi : R ≤ hi) (h : List.Forall₂ inBox l B)
    (hp : ∀ p ∈ l, 1 < p) :
    (scale : ℚ) * (l.map fun q => (R : ℚ) / leastPower R q).sum ≤
      ((B.map (boxCost scale lo hi)).sum : ℕ) := by
  induction h with
  | nil => simp
  | cons hb _ ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Nat.cast_add]
    exact add_le_add (scaled_boxCost (hp _ List.mem_cons_self) hb hlo hhi)
      (ih fun _ hx => hp _ (List.mem_cons_of_mem _ hx))

private theorem box_selected {l : List ℕ} {B : List (ℕ × ℕ)} {b : ℕ × ℕ}
    (h : List.Forall₂ inBox l B) (hb : b ∈ B) :
    ∃ p ∈ l, inBox p b := by
  induction h with
  | nil => simp at hb
  | cons h _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    obtain ⟨p, hp, ht⟩ := ih hb
    exact ⟨p, List.mem_cons_of_mem _ hp, ht⟩

theorem screen_box {n R scale lo hi : ℕ} {l : List ℕ} {B : List (ℕ × ℕ)}
    (hn : 2 ≤ n)
    (hpr : 2*n ≤ ∑ d ∈ n.divisors, d ∧
      ∀ d ∈ n.properDivisors, (∑ t ∈ d.divisors, t) < 2*d)
    (hr : R = ∏ q ∈ n.primeFactors, q)
    (hb : ∀ q ∈ n.primeFactors, 2*R ≤ q^(n.factorization q+1))
    (hg : R = 2*R.totient + 3)
    (hl : l.toFinset = n.primeFactors) (hd : l.Nodup)
    (hbox : List.Forall₂ inBox l B) (hlo : lo ≤ R) (hhi : R ≤ hi)
    (hs : 0 < scale) (hc : checkBox scale lo hi B = true) : False := by
  have hp (q : ℕ) (hq : q ∈ l) : q ∈ n.primeFactors := by
    rw [← hl]; exact List.mem_toFinset.mpr hq
  have hgt (q : ℕ) (hq : q ∈ l) : 1 < q := (Nat.prime_of_mem_primeFactors (hp q hq)).one_lt
  obtain ⟨b, hB, ht⟩ := List.any_eq_true.mp hc
  obtain ⟨p, hpl, hpb⟩ := box_selected hbox hB
  have he := screen_exact hn hpr hr hb hg (hp p hpl)
  rw [← hl, List.sum_toFinset _ hd, mul_div_assoc] at he
  have hu := mul_lt_mul_of_pos_left he (by exact_mod_cast hs : (0 : ℚ) < scale)
  rw [mul_add, mul_left_comm (scale:ℚ) ((p:ℚ)-1)] at hu
  have hp' : (1 : ℚ) < p := by exact_mod_cast hgt p hpl
  have hmark : ((p : ℚ)-1) * ((scale:ℚ) * ((R:ℚ) / leastPower R p)) ≤
      (((b.2-1) * boxCost scale lo hi b : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub ((hgt p hpl).le.trans hpb.2), Nat.cast_one]
    have hpq : (p:ℚ) ≤ b.2 := by exact_mod_cast hpb.2
    exact mul_le_mul (by linarith)
      (scaled_boxCost (hgt p hpl) hpb hlo hhi) (by positivity)
      (by linarith)
  have hnat : (B.map (boxCost scale lo hi)).sum + (b.2-1)*boxCost scale lo hi b ≤
      3*scale := of_decide_eq_true ht
  have hcontra := hu.trans_le (add_le_add (box_sum hlo hhi hbox hgt) hmark)
  rw [mul_comm (scale:ℚ) 3] at hcontra
  exact hcontra.not_ge (by exact_mod_cast hnat)

end Screen103

end Conjectures.OddPerfect.ZelinskyZ12First103
