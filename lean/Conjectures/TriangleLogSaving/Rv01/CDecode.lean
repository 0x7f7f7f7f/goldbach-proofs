import Conjectures.TriangleLogSaving.Rv01.CPhaseRows

noncomputable section
namespace TriangleRv01.Low
open Finset PrimeRows Real
open scoped Classical
variable {c : Case} {m n : ℕ}

lemma prime_subset {p q : ℕ} (h : q ≤ p) : P q ⊆ P p := fun _ hl =>
  mem_prime.mpr ⟨(mem_prime.mp hl).1,(mem_prime.mp hl).2.trans h⟩

lemma smooth_smaller {p q : ℕ} (h : q ≤ p) (n : ℕ) :
    smooth q (smooth p n) = smooth q n :=
  prod_congr rfl fun l hl => by rw [s_fact,ite_eq_left (prime_subset h hl)]

lemma smooth_larger {p q : ℕ} (h : q ≤ p) (n : ℕ) :
    smooth p (smooth q n) = smooth q n := by
  refine Eq.trans ?_ (smooth_smaller (le_refl q) n)
  symm
  refine prod_subset (prime_subset h) ?_
  intro l _ hl
  rw [s_fact,ite_eq_right hl,pow_zero]

lemma smooth_mul_free {q : ℕ} (hf : free q m) (hp : 0 < m) (hn : 0 < n) :
    smooth q (m*n) = smooth q n := by
  apply prod_congr rfl
  intro l hl
  rw [Nat.factorization_mul hp.ne' hn.ne',Finsupp.add_apply,Many.free_fact hf ⟨l,hl⟩,
    zero_add]

namespace Room
variable (d : Room c)
include d

lemma digit_size (hn : smooth c.p n = n) (hk : c.keep n) (l : Small c) :
    n.factorization l.val ≤ depth c := by
  have hp : 0 < n := Nat.pos_of_ne_zero (hn ▸ s_ne c.p n)
  have hh : l.val^(n.factorization l.val) ∣ n :=
    (show l.val^(n.factorization l.val) ∣ smooth c.p n from
      dvd_prod_of_mem (fun a => a ^ n.factorization a) l.property).trans (dvd_of_eq hn)
  have he := Real.log_le_log (Nat.cast_pos.mpr (pow_pos (Many.prime l).pos _))
    (Nat.cast_le.mpr (Nat.le_of_dvd hp hh))
  rw [Nat.cast_pow,Real.log_pow] at he
  have hl : (1:ℝ)/2 ≤ Real.log l.val := by
    refine le_trans (b:=Real.log 2) (by linarith [Real.log_two_gt_d9]) ?_
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (Many.prime l).two_le)
  have ht := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (n.factorization l.val))
  exact Nat.cast_le.mp (show (n.factorization l.val:ℝ) ≤ depth c by
    linarith only [ht,he,d.kept hn hk,d.depth_lo,d.zlo])

lemma decode_part (hn : smooth c.p n = n) (hk : c.keep n) :
    Many.part (Many.encode c.p (depth c) n) = n := by
  refine Eq.trans ?_ hn
  rw [Many.part,PrimeRows.smooth,← Finset.prod_coe_sort (P c.p) (fun l => l ^ n.factorization l)]
  refine prod_congr rfl fun l _ => ?_
  rw [Many.encode,Fin.val_ofNat,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (d.digit_size hn hk l))]

end Room
namespace Setup
variable (e : Setup c) {i : Index c}

def decode (n : ℕ) := Many.encode c.p (depth c) (smooth e.q n)

lemma smooth_keep (hk : c.keep n) : c.keep (smooth e.q n) := by
  constructor
  · rw [smooth_smaller e.pred]
    exact hk.1
  rw [s_fact]
  split
  · exact hk.2
  have hH : 1 ≤ c.H := le_trans (by norm_num : (1:ℝ) ≤ 100) e.legal.time.log
  rw [Nat.cast_zero,zero_mul]
  exact pow_nonneg (Real.log_nonneg hH) _

lemma part_decode (d : Room c) (hk : c.keep n) :
    Many.part (e.decode n) = smooth e.q n :=
  d.decode_part (smooth_larger e.q_le n) (e.smooth_keep hk)

lemma part_fits (hi : e.q=c.p ∨ (i e.pin).val=0) :
    smooth e.q (Many.part i) = Many.part i := by
  by_cases h : e.q=c.p
  · rw [h,Many.smooth_part]
  have he : (Many.part i).factorization c.p = 0 :=
    (Many.part_fact i e.pin).trans (hi.resolve_left h)
  have hs := Many.smooth_part i
  rw [smooth_step e.legal.prime,he,pow_zero,one_mul] at hs
  exact (e.adjacent.resolve_left h).symm ▸ hs

lemma decode_fits (d : Room c) (hk : c.keep n) :
    e.q=c.p ∨ (e.decode n e.pin).val=0 := by
  by_cases h : e.q=c.p
  · exact Or.inl h
  refine Or.inr ?_
  have hp : c.p ∉ P e.q := fun hh => h (le_antisymm e.q_le (mem_prime.mp hh).2)
  rw [← Many.part_fact,e.part_decode d hk,s_fact]
  exact ite_eq_right hp

lemma decode_row (hp : 0 < m) (hf : free e.q m) (hi : e.q=c.p ∨ (i e.pin).val=0) :
    rough e.q (m*Many.part i) = m ∧ e.decode (m*Many.part i) = i := by
  have hh := (smooth_mul_free hf hp (Many.part_pos i)).trans (e.part_fits hi)
  rw [rough,hh,Nat.mul_div_cancel _ (Many.part_pos _),decode,hh,code_part]
  exact ⟨rfl,rfl⟩

lemma row_keep (hp : 0 < m) (hf : free e.q m)
    (ha : m.factorization c.p ∈ e.layers) (hi : c.keep (Many.part i))
    (hfit : e.q=c.p ∨ (i e.pin).val=0) :
    c.keep (m*Many.part i) := by
  constructor
  · rw [smooth_mul_free (free_down hf e.pred) hp (Many.part_pos i)]
    exact hi.1
  rw [Nat.factorization_mul hp.ne' (Many.part_pos i).ne',Finsupp.add_apply]
  rcases hfit with h|h
  · rw [h] at hf
    rw [show m.factorization c.p = 0 from Many.free_fact hf e.pin,zero_add]
    exact hi.2
  have he : (Many.part i).factorization c.p = 0 := (Many.part_fact i e.pin).trans h
  rw [he,add_zero]
  exact (e.layer_mem.mp ha).2

end Setup
end TriangleRv01.Low
