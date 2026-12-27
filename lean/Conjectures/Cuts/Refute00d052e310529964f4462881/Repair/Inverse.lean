import Conjectures.Cuts.Refute00d052e310529964f4462881.Basic

noncomputable section
open MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Repair

open Finset
open scoped ArithmeticFunction.Moebius Classical

def cut (N : ℕ) (B : ℕ → ℝ) (k : ℕ) := if k ≤ N then B k else 0

def coef (N : ℕ) (B : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 N, (μ j:ℝ) * cut N B (j^2*m)

variable {N n k m d : ℕ} {B : ℕ → ℝ}

theorem sqmul_ge (hd : 1 ≤ d) (hn : 1 ≤ n) : d ≤ d^2*n ∧ n ≤ d^2*n := by
  rw [sq]
  constructor
  · exact (Nat.le_mul_of_pos_right d hd).trans (Nat.le_mul_of_pos_right _ hn)
  · exact Nat.le_mul_of_pos_left n (Nat.mul_pos hd hd)

theorem coef_cut (hm : N < m) (B : ℕ → ℝ) : coef N B m = 0 := by
  apply sum_eq_zero
  intro j hj
  have hl := (sqmul_ge (mem_Icc.mp hj).1 (show 1 ≤ m by omega)).2
  simp [cut, show ¬ j^2*m ≤ N by omega]

private theorem cancel (k : ℕ) :
    (∑ p ∈ k.divisorsAntidiagonal, (μ p.2 : ℝ)) = if k = 1 then 1 else 0 := by
  rw [Nat.sum_divisorsAntidiagonal' (fun _ j => (μ j : ℝ)), ← Int.cast_sum,
    ← ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_moebius,
    ArithmeticFunction.one_apply, Int.cast_ite, Int.cast_one, Int.cast_zero]

private theorem rect_divisors (hk : 1 ≤ k) (hkN : k ≤ N) :
    ((Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1*p.2=k)) =
      k.divisorsAntidiagonal := by
  ext p
  rw [mem_filter, mem_product, mem_Icc, mem_Icc, Nat.mem_divisorsAntidiagonal]
  refine ⟨fun h => ⟨h.2, by omega⟩, ?_⟩
  rintro ⟨he,_⟩
  have hp : 0 < p.1*p.2 := by omega
  have ha : 0 < p.1 := Nat.pos_of_mul_pos_right hp
  have hb : 0 < p.2 := Nat.pos_of_mul_pos_left hp
  exact ⟨⟨⟨ha, (Nat.le_mul_of_pos_right p.1 hb).trans (he.le.trans hkN)⟩,
    ⟨hb, (Nat.le_mul_of_pos_left p.2 ha).trans (he.le.trans hkN)⟩⟩, he⟩

theorem coef_inverse (hn : 1 ≤ n) (hnN : n ≤ N) (B : ℕ → ℝ) :
    (∑ d ∈ Icc 1 N, coef N B (d^2*n)) = B n := by
  let s := Icc 1 N ×ˢ Icc 1 N
  let g := fun p : ℕ × ℕ => p.1*p.2
  let F := fun p : ℕ × ℕ => (μ p.2:ℝ) * cut N B ((g p)^2*n)
  have hmap : ∀ p ∈ s, g p ∈ Icc 1 (N*N) := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1,
      Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hb).2⟩
  have hsum : (∑ d ∈ Icc 1 N, coef N B (d^2*n)) = ∑ p ∈ s, F p := by
    rw [sum_product]
    refine sum_congr rfl fun d _ => sum_congr rfl fun j _ => ?_
    dsimp [F,g]
    rw [show j^2*(d^2*n)=(d*j)^2*n by ring]
  rw [hsum, ← sum_fiberwise_of_maps_to hmap]
  have hi (k : ℕ) (hk : k ∈ Icc 1 (N*N)) :
      (∑ p ∈ s.filter (fun p => g p = k), F p) = if k = 1 then B n else 0 := by
    have hk1 := (mem_Icc.mp hk).1
    have hr : (∑ p ∈ s.filter (fun p => g p = k), F p) =
        (∑ p ∈ s.filter (fun p => g p = k), (μ p.2:ℝ)) * cut N B (k^2*n) := by
      rw [sum_mul]
      exact sum_congr rfl fun p hp => by dsimp only [F]; rw [(mem_filter.mp hp).2]
    rw [hr]
    by_cases h : k ≤ N
    · rw [show s.filter (fun p => g p=k) = k.divisorsAntidiagonal from rect_divisors hk1 h,
        cancel]
      by_cases he : k = 1 <;> simp [he, cut, hnN]
    · have hl := (sqmul_ge hk1 hn).1
      simp [cut, show ¬k^2*n ≤ N by omega, show k ≠ 1 by omega]
  rw [sum_congr rfl hi, sum_ite_eq', ite_eq_left (mem_Icc.mpr
    ⟨le_rfl, Nat.mul_pos (hn.trans hnN) (hn.trans hnN)⟩)]

end Mesh.Repair

end

noncomputable section
open MeasureTheory Filter HalfLog Finset
open scoped Real Topology Classical ArithmeticFunction.Moebius
namespace Mesh.Repair

variable {N n m : ℕ}

def squareTest (m n : ℕ) : ℝ := if ∃ d : ℕ, 1 ≤ d ∧ d^2*n=m then 1 else 0

theorem square_test (hm : m ≤ N) (hn : 1 ≤ n) :
    squareTest m n = ∑ d ∈ Icc 1 N, if d^2*n=m then (1:ℝ) else 0 := by
  unfold squareTest
  split
  · rename_i h
    obtain ⟨d,hd,rfl⟩ := h
    have hd' : d ∈ Icc 1 N := mem_Icc.mpr ⟨hd,(sqmul_ge hd hn).1.trans hm⟩
    rw [sum_eq_single_of_mem d hd', ite_eq_left rfl]
    intro j _ hne
    apply ite_eq_right
    intro he
    have hq := Nat.eq_of_mul_eq_mul_right hn he
    apply hne
    nlinarith
  · rename_i h
    symm
    exact sum_eq_zero (fun d hd => ite_eq_right (fun he => h ⟨d,(mem_Icc.mp hd).1,he⟩))

theorem repair_exact (B : ℕ → ℝ) (hn : 1 ≤ n) (hnN : n ≤ N) :
    (∑ m ∈ Icc 1 N, coef N B m * squareTest m n) = B n := by
  have he : (∑ m ∈ Icc 1 N, coef N B m * squareTest m n) =
      ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d^2*n=m then coef N B m else 0 := by
    refine sum_congr rfl (fun m hm => ?_)
    rw [square_test (mem_Icc.mp hm).2 hn, mul_sum]
    simp
  rw [he, sum_comm, ← coef_inverse hn hnN B]
  refine sum_congr rfl (fun d hd => ?_)
  rw [sum_ite_eq]
  split
  · rfl
  · rename_i h
    apply (coef_cut _ B).symm
    have hd' := (mem_Icc.mp hd).1
    have := hn.trans (sqmul_ge hd' hn).2
    rw [mem_Icc] at h
    omega

theorem coef_bound (B : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k : ℕ, m ≤ k → k ≤ N → |B k| ≤ C) (hm : 1 ≤ m) :
    |coef N B m| ≤ N*C := by
  unfold coef
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : ∀ j ∈ Icc 1 N, |(μ j:ℝ)*cut N B (j^2*m)| ≤ C := by
    intro j hj
    have hμ : |(μ j:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=j))
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hμ).trans ?_
    unfold cut
    split
    · exact hb _ (sqmul_ge (mem_Icc.mp hj).1 hm).2 ‹_›
    · simpa using hC
  refine (sum_le_sum he).trans ?_
  simp [Nat.card_Icc]

end Mesh.Repair

end

noncomputable section
open MeasureTheory Filter HalfLog Finset
open scoped Real Topology Classical ArithmeticFunction.Moebius
namespace Mesh.Repair

def observe (f : ℝ → ℝ) (x : ℝ) := f (Real.log x) / Real.exp (Real.log x/2)
def sampled (f : ℝ → ℝ) (n : ℕ) := observe f (Real.sqrt n)
def restore (f : ℝ → ℝ) (b : ℕ → ℝ → ℝ) (N : ℕ) (r : ℝ) :=
  f r - ∑ m ∈ Icc 1 N, coef N (sampled f) m * b m r

variable {b : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {n N m : ℕ}

theorem node_eq (n : ℕ) : Real.log (Real.sqrt n) = node n :=
  Real.log_sqrt (Nat.cast_nonneg n)

theorem sampled_eq (f : ℝ → ℝ) (n : ℕ) :
    sampled f n = f (node n) / Real.exp (node n/2) := by rw [sampled, observe, node_eq]

theorem observe_logSum (g : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    observe (logSum g) x = sums g x := by
  rw [observe, logSum, Real.exp_log hx, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

theorem normalize_restore (f : ℝ → ℝ) (b : ℕ → ℝ → ℝ) (N : ℕ) (x : ℝ) :
    observe (restore f b N) x = observe f x -
      ∑ m ∈ Icc 1 N, coef N (sampled f) m * observe (b m) x := by
  unfold observe restore
  rw [sub_div, sum_div]
  simp_rw [mul_div_assoc]

theorem restore_hit (h : Correctors b) (f : ℝ → ℝ) (hn : 1 ≤ n) (hnN : n ≤ N) :
    restore f b N (node n) = 0 := by
  have he (m : ℕ) (hm : m ∈ Icc 1 N) :
      coef N (sampled f) m * b m (node n) =
      coef N (sampled f) m * squareTest m n * Real.exp (node n/2) := by
    rw [h.hit m n (mem_Icc.mp hm).1 hn, squareTest]
    ring
  rw [restore, sum_congr rfl he, ← sum_mul, repair_exact (sampled f) hn hnN,
    sampled_eq, div_mul_cancel₀ _ (Real.exp_pos _).ne', sub_self]

theorem restore_ker (h : Correctors b) (hf : ker f) (N : ℕ) : ker (restore f b N) := by
  let w := fun m => coef N (sampled f) m
  have hs (s : Finset ℕ) (hS : ∀ m ∈ s, 1 ≤ m) :
      ker (fun x => f x - ∑ m ∈ s, w m * b m x) := by
    induction s using Finset.induction_on with
    | empty => simpa using hf
    | @insert m s hm ih =>
      have hi := ih (fun j hj => hS j (mem_insert_of_mem hj))
      have hj := Collision.scale (h.good m (hS m (mem_insert_self _ _))) (-w m)
      have he : (fun x => f x - ∑ j ∈ insert m s, w j * b j x) =
          fun x => (f x - ∑ j ∈ s, w j * b j x) + -w m * b m x := by
        funext x
        rw [sum_insert hm]
        ring
      rw [he]
      exact Collision.add hi hj
  exact hs (Icc 1 N) (fun _ hm => (mem_Icc.mp hm).1)

theorem observe_near (h : Correctors b) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, (m:ℝ) < x^2 →
      |observe (b m) x| ≤ C*circleCost m (x^2) := by
  obtain ⟨C,hC,he⟩ := h.edge
  refine ⟨C,hC,fun m hm x hl => ?_⟩
  have ht := he m hm (x^2) hl
  rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] at ht
  rw [observe, abs_div, abs_of_pos (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact ht

end Mesh.Repair

end
