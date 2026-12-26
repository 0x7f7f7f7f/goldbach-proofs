import Mathlib.Tactic.Rify
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase27
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_EllipticRank_Inv_Quote_Expect
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGScaleBounds

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_EllipticRank_Inv_Quote_Smooth -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open scoped BigOperators

variable {P : Palette}

structure Window (P : Palette) (ι : Type*) [Fintype ι] where
  cost : Multiset ι → ℝ
  zero : cost 0 = 0
  lip (s : Multiset ι) (i : ι) (size : s.card ≤ P.s.T ^ 60) :
    |cost (s + {i}) - cost s| ≤ (P.s.M : ℝ) ^ 24
  card : Fintype.card ι ≤ P.s.M ^ 3
  ray : Multiset ι
  size : ray.card ≤ 2 * P.s.T
  k : ℕ
  lo : P.s.T ^ 12 ≤ k
  hi : k ≤ P.s.T ^ 30

namespace Window

variable {ι : Type*} [Fintype ι]
variable (w : Window P ι)

def width (P : Palette) := P.s.T ^ 7

abbrev Box (P : Palette) (ι : Type*) := ι → Fin (width P)

instance : NeZero (width P) := ⟨(show 0 < width P by unfold width; exact pow_pos P.s.T_pos_nat 7).ne'⟩
instance : NeZero w.k := ⟨(show 0 < w.k from lt_of_lt_of_le (pow_pos P.s.T_pos_nat 12) w.lo).ne'⟩

abbrev Spin := Fin w.k × Box P ι

def noise (b : Box P ι) : Multiset ι :=
  ∑ i, (b i).val • ({i} : Multiset ι)

theorem noise_count (b : Box P ι) :
    (noise b).card ≤ Fintype.card ι * width P := by
  simp [noise]

  exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => (b i).isLt.le)).trans (by simp)

theorem noise_update [DecidableEq ι] (b : Box P ι) (i : ι) (j) :
    noise (Function.update b i j) = noise (Function.update b i 0) + j.val • ({i} : Multiset ι) := by
  unfold noise
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  conv => rhs; lhs; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Function.update_self,Function.update_self,Fin.val_zero,zero_smul,add_zero]
  exact congrArg (· + _) (Finset.sum_congr rfl (fun k h => by
    rw [Function.update_of_ne (Finset.mem_erase.mp h).1,Function.update_of_ne (Finset.mem_erase.mp h).1]))

include w in
theorem noise_bound (b : Box P ι) : (noise b).card ≤ P.s.T ^ 8 := by
  refine (noise_count b).trans ?_
  unfold width
  calc Fintype.card ι * P.s.T^7 ≤ P.s.M^3 * P.s.T^7 := Nat.mul_le_mul_right _ w.card
    _ ≤ P.s.T * P.s.T^7 := Nat.mul_le_mul_right _ P.s.M3_le_T_nat
    _ = P.s.T^8 := (pow_succ' P.s.T 7).symm

theorem ray_bound {m} (h : m ≤ w.k) :
    (m • w.ray).card ≤ P.s.T ^ 33 := by
  rw [Multiset.card_nsmul]
  calc m * w.ray.card ≤ P.s.T^30 * (2 * P.s.T) := Nat.mul_le_mul (h.trans w.hi) w.size
    _ = 2 * P.s.T^31 := by ring
    _ ≤ P.s.T^33 := P.s.two_pow_le_nat (by norm_num)

def back (t : w.Spin) : Multiset ι := noise t.2 + t.1.val • w.ray

theorem back_bound (t : w.Spin) : (w.back t).card ≤ P.s.T ^ 34 := by
  rw [back,Multiset.card_add]
  have a := w.noise_bound t.2
  have b := w.ray_bound t.1.isLt.le
  have c := P.s.two_pow_le_nat (a := 33) (b := 34) (by norm_num)
  have d := P.s.pow_mono_nat (a := 8) (b := 33) (by norm_num)
  omega

variable [DecidableEq ι]

theorem shift (f : Multiset ι → ℝ)
    (hf : ∀ s, s.card ≤ P.s.T ^ 40 → |f s| ≤ (P.s.M : ℝ) ^ 24)
    (j : ι) :
    |𝔼 t, (f (w.back t + {j}) - f (w.back t))| ≤ 1 / (P.s.T : ℝ)^6 := by
  rw [expect_prod]
  apply abs_expect_bound; intro m
  rw [expect_update _ j]
  apply abs_expect_bound; intro b
  let s := w.back (m, Function.update b j 0)
  have e (a) : w.back (m, Function.update b j a) = s + a.val • ({j} : Multiset ι) := by
    dsimp [s,back]
    rw [noise_update b j a]; ac_rfl
  simp only [e,add_assoc, ← succ_nsmul]
  have step := expect_delta (width P) (fun n => f (s + n • {j}))
  have fs := w.back_bound (m,Function.update b j 0)
  have bound {n} (h : n ≤ width P) : |f (s + n • {j})| ≤ (P.s.M : ℝ) ^ 24 := by
    apply hf
    rw [Multiset.card_add,Multiset.card_nsmul,Multiset.card_singleton,mul_one]
    change s.card ≤ _ at fs
    unfold width at h
    have c := P.s.two_pow_le_nat (a := 34) (b := 40) (by norm_num)
    have d := P.s.pow_mono_nat (a := 7) (b := 34) (by norm_num)
    omega
  exact P.s.avg_kit (by unfold width; push_cast; exact le_rfl) step (bound le_rfl) (bound (Nat.zero_le _))

def marg (s : Multiset ι) : ℝ :=
  𝔼 t, (w.cost (w.back t + s) - w.cost (w.back t))

theorem marg_zero : w.marg 0 = 0 := by simp [marg]

theorem step (i : ι) {s : Multiset ι} (h : s.card ≤ 2 * P.s.T) :
    |w.marg (s + {i}) - w.marg s - w.marg {i}| ≤ s.card / (P.s.T : ℝ)^6 := by
  induction s using Multiset.induction with
  | empty => simp [w.marg_zero]
  | cons j s ih =>
    rw [Multiset.card_cons] at h ⊢
    have add (r : Multiset ι) :
        w.marg (r + {i}) - w.marg r =
          𝔼 t, (w.cost (w.back t + r + {i}) - w.cost (w.back t + r)) := by
      simp [marg, Finset.expect_sub_distrib, add_assoc]
    have hstep :
        |(w.marg (j ::ₘ s + {i}) - w.marg (j ::ₘ s)) -
          (w.marg (s + {i}) - w.marg s)| ≤ 1 / (P.s.T : ℝ)^6 := by
      rw [add,add, ← Finset.expect_sub_distrib, ← Multiset.singleton_add]
      simp only [← add_assoc]
      apply w.shift (fun r => w.cost (r + s + {i}) - w.cost (r + s))
      intro r hr
      apply w.lip
      rw [Multiset.card_add]
      have a := P.s.two_pow_le_nat (a := 1) (b := 40) (by norm_num)
      rw [pow_one] at a
      have b := P.s.two_pow_le_nat (a := 40) (b := 60) (by norm_num)
      omega
    have ih' := ih (by omega)
    push_cast
    rw [add_div]
    rw [abs_le] at hstep ih' ⊢
    constructor <;> linarith [hstep.1, hstep.2, ih'.1, ih'.2]

theorem linearize {s : Multiset ι} (h : s.card ≤ 2 * P.s.T) :
    |w.marg s - (s.map fun i => w.marg {i}).sum| ≤ s.card / (P.s.T : ℝ)^4 := by
  induction s using Multiset.induction with
  | empty => simp [w.marg_zero]
  | cons j s ih =>
    rw [Multiset.card_cons] at h ⊢

    rw [Multiset.map_cons,Multiset.sum_cons,← Multiset.singleton_add,add_comm _ s]
    have b : s.card ≤ 2 * P.s.T := by omega
    have h1 := ih b
    have h2 := w.step j b
    have h3 := P.s.card_T6_le_T4 b
    push_cast
    rw [add_div]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem additive {s : Multiset ι} (h : s.card ≤ 2 * P.s.T) :
    |w.marg s - (s.map fun i => w.marg {i}).sum| ≤ 2 / (P.s.T : ℝ)^3 :=
  (w.linearize h).trans (P.s.card_T4_le h)

omit [DecidableEq ι] in
theorem lip_many (s t : Multiset ι) (h : s.card + t.card ≤ P.s.T ^ 60) :
    |w.cost (s + t) - w.cost t| ≤ s.card * (P.s.M : ℝ)^24 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.card_cons] at h ⊢
    rw [← Multiset.singleton_add,add_assoc,add_comm _ (s+t)]
    have h1 := ih (by omega)
    have h2 := w.lip (s+t) i (by rw [Multiset.card_add]; omega)
    push_cast
    rw [add_mul, one_mul]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

omit [DecidableEq ι] in
theorem lip_noise (b : Box P ι) (t : Multiset ι) (ht : t.card ≤ P.s.T ^ 33) :
    |w.cost (noise b + t) - w.cost t| ≤ (P.s.T : ℝ)^9 :=
  (w.lip_many _ _ (by
    have a := w.noise_bound b
    have c := P.s.two_pow_le_nat (a := 33) (b := 60) (by norm_num)
    have d := P.s.pow_mono_nat (a := 8) (b := 33) (by norm_num)
    omega)).trans (P.s.T8_M24 (w.noise_bound b))

theorem telescope :
    |w.k * w.marg w.ray - w.cost (w.k • w.ray)| ≤ 2 * (P.s.T : ℝ)^9 := by
  rw [marg,expect_prod,Finset.expect_comm,Finset.mul_expect,
    ← Finset.expect_const (s := Finset.univ (α := Box P ι)) Finset.univ_nonempty
      (w.cost (w.k • w.ray)), ← Finset.expect_sub_distrib]
  apply abs_expect_bound; intro b
  simp only [back,add_assoc,← succ_nsmul]
  rw [expect_delta _ (fun n => w.cost (noise b + n • w.ray)),zero_smul]
  have a := w.lip_noise b _ (w.ray_bound le_rfl)
  have c := w.lip_noise b 0 (by simp)
  have z := w.zero
  rw [z, sub_zero] at c
  rw [abs_le] at a c ⊢
  constructor <;> linarith [a.1, a.2, c.1, c.2]

theorem batch :
    |w.k * (w.ray.map fun i => w.marg {i}).sum - w.cost (w.k • w.ray)| ≤
      w.k / (P.s.T : ℝ)^2 := by
  exact P.s.batch_kit (by exact_mod_cast w.lo) w.telescope (w.additive w.size)

end Window
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
end
