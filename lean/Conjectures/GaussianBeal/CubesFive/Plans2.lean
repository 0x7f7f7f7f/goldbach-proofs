import Conjectures.GaussianBeal.CubesFive.Energies
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Columns

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Refute0a4b01de0dd7c530b244b99b.Plans for the square profile.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : CadencePN} {u v y z : ℝ} {D : Band}

def multiplicityQB (_k : Cover) (x : ℝ) : ℕ :=
  if x < 1 then 0 else if x < 39/35 then 1 else if x < 75/35 then 2 else if x < 3 then 1 else 0

def LooksQB (p : Nat.Primes) (k : Cover) (a : CadencePN) (r : ℝ) :=
  ∀ n, multiplicityQB k ((p.val:ℝ)^n*r) = a.list n

structure PlanQB (C : Fontaine p) (s : ℂ_[p]) (k : Cover) (w u v g : ℝ) where
  cuts : Finset ℝ
  meter : ℝ → ℝ
  value : g ≤ meter v - meter u
  offer (D : Band) : u ≤ D.lo → D.hi ≤ v → clear cuts D →
    ∃ (a : CadencePN) (b : ℝ → ℝ), LooksQB p k a D.lo ∧ Segment (a.test C s) w D.lo D.hi b ∧
      cash D b = meter D.hi - meter D.lo

def PlanQB.restrict (h : PlanQB C s k w u v g) (he : x ≤ g) : PlanQB C s k w u v x :=
  { h with value := he.trans h.value }

def PlanQB.single (ha : 0 < u) (hs : ∀ r, u ≤ r → r < v → LooksQB p k a r)
    {b : ℝ → ℝ} (hb : Segment (a.test C s) w u v b) :
    PlanQB C s k w u v (amount u v b) where
  cuts := ∅
  meter r := amount u r b
  value := by simp [amount]
  offer D hd he _ := by
    refine ⟨a,b,hs _ hd (D.lt.trans_le he),⟨hb.1,?_⟩,?_⟩
    · intro r hr
      exact hb.2 _ ⟨(log_le_log ha hd).trans hr.1,
        hr.2.trans (log_le_log (D.pos.trans D.lt) he)⟩
    unfold cash amount
    rw [eq_sub_iff_add_eq',intervalIntegral.integral_add_adjacent_intervals
      (hb.1.intervalIntegrable ..) (hb.1.intervalIntegrable ..)]

end OrderTriple.Column
end

/-
Joining two adjacent plans and evaluating the constant and empty cases.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : CadencePN} {u v y z : ℝ} {D : Band}

def PlanQB.join (h : PlanQB C s k w u v g) (h' : PlanQB C s k w v y z)
    (hv : u ≤ v) (hy : v ≤ y) : PlanQB C s k w u y (g+z) where
  cuts := insert v (h.cuts ∪ h'.cuts)
  meter r := h.meter (min r v) + h'.meter (max r v)
  value := by
    rw [min_eq_right hy,max_eq_left hy,min_eq_left hv,max_eq_right hv]
    linarith only [h.value,h'.value]
  offer D h₁ h₂ hd := by
    rcases le_or_gt v D.lo with he|he
    · obtain ⟨a,b,hs,hb,hr⟩ := h'.offer D he h₂
        (fun t ht => hd t (by simp [ht]))
      have hu := he.trans D.lt.le
      refine ⟨a,b,hs,hb,?_⟩
      rw [hr,min_eq_right hu,min_eq_right he,max_eq_left he,max_eq_left hu]; ring
    have hu := hd v (by simp) he
    obtain ⟨a,b,hs,hb,hr⟩ := h.offer D h₁ hu
      (fun t ht => hd t (by simp [ht]))
    refine ⟨a,b,hs,hb,?_⟩
    rw [hr,min_eq_left hu,min_eq_left he.le,max_eq_right hu,max_eq_right he.le]; ring

def PlanQB.skip (hs : ∀ r, u ≤ r → r < v → LooksQB p k .blank r) :
    PlanQB C s k w u v 0 where
  cuts := ∅
  meter _ := 0
  value := by simp
  offer D h₁ h₂ _ := by
    refine ⟨.blank,fun _ => 0,hs _ h₁ (D.lt.trans_le h₂),⟨continuous_const,?_⟩,?_⟩
    · intro r _
      rw [zero_mul]
      intro F l _ ι _ m q ht R _ _
      cases ht
      simpa using (Plays.start (F:=F) (s:=s) (R:=R) (m:=m))
    simp [cash,amount]

end OrderTriple.Column
end

/-
Only three evaluations are needed to classify each orbit for both profiles.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : CadencePN} {u v y z : ℝ} {D : Band}

lemma blank_atQB (k : Cover) (hy : 3 ≤ y) : multiplicityQB k y = 0 := by
  cases k <;> simp only [multiplicityQB] <;> split_ifs <;> linarith

lemma readingsQB (h : 1 ≤ y)
    (h₀ : multiplicityQB k y = a.list 0)
    (h₁ : multiplicityQB k (p.val*y) = a.list 1)
    (h₂ : multiplicityQB k ((p.val:ℝ)^2*y) = a.list 2) : LooksQB p k a y := by
  intro n
  rcases n with _|(_|(_|n))
  · simpa using h₀
  · simpa using h₁
  · exact h₂
  rw [a.after (by omega)]
  apply blank_atQB
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  calc
    (3:ℝ) ≤ 2^3*1 := by norm_num
    _ ≤ (p.val:ℝ)^((n+1+1)+1)*y := by
      have h₃ : (2:ℝ)^3 ≤ (p.val:ℝ)^((n+1+1)+1) :=
        (pow_le_pow_left₀ (by norm_num) hp 3).trans (pow_le_pow_right₀ (prime_gt p).le (by omega))
      exact mul_le_mul h₃ h zero_le_one (by positivity)
lemma idleQB (p : Nat.Primes) (hy : 3 ≤ y) : LooksQB p k .blank y := by
  intro n
  exact blank_atQB _ (hy.trans (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (prime_gt p).le)))

lemma LooksQB.correct (h : LooksQB p k a (Atlas.factor p l*y)) (hs : 0 < y) (hh : Atlas.factor p l*y < p.val)
    (n : ℕ) : multiplicityQB k (Atlas.factor p n*y) = a.pattern l n := by
  rcases lt_or_ge n l with hl|hl
  · rw [a.before_start hl]
    have hp : (p.val:ℝ) > 0 := lt_trans zero_lt_one (prime_gt p)
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (prime_gt p).le
      (show n+1 ≤ l from hl)) hs.le
    have hd : Atlas.factor p n*y < 1 := by
      rw [Atlas.factor] at hh ⊢
      rw [pow_succ] at hb
      apply lt_of_mul_lt_mul_left _ hp.le
      linarith
    cases k <;> simp [multiplicityQB,hd]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [CadencePN.after_start,← h]
  congr 1
  rw [Atlas.factor,Atlas.factor,pow_add]; ring

end OrderTriple.Column
end

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : CadencePN} {u v y z : ℝ} {D : Band} {f h j : ℝ → ℝ}

lemma lookQB20 (hp : p.val = 2) (y : ℝ) (hl : 1 ≤ y) (hh : y < (15/14)) :
    LooksQB p k .rise y := by
  apply readingsQB (by linarith) <;> simp only [multiplicityQB,CadencePN.list] <;>
    norm_num [hp] <;> grind

lemma lookQB21 (hp : p.val = 2) (y : ℝ) (hl : (15/14) ≤ y) (hh : y < (39/35)) :
    LooksQB p k .twin y := by
  apply readingsQB (by linarith) <;> simp only [multiplicityQB,CadencePN.list] <;>
    norm_num [hp] <;> grind

lemma lookQB22 (hp : p.val = 2) (y : ℝ) (hl : (39/35) ≤ y) (hh : y < (3/2)) :
    LooksQB p k .three y := by
  apply readingsQB (by linarith) <;> simp only [multiplicityQB,CadencePN.list] <;>
    norm_num [hp] <;> grind

lemma lookQB23 (hp : p.val = 2) (y : ℝ) (hl : (3/2) ≤ y) (hh : y < 2) :
    LooksQB p k .two y := by
  apply readingsQB (by linarith) <;> simp only [multiplicityQB,CadencePN.list] <;>
    norm_num [hp] <;> grind

def coverPlanQB2 (hp : p.val = 2) {f r u v : ℝ → ℝ}
    (hf : Segment (CadencePN.rise.test C s) w 1 (15/14) f)
    (hr : Segment (CadencePN.twin.test C s) w (15/14) (39/35) r)
    (hu : Segment (CadencePN.three.test C s) w (39/35) (3/2) u)
    (hv : Segment (CadencePN.two.test C s) w (3/2) 2 v)
    (hg : g ≤ amount 1 (15/14) f + amount (15/14) (39/35) r + amount (39/35) (3/2) u + amount (3/2) 2 v) : PlanQB C s k w 1 p.val g := by
  rw [hp,Nat.cast_ofNat]
  exact ((((PlanQB.single zero_lt_one (lookQB20 hp) hf).join
    (PlanQB.single (by norm_num) (lookQB21 hp) hr) (by norm_num) (by norm_num)).join
    (PlanQB.single (by norm_num) (lookQB22 hp) hu) (by norm_num) (by norm_num)).join
    (PlanQB.single (by norm_num) (lookQB23 hp) hv) (by norm_num) (by norm_num)).restrict hg

lemma lookQB50 (hp : 3 ≤ p.val) (y : ℝ) (hl : 1 ≤ y) (hh : y < (39/35)) :
    LooksQB p k .one y := by
  have hp' : (3:ℝ) ≤ p.val := by exact_mod_cast hp
  have hy : 1 ≤ y := by linarith
  refine readingsQB hy ?_ ((blank_atQB _ ?_).trans rfl) ((blank_atQB _ ?_).trans rfl)
  · simp only [multiplicityQB,CadencePN.list]; norm_num; grind
  · simpa using mul_le_mul hp' hy zero_le_one (by positivity)
  · have hs : (3:ℝ) ≤ (p.val:ℝ)^2 := by nlinarith
    simpa using mul_le_mul hs hy zero_le_one (by positivity)

lemma lookQB51 (hp : 3 ≤ p.val) (y : ℝ) (hl : (39/35) ≤ y) (hh : y < (75/35)) :
    LooksQB p k .two y := by
  have hp' : (3:ℝ) ≤ p.val := by exact_mod_cast hp
  have hy : 1 ≤ y := by linarith
  refine readingsQB hy ?_ ((blank_atQB _ ?_).trans rfl) ((blank_atQB _ ?_).trans rfl)
  · simp only [multiplicityQB,CadencePN.list]; norm_num; grind
  · simpa using mul_le_mul hp' hy zero_le_one (by positivity)
  · have hs : (3:ℝ) ≤ (p.val:ℝ)^2 := by nlinarith
    simpa using mul_le_mul hs hy zero_le_one (by positivity)

lemma lookQB52 (hp : 3 ≤ p.val) (y : ℝ) (hl : (75/35) ≤ y) (hh : y < 3) :
    LooksQB p k .one y := by
  have hp' : (3:ℝ) ≤ p.val := by exact_mod_cast hp
  have hy : 1 ≤ y := by linarith
  refine readingsQB hy ?_ ((blank_atQB _ ?_).trans rfl) ((blank_atQB _ ?_).trans rfl)
  · simp only [multiplicityQB,CadencePN.list]; norm_num; grind
  · simpa using mul_le_mul hp' hy zero_le_one (by positivity)
  · have hs : (3:ℝ) ≤ (p.val:ℝ)^2 := by nlinarith
    simpa using mul_le_mul hs hy zero_le_one (by positivity)

def coverPlanQB5 (hp : 3 ≤ p.val) {f r u : ℝ → ℝ}
    (hf : Segment (CadencePN.one.test C s) w 1 (39/35) f)
    (hr : Segment (CadencePN.two.test C s) w (39/35) (75/35) r)
    (hu : Segment (CadencePN.one.test C s) w (75/35) 3 u)
    (hg : g ≤ amount 1 (39/35) f + amount (39/35) (75/35) r + amount (75/35) 3 u) :
    PlanQB C s k w 1 p.val g := by
  have hp' : (3:ℝ) ≤ p.val := by exact_mod_cast hp
  exact ((((PlanQB.single zero_lt_one (lookQB50 hp) hf).join
    (PlanQB.single (by norm_num) (lookQB51 hp) hr) (by norm_num) (by norm_num)).join
    (PlanQB.single (by norm_num) (lookQB52 hp) hu) (by norm_num) (by norm_num)).join
    (PlanQB.skip (fun _ hy _ => idleQB p hy)) (by norm_num) hp').restrict (by simpa using hg)

end OrderTriple.Column
end

/-
The total separate payment by partitioning and adding the integrals.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : CadencePN} {u v y z : ℝ} {D : Band} {f h j : ℝ → ℝ}

def stackQB2 (hp : p.val = 2) (hf : Segment (One C s) w 1 (39/35) f)
    (hh : Segment (Two C s) w (39/35) (75/35) h) (hj : Segment (One C s) w (75/35) 3 j)
    (hg : g ≤ amount 1 (39/35) f + amount (39/35) (75/35) h + amount (75/35) 3 j) : PlanQB C s k w 1 p.val g := by
  refine coverPlanQB2 hp
    (foldPN_rise (hf.inside (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      hh (by norm_num) (by norm_num) (by norm_num) (by norm_num [hp]) (by norm_num [hp]))
    (foldPN_twin (hf.inside (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      hj (by norm_num) (by norm_num) (by norm_num) (by norm_num [hp]) (by norm_num [hp]))
    (foldPN_three (hh.inside (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      hj (by norm_num) (by norm_num) (by norm_num) (by norm_num [hp]) (by norm_num [hp]))
    (two_segPN (hh.inside (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
    (hg.trans_eq ?_)
  have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [amount_add hf.1 (moved_cont _ hh.1),
    amount_add hf.1 (moved_cont _ hj.1),
    amount_add hh.1 (moved_cont _ hj.1)]
  rw [amount_move hp' (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < (15/14))]
  rw [amount_move hp' (by norm_num : (0:ℝ) < (15/14)) (by norm_num : (0:ℝ) < (39/35))]
  rw [amount_move hp' (by norm_num : (0:ℝ) < (39/35)) (by norm_num : (0:ℝ) < (3/2))]
  norm_num [hp]
  linear_combination -amount_sum (u:=1) (y:=(15/14)) (v:=(39/35)) hf.1 -
    amount_sum (u:=(39/35)) (y:=(3/2)) (v:=(15/7)) hh.1 -
    amount_sum (u:=(3/2)) (y:=2) (v:=(15/7)) hh.1 -
    amount_sum (u:=(15/7)) (y:=(78/35)) (v:=3) hj.1

def stackQB5 (hp : 3 ≤ p.val) (hf : Segment (One C s) w 1 (39/35) f)
    (hh : Segment (Two C s) w (39/35) (75/35) h) (hj : Segment (One C s) w (75/35) 3 j)
    (hg : g ≤ amount 1 (39/35) f + amount (39/35) (75/35) h + amount (75/35) 3 j) : PlanQB C s k w 1 p.val g := by
  exact coverPlanQB5 hp (one_segPN hf) (two_segPN hh) (one_segPN hj) hg

theorem stackQB (hf : Segment (One C s) w 1 (39/35) f)
    (hh : Segment (Two C s) w (39/35) (75/35) h) (hj : Segment (One C s) w (75/35) 3 j)
    (hg : g ≤ amount 1 (39/35) f + amount (39/35) (75/35) h + amount (75/35) 3 j) : Nonempty (PlanQB C s k w 1 p.val g) := by
  by_cases hp : p.val = 2
  · exact ⟨stackQB2 hp hf hh hj hg⟩
  have := p.prop.two_le
  exact ⟨stackQB5 (by omega) hf hh hj hg⟩

end OrderTriple.Column
end

/-
A payment includes a realizable plan and a two-sided upper bound.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Energy
def BQB (_k : Cover) := log (39/35) + 2*(log (75/35)-log (39/35)) + (log 3-log (75/35))

def scalarQB (k : Cover) (p : Nat.Primes) := overlapQB k p.val + overlapQB k (p.val^2 : ℕ)

lemma scalar_nonnegQB (k : Cover) (p : Nat.Primes) : 0 ≤ scalarQB k p := by
  have h (a b : Cell) (q : ℝ) (ha : 0 ≤ a.order) (hb : 0 ≤ b.order) :
      0 ≤ intersection a b q :=
    mul_nonneg (mul_nonneg ha hb) (le_max_left ..)
  unfold scalarQB overlapQB; repeat' first | apply add_nonneg | apply h
  all_goals norm_num [LQB,MQB,HQB]

variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]} {g w c : ℝ} {k : Cover}

structure PayQB (F : Fontaine p) (s : ℂ_[p]) (k : Cover) (w g : ℝ) : Prop where
  plan : Nonempty (PlanQB F s k w 1 p.val g)
  upper : ∀ c, VExact p s c → 0 ≤ c → 0 ≤ w →
    g ≤ scalarQB k p+BQB k/2*w ∧ g ≤ scalarQB k p+RQB k*c-BQB k/2*w

lemma envelopeQB (hs : VExact p s c) (hc : 0 ≤ c) (hw : 0 ≤ w) (h : PayQB F s k w g) :
    g ≤ scalarQB k p+BQB k/2*w ∧ g ≤ scalarQB k p+RQB k*c-BQB k/2*w :=
  h.upper c hs hc hw

lemma PayQB.iso {f h j : ℝ → ℝ} (hf : Segment (One F s) w 1 (39/35) f)
    (hh : Segment (Two F s) w (39/35) (75/35) h) (hj : Segment (One F s) w (75/35) 3 j)
    (hg : g ≤ amount 1 (39/35) f + amount (39/35) (75/35) h + amount (75/35) 3 j) :
    PayQB F s k w g := by
  refine ⟨stackQB hf hh hj hg,fun c hs _ hw => ?_⟩
  have ha := scalar_nonnegQB k p
  obtain ⟨h₁,h₂⟩ := caps_one hs (by norm_num) (by norm_num) hw hf
  obtain ⟨h₃,h₄⟩ := caps_two hs (by norm_num) (by norm_num) hw hh
  obtain ⟨h₅,h₆⟩ := caps_one hs (by norm_num) (by norm_num) hw hj
  rw [BQB,R_valQB]
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆ hg ⊢
  constructor <;> linarith

end OrderTriple.Column
end

/-
Rescaling weights and gross payments.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}

open Energy
variable {k : Cover} {c : ℝ}

def scalarQS (k : Cover) (p : Nat.Primes) := overlapQS k p.val + overlapQS k (p.val^2 : ℕ)

lemma scalar_valQS (k : Cover) (p : Nat.Primes) : scalarQS k p = scalarQB k p / 35 := by
  rcases prime_cases p with hp|hp|hp
  · norm_num [scalarQS,scalarQB,hp,overlapQS,overlapQB,intersection,LQB,MQB,HQB,LQS,MQS,HQS]
  · norm_num [scalarQS,scalarQB,hp,overlapQS,overlapQB,intersection,LQB,MQB,HQB,LQS,MQS,HQS]
  have h : 5 ≤ p.val := by omega
  have h' : 5 ≤ p.val ^ 2 := h.trans (Nat.le_self_pow (by decide) p.val)
  rw [scalarQS,scalarQB,largeQS _ (by exact_mod_cast h),largeQS _ (by exact_mod_cast h'),
    largeQB _ (by exact_mod_cast h),largeQB _ (by exact_mod_cast h'),zero_add,zero_div]

def PayQS (F : Fontaine p) (s : ℂ_[p]) (k : Cover) (w g : ℝ) := PayQB F s k (35*w) (35*g)

lemma envelopeQS (hs : VExact p s c) (hc : 0 ≤ c) (hw : 0 ≤ w) (h : PayQS C s k w g) :
    g ≤ scalarQS k p+BQB k/2*w ∧ g ≤ scalarQS k p+RQS k*c-BQB k/2*w := by
  obtain ⟨h₁,h₂⟩ := envelopeQB hs hc (by positivity : 0 ≤ 35*w) h
  rw [scalar_valQS,R_valQS]
  rw [R_valQB] at h₂
  constructor <;> linarith

end OrderTriple.Column
end
