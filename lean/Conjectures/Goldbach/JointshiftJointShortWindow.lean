import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet
import Conjectures.Goldbach.RoughFifthJointExceptions

open Finset Filter
open scoped Classical

private lemma js_count (n H q a : ℕ) (hq : 0 < q) (ha : a < q)
    (P : ℕ → Prop) (E : Finset ℕ)
    (cover : ∀ h ∈ Icc 1 H, ¬ P (n+2*h) → n+2*h ∈ E)
    (small : 2*q*(E.card+2) ≤ H) :
    H ≤ 2*q*((Icc 1 H).filter fun h => h % q = a ∧ P (n+2*h)).card := by
  let S := (Icc 1 H).filter fun h => h % q = a
  let J := (Icc 1 H).filter fun h => h % q = a ∧ P (n+2*h)
  have hc : (Ico 1 (H/q)).card ≤ S.card := by
    refine card_le_card_of_injOn (fun i => a+q*i) ?_ ?_
    · intro i hi
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      have hm := (Nat.mul_le_mul_left q hu).trans (Nat.mul_div_le H q)
      rw [Nat.mul_succ] at hm
      have hp := Nat.mul_pos hq hl
      have hlo : 1 ≤ a+q*i := Nat.le_trans hp (Nat.le_add_left _ _)
      have hhi : a+q*i ≤ H := by
        rw [add_comm]
        exact (add_le_add (le_refl (q*i)) ha.le).trans hm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,hhi⟩,by simp [Nat.mod_eq_of_lt ha]⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)
  rw [Nat.card_Ico] at hc
  have hd : (S \ J).card ≤ E.card := by
    refine card_le_card_of_injOn (fun h => n+2*h) ?_ ?_
    · intro h hh
      obtain ⟨hs,hj⟩ := mem_sdiff.mp hh
      obtain ⟨hi,hr⟩ := mem_filter.mp hs
      exact cover h hi (fun hp => hj (mem_filter.mpr ⟨hi,hr,hp⟩))
    · intro i _ j _ he
      change n+2*i = n+2*j at he
      omega
  have hsub : S ⊆ (S \ J) ∪ J := by
    intro h hh
    by_cases hj : h ∈ J
    · exact mem_union_right _ hj
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hh,hj⟩)
  have hs := (card_le_card hsub).trans (card_union_le _ _)
  have hmul := Nat.mul_le_mul_left q (show H/q ≤ J.card + E.card + 1 by omega)
  have hr := Nat.mod_lt H hq
  have he := Nat.mod_add_div H q
  change H ≤ 2*q*J.card
  linarith only [hmul,hr,he,small]

private lemma js_size (C : ℝ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ q e : ℕ, (q:ℝ)^30 ≤ n →
      (e:ℝ) ≤ C * ((3*n:ℕ):ℝ)^(7/20:ℝ) →
      2*q*(e+2) ≤ ⌊(n:ℝ)^(2/5:ℝ)⌋₊ := by
  let D := C * (3:ℝ)^(7/20:ℝ) + 2
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/60:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/60)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (2*D), eventually_ge_atTop 1] with n hD hn q e hq he
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := zero_lt_one.trans_le hn1
  have hqr : (q:ℝ) ≤ (n:ℝ)^(1/30:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hq (by norm_num : (0:ℝ) ≤ 1/30)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q : (0:ℝ) ≤ q)] at h
    norm_num at h
    exact h
  push_cast at he
  rw [Real.mul_rpow (by norm_num) hn0.le] at he
  have he' : (e:ℝ)+2 ≤ D * (n:ℝ)^(7/20:ℝ) := by
    unfold D
    linarith only [he,Real.one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 7/20)]
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ 2 * (n:ℝ)^(1/30:ℝ) * (D * (n:ℝ)^(7/20:ℝ)) := by gcongr
    _ = 2*D * ((n:ℝ)^(1/30:ℝ) * (n:ℝ)^(7/20:ℝ)) := by ring
    _ ≤ (n:ℝ)^(1/60:ℝ) * ((n:ℝ)^(1/30:ℝ) * (n:ℝ)^(7/20:ℝ)) :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    _ = _ := by rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num

private def js_thin (P : ℕ → Prop) (t : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    (((Icc 4 X).filter (fun m => Even m ∧ ¬ P m)).card:ℝ) ≤ C * (X:ℝ)^t

private lemma js_join {P Q : ℕ → Prop} (R : ℕ → Prop)
    (hp : js_thin P (1/3+1/60)) (hq : js_thin Q (7/20))
    (imp : ∀ m, P m → Q m → R m) :
    ∃ M : ℕ, 4 ≤ M ∧ ∀ n ≥ M, Even n → ∀ q : ℕ, 0 < q → (q:ℝ)^30 ≤ n → ∀ a < q,
      let H := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
      H ≤ 2*q*((Icc 1 H).filter fun h => h % q = a ∧ R (n+2*h)).card := by
  rw [show (1/3+1/60:ℝ) = 7/20 by norm_num] at hp
  obtain ⟨C,hC,hp⟩ := hp
  obtain ⟨K,hK,hq⟩ := hq
  obtain ⟨M,hM⟩ := eventually_atTop.mp (js_size (C+K) (by positivity))
  refine ⟨max 4 M,le_max_left _ _,?_⟩
  intro n hn hen q hq0 hqn a ha H
  let E (T : ℕ → Prop) := (Icc 4 (3*n)).filter fun m => Even m ∧ ¬ T m
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hH : H ≤ n := by
    have h := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (2/5:ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    exact Nat.cast_le.mp ((Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^(2/5:ℝ))).trans h)
  refine js_count n H q a hq0 ha R (E P ∪ E Q) ?_ ?_
  · intro h hh hb
    have hu := (mem_Icc.mp hh).2
    have hi : n+2*h ∈ Icc 4 (3*n) := mem_Icc.mpr ⟨by omega,by omega⟩
    have hev : Even (n+2*h) := hen.add ⟨h,by ring⟩
    by_cases hP : P (n+2*h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hev,fun hQ => hb (imp _ hP hQ)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hev,hP⟩)
  · apply hM n (by omega) q _ hqn
    have hu : ((E P ∪ E Q).card:ℝ) ≤ (E P).card + ((E Q).card:ℝ) := by
      exact_mod_cast card_union_le (E P) (E Q)
    rw [add_mul]
    exact hu.trans (add_le_add (hp (3*n) (by omega)) (hq (3*n) (by omega)))

private noncomputable def jsY (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2

private noncomputable def jsB (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime

private noncomputable def jsF (B : Finset ℕ) (A : Finset ℕ) :=
  ∑ a ∈ A, ∑ c ∈ A.erase a, (((B ×ˢ B).filter fun uv => uv.1+a = uv.2+c).card:ℝ)

private def jsP (n : ℕ) : Prop :=
  let R := (Ico 2 n).filter fun x => ∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)
  let B := R.filter fun x => ¬ x.Prime ∧ (n-x).Prime
  ∃ A : Finset ℕ, (∀ a ∈ A, 100*a ≤ n) ∧ 10*(n:ℝ) ≤ (A.card:ℝ)*jsY n ∧
    (n:ℝ)*jsF B A ≤ (6352452/1000000)*((A.card:ℝ)*jsY n)^2

private def jsC (n : ℕ) := (Finset.range n).filter fun x => x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ (n-x).Prime

private def jsQ (n : ℕ) : Prop :=
  let C := (Finset.range n).filter fun x => x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ 1 < n-x ∧ n < (n-x).minFac^5
  let S := (C.card:ℝ)
  let U := jsY n / 3
  0 < S ∧ S ≤ (311/100)*U ∧ (999/1000)*U ≤ ((C.filter fun x => (n-x).Prime).card:ℝ) ∧
    (∑ x ∈ C, (ArithmeticFunction.liouville (n-x):ℝ)) ≤ (2/5-1/25)*S

private lemma js_p_bound : js_thin jsP (1/3+1/60) := by
  exact Conjectures.Goldbach.RoughShiftExceptionalSet (1/60) (by norm_num)

private lemma js_q_bound : js_thin jsQ (7/20) := by
  obtain ⟨K,hK,h⟩ := Conjectures.Goldbach.RoughFifthJointExceptions (7/20) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro X hX
  refine le_trans ?_ (h X hX)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro m hm
  obtain ⟨hi,he,hbad⟩ := mem_filter.mp hm
  refine mem_filter.mpr ⟨hi,he,?_⟩
  intro hg
  apply hbad
  exact ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2⟩

private def jsR (n : ℕ) : Prop :=
  (∃ A : Finset ℕ, ((∀ a ∈ A, 100*a ≤ n) ∧ 10*(n:ℝ) ≤ (A.card:ℝ)*jsY n) ∧
    (n:ℝ)*jsF (jsB n) A ≤ (6352452/1000000)*((A.card:ℝ)*jsY n)^2) ∧
  999/3000 * jsY n ≤ ((jsC n).card:ℝ)

private lemma js_imp (m : ℕ) (hp : jsP m) (hq : jsQ m) : jsR m := by
  constructor
  · obtain ⟨A,ha,hb,hc⟩ := hp
    refine ⟨A,⟨ha,hb⟩,?_⟩
    have he : jsB m = ((Ico 2 m).filter fun x => ∀ p : ℕ, p ∈ x.primeFactors →
        (m:ℝ)^(50/309:ℝ) ≤ (p:ℝ)).filter (fun x => ¬ x.Prime ∧ (m-x).Prime) := by
      ext x
      simp only [jsB,mem_filter,and_assoc]
    rw [he]
    exact hc
  · have hl := hq.2.2.1
    have he : 999/3000 * jsY m = 999/1000 * (jsY m / 3) := by ring
    rw [he]
    refine hl.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro x hx
    obtain ⟨hc,hprime⟩ := mem_filter.mp hx
    obtain ⟨hr,hx1,hx2,hx3,_⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hr,hx1,hx2,hx3,hprime⟩

theorem Conjectures.Goldbach.JointshiftJointShortWindow : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  let F (n : ℕ) (A : Finset ℕ) := ∑ a ∈ A, ∑ c ∈ A.erase a,
    ((((B n) ×ˢ (B n)).filter fun uv => uv.1+a = uv.2+c).card:ℝ)
  let ok (n : ℕ) (A : Finset ℕ) := (∀ a ∈ A, 100*a ≤ n) ∧ 10*(n:ℝ) ≤ (A.card:ℝ)*Y n
  let cheap (n : ℕ) (t : ℝ) := ∃ A : Finset ℕ, ok n A ∧ (n:ℝ)*F n A ≤ t*((A.card:ℝ)*Y n)^2
  let H (n : ℕ) := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
  let W (n : ℕ) := Finset.Icc 1 (H n)
  let central (n : ℕ) := (Finset.range n).filter fun x => x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ (n-x).Prime
  let good (n : ℕ) := cheap n (6352452/1000000) ∧ 999/3000 * Y n ≤ ((central n).card:ℝ)
  exact Ev fun n => ∀ q : ℕ, 0 < q → (q:ℝ)^30 ≤ n → ∀ a < q,
    let J := (W n).filter fun h => h % q = a ∧ good (n+2*h)
    H n ≤ 2*q*J.card) := by
  classical
  obtain ⟨M,hM,h⟩ := js_join jsR js_p_bound js_q_bound js_imp
  refine ⟨M,hM,?_⟩
  intro n hn he q hq hqn a ha J
  refine (h n hn he q hq hqn a ha).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  obtain ⟨hw,hr,hp,hc⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hw,hr,?_,hc⟩
  obtain ⟨A,ho,hf⟩ := hp
  exact ⟨A,ho,hf⟩
