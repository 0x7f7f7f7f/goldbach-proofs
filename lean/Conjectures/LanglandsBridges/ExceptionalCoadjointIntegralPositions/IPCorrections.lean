import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPSystem
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPCoordinates

/-! A single root operation can raise one specified valuation from one to two.
The argument keeps the zero coordinates outside a prescribed subsystem. -/

noncomputable section
open scoped Classical
namespace IP.Moves
open PowerSeries

variable {k : Type} [Field k] {n : ℕ} {I S : Finset N} {q : N}
  {A : Rows k} {s a t : D}

theorem e_pos {i : N} (hi : i ∈ rootsys n) : pos n (e i) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    simp [e,hne]
  · intro j
    simp [e]
    split <;> omega
  · rw [norm_eq, show EIC.D (e i) (e i) = 1 from EIC.rt_e i, mul_one]

theorem init_pos (hp : pos n s) : (init n s : R k) = 0 := by
  have he : ¬ ∃ i ∈ rootsys n, s = -e i := by
    rintro ⟨i,_,rfl⟩
    have h := hp.2.1 i
    simp [e] at h
  simp [init,he]

theorem X_pos (h : Start n I A) (hp : pos n s) : X ∣ A.1 s := by
  simpa only [init_pos hp, sub_zero] using h.red s (.inl hp)

theorem one_order (h : Start n I A) (ha : pos n a) (s : D)
    {z : R k} (hz : X ∣ z) :
    X ^ 2 ∣ (act n A (a,z)).1 s - (A.1 s + z * init n (s-a)) := by
  have hshift : X ^ 2 ∣
      (if pos n (s-a) ∨ pos n (a-s) then z * A.1 (s-a) else 0) - z * init n (s-a) := by
    by_cases he : pos n (s-a) ∨ pos n (a-s)
    · have he' : pos n (s-a) ∨ pos n (-(s-a)) := by simpa only [neg_sub] using he
      rw [ite_eq_left he, ← mul_sub, sq]
      exact mul_dvd_mul hz (h.red _ he')
    · have hn : ¬ ∃ i ∈ rootsys n, s-a = -e i := by
        rintro ⟨i,hi,heq⟩
        apply he
        right
        rw [← neg_sub, heq, neg_neg]
        exact e_pos hi
      simp [he,init,hn]
  have htor : X ∣ ∑ i, (a i : R k) * A.2 i := by
    apply Finset.dvd_sum
    intro i _
    by_cases hi : i ∈ rootsys n
    · exact dvd_mul_of_dvd_right (h.tor _ hi) _
    · simp [ha.1 i hi]
  have heq : X ^ 2 ∣
      (if s = a then z * (∑ i, (a i : R k) * A.2 i) + z ^ 2 * A.1 (-a) else 0) := by
    split
    · rw [sq,sq]
      exact dvd_add (mul_dvd_mul hz htor) (dvd_mul_of_dvd_left (mul_dvd_mul hz hz) _)
    · exact dvd_zero _
  unfold act
  dsimp only
  convert dvd_add hshift heq using 1
  abel

theorem outside (h : Start n I A) (hI : I ⊆ S) (ha : inside n S a)
    (hp : pos n s) (hs : ¬ inside n S s) (z : R k) :
    (act n A (a,z)).1 s = 0 := by
  obtain ⟨i,hi,hsi⟩ : ∃ i ∈ J n S, s i ≠ 0 := by
    by_contra! hn
    exact hs hn
  have hi' : i ∈ J n I := by
    have hh := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨hh.1,fun h => hh.2 (hI h)⟩
  have hA := h.out s hp fun hs' => hsi (hs' i hi')
  have hne : s ≠ a := by
    intro hh
    exact hsi (hh.symm ▸ ha i hi)
  have hpos : 0 < s i := lt_of_le_of_ne (hp.2.1 i) (Ne.symm hsi)
  have ha0 := ha i hi
  have hn : ¬ pos n (a-s) := by
    intro hh
    have ht := hh.2.1 i
    rw [Pi.sub_apply,ha0] at ht
    omega
  by_cases hsa : pos n (s-a)
  · have hA' := h.out _ hsa (by
      intro h'
      have hh := h' i hi'
      rw [Pi.sub_apply,ha0,sub_zero] at hh
      exact hsi hh)
    simp only [act,hA,hA',hsa,true_or,ite_true,hne,ite_false,mul_zero,zero_add]
  · simp [act,hA,hsa,hn,hne]

theorem subset_zero (hp : pos n s) (hs : inside n S s) (i : N) (hi : i ∉ S) : s i = 0 := by
  by_cases hx : i ∈ rootsys n
  · exact hs i (Finset.mem_sdiff.mpr ⟨hx,hi⟩)
  · exact hp.1 i hx

theorem grade_eq {d : V} (hp : pos n s) (hs : inside n S s)
    (hd : ∀ i ∈ S, d i = if i = q then 1 else 0) : grade d s = (s q).toNat := by
  calc
    _ = ∑ i, if i = q then (s i).toNat else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [hd i hi]
        split <;> simp
      · simp [subset_zero hp hs i hi]
    _ = _ := by simp

theorem single (h : Start n I A) (d : V) (q : N) (S : Finset N) (t a : D)
    (hI : I ⊆ S) (hd : ∀ i ∈ S, d i = if i = q then 1 else 0)
    (ht : pos n t) (ha : pos n a) (haS : inside n S a)
    (ht1 : ∃ i ∈ rootsys n, t-a = -e i)
    (hcap : ∀ s, pos n s → inside n S s → s q ≤ 2)
    (hpeak : ∀ s, pos n s → inside n I s → 2 ≤ s q → s = t)
    (hlift : ∀ i ∈ rootsys n, pos n (a-e i) → 2 ≤ (a-e i) q → a-e i = t) :
    feasible n A d := by
  let z := -A.1 t
  have hz : X ∣ z := dvd_neg.mpr (X_pos h ht)
  refine ⟨[(a,z)],?_,?_⟩
  · intro g hg
    rw [List.mem_singleton] at hg
    subst g
    exact ⟨ha,hz⟩
  intro s hp
  change X ^ grade d s ∣ (act n A (a,z)).1 s
  by_cases hs : inside n S s
  · rw [grade_eq hp hs hd]
    have h2 : (s q).toNat ≤ 2 := by have := hcap s hp hs; omega
    have hdiff := (pow_dvd_pow _ h2).trans (one_order h ha s hz)
    have hbase : X ^ (s q).toNat ∣ A.1 s + z * init n (s-a) := by
      by_cases hh : 2 ≤ s q
      · by_cases he : s = t
        · subst s
          simp [init,ht1,z]
        have ho := h.out s hp (fun hi => he (hpeak s hp hi hh))
        have hno : ¬ ∃ i ∈ rootsys n, s-a = -e i := by
          rintro ⟨i,hi,heq⟩
          have hs' : s = a-e i := by rw [sub_eq_iff_eq_add.mp heq]; abel
          subst s
          exact he (hlift i hi hp hh)
        simp [init,ho,hno]
      have hu : (s q).toNat ≤ 1 := by omega
      apply (pow_dvd_pow _ hu).trans
      rw [pow_one]
      exact dvd_add (X_pos h hp) (dvd_mul_of_dvd_left hz _)
    simpa only [sub_add_cancel] using dvd_add hdiff hbase
  · rw [outside h hI haS hp hs z]
    exact dvd_zero _

end IP.Moves
end

/-! Four single-root corrections. In rank six the support is restricted to
one of two rank-five subsystems, leaving the other end coordinate free. -/

namespace IP
namespace Moves

private def bound (I S : Finset N) (q : N) (t c : ℕ) : Prop :=
  ((∀ i, i ∉ S → vec c i = 0) → vec c q ≤ 2) ∧
  ((∀ i, i ∉ I → vec c i = 0) → 2 ≤ vec c q → ∀ i, vec c i = vec t i)

local instance (I S : Finset N) (q : N) (t c : ℕ) : Decidable (bound I S q t c) := by
  unfold bound
  infer_instance

private theorem bounds_rows (m : ℕ) (hm : m < 30) :
    ∀ c ∈ rootLayer m,
      bound J0 (insert 3 J0) 0 21101000 c ∧
      bound J0 (insert 5 J0) 0 21101000 c ∧
      bound F0 (rootsys 7) 5 21102210 c ∧
      bound L0 (rootsys 8) 3 42323210 c := by
  interval_cases m <;> decide +kernel

private theorem bounds {c : ℕ} (hc : c ∈ roots8) :
    bound J0 (insert 3 J0) 0 21101000 c ∧
    bound J0 (insert 5 J0) 0 21101000 c ∧
    bound F0 (rootsys 7) 5 21102210 c ∧
    bound L0 (rootsys 8) 3 42323210 c := by
  obtain ⟨m,hm,hc⟩ := mem_roots8.mp hc
  exact bounds_rows m hm c hc

private def stepCheck (n : ℕ) (I S : Finset N) (q : N) (t a : ℕ) : Prop :=
  (I ⊆ S) ∧ pos n (vec t) ∧ pos n (vec a) ∧ inside n S (vec a) ∧
  (∃ i ∈ rootsys n, ∀ j, (vec t - vec a) j = (-e i) j) ∧
  (∀ i ∈ rootsys n, pos n (vec a - e i) → 2 ≤ (vec a-e i) q → ∀ j, (vec a-e i) j = vec t j)

private theorem checked {k : Type} [Field k] {A : Rows k} {n : ℕ} {I : Finset N}
    (h : Start n I A) (d : V) (q : N) (S : Finset N) (t a : ℕ)
    (hd : ∀ i ∈ S, d i = if i = q then 1 else 0)
    (hs : stepCheck n I S q t a) (hb : ∀ c ∈ roots8, bound I S q t c) :
    feasible n A d := by
  obtain ⟨hI,ht,ha,haS,⟨i,hi,he⟩,hl⟩ := hs
  refine single h d q S (vec t) (vec a) hI hd ht ha haS ⟨i,hi,funext he⟩ ?_ ?_ ?_
  · intro r hp hr
    obtain ⟨c,hc,rfl⟩ := pos_cases hp
    exact (hb c hc).1 (subset_zero hp hr)
  · intro r hp hr hh
    obtain ⟨c,hc,rfl⟩ := pos_cases hp
    exact funext ((hb c hc).2 (subset_zero hp hr) hh)
  · exact fun j hj hp hh => funext (hl j hj hp hh)

theorem cast_values {d : V} {q : N} (h : cast d = e q) (i : N) :
    d i = if i = q then 1 else 0 := by
  have he := congrFun h i
  by_cases hi : i = q
  · subst i
    simp [cast,e] at he ⊢
    exact he
  · simp [cast,e,hi,Ne.symm hi] at he ⊢
    exact he

theorem grade_cast {d : V} {q : N} (h : cast d = e q) (s : D) :
    grade d s = (s q).toNat := by
  simp [grade,cast_values h,ite_mul]

end Moves
open Moves
variable {k : Type} [Field k] {A : Rows k}

theorem feasible_six (h : Start 6 J0 A) (d : V)
    (hd : d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 4 = 0 ∧ (d 3 = 0 ∨ d 5 = 0)) :
    feasible 6 A d := by
  obtain ⟨h0,h1,h2,h4,h3|h5⟩ := hd
  · refine checked h d 0 (insert 3 J0) 21101000 21111000 ?_
      (by unfold stepCheck pos inside supp; decide +kernel) (fun _ hc => (bounds hc).1)
    intro i hi
    fin_cases i <;> simp [J0,h0,h1,h2,h3,h4] at hi ⊢
  · refine checked h d 0 (insert 5 J0) 21101000 21101100 ?_
      (by unfold stepCheck pos inside supp; decide +kernel) (fun _ hc => (bounds hc).2.1)
    intro i hi
    fin_cases i <;> simp [J0,h0,h1,h2,h4,h5] at hi ⊢

theorem feasible_seven_five (h : Start 7 F0 A) (d : V) (hd : cast d = e 5) :
    feasible 7 A d :=
  checked h d 5 (rootsys 7) 21102210 21112210 (fun i _ => cast_values hd i)
    (by unfold stepCheck pos inside supp; decide +kernel) (fun _ hc => (bounds hc).2.2.1)

theorem feasible_eight (h : Start 8 L0 A) (d : V) (hd : cast d = e 3) :
    feasible 8 A d :=
  checked h d 3 (rootsys 8) 42323210 42323211 (fun i _ => cast_values hd i)
    (by unfold stepCheck pos inside supp; decide +kernel) (fun _ hc => (bounds hc).2.2.2)

end IP

/-! The four roots in the rank-seven correction and the possible contributions
to each row whose fourth indexed coordinate has value at least two. -/

noncomputable section
namespace IP.Correction
open PowerSeries

def a₁ := vec 21112210
def a₂ := vec 21212110
def a₃ := vec 31212100
def a₄ := vec 42313210

abbrev Bits := Bool × Bool × Bool
abbrev Profile := Bits × Bits × Bits × Bits × Bits

def bits (s : D) : Bits :=
  (decide (∃ i ∈ rootsys 7, ∀ j, s j = (-e i) j),
    decide (∀ j, s j = vec 21101000 j), decide (∀ j, s j = vec 21102210 j))

def profile (s : D) : Profile :=
  (bits s, bits (s-a₁), bits (s-a₂), bits (s-a₃), bits (s-a₄))

private def o : Bits := (false,false,false)
private def u : Bits := (true,false,false)
private def v : Bits := (false,true,false)
private def w : Bits := (false,false,true)

private def Pattern (p : Profile) : Prop :=
  p = (o,o,o,o,o) ∨ p = (w,u,o,o,o) ∨ p = (o,u,u,o,o) ∨ p = (o,o,u,u,o) ∨ p = (o,v,o,o,u)

local instance : DecidableEq Bits := inferInstanceAs (DecidableEq (Bool × Bool × Bool))
local instance : DecidableEq Profile := inferInstanceAs (DecidableEq (Bits × Bits × Bits × Bits × Bits))

local instance (p : Profile) : Decidable (Pattern p) := by unfold Pattern; infer_instance

private theorem pattern_rows (m : ℕ) (hm : m < 30) :
    ∀ t ∈ rootLayer m, vec t 7 = 0 → 2 ≤ vec t 4 → Pattern (profile (vec t)) := by
  interval_cases m <;> decide +kernel

private theorem pattern {s : D} (hp : pos 7 s) (hs : 2 ≤ s 4) : Pattern (profile s) := by
  obtain ⟨t,ht,rfl⟩ := pos_cases hp
  obtain ⟨m,hm,hmt⟩ := mem_roots8.mp ht
  exact pattern_rows m hm _ hmt (hp.1 7 (by decide)) hs

open scoped Classical
variable {k : Type} [Field k]

def raw (c b : R k) (s : D) : R k :=
  init 7 s + (if s = vec 21101000 then c else 0) + (if s = vec 21102210 then b else 0)

private def readBits (c b : R k) (p : Bits) : R k :=
  (if p.1 then 1 else 0) + (if p.2.1 then c else 0) + (if p.2.2 then b else 0)

private theorem read_bits (c b : R k) (s : D) : readBits c b (bits s) = raw c b s := by
  simp [readBits,bits,raw,init,funext_iff]

private def result (c b : R k) (p : Profile) :=
  readBits c b p.1 + b * readBits c b p.2.1 + b * readBits c b p.2.2.1 +
    b * readBits c b p.2.2.2.1 + b*c * readBits c b p.2.2.2.2

private theorem result_zero [CharP k 2] (c b : R k) {p : Profile} (hp : Pattern p) :
    result c b p = 0 := by
  have h2 : (2 : R k) = 0 := by
    have h := congrArg (algebraMap k (R k)) (CharP.cast_eq_zero k 2)
    rw [map_natCast,map_zero] at h
    exact h
  have dbl (z : R k) : z + z = 0 := by rw [← two_mul,h2,zero_mul]
  unfold Pattern at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> simp [result,readBits,o,u,v,w,dbl]

theorem result_dvd [CharP k 2] {c b : R k} (hc : X ∣ c) (hb : X ∣ b)
    {s : D} (hp : pos 7 s) :
    X ^ (s 4).toNat ∣ raw c b s + b * raw c b (s-a₁) + b * raw c b (s-a₂) +
      b * raw c b (s-a₃) + b*c * raw c b (s-a₄) := by
  by_cases hh : 2 ≤ s 4
  · have h0 := result_zero c b (pattern hp hh)
    simp only [result,profile,read_bits] at h0
    rw [h0]
    exact dvd_zero _
  have hx : X ∣ raw c b s := by
    rw [raw,Moves.init_pos hp,zero_add]
    exact dvd_add (iteInduction (fun _ => hc) (fun _ => dvd_zero _))
      (iteInduction (fun _ => hb) (fun _ => dvd_zero _))
  have h1 : (s 4).toNat ≤ 1 := by omega
  apply (pow_dvd_pow _ h1).trans
  rw [pow_one]
  exact dvd_add (dvd_add (dvd_add (dvd_add hx (dvd_mul_of_dvd_left hb _))
    (dvd_mul_of_dvd_left hb _)) (dvd_mul_of_dvd_left hb _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _)

end IP.Correction
end

/-! Exact corrections in rank seven. A high root operation leaves rows of
height at most seven unchanged. Every row used by a subsequent high root
operation has height at most seven. This makes the four changes additive. -/

noncomputable section
open scoped Classical
namespace IP
open PowerSeries
variable {k : Type} [Field k] {A : Rows k}
namespace Correction
open EIC (ht)

private theorem ht_sub (s r : D) : ht (s-r) = ht s - ht r := by
  simp [ht,Finset.sum_sub_distrib]

private theorem raw_low (c b : R k) (s : D) (hs : ht s < -1) : raw c b s = 0 := by
  have hn : ¬ ∃ i ∈ rootsys 7, s = -e i := by
    rintro ⟨i,_,rfl⟩
    simp [ht,e] at hs
  have hx : s ≠ vec 21101000 := by
    rintro rfl
    exact (by decide +kernel : ¬ ht (vec 21101000) < -1) hs
  have hy : s ≠ vec 21102210 := by
    rintro rfl
    exact (by decide +kernel : ¬ ht (vec 21102210) < -1) hs
  simp [raw,init,hn,hx,hy]

private theorem raw_off (c b : R k) (s : D) (hs : ¬ (pos 7 s ∨ pos 7 (-s))) :
    raw c b s = 0 := by
  have hn : ¬ ∃ i ∈ rootsys 7, s = -e i := by
    rintro ⟨i,hi,rfl⟩
    exact hs (.inr (by rw [neg_neg]; exact Moves.e_pos hi))
  have hx : s ≠ vec 21101000 := by
    rintro rfl
    exact hs (.inl (by unfold pos supp; decide +kernel))
  have hy : s ≠ vec 21102210 := by
    rintro rfl
    exact hs (.inl (by unfold pos supp; decide +kernel))
  simp [raw,init,hn,hx,hy]

private def Stable (c b : R k) (f : Rows k) : Prop :=
  (∀ i ∈ rootsys 7, f.2 i = 0) ∧
  ∀ s, pos 7 s ∨ pos 7 (-s) → ht s ≤ 7 → f.1 s = raw c b s

private def High (r : D) : Prop := pos 7 r ∧ 10 ≤ ht r

variable {c b : R k} {r : D}

private theorem neg_vanish (h : Stable c b A) (hr : High r) : A.1 (-r) = 0 := by
  have hh : ht (-r) < -1 := by rw [EIC.ht_neg]; have := hr.2; omega
  rw [h.2 _ (.inr (by rw [neg_neg]; exact hr.1)) (by omega),raw_low c b _ hh]

private theorem change_row (h : Stable c b A) (hr : High r) (z : R k)
    (s : D) (hs : ht s ≤ 17) :
    (act 7 A (r,z)).1 s = A.1 s + z * raw c b (s-r) := by
  have ht0 : (∑ i, (r i : R k) * A.2 i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ rootsys 7
    · rw [h.1 i hi,mul_zero]
    · simp [hr.1.1 i hi]
  have hs' : ht (s-r) ≤ 7 := by rw [ht_sub]; have := hr.2; omega
  by_cases he : pos 7 (s-r) ∨ pos 7 (r-s)
  · have he' : pos 7 (s-r) ∨ pos 7 (-(s-r)) := by simpa using he
    simp [act,ht0,neg_vanish h hr,he,h.2 _ he' hs']
  · have he' : ¬ (pos 7 (s-r) ∨ pos 7 (-(s-r))) := by simpa using he
    simp [act,ht0,neg_vanish h hr,he,raw_off c b _ he']

private theorem preserve (h : Stable c b A) (hr : High r) (z : R k) :
    Stable c b (act 7 A (r,z)) := by
  constructor
  · intro i hi
    simp [act,h.1 i hi,neg_vanish h hr]
  · intro s hs hh
    have hl : ht (s-r) < -1 := by rw [ht_sub]; have := hr.2; omega
    rw [change_row h hr z s (by omega),raw_low c b _ hl,h.2 _ hs hh,mul_zero,add_zero]

open Moves in
theorem correct [CharP k 2] (htor : ∀ i ∈ rootsys 7, A.2 i = 0)
    (hc : X ∣ c) (hb : X ∣ b)
    (he : ∀ s, pos 7 s ∨ pos 7 (-s) → A.1 s = raw c b s) (d : V) (hd : cast d = e 4) :
    feasible 7 A d := by
  have h₁ : High a₁ := by unfold High pos supp; decide +kernel
  have h₂ : High a₂ := by unfold High pos supp; decide +kernel
  have h₃ : High a₃ := by unfold High pos supp; decide +kernel
  have h₄ : High a₄ := by unfold High pos supp; decide +kernel
  refine ⟨[(a₁,b),(a₂,b),(a₃,b),(a₄,b*c)],?_,?_⟩
  · intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl
    · exact ⟨h₁.1,hb⟩
    · exact ⟨h₂.1,hb⟩
    · exact ⟨h₃.1,hb⟩
    · exact ⟨h₄.1,dvd_mul_of_dvd_left hb _⟩
  intro s hp
  have hs : ht s ≤ 17 := by
    have hlt : ht s < 18 := pos_ht_lt (by decide) (by decide) hp
    omega
  have f₀ : Stable c b A := ⟨htor,fun s hs _ => he s hs⟩
  have f₁ := preserve f₀ h₁ b
  have f₂ := preserve f₁ h₂ b
  have f₃ := preserve f₂ h₃ b
  simp only [List.foldl_cons,List.foldl_nil]
  rw [grade_cast hd, change_row f₃ h₄ _ s hs,change_row f₂ h₃ _ s hs,
    change_row f₁ h₂ _ s hs,change_row f₀ h₁ _ s hs,he s (.inl hp)]
  exact result_dvd hc hb hp

end Correction

theorem feasible_seven_four [CharP k 2] (h : slice 7 A) (d : V) (hd : cast d = e 4) :
    feasible 7 A d := by
  obtain ⟨ht,c,b,hc,hb,he⟩ := h
  exact Correction.correct ht hc hb he d hd

end IP
end
