import Mathlib

section
namespace RoughParity.Swap
open ArithmeticFunction

def trial : List ℕ → ℕ → ℕ
  | [], n => n
  | r :: rs, n => if n % r = 0 then r else trial rs n

def small : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]

lemma trial_lower {n : ℕ} (hn : 1 < n) (l : List ℕ)
    (h : ∀ r ∈ l, 2 ≤ r) : n.minFac ≤ trial l n ∧ trial l n ≤ n := by
  induction l with
  | nil => exact ⟨Nat.le_of_dvd (by omega : 0 < n) (Nat.minFac_dvd n),le_rfl⟩
  | cons a l ih =>
    obtain ⟨ha,h₁⟩ := List.forall_mem_cons.mp h
    rw [trial]
    split
    · rename_i h₀
      have hd := Nat.dvd_of_mod_eq_zero h₀
      exact ⟨Nat.minFac_le_of_dvd ha hd,Nat.le_of_dvd (by omega) hd⟩
    · exact ih h₁

lemma trial_upper {n : ℕ} {l : List ℕ} (hs : l.Pairwise (· ≤ ·))
    (h : n.minFac ∈ l) : trial l n ≤ n.minFac := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨ha,h₁⟩ := List.pairwise_cons.mp hs
    rw [trial]
    rcases List.mem_cons.mp h with rfl|h
    · rw [ite_eq_left (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))]
    · split
      · exact ha _ h
      · exact ih h₁ h

set_option maxHeartbeats 1400000 in
lemma trial_eq {n : ℕ} (hn : 1 < n) (hi : n ≤ 5401) : trial small n = n.minFac := by
  have h := trial_lower hn small (by decide +kernel)
  apply le_antisymm _ h.1
  by_cases hp : n.Prime
  · rw [hp.minFac_eq]
    exact h.2
  have he := Nat.minFac_sq_le_self (by omega) hp
  have hb : n.minFac < 74 := by nlinarith
  have hpr : ∀ r ∈ List.range 74, Nat.Prime r → r ∈ small := by decide +kernel
  exact trial_upper (by decide +kernel : small.Pairwise (· ≤ ·))
    (hpr _ (List.mem_range.mpr hb) (Nat.minFac_prime (by omega)))

lemma prime_iff {n : ℕ} (hn : 1 < n) (hi : n ≤ 5401) :
    trial small n = n ↔ Nat.Prime n := by
  rw [trial_eq hn hi]
  exact ⟨fun h => h ▸ Nat.minFac_prime (by omega : n ≠ 1), Nat.Prime.minFac_eq⟩

def census : List ℕ := (List.range' 2701 2701).filter fun p => trial small p == p

def sift (l : List ℕ) := l.filter fun p => 8102 < (trial small (8102-p))^5

def sign : ℕ → ℕ → ℤ
  | 0, _ => 1
  | k+1, n => if n = 1 then 1 else -sign k (n/trial small n)

def total (l : List ℕ) := ((sift l).map fun p => sign 4 (8102-p)).sum

theorem sign_eq {n k : ℕ} (hn : 0 < n) (hi : n ≤ 5401)
    (hu : n.primeFactorsList.length ≤ k) : sign k n = liouville n := by
  induction k generalizing n with
  | zero =>
    have h : n = 1 := by
      by_contra hne
      have h' := (Nat.primeFactorsList_ne_nil n).mpr (by omega)
      have hl : n.primeFactorsList.length = 0 := by omega
      exact h' (List.length_eq_zero_iff.mp hl)
    simp [h,sign,liouville_apply,cardFactors_apply]
  | succ k ih =>
    by_cases h : n = 1
    · simp [h,sign,liouville_apply,cardFactors_apply]
    have he : 1 < n := by omega
    have hd := Nat.minFac_dvd n
    have hq : 0 < n / n.minFac := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.minFac_pos _)
    have hm : n.minFac * (n / n.minFac).primeFactorsList.prod = n := by
      rw [Nat.prod_primeFactorsList hq.ne',Nat.mul_div_cancel' hd]
    have hp : ∀ r ∈ n.minFac :: (n/n.minFac).primeFactorsList, Nat.Prime r :=
      List.forall_mem_cons.mpr ⟨Nat.minFac_prime h,fun _ hr => Nat.prime_of_mem_primeFactorsList hr⟩
    have hl := (Nat.primeFactorsList_unique (n := n) (by rw [List.prod_cons,hm]) hp).length_eq
    rw [List.length_cons] at hl
    rw [sign,ite_eq_right h,trial_eq he hi,ih hq ((Nat.div_le_self _ _).trans hi) (by omega),
      liouville_apply hq.ne',liouville_apply hn.ne',cardFactors_apply,cardFactors_apply,← hl,
      pow_succ,mul_neg_one]

theorem valid_sign {n : ℕ} (hn : 1 < n) (hi : n ≤ 5401) (hs : 8102 < (trial small n)^5) :
    sign 4 n = liouville n := by
  rw [trial_eq hn hi] at hs
  refine sign_eq (by omega) hi ?_
  have hp := (Nat.prod_primeFactorsList (by omega : n ≠ 0)).le
  have hmin : ∀ a ∈ n.primeFactorsList, n.minFac ≤ a :=
    fun _ h => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList h).two_le
      (Nat.dvd_of_mem_primeFactorsList h)
  by_contra! h
  have h' : n.minFac^5 ≤ n := (Nat.pow_le_pow_right (Nat.minFac_pos n) h).trans
      ((List.pow_length_le_prod _ _ hmin).trans hp)
  omega

lemma mem_census (p : ℕ) :
    p ∈ census ↔ Nat.Prime p ∧ 8102 < 3*p ∧ 3*p < 2*8102 := by
  simp only [census,List.mem_filter,List.mem_range',beq_iff_eq]
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨(prime_iff (by omega) (by omega)).mp hp,by omega,by omega⟩
  · rintro ⟨hp,h⟩
    refine ⟨?_,(prime_iff (by omega) (by omega)).mpr hp⟩
    exact ⟨p-2701,by omega,by omega⟩

theorem mem_sift {p : ℕ} {l : List ℕ} (h : ∀ u ∈ l, 2701 ≤ u ∧ u ≤ 5401) :
    p ∈ sift l ↔ p ∈ l ∧ 8102 < (8102-p).minFac^5 := by
  simp only [sift,List.mem_filter,decide_eq_true_eq]
  by_cases hp : p ∈ l
  · obtain ⟨_,_⟩ := h p hp
    rw [trial_eq (by omega) (by omega)]
  · simp [hp]

lemma sum_sift {l : List ℕ} (h : ∀ u ∈ l, 2701 ≤ u ∧ u ≤ 5401) :
    total l = ((sift l).map fun p => liouville (8102-p)).sum := by
  unfold total
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨hp',hs⟩ := (mem_sift h).mp hp
  obtain ⟨_,_⟩ := h p hp'
  exact valid_sign (by omega) (by omega) (by rw [trial_eq (by omega) (by omega)]; exact hs)

end RoughParity.Swap
end

section
namespace RoughParity.Swap
open ArithmeticFunction

def added : List ℕ :=
  [2701,5143,3233,3953,4141,3139,3811,5029,3239,3569,
   3959,4181,4559,2747,2773,3337,2809,2881,2911,2993,
   3053,3721,3403,3713,4307,4453,4699,4847,5293,5329]

def removed : List ℕ :=
  [2729,3001,3079,3109,3169,3271,3301,3313,3319,3343,
   3373,3463,3499,3511,3041,3119,3371,3449,3559,3881,
   4217,4289,4651,4813,4817,4987,5021,5273,5297,5399]

def retained := census.filter fun p => decide (p ∉ removed)
def original := retained ++ removed
def changed := retained ++ added

def hits (l : List ℕ) (d : ℕ) := (l.filter fun p => decide (d ∣ 8102-p)).length

theorem original_iff (p : ℕ) :
    p ∈ original ↔ Nat.Prime p ∧ 8102 < 3*p ∧ 3*p < 2*8102 := by
  have hr : ∀ t ∈ removed, t ∈ census := by decide +kernel
  rw [← mem_census]
  simp only [original,retained,List.mem_append,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro (h|h)
    · exact h.1
    · exact hr p h
  · intro h
    by_cases hm : p ∈ removed
    · exact Or.inr hm
    · exact Or.inl ⟨h,hm⟩

def valid (l : List ℕ) : Prop :=
  l.Nodup ∧ ∀ p ∈ l, 2701 ≤ p ∧ p ≤ 5401 ∧ 8102^2 < p.minFac^5

set_option maxHeartbeats 3500000 in
lemma checked : valid original ∧ valid changed := by
  suffices aux : ∀ l ∈ [original,changed], l.Nodup ∧
      ∀ p ∈ l, 2701 ≤ p ∧ p ≤ 5401 ∧ 8102^2 < (trial small p)^5 by
    have step : ∀ l ∈ [original,changed], valid l := by
      intro l hl
      refine ⟨(aux l hl).1,?_⟩
      intro p hp
      obtain ⟨ha,hb,hc⟩ := (aux l hl).2 p hp
      rw [trial_eq (by omega) hb] at hc
      exact ⟨ha,hb,hc⟩
    exact ⟨step _ (by simp),step _ (by simp)⟩
  decide +kernel

lemma hit_append (l m : List ℕ) (d : ℕ) :
    hits (l++m) d = hits l d + hits m d := by simp [hits]

set_option maxHeartbeats 1800000 in
theorem same (d : ℕ) (hd : d ≤ 104) : hits original d = hits changed d := by
  have ht : ∀ j ∈ List.range 105, hits removed j = hits added j := by decide +kernel
  rw [original,changed,hit_append,hit_append,ht d (List.mem_range.mpr (by omega))]

def actualRows (l : List ℕ) := l.filter fun p => decide (8102 < (8102-p).minFac^5)

def value (l : List ℕ) := ((actualRows l).map fun p => liouville (8102-p)).sum

lemma convert_data {l : List ℕ} (hl : valid l) :
    actualRows l = sift l ∧ value l = total l := by
  have hw : ∀ u ∈ l, 2701 ≤ u ∧ u ≤ 5401 := fun u hu =>
    ⟨(hl.2 u hu).1,(hl.2 u hu).2.1⟩
  have he : actualRows l = sift l := by
    unfold actualRows sift
    apply List.filter_congr
    intro u hu
    obtain ⟨_,_⟩ := hw u hu
    rw [trial_eq (by omega) (by omega)]
  exact ⟨he,by rw [value,he,sum_sift hw]⟩

set_option maxHeartbeats 3800000 in
theorem crossing :
    (∀ p, p ∈ original ↔ Nat.Prime p ∧ 8102 < 3*p ∧ 3*p < 2*8102) ∧
    valid original ∧ valid changed ∧
    original.length = 319 ∧ changed.length = 319 ∧
    (∀ d ≤ 104, hits original d = hits changed d) ∧
    hits original 105 = 6 ∧ hits changed 105 = 7 ∧
    (actualRows original).length = 115 ∧ (actualRows changed).length = 115 ∧
    value original = 17 ∧ value changed = 49 ∧
    5*value original < 2*((actualRows original).length:ℤ) ∧
      2*((actualRows changed).length:ℤ) < 5*value changed := by
  obtain ⟨ha,hb⟩ := checked
  obtain ⟨hc,hd⟩ := convert_data ha
  obtain ⟨he,hf⟩ := convert_data hb
  rw [hc,he,hd,hf]
  exact ⟨original_iff,ha,hb,by decide +kernel,by decide +kernel,same,by decide +kernel⟩

end RoughParity.Swap
end

theorem Conjectures.Goldbach.SiftedSignIndistinguishability :
  (by
  classical
  exact (let N : ℕ := 8102
    let valid := fun l : List ℕ => l.Nodup ∧ ∀ p ∈ l, 2701 ≤ p ∧ p ≤ 5401 ∧ N^2 < p.minFac^5
    let obs := fun (l : List ℕ) (d : Fin 104) =>
      (l.filter fun p => decide (d.val+1 ∣ N-p)).length
    let keep := fun l : List ℕ => l.filter fun p => decide (N < (N-p).minFac^5)
    let pass := fun l => 5 * ((keep l).map fun p => ArithmeticFunction.liouville (N-p)).sum <
      2 * ((keep l).length:ℤ)
    (∃ a b : List ℕ, (∀ p, p ∈ a ↔ Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N) ∧
      valid a ∧ valid b ∧ a.length = 319 ∧ b.length = 319 ∧ obs a = obs b ∧
      (keep a).length = 115 ∧ (keep b).length = 115 ∧ pass a ∧ ¬pass b) ∧
    ¬∃ F : (Fin 104 → ℕ) → Prop, ∀ l, valid l → l.length = 319 →
      (keep l).length = 115 → (F (obs l) ↔ pass l))) := by
  intro N valid obs keep pass
  obtain ⟨prime,va,vb,la,lb,same,_,_,ka,kb,_,_,pa,pb⟩ := RoughParity.Swap.crossing
  let a := RoughParity.Swap.original
  let b := RoughParity.Swap.changed
  have red (l : List ℕ) (i : Fin 104) : obs l i = RoughParity.Swap.hits l (i.val+1) := rfl
  have eq : obs a = obs b := by
    funext i
    exact (red a i).trans ((same (i.val+1) i.isLt).trans (red b i).symm)
  have na : pass a := pa
  have nb : ¬pass b := (not_lt_of_ge pb.le)
  constructor
  · exact ⟨a,b,prime,va,vb,la,lb,eq,ka,kb,na,nb⟩
  · rintro ⟨F,hF⟩
    have h := (hF a va la ka).mpr na
    rw [eq] at h
    exact nb ((hF b vb lb kb).mp h)
