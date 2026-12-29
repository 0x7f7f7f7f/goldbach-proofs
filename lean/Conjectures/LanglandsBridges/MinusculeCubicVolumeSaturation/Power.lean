import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common

noncomputable section
open scoped Classical Matrix Pointwise
namespace MCV

variable {S : Type} [CommRing S] [Algebra ℚ S]

theorem prod_mem_power {α : Type} (V : Submodule ℚ S) (s : Finset α)
    (f : α → S) (hf : ∀ i ∈ s, f i ∈ V) : (∏ i ∈ s, f i) ∈ V ^ s.card := by
  apply V.pow_subset_pow
  rw [← Finset.prod_const]
  exact (Set.mem_finsetProd s (fun _ => (V : Set S)) _).2 ⟨f, fun hi => hf _ hi, rfl⟩

namespace Power

variable {ι : Type}

private theorem span_words (x : ι → S) (n : ℕ) :
    Submodule.span ℚ (Set.range x) ^ n =
      Submodule.span ℚ (Set.range (fun f : Fin n → ι => ∏ i, x (f i))) := by
  rw [Submodule.span_pow]
  apply congrArg (Submodule.span ℚ)
  ext a
  rw [Set.mem_pow_iff_prod]
  constructor
  · rintro ⟨g, hg, rfl⟩
    choose f hf using hg
    exact ⟨f, Finset.prod_congr rfl fun i _ => hf i⟩
  · rintro ⟨f, rfl⟩
    exact ⟨fun i => x (f i), fun i => ⟨f i, rfl⟩, rfl⟩

private theorem span_pow_le (x : ι → S) (n : ℕ) :
    Submodule.span ℚ (Set.range x) ^ n ≤ (Algebra.adjoin ℚ (Set.range x)).toSubmodule := by
  rw [span_words]
  apply Submodule.span_le.2
  rintro _ ⟨f, rfl⟩
  exact Subalgebra.prod_mem _ fun i _ => Algebra.subset_adjoin ⟨f i, rfl⟩

private theorem span_mul_sum [Fintype ι] (v : ι → S) (W : Submodule ℚ S) {p : S}
    (hp : p ∈ W * Submodule.span ℚ (Set.range v)) :
    ∃ a : ι → S, (∀ i, a i ∈ W) ∧ ∑ i, a i * v i = p := by
  refine Submodule.mul_induction_on
    (C := fun y => ∃ a : ι → S, (∀ i, a i ∈ W) ∧ ∑ i, a i * v i = y) hp ?_ ?_
  · intro u hu y hy
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hy
    refine ⟨fun i => b i • u, fun i => W.smul_mem _ hu, ?_⟩
    simp only [Finset.mul_sum, mul_smul_comm, smul_mul_assoc]
  · intro x y hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨fun i => a i + b i, fun i => W.add_mem (ha i) (hb i),
      by simp only [add_mul, Finset.sum_add_distrib]⟩

variable [Fintype ι]

private theorem multiply_word (x : ι → S) (d : S)
    (h : ∀ i, d * x i ^ 9 ∈ Submodule.span ℚ (Set.range x) ^ 27)
    {n : ℕ} (hn : Fintype.card ι * 8 < n) (f : Fin n → ι) :
    d * (∏ i, x (f i)) ∈ Submodule.span ℚ (Set.range x) ^ (n + 18) := by
  obtain ⟨j, hj⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f
    (show Fintype.card ι * 8 < Fintype.card (Fin n) by rwa [Fintype.card_fin])
  obtain ⟨s, hs, hs9⟩ := Finset.exists_subset_card_eq (show 9 ≤ _ from hj)
  have hprod : ∏ i ∈ s, x (f i) = x j ^ 9 := by
    rw [← hs9, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => congrArg x (Finset.mem_filter.1 (hs hi)).2
  have hcard : sᶜ.card + 27 = n + 18 := by
    have : s.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ s
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hc := prod_mem_power (Submodule.span ℚ (Set.range x)) sᶜ (fun i => x (f i))
    (fun i _ => Submodule.subset_span ⟨f i, rfl⟩)
  rw [← Finset.prod_mul_prod_compl s (fun i => x (f i)), hprod, ← mul_assoc,
    ← hcard, Nat.add_comm _ 27, pow_add]
  exact Submodule.mul_mem_mul (h j) hc

private theorem multiply_high (x : ι → S) (d : S)
    (h : ∀ i, d * x i ^ 9 ∈ Submodule.span ℚ (Set.range x) ^ 27)
    {n : ℕ} (hn : Fintype.card ι * 8 < n) {y : S}
    (hy : y ∈ Submodule.span ℚ (Set.range x) ^ n) :
    d * y ∈ Submodule.span ℚ (Set.range x) ^ (n + 18) := by
  rw [span_words] at hy
  induction hy using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨f, rfl⟩ := hz
    exact multiply_word x d h hn f
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [mul_add]; exact Submodule.add_mem _ hu hv
  | smul a u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu

private theorem multiply_iter (x : ι → S) (d : S)
    (h : ∀ i, d * x i ^ 9 ∈ Submodule.span ℚ (Set.range x) ^ 27)
    {n : ℕ} (hn : Fintype.card ι * 8 < n) {y : S}
    (hy : y ∈ Submodule.span ℚ (Set.range x) ^ n) (k : ℕ) :
    d ^ k * y ∈ Submodule.span ℚ (Set.range x) ^ (n + 18 * k) := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [pow_succ', mul_assoc, Nat.mul_succ, ← Nat.add_assoc]
    exact multiply_high x d h (by omega) ih

private def stable (R : Subalgebra ℚ S) (d : S) : Submodule ℚ S :=
  ⨅ k : ℕ, R.toSubmodule.comap (LinearMap.mul ℚ S (d ^ k))

private theorem mem_stable {R : Subalgebra ℚ S} {d a : S} :
    a ∈ stable R d ↔ ∀ k : ℕ, d ^ k * a ∈ R :=
  Submodule.mem_iInf _

private theorem stable_le (R : Subalgebra ℚ S) (d : S) :
    stable R d ≤ R.toSubmodule := by
  intro a ha
  simpa only [pow_zero, one_mul, Subalgebra.mem_toSubmodule] using mem_stable.1 ha 0

private theorem stable_mul {R : Subalgebra ℚ S} {d a b : S}
    (ha : a ∈ stable R d) (hb : b ∈ stable R d) : a * b ∈ stable R d := by
  apply mem_stable.2
  intro k
  rw [← mul_assoc]
  exact R.mul_mem (mem_stable.1 ha k) (stable_le R d hb)

private theorem stable_pow_mul {R : Subalgebra ℚ S} {d a : S}
    (ha : a ∈ stable R d) (n : ℕ) : d ^ n * a ∈ stable R d := by
  apply mem_stable.2
  intro k
  rw [← mul_assoc, ← pow_add]
  exact mem_stable.1 ha _

omit [Fintype ι] in
private theorem prod_diff {U : Submodule ℚ S} (a b : ι → S)
    (ha : ∀ i y, y ∈ U → a i * y ∈ U) (hb : ∀ i, b i ∈ U)
    (hU : ∀ y ∈ U, ∀ z ∈ U, y * z ∈ U) (s : Finset ι) :
    (∏ i ∈ s, a i) - (∏ i ∈ s, (a i - b i)) ∈ U := by
  have hp (t : Finset ι) (y : S) (hy : y ∈ U) : (∏ i ∈ t, a i) * y ∈ U := by
    induction t using Finset.induction_on with
    | empty => simpa using hy
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, mul_assoc]
      exact ha i _ ih
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have iden (p q : S) : a i * p - (a i - b i) * q =
        (a i * (p - q) - b i * (p - q)) + p * b i := by ring
    rw [iden]
    exact U.add_mem (U.sub_mem (ha i _ ih) (hU _ (hb i) _ ih)) (hp s _ (hb i))

private theorem det_diff [DecidableEq ι] (R : Subalgebra ℚ S) (d : S) (n : ℕ)
    (A : Matrix ι ι S) (hA : ∀ i j, A i j ∈ stable R d) :
    (d ^ n • (1 : Matrix ι ι S)).det - (d ^ n • (1 : Matrix ι ι S) - A).det ∈
      stable R d := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro σ _
  simp only [Matrix.sub_apply, ← smul_sub]
  apply Submodule.smul_of_tower_mem
  refine prod_diff _ _ ?_ (fun i => hA (σ i) i) (fun _ hy _ hz => stable_mul hy hz) _
  intro i y hy
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split
  · rw [mul_one]
    exact stable_pow_mul hy n
  · simp

private theorem det_step [IsDomain S] [DecidableEq ι] (R : Subalgebra ℚ S) (d : S) (n : ℕ)
    (v : ι → S) (hv : v ≠ 0) (A : Matrix ι ι S) (hA : ∀ i j, A i j ∈ stable R d)
    (he : A *ᵥ v = d ^ n • v) : d ^ (n * Fintype.card ι) ∈ R := by
  have hz : (d ^ n • (1 : Matrix ι ι S) - A).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.1
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he, sub_self]
  have hm := det_diff R d n A hA
  rw [hz, sub_zero, Matrix.det_smul, Matrix.det_one, mul_one, ← pow_mul] at hm
  exact stable_le R d hm

end Power

open Power

theorem power_mem {S : Type} [CommRing S] [IsDomain S] [Algebra ℚ S]
    {ι : Type} [Fintype ι] (x : ι → S) (hx : ∃ i, x i ≠ 0) (d : S)
    (h : ∀ i, d * x i ^ 9 ∈ (Submodule.span ℚ (Set.range x)) ^ 27) :
    ∃ m : ℕ, 0 < m ∧ d ^ m ∈ Algebra.adjoin ℚ (Set.range x) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Fintype.card ι * 8 < n := ⟨_, Nat.lt_succ_self _⟩
  let W := Submodule.span ℚ (Set.range x)
  let R := Algebra.adjoin ℚ (Set.range x)
  let v := fun f : Fin n → ι => ∏ i, x (f i)
  obtain ⟨j, hj⟩ := hx
  have hv : v ≠ 0 := by
    intro hz
    have hh := congrFun hz (fun _ => j)
    simp only [v, Finset.prod_const, Pi.zero_apply] at hh
    exact (pow_ne_zero _ hj) hh
  have hs : W ^ (18 * n) ≤ stable R d := by
    intro a ha
    apply mem_stable.2
    intro k
    unfold W at ha
    have hk := multiply_iter x d h (n := 18 * n) (y := a) (by omega) ha k
    exact span_pow_le x (18 * n + 18 * k) hk
  have he (f : Fin n → ι) :
      ∃ a : (Fin n → ι) → S, (∀ i, a i ∈ W ^ (18 * n)) ∧ ∑ i, a i * v i = d ^ n * v f := by
    apply span_mul_sum
    have hw : v f ∈ W ^ n := by
      rw [show W ^ n = Submodule.span ℚ (Set.range v) from span_words x n]
      exact Submodule.subset_span ⟨f, rfl⟩
    unfold W at hw ⊢
    have hmul := multiply_iter x d h (n := n) (y := v f) hn hw n
    have hprod : Submodule.span ℚ (Set.range x) ^ (n + 18 * n) =
        Submodule.span ℚ (Set.range x) ^ (18 * n) * Submodule.span ℚ (Set.range v) := by
      rw [Nat.add_comm n _, pow_add, span_words x n]
    rw [hprod] at hmul
    exact hmul
  choose a ha heq using he
  have hpos : 0 < Fintype.card (Fin n → ι) := Fintype.card_pos_iff.2 ⟨fun _ => j⟩
  refine ⟨n * Fintype.card (Fin n → ι), Nat.mul_pos (by omega) hpos, ?_⟩
  exact det_step R d n v hv (Matrix.of a) (fun i j => hs (ha i j)) (funext heq)

end MCV
