import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace RootPair

private theorem test_coords {r : ℕ} (R : Set (Fin r → ℤ)) (a : Fin r → ℤ)
    (ha : ∀ v, v ∈ Submodule.span ℤ R ↔ ∀ i, a i ∣ v i)
    (n : ℤ) (z : Fin r → ℤ) :
    (∀ v ∈ R, n ∣ ∑ j, v j * z j) ↔ ∀ i, n ∣ a i * z i := by
  constructor
  · intro h i
    have extd : ∀ v ∈ Submodule.span ℤ R, n ∣ ∑ j, v j * z j := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv => exact h v hv
      | zero => simp
      | add v w _ _ hv hw =>
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
        exact dvd_add hv hw
      | smul c v _ hv =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
        exact dvd_mul_of_dvd_right hv c
    have hi : Pi.single i (a i) ∈ Submodule.span ℤ R := by
      apply (ha _).mpr
      intro j
      by_cases e : j = i
      · subst j
        simp
      · simp [e]
    simpa [Pi.single_apply, ite_mul] using extd _ hi
  · intro h v hv
    apply Finset.dvd_sum
    intro j _
    obtain ⟨c, hc⟩ := (ha v).mp (Submodule.subset_span hv) j
    rw [hc, mul_right_comm]
    exact dvd_mul_of_dvd_left (h j) c

private theorem peel {p t : ℕ} (hp : p.Prime) (ht : t.Prime) (l : ℕ) (x : ℤ) :
    (p : ℤ)^l ∣ (t : ℤ) * x ↔ (p : ℤ)^(l - (if p = t then 1 else 0)) ∣ x := by
  by_cases e : p = t
  · subst t
    cases l with
    | zero => simp
    | succ l =>
      have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      simp only [pow_succ']
      exact mul_dvd_mul_iff_left hn
  · have hc : IsCoprime (p : ℤ) (t : ℤ) := by
      simpa [Int.isCoprime_iff_nat_coprime] using (Nat.coprime_primes hp ht).mpr e
    rw [ite_eq_right e, Nat.sub_zero]
    exact ⟨hc.pow_left.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

private theorem card_box {r p : ℕ} (hp : p.Prime) (d : Fin r → ℕ)
    (S : Set (Fin r → ℤ)) (hs : ∀ z, z ∈ S ↔ ∀ i, (p : ℤ)^(d i) ∣ z i) :
    Nat.card ((Fin r → ℤ) ⧸ Submodule.span ℤ S) = p ^ (∑ i, d i) := by
  let f : (Fin r → ℤ) →ₗ[ℤ] ((i : Fin r) → ZMod (p ^ d i)) :=
    { toFun := fun z i => (z i : ZMod (p ^ d i))
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp [zsmul_eq_mul] }
  have sur : Function.Surjective f := by
    intro y
    choose z hz using fun i => ZMod.intCast_surjective (y i)
    exact ⟨z, funext hz⟩
  have he : S = (LinearMap.ker f : Set (Fin r → ℤ)) := by
    ext z
    rw [hs, SetLike.mem_coe, LinearMap.mem_ker, funext_iff]
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  rw [he, Submodule.span_eq, Nat.card_congr (f.quotKerEquivOfSurjective sur).toEquiv,
    Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  have : NeZero (p ^ d i) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card]

private theorem both_powers (p : ℤ) (k l : ℕ) (x : ℤ) :
    (p^k ∣ x ∧ p^l ∣ x) ↔ p^(max k l) ∣ x := by
  constructor
  · rcases le_total k l with h | h
    · rw [max_eq_right h]
      exact And.right
    · rw [max_eq_left h]
      exact And.left
  · intro hx
    exact ⟨(pow_dvd_pow p (le_max_left k l)).trans hx,
      (pow_dvd_pow p (le_max_right k l)).trans hx⟩

private theorem halves (r x y : ℕ) (hr : r = 2 ∨ r = 4) :
    (∑ i : Fin r, if i.val < r / 2 then y else x) = r / 2 * (x+y) := by
  rcases hr with rfl | rfl
  · norm_num [Fin.sum_univ_succ]
    omega
  · norm_num [Fin.sum_univ_succ]
    omega

theorem index (r t m p : ℕ) (h : (r,t,m) ∈ [(2,3,3),(4,2,12)]) (hp : p.Prime) :
    let Z := Fin r → ℤ
    let short := fun i : Fin r => i.val < r / 2
    ∀ roots : Bool → Set Z,
    let test := fun (b : Bool) (k : ℕ) (z : Z) =>
      ∀ v ∈ roots b, (p : ℤ)^k ∣ ∑ j, v j * z j
    let L := fun k l => Submodule.span ℤ {z : Z | test true k z ∧ test false l z}
    (Submodule.span ℤ (roots true) = ⊤) →
    (∀ v : Z, (v ∈ Submodule.span ℤ (roots false) ↔
      (∀ i, short i → (t : ℤ) ∣ v i))) →
    (∀ k l : ℕ, Nat.card (Z ⧸ L k l) =
      p ^ (r / 2 * (max k l + max k (l - (if p = t then 1 else 0))))) := by
  intro Z short roots test L htrue hfalse k l
  have hs : (r = 2 ∨ r = 4) ∧ t.Prime := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  let a : Fin r → ℤ := fun i => if short i then t else 1
  have ha : ∀ v : Z, v ∈ Submodule.span ℤ (roots false) ↔ ∀ i, a i ∣ v i := by
    intro v
    rw [hfalse]
    apply forall_congr'
    intro i
    by_cases hi : short i <;> simp [a, hi]
  let d : Fin r → ℕ := fun i =>
    if short i then max k (l - (if p = t then 1 else 0)) else max k l
  have hc : ∀ z : Z, z ∈ {z : Z | test true k z ∧ test false l z} ↔
      ∀ i, (p : ℤ) ^ (d i) ∣ z i := by
    intro z
    have ht := test_coords (roots true) (fun _ => 1) (by simp [htrue]) ((p : ℤ)^k) z
    have hf := test_coords (roots false) a ha ((p : ℤ)^l) z
    change (test true k z ∧ test false l z) ↔ _
    unfold test
    rw [ht, hf, ← forall_and]
    apply forall_congr'
    intro i
    by_cases hi : short i
    · simp only [one_mul, a, d, hi, ↓reduceIte, peel hp hs.2, both_powers]
    · simp only [one_mul, a, d, hi, ↓reduceIte, both_powers]
  exact (card_box hp d _ hc).trans (congrArg (p ^ ·) (halves r _ _ hs.1))

end RootPair
