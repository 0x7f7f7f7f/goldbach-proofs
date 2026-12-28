import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Col

private theorem square_one {J : Type} (v : J →₀ ℕ)
    (h : v.sum (fun j n => n * v j) = 1) : ∃ j, v = Finsupp.single j 1 := by
  have hn : v.support.Nonempty := by
    by_contra h0
    simp [Finsupp.sum, Finset.not_nonempty_iff_eq_empty.mp h0] at h
  obtain ⟨j, hj⟩ := hn
  have hp := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  have he := (v.support.add_sum_erase (fun k => v k * v k) hj).trans h
  have hsq : v j * v j = 1 := by
    have := Nat.mul_pos hp hp
    omega
  have hj1 : v j = 1 := by
    have := Nat.mul_le_mul_left (v j) hp
    rw [hsq, Nat.mul_one] at this
    omega
  rw [hsq, Nat.add_eq_left] at he
  refine ⟨j, ?_⟩
  ext k
  by_cases hkj : k = j
  · subst k
    simpa using hj1
  rw [Finsupp.single_apply, ite_eq_right (Ne.symm hkj)]
  by_contra hk
  have hm := Finset.mem_erase.mpr ⟨hkj, Finsupp.mem_support_iff.mpr hk⟩
  exact mul_ne_zero hk hk ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _)).mp he k hm)

private theorem pick {A : Type} [DecidableEq A] (v : A →₀ ℕ) (e : A) :
    v.sum (fun a m => m * (if a = e then 1 else 0)) = v e := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finsupp.sum_ite_eq' v e (fun _ m => m)]
  split
  · rfl
  · exact (not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr ‹_›)).symm

theorem fusion :     ∀ (A J Λ : Type) [DecidableEq A] [DecidableEq J] [AddCommGroup Λ]
      (e : A) (dual : A → A) (d : A → ℕ) (z : A → Λ) (w : J → Λ)
      (N : A → A → A →₀ ℕ) (M : A → J → J →₀ ℕ) (R : Finset A),
      d e = 1 → z e = 0 → (∀ a, 0 < d a) →
      (∀ a, a ∈ R ↔ z a = 0) → Function.Surjective z →
      (∀ a b, N (dual a) b e = if a = b then 1 else 0) →
      (∀ i, M e i = Finsupp.single i 1) →
      (∀ a i j, M a i j ≠ 0 → w j = w i + z a) →
      (∀ a i j, M (dual a) j i = M a i j) →
      (∀ a b i j,
        (M b i).sum (fun k n => n*M a k j) =
        (N a b).sum (fun t n => n*M t i j)) →
      let F := fun j i => ∑ a ∈ R, d a*M a i j
      let H := fun {X : Type} (U V : X →₀ ℕ) => U.sum (fun k m => m*V k)
      let atI := fun (i : J) (U : A →₀ ℕ) => U.sum (fun a m => m • M a i)
      ∀ i, w i = 0 →
      (F i i = 1 →
        (∀ a, M a i i = if a = e then 1 else 0) ∧
        (∀ U V, H (atI i U) (atI i V) = H U V) ∧
        (∃ σ : A ↪ J, σ e = i ∧
        (∀ a, w (σ a) = z a ∧ M a i = Finsupp.single (σ a) 1) ∧
        (∀ U : A →₀ ℕ, ∀ a, atI i U (σ a) = U a))) := by
  intro A J Λ _ _ _ e dual d z w N M R de ze dp hr _ hn hm hw hd hmul F H atI i hi hf
  have he : M e i i = 1 := by simp [hm]
  have hret : ∀ a, M a i i = if a = e then 1 else 0 := by
    intro a
    split
    · subst a
      exact he
    rename_i ha
    by_contra h
    have haR : a ∈ R := (hr a).mpr (by simpa [hi] using (hw a i i h).symm)
    have hes := (R.add_sum_erase (fun b => d b * M b i i) ((hr e).mpr ze)).trans hf
    rw [he, de, mul_one, Nat.add_eq_left] at hes
    exact mul_ne_zero (dp a).ne' h ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Nat.zero_le _)).mp hes a (mem_erase.mpr ⟨ha, haR⟩))
  have hpair (a b : A) : H (M b i) (M a i) = if a = b then 1 else 0 := by
    have t := hmul (dual a) b i i
    simp only [hd, hret] at t
    exact t.trans ((pick _ e).trans (hn a b))
  choose f hsingle using fun a => square_one (M a i) (by simpa using hpair a a)
  have hinj : Function.Injective f := by
    intro a b hab
    have hsame : M a i = M b i := by rw [hsingle, hsingle b, hab]
    by_contra hne
    have h := hpair a b
    rw [hsame, hpair, ite_eq_left rfl, ite_eq_right hne] at h
    contradiction
  let σ : A ↪ J := ⟨f, hinj⟩
  have hs (a : A) : M a i = Finsupp.single (σ a) 1 := hsingle a
  have hat (U : A →₀ ℕ) : atI i U = Finsupp.embDomain σ U := by
    have ht := Finsupp.sum_single (Finsupp.embDomain σ U)
    rw [Finsupp.sum_embDomain] at ht
    refine Eq.trans ?_ ht
    simp only [atI, hs, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨hret, ?_, σ, ?_, ?_, ?_⟩
  · intro U V
    simp only [hat, H, Finsupp.sum_embDomain, Finsupp.embDomain_apply_self]
  · by_contra hne
    rw [hs, Finsupp.single_apply, ite_eq_right hne] at he
    contradiction
  · intro a
    exact ⟨by simpa [hi] using hw a i (σ a) (by simp [hs]), hs a⟩
  · intro U a
    rw [hat, Finsupp.embDomain_apply_self]

end Col
