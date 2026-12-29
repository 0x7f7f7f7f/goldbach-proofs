import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Regular

noncomputable section
open scoped Classical
namespace ETS

namespace DimLower

open MvPolynomial

variable {k I H : Type} [Field k]

/-- The product of the nonzero coordinate sets. -/
def torus (k H : Type) [Field k] : Set (H → k) := {y | ∀ i, y i ≠ 0}

theorem mem_image_ideal {g : (H → k) → I → k} {A : Set (H → k)}
    {p : MvPolynomial I k} :
    p ∈ vanishingIdeal k (g '' A) ↔ ∀ y ∈ A, eval (g y) p = 0 := by
  rw [mem_vanishingIdeal_iff]
  exact ⟨fun h y hy => h _ ⟨y, hy, rfl⟩, fun h _ ⟨y, hy, he⟩ => he ▸ h y hy⟩

/-- Clearing denominators reduces a vanishing product to a polynomial identity
on a product of infinite sets. -/
theorem image_prime [Infinite k] {g : (H → k) → I → k}
    (hg : regular (torus k H) g) : (vanishingIdeal k (g '' torus k H)).IsPrime := by
  constructor
  · intro h
    have hone : (1 : MvPolynomial I k) ∈ vanishingIdeal k (g '' torus k H) := h.symm ▸
      (show (1 : MvPolynomial I k) ∈ (⊤ : Ideal (MvPolynomial I k)) from Submodule.mem_top)
    have he := mem_image_ideal.mp hone (fun _ => 1) (fun _ => one_ne_zero)
    exact one_ne_zero ((map_one _).symm.trans he)
  · intro p q hpq
    rw [mem_image_ideal] at hpq ⊢
    rw [mem_image_ideal]
    obtain ⟨a, b, hab⟩ := reg.eval_comp hg p
    obtain ⟨c, d, hcd⟩ := reg.eval_comp hg q
    dsimp only at hab hcd
    have hzero : a * c = 0 := by
      apply MvPolynomial.funext_set (fun _ => ({0} : Set k)ᶜ)
        (fun _ => (Set.finite_singleton _).infinite_compl)
      intro y hy
      have hyt : y ∈ torus k H := fun i => hy i (Set.mem_univ _)
      obtain ⟨hb, ha⟩ := hab y hyt
      obtain ⟨hd, hc⟩ := hcd y hyt
      have h := hpq y hyt
      rw [map_mul, ha, hc, div_mul_div_comm, div_eq_zero_iff] at h
      rw [map_mul, map_zero]
      exact h.resolve_right (mul_ne_zero hb hd)
    rcases mul_eq_zero.mp hzero with h|h
    · left
      intro y hy
      rw [(hab y hy).2, h, map_zero, zero_div]
    · right
      intro y hy
      rw [(hcd y hy).2, h, map_zero, zero_div]

variable {n : ℕ}

/-- In the j-th slice, the first j coordinates of the torus are one. -/
def slice (k : Type) [Field k] (e : H ≃ Fin n) (j : ℕ) : Set (H → k) :=
  {y | y ∈ torus k H ∧ ∀ i, (e i).val < j → y i = 1}

theorem slice_prime [Infinite k] {T : Set (H → k)} {g : (H → k) → I → k}
    (hg : regular T g) (ho : ∀ y, (∀ i, y i ≠ 0) → y ∈ T)
    (e : H ≃ Fin n) (j : ℕ) :
    (vanishingIdeal k (g '' slice k e j)).IsPrime := by
  let F : (H → k) → H → k := fun y i => if (e i).val < j then 1 else y i
  have hF : regular (torus k H) F := by
    intro i
    by_cases h : (e i).val < j
    · simpa only [F, ite_eq_left h] using reg.const (torus k H) 1
    · simpa only [F, ite_eq_right h] using reg.coord (torus k H) i
  have hmem : Set.MapsTo F (torus k H) (slice k e j) := by
    intro y hy
    refine ⟨fun i => ?_, fun i hi => ite_eq_left hi⟩
    by_cases h : (e i).val < j
    · simp [F, h]
    · simpa only [F, ite_eq_right h] using hy i
  have him : F '' torus k H = slice k e j := by
    refine Set.Subset.antisymm hmem.image_subset ?_
    intro y hy
    refine ⟨y, hy.1, ?_⟩
    funext i
    by_cases h : (e i).val < j
    · exact (ite_eq_left h).trans (hy.2 i h).symm
    · exact ite_eq_right h
  have hFT : Set.MapsTo F (torus k H) T := fun y hy => ho _ (hmem hy).1
  rw [← him, Set.image_image]
  exact image_prime (hg.comp hF hFT)

theorem step [Infinite k] {S : Set (I → k)} {T : Set (H → k)}
    {g : (H → k) → I → k} {f : (I → k) → H → k}
    (hf : regular S f) (hm : Set.MapsTo g T S) (hi : ∀ y ∈ T, f (g y) = y)
    (ho : ∀ y, (∀ i, y i ≠ 0) → y ∈ T) (e : H ≃ Fin n) (j : Fin n) :
    vanishingIdeal k (g '' slice k e j.val) <
      vanishingIdeal k (g '' slice k e (j.val + 1)) := by
  refine lt_of_le_not_ge (vanishingIdeal_anti_mono (Set.image_mono ?_)) ?_
  · exact fun _ hy => ⟨hy.1, fun i h => hy.2 i (Nat.lt_succ_of_lt h)⟩
  let i := e.symm j
  have hei : e i = j := e.apply_symm_apply j
  obtain ⟨a, b, hab⟩ := hf i
  have he (y : H → k) (hy : y ∈ torus k H) :
      eval (g y) (a - b) = 0 ↔ y i = 1 := by
    have hyt := ho y hy
    obtain ⟨hb, ha⟩ := hab (g y) (hm hyt)
    dsimp only at ha
    rw [hi y hyt] at ha
    rw [map_sub, sub_eq_zero, ha, div_eq_one_iff_eq hb]
  have hp : a - b ∈ vanishingIdeal k (g '' slice k e (j.val + 1)) := by
    rw [mem_image_ideal]
    exact fun y hy => (he y hy.1).mpr (hy.2 i (by rw [hei]; exact Nat.lt_succ_self _))
  intro hrev
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  let y : H → k := fun u => if u = i then z else 1
  have hy : y ∈ slice k e j.val := by
    constructor
    · intro u
      by_cases hu : u = i <;> simp [y, hu, hz.1]
    · intro u hu
      have hne : u ≠ i := fun h => by rw [h, hei] at hu; exact lt_irrefl _ hu
      exact ite_eq_right hne
  have hyi := (he y hy.1).mp ((mem_image_ideal.mp (hrev hp)) y hy)
  exact hz.2 (by simpa [y] using hyi)

end DimLower

open DimLower MvPolynomial in
theorem dim_param_ge {k I H : Type} [Field k] [Infinite k] [Finite H]
    {S : Set (I → k)} {T : Set (H → k)}
    {g : (H → k) → I → k} {f : (I → k) → H → k}
    (hg : regular T g) (hf : regular S f) (hm : Set.MapsTo g T S)
    (hi : ∀ y ∈ T, f (g y) = y) (ho : ∀ y, (∀ i, y i ≠ 0) → y ∈ T) :
    ↑(Nat.card H) ≤ dim S := by
  let e := Finite.equivFin H
  let V := vanishingIdeal k S
  have hle (j : ℕ) : V ≤ vanishingIdeal k (g '' slice k e j) := by
    apply vanishingIdeal_anti_mono
    rintro _ ⟨y, hy, rfl⟩
    exact hm (ho _ hy.1)
  let Q : Fin (Nat.card H + 1) → PrimeSpectrum.zeroLocus (R := MvPolynomial I k) V :=
    fun j => ⟨⟨_, slice_prime hg ho e j.val⟩, (PrimeSpectrum.mem_zeroLocus _ _).mpr (hle _)⟩
  rw [dim, ringKrullDim_quotient, Order.le_krullDim_iff]
  refine ⟨⟨Nat.card H, Q, ?_⟩, rfl⟩
  intro j
  change vanishingIdeal k (g '' slice k e j.val) <
    vanishingIdeal k (g '' slice k e (j.val + 1))
  exact step hf hm hi ho e j

end ETS
