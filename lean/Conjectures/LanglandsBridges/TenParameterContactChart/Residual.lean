import Conjectures.LanglandsBridges.TenParameterContactChart.BasicTail
import Conjectures.LanglandsBridges.TenParameterContactChart.Splitting

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Split

variable {V J R : Type} [CommRing R]
variable {u : J → V}

theorem diff_free {i : V} (hi : i ∉ Set.range u) (p : MvPolynomial V R) :
    bind₁ (drop u) (pderiv i p) = pderiv i (bind₁ (drop u) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [pderiv_C,map_zero,bind₁_C_right,pderiv_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p k hp =>
    rw [pderiv_mul,map_add,map_mul,map_mul,map_mul,pderiv_mul,hp,bind₁_X_right]
    by_cases hk : k ∈ Set.range u
    · have hne : k ≠ i := fun he => hi (he ▸ hk)
      rw [pderiv_X_of_ne hne,map_zero,drop,ite_eq_left hk,map_zero]
    rw [drop_miss k hk]
    by_cases he : k = i
    · rw [he,pderiv_X_self,map_one]
    rw [pderiv_X_of_ne he,map_zero]

variable [Fintype V] [Fintype J]
variable {wt : V → ℕ} {H : MvPolynomial V R} {t : ℕ} {P : V → MvPolynomial V R}

theorem SectionData.on_critical (hp : SectionData wt u H P) (hi : Function.Injective u)
    (hh : Hom wt H 0 t) (ρ : V → MvPolynomial V R)
    (hρ : ∀ j, bind₁ ρ (pderiv (u j) H) = 0) (i : V) :
    bind₁ ρ (pderiv i (bind₁ P H)) = bind₁ ρ (pderiv i H) := by
  obtain ⟨N,_,he⟩ := expand hi hp hh
  have hz (j : J) : bind₁ ρ (offset u P j) = 0 := by
    rw [offset,map_sub,bind₁_X_right,hp.unique ρ hρ,sub_self]
  have hd : bind₁ ρ (pderiv i (quad N (offset u P))) = 0 := by
    simp only [quad,map_sum,pderiv_mul,map_add,map_mul,hz,mul_zero,zero_mul,add_zero,
      Finset.sum_const_zero]
  have h := congrArg (fun p => bind₁ ρ (pderiv i p)) he
  simpa only [map_add,hd,add_zero] using h.symm

end TC.Split

namespace TC
open Split

variable {R : Type} [CommRing R] {wt : I → ℕ}
variable {H : A R} {P ρ : I → A R}

abbrev baseIndex : Fin 128 → I := Sum.inl

def atBaseZero : A R →ₐ[R] A R := bind₁ (drop baseIndex)

theorem agree_on_free (hd : ∀ i, ρ (.inl i) = 0)
    (hx : ρ xi = X xi) (hy : ρ yi = X yi) {T : A R} (ht : bind₁ (drop tail) T = T) :
    atBaseZero T = bind₁ ρ T := by
  have he : (fun j => atBaseZero (drop tail j : A R)) =
      (fun j => bind₁ ρ (drop tail j)) := by
    funext j
    by_cases h : j ∈ Set.range tail
    · obtain ⟨k,rfl⟩ := h
      rw [drop_hit,map_zero,map_zero]
    rw [drop_miss _ h,atBaseZero,bind₁_X_right,bind₁_X_right]
    rcases split_indices j with ⟨k,rfl⟩ | rfl | rfl | hj
    · exact (drop_hit baseIndex k).trans (hd k).symm
    · exact (drop_miss xi (by rintro ⟨k,hk⟩; cases hk)).trans hx.symm
    · exact (drop_miss yi (by rintro ⟨k,hk⟩; cases hk)).trans hy.symm
    · exact False.elim (h hj)
  rw [← ht,atBaseZero,bind₁_bind₁,bind₁_bind₁]
  exact congrArg (fun f => bind₁ f T) he

theorem residual_spec (hp : SectionData wt tail H P) (hh : Hom wt H 0 30)
    (hd : ∀ i, ρ (.inl i) = 0) (hx : ρ xi = X xi) (hy : ρ yi = X yi)
    (hρ : ∀ j, bind₁ ρ (pderiv (tail j) H) = 0) :
    Hom wt (bind₁ P H) 0 30 ∧ bind₁ (drop tail) (bind₁ P H) = bind₁ P H ∧
      atBaseZero (bind₁ P H) = bind₁ ρ H ∧
      ∀ i : Fin 128, atBaseZero (pderiv (.inl i) (bind₁ P H)) = bind₁ ρ (pderiv (.inl i) H) := by
  have her : bind₁ (drop tail) (bind₁ P H) = bind₁ P H := by
    rw [bind₁_bind₁,show (fun k => bind₁ (drop tail) (P k)) = P from funext hp.erase]
  refine ⟨hh.bind P hp.hom,her,?_,?_⟩
  · rw [agree_on_free hd hx hy her,bind₁_bind₁,
      show (fun i => bind₁ ρ (P i)) = ρ from funext (hp.unique ρ hρ)]
  intro i
  have h : bind₁ (drop tail) (pderiv (.inl i) (bind₁ P H)) =
      pderiv (.inl i) (bind₁ P H) := by rw [diff_free (base_free i),her]
  rw [agree_on_free hd hx hy h,hp.on_critical tail_injective hh ρ hρ]

end TC
