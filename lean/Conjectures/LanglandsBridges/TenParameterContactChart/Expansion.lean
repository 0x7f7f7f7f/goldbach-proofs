import Conjectures.LanglandsBridges.TenParameterContactChart.Retraction
import Conjectures.LanglandsBridges.TenParameterContactChart.HomInduction
import Mathlib.Tactic.LinearCombination

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Split

variable {V J R : Type} [CommRing R]
variable {wt : V → ℕ} {u : J → V} {H : MvPolynomial V R} {t : ℕ}
variable {P : V → MvPolynomial V R}

def offset (u : J → V) (P : V → MvPolynomial V R) (j : J) :=
  X (u j) - P (u j)

variable [Fintype V] [Fintype J]

def lin (u : J → V) (P : V → MvPolynomial V R) (p : MvPolynomial V R) :=
  ∑ i, bind₁ P (pderiv (u i) p) * offset u P i

def quad {S : Type} [CommRing S] (N : Matrix J J S) (z : J → S) :=
  ∑ i, ∑ j, N i j * z i * z j

def grade (wt : V → ℕ) (w : J → ℕ) (t : ℕ) (N : Matrix J J (MvPolynomial V R)) :=
  ∀ i j, Hom wt (N i j) (w i + w j) t

omit [Fintype V] in
theorem lin_var (hi : Function.Injective u) (hf : ∀ i, i ∉ Set.range u → P i = X i) (i : V) :
    lin u P (X i) = X i - P i := by
  by_cases h : i ∈ Set.range u
  · obtain ⟨k,rfl⟩ := h
    unfold lin
    rw [Finset.sum_eq_single k]
    · rw [pderiv_X_self,map_one,one_mul]
      rfl
    · intro j _ hj
      rw [pderiv_X_of_ne (hi.ne (Ne.symm hj)),map_zero,zero_mul]
    · simp
  rw [hf _ h,sub_self,lin]
  apply Finset.sum_eq_zero
  intro j _
  rw [pderiv_X_of_ne (show i ≠ u j from fun he => h ⟨j,he.symm⟩),map_zero,zero_mul]

omit [Fintype V] in
theorem lin_mul (u : J → V) (P : V → MvPolynomial V R) (p q : MvPolynomial V R) :
    lin u P (p * q) = lin u P p * bind₁ P q + bind₁ P p * lin u P q := by
  simp only [lin,pderiv_mul,map_add,map_mul,add_mul,Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum]
  simp only [mul_left_comm,mul_comm]

def expansion (wt : V → ℕ) (u : J → V) (P : V → MvPolynomial V R)
    (k : ℕ) (p : MvPolynomial V R) : Prop :=
  ∃ N : Matrix J J (MvPolynomial V R), grade wt (wt ∘ u) k N ∧
    p = bind₁ P p + lin u P p + quad N (offset u P)

theorem expand_mul_X (hi : Function.Injective u) (hP : SectionData wt u H P)
    (p : MvPolynomial V R) (k : ℕ) (i : V) (hp : Hom wt p 0 k)
    (ex : expansion wt u P k p) : expansion wt u P (k + wt i) (p * X i) := by
  obtain ⟨N,hN,he⟩ := ex
  let T := Matrix.of fun j l : J => N j l * X i +
    bind₁ P (pderiv (u j) p) * bind₁ P (pderiv (u l) (X i))
  have hg : grade wt (wt ∘ u) (k + wt i) T := by
    intro j l
    have hh := ((hp.diff (u j)).bind _ hP.hom).mul
      (((Hom.X (A := R) wt i).diff (u l)).bind P hP.hom)
    exact ((hN j l).mul (Hom.X _ _)).add (by simpa using hh)
  have ht : quad T (offset u P) =
      quad N (offset u P) * X i + lin u P p * lin u P (X i) := by
    simp only [T,quad,Matrix.of_apply,add_mul,Finset.sum_add_distrib,lin,Finset.sum_mul,
      Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · simp only [mul_assoc,mul_left_comm,mul_comm]
    rw [Finset.sum_comm]
    simp only [mul_left_comm,mul_comm]
  refine ⟨T,hg,?_⟩
  rw [map_mul,lin_mul,bind₁_X_right,ht,lin_var hi hP.fix]
  linear_combination X i * he

theorem expand (hi : Function.Injective u) (hP : SectionData wt u H P)
    (hh : Hom wt H 0 t) :
    ∃ N : Matrix J J (MvPolynomial V R), grade wt (wt ∘ u) t N ∧
      H = bind₁ P H + quad N (offset u P) := by
  have ex : expansion wt u P t H := by
    apply hh.by_degree (expansion wt u P)
    · intro k
      refine ⟨0,fun _ _ => Hom.zero _ _ _,?_⟩
      simp [lin,quad]
    · intro c
      refine ⟨0,fun _ _ => Hom.zero _ _ _,?_⟩
      simp [lin,quad]
    · intro n p q hp hq
      obtain ⟨M,hM,he⟩ := hp
      obtain ⟨N,hN,hf⟩ := hq
      refine ⟨M + N,fun i j => (hM i j).add (hN i j),?_⟩
      have ll : lin u P (p+q) = lin u P p + lin u P q := by
        simp only [lin,map_add,add_mul,Finset.sum_add_distrib]
      have qq : quad (M+N) (offset u P) = quad M (offset u P) + quad N (offset u P) := by
        simp only [quad,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
      rw [map_add,ll,qq]
      linear_combination he + hf
    · intro k p i
      exact expand_mul_X hi hP p k i
  obtain ⟨N,hN,he⟩ := ex
  have hl : lin u P H = 0 := by simp [lin,hP.critical]
  rw [hl,add_zero] at he
  exact ⟨N,hN,he⟩

end TC.Split
