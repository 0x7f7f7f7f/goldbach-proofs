import Conjectures.LanglandsBridges.TenParameterContactChart.Triangular

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC

variable {I A : Type*} [CommRing A]

-- A one-axis substitution. In a positive grading its value on a polynomial
-- of matching weight is exactly the corresponding linear term.
def probe {B : Type*} [CommRing B] [Algebra A B] (i : I) (t : B) :
    MvPolynomial I A →ₐ[A] B := aeval (fun j => if i = j then t else 0)

def atOne (i : I) : MvPolynomial I A →ₐ[A] A := probe i 1

theorem probe_X {B : Type*} [CommRing B] [Algebra A B] (i j : I) (t : B) :
    probe i t (X j : MvPolynomial I A) = if i = j then t else 0 := by
  simp only [probe,aeval_X]

theorem atOne_X (i j : I) : atOne i (X j : MvPolynomial I A) = if i = j then 1 else 0 :=
  probe_X _ _ _

theorem atOne_C (i : I) (r : A) : atOne i (C r) = r := by
  simp [atOne,probe]

variable [Fintype I] {wt : I → ℕ} {p : MvPolynomial I A} {a b : ℕ}

theorem Hom.constant_zero (hp : Hom wt p a b) (h : a ≠ b) : constantCoeff p = 0 := by
  rw [constantCoeff_eq,← notMem_support_iff]
  intro hm
  apply h
  simpa using hp 0 hm

theorem Hom.coeff_zero (hp : Hom wt p a b) (i : I) (hne : wt i + a ≠ b) :
    p.coeff (Finsupp.single i 1) = 0 := by
  apply notMem_support_iff.mp
  intro hm
  apply hne
  simpa [Finsupp.single_apply,ite_mul] using hp _ hm

theorem Hom.probe_eq_coeff {B : Type*} [CommRing B] [Algebra A B]
    (hp : Hom wt p 0 b) (hpos : ∀ j, 0 < wt j) (i : I) (he : wt i = b) (t : B) :
    probe i t p = algebraMap A B (p.coeff (Finsupp.single i 1)) * t := by
  subst b
  let c := p.coeff (Finsupp.single i 1)
  let q := p - MvPolynomial.C c * MvPolynomial.X i
  have hq : Hom wt q 0 (wt i) := hp.sub ((Hom.C wt c 0).trans (Hom.X wt i))
  have hvar : i ∉ q.vars := by
    intro h
    obtain ⟨m,hm,hi⟩ := (mem_vars_iff_mem_support i).mp h
    obtain ⟨rfl,_⟩ := hq.single_of_ge hpos hm hi le_rfl
    apply mem_support_iff.mp hm
    unfold q
    rw [coeff_sub,coeff_C_mul,coeff_X_same,mul_one]
    exact sub_self _
  have hzero : probe i t q = 0 := by
    unfold probe
    rw [aeval_eq_constantCoeff_of_vars,hq.constant_zero (hpos i).ne,map_zero]
    intro j hj
    exact ite_eq_right (show i ≠ j from fun e => hvar (e.symm ▸ hj))
  change probe i t (p - MvPolynomial.C c * MvPolynomial.X i) = 0 at hzero
  rw [map_sub,map_mul,probe_X,ite_eq_left rfl,probe,aeval_C] at hzero
  exact sub_eq_zero.mp hzero

theorem Hom.atOne_eq_coeff (hp : Hom wt p 0 b) (hpos : ∀ j, 0 < wt j)
    (i : I) (he : wt i = b) : atOne i p = p.coeff (Finsupp.single i 1) := by
  exact (hp.probe_eq_coeff hpos i he (1 : A)).trans (mul_one _)

theorem triangular_inverse_of_eval (wt : I → ℕ) (S : Set I) (F : I → MvPolynomial I A)
    (hpos : ∀ i, 0 < wt i) (hfix : ∀ j, j ∉ S → F j = X j)
    (hh : ∀ j ∈ S, Hom wt (F j) 0 (wt j))
    (hu : ∀ j ∈ S, IsUnit (atOne j (F j)))
    (hz : ∀ j ∈ S, ∀ i ∈ S, i ≠ j → wt i = wt j → atOne i (F j) = 0) :
    ∃ G : I → MvPolynomial I A, ∀ j, bind₁ F (G j) = X j ∧ bind₁ G (F j) = X j := by
  apply triangular_inverse_of_hom wt S F hpos hfix hh
  · intro j hj
    rw [← (hh j hj).atOne_eq_coeff hpos j rfl]
    exact hu j hj
  · intro j hj i hi hij he
    rw [← (hh j hj).atOne_eq_coeff hpos i he]
    exact hz j hj i hi hij he

end TC
