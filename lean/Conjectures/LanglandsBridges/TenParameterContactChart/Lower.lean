import Conjectures.LanglandsBridges.TenParameterContactChart.Weighted

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC

variable {I A : Type*} [CommRing A]

-- Variables outside S are parameters and are allowed at every weight.
def Lower (wt : I → ℕ) (S : Set I) (d : ℕ) (p : MvPolynomial I A) : Prop :=
  p ∈ supported A {i | i ∉ S ∨ wt i < d}

variable {wt : I → ℕ} {S : Set I} {d e : ℕ} {p q : MvPolynomial I A}

theorem Lower.of_vars (h : ∀ i ∈ p.vars, i ∉ S ∨ wt i < d) : Lower wt S d p :=
  mem_supported.mpr (fun {i} hi => h i hi)

theorem Lower.vars (hp : Lower wt S d p) {i : I} (hi : i ∈ p.vars) : i ∉ S ∨ wt i < d :=
  mem_supported.mp hp hi

theorem Lower.mono (hp : Lower wt S d p) (h : d ≤ e) : Lower wt S e p :=
  Lower.of_vars fun _ hi => (hp.vars hi).imp_right (fun he => lt_of_lt_of_le he h)

theorem Lower.bind_eq (hp : Lower wt S d p) {F G : I → MvPolynomial I A}
    (he : ∀ i, i ∉ S ∨ wt i < d → F i = G i) : bind₁ F p = bind₁ G p := by
  change eval₂Hom MvPolynomial.C F p = eval₂Hom MvPolynomial.C G p
  exact eval₂Hom_congr' rfl (fun i hi _ => he i (hp.vars hi)) rfl

theorem Lower.X {i : I} (h : i ∉ S ∨ wt i < d) :
    Lower wt S d (MvPolynomial.X i : MvPolynomial I A) :=
  Algebra.subset_adjoin ⟨i,h,rfl⟩

theorem Lower.C (wt : I → ℕ) (S : Set I) (d : ℕ) (r : A) :
    Lower wt S d (MvPolynomial.C r) :=
  (supported A {i | i ∉ S ∨ wt i < d}).algebraMap_mem r

theorem Lower.zero (wt : I → ℕ) (S : Set I) (d : ℕ) :
    Lower wt S d (0 : MvPolynomial I A) :=
  (supported A {i | i ∉ S ∨ wt i < d}).zero_mem

theorem Lower.one (wt : I → ℕ) (S : Set I) (d : ℕ) :
    Lower wt S d (1 : MvPolynomial I A) :=
  (supported A {i | i ∉ S ∨ wt i < d}).one_mem

theorem Lower.neg (hp : Lower wt S d p) : Lower wt S d (-p) :=
  (supported A {i | i ∉ S ∨ wt i < d}).neg_mem hp

theorem Lower.add (hp : Lower wt S d p) (hq : Lower wt S d q) : Lower wt S d (p+q) :=
  (supported A {i | i ∉ S ∨ wt i < d}).add_mem hp hq

theorem Lower.sub (hp : Lower wt S d p) (hq : Lower wt S d q) : Lower wt S d (p-q) :=
  (supported A {i | i ∉ S ∨ wt i < d}).sub_mem hp hq

theorem Lower.mul (hp : Lower wt S d p) (hq : Lower wt S d q) : Lower wt S d (p*q) :=
  (supported A {i | i ∉ S ∨ wt i < d}).mul_mem hp hq

theorem Lower.pow (hp : Lower wt S d p) (n : ℕ) : Lower wt S d (p^n) :=
  (supported A {i | i ∉ S ∨ wt i < d}).pow_mem hp n

theorem Lower.sum {J : Type*} (s : Finset J) {f : J → MvPolynomial I A}
    (h : ∀ j ∈ s, Lower wt S d (f j)) : Lower wt S d (∑ j ∈ s, f j) :=
  (supported A {i | i ∉ S ∨ wt i < d}).sum_mem h

theorem Lower.prod {J : Type*} (s : Finset J) {f : J → MvPolynomial I A}
    (h : ∀ j ∈ s, Lower wt S d (f j)) : Lower wt S d (∏ j ∈ s, f j) :=
  (supported A {i | i ∉ S ∨ wt i < d}).prod_mem h

variable [Fintype I] {a b : ℕ} {i : I} {m : I →₀ ℕ}

theorem Hom.weight_le (hp : Hom wt p a b) (hi : i ∈ p.vars) : wt i + a ≤ b := by
  obtain ⟨m,hm,hi⟩ := (mem_vars_iff_mem_support i).mp hi
  have h : wt i ≤ m i * wt i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp hi))
  rw [← hp m hm]
  exact Nat.add_le_add_right (h.trans (Finset.single_le_sum (f := fun j => m j * wt j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) _

theorem Hom.lower_of_lt (hp : Hom wt p a b) (S : Set I) (h : b < d+a) :
    Lower wt S d p := by
  apply Lower.of_vars
  intro i hi
  have := hp.weight_le hi
  right
  omega

-- A variable of full weight can only occur as its own linear monomial.
theorem Hom.single_of_ge (hp : Hom wt p a b) (hpos : ∀ j, 0 < wt j)
    (hm : m ∈ p.support) (hi : i ∈ m.support) (hge : b ≤ wt i + a) :
    m = Finsupp.single i 1 ∧ wt i + a = b := by
  have hsum := hp m hm
  have hpart := Finset.add_sum_erase Finset.univ (fun j => m j * wt j) (Finset.mem_univ i)
  have hle : wt i ≤ m i * wt i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp hi))
  refine ⟨?_,by omega⟩
  ext j
  by_cases he : j = i
  · subst j
    rw [Finsupp.single_eq_same]
    apply Nat.eq_of_mul_eq_mul_right (hpos i)
    rw [one_mul]
    omega
  rw [Finsupp.single_eq_of_ne he]
  have hj := Finset.single_le_sum (f := fun j => m j * wt j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨he,Finset.mem_univ j⟩)
  have hz : m j * wt j = 0 := by omega
  exact (Nat.mul_eq_zero.mp hz).resolve_right (hpos j).ne'

theorem Hom.lower_of_coeff (hp : Hom wt p a b) (hpos : ∀ j, 0 < wt j)
    (S : Set I) (hz : ∀ i ∈ S, wt i + a = b → p.coeff (Finsupp.single i 1) = 0) :
    Lower wt S (b-a) p := by
  apply Lower.of_vars
  intro i hi
  by_cases hS : i ∈ S
  · right
    by_contra! hge
    obtain ⟨m,hm,hi⟩ := (mem_vars_iff_mem_support i).mp hi
    obtain ⟨rfl,he⟩ := hp.single_of_ge hpos hm hi (by omega)
    exact mem_support_iff.mp hm (hz i hS he)
  · exact Or.inl hS

end TC
