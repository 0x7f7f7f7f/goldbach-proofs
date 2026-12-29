import Conjectures.LanglandsBridges.TenParameterContactChart.BasicTail
import Conjectures.LanglandsBridges.TenParameterContactChart.HomInduction
import Conjectures.LanglandsBridges.TenParameterContactChart.Retraction

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Prepare

variable {R : Type} [CommRing R] {wt : I → ℕ} {p q Z : A R} {n k : ℕ}

-- Parameter coefficients have no moving variables, even when a moving
-- variable happens to have the prescribed weight.
structure Good (wt : I → ℕ) (n : ℕ) (p : A R) : Prop where
  hom : Hom wt p 0 n
  base : Lower wt (Set.range (Sum.inr : Fin 57 → I)) 0 p

theorem Good.no_v (hp : Good wt n p) (i : Fin 57) : Sum.inr i ∉ p.vars := by
  intro hi
  rcases hp.base.vars hi with h|h
  · exact h ⟨i,rfl⟩
  · omega

theorem Good.zero (wt : I → ℕ) (n : ℕ) : Good wt n (0 : A R) :=
  ⟨Hom.zero _ _ _,Lower.zero _ _ _⟩

theorem Good.const (wt : I → ℕ) (r : R) : Good wt 0 (C r) :=
  ⟨Hom.C _ _ _,Lower.C _ _ _ _⟩

theorem Good.intCast (wt : I → ℕ) (r : ℤ) : Good wt 0 (r : A R) := by
  simpa only [map_intCast] using Good.const wt (r : R)

theorem Good.param (wt : I → ℕ) (i : Fin 128) :
    Good wt (wt (.inl i)) (X (Sum.inl i) : A R) :=
  ⟨Hom.X _ _,Lower.X (Or.inl (by simp))⟩

theorem Good.add (hp : Good wt n p) (hq : Good wt n q) : Good wt n (p+q) :=
  ⟨hp.hom.add hq.hom,hp.base.add hq.base⟩

theorem Good.neg (hp : Good wt n p) : Good wt n (-p) := ⟨hp.hom.neg,hp.base.neg⟩

theorem Good.mul (hp : Good wt n p) (hq : Good wt k q) : Good wt (n+k) (p*q) :=
  ⟨by simpa only [Nat.add_zero] using hp.hom.mul hq.hom,hp.base.mul hq.base⟩

theorem Good.pow (hp : Good wt n p) (k : ℕ) : Good wt (k*n) (p^k) :=
  ⟨by simpa only [Nat.mul_zero] using hp.hom.pow k,hp.base.pow _⟩

abbrev baseIndex : Fin 128 → I := Sum.inl

theorem Good.erase (hp : Good wt n p) (hpos : 0 < n) :
    bind₁ (Split.drop baseIndex) p = 0 := by
  change aeval (Split.drop baseIndex : I → A R) p = _
  rw [aeval_eq_constantCoeff_of_vars,hp.hom.constant_zero hpos.ne,map_zero]
  intro j hj
  cases j with
  | inl i => exact Split.drop_hit baseIndex i
  | inr i => exact False.elim (hp.no_v i hj)

theorem Good.fixed (hp : Good wt 0 p) (hw : ∀ i, 0 < wt i) :
    bind₁ (Split.drop baseIndex) p = p := by
  have h : Lower wt Set.univ 0 p := by
    apply Lower.of_vars
    intro i hi
    have := hp.hom.weight_le hi
    have := hw i
    omega
  rw [h.bind_eq (G := X) (by simp),bind₁_X_left]
  rfl

def deg (j : Fin 10) : ℕ := 30 - (6*a j + 10*b j)

theorem deg_eq : ∀ j, deg j + (6*a j + 10*b j) = 30 := by decide +kernel

theorem deg_pos : ∀ j, 0 < deg j := by decide +kernel

private theorem index_exists (u v : ℕ) (hu : u < 4) (he : 6*u + 10*v < 30) :
    ∃ j : Fin 10, a j = u ∧ b j = v := by
  have h : ∀ i : Fin 4, ∀ k : Fin 3, 6*i.val + 10*k.val < 30 →
      ∃ j : Fin 10, a j = i.val ∧ b j = k.val := by decide +kernel
  exact h ⟨u,hu⟩ ⟨v,by omega⟩ he

def SumForm (wt : I → ℕ) (Z p : A R) : Prop :=
  ∃ q : Fin 10 → A R, (∀ j, Good wt (deg j) (q j)) ∧
    p = ∑ j, q j * Z ^ a j * X yi ^ b j

theorem SumForm.zero (wt : I → ℕ) (Z : A R) : SumForm wt Z 0 :=
  ⟨fun _ => 0,fun _ => Good.zero _ _,by simp⟩

theorem SumForm.add (hp : SumForm wt Z p) (hq : SumForm wt Z q) : SumForm wt Z (p+q) := by
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨v,hv,rfl⟩ := hq
  exact ⟨fun j => u j + v j,fun j => (hu j).add (hv j),
    by simp only [add_mul,Finset.sum_add_distrib]⟩

theorem SumForm.sum {J : Type} (s : Finset J) {f : J → A R}
    (h : ∀ j ∈ s, SumForm wt Z (f j)) : SumForm wt Z (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact SumForm.zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem SumForm.term (Z : A R) (hp : Good wt n p) (hn : 0 < n)
    (u v : ℕ) (hu : u < 4) (he : n + 6*u + 10*v = 30) :
    SumForm wt Z (p * Z^u * X yi^v) := by
  obtain ⟨i,rfl,rfl⟩ := index_exists u v hu (by omega)
  refine ⟨Pi.single i p,?_,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same,show deg i = n by unfold deg; omega]
      exact hp
    rw [Pi.single_eq_of_ne hj]
    exact Good.zero _ _
  simp [Pi.single_apply,ite_mul]

-- Before translating x, one further coefficient of weight six is possible.
def Raw (wt : I → ℕ) (p : A R) : Prop :=
  ∃ c : A R, Good wt 6 c ∧ SumForm wt (X xi) (p - c * X xi^4)

theorem Raw.zero (wt : I → ℕ) : Raw wt (0 : A R) :=
  ⟨0,Good.zero _ _,by simpa using SumForm.zero wt (X xi : A R)⟩

theorem Raw.add (hp : Raw wt p) (hq : Raw wt q) : Raw wt (p+q) := by
  obtain ⟨c,hc,he⟩ := hp
  obtain ⟨d,hd,hf⟩ := hq
  refine ⟨c+d,hc.add hd,?_⟩
  rw [add_mul,add_sub_add_comm]
  exact he.add hf

theorem Raw.term (hp : Good wt n p) (hn : 0 < n)
    (u v : ℕ) (he : n + 6*u + 10*v = 30) : Raw wt (p * X xi^u * X yi^v) := by
  by_cases hu : u < 4
  · refine ⟨0,Good.zero _ _,?_⟩
    rw [zero_mul,sub_zero]
    exact SumForm.term _ hp hn _ _ hu he
  obtain rfl : v = 0 := by omega
  obtain rfl : u = 4 := by omega
  obtain rfl : n = 6 := by omega
  exact ⟨p,hp,by simpa using SumForm.zero wt (X xi : A R)⟩

end TC.Prepare
