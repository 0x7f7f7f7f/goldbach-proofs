import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Jets
import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Bounds
import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Dominant

noncomputable section
open scoped Classical
open PowerSeries
namespace WJS.Data

variable (D : Data) {k : Type} [Field k] (l : D.H → ℤ) (A : D.J → PowerSeries k)

def active (n : ℕ) (i : D.I) := (n : ℤ) < D.deg l (D.a i)
def stratum (M : ℕ) : Set (Grid M D.I → k) :=
  {x | (∀ w : Grid M D.I, ¬D.active l w.1.val w.2 → x w = 0) ∧
       ∀ i : D.I, (X : PowerSeries k) ^ (D.deg l (D.a i)).toNat ∣ D.value A x i}

def K (n : ℕ) : Set (D.I → k) :=
  {u | (∀ i, ¬D.active l n i → u i = 0) ∧ ∀ i, D.active l n i → D.test A u i = 0}

def block (n : ℕ) : Endo D.I k where
  toFun u i := if D.active l n i then D.test A u i else u i
  map_add' u v := by
    funext i
    by_cases h : D.active l n i <;> simp [h,test,add_mul,Finset.sum_add_distrib]
  map_smul' c u := by
    funext i
    by_cases h : D.active l n i <;> simp [h,test,mul_assoc,Finset.mul_sum,mul_add]

lemma block_apply (n : ℕ) (u : D.I → k) (i : D.I) : D.block l A n u i =
    if D.active l n i then D.test A u i else u i := rfl

lemma K_eq (n : ℕ) : D.K l A n = (LinearMap.ker (D.block l A n) : Set (D.I → k)) := by
  ext u
  change _ ↔ u ∈ LinearMap.ker (D.block l A n)
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    funext i
    rw [block_apply,Pi.zero_apply]
    split
    · exact h.2 i (by assumption)
    · exact h.1 i (by assumption)
  · intro h
    constructor
    · intro i hi
      have he := congrFun h i
      rwa [block_apply,ite_eq_right hi,Pi.zero_apply] at he
    · intro i hi
      have he := congrFun h i
      rwa [block_apply,ite_eq_left hi,Pi.zero_apply] at he

lemma rank_eq (n : ℕ) :
    Module.finrank k ↥(Submodule.span k (D.K l A n)) = nullity (D.block l A n) := by
  rw [K_eq,Submodule.span_eq]
  rfl

def rhs (M n : ℕ) (x : Grid M D.I → k) (i : D.I) :=
  if D.active l n i then -coeff n (D.value A x i) else 0

lemma regular_rhs (M n : ℕ) : Regular (D.rhs l A M n) := by
  intro i
  by_cases h : D.active l n i
  · simpa only [rhs,ite_eq_left h] using (D.value_ps (M := M) A i n).neg
  · simpa only [rhs,ite_eq_right h] using (poly_const (U := Grid M D.I) (0 : k))

variable {M : ℕ}
lemma first (law : D.Jacobi) (hM : 2 ≤ M) (hl : ∀ q, 0 ≤ D.deg l (D.e q))
    (hA : ∀ j, coeff 0 (A j) ≠ 0 ↔ D.ht (D.root j) = 1)
    {x : Grid M D.I → k} (hx : x ∈ D.stratum l A M) : D.firstZero x := by
  let j : Fin M := ⟨0,by omega⟩
  have hz : row x j = 0 := by
    refine D.origin law l hl _ hA (row x j) ?_ ?_
    · intro i hi
      apply hx.1 (j,i)
      simpa [active,j] using hi
    · intro i hi
      have he := X_pow_dvd_iff.mp (hx.2 i) 0 (by omega)
      rw [D.cc_value,D.cc_g _ (show 0 < M by omega)] at he
      exact he
  rintro ⟨b,i⟩ hb
  have hbj : b = j := Fin.ext hb
  subst b
  exact congrFun hz i

lemma zero_value (hA : ∀ j, coeff 0 (A j) ≠ 0 ↔ D.ht (D.root j) = 1)
    {x : Grid M D.I → k} (hx : D.firstZero x) (i : D.I) :
    coeff 0 (D.value A x i) = 0 := by
  rw [D.cc_value,D.cc_g_zero hx,Matrix.vecMul_one]
  by_contra h
  have hh := (hA _).mp h
  rw [root_neg,ht_neg] at hh
  have := D.ht_a i
  omega

lemma block_iff {x : Grid M D.I → k} (hx : D.firstZero x) (j : Fin M) :
    D.block l A j.val (row x j) = D.rhs l A M j.val (cut x j.val) ↔
      (∀ i, ¬D.active l j.val i → x (j,i) = 0) ∧
      ∀ i, D.active l j.val i → coeff j.val (D.value A x i) = 0 := by
  constructor
  · intro h
    constructor
    · intro i hi
      have he := congrFun h i
      rwa [block_apply,rhs,ite_eq_right hi,ite_eq_right hi] at he
    · intro i hi
      have he := congrFun h i
      rw [block_apply,rhs,ite_eq_left hi,ite_eq_left hi] at he
      rw [D.coeff_value A hx,he,add_neg_cancel]
  · intro h
    funext i
    rw [block_apply,rhs]
    by_cases hi : D.active l j.val i
    · rw [ite_eq_left hi,ite_eq_left hi]
      have he := h.2 i hi
      rw [D.coeff_value A hx] at he
      exact eq_neg_of_add_eq_zero_right he
    · rw [ite_eq_right hi,ite_eq_right hi]
      exact h.1 i hi

lemma is_tower (law : D.Jacobi) (hM : 2 ≤ M) (hl : ∀ q, 0 ≤ D.deg l (D.e q))
    (hm : ∀ i, D.deg l (D.a i) ≤ (M : ℤ))
    (hA : ∀ j, coeff 0 (A j) ≠ 0 ↔ D.ht (D.root j) = 1) :
    D.stratum l A M = tower (D.block l A) (D.rhs l A M) := by
  ext x
  constructor
  · intro hx
    have hz := D.first l A law hM hl hA hx
    refine ⟨hz,fun j _ => (D.block_iff l A hz j).mpr ⟨fun i => hx.1 (j,i),?_⟩⟩
    intro i hi
    unfold active at hi
    exact X_pow_dvd_iff.mp (hx.2 i) j.val (by omega)
  · intro hx
    have hz : D.firstZero x := hx.1
    have he (j : Fin M) (hj : 0 < j.val) := (D.block_iff l A hz j).mp (hx.2 j hj)
    constructor
    · rintro ⟨j,i⟩ hi
      by_cases hj : j.val = 0
      · exact hz (j,i) hj
      · exact (he j (by omega)).1 i hi
    · intro i
      apply X_pow_dvd_iff.mpr
      intro n hn
      by_cases h : n = 0
      · subst n; exact D.zero_value A hA hz i
      have := hm i
      let j : Fin M := ⟨n,by omega⟩
      exact (he j (show 0 < n by omega)).2 i (show (n : ℤ) < D.deg l (D.a i) by omega)

lemma terminal (hM : 2 ≤ M) (hmax : ∃ i, D.deg l (D.a i) = (M : ℤ))
    (hA : ∀ j, coeff 0 (A j) ≠ 0 ↔ D.ht (D.root j) = 1) :
    1 ≤ nullity (D.block l A (M-1)) := by
  let S := Finset.univ.filter fun i => D.active l (M-1) i
  obtain ⟨a,ha⟩ := hmax
  have hs : S.Nonempty :=
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,show ((M-1 : ℕ):ℤ) < D.deg l (D.a a) by omega⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S (fun b => D.ht (D.a b)) hs
  let u := fun r : D.I => if r = i then (1:k) else 0
  have hu : u ∈ D.K l A (M-1) := by
    constructor
    · intro j hj
      have hji : j ≠ i := fun h => hj (h.symm ▸ (Finset.mem_filter.mp hi).2)
      exact ite_eq_right hji
    · intro b hb
      have ht := hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
      rw [test,Finset.sum_eq_single i]
      · refine Finset.sum_eq_zero fun s _ => ?_
        by_contra hn
        have h₁ := (hA _).mp (right_ne_zero_of_mul hn)
        have h₂ : D.br (.inr (true,i)) (.inr (false,b)) s ≠ 0 := by
          intro he
          exact hn (by rw [E_apply,he,Int.cast_zero,mul_zero,zero_mul])
        rw [D.br_ht _ _ _ h₂,root_pos,root_neg,ht_add,ht_neg] at h₁
        omega
      · intro r _ hr
        simp [u,hr]
      · simp
  rw [D.K_eq] at hu
  have hn : u ≠ 0 := by intro h; have := congrFun h i; simp [u] at this
  let P := LinearMap.ker (D.block l A (M-1))
  have : Nontrivial P := ⟨⟨⟨u,hu⟩,0,fun h => hn (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

end WJS.Data
