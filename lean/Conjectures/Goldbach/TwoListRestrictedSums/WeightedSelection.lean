import Conjectures.Goldbach.TwoListRestrictedSums.ReciprocalSelection
import Conjectures.Goldbach.TwoListRestrictedSums.PairMomentAffine

/-!
列表上的多元插值只需要一个逐坐标极大的非零单项式。
加权最高层允许两个相邻顶点使用不同次数。
-/

open Finset MvPolynomial TwoListRestrictedSumsReciprocalSelection
noncomputable section
namespace TwoListRestrictedSumsWeightedSelection

variable {V F : Type} [Field F]

/-- 其他单项式各缺少至少一个坐标的次数，因而能单独读出这一项。 -/
theorem grid_read [Fintype V] [DecidableEq V] (p : MvPolynomial V F)
    (d : V →₀ ℕ)
    (h : ∀ a ∈ p.support, a ≠ d → ∃ i, a i < d i)
    (S : V → Finset F) (hs : ∀ i, d i < (S i).card) :
    (∑ x : ∀ i, S i, (∏ i, TwoListRestrictedSumsPairMoment.lagWeight (S i) (d i) (x i)) *
      eval (fun i => (x i : F)) p) = p.coeff d := by
  classical
  have term (a : V →₀ ℕ) :
      (∑ x : ∀ i, S i, (∏ i, TwoListRestrictedSumsPairMoment.lagWeight (S i) (d i) (x i)) *
        (p.coeff a * ∏ i, (x i : F) ^ a i)) =
        p.coeff a * ∏ i, ∑ t : S i, TwoListRestrictedSumsPairMoment.lagWeight (S i) (d i) t * (t : F) ^ a i := by
    rw [Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [prod_mul_distrib, mul_left_comm]
  have read (i : V) (k : ℕ) (hk : k ≤ d i) :
      (∑ t : S i, TwoListRestrictedSumsPairMoment.lagWeight (S i) (d i) t * (t : F) ^ k) =
        if d i = k then 1 else 0 := by
    have ht := TwoListRestrictedSumsPairMoment.lag_read (S i) (d i) (Polynomial.X ^ k : Polynomial F)
      (by rw [Polynomial.natDegree_X_pow]; exact hk.trans_lt (hs i))
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] using ht
  simp_rw [eval_eq', mul_sum]
  rw [sum_comm]
  simp_rw [term]
  rw [sum_eq_single d]
  · rw [prod_eq_one (fun i _ => (read i _ le_rfl).trans (ite_eq_left rfl)), mul_one]
  · intro a ha hne
    obtain ⟨i,hi⟩ := h a ha hne
    rw [prod_eq_zero (mem_univ i) (by rw [read i _ hi.le, ite_eq_right hi.ne']), mul_zero]
  · intro hn
    have hc : p.coeff d = 0 := by simpa only [mem_support_iff,not_not] using hn
    rw [hc,zero_mul]

theorem read_coefficient [Fintype V] [DecidableEq V] (p : MvPolynomial V F)
    (d : V →₀ ℕ) (_hd : p.coeff d ≠ 0)
    (h : ∀ a ∈ p.support, a ≠ d → ∃ i, a i < d i)
    (S : V → Finset F) (hs : ∀ i, d i < (S i).card) :
    (∑ x : ∀ i, S i, (∏ i, TwoListRestrictedSumsPairMoment.lagWeight (S i) (d i) (x i)) *
      eval (fun i => (x i : F)) p) = p.coeff d :=
  grid_read p d h S hs

theorem maximal [Finite V] (p : MvPolynomial V F) (d : V →₀ ℕ) (hd : p.coeff d ≠ 0)
    (h : ∀ a ∈ p.support, a ≠ d → ∃ i, a i < d i)
    (S : V → Finset F) (hs : ∀ i, d i < (S i).card) :
    ∃ x : V → F, (∀ i, x i ∈ S i) ∧ eval x p ≠ 0 := by
  classical
  let _ := Fintype.ofFinite V
  by_contra! hn
  apply hd
  rw [← read_coefficient p d hd h S hs]
  exact sum_eq_zero fun x _ => by rw [hn _ (fun i => (x i).property), mul_zero]

theorem weighted [Finite V] (ω : V → ℤ) (hw : ∀ i, 0 < ω i)
    (p : MvPolynomial V F) (d : V →₀ ℕ) (hd : p.coeff d ≠ 0)
    (h : ∀ a, Finsupp.weight ω d < Finsupp.weight ω a → p.coeff a = 0)
    (S : V → Finset F) (hs : ∀ i, d i < (S i).card) :
    ∃ x : V → F, (∀ i, x i ∈ S i) ∧ eval x p ≠ 0 := by
  classical
  let _ := Fintype.ofFinite V
  refine maximal p d hd ?_ S hs
  intro a ha hne
  by_contra! hn
  have ht : ∃ i, d i < a i := by
    by_contra! hk
    exact hne (Finsupp.ext fun i => le_antisymm (hk i) (hn i))
  apply (mem_support_iff.mp ha) (h _ ?_)
  have ht' (v : V →₀ ℕ) : Finsupp.weight ω v = ∑ i, (v i : ℤ) * ω i := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp only [nsmul_eq_mul]
  rw [ht', ht']
  obtain ⟨i,hi⟩ := ht
  exact sum_lt_sum (fun j _ => by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn j) (hw j).le)
    ⟨i, mem_univ _, by
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) (hw i)⟩

/-- 两个多项式在最高权层一致。允许负上界，以描述恒为零的矩阵元。 -/
structure Principal (ω : V → ℤ) (k : ℤ) (p q : MvPolynomial V F) : Prop where
  left : ∀ a, k < Finsupp.weight ω a → p.coeff a = 0
  right : ∀ a, k < Finsupp.weight ω a → q.coeff a = 0
  same : ∀ a, Finsupp.weight ω a = k → p.coeff a = q.coeff a

variable {ω : V → ℤ} {k l : ℤ} {p q r s : MvPolynomial V F}

theorem Principal.zero (ω : V → ℤ) (k : ℤ) :
    Principal ω k (0 : MvPolynomial V F) 0 :=
  ⟨by simp, by simp, fun _ _ => rfl⟩

theorem Principal.const (ω : V → ℤ) (x : F) :
    Principal ω 0 (C x) (C x) := by
  classical
  have h (a : V →₀ ℕ) (ha : (0:ℤ) < Finsupp.weight ω a) :
      (C x).coeff a = 0 := by
    rw [coeff_C, ite_eq_right]
    rintro rfl
    simp at ha
  exact ⟨h,h,fun _ _ => rfl⟩

theorem Principal.one (ω : V → ℤ) : Principal ω 0 (1 : MvPolynomial V F) 1 := by
  simpa using Principal.const ω (1 : F)

theorem Principal.var (ω : V → ℤ) (i : V) :
    Principal ω (ω i) (X i : MvPolynomial V F) (X i) := by
  classical
  have h (a : V →₀ ℕ) (ha : ω i < Finsupp.weight ω a) :
      (X i : MvPolynomial V F).coeff a = 0 := by
    rw [coeff_X, ite_eq_right]
    rintro rfl
    simp [Finsupp.weight_single] at ha
  exact ⟨h,h,fun _ _ => rfl⟩

theorem Principal.lower (h : Principal ω k p q) (hk : k < l) :
    Principal ω l p 0 :=
  ⟨fun a ha => h.left a (hk.trans ha), by simp, fun a ha => by
    rw [h.left _ (by omega)]; rfl⟩

theorem Principal.neg (h : Principal ω k p q) : Principal ω k (-p) (-q) :=
  ⟨fun a ha => by rw [coeff_neg, h.left a ha, neg_zero],
   fun a ha => by rw [coeff_neg, h.right a ha, neg_zero],
   fun a ha => by rw [coeff_neg, coeff_neg, h.same a ha]⟩

theorem Principal.add (h : Principal ω k p q) (g : Principal ω k r s) :
    Principal ω k (p+r) (q+s) :=
  ⟨fun a ha => by
     change p.coeff a + r.coeff a = 0
     rw [h.left a ha, g.left a ha, add_zero],
   fun a ha => by
     change q.coeff a + s.coeff a = 0
     rw [h.right a ha, g.right a ha, add_zero],
   fun a ha => by
     change p.coeff a + r.coeff a = q.coeff a + s.coeff a
     rw [h.same a ha, g.same a ha]⟩

theorem Principal.mul (h : Principal ω k p q) (g : Principal ω l r s) :
    Principal ω (k+l) (p*r) (q*s) := by
  classical
  have split (a : V →₀ ℕ) (t : (V →₀ ℕ) × (V →₀ ℕ)) (ht : t ∈ antidiagonal a) :
      Finsupp.weight ω t.1 + Finsupp.weight ω t.2 = Finsupp.weight ω a := by
    rw [← map_add, mem_antidiagonal.mp ht]
  constructor
  · intro a ha
    rw [coeff_mul]
    apply sum_eq_zero
    intro t ht
    have := split a t ht
    by_cases hk : k < Finsupp.weight ω t.1
    · rw [h.left _ hk, zero_mul]
    · rw [g.left _ (by omega), mul_zero]
  · intro a ha
    rw [coeff_mul]
    apply sum_eq_zero
    intro t ht
    have := split a t ht
    by_cases hk : k < Finsupp.weight ω t.1
    · rw [h.right _ hk, zero_mul]
    · rw [g.right _ (by omega), mul_zero]
  · intro a ha
    rw [coeff_mul, coeff_mul]
    refine sum_congr rfl fun t ht => ?_
    have := split a t ht
    rcases lt_trichotomy k (Finsupp.weight ω t.1) with hk | hk | hk
    · rw [h.left _ hk, h.right _ hk, zero_mul, zero_mul]
    · rw [h.same _ hk.symm, g.same _ (by omega)]
    · have hl : l < Finsupp.weight ω t.2 := by omega
      rw [g.left _ hl, g.right _ hl, mul_zero, mul_zero]

theorem Principal.sum {I : Type} (s : Finset I) (p q : I → MvPolynomial V F)
    (h : ∀ i ∈ s, Principal ω k (p i) (q i)) :
    Principal ω k (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Principal.zero (F := F) ω k
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Principal.prod {I : Type} (s : Finset I) (d : I → ℤ) (p q : I → MvPolynomial V F)
    (h : ∀ i ∈ s, Principal ω (d i) (p i) (q i)) :
    Principal ω (∑ i ∈ s, d i) (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Principal.one (F := F) ω
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

/-- 若每个矩阵元的权上界等于行标与列标之差，各排列有相同的总预算。 -/
theorem Principal.det {I : Type} [Fintype I] [DecidableEq I] (u v : I → ℤ)
    (A B : Matrix I I (MvPolynomial V F)) (h : ∀ i j, Principal ω (u i - v j) (A i j) (B i j)) :
    Principal ω ((∑ i, u i) - ∑ i, v i) A.det B.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  apply Principal.sum
  intro σ _
  have hp := Principal.prod univ (fun i => u (σ i) - v i) (fun i => A (σ i) i)
    (fun i => B (σ i) i) (fun i _ => h _ _)
  rw [sum_sub_distrib, Equiv.sum_comp σ u] at hp
  have hc := Principal.const ω ((Equiv.Perm.sign σ : ℤ) : F)
  rw [map_intCast] at hc
  simpa only [zero_add] using hc.mul hp

/-- 同一对互补指数预算可相加，也可用同一个标量倍乘。 -/
def Mirror (d : V →₀ ℕ) (p q : MvPolynomial V F) : Prop :=
  Dual (fun _ => 1) d p q

variable {d : V →₀ ℕ}

theorem Mirror.single (a b : V →₀ ℕ) (c : F) :
    Mirror (a+b) (monomial a c) (monomial b c) := by
  refine ⟨Unit, inferInstance, fun _ => a, fun _ => b, fun _ => c, fun _ => rfl, ?_, ?_⟩
  · simp
  · have ht : scale (fun _ : V => (1 : F)) b = 1 := by simp [scale, Finsupp.prod]
    simp [ht]

theorem Mirror.zero (d : V →₀ ℕ) : Mirror d (0 : MvPolynomial V F) 0 := by
  simpa using Mirror.single d 0 (0 : F)

theorem Mirror.const (c : F) : Mirror 0 (C c : MvPolynomial V F) (C c) := by
  simpa [monomial_zero'] using Mirror.single (V := V) 0 0 c

theorem Mirror.top (i : V) :
    Mirror (Finsupp.single i 1) (1 : MvPolynomial V F) (X i) := by
  simpa [monomial_zero', X] using Mirror.single 0 (Finsupp.single i 1) (1 : F)

theorem Mirror.low (i : V) :
    Mirror (Finsupp.single i 1) (X i : MvPolynomial V F) 1 := by
  simpa [monomial_zero', X] using Mirror.single (Finsupp.single i 1) 0 (1 : F)

theorem Mirror.add (h : Mirror d p q) (g : Mirror d r s) : Mirror d (p+r) (q+s) := by
  obtain ⟨I,fi,a,b,u,hab,rfl,rfl⟩ := h
  obtain ⟨J,fj,c,e,v,hce,rfl,rfl⟩ := g
  refine ⟨I ⊕ J, inferInstance, Sum.elim a c, Sum.elim b e, Sum.elim u v, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact hab i
    · exact hce j
  · rw [Fintype.sum_sum_type]; rfl
  · rw [Fintype.sum_sum_type]; rfl

theorem Mirror.scale_by (c : F) (h : Mirror d p q) : Mirror d (C c*p) (C c*q) := by
  have hg := Dual.mul (Mirror.const (V := V) c) h
  rw [zero_add] at hg
  exact hg

theorem Mirror.neg (h : Mirror d p q) : Mirror d (-p) (-q) := by
  simpa using h.scale_by (-1)

theorem Mirror.prod {I : Type} (s : Finset I) (t : I → V →₀ ℕ) (p q : I → MvPolynomial V F)
    (h : ∀ i ∈ s, Mirror (t i) (p i) (q i)) :
    Mirror (∑ i ∈ s, t i) (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Mirror.const (V := V) (1 : F)
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    exact Dual.mul (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Mirror.sum {I : Type} (s : Finset I) (p q : I → MvPolynomial V F)
    (h : ∀ i ∈ s, Mirror d (p i) (q i)) :
    Mirror d (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Mirror.zero (F := F) d
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Mirror.det {I : Type} [Fintype I] [DecidableEq I] (t : I → V →₀ ℕ)
    (A B : Matrix I I (MvPolynomial V F)) (h : ∀ i j, Mirror (t i) (A i j) (B i j)) :
    Mirror (∑ i, t i) A.det B.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  apply Mirror.sum
  intro σ _
  have hp := Mirror.prod univ (fun i => t (σ i)) (fun i => A (σ i) i) (fun i => B (σ i) i)
    (fun i _ => h _ _)
  rw [Equiv.sum_comp σ t] at hp
  have hc := hp.scale_by ((Equiv.Perm.sign σ : ℤ) : F)
  rw [map_intCast] at hc
  exact hc

/-- 有权重的互补证书，可按边批量拼接。 -/
def Certified (ω : V → ℤ) (d : V →₀ ℕ) (p : MvPolynomial V F) : Prop :=
  ∃ f g, Mirror d f g ∧ f ≠ 0 ∧ Principal ω (Finsupp.weight ω d) p (f*g)

theorem Certified.prod {I : Type} (s : Finset I) (t : I → V →₀ ℕ) (p : I → MvPolynomial V F)
    (h : ∀ i ∈ s, Certified ω (t i) (p i)) :
    Certified ω (∑ i ∈ s, t i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, prod_empty]
    refine ⟨1,1,by simpa using Mirror.const (V := V) (1:F),one_ne_zero,?_⟩
    simpa using Principal.one (F := F) ω
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    obtain ⟨a,b,he,hn,hp⟩ := h i (mem_insert_self _ _)
    obtain ⟨c,e,hf,hm,hq⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    exact ⟨a*c,b*e,Dual.mul he hf,mul_ne_zero hn hm,by rw [map_add,mul_mul_mul_comm]; exact hp.mul hq⟩

theorem Certified.select [LinearOrder F] [IsStrictOrderedRing F] [Finite V]
    (h : Certified ω d p) (hw : ∀ i, 0 < ω i)
    (S : V → Finset F) (hs : ∀ i, d i < (S i).card) :
    ∃ x : V → F, (∀ i, x i ∈ S i) ∧ eval x p ≠ 0 := by
  obtain ⟨f,g,he,hn,hp⟩ := h
  refine weighted ω hw p d ?_ hp.left S hs
  rw [hp.same d rfl]
  exact (Dual.coeff_pos he (fun _ => one_pos) hn).ne'

/-- 实际系数可在另一域中。只需最高权层来自同一个有序域。 -/
theorem lift_selection [Finite V] {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (φ : K →+* F) {g : MvPolynomial V K}
    (hc : Certified ω d g) (hp : Principal ω (Finsupp.weight ω d) p (MvPolynomial.map φ g))
    (hw : ∀ i, 0 < ω i) (S : V → Finset F) (hs : ∀ i, d i < (S i).card) :
    ∃ x : V → F, (∀ i, x i ∈ S i) ∧ eval x p ≠ 0 := by
  obtain ⟨a,b,he,hn,hg⟩ := hc
  refine weighted ω hw p d ?_ hp.left S hs
  rw [hp.same d rfl, coeff_map, hg.same d rfl]
  exact (map_ne_zero_iff φ φ.injective).mpr (Dual.coeff_pos he (fun _ => one_pos) hn).ne'

end TwoListRestrictedSumsWeightedSelection
