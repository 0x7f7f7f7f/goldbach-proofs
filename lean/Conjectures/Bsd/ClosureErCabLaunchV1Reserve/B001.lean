import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedCompound
import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- OAI.LinearAlgebra.TensorProduct.Induction
section
open scoped TensorProduct
namespace OAI_S2Pin.TensorProduct
variable {R M N: Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]
theorem inductionWithZero {motive: M ⊗[R] N → Prop} (z: M ⊗[R] N)
    (zero: motive 0) (tmul: ∀ x y, motive (x ⊗ₜ[R] y))
    (add: ∀ x y, motive x → motive y → motive (x + y)) : motive z := by
  classical
  by_cases hz: z = 0
  · exact hz.symm ▸ zero
  · exact TensorProduct.inductionOn z tmul add
end OAI_S2Pin.TensorProduct
end
-- OAI.NumberTheory.EllipticRank.Apex.Burke.Draw
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
namespace Draw
open Finset
theorem kernel {Y: Type} [Fintype Y] (v: Y → ℕ) (p: ℕ → ℝ) (nn: ∀ n, 0 ≤ p n)
    (q: Y → ℝ) (qn: ∀ y, 0 ≤ q y) (s: Finset ℕ)
    (h: ∀ k ∈ s, (∑ n ∈ s with k ≤ n, p n) ≤ ∑ y with k ≤ v y, q y) :
    ∃ f: ℕ → Y → ℝ,
      (∀ n y, 0 ≤ f n y) ∧ (∀ n y, f n y ≠ 0 → n ≤ v y) ∧
      (∀ n ∈ s, ∑ y, f n y = p n) ∧ (∀ y, ∑ n ∈ s, f n y ≤ q y) := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨fun _ _ => 0, by simp [qn]⟩
  | @insert k s lt ih =>
    obtain ⟨f,pos,used,frow,col⟩ := ih (fun n hn => by
      simpa [filter_insert, (lt n hn).not_ge] using h n (mem_insert_of_mem hn))
    let rem (y: Y) := if k ≤ v y then q y - ∑ n ∈ s, f n y else 0
    let total := ∑ y, rem y
    have rem_bound y: rem y ∈ Set.Icc (0: ℝ) (q y - ∑ n ∈ s, f n y) := by
      simp only [rem,Set.mem_Icc]; split <;> simp [col]
    have ne n (hn: n ∈ s) : n ≠ k := (lt n hn).ne'
    have nk: k ∉ s := fun hh => (ne k hh) rfl
    have total_ge: p k ≤ total := by
      simp only [total,rem,←sum_filter,sum_sub_distrib]
      rw [le_sub_iff_add_le,sum_comm]
      have hk := h k (mem_insert_self ..)
      rw [filter_true_of_mem,sum_insert nk] at hk
      · apply le_trans _ hk
        gcongr with n hn
        rw [←frow _ hn]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => pos _ _
      · simp; exact fun _ hn => (lt _ hn).le
    let a := p k / total
    have tn := (nn k).trans total_ge
    have an: 0 ≤ a := div_nonneg (nn k) tn
    have au: a ≤ 1 := by
      by_cases ht: total = 0
      · simp [a,ht]
      exact (div_le_one (lt_of_le_of_ne tn (Ne.symm ht))).mpr total_ge
    refine ⟨fun n y => if n=k then a*rem y else f n y, ?_,?_,?_,?_⟩ <;> dsimp only
    · intro n y; split
      · exact mul_nonneg an (rem_bound y).1
      · exact pos _ _
    · intro n y; split
      · intro h
        subst n; contrapose! h
        simp [rem,h.not_ge]
      · exact used _ _
    · intro n hn; rcases mem_insert.mp hn with rfl | hn
      · simp only [↓reduceIte,←mul_sum]
        change a*total = p n
        by_cases ht: total = 0
        · have hz: p n = 0 := le_antisymm (total_ge.trans ht.le) (nn n)
          rw [ht,mul_zero,hz]
        exact div_mul_cancel₀ _ ht
      · simpa [ne n hn] using frow n hn
    · intro y
      rw [sum_insert nk, ite_eq_left rfl, sum_congr rfl (fun n hn => ite_eq_right (ne n hn))]
      rw [←le_sub_iff_add_le]
      exact le_trans (mul_le_of_le_one_left (rem_bound y).1
        au) (rem_bound y).2
theorem dominate {I: Type} [Fintype I] {Y: I → Type} [∀ i, Fintype (Y i)]
    (v: ∀ i, Y i → ℕ)
    (p: I → ℕ → ℝ) (pn: ∀ i n, 0 ≤ p i n)
    (q: ∀ i, Y i → ℝ) (qn: ∀ i y, 0 ≤ q i y)
    (f: (I → ℕ) → ℝ) (mono: Monotone f) (nn: ∀ z, 0 ≤ f z)
    (s: I → Finset ℕ)
    (h: ∀ i, ∀ k ∈ s i, (∑ n ∈ s i with k ≤ n, p i n) ≤ ∑ y with k ≤ v i y, q i y)
    {t: Finset (I → ℕ)} (ht: ∀ z ∈ t, ∀ i, z i ∈ s i) :
    (∑ z ∈ t, (∏ i, p i (z i)) * f z) ≤
      ∑ y: ∀ i, Y i, (∏ i, q i (y i)) * f (fun i => v i (y i)) := by
  choose a pos use' rows cols using fun i => kernel (v i) (p i) (pn i)
    (q i) (qn i) (s i) (h i)
  calc
    _ = ∑ z ∈ t, ∑ y: ∀ i, Y i, (∏ i, a i (z i) (y i)) * f z := by
      refine sum_congr rfl fun z hz => ?_
      rw [←sum_mul, ← Fintype.prod_sum (fun i => a i (z i)),
          prod_congr rfl (fun i _ => rows i _ (ht _ hz i))]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum; intro y _
      calc
        _ ≤ (∑ z ∈ t, ∏ i, a i (z i) (y i)) * f (fun i => v i (y i)) := by
          rw [sum_mul]; apply sum_le_sum; intro z _
          by_cases he: ∏ i, a i (z i) (y i) = 0
          · simp [he]
          exact mul_le_mul_of_nonneg_left (mono fun i => use' _ _ _
            (prod_ne_zero_iff.mp he _ (mem_univ i))) (prod_nonneg fun _ _ => pos ..)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (nn _)
          refine le_trans ?_ (prod_le_prod₀
            (fun i _ => sum_nonneg fun _ _ => pos ..) (fun i _ => cols i (y i)))
          rw [prod_univ_sum]
          exact sum_le_sum_of_subset_of_nonneg
            (fun z hz => Fintype.mem_piFinset.mpr (ht z hz))
            (fun _ _ _ => prod_nonneg fun _ _ => pos ..)
end Draw
end OAI.NumberTheory.EllipticRank.Apex
end
end
-- OAI.NumberTheory.EllipticRank.Apex.Burke.Mean
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
structure Die (X: Type) where
  w: X → ℝ
  nn: ∀ x, 0 ≤ w x
  total: HasSum w 1
theorem Die.ext {X: Type} {x y: Die X}
    (h0: x.w = y.w) : x = y := by
  cases x
  cases y
  simp_all
namespace Die
variable {X Y I: Type}
def Mean (p: Die X) (f: X → ℝ) (a: ℝ) : Prop :=
  HasSum (fun x => p.w x * f x) a
def avg (p: Die X) (f: X → ℝ) : ℝ := ∑' x, p.w x * f x
variable {p: Die X} {f g: X → ℝ} {a b: ℝ}
theorem mean_const (p: Die X) (a: ℝ) : p.Mean (fun _ => a) a := by
  simpa [Mean] using p.total.mul_right a
namespace Mean
theorem eq (hf: p.Mean f a) : p.avg f = a := HasSum.tsum_eq hf
theorem add (hf: p.Mean f a) (hg: p.Mean g b) :
    p.Mean (fun x => f x + g x) (a+b) := by
  simpa [Mean,mul_add] using HasSum.add hf hg
theorem sub (hf: p.Mean f a) (hg: p.Mean g b) :
    p.Mean (fun x => f x - g x) (a-b) := by
  simpa [Mean,mul_sub] using HasSum.sub hf hg
theorem scale (hf: p.Mean f a) (c: ℝ) :
    p.Mean (fun x => c * f x) (c*a) := by
  simpa only [Mean,mul_left_comm c] using HasSum.mul_left c hf
theorem le (hf: p.Mean f a) (hg: p.Mean g b) (h: ∀ x, f x ≤ g x) :
    a ≤ b := by
  exact hasSum_le (fun x => mul_le_mul_of_nonneg_left (h x) (p.nn x)) hf hg
theorem of_le (hf: p.Mean f a) (nn: ∀ x, 0 ≤ g x) (h: ∀ x, g x ≤ f x) :
    p.Mean g (p.avg g) :=
  ((HasSum.summable hf).of_nonneg_of_le
    (fun x => mul_nonneg (p.nn x) (nn x))
    (fun x => mul_le_mul_of_nonneg_left (h x) (p.nn x))).hasSum
theorem sum [Fintype I] {f: I → X → ℝ} {a: I → ℝ}
    (h: ∀ i, p.Mean (f i) (a i)) :
    p.Mean (fun x => ∑ i, f i x) (∑ i, a i) := by
  simp only [Mean,Finset.mul_sum]
  exact hasSum_sum fun i _ => h i
end Mean
theorem pull {q: Die Y} (e: X ≃ Y) (he: ∀ x, p.w x = q.w (e x))
    {g: Y → ℝ} (h: q.Mean g a) : p.Mean (fun x => g (e x)) a := by
  simp only [Mean,he]
  exact e.hasSum_iff.mpr h
theorem hasSum_prod {f: X → ℝ} {g: Y → ℝ} (hf: HasSum f a) (hg: HasSum g b) :
    HasSum (fun z: X × Y => f z.1 * g z.2) (a*b) :=
  hf.mul hg (by
    apply Summable.of_norm
    apply Summable.mul_norm
    · simpa only [Real.norm_eq_abs] using hf.summable.abs
    · simpa only [Real.norm_eq_abs] using hg.summable.abs)
def pair (p: Die X) (q: Die Y) : Die (X × Y) where
  w z := p.w z.1 * q.w z.2
  nn z := mul_nonneg (p.nn _) (q.nn _)
  total := by simpa using hasSum_prod p.total q.total
theorem Mean.pair {g: Y → ℝ} {q: Die Y}
    (hf: p.Mean f a) (hg: q.Mean g b) :
    (p.pair q).Mean (fun z => f z.1 * g z.2) (a*b) := by
  simpa only [Mean,Die.pair,mul_mul_mul_comm (p.w _) (q.w _)]
    using hasSum_prod hf hg
theorem Mean.fst (q: Die Y) (hf: p.Mean f a) :
    (p.pair q).Mean (fun z => f z.1) a := by
  simpa using hf.pair (mean_const q 1)
variable [inst: Fintype I]
def BoxSum (X I: Type) [Fintype I] : Prop :=
  ∀ (f: I → X → ℝ) (a: I → ℝ), (∀ i, HasSum (f i) (a i)) →
    HasSum (fun z: I → X => ∏ i, f i (z i)) (∏ i, a i)
theorem box_sum: BoxSum X I := by
  refine (@Fintype.induction_empty_option (@BoxSum X)) ?_ ?_ ?_ I
  · intro i j _ e ih f a h
    let := Fintype.ofEquiv j e.symm
    have hh := (e.symm.arrowCongr (Equiv.refl X)).hasSum_iff.mpr
      (ih (f ∘ e) (a ∘ e) (fun k => h (e k)))
    simp_rw [←e.prod_comp a,
      ←show ∀ z: j → X, (∏ i, f (e i) (z (e i))) = ∏ k, f k (z k) from
        fun z => e.prod_comp (fun k => f k (z k))]
    exact hh
  · intro f a h; simp
  · intro i _ ih f a h
    simp only [Fintype.prod_option]
    have hh := (Equiv.piOptionEquivProd (β := fun _: Option i => X)).hasSum_iff.mpr
      (hasSum_prod (h none) (ih (f ∘ some) (a ∘ some) fun k => h (some k)))
    exact hh
theorem hasSum_pi {f: I → X → ℝ} {a: I → ℝ} (h: ∀ i, HasSum (f i) (a i)) :
    HasSum (fun z: I → X => ∏ i, f i (z i)) (∏ i, a i) := box_sum f a h
def pi (p: I → Die X) : Die (I → X) where
  w z := ∏ i, (p i).w (z i)
  nn _ := Finset.prod_nonneg fun _ _ => nn ..
  total := by simpa using hasSum_pi fun i => (p i).total
theorem pi_mean {p: I → Die X} {f: I → X → ℝ} {a: I → ℝ}
    (h: ∀ i, (p i).Mean (f i) (a i)) :
    (pi p).Mean (fun z => ∏ i, f i (z i)) (∏ i, a i) := by
  simp only [Mean,pi, ←Finset.prod_mul_distrib]
  exact hasSum_pi (f := fun i x => (p i).w x * f i x) h
theorem at_mean {p: I → Die X} (i: I) (h: (p i).Mean f a) :
    (pi p).Mean (fun z => f (z i)) a := by
  have hf (k: I) : (p k).Mean (fun x => if k=i then f x else 1) (if k=i then a else 1) := by
    split
    · subst k; simpa
    · simpa [*] using mean_const (p k) 1
  simpa using pi_mean hf
theorem at2_mean {p: I → Die X} {i j: I} (ne: i ≠ j)
    (hf: (p i).Mean f a) (hg: (p j).Mean g b) :
    (pi p).Mean (fun z => f (z i) * g (z j)) (a*b) := by
  have h (k: I) : (p k).Mean
      (fun x => (if k=i then f x else 1) * if k=j then g x else 1)
      ((if k=i then a else 1) * if k=j then b else 1) := by
    rcases eq_or_ne k i with rfl | e
    · simpa [ne]
    rcases eq_or_ne k j with rfl | e'
    · simpa [e]
    simpa [e,e'] using mean_const (p k) 1
  have q := pi_mean h
  simp only [Finset.prod_mul_distrib] at q
  simpa using q
end Die
end OAI.NumberTheory.EllipticRank.Apex
end
end
-- OAI.NumberTheory.EllipticRank.Apex.Burke.Route
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
namespace Burke
structure Route (l m n: ℕ) where
  x: Fin l → Fin n → Prop
  y: Fin l → Fin m → Prop
  xchain {i j i' j'} : x i j → x i' j' → i ≤ i' → j ≤ j' → i=i' ∧ j=j'
  ychain {i k i' k'} : y i k → y i' k' → i ≤ i' → k' ≤ k → i=i' ∧ k=k'
  closed {i k i'} : y i k → i' ≤ i → ∃ k', y i' k'
  link {i j} : x i j → ∃ k, y i k
variable {l m n: ℕ}
variable {x: Fin l → Fin n → ℕ} {y: Fin l → Fin m → ℕ}
def Route.marks (r: Route l m n) :=
  ∑ i, ∑ j, if r.x i j then (1:ℕ) else 0
def Packs (x: Fin l → Fin n → ℕ) (y: Fin l → Fin m → ℕ) (a: ℕ) : Prop :=
  ∃ (U: Type) (_: Fintype U) (r: U → Route l m n),
    (∀ i j, (∑ u, if (r u).x i j then 1 else 0) ≤ x i j) ∧
    (∀ i k, (∑ u, if (r u).y i k then 1 else 0) ≤ y i k) ∧
    a = ∑ u, (r u).marks
def bonus (x: Fin l → Fin n → ℕ) (y: Fin l → Fin m → ℕ) : ℕ :=
  sSup {a | Packs x y a}
theorem Packs.le {a} (h: Packs x y a) : a ≤ ∑ i, ∑ j, x i j := by
  obtain ⟨U,_,r,hx,_,rfl⟩ := h
  simp only [Route.marks]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => hx i j
theorem packs_bdd: BddAbove {a | Packs x y a} :=
  ⟨_,fun _ h => Packs.le h⟩
theorem Packs.wins {a} (h: Packs x y a) : a ≤ bonus x y :=
  le_csSup packs_bdd h
theorem win (x: Fin l → Fin n → ℕ) (y: Fin l → Fin m → ℕ) : Packs x y (bonus x y) :=
  Nat.sSup_mem (show {a | Packs x y a}.Nonempty from
    ⟨0,Empty,inferInstance,Empty.elim,by simp⟩) packs_bdd
theorem bonus_mono {x' y'} (hx: x ≤ x') (hy: y ≤ y') :
    bonus x y ≤ bonus x' y' := by
  obtain ⟨U,_,r,rx,ry,e⟩ := win x y
  exact Packs.wins ⟨U,_,r,fun i j => (rx i j).trans (hx i j),
    fun i k => (ry i k).trans (hy i k),e⟩
def unit (j: Fin n) : Route 1 1 n where
  x _ j' := j=j'
  y _ _ := True
  xchain h h' _ _ := ⟨Subsingleton.elim ..,h.symm.trans h'⟩
  ychain _ _ _ _ := ⟨Subsingleton.elim ..,Subsingleton.elim ..⟩
  closed _ _ := ⟨0,trivial⟩
  link _ := ⟨0,trivial⟩
theorem bonus_unit (x: Fin 1 → Fin n → ℕ) (y: Fin 1 → Fin 1 → ℕ)
    (h: ∑ j, x 0 j ≤ y 0 0) : ∑ j, x 0 j ≤ bonus x y := by
  refine Packs.wins ⟨(j: Fin n) × Fin (x 0 j), inferInstance,
    fun u => unit u.1, ?_, ?_, ?_⟩
  · intro i j; rw [Subsingleton.elim i 0,Fintype.sum_sigma]
    rw [Finset.sum_eq_single j]
    · simp [unit]
    · intro _ _ e; simp [unit,e]
    · simp
  · intro i k; rw [Subsingleton.elim i 0,Subsingleton.elim k 0]
    simpa [unit,Fintype.sum_sigma]
  · rw [Fintype.sum_sigma]
    have step (j: Fin n) : (unit j).marks = 1 := by
      unfold Route.marks
      rw [Fin.sum_univ_one, Finset.sum_eq_single j]
      · simp [unit]
      · intro _ _ e; simp [unit,e.symm]
      · simp
    simp [step]
end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end
-- OAI.NumberTheory.EllipticRank.Apex.Lead
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open MvPolynomial Finset
abbrev Weight (σ: Type) := (σ →₀ ℕ) →+ ℤ
variable {σ K: Type} [CommSemiring K]
structure Lead (w: Weight σ) (p: MvPolynomial σ K) (a: σ →₀ ℕ) : Prop where
  one: p.coeff a = 1
  vanish b: b ≠ a → w b ≤ w a → p.coeff b = 0
namespace Lead
variable {w: Weight σ} {p q: MvPolynomial σ K} {a b: σ →₀ ℕ}
lemma lower (h: Lead w p a) {b} (nz: p.coeff b ≠ 0) : w a ≤ w b :=
  le_of_not_gt fun lt => nz (h.vanish _ (ne_of_apply_ne w lt.ne) lt.le)
lemma coeff_match (h: Lead w p a) {b} (le: w b ≤ w a) :
    p.coeff b = (monomial a 1).coeff b := by
  rw [coeff_monomial]
  split
  · subst b; exact h.one
  · exact h.vanish _ (Ne.symm ‹_›) le
lemma mon (w: Weight σ) (a: σ →₀ ℕ) : Lead w (monomial a (1: K)) a :=
  ⟨by simp [coeff_monomial], fun _ ne _ => by rw [coeff_monomial, ite_eq_right (Ne.symm ne)]⟩
lemma mul (hp: Lead w p a) (hq: Lead w q b) : Lead w (p * q) (a + b) := by
  have off (c) (le: w c ≤ w (a+b)) (d: (σ →₀ ℕ) × (σ →₀ ℕ))
      (mem: d ∈ antidiagonal c) (ne: d ≠ (a,b)) :
      p.coeff d.1 * q.coeff d.2 = 0 := by
    rw [← mem_antidiagonal.mp mem, map_add, map_add] at le
    by_contra nz
    have l := hp.lower (left_ne_zero_of_mul nz)
    have r := hq.lower (right_ne_zero_of_mul nz)
    exact ne (Prod.ext (by
      by_contra e; exact left_ne_zero_of_mul nz (hp.vanish _ e (by omega))) (by
      by_contra e; exact right_ne_zero_of_mul nz (hq.vanish _ e (by omega))))
  constructor
  · rw [coeff_mul, sum_eq_single_of_mem (a,b) (by simp) (off _ le_rfl)]
    simp [hp.one, hq.one]
  · intro c ne le
    rw [coeff_mul]
    exact sum_eq_zero fun d mem => off _ le d mem (by
      rintro rfl; exact ne (mem_antidiagonal.mp mem).symm)
lemma prod {ι: Type} (u: Finset ι) {p: ι → MvPolynomial σ K} {a: ι → σ →₀ ℕ}
    (h: ∀ i ∈ u, Lead w (p i) (a i)) :
    Lead w (∏ i ∈ u, p i) (∑ i ∈ u, a i) := by
  induction u using Finset.cons_induction with
  | empty => rw [prod_empty, sum_empty]; exact mon w _
  | cons i u _ ih =>
    rw [prod_cons, sum_cons]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))
end Lead
end OAI.NumberTheory.EllipticRank.Apex
end
end
-- OAI.NumberTheory.EllipticRank.Apex.Pivot
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
namespace Pivot
open Finset Matrix Real
variable {K ι: Type} [Field K]
variable (v: AbsoluteValue K ℝ) (hv: IsNonarchimedean v) (p: ι → ℝ)
def Bound (x: ι → K) (t: ℝ) : Prop :=
  ∀ i, v (x i) ≤ exp (p i - t)
variable {v p}
include hv in
lemma Bound.add {x y: ι → K} {t: ℝ} (hx: Bound v p x t) (hy: Bound v p y t) :
    Bound v p (x + y) t :=
  fun i => (hv ..).trans (max_le (hx i) (hy i))
lemma Bound.smul {x: ι → K} {s t: ℝ} (hx: Bound v p x s) {a: K}
    (ha: v a ≤ exp (s - t)) : Bound v p (a • x) t := by
  intro i
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  exact (mul_le_mul ha (hx i) (v.nonneg _) (exp_pos _).le).trans_eq (by
    rw [← exp_add]; congr 1; ring)
variable (v p) [Fintype ι]
private lemma exact_depth {x: ι → K} (hx: x ≠ 0) :
    ∃ t k, Bound v p x t ∧ v (x k) = exp (p k - t) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h; exact hx (funext h)
  obtain ⟨k, hk, h⟩ := exists_min_image (univ.filter fun j => x j ≠ 0)
    (fun j => p j - log (v (x j))) ⟨i, by simpa⟩
  refine ⟨p k - log (v (x k)), k, ?_, by rw [sub_sub_cancel, exp_log (v.pos (mem_filter.mp hk).2)]⟩
  intro j
  by_cases hj: x j = 0
  · rw [hj, map_zero]; exact (exp_pos _).le
  rw [← log_le_iff_le_exp (v.pos hj)]
  linarith [h j (mem_filter.mpr ⟨mem_univ _, hj⟩)]
include hv in
private lemma optimum (s: Finset ι) (P: (ι → K) → Prop) (ne: ∃ x, P x)
    (nz: ¬ P 0)
    (aff: ∀ x y z (a: K), P x → P y → P z → P (x + a • (y - z)))
    (supp: ∀ x, P x → ∀ i ∉ s, x i = 0) :
    ∃ t x, P x ∧ Bound v p x t ∧ ∀ u y, P y → Bound v p y u → u ≤ t := by
  induction s using strongInductionOn generalizing P with
  | _ s ih =>
    obtain ⟨y, hy⟩ := ne
    by_cases h: ∀ z, P z → y = z
    · obtain ⟨t, k, b, e⟩ := exact_depth v p (show y ≠ 0 from fun e => nz (e ▸ hy))
      refine ⟨t, y, hy, b, fun u z hz bz => ?_⟩
      rw [← h z hz] at bz
      linarith [exp_le_exp.mp (e ▸ bz k)]
    push Not at h
    obtain ⟨z, hz, hn⟩ := h
    obtain ⟨w, k, b, e⟩ := exact_depth v p (sub_ne_zero.mpr hn)
    have pos: 0 < v ((y - z) k) := e.symm ▸ exp_pos _
    have hn' := v.pos_iff.mp pos
    have ks: k ∈ s := by
      by_contra hs
      exact hn' (by rw [Pi.sub_apply, supp y hy k hs, supp z hz k hs, sub_self])
    let a (x: ι → K) := -(x k / (y - z) k)
    let f (x: ι → K) := x + a x • (y - z)
    let Q (x: ι → K) := P x ∧ x k = 0
    have hf x (hx: P x) : Q (f x) :=
      ⟨aff _ _ _ _ hx hy hz, by
        change x k + -(x k / (y - z) k) * (y - z) k = 0
        rw [neg_mul, div_mul_cancel₀ _ hn', add_neg_cancel]⟩
    obtain ⟨t, x, hx, bx, max⟩ := ih (s.erase k) (erase_ssubset ks) Q ⟨_, hf y hy⟩
      (fun h => nz h.1)
      (fun _ _ _ _ X Y Z => ⟨aff _ _ _ _ X.1 Y.1 Z.1, by simp [X.2, Y.2, Z.2]⟩)
      (fun x h i hi => by
        by_cases e: i = k
        · exact e.symm ▸ h.2
        exact supp x h.1 i fun hi' => hi (mem_erase.mpr ⟨e, hi'⟩))
    refine ⟨t, x, hx.1, bx, fun u x' hx' bx' => max _ _ (hf x' hx') (bx'.add hv (b.smul ?_))⟩
    unfold a; rw [AbsoluteValue.map_neg, map_div₀, div_le_iff₀ pos, e, ← exp_add]
    exact (bx' k).trans (exp_le_exp.mpr (by linarith))
variable [DecidableEq ι] {Γ: Type} [LinearOrder Γ]
structure Spin (Γ: Type) where
  A: Matrix ι ι K
  B: Matrix ι ι K
  inv: A * B = 1
  low i j: v (A i j) ≤ 1
  blow i j: v (B i j) ≤ 1
  wt: ι → Γ
  inj: Function.Injective wt
variable {v} (s: Spin (ι := ι) v Γ)
def Leads (i: ι) (x: ι → K) : Prop :=
  (s.A *ᵥ x) i = 1 ∧ ∀ j, s.wt j < s.wt i → (s.A *ᵥ x) j = 0
lemma leads_col (i: ι) : Leads s i (s.B.col i) := by
  have e (j) : (s.A *ᵥ s.B.col i) j = if j = i then 1 else 0 := by
    change (s.A * s.B) j i = _
    rw [s.inv, Matrix.one_apply]
  exact ⟨by rw [e, ite_eq_left rfl], fun j h => by rw [e, ite_eq_right (ne_of_apply_ne _ h.ne)]⟩
structure Step (q: ι → ℝ) (C: Matrix ι ι K) : Prop where
  leads i: Leads s i (C.col i)
  bound i: Bound v p (C.col i) (q i)
  opt i t x: Leads s i x → Bound v p x t → t ≤ q i
include hv in
lemma exists_step: ∃ q C, Step p s q C := by
  choose q col l b m using fun i =>
    optimum v hv p univ (Leads s i) ⟨_, leads_col s i⟩
      (fun h => by simpa using h.1)
      (by
        intro x y z a X Y Z
        rw [Leads, mulVec_add, mulVec_smul, mulVec_sub]
        exact ⟨by simp [X.1, Y.1, Z.1], fun j h => by simp [X.2 j h, Y.2 j h, Z.2 j h]⟩)
      (by simp)
  exact ⟨q, of (Function.swap col), l, b, m⟩
variable {p s} {q: ι → ℝ} {C: Matrix ι ι K}
lemma Step.diag (h: Step p s q C) (i) : (s.A * C) i i = 1 := (h.leads i).1
lemma Step.tri (h: Step p s q C) (i j) (lt: s.wt i < s.wt j) :
    (s.A * C) i j = 0 := (h.leads j).2 i lt
lemma Step.det (h: Step p s q C) : s.A.det * C.det = 1 := by
  rw [← det_mul, @Matrix.det_of_isLowerTriangular _ _ _ _ _ (.lift' s.wt s.inj) _ (fun i j => h.tri i j)]
  simp [h.diag]
lemma Step.unit (h: Step p s q C) : IsUnit C.det :=
  isUnit_iff_ne_zero.mpr (fun e => by simpa [e] using h.det)
include hv in
lemma Step.reverse (h: Step p s q C) (z: ι → K) (t: ℝ)
    (hz: Bound v p (C *ᵥ z) t) : Bound v q z t := by
  suffices ∀ (u: Finset ι) (z: ι → K), Bound v p (C *ᵥ z) t →
      (∀ j ∉ u, z j = 0) → Bound v q z t from this univ z hz (by simp)
  intro u
  induction u using strongInductionOn with
  | _ u ih =>
    intro z hz zu
    rcases u.eq_empty_or_nonempty with rfl | hu
    · intro j; rw [zu j (by simp), map_zero]; exact (exp_pos _).le
    obtain ⟨i, hi, hf⟩ := exists_min_image u s.wt hu
    have bi: v (z i) ≤ exp (q i - t) := by
      by_cases hi' : z i = 0
      · rw [hi', map_zero]; exact (exp_pos _).le
      have first (j) (le: s.wt j ≤ s.wt i) :
          ((s.A * C) *ᵥ z) j = (s.A * C) j i * z i := by
        apply sum_eq_single_of_mem _ (mem_univ i)
        intro k _ ne
        change (s.A * C) j k * z k = 0
        by_cases ku: k ∈ u
        · rw [h.tri _ _ (le.trans_lt ((hf k ku).lt_of_ne (s.inj.ne ne.symm))), zero_mul]
        · rw [zu k ku, mul_zero]
      rw [← log_le_iff_le_exp (v.pos hi'), le_sub_iff_add_le]
      apply h.opt _ _ ((z i)⁻¹ • (C *ᵥ z))
      · rw [Leads, mulVec_smul, mulVec_mulVec]
        exact ⟨by simp [first i le_rfl, h.diag, hi'],
          fun j hj => by simp [first j hj.le, h.tri j i hj]⟩
      · apply hz.smul
        rw [map_inv₀, sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub,
          exp_neg, exp_log (v.pos hi')]
    intro j
    by_cases e: j = i
    · exact e.symm ▸ bi
    have b := ih _ (erase_ssubset hi) (z + Pi.single i (-z i))
      (by
        rw [mulVec_add, mulVec_single]
        apply hz.add hv
        simpa using (h.bound i).smul (show v (-z i) ≤ exp (q i - t) from by
          rwa [AbsoluteValue.map_neg]))
      (fun k nk => by
        by_cases ek: k = i
        · simp [ek]
        simp [Pi.single_eq_of_ne ek, zu k (fun hk => nk (mem_erase.mpr ⟨ek, hk⟩))])
      j
    simpa [Pi.single_eq_of_ne e] using b
include hv in
private lemma det_bound {M: Matrix ι ι K} (p q: ι → ℝ)
    (h: ∀ i j, v (M i j) ≤ exp (p i - q j)) :
    v M.det ≤ exp (∑ i, p i - ∑ i, q i) := by
  rw [det_apply]
  apply (hv.apply_sum_le_sup univ_nonempty).trans
  apply sup'_le
  intro σ _
  rw [v.map_units_int_smul, v.map_prod, ← Equiv.sum_comp σ p,
    ← sum_sub_distrib, exp_sum]
  exact prod_le_prod₀ (fun _ _ => v.nonneg _) (fun _ _ => h ..)
include hv in
private lemma sum_bound {A M: Matrix ι ι K} (lo: ∀ i j, v (A i j) ≤ 1)
    (d: A.det * M.det = 1)
    (b: ∀ i j, v (M i j) ≤ exp (p i - q j)) :
    ∑ i, q i ≤ ∑ i, p i := by
  have b₁ := det_bound hv (M := A) (fun _ => 0) (fun _ => 0) (by simpa)
  have b₂ := mul_le_mul b₁ (det_bound hv p q b) (v.nonneg _) (exp_pos _).le
  rw [← map_mul, d] at b₂
  simpa [one_le_exp_iff] using b₂
include hv in
lemma Step.total (h: Step p s q C) :
    ∑ i, q i = ∑ i, p i := by
  apply le_antisymm
  · exact sum_bound hv s.low h.det (fun i j => h.bound j i)
  have inv := C.mul_nonsing_inv h.unit
  apply sum_bound hv (M := C⁻¹) s.blow
  · calc
      _ = (s.A.det * s.B.det) * (C.det * C⁻¹.det) := by
        linear_combination -s.B.det * C⁻¹.det * h.det
      _ = 1 := by rw [← det_mul, s.inv, ← det_mul, inv, det_one, one_mul]
  intro i j
  refine h.reverse hv (C⁻¹.col j) (p j) ?_ i
  intro k
  change v ((C * C⁻¹) k j) ≤ _
  rw [inv, Matrix.one_apply]
  split
  · subst k; simp
  · rw [map_zero]; exact (exp_pos _).le
lemma Step.min (h: Step p s q C) (a: ℝ) (ha: ∀ i, a ≤ p i) (i) : a ≤ q i :=
  h.opt _ _ _ (leads_col s i) fun j =>
    (s.blow j i).trans (one_le_exp_iff.mpr (sub_nonneg.mpr (ha j)))
include hv in
lemma Step.truncate (h: Step p s q C) (t: ℝ) :
    ∑ i, max (q i) t ≤ ∑ i, max (p i) t := by
  obtain ⟨r, D, g⟩ := exists_step hv (fun i => max (p i) t) s
  rw [← g.total hv]
  refine sum_le_sum fun i _ => max_le (g.opt _ _ _ (h.leads i) ?_)
    (g.min t (fun _ => le_max_right ..) i)
  exact fun j => (h.bound i j).trans (by gcongr; exact le_max_left ..)
section Gini
omit [DecidableEq ι]
private def energy (p: ι → ℝ) : ℝ := ∑ j, ∑ i, max (p i) (p j)
private lemma strict_energy (ne: p ≠ q)
    (contract: ∀ t, ∑ i, max (q i) t ≤ ∑ i, max (p i) t) :
    energy (fun i => (p i + q i) / 2) < energy p := by
  let m i := (p i + q i) / 2
  have est t i: max (m i) t ≤ (max (p i) t + max (q i) t) / 2 := by
    unfold m
    apply max_le <;> linarith [le_max_left (p i) t, le_max_left (q i) t,
      le_max_right (p i) t, le_max_right (q i) t]
  have next t: ∑ i, (max (p i) t + max (q i) t) / 2 ≤ ∑ i, max (p i) t := by
    rw [← sum_div, sum_add_distrib]
    linarith [contract t]
  have weak t: ∑ i, max (m i) t ≤ ∑ i, max (p i) t :=
    (sum_le_sum fun i _ => est t i).trans (next t)
  calc
    energy m < ∑ j, ∑ i, max (p i) (m j) := by
      obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by_contra fun h => ne (funext (not_exists_not.mp h))
      refine sum_lt_sum (fun j _ => weak _) ⟨i, mem_univ _, ?_⟩
      apply lt_of_lt_of_le _ (next _)
      refine sum_lt_sum (fun j _ => est _ _) ⟨i, mem_univ _, ?_⟩
      rw [max_self]
      unfold m
      rcases hi.lt_or_gt with h|h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        linarith
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        linarith
    _ = ∑ i, ∑ j, max (m j) (p i) := by rw [sum_comm]; simp_rw [max_comm (p _)]
    _ ≤ energy p := sum_le_sum fun i _ => weak _
end Gini
def Stable (u: Set (ι → ℝ)) (s: Spin (ι := ι) v Γ) : Prop :=
  ∀ p q C, Step p s q C → p ∈ u → q ∈ u
include hv in
theorem fixed [Nonempty ι] {u: Set (ι → ℝ)} (cl: IsClosed u)
    (mid: ∀ p ∈ u, ∀ q ∈ u, (fun i => (p i + q i) / 2) ∈ u) (hp: p ∈ u) :
    ∃ r ∈ u, ∑ i, r i = ∑ i, p i ∧
      ∀ {G: Type} [LinearOrder G] (s: Spin (ι := ι) v G),
        Stable u s → ∃ C, Step r s r C := by
  let a := univ.inf' univ_nonempty p
  let b := univ.sup' univ_nonempty p
  let U := (Set.Icc (fun _: ι => a) (fun _ => b) ∩ u) ∩
    {x | ∑ i, x i = ∑ i, p i}
  have K: IsCompact U :=
    (isCompact_Icc.inter_right cl).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have pU: p ∈ U := ⟨⟨⟨fun _ => inf'_le _ (mem_univ _),
    fun _ => le_sup' _ (mem_univ _)⟩, hp⟩, rfl⟩
  obtain ⟨r, ⟨⟨⟨al, bu⟩, ru⟩, tot⟩, hr⟩ :=
    K.exists_isMinOn ⟨_, pU⟩ (f := energy) (by unfold energy; fun_prop)
  change ∑ i, r i = ∑ i, p i at tot
  refine ⟨r, ru, tot, ?_⟩
  intro G _ t st
  obtain ⟨q, C, h⟩ := exists_step hv r t
  refine ⟨C, ?_⟩
  by_cases e: r = q
  · subst q; exact h
  have qb i: q i ≤ b := by
    by_contra! gt
    apply (h.truncate hv b).not_gt
    exact sum_lt_sum (fun j _ => by rw [max_eq_right (bu j)]; exact le_max_right ..)
      ⟨i, mem_univ _, by rw [max_eq_right (bu i), max_eq_left gt.le]; exact gt⟩
  exfalso
  apply (strict_energy e (h.truncate hv)).not_ge
  apply hr
  refine ⟨⟨⟨fun i => ?_, fun i => ?_⟩, mid _ ru _ (st _ _ _ h ru)⟩, ?_⟩
  · linarith [al i, h.min a al i]
  · linarith [bu i, qb i]
  · change ∑ i, (r i + q i) / 2 = ∑ i, p i
    rw [← sum_div, sum_add_distrib, h.total hv, tot]; ring
include hv in
theorem two {u: Set (ι → ℝ)} (cl: IsClosed u)
    (mid: ∀ p ∈ u, ∀ q ∈ u, (fun i => (p i + q i) / 2) ∈ u) (hp: p ∈ u)
    {G: Type} [LinearOrder G]
    (t: Spin (ι := ι) v G) (st: Stable u s) (tt: Stable u t)
    (o: ι) (first: ∀ j, s.wt o ≤ s.wt j) (ones: ∀ j, s.A o j = 1)
    (last: ∀ j, t.wt j ≤ t.wt o)
    (e: ℝ) (coeff: ∀ j, exp (-e) ≤ v (t.B j o)) :
    ∃ r ∈ u, ∀ j, (∑ i, p i) / Fintype.card ι - e ≤ r j := by
  have: Nonempty ι := ⟨o⟩
  obtain ⟨r, ru, tot, fix⟩ := fixed hv cl mid hp
  obtain ⟨_, h⟩ := fix s st
  have ro i: r i ≤ r o := by
    apply h.opt o _ (Pi.single i 1)
    · exact ⟨by simp [ones], fun j lt => (lt.not_ge (first j)).elim⟩
    intro j
    by_cases eq: j = i
    · subst j; simp
    · rw [Pi.single_eq_of_ne eq, map_zero]; exact (exp_pos _).le
  have avg: (∑ i, p i) / Fintype.card ι ≤ r o := by
    rw [← tot, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]
    simpa using sum_le_sum fun i (_: i ∈ univ) => ro i
  obtain ⟨D, g⟩ := fix t tt
  have col: t.A *ᵥ (D.col o) = Pi.single o 1 := by
    ext j
    by_cases eq: j = o
    · subst j; rw [(g.leads o).1, Pi.single_eq_same]
    · rw [(g.leads o).2 _ ((last j).lt_of_ne (t.inj.ne eq)), Pi.single_eq_of_ne eq]
  have dc: D.col o = t.B.col o := by
    simpa [mulVec_mulVec, mul_eq_one_comm.mp t.inv] using congrArg (t.B.mulVec) col
  refine ⟨r, ru, fun j => ?_⟩
  have b := g.bound o
  rw [dc] at b
  linarith [exp_le_exp.mp ((coeff j).trans (b j))]
end Pivot
end OAI.NumberTheory.EllipticRank.Apex
end
end
-- OAI.NumberTheory.EllipticRank.Apex.Register
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Finset
variable {σ I: Type}
structure Parts (I: Type) [Fintype I] (n: ℕ) where
  val: I → ℕ
  total: ∑ i, val i = n
theorem Parts.ext {I: Type} [Fintype I] {n: ℕ} {x y: Parts I n}
    (h0: x.val = y.val) : x = y := by
  cases x
  cases y
  simp_all
variable [Fintype I]
namespace Parts
variable {n: ℕ}
instance: CoeFun (Parts I n) (fun _ => I → ℕ) := ⟨val⟩
def subtypeEquiv: Parts I n ≃ {f: I → ℕ // ∑ i, f i = n} :=
  ⟨fun p => ⟨p.val, p.total⟩, fun f => ⟨f.val, f.property⟩, fun _ => rfl, fun _ => rfl⟩
def symEquiv: Sym I n ≃ Parts I n :=
  (Sym.equivNatSumOfFintype I n).trans subtypeEquiv.symm
instance: Fintype (Parts I n) := Fintype.ofEquiv _ symEquiv
lemma card: Fintype.card (Parts I n) = (Fintype.card I + n - 1).choose n := by
  rw [← Fintype.card_congr symEquiv, Sym.card_sym_eq_choose]
def whole (o: I) (n: ℕ) : Parts I n where
  val i := if o = i then n else 0
  total := by simp
lemma whole_self (o: I) : whole o n o = n := ite_eq_left rfl
lemma whole_ne {o i: I} (h: o ≠ i) : whole o n i = 0 := ite_eq_right h
instance [Nonempty I] : Nonempty (Parts I n) := ⟨whole (Classical.ofNonempty) n⟩
end Parts
abbrev Reg (I: Type) [Fintype I] (D: σ → ℕ) := ∀ s, Parts I (D s)
namespace Reg
variable {D: σ → ℕ}
def pure (D: σ → ℕ) (o: I) : Reg I D := fun _ => .whole o _
def copy (m: Reg I D) (i: I) : σ → ℕ := fun s => m s i
variable [Fintype σ]
def mult (m: Reg I D) : ℕ := ∏ s, Nat.multinomial univ (m s)
lemma mult_pos (m: Reg I D) : 0 < m.mult := prod_pos fun _ _ => Nat.multinomial_pos ..
def expo (m: Reg I D) : (I × σ) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => m j.2 j.1
@[simp] lemma expo_apply (m: Reg I D) (i: I) (s: σ) : m.expo (i,s) = m s i := by
  simp [expo]
lemma expo_inj: Function.Injective (expo (I := I) (D := D)) := by
  intro a b h
  funext s
  apply Parts.ext
  funext i
  rw [← expo_apply, ← expo_apply, h]
end Reg
end OAI.NumberTheory.EllipticRank.Apex
end
end
-- OAI.NumberTheory.EllipticRank.Apex.Shape
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
structure Chunk where
  l: ℕ
  m: ℕ
  n: ℕ
namespace Chunk
variable (c: Chunk)
abbrev Col := Fin c.l
abbrev Row := Fin c.m
abbrev Lane := Fin c.n
abbrev Slot := (c.Col × c.Lane) ⊕ (c.Row × c.Col)
abbrev Entry := c.Row × c.Lane
def x (i: c.Col) (j: c.Lane) : c.Slot := .inl (i,j)
def y (k: c.Row) (i: c.Col) : c.Slot := .inr (k,i)
variable {c}
structure Wet (R: c.Slot → ℝ) (q: ℝ) : Prop where
  q_pos: 0 < q
  q_le: q ≤ 1/100
  rate: ∀ r, 0 < R r
  service: 0 < c.n →
    (c.l = 1 ∧ c.m = 1 ∧
      ∀ i k, (∑ j, R (c.x i j)) ≤ 4*q*R (c.y k i)) ∨
    (∃ a b: ℝ, 0 < a ∧ 0 < b ∧
      (∀ i j, R (c.x i j) = a) ∧ (∀ k i, R (c.y k i) = b) ∧
      c.n ≤ q^2 * (c.l:ℝ) ∧ c.l*(a+b) ≤ c.m*b)
def payoff (R: c.Slot → ℝ) (q: ℝ) :=
  (1-20*q) * ∑ i, ∑ j, R (c.x i j)
end Chunk
structure Fleet where
  I: Type
  [finite: Fintype I]
  c: I → Chunk
instance cabLaunchInst1018x1: (fun {t: Sort _} (_: t) => t) (@Fleet.finite) := @Fleet.finite
namespace Fleet
variable (F: Fleet)
abbrev Slot := (i: F.I) × (F.c i).Slot
abbrev Entry := (i: F.I) × (F.c i).Entry
def x (k: F.I) (i: (F.c k).Col) (j: (F.c k).Lane) : F.Slot :=
  ⟨k,(F.c k).x i j⟩
def y (k: F.I) (r: (F.c k).Row) (i: (F.c k).Col) : F.Slot :=
  ⟨k,(F.c k).y r i⟩
def Wet (R: F.Slot → ℝ) (q: ℝ) :=
  ∀ k, (F.c k).Wet (fun s => R ⟨k,s⟩) q
def payoff (R: F.Slot → ℝ) (q: ℝ) (height: F.I → ℝ) :=
  ∑ k, height k * (F.c k).payoff (fun s => R ⟨k,s⟩) q
end Fleet
end OAI.NumberTheory.EllipticRank.Apex
end
end
-- OAI.NumberTheory.EllipticRank.Apex.Wind.Sector
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Wind
open Set
open scoped Topology
abbrev Mom (ι: Type) := Option ι → ℝ
abbrev Slope (ι: Type) := ι → ℝ
abbrev Face (ι: Type) [Fintype ι] := Mom ι →L[ℝ] ℝ
variable {ι: Type}
def dir (x: Slope ι) : Mom ι
| none => 1
| some i => x i
@[simp] theorem dir_none (x: Slope ι) : dir x none = 1 := rfl
@[simp] theorem dir_some (x: Slope ι) (i: ι) : dir x (some i) = x i := rfl
def slope (p: Mom ι) : Slope ι := fun i => p (some i) / p none
@[simp] theorem slope_dir (x: Slope ι) : slope (dir x) = x := by ext; simp [slope]
theorem smul_dir_slope {p: Mom ι} (h: p none ≠ 0) :
    p none • dir (slope p) = p := by
  ext (_|i) <;> simp [slope, mul_div_cancel₀ _ h]
theorem slope_smul (p: Mom ι) {a: ℝ} (ha: a ≠ 0) :
    slope (a • p) = slope p := by ext; simp [slope, mul_div_mul_left _ _ ha]
theorem dir_mix {a b: ℝ} (h: a + b = 1) (x y: Slope ι) :
    dir (a • x + b • y) = a • dir x + b • dir y := by ext (_|i) <;> simp [h]
theorem continuous_dir: Continuous (dir (ι := ι)) :=
  continuous_pi fun
    | none => continuous_const
    | some i => continuous_apply i
theorem continuousAt_slope {p: Mom ι} (hp: p none ≠ 0) :
    ContinuousAt slope p :=
  continuousAt_pi.mpr fun _ => (continuous_apply _).continuousAt.div
    (continuous_apply _).continuousAt hp
variable [Fintype ι]
def coord (i: Option ι) : Face ι := ContinuousLinearMap.proj i
@[simp] theorem coord_apply (i) (p: Mom ι) : coord i p = p i := rfl
def side (a: Face ι) : Set (Slope ι) := {x | a (dir x) ≤ 0}
def Poly (s: Set (Slope ι)) : Prop :=
  ∃ cuts: Finset (Face ι), ∀ x, x ∈ s ↔ ∀ a ∈ cuts, a (dir x) ≤ 0
namespace Poly
variable {s t: Set (Slope ι)}
theorem univ: Poly (Set.univ: Set (Slope ι)) := ⟨∅, by simp⟩
theorem side (a: Face ι) : Poly (Wind.side a) := ⟨{a}, by simp [Wind.side]⟩
theorem inter (hs: Poly s) (ht: Poly t) : Poly (s ∩ t) := by
  obtain ⟨A,hA⟩ := hs
  obtain ⟨B,hB⟩ := ht
  exact ⟨A∪B, by simp [hA, hB, or_imp, forall_and]⟩
theorem empty: Poly (∅ : Set (Slope ι)) := ⟨{coord none}, by simp⟩
theorem convex (h: Poly s) : Convex ℝ s := by
  obtain ⟨A,hA⟩ := h
  intro x hx y hy a b ha hb hab
  rw [hA] at hx hy ⊢
  intro f hf
  rw [dir_mix hab, map_add, map_smul, map_smul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx _ hf))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy _ hf))
theorem isClosed (h: Poly s) : IsClosed s := by
  obtain ⟨A,hA⟩ := h
  rw [show s = ⋂ a ∈ A, {x | a (dir x) ≤ 0} by ext; simp [hA]]
  exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_le (a.continuous.comp continuous_dir)
    continuous_const
theorem iInter {I: Sort*} [Finite I] {s: I → Set (Slope ι)} (h: ∀ i, Poly (s i)) :
    Poly (⋂ i, s i) := by
  let := Fintype.ofFinite (PLift I)
  choose A hA using h
  refine ⟨Finset.univ.biUnion fun i: PLift I => A i.down, ?_⟩
  simp [hA]
  exact fun _ => forall_comm
theorem Icc (x y: Slope ι) : Poly (Set.Icc x y) := by
  have h: Set.Icc x y = ⋂ i: ι,
      Wind.side (x i • coord none - coord (some i)) ∩
      Wind.side (coord (some i) - y i • coord none) := by
    ext
    simp [Pi.le_def, Wind.side, forall_and]
  rw [h]
  exact iInter fun _ => inter (side _) (side _)
end Poly
structure Sector (ι: Type) [Fintype ι] where
  carrier: Set (Slope ι)
  poly: Poly carrier
  compact: IsCompact carrier
  solid: (interior carrier).Nonempty
theorem Sector.ext {x y: Sector ι} (h: x.carrier = y.carrier) : x = y := by
  cases x
  cases y
  congr 1
namespace Sector
instance: SetLike (Sector ι) (Slope ι) where
  coe := carrier
  coe_injective _ _ h := Sector.ext h
instance: PartialOrder (Sector ι) := .ofSetLike (Sector ι)
theorem nonempty (K: Sector ι) : (K: Set (Slope ι)).Nonempty :=
  K.solid.mono interior_subset
theorem convex (K: Sector ι) : Convex ℝ (K: Set (Slope ι)) := K.poly.convex
def cone (K: Sector ι) : Set (Mom ι) :=
  {p | ∃ r: ℝ, 0 ≤ r ∧ ∃ s ∈ K, p = r • dir s}
variable {K: Sector ι} {p: Mom ι}
theorem nonneg (h: p ∈ K.cone) : 0 ≤ p none := by
  obtain ⟨r,hr,s,_,rfl⟩ := h
  simpa
theorem eq_zero (h: p ∈ K.cone) (e: p none = 0) : p = 0 := by
  obtain ⟨r,hr,s,_,rfl⟩ := h
  simp at e
  simp [e]
theorem cone_iff (h: 0 < p none) : p ∈ K.cone ↔ slope p ∈ K := by
  constructor
  · rintro ⟨r,hr,s,hs,rfl⟩
    simp at h
    rwa [slope_smul _ h.ne', slope_dir]
  · exact fun hs => ⟨_, h.le, _, hs, (smul_dir_slope h.ne').symm⟩
@[simp] theorem zero_mem_cone (K: Sector ι) : 0 ∈ K.cone := by
  obtain ⟨s,hs⟩ := K.nonempty
  exact ⟨0, le_rfl, _, hs, by simp⟩
@[simp] theorem dir_mem_cone (s) : dir s ∈ K.cone ↔ s ∈ K := by
  rw [cone_iff (by simp), slope_dir]
theorem smul {r: ℝ} (hr: 0 ≤ r) (hp: p ∈ K.cone) : r • p ∈ K.cone := by
  obtain ⟨t,ht,s,hs,rfl⟩ := hp
  exact ⟨_, mul_nonneg hr ht, _, hs, (mul_smul ..).symm⟩
theorem cone_mono {L: Sector ι} (h: K ≤ L) : K.cone ⊆ L.cone := by
  rintro _ ⟨r,hr,s,hs,rfl⟩
  exact ⟨r,hr,s,h hs,rfl⟩
def box (x y: Slope ι) (h: ∀ i, x i < y i) : Sector ι where
  carrier := Icc x y
  poly := .Icc _ _
  compact := isCompact_Icc
  solid := by
    rw [← pi_univ_Icc, interior_pi_set (by simp)]
    refine ⟨fun i => (x i + y i)/2, ?_⟩
    intro i _
    simp only [interior_Icc]
    exact ⟨by linarith only [h i], by linarith only [h i]⟩
@[simp] theorem coe_box (x y: Slope ι) (h) :
    (box x y h: Set (Slope ι)) = Icc x y := rfl
instance: Nonempty (Sector ι) := ⟨box 0 1 (fun _ => zero_lt_one)⟩
end Sector
end OAI.NumberTheory.EllipticRank.Wind
end
end
-- OAI.NumberTheory.EllipticRank.FQ.ShelfSpace
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits NSA ShelfModel Cardinal
set_option synthInstance.maxSize 2048 in
def Space (n: ℕ) (α: Type) : Prop := #α ≤ #(Alphabet n)
namespace Space
variable {m n: ℕ} {α β: Type}
set_option synthInstance.maxSize 2048 in
theorem mono' : Monotone (fun n => #(Alphabet n)) := by
  apply monotone_nat_of_le_succ
  intro i
  change #(Alphabet i) ≤ #(Set (Alphabet i))
  rw [mk_set]
  exact (cantor _).le
set_option synthInstance.maxSize 2048 in
theorem infinite (n) : ℵ₀ ≤ #(Alphabet n) :=
  mk_nat ▸ mono' (Nat.zero_le n)
set_option synthInstance.maxSize 2048 in
theorem mono (h: Space m α) (l: m ≤ n) : Space n α :=
  le_trans h (mono' l)
set_option synthInstance.maxSize 2048 in
theorem countable [Countable α] : Space n α :=
  mk_le_aleph0.trans (infinite _)
set_option synthInstance.maxSize 2048 in
theorem real_one: Space 1 ℝ := by
  show #ℝ ≤ #(Set ℕ)
  rw [mk_real,mk_set,mk_nat]
  exact le_rfl
set_option synthInstance.maxSize 2048 in
theorem real: Space (n+1) ℝ := real_one.mono (by omega)
set_option synthInstance.maxSize 2048 in
theorem sum (a: Space n α) (b: Space n β) : Space n (α ⊕ β) := by
  unfold Space
  rw [mk_sum, lift_id, lift_id]
  exact add_le_of_le (infinite _) a b
set_option synthInstance.maxSize 2048 in
theorem prod (a: Space n α) (b: Space n β) : Space n (α × β) := by
  unfold Space
  rw [mk_prod, lift_id, lift_id]
  exact mul_le_of_le (infinite _) a b
set_option synthInstance.maxSize 2048 in
theorem sigma (a: Space n α) {f: α → Type} (b: ∀ x, Space n (f x)) : Space n (Σ x, f x) := by
  unfold Space at *
  rw [mk_sigma]
  refine (sum_le_sum _ _ b).trans ?_
  rw [sum_const,lift_id,lift_id]
  exact mul_le_of_le (infinite _) a le_rfl
set_option synthInstance.maxSize 2048 in
theorem surj (f: α → β) (a: Space n α) (s: Function.Surjective f) : Space n β :=
  (mk_le_of_surjective s).trans a
set_option synthInstance.maxSize 2048 in
theorem inj (f: α → β) (b: Space n β) (i: Function.Injective f) : Space n α :=
  (mk_le_of_injective i).trans b
set_option synthInstance.maxSize 2048 in
theorem subtype (a: Space n α) {p: α → Prop} : Space n (Subtype p) :=
  inj _ a Subtype.val_injective
set_option synthInstance.maxSize 2048 in
theorem list (a: Space n α) : Space n (List α) :=
  (mk_list_le_max _).trans (max_le (infinite _) a)
set_option synthInstance.maxSize 2048 in
theorem multiset (a: Space n α) : Space n (Multiset α) :=
  surj (↑) a.list Quotient.mk_surjective
set_option synthInstance.maxSize 2048 in
theorem set (a: Space n α) : Space (n+1) (Set α) := by
  show #(Set α) ≤ #(Set (Alphabet n))
  rw [mk_set,mk_set]
  exact power_le_power_left two_ne_zero a
set_option synthInstance.maxSize 2048 in
theorem arrow (a: Space n α) (b: Space n β) : Space (n+1) (α → β) :=
  inj _ (a.prod b).set Function.graph_injective
end Space
end FQ
end EllipticRank
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.EllipticRank.Geo.Base
section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq
open Filter NSA.Lift
def bit: (fixed ℕ) := Qbits 510000000 / 1048576
def n: (fixed ℕ) := 2 ^ bit
def N0: (fixed ℕ) := n ^ 128
def ballast: (fixed ℕ) := N0 ^ 200
theorem bit_split: bit * 1048576 = Qbits 510000000 := by
  have gen (k : ℕ) : Qbits k / 1048576 * 1048576 = Qbits k := by
    obtain ⟨j,a,h⟩ := exists_rep_hy idx
    have q := ppow (rep_std j (2 : ℕ)) (pnp (k+1) h)
    have d := rep_std j (1048576 : ℕ)
    apply ((pm (pd q d) d).eq_iff q).mpr
    apply ((ple (rep_std j 20) h).mp (std_lt_idx 20).le).mono
    intro w hw
    exact Nat.div_mul_cancel (pow_dvd_pow 2 (show 20 ≤ a w ^ (k+1) from
      hw.trans (le_self_pow₀ (by omega) (by omega))))
  exact gen 510000000
theorem bit_trigger: (bit: (fixed ℝ)) * 1048576 = Qbits 510000000 := by
  have h := congrArg (hnatCast (α := ℝ)) bit_split
  rw [hnatCast_mul, hnatCast_ofNat] at h
  exact h
theorem n_split: n ^ 1048576 = QN 510000000 := by
  rw [n, QN, ← bit_split]
  obtain ⟨j,a,h⟩ := exists_rep_hy bit
  have d := rep_std j (2 : ℕ)
  apply ((pnp 1048576 (ppow d h)).eq_iff (ppow d (pm h (rep_std j 1048576)))).mpr
  exact Eventually.of_forall fun _ => (pow_mul _ _ _).symm
theorem n_trigger: 0 < (n: (fixed ℝ)) ∧ (n: (fixed ℝ))^1048576 = Q 510000000 := by
  constructor
  · obtain ⟨j,a,h⟩ := exists_rep_hy bit
    apply (plt (pz j) (phnat (α := ℝ) (ppow (rep_std j (2 : ℕ)) h))).mpr
    exact Eventually.of_forall fun _ => by positivity
  · rw [← hnatCast_pow, n_split]
    rfl
theorem hlog_n_trigger: hlog (n: (fixed ℝ)) * 1048576 = hlog (Q 510000000) := by
  rw [← n_trigger.2]
  obtain ⟨j,a,h⟩ := exists_rep_hy (n : (fixed ℝ))
  apply ((pm (rep_map Real.log h) (rep_std j (1048576 : ℝ))).eq_iff
    (rep_map Real.log (pnp 1048576 h))).mpr
  exact Eventually.of_forall fun _ => by rw [Real.log_pow, mul_comm]; norm_num
theorem N0_trigger: (N0: (fixed ℝ)) = (n: (fixed ℝ)) ^ 128 :=
  hnatCast_pow _ _
theorem hlog_N0_trigger: hlog (N0: (fixed ℝ)) = 128 * hlog (n: (fixed ℝ)) := by
  rw [N0_trigger]
  obtain ⟨j,a,h⟩ := exists_rep_hy (n : (fixed ℝ))
  apply ((rep_map Real.log (pnp 128 h)).eq_iff
    (pm (rep_std j (128 : ℝ)) (rep_map Real.log h))).mpr
  exact Eventually.of_forall fun _ => by rw [Real.log_pow]; norm_num
theorem ballast_trigger: (ballast: (fixed ℝ)) = (N0: (fixed ℝ)) ^ 200 :=
  hnatCast_pow _ _
example: (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much ((ballast: (fixed ℝ))) 1 (Ej 1)) ∧ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 1 ((n: (fixed ℝ)))) := by
  have nbig: OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 1 (n:(fixed ℝ)) := by
    intro h
    apply (Q_large 510000000).2
    rw [← n_trigger.2]
    simpa using OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.pow h 1048576
  refine ⟨?_,nbig⟩
  intro hb
  apply Ej_gap (show 0 < 1 by decide)
  rw [Ej_zero,← n_trigger.2]
  apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.mono_scale hb
  rw [ballast_trigger,N0_trigger]
  have hs: OAI.NumberTheory.RankCircuits.Growth.Grow ((n:(fixed ℝ))^1048576) (n:(fixed ℝ)) 1 := by
    refine ⟨1,?_⟩
    rw [pow_one,abs_one,mul_one,abs_pow]
    have h := OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt nbig
    rw [abs_one] at h
    exact (le_self_pow₀ h.le (by decide: (1048576:ℕ) ≠ 0)).trans (le_max_right _ _)
  have ht := OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.pow
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.pow hs 128) 200
  rw [one_pow,one_pow] at ht
  obtain ⟨k,hk⟩ := ht
  refine ⟨k+1,?_⟩
  unfold OAI.NumberTheory.RankCircuits.Growth.scale
  rw [abs_of_pos (lt_of_lt_of_le zero_lt_two (le_max_left _ _)),abs_one,mul_one]
  rw [abs_one,mul_one] at hk
  have hu: (2:(fixed ℝ)) ≤ max 2 |(n:(fixed ℝ))^1048576| := le_max_left _ _
  exact max_le (hu.trans (le_self_pow₀ (one_le_two.trans hu) (by omega)))
    (hk.trans (pow_le_pow_right₀ (one_le_two.trans hu) (by omega)))
end OAI.NumberTheory.EllipticRank.Geo
end
end
-- OAI.NumberTheory.EllipticRank.Housing.Basic
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing
structure Rect (d: ℕ) where
  c: Fin d → ℝ
  w: Fin d → ℝ
theorem Rect.ext {d: ℕ} {x y: Rect d}
    (h0: x.c = y.c) (h1: x.w = y.w) : x = y := by
  cases x
  cases y
  simp_all
abbrev Point (d: ℕ) := Fin d → ℝ
abbrev Tag := Fin 6
abbrev Tags := Tag → ℝ
abbrev Axis (d: ℕ) := Fin d ⊕ Tag
abbrev Momentum (d: ℕ) := Option (Axis d) → ℝ
namespace Rect
variable {d: ℕ}
def Mem (R: Rect d) (x: Point d) : Prop :=
  ∀ i, |x i - R.c i| ≤ R.w i / 2
def vol (R: Rect d) : ℝ := ∏ i, R.w i
def core (R: Rect d) (σ: ℝ) : Rect d :=
  ⟨R.c, fun i ↦ (1 - σ) * R.w i⟩
end Rect
structure Env where
  d: ℕ
  s: ℝ
  zmin: ℝ
  M: ℝ
  eps: ℝ
def Env.delta (e: Env) : ℝ := e.eps * e.s ^ 20
def Env.guard (e: Env) : ℝ := e.s ^ 5
def Env.margin (e: Env) : ℝ := e.s ^ 100
def Env.dust (e: Env) : ℝ := e.s ^ 1000
structure Env.Valid (e: Env) : Prop where
  d_lo: 1000 ≤ (e.d: ℝ)
  s_pos: 0 < e.s
  s_hi: (e.d: ℝ) ^ 2 * e.s ≤ 1
  z_lo: 1 / e.s ^ 1000 ≤ e.zmin
  m_lo: e.zmin ≤ e.M
  eps_pos: 0 < e.eps
  eps_hi: e.eps * e.M ^ 10 ≤ 1
structure Cell (d: ℕ) where
  z: ℝ
  tag: Tags
  box: Rect d
theorem Cell.ext {d: ℕ} {x y: Cell d}
    (h0: x.z = y.z) (h1: x.tag = y.tag) (h2: x.box = y.box) : x = y := by
  cases x
  cases y
  simp_all
structure Brick (d: ℕ) where
  active: Tag
  shift: Tags
  box: Rect d
theorem Brick.ext {d: ℕ} {x y: Brick d}
    (h0: x.active = y.active) (h1: x.shift = y.shift) (h2: x.box = y.box) : x = y := by
  cases x
  cases y
  simp_all
def Cell.withH {d} (x: Cell d) (h: ℝ) : Cell d :=
  { x with tag := fun i => if i = 0 then h else x.tag i }
structure GoodCell (e: Env) (x: Cell e.d) : Prop where
  z_lo: e.zmin ≤ x.z
  z_hi: x.z ≤ e.M
  tag_bdd (i) : |x.tag i| ≤ e.d
  near (i) : |x.box.c i - x.z| ≤ e.dust
  lo (i) : 1 / e.M ≤ x.box.w i
  hi (i) : x.box.w i ≤ e.dust
structure GoodBrick (e: Env) (b: Brick e.d) : Prop where
  step: |b.shift b.active| = 1
  shift_bdd (i) : |b.shift i| ≤ 2 * e.d
  far (i) : |b.box.c i| ≤ e.M
  lo (i) : 1 / e.M ≤ b.box.w i
  hi (i) : b.box.w i ≤ e.dust
structure CellCone (e: Env) (x: Cell e.d)
    (v: Momentum e.d) (t: ℝ := 0) : Prop where
  r0: 0 ≤ v none
  tags (i) : |v (some (.inr i)) - v none * x.tag i| ≤ v none * ((1 - t) * e.eps / 2)
  ball (i) : |v (some (.inl i)) - v none * x.box.c i| ≤ v none * (x.box.w i / 2)
def Brick.travel {d} (b: Brick d) (v: Momentum d) : ℝ :=
  v (some (.inr b.active)) * b.shift b.active
structure BrickCone (e: Env) (b: Brick e.d) (v: Momentum e.d) :
    Prop where
  travel_nonneg: 0 ≤ b.travel v
  vertical :
    |v none - b.travel v * e.delta| ≤ b.travel v * e.delta * e.s ^ 10
  tags (i) : |v (some (.inr i)) - b.travel v * b.shift i| ≤
    b.travel v * e.eps * e.s ^ 10
  ball (i) : |v (some (.inl i)) - b.travel v * b.box.c i| ≤
    b.travel v * (b.box.w i / 2)
def Cell.payload {d} (x: Cell d) : ℝ :=
  x.box.vol / x.z ^ (d + 8)
structure Stock (d: ℕ) where
  C: Type
  [cfin: Finite C]
  cell: C → Cell d
  Y: Type
  [yfin: Finite Y]
  brick: Y → Brick d
  slot: Type
  [sfin: Finite slot]
  color: slot → C
instance cabLaunchInst0168x1: (fun {t: Sort _} (_: t) => t) (@Stock.cfin) := @Stock.cfin
instance cabLaunchInst0168x2: (fun {t: Sort _} (_: t) => t) (@Stock.yfin) := @Stock.yfin
instance cabLaunchInst0168x3: (fun {t: Sort _} (_: t) => t) (@Stock.sfin) := @Stock.sfin
def Stock.place {d} (S: Stock d) (i: S.slot) : Cell d := S.cell (S.color i)
structure Fits (e: Env) (S: Stock e.d) : Prop where
  cells (c) : GoodCell e (S.cell c)
  bricks (y) : GoodBrick e (S.brick y)
  tag_h (c) : (S.cell c).tag 0 = 0
  shift_h (y) : (S.brick y).shift 0 = 0
  inhabited: Nonempty S.slot
  count_cell: Nat.card S.C ≤ e.M
  count_brick: Nat.card S.Y ≤ e.M
  count_slot: Nat.card S.slot ≤ e.M
abbrev Stock.Table {d} (S: Stock d) := S.slot → S.slot → S.Y → ℤ
structure Gate {d} (S: Stock d) (G: S.Table) : Prop where
  trit (z x y) : |G z x y| ≤ 1
  tags {z x y} : G z x y ≠ 0 →
    ∀ i, (S.place z).tag i - (S.place x).tag i = (S.brick y).shift i
end OAI.NumberTheory.EllipticRank.Housing
end
end
-- OAI.NumberTheory.EllipticRank.Housing.MCash.Triangle
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Cash.L.Triangle
open Proof
local instance cabLaunchInst0193x1: (fun {t: Sort _} (_: t) => t) (@Setup.f) := @Setup.f
local instance cabLaunchInst0193x2: (fun {t: Sort _} (_: t) => t) (@Setup.o) := @Setup.o
universe u
variable {K: Type u} [Setup K]
local instance: IsStrictOrderedRing K := Setup.h
variable [Law K]
open Law (log)
def rZ: Row := ⟨5, 10, 16⟩
def rX: Row := ⟨29, 30, 28⟩
def rY: Row := ⟨23, 27, 19⟩
def rG: Row := ⟨31, 28, 28⟩
def rH: Row := ⟨31, 19, 19⟩
theorem gap_pos {z x: K} (hz: 0 < z) (h: z ≤ 2*x) :
    0 < x ∧ 0 < log x - (log z - 1) := by
  have hx: 0 < x := by linarith
  have: log z ≤ log (2*x) := by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Law.strict _ _ hz h).le
  rw [Law.prod _ _ (by norm_num) hx.ne'] at this
  exact ⟨hx, by linarith [(Law.two (K := K)).2]⟩
theorem gap_neg {z x: K} (hz: z < 0) (h: 2*x ≤ z) :
    x < 0 ∧ 0 < log x - (log z - 1) := by
  simpa [Law.neg] using gap_pos (x := -x) (neg_pos.mpr hz) (by linarith)
def rS: Row := ⟨19, 28, 19⟩
theorem sat (z x y: K) (h: x + y = z) :
    rZ.obs z &&& rX.obs x &&& rY.obs y &&&
      rG.obs (log x - (log z - 1)) &&& rH.obs (log y - (log z - 1)) &&&
      rS.obs (z*(x-y)) ≠ 0 := by
  unfold Row.obs
  rcases lt_trichotomy 0 z with hz | hz | hz
  · rw [ite_eq_left hz]
    rcases lt_or_ge x y with a | a
    · obtain ⟨p,q⟩ := gap_pos (x := y) hz (by linarith)
      have ht := mul_neg_of_pos_of_neg hz (sub_neg.mpr a)
      rw [ite_eq_right ht.not_gt, ite_eq_left ht]
      rw [ite_eq_left p, ite_eq_left q]
      split_ifs <;> decide
    · obtain ⟨p,q⟩ := gap_pos (x := x) hz (by linarith)
      have ht := mul_nonneg hz.le (sub_nonneg.mpr a)
      rw [ite_eq_right ht.not_gt]
      rw [ite_eq_left p, ite_eq_left q]
      split_ifs <;> decide
  · rw [← hz, zero_mul, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    split_ifs <;> decide
  rw [ite_eq_right hz.not_gt, ite_eq_left hz]
  rcases lt_or_ge y x with a | a
  · obtain ⟨p,q⟩ := gap_neg (x := y) hz (by linarith)
    have ht := mul_neg_of_neg_of_pos hz (sub_pos.mpr a)
    rw [ite_eq_right ht.not_gt, ite_eq_left ht]
    rw [ite_eq_right p.not_gt, ite_eq_left p, ite_eq_left q]
    split_ifs <;> decide
  · obtain ⟨p,q⟩ := gap_neg (x := x) hz (by linarith)
    have ht := mul_nonneg_of_nonpos_of_nonpos hz.le (sub_nonpos.mpr a)
    rw [ite_eq_right ht.not_gt]
    rw [ite_eq_right p.not_gt, ite_eq_left p, ite_eq_left q]
    split_ifs <;> decide
theorem conflict (z x y l m n d g h e sel: K)
    (sum: AddOK x y z) (hz: Link z l) (hx: Link x m) (hy: Link y n)
    (hd: Diff l oneK d) (hg: Diff m d g) (hh: Diff n d h)
    (he: Diff x y e) (ms: MulOK z e sel)
    (i j k a b c: Nat) (v: D z i) (w: D x j) (s: D y k)
    (p: D g a) (q: D h b) (t: D sel c)
    (no: (rZ.casesFor i &&& rX.casesFor j &&& rY.casesFor k &&&
      rG.casesFor a &&& rH.casesFor b &&& rS.casesFor c) == 0) : False := by
  unfold Link at *
  rw [diffEq hg, diffEq hd, ← hz, ← hx, oneK, ← normOne] at p
  rw [diffEq hh, diffEq hd, ← hz, ← hy, oneK, ← normOne] at q
  rw [← (show z * e = sel from ms), diffEq he] at t
  exact Row.done (sat z x y sum) (Row.step (Row.step (Row.step
    (Row.step (Row.step (rZ.obsBelow _ _ v) (rX.obsBelow _ _ w))
      (rY.obsBelow _ _ s)) (rG.obsBelow _ _ p)) (rH.obsBelow _ _ q)) (rS.obsBelow _ _ t)) no
end OAI.NumberTheory.RankCircuits.Cash.L.Triangle
end
end
-- OAI.NumberTheory.EllipticRank.Inv.Scale
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv
structure Scale where
  J: ℕ
  l: ℕ
  G: ℕ
  M: ℕ
  B: ℝ
  L: ℝ
  large: 10^6 ≤ J
  J_le: J ≤ l
  l_le: (l: ℝ) ^ 32 ≤ L
  L_le: L ^ 32 ≤ G
  G_le: (G: ℝ) ^ 64 ≤ M
  M_le: M ≤ 2 ^ J
  B_le: B ≤ l
  B_ge: 1 ≤ B
namespace Scale
variable (p: Scale)
def disc: ℝ := (p.l: ℝ)⁻¹
def slack (v: ℝ) : ℝ := (p.M: ℝ)⁻¹ + v / p.G
def H: ℝ := (p.M: ℝ) ^ (p.J ^ 4)
def dust: ℝ := p.H⁻¹
def fee (v: ℝ) : ℝ := p.dust + v / (p.G: ℝ) ^ 64
end Scale
end OAI.NumberTheory.EllipticRank.Inv
end
end
-- OAI.NumberTheory.EllipticRank.SAM.Balance
section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth
open Tally Filter ShelfModel
variable {I J K: Obj.{0}} {G: Scale}
set_option synthInstance.maxSize 2048 in
scoped instance (priority:=low) {I: Obj} [Testable I] : HFinite I := Testable.finite
set_option synthInstance.maxSize 2048 in
scoped instance (priority:=low) [Nonempty I] [Nonempty J] : Nonempty (ProdObj I J) :=
  ⟨ipair Classical.ofNonempty Classical.ofNonempty⟩
set_option synthInstance.maxSize 2048 in
scoped instance (priority:=low) [Nonempty J] : Nonempty (Arr I J) :=
  ⟨iconst _ Classical.ofNonempty⟩
set_option synthInstance.maxSize 2048 in
example [Testable I] [Nonempty I] [Testable J] [Nonempty J]
    (f: I → J → G.R) (hf: Legal f) (b: G.R) :
    ravg (fun i => ravg fun j => b + f i j) =
      b + ravg (fun j => ravg fun i => f i j) := by
  have hcomm: ravg (fun i => ravg (f i)) = ravg (fun j => ravg fun i => f i j) :=
    reval_comm (HDist.measure (HDist.unif I)) (HDist.measure (HDist.unif J)) hf
  have hb: Legal (fun _: J => b) := legal_fun fun _ _ _ => (legal_all b).plot
  have hb' : Legal (fun _: I => b) := legal_fun fun _ _ _ => (legal_all b).plot
  have hf' : Legal (fun i => ravg (f i)) :=
    legal_fun fun _ _ h => ((((legal_ravg.app (legal_all J)).app (legal_all (inferInstance : Testable J))).app
      (legal_all (inferInstance : HFinite J))).app (legal_all (inferInstance : Nonempty J))).map (hf.map h)
  simp_rw [fun i => ravg_add hb (hf.app (legal_all i)), ravg_const]
  rw [ravg_add hb' hf', ravg_const, hcomm]
namespace Std
set_option synthInstance.maxSize 2048 in
def Balanced {I J: Type} (f: I → J) : Prop :=
  ∃ K: Type, ∃ e: I ≃ J × K, ∀ i, (e i).1 = f i
namespace Balanced
variable {I J K: Type}
set_option synthInstance.maxSize 2048 in
theorem of_bijective {f: I → J} (h: Function.Bijective f) : Balanced f :=
  ⟨Unit, (Equiv.ofBijective f h).trans (Equiv.prodPUnit J).symm, fun _ => rfl⟩
set_option synthInstance.maxSize 2048 in
theorem equiv (e: I ≃ J) : Balanced e :=
  of_bijective e.bijective
set_option synthInstance.maxSize 2048 in
theorem id: Balanced (fun i: I => i) := equiv (Equiv.refl I)
set_option synthInstance.maxSize 2048 in
theorem fst: Balanced (Prod.fst: I × J → I) :=
  ⟨_, Equiv.refl _, fun _ => rfl⟩
set_option synthInstance.maxSize 2048 in
theorem snd: Balanced (Prod.snd: I × J → J) :=
  ⟨_, Equiv.prodComm .., fun _ => rfl⟩
set_option synthInstance.maxSize 2048 in
theorem comp {f: J → K} {g: I → J} (hf: Balanced f) (hg: Balanced g) :
    Balanced (fun i => f (g i)) := by
  obtain ⟨A,a,ha⟩ := hf
  obtain ⟨B,b,hb⟩ := hg
  refine ⟨A × B, b.trans ((a.prodCongr (.refl B)).trans (Equiv.prodAssoc ..)), ?_⟩
  intro i
  change (a (b i).1).1 = _
  rw [ha,hb]
set_option synthInstance.maxSize 2048 in
theorem prod {L: Type} {f: I → J} {g: K → L} (hf: Balanced f) (hg: Balanced g) :
    Balanced (fun z: I × K => (f z.1,g z.2)) := by
  obtain ⟨A,a,ha⟩ := hf
  obtain ⟨B,b,hb⟩ := hg
  refine ⟨A × B, (a.prodCongr b).trans (Equiv.prodProdProdComm ..), ?_⟩
  intro i
  exact Prod.ext (ha _) (hb _)
set_option synthInstance.maxSize 2048 in
theorem of_dvd [Finite I] [Finite J] (h: Nat.card J ∣ Nat.card I) :
    ∃ f: I → J, Balanced f := by
  obtain ⟨k,hk⟩ := h
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let e: I ≃ J × Fin k := Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hk)
  exact ⟨fun i => (e i).1, _, e, fun _ => rfl⟩
end Balanced
end Std
set_option synthInstance.maxSize 2048 in
def Balanced (f: Arr I J) : Prop :=
   (let v₁ := Transfer.Prog.push _ (fun _ => Type) _ Transfer.Prog.empty I
    let v₂ := Transfer.Prog.push _ (fun _ => Type) _ v₁ J
    let v₃ := Transfer.Prog.push _ (fun p => p.1.2 → p.2) _ v₂ f
    Transfer.Prog.readProp _ (fun p => Std.Balanced p.2) v₃)
set_option synthInstance.maxSize 2048 in
private theorem checkBalanceRep {j : Stage} {A B : Sample → Type}
    (a : Rep j I A) (b : Rep j J B) {f : Arr I J} {F : ∀ i, A i → B i}
    (h : Rep j f F) : Tr j (Balanced f) (fun i => Std.Balanced (F i)) := by
  unfold Balanced
  exact tr_readProp (j := j) ((p : (_ : (_ : Unit) × Type) × Type) × (p.1.2 → p.2))
    (fun p => Std.Balanced p.2) _ (fun w => ⟨⟨⟨(), A w⟩, B w⟩, F w⟩)
    (models_push ((_ : (_ : Unit) × Type) × Type) (fun p => p.1.2 → p.2) (Arr I J) _ f _ F
     (models_push _ (fun _ => Type) _ _ _ _ _
      (models_push _ (fun _ => Type) _ _ _ _ _ models_empty a) b) h)
set_option maxHeartbeats 1500000 in
private theorem checkBalanceEquiv (e : HEquiv I J) : Legal (fun i => e i) := by
  unfold HEquiv.eval
  exact legal_fun fun W _ hx => plot_read _ _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
      (legal_auto I W)) (legal_auto J W)) (legal_auto e W)) hx)
set_option synthInstance.maxSize 2048 in
theorem ravg_equiv [Testable I] [Testable J] [Nonempty I] [Nonempty J]
    (e: HEquiv I J) (f: J → G.R) (hf: Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,legal_fun,Legal.map]) :
    ravg (fun i => f (e i)) = ravg f :=
  ravg_reindex (fun i => e i) (checkBalanceEquiv e) (HEquiv.equiv e).bijective hf
namespace Balanced
set_option synthInstance.maxSize 2048 in
theorem comp {f: Arr J K} {g: Arr I J} (hf: Balanced f) (hg: Balanced g) :
    Balanced (icomp f g) := by
  obtain ⟨a,A,B,hA,hB⟩ := pair_rep_hy I J
  obtain ⟨r,C,hC⟩ := (rep_std a Type).exists_rep K
  obtain ⟨s,F,hF⟩ := (rep_arr (hB.reidx r) hC).exists_rep f
  obtain ⟨t,H,hH⟩ := ((rep_arr hA hB).reidx r |>.reidx s).exists_rep g
  have ha := ((hA.reidx r).reidx s).reidx t
  have hb := ((hB.reidx r).reidx s).reidx t
  have hc := (hC.reidx s).reidx t
  have hu := hF.reidx t
  apply (checkBalanceRep ha hc (rep_icomp ha hb hc hu hH)).mpr
  filter_upwards [(checkBalanceRep hb hc hu).mp hf, (checkBalanceRep ha hb hH).mp hg] with i p q
  exact Std.Balanced.comp (f := F (t i)) (g := H i) p q
set_option synthInstance.maxSize 2048 in
theorem witness {f: Arr I J} (h: Balanced f) :
    ∃ K: Obj.{0}, ∃ e: HEquiv I (ProdObj J K), ∀ i, ifst (e i) = f i := by
  obtain ⟨a,A,B,hA,hB⟩ := pair_rep_hy I J
  obtain ⟨r,F,hF⟩ := (rep_arr hA hB).exists_rep f
  have ha := hA.reidx r
  have hb := hB.reidx r
  revert h
  refine Transfer.finish (j := r.stage) _ (fun i => Std.Balanced (F i) →
    ∃ K: Type, ∃ e: A (r i) ≃ B (r i) × K, ∀ u, (e u).1 = F i u) ?_ (fun _ p => p)
  refine tr_arrow _ _ _ _ (checkBalanceRep ha hb hF) ?_
  refine tr_ex _ _ _ _ (rep_std _ Type) ?_
  intro K s D hD
  have he := rep_equiv (ha.reidx s) (rep_prod (hb.reidx s) hD)
  refine tr_ex _ _ _ _ he ?_
  intro e t E hE
  refine tr_all _ _ _ _ ((ha.reidx s).reidx t) ?_
  intro u w V hV
  have x := ((ha.reidx s).reidx t).reidx w
  have y := ((hb.reidx s).reidx t).reidx w
  have z := (hD.reidx t).reidx w
  exact (rep_ifst y z (rep_hevalEq x (rep_prod y z) (hE.reidx w) hV)).eq_iff
    (rep_ieval x y (((hF.reidx s).reidx t).reidx w) hV)
set_option synthInstance.maxSize 2048 in
theorem test_right [Testable I] [n: Nonempty J] (e: HEquiv I (ProdObj J K)) :
    Testable K := by
  have i: HFinite I := inferInstance
  obtain ⟨a,A,B,hA,hB⟩ := pair_rep_hy I J
  obtain ⟨r,C,hC⟩ := (rep_std a Type).exists_rep K
  obtain ⟨s,E,_⟩ := (rep_equiv (hA.reidx r) (rep_prod (hB.reidx r) hC)).exists_rep e
  have ha := (hA.reidx r).reidx s
  have hb := (hB.reidx r).reidx s
  have hc := hC.reidx s
  have both : ∀ᶠ w in base s.stage, Finite (C (s w)) ∧
      (Nat.card (C (s w)) : ℝ) ≤ Nat.card (A (r (s w))) := by
    filter_upwards [(rep_finite ha).mp i.out,(tr_nonempty _ _ hb).mp n] with w hi hj
    let f : C (s w) → A (r (s w)) := fun k => (E w).symm (Classical.choice hj,k)
    have h : Function.Injective f := by intro x y; simp [f]
    exact ⟨Finite.of_injective _ h, by exact_mod_cast Nat.card_le_card_of_injective _ h⟩
  have finK : HFinite K := ⟨(rep_finite hc).mpr (both.mono fun _ h => h.1)⟩
  have le : (hcard K: (fixed ℝ)) ≤ hcard I :=
    (ple (phnat (rep_hcard hc)) (phnat (rep_hcard ha))).mpr (both.mono fun _ h => h.2)
  apply (testable_iff_card K).mpr
  apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans _ (testable_card I)
  apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
  rw [abs_of_nonneg (trop_hnatCast _),abs_of_nonneg (trop_hnatCast _)]
  exact le
set_option synthInstance.maxSize 2048 in
theorem reindex [Testable I] [Testable J] [Nonempty I] [Nonempty J] {p: Arr I J}
    (h: Balanced p) (f: J → G.R) (hf: Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,legal_fun,Legal.map]) :
    ravg (fun i => f (p i)) = ravg f := by
  obtain ⟨K,e,r⟩ := h.witness
  have := test_right e
  have: Nonempty K := ⟨isnd (e (Classical.arbitrary I))⟩
  simp_rw [← r]
  have hq : Legal (fun z : ProdObj J K => f (ifst z)) :=
    legal_fun fun _ _ a => hf.map (legal_ifst.map a)
  rw [ravg_equiv e _ hq, ravg_prod hq]
  simp
end Balanced
section Product
variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]
set_option synthInstance.maxSize 2048 in
theorem ravg_pair (f: (ProdObj I J) → G.R) (hf: Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,legal_fun,Legal.map]) :
    ravg f = ravg fun i => ravg fun j => f (ipair i j) :=
  ravg_prod hf
set_option synthInstance.maxSize 2048 in
theorem ravg_pair' (f: I → J → G.R) (hf: Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,legal_fun,Legal.map]) :
    ravg (fun i => ravg (f i)) = ravg fun z: ProdObj I J => f (ifst z) (isnd z) := by
  have hp : Legal (fun z : ProdObj I J => f (ifst z) (isnd z)) :=
    legal_fun fun _ _ a => (hf.map (legal_ifst.map a)).app (legal_isnd.map a)
  rw [ravg_prod hp]
  simp
set_option synthInstance.maxSize 2048 in
theorem ravg_swap (f: I → J → G.R) (hf: Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,legal_fun,Legal.map]) :
    ravg (fun i => ravg (f i)) = ravg fun j => ravg fun i => f i j := by
  exact reval_comm (HDist.measure (HDist.unif I)) (HDist.measure (HDist.unif J)) hf
variable [Testable K] [Nonempty K]
set_option synthInstance.maxSize 2048 in
theorem Balanced.into {p: Arr (ProdObj I J) K} (h: Balanced p) (f: K → G.R)
    (hf: Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,legal_fun,Legal.map]) :
    ravg f = ravg fun i => ravg fun j => f (p (ipair i j)) := by
  exact (h.reindex f hf).symm.trans (ravg_pair _ (legal_fun fun _ _ a =>
    hf.map ((legal_ieval_const p).map a)))
set_option synthInstance.maxSize 2048 in
theorem Balanced.onto {p: Arr K (ProdObj I J)} (h: Balanced p) (f: I → J → G.R)
    (hf: Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,legal_fun,Legal.map]) :
    ravg (fun i => ravg (f i)) = ravg fun k => f (ifst (p k)) (isnd (p k)) := by
  have hp : Legal (fun z : ProdObj I J => f (ifst z) (isnd z)) :=
    legal_fun fun _ _ a => (hf.map (legal_ifst.map a)).app (legal_isnd.map a)
  exact (ravg_pair' f hf).trans (h.reindex _ hp).symm
set_option synthInstance.maxSize 2048 in
theorem ravg_expand (e: HEquiv (ProdObj I J) K)
    (f: K → G.R) (hf: Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,legal_fun,Legal.map]) :
    ravg f = ravg fun i => ravg fun j => f (e (ipair i j)) := by
  exact (ravg_equiv e f hf).symm.trans (ravg_pair _ (legal_fun fun _ _ a =>
    hf.map ((checkBalanceEquiv e).map a)))
set_option synthInstance.maxSize 2048 in
theorem ravg_contract (e: HEquiv K (ProdObj I J))
    (f: I → J → G.R) (hf: Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,legal_fun,Legal.map]) :
    ravg (fun i => ravg (f i)) = ravg fun k => f (ifst (e k)) (isnd (e k)) := by
  have hp : Legal (fun z : ProdObj I J => f (ifst z) (isnd z)) :=
    legal_fun fun _ _ a => (hf.map (legal_ifst.map a)).app (legal_isnd.map a)
  exact (ravg_pair' f hf).trans (ravg_equiv e _ hp).symm
end Product
section Refresh
variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]
set_option synthInstance.maxSize 2048 in
theorem ravg_refresh
    (read: I → J) (write: I → J → I)
    (undo: ∀ i j, write (write i j) (read i) = i)
    (get: ∀ i j, read (write i j) = j)
    (f: I → G.R)
    (lr: Legal read := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,legal_fun,Legal.map])
    (lw: Legal write := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,legal_fun,Legal.map])
    (lf: Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,legal_fun,Legal.map]) :
    ravg f = ravg fun i => ravg fun j => f (write i j) := by
  let e: (ProdObj I J) → (ProdObj I J) :=
    fun p => ipair (write (ifst p) (isnd p)) (read (ifst p))
  have he: Function.Involutive e := fun p => by simp [e,undo,get]
  have hp : Legal (fun z : ProdObj I J => f (ifst z)) :=
    legal_fun fun _ _ a => lf.map (legal_ifst.map a)
  have le : Legal e := legal_fun fun _ _ a =>
    (legal_ipair.map ((lw.map (legal_ifst.map a)).app (legal_isnd.map a))).app
      (lr.map (legal_ifst.map a))
  have H := ravg_reindex e le he.bijective hp
  have l : Legal (fun i j => f (write i j)) :=
    legal_fun fun _ _ u => plot_fun fun _ r _ v => lf.map ((lw.map (u.reindex r)).app v)
  rw [ravg_pair' _ l]
  simp only [e,ifst_ipair] at H
  rw [H,ravg_pair _ hp]
  simp
end Refresh
open scoped Classical in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1500000 in
def put (x: Arr I J) (i: I) (j: J) : Arr I J :=
  let v₁ := Transfer.Prog.push _ (fun _ => Type) _ Transfer.Prog.empty I
  let v₂ := Transfer.Prog.push _ (fun _ => Type) _ v₁ J
  let v₃ := Transfer.Prog.push _ (fun p => p.1.2 → p.2) _ v₂ x
  let v₄ := Transfer.Prog.push _ (fun p => p.1.1.2) _ v₃ i
  let v₅ := Transfer.Prog.push _ (fun p => p.1.1.2) _ v₄ j
  Transfer.Prog.read _ (fun p => p.1.1.1.1.2 → p.1.1.1.2)
    (fun p => Function.update p.1.1.2 p.1.2 p.2) v₅ (Arr I J) (by
      obtain ⟨a,A,B,hA,hB⟩ := pair_rep_hy I J
      have m₁ := Transfer.Prog.models_push _ (fun _ => Type) _ _ I _ _
        Transfer.Prog.models_empty hA
      have m₂ := Transfer.Prog.models_push _ (fun _ => Type) _ v₁ J _ _ m₁ hB
      have harr: Rep a (Arr I J) (fun k => A k → B k) :=
        rep_arr hA hB
      obtain ⟨r,X,hX⟩ := harr.exists_rep x
      obtain ⟨s,U,hU⟩ := (hA.reidx r).exists_rep i
      obtain ⟨t,V,hV⟩ := ((hB.reidx r).reidx s).exists_rep j
      have m₃ := Transfer.Prog.models_push _ (fun p => p.1.2 → p.2) _ v₂ x _ _ (m₂.reidx r) hX
      have m₄ := Transfer.Prog.models_push _ (fun p => p.1.1.2) _ v₃ i _ _ (m₃.reidx s) hU
      have m₅ := Transfer.Prog.models_push _ (fun p => p.1.1.2) _ v₄ j _ _ (m₄.reidx t) hV
      exact Transfer.Prog.fits _ _ _ _ _ _ m₅ (((harr.reidx r).reidx s).reidx t))
set_option maxHeartbeats 1500000 in
private theorem checkBalancePut {a : Stage} {A B : Sample → Type}
    (ha : Rep a I A) (hb : Rep a J B)
    {x : Arr I J} {X : ∀ w, A w → B w} (hx : Rep a x X)
    {i : I} {U : ∀ w, A w} (hi : Rep a i U)
    {j : J} {V : ∀ w, B w} (hj : Rep a j V) :
    Rep a (put x i j) (fun w => by classical exact Function.update (X w) (U w) (V w)) := by
  classical
  unfold put
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ models_empty ha) hb) hx) hi) hj)
set_option maxHeartbeats 1500000 in
private theorem checkBalancePutLegal (i : I) :
    Legal (fun x : Arr I J => fun j => put x i j) := by
  unfold put
  exact legal_fun fun _ _ hx => plot_fun fun W r _ hj => plot_read _ _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
      (legal_auto empty W) (legal_auto I W)) (legal_auto J W)) (hx.reindex r)) (legal_auto i W)) hj)
set_option synthInstance.maxSize 2048 in
@[simp] theorem put_here (x: Arr I J) (i: I) (j: J) : put x i j i = j := by
  obtain ⟨a,A,B,hA,hB⟩ := pair_rep_hy I J
  obtain ⟨r,X,hX⟩ := (rep_arr hA hB).exists_rep x
  obtain ⟨s,U,hU⟩ := (hA.reidx r).exists_rep i
  obtain ⟨t,V,hV⟩ := ((hB.reidx r).reidx s).exists_rep j
  have ha := ((hA.reidx r).reidx s).reidx t
  have hb := ((hB.reidx r).reidx s).reidx t
  have hp := checkBalancePut ha hb ((hX.reidx s).reidx t) (hU.reidx t) hV
  apply ((rep_ieval ha hb hp (hU.reidx t)).eq_iff hV).mpr
  classical
  exact Eventually.of_forall fun _ => Function.update_self ..
set_option synthInstance.maxSize 2048 in
@[simp] theorem put_other (x: Arr I J) {i k: I} (j: J) (ne: k ≠ i) :
    put x i j k = x k := by
  obtain ⟨a,A,B,hA,hB⟩ := pair_rep_hy I J
  obtain ⟨r,X,hX⟩ := (rep_arr hA hB).exists_rep x
  obtain ⟨s,U,hU⟩ := (hA.reidx r).exists_rep i
  obtain ⟨t,V,hV⟩ := ((hB.reidx r).reidx s).exists_rep j
  have ha := ((hA.reidx r).reidx s).reidx t
  have hb := ((hB.reidx r).reidx s).reidx t
  obtain ⟨u,W,hW⟩ := ha.exists_rep k
  have hx := (hX.reidx s).reidx t
  have hp := checkBalancePut ha hb hx (hU.reidx t) hV
  apply ((rep_ieval (ha.reidx u) (hb.reidx u) (hp.reidx u) hW).eq_iff
    (rep_ieval (ha.reidx u) (hb.reidx u) (hx.reidx u) hW)).mpr
  classical
  exact ((tr_not _ _ (hW.eq_iff ((hU.reidx t).reidx u))).mp ne).mono fun _ p =>
    Function.update_of_ne p _ _
set_option synthInstance.maxSize 2048 in
theorem ravg_put [Testable J] [Testable (Arr I J)] [Nonempty J]
    (i: I) (f: (Arr I J) → G.R) (lf: Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,legal_fun,Legal.map]) :
    ravg f = ravg fun x => ravg fun j => f (put x i j) :=
  ravg_refresh (fun x: Arr I J => x i) (fun x j => put x i j)
    (by
      intro x j
      apply arr_ext
      intro k
      by_cases hk: k = i
      · subst k; rw [put_here]
      · rw [put_other _ _ hk,put_other _ _ hk]) (fun x j => put_here x i j) f
    (legal_fun fun _ _ h => (((legal_ieval.app (legal_all I)).app (legal_all J)).map h).app
      (legal_all i).plot) (checkBalancePutLegal i) lf
set_option synthInstance.maxSize 2048 in
abbrev Bit := fixed Bool
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1500000 in
theorem ravg_bit (f: Bit → G.R) (h: Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,legal_fun,Legal.map]) :
    ravg f = (f (std false) + f (std true)) / 2 := by
  unfold ravg
  obtain ⟨a,ha⟩ := h.approxRes
  have t := reval_approx (HDist.measure (HDist.unif Bit)) (legal_ieval_const a) ha
  have e: hexpect (HDist.unif Bit) (fun i => a i) = (a (std false) + a (std true)) / 2 := by
    obtain ⟨r,F,hF⟩ := (rep_arr (rep_std .first Bool) (rep_std .first ℝ)).exists_rep a
    have hb := rep_std r.stage Bool
    have hr := rep_std r.stage ℝ
    have hs : Rep r.stage (HFinset.univ Bit) (fun _ => (Finset.univ : Finset Bool)) := by
      have hu : Rep r.stage (HFinset.univ Bit)
          (fun _ => @Finset.univ Bool (Fintype.ofFinite Bool)) :=
        HFinset.rep_allS hb (inferInstance : HFinite Bit).out (fun _ => inferInstance)
      rw [Subsingleton.elim (Fintype.ofFinite Bool) (inferInstance : Fintype Bool)] at hu
      exact hu
    have hm := HDist.rep_measure hb (HDist.rep_uniform hb hs
      ⟨Classical.ofNonempty,HFinset.mem_univ _⟩ (fun _ => Finset.univ_nonempty))
    have he := rep_heval hb hm (fun i => a i) F (fun _ s _ h =>
      rep_ieval (hb.reidx s) (hr.reidx s) (hF.reidx s) h)
    apply (he.eq_iff (pd (pa (rep_ieval hb hr hF (rep_std _ false))
        (rep_ieval hb hr hF (rep_std _ true))) (rep_std _ (2 : ℝ)))).mpr
    apply Eventually.of_forall
    intro w
    let a := F w
    rw [FProb.eval_uniform]
    trans ((∑ i, a i) / ↑(Fintype.card Bool))
    · unfold Fintype.card; congr!
    · simp [a,add_comm]
  unfold hexpect at e
  rw [e] at t
  unfold rexpect
  have ha₀ := ha (std false)
  have ha₁ := ha (std true)
  have m₀: G.Mod (a (std false)) := by
    simpa only [sub_add_cancel] using (Scale.Tiny.mod ha₀).add (f (std false)).mod
  have m₁: G.Mod (a (std true)) := by
    simpa only [sub_add_cancel] using (Scale.Tiny.mod ha₁).add (f (std true)).mod
  have two: G.Mod 2 := by simpa only [one_add_one_eq_two] using (G.mod_one.add G.mod_one)
  have nt: ¬ G.Tiny 2 := by
    intro h₂
    apply h₂
    exact ⟨0, by norm_num⟩
  rw [← Scale.res_eq t, Scale.res_div (m₀.add m₁) two nt, Scale.res_add m₀ m₁,
    Scale.res_eq ha₀,Scale.res_eq ha₁,Scale.res_ofNat]
end OAI.NumberTheory.EllipticRank.SAM
end
end
-- OAI.NumberTheory.EllipticRank.SAM.Clock
section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → PM
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow (of_abs_le mono_scale scale_self)
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow renaming add → padd, trans → ptrans
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much renaming abs_lt → pabs
set_option synthInstance.maxSize 2048 in
structure Clock (G:Scale) where
  L:(fixed ℕ)
  g:(fixed ℕ)
  g_inf:(PM 2 1 ((g:(fixed ℝ))))
  g_le:g ≤ L
  N_mod:G.Mod ((2^(L*g^3):(fixed ℕ)):(fixed ℝ))
  room:(2:(fixed ℕ)) ^ ((2^L:(fixed ℕ))^10) ≤ horizonN
variable {G:Scale}
namespace Clock
variable (c:Clock G)
set_option synthInstance.maxSize 2048 in
def q:(fixed ℕ):=2^c.L
set_option synthInstance.maxSize 2048 in
def S:(fixed ℕ):=2^(c.L*c.g)
set_option synthInstance.maxSize 2048 in
def M:(fixed ℕ):=2^(c.L*c.g^2)
set_option synthInstance.maxSize 2048 in
def N:(fixed ℕ):=2^(c.L*c.g^3)
set_option synthInstance.maxSize 2048 in
def t:(fixed ℕ):=c.L*c.g
set_option synthInstance.maxSize 2048 in
class Fast:Prop where
  gossip:G.Mod ((2^(c.t ^ 2):(fixed ℕ)):(fixed ℝ))
end Clock
set_option synthInstance.maxSize 2048 in
theorem nat_bdd (n:ℕ):(Grow 2 ((n:(fixed ℝ))) 1):=by
  exact grow_std (n:ℝ)
set_option synthInstance.maxSize 2048 in
theorem pow_mod (x:(fixed ℝ)) (n:ℕ):(Grow x (x ^ n) 1):=
  by simpa using OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.pow (show (Grow x x 1) from ⟨1,by simpa using (le_max_right (2:(fixed ℝ)) |x|)⟩) n
set_option synthInstance.maxSize 2048 in
private theorem much_of_pow {x y:(fixed ℝ)} (hx:2 ≤ x)
    (h: ∀ n:ℕ,x ^ n < y):(PM x 1 y):=by
  rintro ⟨n,hn⟩
  rw [abs_one,mul_one,abs_of_pos (show 0 < x by linarith),max_eq_right hx] at hn
  exact (h n).not_ge ((le_abs_self y).trans hn)
set_option synthInstance.maxSize 2048 in
theorem two_fast (x:(fixed ℕ)) (h:(PM 2 1 ((x:(fixed ℝ))))) :
    (PM ((x:(fixed ℝ))) 1 (((2^x:(fixed ℕ)):(fixed ℝ)))):=by
  have low:0 ≤ (x:(fixed ℝ)):=by simpa using (hnatCast_le.mpr (show 0 ≤ x from zero_le):((0:(fixed ℕ)):(fixed ℝ)) ≤ x)
  apply much_of_pow (by
    by_contra! e
    exact h ⟨1,by rw [abs_of_nonneg low]; norm_num; exact e.le⟩)
  intro n
  obtain ⟨N,hN⟩:=Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt n (by norm_num:(1:ℝ)<2)).eventually
      (gt_mem_nhds zero_lt_one))
  have hh:(N:(fixed ℝ)) ≤ x:=by
    by_contra! lt
    apply h
    obtain ⟨m,hm⟩:=nat_bdd N
    refine ⟨m,le_trans ?_ hm⟩
    rw [abs_of_nonneg low]
    exact lt.le.trans (le_abs_self _)
  obtain ⟨j₀,u₀,hu₀⟩:=exists_rep_hy (x)
  revert hh
  refine Transfer.finish (j:=j₀) _ (fun k₀ => ((N:ℝ) ≤ (u₀ k₀)) → ((u₀ k₀):ℝ) ^ n < (((2:ℕ)^(u₀ k₀):ℕ):ℝ)) (tr_arrow _ _ _ _ (ple (rep_std j₀ (N:ℝ)) (phnat hu₀)) (plt (pnp n (phnat hu₀)) (phnat (ppow (rep_std j₀ (2:ℕ)) hu₀)))) ?_
  intro k₀ hh
  let x:=u₀ k₀
  simpa using (div_lt_one (by positivity)).mp (hN x (by exact_mod_cast hh))
set_option synthInstance.maxSize 2048 in
theorem two_gap (x y:(fixed ℕ)) (hx:1 ≤ (x:(fixed ℝ))) (h:(PM 2 ((x:(fixed ℝ))) y)) :
    (PM (((2^x:(fixed ℕ)):(fixed ℝ))) 1 (((2^y:(fixed ℕ)):(fixed ℝ)))):=by
  apply much_of_pow
  · obtain ⟨j₀,u₀,hu₀⟩:=exists_rep_hy (x)
    revert hx
    refine Transfer.finish (j:=j₀) _ (fun k₀ => (1 ≤ ((u₀ k₀):ℝ)) → (2:ℝ) ≤ (((2:ℕ)^(u₀ k₀):ℕ):ℝ)) (tr_arrow _ _ _ _ (ple (po j₀) (phnat hu₀)) (ple (rep_std j₀ (2:ℝ)) (phnat (ppow (rep_std j₀ (2:ℕ)) hu₀)))) ?_
    intro k₀ hx
    have : u₀ k₀ ≠ 0:=by intro he; rw [he] at hx; norm_num at hx
    exact_mod_cast le_self_pow₀ (by decide:1 ≤ (2:ℕ)) this
  intro n
  have hh:(x:(fixed ℝ)) * n < y:=by
    by_contra! e
    apply h
    obtain ⟨k,hk⟩:=nat_bdd n
    refine ⟨k,?_⟩
    have hy:0 ≤ (y:(fixed ℝ)):=by simpa using (hnatCast_le.mpr (show 0 ≤ y from zero_le):((0:(fixed ℕ)):(fixed ℝ)) ≤ y)
    rw [abs_of_nonneg hy,abs_of_nonneg (zero_le_one.trans hx)]
    rw [abs_one,mul_one,abs_of_nonneg (Nat.cast_nonneg _)] at hk
    exact e.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hk (zero_le_one.trans hx))
  obtain ⟨j₀,u₀,u₁,hu₀,hu₁⟩:=pair_rep_hy (x) (y)
  revert hh
  refine Transfer.finish (j:=j₀) _ (fun k₀ => (((u₀ k₀):ℝ) * n < (u₁ k₀)) → ((((2:ℕ)^(u₀ k₀):ℕ):ℝ)) ^ n < (((2:ℕ)^(u₁ k₀):ℕ):ℝ)) (tr_arrow _ _ _ _ (plt (pm (phnat hu₀) (rep_std j₀ (n:ℝ))) (phnat hu₁)) (plt (pnp n (phnat (ppow (rep_std j₀ (2:ℕ)) hu₀))) (phnat (ppow (rep_std j₀ (2:ℕ)) hu₁)))) ?_
  intro k₀ hh
  push_cast
  rw [←pow_mul]
  exact pow_lt_pow_right₀ (by norm_num) (by exact_mod_cast hh)
set_option synthInstance.maxSize 2048 in
theorem two_mod (x y:(fixed ℕ)) (h:(Grow 2 ((x:(fixed ℝ))) y)) :
    (Grow (((2^y:(fixed ℕ)):(fixed ℝ))) (((2^x:(fixed ℕ)):(fixed ℝ))) 1):=by
  obtain ⟨n,hn⟩:=h
  refine ⟨2^n,?_⟩
  obtain ⟨j₀,u₀,u₁,hu₀,hu₁⟩:=pair_rep_hy (x) (y)
  rw [abs_of_nonneg (trop_hnatCast x),abs_of_pos zero_lt_two,
    max_eq_left le_rfl,abs_of_nonneg (trop_hnatCast y)] at hn
  rw [abs_one,mul_one,abs_of_nonneg (trop_hnatCast _),abs_of_nonneg (trop_hnatCast _)]
  revert hn
  refine Transfer.finish (j:=j₀) _ _ (tr_arrow _ _ _ _
    (ple (phnat (α:=ℝ) hu₀) (pm (pnp n (rep_std j₀ (2:ℝ))) (phnat hu₁)))
    (ple (phnat (ppow (rep_std j₀ (2:ℕ)) hu₀)) (pnp (2^n)
      (pmax (rep_std j₀ (2:ℝ)) (phnat (ppow (rep_std j₀ (2:ℕ)) hu₁)))))) ?_
  intro k₀ hn
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
  push_cast
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  rw [mul_comm]
  exact_mod_cast hn
variable (c:Clock G)
set_option synthInstance.maxSize 2048 in
theorem Clock.g_trigger:(PM 2 1 ((c.g:(fixed ℝ)))) ∧ (c.g:(fixed ℝ)) ≤ c.L:=by
  exact ⟨c.g_inf,hnatCast_le.mpr c.g_le⟩
set_option synthInstance.maxSize 2048 in
theorem Clock.L_trigger :
    (PM 2 1 ((c.L:(fixed ℝ)))) ∧ (PM ((c.L:(fixed ℝ))) 1 ((c.q:(fixed ℝ)))):=by
  have h:(PM 2 1 ((c.L:(fixed ℝ)))):=by
    rintro ⟨m,hm⟩
    apply c.g_inf
    refine ⟨m,le_trans ?_ hm⟩
    have pos:0 ≤ (c.g:(fixed ℝ)):=by
      simpa using (hnatCast_le.mpr (show 0 ≤ c.g from zero_le):((0:(fixed ℕ)):(fixed ℝ)) ≤ c.g)
    rw [abs_of_nonneg pos]
    exact c.g_trigger.2.trans (le_abs_self _)
  exact ⟨h,two_fast _ h⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 600000 in
private theorem clockStepBound (k:ℕ) :
    (1:(fixed ℝ)) ≤ ((c.L*c.g^k:(fixed ℕ)):(fixed ℝ)) ∧
    PM 2 ((c.L*c.g^k:(fixed ℕ)):(fixed ℝ)) ((c.L*c.g^(k+1):(fixed ℕ)):(fixed ℝ)):=by
  simp only [hnatCast_mul,hnatCast_pow]
  have gl:1 ≤ (c.g:(fixed ℝ)):=by
    have h:=pabs c.g_inf
    rw [abs_one,abs_of_nonneg (trop_hnatCast _)] at h
    exact h.le
  let X:=(c.L:(fixed ℝ)) * (c.g:(fixed ℝ))^k
  have hx:1 ≤ X:=one_le_mul_of_one_le_of_one_le (gl.trans c.g_trigger.2) (one_le_pow₀ gl)
  refine ⟨hx,?_⟩
  rintro ⟨m,hm⟩
  have e:(c.L:(fixed ℝ))*(c.g:(fixed ℝ))^(k+1) = X * (c.g:(fixed ℝ)):=by rw [pow_succ,← mul_assoc]
  have hp:=zero_lt_one.trans_le hx
  change |(c.L:fixed ℝ)*(c.g:fixed ℝ)^(k+1)| ≤ _ * |X| at hm
  rw [e,abs_mul,mul_comm |X|] at hm
  exact c.g_inf ⟨m,by rw [abs_one,mul_one]; exact le_of_mul_le_mul_right hm (abs_pos.mpr hp.ne')⟩
set_option synthInstance.maxSize 2048 in
theorem Clock.N_trigger :
    G.Mod c.N ∧ (PM ((c.M:(fixed ℝ))) 1 ((c.N:(fixed ℝ)))):=by
  constructor
  · exact c.N_mod
  · exact two_gap _ _ (clockStepBound c 2).1 (clockStepBound c 2).2
set_option synthInstance.maxSize 2048 in
theorem Clock.M_trigger :
    (PM ((c.M:(fixed ℝ))) 1 G.v) ∧ (PM ((c.S:(fixed ℝ))) 1 ((c.M:(fixed ℝ)))):=by
  constructor
  · intro hg
    have hs:=c.N_trigger
    apply hs.2
    apply mono_scale hs.1
    unfold OAI.NumberTheory.RankCircuits.Growth.scale
    rwa [abs_of_pos (zero_lt_two.trans_le G.two_le),max_eq_right G.two_le]
  · have h:=clockStepBound c 1
    simp only [Nat.reduceAdd,pow_one,pow_zero,mul_one] at h
    exact two_gap _ _ h.1 h.2
set_option synthInstance.maxSize 2048 in
theorem Clock.S_trigger :
    (PM ((c.S:(fixed ℝ))) 1 G.v) ∧ (PM ((c.q:(fixed ℝ))) 1 ((c.S:(fixed ℝ)))):=by
  constructor
  · intro hg
    have hs:=c.M_trigger
    apply hs.1
    obtain ⟨k,hk⟩:=hg
    refine ⟨k,hk.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply pow_le_pow_left₀ (lt_of_lt_of_le zero_lt_two (le_max_left _ _)).le
    apply max_le_max le_rfl
    by_contra! lt
    apply hs.2
    exact ⟨1,by rw [pow_one,abs_one,mul_one]; exact lt.le.trans (le_max_right _ _)⟩
  · have h:=clockStepBound c 0
    simp only [Nat.reduceAdd,pow_one,pow_zero,mul_one] at h
    exact two_gap _ _ h.1 h.2
set_option synthInstance.maxSize 2048 in
theorem Clock.q_trigger :
    (PM ((c.q:(fixed ℝ))) 1 G.v) ∧ (PM 2 1 ((c.q:(fixed ℝ)))):=by
  constructor
  · intro hg
    have hs:=c.S_trigger
    apply hs.1
    obtain ⟨k,hk⟩:=hg
    refine ⟨k,hk.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply pow_le_pow_left₀ (lt_of_lt_of_le zero_lt_two (le_max_left _ _)).le
    apply max_le_max le_rfl
    by_contra! lt
    apply hs.2
    exact ⟨1,by rw [pow_one,abs_one,mul_one]; exact lt.le.trans (le_max_right _ _)⟩
  · exact fun h => c.L_trigger.2 (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.weaken h)
set_option synthInstance.maxSize 2048 in
theorem Clock.t_trigger:(c.t:(fixed ℝ)) = (c.L:(fixed ℝ))*c.g:=hnatCast_mul _ _
set_option synthInstance.maxSize 2048 in
def Clock.d:G.R:=G.res c.q
private lemma stepSize {x y:fixed ℝ} (h:PM x 1 y):scale x ≤ |y|:= by
  exact (lt_of_not_ge fun e=>h ⟨1,by simpa [scale] using e⟩).le
private lemma smallClock {x:fixed ℝ} (h:PM x 1 G.v):G.Mod x:=
  ⟨1,by rw [pow_one,abs_one,mul_one]; exact ((le_max_right _ _).trans (stepSize h)).trans (le_max_right _ _)⟩
private lemma stepRes {v y:fixed ℝ} {a:G.R} (p:G.Mod y) (b:PM v 1 y)
    (ha:Grow v (scale a.val) 1):PM a 1 (G.res y):= by
  rintro ⟨n,e⟩
  have h:Grow a.val (G.res y).val 1:= by
    refine ⟨n,?_⟩
    rw [←Scale.R.val_le,Scale.R.val_abs,Scale.R.val_mul,Scale.R.val_pow,Scale.R.val_max,
      Scale.R.val_ofNat,Scale.R.val_abs,Scale.R.val_abs,Scale.R.val_one] at e
    exact e
  have j:Grow v (y-(G.res y).val) 1:=of_abs_le (pabs (Scale.res_approx p)).le
  apply b
  simpa only [sub_add_cancel] using padd j (mono_scale h ha)
example:PM 2 1 c.d:=stepRes (smallClock c.q_trigger.1) c.q_trigger.2 (by
  rw [Scale.R.val_ofNat]; exact scale_self _)
example:G.Mod (((c.q*c.t:fixed ℕ):fixed ℝ) + c.t):=by
  have q:=smallClock c.q_trigger.1
  have l:G.Mod c.L:=ptrans (of_abs_le ((le_max_right _ _).trans (stepSize c.L_trigger.2))) q
  have g:G.Mod c.g:=ptrans (of_abs_le (by
    rw [abs_of_nonneg (trop_hnatCast _),abs_of_nonneg (trop_hnatCast _)]
    exact c.g_trigger.2)) l
  rw [hnatCast_mul,c.t_trigger]
  exact (q.mul (l.mul g)).add (l.mul g)
example:PM c.d 1 (G.res c.M):=by
  apply stepRes (smallClock c.M_trigger.1) c.M_trigger.2
  have a:=pabs (Scale.res_approx (smallClock c.q_trigger.1))
  have b:=stepSize c.S_trigger.2
  have d:|c.d.val| ≤ scale (c.S:fixed ℝ)+1:=by
    rw [abs_one] at a
    unfold Clock.d
    have h:=abs_sub_le (G.res c.q).val (c.q:fixed ℝ) 0
    rw [sub_zero,sub_zero,abs_sub_comm (G.res c.q).val] at h
    exact h.trans (by rw [add_comm]; exact add_le_add (((le_max_right _ _).trans b).trans (le_max_right _ _)) a.le)
  refine ⟨2,?_⟩
  rw [abs_of_pos (scale_pos _),abs_one,mul_one]
  change max 2 |c.d.val| ≤ scale (c.S:fixed ℝ)^2
  have hp:=two_le_scale (c.S:fixed ℝ)
  apply max_le <;> nlinarith only [hp,d]
set_option synthInstance.maxSize 2048 in
theorem Clock.testable {A:Obj} [HFinite A] {n:(fixed ℕ)}
    (h:hcard A ≤ 2^n) (w:(Grow 2 ((n:(fixed ℝ))) ((c.q:(fixed ℝ))^10))):Testable A:=by
  have hp:(hcard A:(fixed ℝ)) ≤ ((2^n:(fixed ℕ)):(fixed ℝ)):=hnatCast_le.mpr h
  have r:((2^(c.q^10):(fixed ℕ)):(fixed ℝ)) ≤ horizonH:=hnatCast_le.mpr c.room
  rw [testable_iff_card]
  have hu:=two_mod n (c.q^10) (by rwa [hnatCast_pow])
  obtain ⟨m,hm⟩:=hu
  refine ⟨m,le_trans ?_ (le_trans hm ?_)⟩
  · have ha:0 ≤ (hcard A:(fixed ℝ)):=by
      simpa using (hnatCast_le.mpr (show 0 ≤ hcard A from zero_le):((0:(fixed ℕ)):(fixed ℝ)) ≤ hcard A)
    rw [abs_of_nonneg ha]
    exact hp.trans (le_abs_self _)
  · have ht:0 ≤ ((2^(c.q^10):(fixed ℕ)):(fixed ℝ)):=by
      simpa using (hnatCast_le.mpr (show 0 ≤ (2:(fixed ℕ))^(c.q^10) from zero_le) :
        ((0:(fixed ℕ)):(fixed ℝ)) ≤ ((2^(c.q^10):(fixed ℕ)):(fixed ℝ)))
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) _ _
    rw [abs_of_nonneg ht]
    exact max_le_max le_rfl (r.trans (le_abs_self _))
set_option synthInstance.maxSize 2048 in
theorem Clock.depth [c.Fast] (n:(fixed ℕ)) (w:(Grow 2 ((n:(fixed ℝ))) ((c.t:(fixed ℝ))^2))) :
    G.Mod ((2^n:(fixed ℕ)):(fixed ℝ)):=by
  apply mono_scale (two_mod n (c.t^2) (by rwa [hnatCast_pow]))
  have h:=Clock.Fast.gossip (c:=c)
  unfold OAI.NumberTheory.RankCircuits.Growth.scale
  exact Scale.Mod.max (by exact ⟨1,by rw [pow_one,abs_one,mul_one,abs_of_pos zero_lt_two]; exact le_max_left _ _⟩) h.abs
end OAI.NumberTheory.EllipticRank.SAM
end
end
-- OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Data
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
structure LocalData (R K: Type) (p: ℕ) [CommRing R] [Field K] where
  c: ℝ
  pos: 0 < c
  φ: R →+* K
  pi: K
  pi_spec: pi ^ (p - 1) = -(p: K)
  s: K
  s_spec: s ^ (p ^ 2) = (p: K)⁻¹ ^ (p - 1)
namespace LocalData
variable {R K: Type} [CommRing R] [Field K] {p: ℕ} (D: LocalData R K p)
def beta: ℝ := D.c * (((p: ℝ) - 1) / (p: ℝ) ^ 2) * Real.log p
theorem beta_pos [Fact p.Prime] : 0 < D.beta := by
  have hp: 1 < (p: ℝ) := by exact_mod_cast (Fact.out: p.Prime).one_lt
  exact mul_pos (mul_pos D.pos (div_pos (sub_pos.mpr hp) (pow_pos (lt_trans zero_lt_one hp) _)))
    (Real.log_pos hp)
def coeff (j: ℕ) : K := D.pi ^ j / j.factorial
section
variable [CharZero K]
def exp (n: ℕ) : PowerSeries K :=
  PowerSeries.rescale (D.pi * D.s ^ n) (PowerSeries.exp K)
theorem coeff_exp (n j: ℕ) :
    PowerSeries.coeff j (D.exp n) = D.coeff j * (D.s ^ n) ^ j := by
  simp only [exp, coeff, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, mul_pow, map_div₀,
    map_one, map_natCast]
  ring
variable [Fact p.Prime]
theorem pi_ne_zero: D.pi ≠ 0 := by
  intro h
  have hp: p.Prime := Fact.out
  have h' := D.pi_spec
  rw [h, zero_pow (Nat.sub_pos_of_lt hp.one_lt).ne'] at h'
  exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) h'.symm
theorem coeff_ne_zero (j: ℕ) : D.coeff j ≠ 0 :=
  div_ne_zero (pow_ne_zero _ D.pi_ne_zero) (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
theorem s_ne_zero: D.s ≠ 0 := by
  intro h
  have hp: p.Prime := Fact.out
  have h' := D.s_spec
  rw [h, zero_pow (pow_ne_zero _ hp.ne_zero)] at h'
  exact pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)) h'.symm
end
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
-- OAI.NumberTheory.RankCircuits.Leaf.Prob
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.RankCircuits.Leaf
structure Prob (A: Type*) where
  avg: (A → ℝ) → ℝ
  avg_const: ∀ c, avg (fun _ => c) = c
  avg_add (f g: A → ℝ) : avg (fun x => f x + g x) = avg f + avg g
  mul_avg (c: ℝ) (f: A → ℝ) : c * avg f = avg (fun x => c * f x)
  avg_mono {f g: A → ℝ} : (∀ x, f x ≤ g x) → avg f ≤ avg g
namespace Prob
variable {A B C D: Type*} (p: Prob A)
theorem ext {p q: Prob A} (h: ∀ f, p.avg f = q.avg f) : p = q := by
  cases p; cases q; congr; exact funext h
theorem avg_congr {f g: A → ℝ} (h: ∀ x, f x = g x) : p.avg f = p.avg g :=
  congrArg _ (funext h)
theorem avg_mul (f: A → ℝ) (c: ℝ) : p.avg f * c = p.avg (fun x => f x * c) := by
  rw [mul_comm, mul_avg]
  exact p.avg_congr fun _ => mul_comm ..
theorem avg_neg (f: A → ℝ) : p.avg (fun x => - f x) = -p.avg f := by
  simpa using (p.mul_avg (-1) f).symm
theorem avg_sub (f g: A → ℝ) :
    p.avg (fun x => f x - g x) = p.avg f - p.avg g := by
  simp only [sub_eq_add_neg, avg_add, avg_neg]
theorem avg_le {f: A → ℝ} {c: ℝ} (h: ∀ x, f x ≤ c) : p.avg f ≤ c :=
  (p.avg_mono h).trans (p.avg_const _).le
theorem le_avg {f: A → ℝ} {c: ℝ} (h: ∀ x, c ≤ f x) : c ≤ p.avg f :=
  (p.avg_const _).symm.le.trans (p.avg_mono h)
theorem avg_sum (s: Finset B) (f: A → B → ℝ) :
    p.avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, p.avg (fun x => f x i) := by
  induction s using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, avg_add, ih]
theorem nonempty (p: Prob A) : Nonempty A := by
  by_contra! h
  simpa [avg_const] using p.avg_congr (f := fun _ => 0) (g := fun _ => 1) (fun a => isEmptyElim a)
def event (s: A → Prop) : ℝ :=
  p.avg fun x => if s x then 1 else 0
theorem event_eq (s: A → Prop) [DecidablePred s] :
    p.event s = p.avg (fun x => if s x then 1 else 0) := by
  unfold event
  apply p.avg_congr
  intro x
  split_ifs <;> rfl
theorem event_nonneg (s: A → Prop) : 0 ≤ p.event s := by
  unfold event
  exact p.le_avg fun x => by split <;> norm_num
theorem event_le_one (s: A → Prop) : p.event s ≤ 1 := by
  unfold event
  exact p.avg_le fun x => by split <;> norm_num
theorem event_mono {s t: A → Prop} (h: ∀ x, s x → t x) : p.event s ≤ p.event t := by
  unfold event
  apply p.avg_mono
  intro x
  split
  · rename_i hx
    rw [ite_eq_left (h x hx)]
  · split <;> norm_num
def mass (x: A) : ℝ :=
  p.event (· = x)
theorem mass_nonneg (x: A) : 0 ≤ p.mass x := p.event_nonneg _
theorem mass_le_one (x: A) : p.mass x ≤ 1 := p.event_le_one _
theorem avg_ite (x: A) [DecidableEq A] (f: A → ℝ) :
    p.avg (fun y => if y = x then f y else 0) = p.mass x * f x := by
  rw [mass, event_eq, avg_mul]
  apply p.avg_congr
  intro y
  split_ifs with h
  · subst y; rw [one_mul]
  · rw [zero_mul]
theorem avg_eq_sum [Fintype A] (f: A → ℝ) :
    p.avg f = ∑ x, p.mass x * f x := by
  have h := p.avg_sum Finset.univ fun y x => if y = x then f y else 0
  simpa [avg_ite] using h
@[simp] theorem sum_mass [Fintype A] : ∑ x, p.mass x = 1 := by
  simpa [avg_const] using (p.avg_eq_sum (fun _ => 1)).symm
theorem mass_ext [Finite A] {p q: Prob A} (h: ∀ x, p.mass x = q.mass x) : p = q := by
  let := Fintype.ofFinite A
  exact ext fun f => by rw [p.avg_eq_sum, q.avg_eq_sum, funext h]
theorem avg_mono_support [Finite A] {f g: A → ℝ}
    (h: ∀ x, 0 < p.mass x → f x ≤ g x) : p.avg f ≤ p.avg g := by
  let := Fintype.ofFinite A
  rw [avg_eq_sum, avg_eq_sum]
  apply Finset.sum_le_sum
  intro x _
  rcases (p.mass_nonneg x).eq_or_lt with hx|hx
  · rw [← hx, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (h x hx) hx.le
theorem avg_comm [Finite A] (q: Prob B) (f: A → B → ℝ) :
    p.avg (fun x => q.avg (f x)) = q.avg (fun y => p.avg (f · y)) := by
  let := Fintype.ofFinite A
  simp only [p.avg_eq_sum, q.avg_sum, q.mul_avg]
def ofMass [Finite A] (m: A → ℝ) (h: ∀ x, 0 ≤ m x) (hs: ∑ᶠ x, m x = 1) :
    Prob A where
  avg f := ∑ᶠ x, m x * f x
  avg_const c := by
    let := Fintype.ofFinite A
    rw [finsum_eq_sum_of_fintype] at hs ⊢
    rw [← Finset.sum_mul, hs, one_mul]
  avg_add f g := by
    let := Fintype.ofFinite A
    simp only [finsum_eq_sum_of_fintype, mul_add, Finset.sum_add_distrib]
  mul_avg c f := by
    let := Fintype.ofFinite A
    simp only [finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  avg_mono hh := by
    let := Fintype.ofFinite A
    simp only [finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hh x) (h x)
@[simp] theorem mass_ofMass [Finite A] (m: A → ℝ) (h hs) (x: A) :
    (ofMass m h hs).mass x = m x := by
  let := Fintype.ofFinite A
  simp [mass, event, ofMass, finsum_eq_sum_of_fintype]
def point (x: A) : Prob A where
  avg f := f x
  avg_const _ := rfl
  avg_add _ _ := rfl
  mul_avg _ _ := rfl
  avg_mono h := h x
@[simp] theorem avg_point (x: A) (f: A → ℝ) : (point x).avg f = f x := rfl
theorem mass_point [DecidableEq A] (x y: A) : (point x).mass y = if x = y then 1 else 0 := by
  rw [mass, event_eq, avg_point]
def bind (q: A → Prob B) : Prob B where
  avg f := p.avg fun x => (q x).avg f
  avg_const c := by simp [avg_const]
  avg_add f g := by simp only [avg_add]
  mul_avg c f := by simp only [mul_avg]
  avg_mono h := p.avg_mono fun x => (q x).avg_mono h
def map (f: A → B) : Prob B := p.bind (point <| f ·)
def prod (q: Prob B) : Prob (A × B) :=
  p.bind fun x => q.map (x, ·)
@[simp] theorem avg_map (f: A → B) (g: B → ℝ) :
    (p.map f).avg g = p.avg (fun x => g (f x)) := rfl
@[simp] theorem avg_prod (q: Prob B) (f: A × B → ℝ) :
    (p.prod q).avg f = p.avg (fun x => q.avg (fun y => f (x,y))) := rfl
@[simp] theorem map_id: p.map (fun x => x) = p := rfl
@[simp] theorem map_map (f: A → B) (g: B → C) :
    (p.map f).map g = p.map (fun x => g (f x)) := rfl
theorem event_map (f: A → B) (s: B → Prop) :
    (p.map f).event s = p.event (fun x => s (f x)) := by
  unfold event
  rw [avg_map]
theorem mass_map (f: A → B) (b: B) :
    (p.map f).mass b = p.event (fun x => f x = b) :=
  p.event_map f _
theorem mass_map_ge (f: A → B) (a: A) : p.mass a ≤ (p.map f).mass (f a) := by
  rw [mass_map, mass]
  exact p.event_mono fun _ => congrArg f
theorem mass_map_inj {f: A → B} (hf: Function.Injective f) (a: A) :
    (p.map f).mass (f a) = p.mass a := by
  simp only [mass_map, hf.eq_iff]
  rfl
@[simp] theorem mass_prod (q: Prob B) (z: A × B) :
    (p.prod q).mass z = p.mass z.1 * q.mass z.2 := by
  rcases z with ⟨a,b⟩
  unfold mass event
  rw [avg_prod, p.avg_mul]
  apply p.avg_congr
  intro x
  rw [q.mul_avg]
  apply q.avg_congr
  intro y
  simp only [Prod.mk.injEq]
  split_ifs with h h₁ h₂ <;> simp_all
@[simp] theorem map_fst (q: Prob B) :
    (p.prod q).map Prod.fst = p := ext fun _ => by simp [avg_const]
@[simp] theorem map_snd (q: Prob B) :
    (p.prod q).map Prod.snd = q := ext fun _ => by simp [avg_const]
theorem map_prod (q: Prob B) (f: A → C) (g: B → D) :
    (p.prod q).map (fun z => (f z.1, g z.2)) = (p.map f).prod (q.map g) := rfl
theorem map_swap [Finite A] (q: Prob B) :
    (p.prod q).map Prod.swap = q.prod p :=
  ext fun f => p.avg_comm q (fun x y => f (y,x))
def tv (q: Prob A) : ℝ :=
  p.event (fun x => p.mass x ≥ q.mass x) - q.event (fun x => p.mass x ≥ q.mass x)
def entropy: ℝ :=
  p.avg (fun x => -Real.log (p.mass x))
end Prob
def unif (A: Type*) [Finite A] [Nonempty A] : Prob A :=
  Prob.ofMass (fun _ => (Nat.card A: ℝ)⁻¹)
    (fun _ => by positivity) (by
      let := Fintype.ofFinite A
      rw [finsum_eq_sum_of_fintype]
      simp [Nat.card_eq_fintype_card, Fintype.card_ne_zero])
variable {A B: Type*} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
@[simp] theorem mass_unif (x: A) : (unif A).mass x = (Nat.card A: ℝ)⁻¹ :=
  Prob.mass_ofMass ..
@[simp] theorem prod_unif: (unif A).prod (unif B) = unif (A × B) := by
  apply Prob.mass_ext
  intro z
  rw [Prob.mass_prod, mass_unif, mass_unif, mass_unif,
    Nat.card_prod, Nat.cast_mul, mul_inv]
theorem map_unif (e: A ≃ B) :
    (unif A).map e = unif B := by
  apply Prob.mass_ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Prob.mass_map_inj _ e.injective, mass_unif, mass_unif,
    Nat.card_congr e]
end OAI.NumberTheory.RankCircuits.Leaf
end
end
-- OAI.NumberTheory.RankCircuits.Lens.Increment
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
open Tally RateGrid
variable {G: Scale} {κC: HX.Sig G} {C: HX G κC} {s: Slot}
namespace RadialView
variable {X: C.Obj}
set_option synthInstance.maxSize 2048 in
def lenUp (P: RadialView X) (U: X.Sub) (x: (fixed ℝ)) : G.R :=
  ((P x).image U).dim
set_option synthInstance.maxSize 2048 in
def hlUp (P: RadialView X) (s: Slot) (U: X.Sub) (x: (fixed ℝ)) : G.R :=
  P.hl s ((P x).image U)
set_option synthInstance.maxSize 2048 in
def gain (P: RadialView X) (U: X.Sub) (x y: (fixed ℝ)) : X.Sub :=
  (P y).image (U ⊓ (P x).ker)
set_option synthInstance.maxSize 2048 in
theorem legal_lenUp: Legal (@lenUp G _ C) := by
  refine legal_fun fun _ _ a => plot_fun fun _ r _ b =>
    plot_fun fun _ s _ u => plot_fun fun _ t _ x => ?_
  have v := ((a.reindex r).reindex s).reindex t
  have f := ((b.reindex s).reindex t).app x
  exact (Obj.Sub.legal_dim.map v).app ((((Hom.legal_image.map v).app v).app f).app (u.reindex t))
set_option synthInstance.maxSize 2048 in
theorem legal_hlUp: Legal (@hlUp G _ C) := by
  refine legal_fun fun _ _ a => plot_fun fun _ r _ b =>
    plot_fun fun _ s _ w => plot_fun fun _ t _ u => plot_fun fun _ m _ x => ?_
  have v := (((a.reindex r).reindex s).reindex t).reindex m
  have f := ((b.reindex s).reindex t).reindex m
  exact (((legal_hl.map v).app f).app ((w.reindex t).reindex m)).app
    ((((Hom.legal_image.map v).app v).app (f.app x)).app (u.reindex m))
set_option synthInstance.maxSize 2048 in
theorem legal_gain: Legal (@gain G _ C) := by
  refine legal_fun fun _ _ a => plot_fun fun _ r _ b =>
    plot_fun fun _ s _ u => plot_fun fun _ t _ x => plot_fun fun _ m _ y => ?_
  have v := (((a.reindex r).reindex s).reindex t).reindex m
  have f := ((b.reindex s).reindex t).reindex m
  have h := ((Hom.legal_ker.map v).app v).app (f.app (x.reindex m))
  exact (((Hom.legal_image.map v).app v).app (f.app y)).app
    (((Obj.Sub.legal_inf.map v).app ((u.reindex t).reindex m)).app h)
set_option synthInstance.maxSize 2048 in
theorem gain_le (P: RadialView X) (U: X.Sub) (x y: (fixed ℝ)) : P.gain U x y ≤ (P.slice x y).image U := by
  intro i z h
  obtain ⟨z,hz,rfl⟩ := Hom.mem_image.mp h
  obtain ⟨u,k⟩ := Obj.Sub.mem_inf.mp hz
  exact Hom.mem_image.mpr ⟨z,u,by simp [slice,Hom.mem_ker.mp k]⟩
set_option synthInstance.maxSize 2048 in
theorem gain_range (P: RadialView X) (U: X.Sub) (x y: (fixed ℝ)) :
    P.gain U x y ≤ (P.slice x y).range :=
  (P.gain_le ..).trans (Hom.image_le_range ..)
namespace On
variable {P: RadialView X} {a b x y: (fixed ℝ)} (p: P.On a b) (U: X.Sub)
include p
set_option synthInstance.maxSize 2048 in
theorem le_gain (e: x ≤ y) : U ⊓ (P.slice x y).range ≤ P.gain U x y := by
  rw [p.range_slice e]
  intro i z h
  obtain ⟨u,k⟩ := Obj.Sub.mem_inf.mp h
  obtain ⟨kx,r⟩ := Obj.Sub.mem_inf.mp k
  exact Hom.mem_image.mpr ⟨z,Obj.Sub.mem_inf.mpr ⟨u,kx⟩,(p.proj _).mem_range.mp r⟩
set_option synthInstance.maxSize 2048 in
theorem len_increment (e: x ≤ y) :
    P.lenUp U y - P.lenUp U x = (P.gain U x y).dim := by
  have h := (P y).dim_inf_ker_add_image (U ⊓ (P x).ker)
  rw [inf_assoc,inf_eq_right.mpr (p.ker_anti e)] at h
  rw [lenUp,lenUp,gain]
  linarith [(P x).dim_inf_ker_add_image U,(P y).dim_inf_ker_add_image U]
set_option synthInstance.maxSize 2048 in
theorem lenUp_mono: Monotone (P.lenUp U) := by
  intro x y e
  rw [← sub_nonneg,p.len_increment U e]
  exact Obj.Sub.dim_nonneg _
set_option synthInstance.maxSize 2048 in
theorem len_restrict (e: x ≤ y) (t: (fixed ℝ)) :
    ((P t).image ((P y).image U)).dim - ((P t).image ((P x).image U)).dim =
      ((P t).image (P.gain U x y)).dim := by
  rw [gain,← Hom.image_comp,← Hom.image_comp,← Hom.image_comp,p.comp,p.comp]
  rcases le_total x t with d|d
  · rw [min_eq_right d]
    exact p.len_increment U (le_min d e)
  · rw [min_eq_left d, min_eq_left (d.trans e), sub_self]
    have h: (P t).image (U ⊓ (P x).ker) = ⊥ := by
      apply bot_unique; rw [Hom.image_le,Hom.preimage_bot]
      exact inf_le_right.trans (p.ker_anti d)
    rw [h,Obj.Sub.dim_bot]
set_option synthInstance.maxSize 2048 in
theorem hl_increment (e: x ≤ y) (s: Slot) :
    P.hlUp s U y - P.hlUp s U x = P.hl s (P.gain U x y) := by
  have lp : Legal P := p.legal
  have hv {n : Hy Nat} : Legal (@hval n) := by
    exact OAI.NumberTheory.RankCircuits.NSA.P743Read.indexLeg
  have cut : Legal (fun i : Index G => s.fcut (l i)) :=
    legal_fun fun _ _ h => PV.div (legal_all s.a).plot
      (PV.hi (PV.div (PV.castN (hv.map h)) (legal_all (size G)).plot)
        (legal_all (s.a / s.b)).plot)
  have line (W : X.Sub) : Legal (fun i : Index G => ((P (s.fcut (l i))).image W).dim) :=
    legal_fun fun _ _ h => (Obj.Sub.legal_dim.app (legal_all X)).map
      ((((Hom.legal_image.app (legal_all X)).app (legal_all X)).map
        (lp.map (cut.map h))).app (legal_all W).plot)
  unfold hlUp hl avg rexpect
  rw [← mul_sub, ← reval_sub _ (line ((P y).image U)) (line ((P x).image U))]
  exact congrArg (fun f : Index G → G.R => s.hrate G * avg G f)
    (funext fun i => p.len_restrict U e (s.fcut (l i)))
set_option synthInstance.maxSize 2048 in
private theorem ends: (P a).image U = ⊥ ∧ (P b).image U = U := by
  rw [p.left,p.right]
  constructor
  · apply bot_unique
    intro i x h
    obtain ⟨y,_,rfl⟩ := Hom.mem_image.mp h
    simp
  · apply Obj.Sub.ext; intro; simp [Hom.mem_image]
set_option synthInstance.maxSize 2048 in
theorem lenUp_full: P.lenUp U b - P.lenUp U a = U.dim := by
  rw [lenUp,lenUp,(p.ends U).1,(p.ends U).2,Obj.Sub.dim_bot,sub_zero]
omit p
set_option synthInstance.maxSize 2048 in
theorem hlUp_mono (p: P.On s.a s.b) (U: X.Sub) : Monotone (P.hlUp s U) := by
  intro x y e
  rw [← sub_nonneg,p.hl_increment U e]
  exact p.hl_nonneg _
set_option synthInstance.maxSize 2048 in
theorem hlUp_full (p: P.On s.a s.b) (U: X.Sub) :
    P.hlUp s U s.b - P.hlUp s U s.a = P.hl s U := by
  rw [hlUp,hlUp,(p.ends U).1,(p.ends U).2,p.hl_bot,sub_zero]
end On
end RadialView
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Momentum.Defs
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
def intervalLaw: Measure ℝ := volume.restrict (Set.Ioc 0 1)
def rayleigh (u: ℝ) : ℝ := Real.sqrt (-2 * Real.log u)
def radialLaw (t: ℝ) : Measure ℝ :=
  ENNReal.ofReal (2 / t) • Measure.sum fun n: ℕ =>
    intervalLaw.map fun u => t * rayleigh u / (n + (1: ℝ))
def scaleInv (r: ℝ) : ℝ := Real.sqrt (2 * Real.pi) / r
variable (E: Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
def blend (law: Measure ℝ) : Measure E :=
  (((stdGaussian E).prod law).map (fun p: E × ℝ => p.2 • p.1)).restrict {0}ᶜ
def ν (t: ℝ) : Measure E :=
  blend E (radialLaw t)
def Λ: Measure E :=
  (((stdGaussian E).prod (volume.restrict (Set.Ioi 0))).map
    (fun p: E × ℝ => scaleInv p.2 • p.1)).restrict {0}ᶜ
end OAI.NumberTheory.RankCircuits.Momentum
end
end
-- OAI.NumberTheory.RankCircuits.Rectangle.Local.Rix
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
variable {R: Type} [CommRing R] {M N: Type}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {X Y Z: Submodule R M}
def rix (X Y: Submodule R M) : ℕ := X.toAddSubgroup.relIndex Y.toAddSubgroup
lemma rix_top (X: Submodule R M) :
    rix X ⊤ = Nat.card (M ⧸ X) :=
  X.toAddSubgroup.relIndex_top_right
lemma rix_mul (h: X ≤ Y) (k: Y ≤ Z) :
    rix X Y * rix Y Z = rix X Z :=
  AddSubgroup.relIndex_mul_relIndex _ _ _ h k
lemma rix_comap (f: M →ₗ[R] N) (Y: Submodule R M) (X: Submodule R N) :
    rix (X.comap f) Y = rix X (Y.map f) :=
  X.toAddSubgroup.relIndex_comap f.toAddMonoidHom _
lemma rix_map (f: M →ₗ[R] N) (hf: Function.Injective f) (X Y: Submodule R M) :
    rix (X.map f) (Y.map f) = rix X Y :=
  AddSubgroup.relIndex_map_map_of_injective (f := f.toAddMonoidHom)
    X.toAddSubgroup Y.toAddSubgroup hf
lemma rix_one: rix X Y = 1 ↔ Y ≤ X := AddSubgroup.relIndex_eq_one
lemma rix_of_le (h: Y ≤ X) : rix X Y = 1 := rix_one.mpr h
lemma rix_inf (X Y: Submodule R M) : rix (X ⊓ Y) Y = rix X Y :=
  AddSubgroup.inf_relIndex_right X.toAddSubgroup Y.toAddSubgroup
lemma rix_sup (X Y: Submodule R M) : rix X (X ⊔ Y) = rix X Y := by
  rw [rix, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_left, rix]
lemma rix_sup_congr {Z: Submodule R M}
    (h: X ⊔ Y = X ⊔ Z) : rix X Y = rix X Z :=
  (rix_sup ..).symm.trans (h ▸ rix_sup ..)
lemma rix_congr {Z: Submodule R M} (h: ∀ x ∈ Y, x ∈ X ↔ x ∈ Z) :
    rix X Y = rix Z Y := by
  rw [← rix_inf, ← rix_inf Z]
  congr 1
  ext x
  exact and_congr_left (h x)
lemma rix_span {Z: Submodule R M}
    (h: Y ≤ X ⊔ Z) (k: Z ≤ X ⊔ Y) : rix X Y = rix X Z :=
  rix_sup_congr (le_antisymm (sup_le le_sup_left h) (sup_le le_sup_left k))
lemma rix_via (f: M →ₗ[R] N) {X' Y' : Submodule R N}
    (ker: ∀ x ∈ Y, x ∈ X ↔ f x ∈ X')
    (into: ∀ x ∈ Y, f x ∈ Y')
    (onto: ∀ y ∈ Y', ∃ x ∈ Y, y - f x ∈ X') :
    rix X Y = rix X' Y' := by
  rw [rix_congr (Z := X'.comap f) ker, rix_comap]
  refine rix_span ((Submodule.map_le_iff_le_comap.mpr into).trans le_sup_right) ?_
  intro y hy
  obtain ⟨x,hx,h⟩ := onto y hy
  exact Submodule.mem_sup.mpr ⟨_,h,_,⟨x,hx,rfl⟩,sub_add_cancel ..⟩
variable {ι: Type}
lemma rix_slice (X Y: Submodule R M) : rix (X.comap Y.subtype) ⊤ = rix X Y := by
  rw [rix_comap, Submodule.map_top, Submodule.range_subtype]
lemma rix_pi [Fintype ι] {V: ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (X Y: ∀ i, Submodule R (V i)) :
    rix (Submodule.pi Set.univ X) (Submodule.pi Set.univ Y) =
      ∏ i, rix (X i) (Y i) := by
  classical
  simp_rw [← rix_slice _ (Y _)]
  let Z i := (X i).comap (Y i).subtype
  simp_rw [rix_top, ← Nat.card_pi]
  rw [← Nat.card_congr (Submodule.quotientPi Z).toEquiv, ← rix_top]
  symm
  refine rix_via (LinearMap.piMap (fun i => (Y i).subtype)) (fun x _ => Iff.rfl)
    (fun x _ i _ => (x i).2) ?_
  intro y hy
  exact ⟨fun i => ⟨y i, hy _ (Set.mem_univ i)⟩, trivial,
    show y - y ∈ _ by rw [sub_self]; exact zero_mem _⟩
def lanes (ι: Type) (X: Submodule R M) : Submodule R (ι → M) :=
  Submodule.pi Set.univ (fun _ => X)
lemma mem_lanes {x: ι → M} : x ∈ lanes ι X ↔ ∀ i, x i ∈ X := by
  simp [lanes, Submodule.mem_pi]
lemma lanes_mono (ι: Type) (h: X ≤ Y) : lanes ι X ≤ lanes ι Y :=
  fun _ hx i hi => h (hx i hi)
lemma rix_lanes (ι: Type) [Finite ι] (X Y: Submodule R M) :
    rix (lanes ι X) (lanes ι Y) = rix X Y ^ Nat.card ι := by
  let := Fintype.ofFinite ι
  simp [lanes, rix_pi, Nat.card_eq_fintype_card]
lemma rix_ne_zero_trans (h: rix X Y ≠ 0) (k: rix Y Z ≠ 0) : rix X Z ≠ 0 :=
  AddSubgroup.relIndex_ne_zero_trans h k
lemma rix_ne_zero {A B: Submodule R M} (h: rix X Y ≠ 0) (a: X ≤ A) (b: B ≤ Y) :
    rix A B ≠ 0 :=
  rix_ne_zero_trans (rix_of_le a ▸ one_ne_zero) <|
    rix_ne_zero_trans h (rix_of_le b ▸ one_ne_zero)
lemma rix_le {A B: Submodule R M} (h: rix X Y ≠ 0) (a: X ≤ A) (b: B ≤ Y) :
    rix A B ≤ rix X Y :=
  le_trans (AddSubgroup.relIndex_le_of_le_right b (rix_ne_zero h a le_rfl)) <|
    AddSubgroup.relIndex_le_of_le_left a h
end OAI.NumberTheory.RankCircuits.WPrism
end
end
-- OAI.NumberTheory.RankCircuits.Spectrum.Cell
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectrum
open Set Filter Topology
open scoped Pointwise RealInnerProductSpace
variable {E: Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def half (x: E) (b: ℝ) : Set E := {k | ⟪x, k⟫ < b}
inductive IsCell: Set E → Prop
| univ: IsCell univ
| empty: IsCell ∅
| cut {U: Set E} (h: IsCell U) (x: E) (b: ℝ) (hx: x ≠ 0) (hok: 0 ∈ U → b ≠ 0) :
    IsCell (U ∩ half x b)
@[simp] lemma mem_half {x k: E} {b: ℝ} : k ∈ half x b ↔ ⟪x, k⟫ < b := Iff.rfl
variable {U V: Set E}
lemma IsCell.inter_half (h: IsCell U) (x: E) (b: ℝ) (hok: 0 ∈ U → b ≠ 0) :
    IsCell (U ∩ half x b) := by
  by_cases hx: x = 0
  · by_cases hb: 0 < b <;> simp [half, hx, hb, h, IsCell.empty]
  · exact h.cut _ _ hx hok
lemma isCell_half (x: E) {b: ℝ} (hb: b ≠ 0) : IsCell (half x b) := by
  simpa using IsCell.univ.inter_half x b (fun _ => hb)
lemma IsCell.inter (h: IsCell U) (g: IsCell V) : IsCell (U ∩ V) := by
  induction g with
  | univ => simpa using h
  | empty => simp [IsCell.empty]
  | cut _ x b hx hok ih =>
    rw [← inter_assoc]
    exact ih.cut _ _ hx (fun h0 => hok h0.2)
lemma IsCell.isOpen (h: IsCell U) : IsOpen U := by
  induction h with
  | univ => exact isOpen_univ
  | empty => exact isOpen_empty
  | cut _ _ _ _ _ ih => exact ih.inter (isOpen_lt (by fun_prop) continuous_const)
lemma IsCell.closedAt_zero (h: IsCell U) : 0 ∈ closure U → 0 ∈ U := by
  induction h with
  | univ => simp
  | empty => simp
  | cut _ x b _ hok ih =>
    intro h0
    have hU := ih (closure_mono inter_subset_left h0)
    refine ⟨hU, ?_⟩
    have: (0: E) ∈ {k | ⟪x, k⟫ ≤ b} :=
      closure_minimal (fun _ hk => by exact le_of_lt (mem_half.mp hk.2))
        (isClosed_le (show Continuous (inner ℝ x) from by fun_prop) continuous_const) h0
    simp only [mem_ofPred_eq, mem_half, inner_zero_right] at *
    exact lt_of_le_of_ne this (hok hU).symm
lemma IsCell.convex (h: IsCell U) : Convex ℝ U := by
  induction h with
  | univ => exact convex_univ
  | empty => exact convex_empty
  | cut _ x _ _ _ ih =>
    exact ih.inter (convex_halfSpace_lt ⟨inner_add_right x, fun _ _ => inner_smul_right ..⟩ _)
lemma half_smul (x: E) (b: ℝ) {t: ℝ} (ht: 0 < t) :
    t • half x b = half x (t * b) := by
  ext k
  obtain ⟨k,rfl⟩ := show ∃ y, t • y = k from ⟨t⁻¹ • k, smul_inv_smul₀ ht.ne' _⟩
  rw [smul_mem_smul_set_iff₀ ht.ne', mem_half, mem_half,
    inner_smul_right, mul_lt_mul_iff_right₀ ht]
lemma IsCell.smul (h: IsCell U) {t: ℝ} (ht: 0 < t) : IsCell (t • U) := by
  induction h with
  | univ => rw [smul_set_univ₀ ht.ne']; exact .univ
  | empty => rw [smul_set_empty]; exact .empty
  | cut _ x b hx hok ih =>
    rw [smul_set_inter₀ ht.ne', half_smul _ _ ht]
    apply ih.cut _ _ hx
    intro h0; apply mul_ne_zero ht.ne'; apply hok
    rw [← smul_mem_smul_set_iff₀ ht.ne', smul_zero]
    exact h0
end OAI.NumberTheory.RankCircuits.Spectrum
end
end
-- OAI.NumberTheory.RankCircuits.WBase
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
class WBase (A: Type*) [NormedCommRing A] : Prop
    extends CompleteSpace A, IsUltrametricDist A where
  one_le: ‖(1: A)‖ ≤ 1
  norm_pow (x: A) (n: ℕ) (hn: n ≠ 0) : ‖x ^ n‖ = ‖x‖ ^ n
instance (p: Nat.Primes) : WBase (Cp p) where
  one_le := norm_one.le
  norm_pow _ _ _ := norm_pow _ _
namespace W
variable (p: Nat.Primes)
variable {A: Type*} [NormedCommRing A]
def shift (i: ℤ) : (ℤ → A) →+* (ℤ → A) where
  toFun x j := x (j + i)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
variable [NormedAlgebra (Cp p) A]
def delta (x: ℤ → A) : ℤ → A :=
  (p.val: Cp p)⁻¹ • (x - shift (-1) x ^ p.val)
lemma p_unit: IsUnit (p.val: Cp p) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)
lemma p_unit_alg (R: Type*) [CommRing R] [Algebra (Cp p) R] :
    IsUnit (p.val: R) := by
  simpa using (p_unit p).map (algebraMap (Cp p) R)
lemma delta_spec (x: ℤ → A) :
    (p.val: ℤ → A) * delta p x = x - shift (-1) x ^ p.val := by
  rw [delta, ← map_natCast (algebraMap (Cp p) (ℤ → A)), ← Algebra.smul_def,
    smul_smul, mul_inv_cancel₀ (p_unit p).ne_zero, one_smul]
lemma delta_shift (i: ℤ) (x: ℤ → A) :
    delta p (shift i x) = shift i (delta p x) := by
  ext j
  simp [delta, shift, add_right_comm j i]
lemma delta_zero: delta p (0: ℤ → A) = 0 := by
  simp [delta, p.property.ne_zero]
lemma delta_one: delta p (1: ℤ → A) = 0 := by simp [delta]
lemma delta_add (x y: ℤ → A) :
    delta p (x + y) = delta p x + delta p y -
      shift (-1) (∑ i ∈ Finset.Ioo 0 p.val,
        x ^ i * y ^ (p.val - i) * ((p.val.choose i / p.val: ℕ) : ℤ → A)) := by
  apply (p_unit_alg p _).mul_right_inj.mp
  rw [delta_spec, mul_sub, mul_add, delta_spec, delta_spec,
    ← map_pow, add_pow_prime_eq' p.property]
  simp only [map_add, map_mul, map_pow, map_natCast]
  ring
lemma delta_mul (x y: ℤ → A) :
    delta p (x * y) = delta p x * y + shift (-1) x ^ p.val * delta p y := by
  apply (p_unit_alg p _).mul_right_inj.mp
  rw [delta_spec, mul_add, ← mul_assoc, delta_spec,
    mul_left_comm (p.val: ℤ → A) _ (delta p y), delta_spec, map_mul, mul_pow]
  ring
def Valid (n: ℕ) (x: ℤ → A) : Prop :=
  ∀ i, i < n → ∀ j, ‖(delta p)^[i] x j‖ ≤ 1
lemma Valid.shift (i: ℤ) {n: ℕ} {x: ℤ → A} (h: Valid p n x) :
    Valid p n (shift i x) := by
  have comm: Function.Commute (delta p) (W.shift (A := A) i) := delta_shift p i
  intro k hk j
  rw [comm.iterate_left k]
  exact h k hk (j + i)
lemma valid_succ {n: ℕ} {x: ℤ → A} :
    Valid p (n + 1) x ↔ (∀ j, ‖x j‖ ≤ 1) ∧ Valid p n (delta p x) := by
  constructor
  · exact fun h => ⟨h 0 (Nat.zero_lt_succ _), fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨h,g⟩ (_|i) hi
    · exact h
    · exact g i (Nat.lt_of_succ_lt_succ hi)
variable [WBase A]
private lemma valid_ring (n: ℕ) :
    ∃ S: Subring (ℤ → A), ∀ {x}, x ∈ S ↔ Valid p n x := by
  induction n with
  | zero =>
    refine ⟨⊤, ?_⟩
    simp [Valid]
  | succ n ih =>
    obtain ⟨S, e⟩ := ih
    have g {x: ℤ → A} : Valid p (n+1) x ↔ (∀ j, ‖x j‖ ≤ 1) ∧ delta p x ∈ S := by
      rw [valid_succ, e]
    have old {x: ℤ → A} (h: Valid p (n+1) x) : x ∈ S :=
      e.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have sh {x: ℤ → A} (h: x ∈ S) : shift (-1) x ∈ S :=
      e.mpr ((e.mp h).shift p (-1))
    have add {x y: ℤ → A} (hx: x ∈ S) (hy: y ∈ S) :
        delta p (x+y) ∈ S ↔ delta p x + delta p y ∈ S := by
      rw [delta_add]
      have c {x y} (h: y ∈ S) : x - y ∈ S ↔ x ∈ S :=
        ⟨fun hx => by simpa using S.add_mem hx h, fun hx => S.sub_mem hx h⟩
      exact c <| sh <| S.sum_mem fun _ _ =>
        S.mul_mem (S.mul_mem (S.pow_mem hx _) (S.pow_mem hy _)) (natCast_mem S _)
    refine ⟨{
      carrier := {x | Valid p (n+1) x}
      zero_mem' := g.mpr (by simp [delta_zero])
      one_mem' := g.mpr ⟨fun _ => WBase.one_le, by simp [delta_one]⟩
    , add_mem' := fun {x y} hx hy => g.mpr
        ⟨fun j => (IsUltrametricDist.norm_add_le_max (x j) (y j)).trans
          (max_le ((g.mp hx).1 _) ((g.mp hy).1 _)),
        (add (old hx) (old hy)).mpr (S.add_mem (g.mp hx).2 (g.mp hy).2)⟩
      mul_mem' := fun {x y} hx hy => g.mpr
        ⟨fun j => (norm_mul_le (x j) (y j)).trans
          (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right ((g.mp hx).1 _) (norm_nonneg _) ((g.mp hy).1 _)), by
          rw [delta_mul]
          exact S.add_mem (S.mul_mem (g.mp hx).2 (old hy))
            (S.mul_mem (S.pow_mem (sh (old hx)) _) (g.mp hy).2)⟩
      neg_mem' := fun {x} hx => g.mpr
        ⟨fun j => by simpa using (g.mp hx).1 j, by
          have h := (add (old hx) (S.neg_mem (old hx))).mp (by simp [delta_zero])
          simpa using S.add_mem (S.neg_mem (g.mp hx).2) h⟩
    }, Iff.rfl⟩
def finiteRing (n: ℕ) : Subring (ℤ → A) :=
  (valid_ring p n).choose
lemma mem_finiteRing {n: ℕ} {x: ℤ → A} :
    x ∈ finiteRing p n ↔ Valid p n x :=
  (valid_ring p n).choose_spec
variable (A) in
private def sub: Subring (ℤ → A) := ⨅ n, finiteRing p n
private lemma mem_sub {x: ℤ → A} :
    x ∈ sub p A ↔ ∀ n, Valid p n x := by
  simp [sub, Subring.mem_iInf, mem_finiteRing]
end W
def W (p: Nat.Primes) (A: Type*) [NormedCommRing A] [WBase A]
    [NormedAlgebra (Cp p) A] := ↥(W.sub p A)
namespace W
variable {p: Nat.Primes} {A: Type*} [NormedCommRing A] [WBase A]
    [NormedAlgebra (Cp p) A]
instance: CommRing (W p A) := inferInstanceAs (CommRing ↥(sub p A))
def seq: W p A →+* (ℤ → A) := (sub p A).subtype
def ghost (i: ℤ) : W p A →+* A := (Pi.evalRingHom _ i).comp seq
lemma ghost_eq (i: ℤ) (x: W p A) : ghost i x = seq x i := by rfl
lemma ext {x y: W p A} (h: ∀ i, ghost i x = ghost i y) : x = y :=
  Subtype.ext (funext h)
lemma valid (x: W p A) (n: ℕ) : Valid p n (seq x) :=
  (mem_sub p).mp x.property n
lemma norm_ghost_le (i: ℤ) (x: W p A) : ‖ghost i x‖ ≤ 1 :=
  valid x 1 0 Nat.zero_lt_one i
def mk (x: ℤ → A) (h: ∀ n, Valid p n x) : W p A :=
  ⟨x, (mem_sub p).mpr h⟩
@[simp] lemma seq_mk (x: ℤ → A) (h: ∀ n, Valid p n x) :
    seq (mk x h) = x := by rfl
@[simp] lemma ghost_mk (x: ℤ → A) (h: ∀ n, Valid p n x) (i: ℤ) :
    ghost i (mk x h) = x i := by rfl
def phi (i: ℤ) : W p A ≃+* W p A where
  toFun x := mk (shift i (seq x)) fun n => (valid x n).shift p i
  invFun x := mk (shift (-i) (seq x)) fun n => (valid x n).shift p _
  left_inv x := ext fun j => by
    change seq x (j + -i + i) = seq x j
    simp
  right_inv x := ext fun j => by
    change seq x (j + i + -i) = seq x j
    simp
  map_add' _ _ := ext fun _ => rfl
  map_mul' _ _ := ext fun _ => rfl
@[simp] lemma ghost_phi (i j: ℤ) (x: W p A) :
    ghost j (phi i x) = ghost (j + i) x := by rfl
def D (x: W p A) : W p A :=
  mk (delta p (seq x)) fun n =>
    ((valid_succ p).mp (valid x (n+1))).2
lemma seq_D (x: W p A) : seq (D x) = delta p (seq x) := by rfl
lemma seq_inj: Function.Injective (seq (p := p) (A := A)) :=
  Subtype.val_injective
lemma seq_phi (i: ℤ) (x: W p A) : seq (phi i x) = shift i (seq x) := by rfl
lemma D_spec (x: W p A) :
    (p.val: W p A) * D x = x - phi (-1) x ^ p.val := by
  apply seq_inj
  simpa only [map_mul, map_natCast, seq_D, map_sub, map_pow, seq_phi]
    using delta_spec p (seq x)
def IsTeich (x: W p A) : Prop := D x = 0
def Deep (k: ℕ) (h: ℝ) (x: W p A) : Prop :=
  ∀ m, m < k → ∀ j: ℤ, (p.val: ℝ)^j * h ≤ Real.log p.val →
    ‖ghost j (D^[m] x)‖ ≤ Real.exp (-((p.val: ℝ)^j * h))
end W
abbrev Ainf (p: Nat.Primes) := W p (Cp p)
namespace W
variable {p: Nat.Primes} {A: Type*} [NormedCommRing A] [WBase A]
    [NormedAlgebra (Cp p) A]
variable {α: Type*} (f: (α → Cp p) →+* A)
    (hf: ∀ g: α → Cp p, (∀ a, ‖g a‖ ≤ 1) → ‖f g‖ ≤ 1)
omit [WBase A] in
include hf in
private lemma eval_valid (x: α → Ainf p) (n: ℕ) :
    Valid p n (fun j => f (fun a => ghost j (x a))) := by
  induction n generalizing x with
  | zero => simp [Valid]
  | succ n ih =>
    rw [valid_succ]
    refine ⟨fun j => hf _ (fun a => norm_ghost_le _ _), ?_⟩
    have h: delta p (fun j => f (fun a => ghost j (x a))) =
        (fun j => f (fun a => ghost j (D (x a)))) := by
      apply (p_unit_alg p _).mul_right_inj.mp
      rw [delta_spec]
      ext j
      change f _ - f _ ^ p.val = ((p.val: ℤ → A) j) * f _
      rw [Pi.natCast_apply, ← map_natCast f, ← map_mul, ← map_pow, ← map_sub]
      congr 1
      ext a
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.natCast_apply, Pi.pow_apply]
      simpa using congrArg (ghost j) (D_spec (x a)).symm
    rw [h]
    exact ih _
def eval
    (hf: ∀ g: α → Cp p, (∀ a, ‖g a‖ ≤ 1) → ‖f g‖ ≤ 1) :
    (α → Ainf p) →+* W p A where
  toFun x := mk _ (eval_valid f hf x)
  map_zero' := by apply W.ext; intro i; simp; exact map_zero f
  map_one' := by apply W.ext; intro i; simp; exact map_one f
  map_add' := by intros; apply W.ext; intro i; simp; rw [← map_add]; rfl
  map_mul' := by intros; apply W.ext; intro i; simp; rw [← map_mul]; rfl
@[simp] lemma ghost_eval (x: α → Ainf p) (j: ℤ) :
    ghost j (eval f hf x) = f (fun a => ghost j (x a)) := by rfl
variable (A) in
def scalar: Ainf p →+* W p A :=
  (eval ((algebraMap (Cp p) A).comp (Pi.evalRingHom (fun _: Unit => Cp p) ())) (by
    intro g h
    change ‖algebraMap (Cp p) A (g ())‖ ≤ _
    rw [Algebra.algebraMap_eq_smul_one]
    exact (norm_smul_le _ _).trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (h ()) (norm_nonneg _) WBase.one_le))).comp
      (RingHom.pi fun _ => RingHom.id _)
@[simp] lemma ghost_scalar (x: Ainf p) (j: ℤ) :
    ghost j (scalar A x) = algebraMap (Cp p) A (ghost j x) := by rfl
lemma scalar_self (x: Ainf p) : scalar (Cp p) x = x := by apply W.ext; intro i; simp
end W
namespace W
variable {p: Nat.Primes} {A: Type*} [NormedCommRing A] [WBase A]
    [NormedAlgebra (Cp p) A]
lemma Teich_exists_of_seq (x: ℤ → A) (h: ∀ j, x (j+1) = x j ^ p.val)
    (h₀: ‖x 0‖ ≤ 1) : ∃ y: W p A, IsTeich y ∧ seq y = x := by
  have d: delta p x = 0 := by
    apply (p_unit_alg p _).mul_right_inj.mp
    rw [delta_spec, mul_zero, sub_eq_zero]
    ext j
    simpa [shift] using h (j + -1)
  have v (n) : Valid p n x := by
    cases n
    · simp [Valid]
    rw [valid_succ, d]
    refine ⟨fun j => ?_, ?_⟩
    · induction j using Int.induction_on with
      | zero => exact h₀
      | succ i ih =>
        rw [h, WBase.norm_pow _ _ p.property.ne_zero]
        exact pow_le_one₀ (norm_nonneg _) ih
      | pred i ih =>
        by_contra! h'
        have := one_lt_pow₀ h' p.property.ne_zero
        rw [← WBase.norm_pow _ _ p.property.ne_zero, ← h, sub_add_cancel] at this
        exact ih.not_gt this
    · simpa using (valid (0: W p A) _)
  exact ⟨mk x v, seq_inj (by simpa [seq_D] using d), seq_mk _ _⟩
lemma teich_exists (x: Cp p) (h: ‖x‖ ≤ 1) :
    ∃ y: Ainf p, IsTeich y ∧ ghost 0 y = x := by
  choose root hroot using (fun z: Cp p => IsAlgClosed.exists_pow_nat_eq z p.property.pos)
  let seq' (i: ℤ) : Cp p := i.inductionOn' 0 x (fun _ _ z => z ^ p.val) (fun _ _ z => root z)
  have h₀: seq' 0 = x := Int.inductionOn'_self
  have s (i) : seq' (i+1) = seq' i ^ p.val := by
    rcases le_or_gt 0 i with hi | hi
    · exact Int.inductionOn'_add_one hi
    · have: seq' ((i+1)-1) = root (seq' (i+1)) :=
        Int.inductionOn'_sub_one (by omega)
      rw [add_sub_cancel_right] at this
      rw [this]
      exact (hroot _).symm
  obtain ⟨y,g₁,g₂⟩ := Teich_exists_of_seq seq' s (by rwa [h₀])
  exact ⟨y,g₁,by rw [ghost_eq,g₂,h₀]⟩
variable (p)
def pflat: Ainf p :=
  (teich_exists _ (IsUltrametricDist.norm_natCast_le_one (Cp p) p.val)).choose
lemma pflat_spec: IsTeich (pflat p) ∧ ghost 0 (pflat p) = (p.val: Cp p) :=
  (teich_exists _ (IsUltrametricDist.norm_natCast_le_one (Cp p) p.val)).choose_spec
def xi: Ainf p := (p.val: Ainf p) - pflat p
end W
end OAI.NumberTheory.RankCircuits
end
end
