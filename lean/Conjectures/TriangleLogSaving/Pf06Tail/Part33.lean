import Conjectures.TriangleLogSaving.Pf06Tail.Part08
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticOriginalCutoffGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticPrimitivePoisson
import Conjectures.TriangleLogSaving.Pf06Tail.Part10
import Conjectures.TriangleLogSaving.Pf06Tail.Part32
import Mathlib.Analysis.Complex.Basic
import Conjectures.TriangleLogSaving.Pf06Tail.Part12

namespace GoldbachResearchTail.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

open OAI.Ostmann
open scoped SchwartzMap FourierTransform

theorem reciprocity : Reciprocity := by
  intro q hq hs ho hc M hM
  let : NeZero q := ⟨by omega⟩
  have z := quadratic_primitive_poisson_normalized hs ho bellSchwartz hM
  rw [quadraticGaussMultiplier_odd_squarefree hs ho,ite_eq_left hc,one_mul,bell_fourier] at z
  have l (n : ℤ) : (jacobiSym n q : ℂ) * bellSchwartz ((n:ℝ)/M) =
      (both q (1/M) n : ℂ) := by
    rw [bellSchwartz_apply,both,jac,Complex.ofReal_mul,Complex.ofReal_intCast]
    congr 3
    ring
  have r (n : ℤ) : (jacobiSym n q : ℂ) * bellSchwartz ((n:ℝ)*M/q) =
      (both q (M/q) n : ℂ) := by
    rw [bellSchwartz_apply,both,jac,Complex.ofReal_mul,Complex.ofReal_intCast]
    congr 3
    ring
  simp only [l,r,← Complex.ofReal_tsum,← Complex.ofReal_mul,Complex.ofReal_inj] at z
  have a : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [both_sum hq ho hc (by positivity),both_sum hq ho hc (by positivity)] at z
  linarith

end
end GoldbachResearchTail.PF06.Gaussian

namespace GoldbachResearchTail.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

theorem matched_sieve {N : ℕ} {S : Finset ℕ} (n : 2 ≤ N) (f : Family N S) :
    (∑ b ∈ basis N, (∑ d ∈ S, jac d b)^2) ≤ constant * N * S.card :=
  uniform_score reciprocity n f

theorem matched_rectangle {N : ℕ} {S H : Finset ℕ} (n : 2 ≤ N)
    (f : Family N S) (h : H ⊆ basis N) (e : ∀ d ∈ S, ∀ b ∈ H, jac d b = 1) :
    (S.card:ℝ)*H.card ≤ constant*N :=
  uniform_rectangle reciprocity n f h e

theorem matched_columns {X k j r y : ℕ} (hx : 2 ≤ X) (hy : y ≤ X) (h : j+1 ≤ k)
    (hc : j+1 ≤ y.primeCounting) (ht : y^r ≤ X^2) :
    (capacity X k : ℝ) * (j.choose r : ℝ) ≤ constant * (X:ℝ)^2 :=
  uniform_pairs reciprocity hx hy h hc ht

end
end GoldbachResearchTail.PF06.Gaussian

namespace GoldbachResearchTail.PF06.Strata
open Real Finset Filter
open scoped Topology
noncomputable section

theorem optimal_rate {κ c : ℝ} (p : 0 < κ) (h : c < gainRate κ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, κ*(log X)^2 ≤ k*log (log X) →
      (capacity X k:ℝ)*exp (c*log X/log (log X)) ≤ Gaussian.constant*X :=
  rate_of_pnt Gaussian.reciprocity p h

theorem positive_margin : 1/100 < gainRate (7/100) := by
  have v := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 99/50 by norm_num) 10
  norm_num [sum_range_succ,Nat.factorial] at v
  have e : 361/50 < exp (99/50) := by linarith
  have h : -(99/50) < log (2*(7/100)) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num),exp_neg,
      inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith
  unfold gainRate
  linarith

theorem seven_rate :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 7*(log X)^2 ≤ 100*k*log (log X) →
      (capacity X k:ℝ)*exp (log X/(100*log (log X))) ≤ Gaussian.constant*X := by
  filter_upwards [optimal_rate (by norm_num) positive_margin] with X h
  intro k hk
  rw [show log X/(100*log (log X)) = 1/100*log X/log (log X) by ring]
  exact h k (by linarith)

theorem optimal_weighted {κ : ℝ} (hk : exp (-2)/2 < κ) (A : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, κ*(log X)^2 ≤ k*log (log X) →
      (capacity X k:ℝ) * (log X)^A < ε * quota X :=
  weighted_of_pnt Gaussian.reciprocity hk A he

theorem optimal_upper {κ : ℝ} (hk : exp (-2)/2 < κ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∀ k : ℕ, κ*(log X)^2 ≤ k*log (log X) →
      ∀ R ∈ (primes X).powersetCard (quota X), ∀ S ∈ (primes X).powersetCard (quota X),
        rawAgree R S k → ∀ z ∈ cuts X, |count R z - count S z| < ε * quota X := by
  filter_upwards [eventually_quota,optimal_weighted hk 0 he] with X h u
  refine ⟨h.1,?_⟩
  intro k h1 R hR S hS hag z hz
  have a := u k h1
  rw [pow_zero,mul_one] at a
  have v : gap X k ≤ capacity X k := by rw [gap_eq h.2]; exact min_le_right _ _
  exact lt_of_le_of_lt (gap_le hR hS ((raw_iff _ _ _).mp hag) hz)
    (lt_of_le_of_lt (Nat.cast_le.mpr v) a)

end
end GoldbachResearchTail.PF06.Strata

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

abbrev Edge := ℕ × ℕ

def xorRow (b : Table) (e : Edge) (j : ℕ) := b e.1 j ^^ b e.2 j

def deltaWord (b : Table) (k : ℕ) (e : Edge) : Word k := fun j => xorRow b e j

variable {X k : ℕ} {b : Table} {e g : Edge} {a r t : ℕ} {U : Finset ℕ}

theorem delta_zero : deltaWord b k e = (fun _ => false) ↔ row b k e.1 = row b k e.2 := by
  simp only [deltaWord,xorRow,row,funext_iff]
  exact forall_congr' fun j => by cases b e.1 j <;> cases b e.2 j <;> decide

theorem delta_swap (b : Table) (k : ℕ) (e : Edge) :
    deltaWord b k e.swap = deltaWord b k e := by
  funext j
  simp only [deltaWord,xorRow,Prod.fst_swap,Prod.snd_swap]
  cases b e.1 j <;> cases b e.2 j <;> decide

theorem delta_cancel (u : deltaWord b k e = deltaWord b k g)
    (h : row b k e.1 = row b k g.1) : row b k e.2 = row b k g.2 := by
  funext j
  have a := congrFun u j
  have s := congrFun h j
  simp only [deltaWord,xorRow,row] at a s ⊢
  rw [s] at a
  cases w : b g.1 j <;> cases p : b e.2 j <;> cases q : b g.2 j <;> simp_all

theorem delta_cancel' (u : deltaWord b k e = deltaWord b k g)
    (h : row b k e.2 = row b k g.2) : row b k e.1 = row b k g.1 :=
  delta_cancel ((delta_swap b k e).trans (u.trans (delta_swap b k g).symm)) h

theorem delta_restrict {s : ℕ} (h : s ≤ k) (u : deltaWord b k e = deltaWord b k g) :
    deltaWord b s e = deltaWord b s g := by
  funext j
  exact congrFun u ⟨j,j.isLt.trans_le h⟩

theorem xor_product (b : Table) (e : Edge) (U : Finset ℕ) :
    walsh (xorRow b e) U = walsh (b e.1) U * walsh (b e.2) U := by
  simp only [walsh,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  unfold xorRow
  cases b e.1 j <;> cases b e.2 j <;> decide

theorem xor_ext (h : U ∈ (range k).powerset) (b : Table) (e : Edge) :
    walsh (xorRow b e) U = walsh (extend (deltaWord b k e)) U := by
  refine prod_congr rfl fun j hj => ?_
  simp [extend,deltaWord,mem_range.mp (mem_powerset.mp h hj)]

theorem walsh_unit (x : ℕ → Bool) (U : Finset ℕ) : ((walsh x U : ℝ))^2 = 1 := by
  rw [walsh_parity (fun _ => x) 0 U]
  split <;> norm_num

theorem xor_jac (o : Valid X k) (p : e.1 ∈ primes X) (q : e.2 ∈ primes X)
    (h : U ∈ (range k).powerset) :
    jac (e.1*e.2) (atom U) = walsh (extend (deltaWord primeTable k e)) U := by
  rw [← xor_ext h,xor_product,mask_eq o p h,mask_eq o q h,
    ← jacobiSym.mul_right' _ (mem_filter.mp p).2.ne_zero (mem_filter.mp q).2.ne_zero]
  simp [jac,atom,maskValue]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

abbrev Edges := Finset Edge
def modulusOf (e : Edge) := e.1 * e.2

structure Separate (P : Finset ℕ) (E : Edges) : Prop where
  left : ∀ e ∈ E, e.1 ∈ P
  right : ∀ e ∈ E, e.2 ∈ P
  li : Set.InjOn (fun e : Edge => e.1) (E : Set Edge)
  ri : Set.InjOn (fun e : Edge => e.2) (E : Set Edge)
  sep : ∀ e ∈ E, ∀ g ∈ E, e.1 ≠ g.2

variable {X k : ℕ} {P Q : Finset ℕ} {E T : Edges} {e g : Edge}

theorem Separate.mono (f : Separate P E) (h : P ⊆ Q) (u : T ⊆ E) : Separate Q T :=
  ⟨fun e i => h (f.left e (u i)),fun e i => h (f.right e (u i)),f.li.mono u,f.ri.mono u,
    fun e i g j => f.sep e (u i) g (u j)⟩

theorem Separate.modulus (f : Separate (primes X) E) (hx : 2 ≤ X) (i : e ∈ E) :
    Gaussian.Modulus (X^2) (modulusOf e) := by
  obtain ⟨b,p⟩ := mem_filter.mp (f.left e i)
  obtain ⟨c,q⟩ := mem_filter.mp (f.right e i)
  obtain ⟨s,t⟩ := mem_Ioc.mp b
  obtain ⟨u,v⟩ := mem_Ioc.mp c
  exact ⟨by rw [sq]; exact Nat.mul_le_mul s.le u.le,
    (Nat.mul_le_mul t v).trans (by ring_nf; exact le_rfl),
    (p.odd_of_ne_two (by omega)).mul (q.odd_of_ne_two (by omega)),
    (Nat.squarefree_mul ((Nat.coprime_primes p q).mpr (f.sep e i e i))).mpr
      ⟨p.squarefree,q.squarefree⟩,
    e.1,e.2,p,q,Nat.pow_le_pow_left s.le _,Nat.pow_le_pow_left u.le _,rfl⟩

theorem Separate.coprime (f : Separate (primes X) E) (i : e ∈ E) (j : g ∈ E) (n : e ≠ g) :
    (modulusOf e).Coprime (modulusOf g) := by
  have a := (mem_filter.mp (f.left e i)).2
  have b := (mem_filter.mp (f.right e i)).2
  have c := (mem_filter.mp (f.left g j)).2
  have d := (mem_filter.mp (f.right g j)).2
  unfold modulusOf
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  exact ⟨⟨(Nat.coprime_primes a c).mpr (fun h => n (f.li i j h)),
    (Nat.coprime_primes a d).mpr (f.sep e i g j)⟩,
    ⟨(Nat.coprime_primes b c).mpr (f.sep g j e i).symm,
    (Nat.coprime_primes b d).mpr (fun h => n (f.ri i j h))⟩⟩

theorem Separate.moduli (f : Separate (primes X) E) (hx : 2 ≤ X) :
    Gaussian.Family (X^2) (E.image modulusOf) ∧ (E.image modulusOf).card = E.card := by
  refine ⟨⟨?_,?_⟩,card_image_of_injOn ?_⟩
  · intro m hm
    obtain ⟨e,i,rfl⟩ := mem_image.mp hm
    exact f.modulus hx i
  · intro m hm n hn t
    obtain ⟨e,i,rfl⟩ := mem_image.mp hm
    obtain ⟨g,j,rfl⟩ := mem_image.mp hn
    exact f.coprime i j (fun v => t (congrArg modulusOf v))
  · intro e i g j h
    by_contra t
    have u := f.coprime i j t
    rw [h,Nat.coprime_self] at u
    have := (f.modulus hx j).lower
    have := Nat.pow_le_pow_left hx 2
    omega

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k : ℕ} {E : Edges}

theorem Separate.pattern_bound (f : Separate (primes X) E) (hx : 2 ≤ X) (o : Valid X k)
    {w : Word k} (h : ∀ e ∈ E, deltaWord primeTable k e = w) :
    (E.card:ℝ) * volume X k ≤ Gaussian.constant * (X:ℝ)^2 := by
  let S := E.image modulusOf
  obtain ⟨fam,n⟩ := f.moduli hx
  have y : (masks X k).image atom ⊆ Gaussian.basis (X^2) := by
    intro a ha
    obtain ⟨U,c,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨atom_pos _,(mem_filter.mp c).2⟩,atom_squarefree _⟩
  have same (U : Finset ℕ) (c : U ∈ masks X k) :
      (∑ d ∈ S, jac d (atom U))^2 = (E.card:ℝ)^2 := by
    have a : (∑ d ∈ S, jac d (atom U)) = ∑ _d ∈ S, (walsh (extend w) U:ℝ) := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨e,i,rfl⟩ := mem_image.mp hd
      rw [modulusOf,xor_jac o (f.left e i) (f.right e i) (mem_filter.mp c).1,h e i]
    rw [a,sum_const,nsmul_eq_mul,mul_pow,walsh_unit,mul_one,show S.card = E.card from n]
  by_cases m : 0 < E.card
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr m)
    calc
      _ = ∑ _U ∈ masks X k, (E.card:ℝ)^2 := by rw [sum_const,nsmul_eq_mul,volume]; ring
      _ = ∑ a ∈ (masks X k).image atom, (∑ d ∈ S, jac d a)^2 := by
        rw [sum_image atom_inj.injOn]
        exact sum_congr rfl fun U c => (same U c).symm
      _ ≤ ∑ a ∈ Gaussian.basis (X^2), (∑ d ∈ S, jac d a)^2 :=
        sum_le_sum_of_subset_of_nonneg y fun _ _ _ => sq_nonneg _
      _ ≤ _ := by
        have r := Gaussian.matched_sieve (by nlinarith) fam
        rw [n,Nat.cast_pow] at r
        exact r
  · rw [show E.card = 0 by omega,Nat.cast_zero,zero_mul]
    exact mul_nonneg Gaussian.constant_pos.le (sq_nonneg _)

def Sparsity (X k : ℕ) (B : ℝ) := ∀ E : Edges, Separate (primes X) E →
  ∀ w : Word k, (∀ e ∈ E, deltaWord primeTable k e = w) → (E.card:ℝ) ≤ B

theorem sparsity_of_volume (hx : 2 ≤ X) (o : Valid X k) {B : ℝ}
    (u : Gaussian.constant * (X:ℝ)^2 ≤ B * volume X k) : Sparsity X k B := by
  intro E f w h
  exact le_of_mul_le_mul_right ((f.pattern_bound hx o h).trans u)
    (Nat.cast_pos.mpr (volume_pos (by omega) k))

theorem Sparsity.extend {s : ℕ} {B : ℝ} (h : Sparsity X k B) (v : k ≤ s) :
    Sparsity X s B := by
  intro E f w g
  refine h E f (fun j => w ⟨j,j.isLt.trans_le v⟩) ?_
  intro e i
  funext j
  exact congrFun (g e i) ⟨j,j.isLt.trans_le v⟩

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {κ c : ℝ} {X k : ℕ}

theorem eligible_primes (κ : ℝ) :
    ∀ᶠ X : ℕ in atTop, Eligible κ X X.primeCounting := by
  have v := (isLittleO_log_rpow_rpow_atTop (3:ℕ) (show 0 < (1:ℝ) by norm_num)).tendsto_div_nhds_zero
  simp only [Real.rpow_natCast,Real.rpow_one] at v
  have w := v.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [good_logs,F_top.eventually (eventually_ge_atTop κ),
    w.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    prime_lower (by norm_num : (1:ℝ)/2 < 1)] with X h j t r
  have u : 0 < X := by linarith [h.1]
  have a := (div_lt_iff₀ (show (0:ℝ) < X by positivity)).mp t
  have b : L X^2 ≤ (X.primeCounting:ℝ) := by
    apply le_of_mul_le_mul_right _ h.2.1
    unfold L
    linarith only [a,r]
  change κ * L X^2 ≤ (X.primeCounting:ℝ) * F X
  exact (mul_le_mul_of_nonneg_right j (sq_nonneg _)).trans
    ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right b h.2.2.le))

theorem pattern_rate (p : 0 < κ) (h : c < gainRate κ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      Sparsity X k (Gaussian.constant*X / exp (c*L X/F X)) := by
  filter_upwards [mask_growth p h,eligible_primes κ,good_logs] with X g r l
  intro k hk
  have h' : Eligible κ X (min k X.primeCounting) := by
    rcases le_total k X.primeCounting with u|u
    · rw [min_eq_left u]; exact hk
    · rw [min_eq_right u]; exact r
  have t := exp_pos (c*L X/F X)
  have s := Gaussian.constant_pos
  refine (sparsity_of_volume l.1 (valid_count (min_le_right k X.primeCounting)) ?_).extend
    (min_le_left k X.primeCounting)
  calc
    _ = Gaussian.constant*X / exp (c*L X/F X) * (X*exp (c*L X/F X)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (g _ h') (by positivity)

theorem Sparsity.mono {B D : ℝ} (h : Sparsity X k B) (u : B ≤ D) : Sparsity X k D :=
  fun E f w v => (h E f w v).trans u

theorem pattern_power (p : exp (-2)/2 < κ) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      Sparsity X k ((quota X:ℝ) / L X^A) := by
  have a : 0 < κ := (by positivity : 0 < exp (-2)/2).trans p
  have z : 0 < gainRate κ := by
    have t := (Real.lt_log_iff_exp_lt (show 0 < 2*κ by positivity)).mpr
      (by linarith : exp (-2) < 2*κ)
    unfold gainRate
    linarith
  filter_upwards [pattern_rate a (half_lt_self z),dominates_power (half_pos z) (A+3),
    good_logs,eventually_quota_lower,L_top.eventually (eventually_ge_atTop (16*Gaussian.constant))]
    with X h m l u r
  intro k hk
  apply (h k hk).mono
  rw [div_le_div_iff₀ (exp_pos _) (pow_pos l.2.1 _)]
  rw [pow_add] at m
  calc
    _ ≤ Gaussian.constant * (16*quota X*(L X)^2) * L X^A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u Gaussian.constant_pos.le)
        (pow_nonneg l.2.1.le _)
    _ = 16*Gaussian.constant * (quota X*(L X)^2*L X^A) := by ring
    _ ≤ L X * (quota X*(L X)^2*L X^A) :=
      mul_le_mul_of_nonneg_right r (by have := l.2.1; positivity)
    _ = quota X * (L X^A * L X^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left m (Nat.cast_nonneg _)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {P Q A B : Finset ℕ} {E : Edges} {a b X k : ℕ} {D : ℝ}

theorem Separate.insert_edge (ha : a ∈ P) (hb : b ∈ P) (d : a ≠ b)
    (f : Separate (P \ {a,b}) E) : Separate P (insert (a,b) E) := by
  have l (e : Edge) (i : e ∈ E) : e.1 ∈ P ∧ e.1 ≠ a ∧ e.1 ≠ b := by
    simpa using f.left e i
  have r (e : Edge) (i : e ∈ E) : e.2 ∈ P ∧ e.2 ≠ a ∧ e.2 ≠ b := by
    simpa using f.right e i
  constructor
  · intro e i
    rcases mem_insert.mp i with rfl|m
    · exact ha
    exact (l e m).1
  · intro e i
    rcases mem_insert.mp i with rfl|m
    · exact hb
    exact (r e m).1
  · intro e i g j u
    rcases mem_insert.mp i with rfl|m <;> rcases mem_insert.mp j with rfl|n
    · rfl
    · exact ((l g n).2.1 u.symm).elim
    · exact ((l e m).2.1 u).elim
    · exact f.li m n u
  · intro e i g j u
    rcases mem_insert.mp i with rfl|m <;> rcases mem_insert.mp j with rfl|n
    · rfl
    · exact ((r g n).2.2 u.symm).elim
    · exact ((r e m).2.2 u).elim
    · exact f.ri m n u
  · intro e i g j
    rcases mem_insert.mp i with rfl|m <;> rcases mem_insert.mp j with rfl|n
    · exact d
    · exact (r g n).2.1.symm
    · exact (l e m).2.2
    · exact f.sep e m g n

theorem prune_rows {V : Type} (g : ℕ → V) (P : Finset ℕ) :
    ∃ Q ⊆ P, Set.InjOn g Q ∧ ∃ E : Edges, Separate P E ∧
      (∀ e ∈ E, g e.1 = g e.2) ∧ P.card = Q.card + 2*E.card := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : Set.InjOn g P
    · refine ⟨P,Subset.rfl,h,∅,?_,by simp,by simp⟩
      constructor <;> simp
    unfold Set.InjOn at h
    push Not at h
    obtain ⟨a,ha,b,hb,t,d⟩ := h
    have s : ({a,b} : Finset ℕ) ⊆ P := insert_subset ha (singleton_subset_iff.mpr hb)
    obtain ⟨Q,y,j,E,f,v,w⟩ := ih _ (sdiff_ssubset s (by simp))
    have ne : (a,b) ∉ E := fun i => (mem_sdiff.mp (f.left _ i)).2 (by simp)
    have x := card_sdiff_add_card_eq_card s
    rw [w,card_pair d] at x
    refine ⟨Q,y.trans sdiff_subset,j,insert (a,b) E,f.insert_edge ha hb d,?_,?_⟩
    · intro e i
      rcases mem_insert.mp i with rfl|m
      · exact t
      exact v e m
    · rw [card_insert_of_notMem ne]
      omega

theorem Sparsity.thin (v : Sparsity X k D) :
    ∃ Q ⊆ primes X, Set.InjOn (row primeTable k) Q ∧ ((primes X \ Q).card:ℝ) ≤ 2*D := by
  obtain ⟨Q,s,u,E,f,h,n⟩ := prune_rows (row primeTable k) (primes X)
  have i := v E f (fun _ => false) (fun _ w => delta_zero.mpr (h _ w))
  refine ⟨Q,s,u,?_⟩
  rw [card_sdiff_of_subset s,n,Nat.add_sub_cancel_left,Nat.cast_mul,Nat.cast_ofNat]
  linarith

theorem same_pattern {t : Table} (u : Set.InjOn (row t k) Q) (s : A ⊆ Q)
    (w : B ⊆ Q) (d : Disjoint A B) (p : E ⊆ A ×ˢ B)
    (h : ∀ e ∈ E, ∀ g ∈ E, deltaWord t k e = deltaWord t k g) : Separate Q E := by
  have l (e : Edge) (i : e ∈ E) := s (mem_product.mp (p i)).1
  have r (e : Edge) (i : e ∈ E) := w (mem_product.mp (p i)).2
  refine ⟨l,r,?_,?_,?_⟩
  · intro e i g j a
    exact Prod.ext a (u (r e i) (r g j) (delta_cancel (h _ i _ j) (congrArg _ a)))
  · intro e i g j a
    exact Prod.ext (u (l e i) (l g j) (delta_cancel' (h _ i _ j) (congrArg _ a))) a
  · intro e i g j a
    exact disjoint_left.mp d (mem_product.mp (p i)).1 (a.symm ▸ (mem_product.mp (p j)).2)

def multiplicity (t : Table) (k : ℕ) (E : Edges) (v : Word k) :=
  (E.filter fun g => deltaWord t k g = v).card

theorem Sparsity.multiplicity_le (v : Sparsity X k D)
    (u : Set.InjOn (row primeTable k) Q) (m : Q ⊆ primes X)
    (s : A ⊆ Q) (w : B ⊆ Q) (d : Disjoint A B) (p : E ⊆ A ×ˢ B) (x : Word k) :
    (multiplicity primeTable k E x:ℝ) ≤ D := by
  let T := E.filter fun g => deltaWord primeTable k g = x
  have h (e : Edge) (i : e ∈ T) := (mem_filter.mp i).2
  have f := same_pattern u s w d (show T ⊆ A ×ˢ B from (filter_subset _ _).trans p)
    (fun e i g j => (h e i).trans (h g j).symm)
  exact v T (f.mono m Subset.rfl) x h

theorem pattern_rows {κ : ℝ} (p : exp (-2)/2 < κ) (j : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      ∃ Q ⊆ primes X, Set.InjOn (row primeTable k) Q ∧
        ((primes X \ Q).card:ℝ) ≤ 2*(quota X/L X^j) ∧
        ∀ A ⊆ Q, ∀ B ⊆ Q, Disjoint A B →
          ∀ x : Word k, (multiplicity primeTable k (A ×ˢ B) x:ℝ) ≤ quota X/L X^j := by
  filter_upwards [pattern_power p j] with X u
  intro k h
  obtain ⟨Q,s,i,d⟩ := (u k h).thin
  exact ⟨Q,s,i,d,fun _ a _ b f => (u k h).multiplicity_le i s a b f Subset.rfl⟩

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06
open Finset
noncomputable section

def SquareSieve : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → ∀ b : ℕ → ℂ,
      (∑ d ∈ oddSupport M, ‖∑ n ∈ oddSupport N, b n * (jacobiSym (n : ℤ) d : ℂ)‖ ^ 2) ≤
        C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) * ∑ n ∈ oddSupport N, ‖b n‖ ^ 2

theorem square_rectangle (sq : SquareSieve) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M N : ℕ} {S H : Finset ℕ}, 1 ≤ M → 1 ≤ N →
      S ⊆ oddSupport M → H ⊆ oddSupport N →
      (∀ d ∈ S, ∀ a ∈ H, jacobiSym (a : ℤ) d = 1) →
      (S.card : ℝ) * H.card ≤ C * ((M : ℝ)*N)^ε * ((M : ℝ) + N) := by
  obtain ⟨C,hC,s⟩ := sq ε he
  refine ⟨C,hC,?_⟩
  intro M N S H mp np hs hh e
  by_cases ht : 0 < H.card
  · let b (n : ℕ) : ℂ := if n ∈ H then 1 else 0
    let F (d : ℕ) := ‖∑ n ∈ oddSupport N, b n * (jacobiSym (n : ℤ) d : ℂ)‖ ^ 2
    have h1 (d : ℕ) (hd : d ∈ S) : F d = (H.card : ℝ)^2 := by
      have u : ∑ n ∈ oddSupport N, b n * (jacobiSym (n : ℤ) d : ℂ) = (H.card : ℂ) := calc
        _ = ∑ n ∈ H, b n * (jacobiSym (n : ℤ) d : ℂ) :=
          (sum_subset hh (fun n _ h => by simp [b,h])).symm
        _ = ∑ _n ∈ H, (1 : ℂ) := sum_congr rfl fun n h => by simp [b,h,e d hd n h]
        _ = _ := by simp
      unfold F
      rw [u]
      simp
    have energy : ∑ n ∈ oddSupport N, ‖b n‖ ^ 2 = (H.card : ℝ) := calc
      _ = ∑ n ∈ H, ‖b n‖ ^ 2 := (sum_subset hh (fun n _ h => by simp [b,h])).symm
      _ = ∑ _n ∈ H, (1 : ℝ) := sum_congr rfl fun n h => by simp [b,h]
      _ = _ := by simp
    apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr ht)
    calc
      _ = ∑ _d ∈ S, (H.card : ℝ)^2 := by rw [sum_const,nsmul_eq_mul]; ring
      _ = ∑ d ∈ S, F d := sum_congr rfl fun d hd => (h1 d hd).symm
      _ ≤ ∑ d ∈ oddSupport M, F d := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
      _ ≤ _ := by simpa only [F,energy] using s M N mp np b
  · rw [show H.card = 0 by omega]
    push_cast
    rw [mul_zero]
    positivity

theorem square_pairs (sq : SquareSieve) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X k j r y : ℕ}, 2 ≤ X → y ≤ X → j+1 ≤ k →
      j+1 ≤ y.primeCounting → y^r ≤ X^2 →
      (capacity X k : ℝ) * (j.choose r : ℝ) ≤
        C * (4 * (X : ℝ)^2 * (X : ℝ)^2)^ε * (4*(X : ℝ)^2 + (X : ℝ)^2) := by
  obtain ⟨C,hC,s⟩ := square_rectangle sq he
  refine ⟨C,hC,?_⟩
  intro X k j r y hx hy h hc ht
  have ok : Valid X (j+1) := fun i hi => (valid_count hc i hi).trans hy
  obtain ⟨H,hh,nh,p⟩ := odd_products hc ht
  obtain ⟨S,hs,ns,a⟩ := odd_moduli hx ok
  have u := s (by nlinarith) (by nlinarith) hs hh fun d hd => p d (a d hd)
  rw [ns,nh] at u
  push_cast at u
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (capacity_antitone X h))
    (Nat.cast_nonneg _)).trans u

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Real Filter
noncomputable section

def SuperSquare (η : ℝ) (X k : ℕ) : Prop :=
  16 * (log X)^(2+η) ≤ k * log (log X)

def slope (η : ℝ) : ℝ := 2 + 3*η/2

def extraPower (η : ℝ) : ℝ := η / (4*slope η)

theorem extraPower_pos {η : ℝ} (he : 0 < η) : 0 < extraPower η := by
  unfold extraPower slope
  positivity

theorem slope_identity {η : ℝ} (he : 0 < η) :
    (1 + extraPower η)*slope η = 2*(1+η) - η/4 := by
  have p : 0 < slope η := by unfold slope; positivity
  unfold extraPower
  field_simp
  unfold slope
  ring

theorem slope_room {η : ℝ} (he : 0 < η) : ∀ᶠ X : ℕ in atTop,
    2 ≤ X ∧ 2 ≤ log X ∧ log 64 ≤ η * log (log X) / 2 ∧
    slope η * log (log X) ≤ log X ∧
    (1+η)*slope η * log (log X) ≤ η * log X / 4 := by
  have t : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have g : Tendsto (fun X : ℕ => η * log (log X)) atTop atTop :=
    (Real.tendsto_log_atTop.comp t).const_mul_atTop he
  have p : 0 < slope η := by unfold slope; positivity
  have a := Real.isLittleO_log_id_atTop.bound (by positivity : 0 < 1 / slope η)
  have b := Real.isLittleO_log_id_atTop.bound (by positivity : 0 < (η/4) / ((1+η)*slope η))
  filter_upwards [eventually_size,g.eventually (eventually_ge_atTop (2*log 64)),
    t.eventually a,t.eventually b] with X h h1 ha hb
  obtain ⟨hx,hl,_⟩ := h
  have u : 0 < log X := by linarith
  have v : 0 < log (log X) := Real.log_pos (by linarith)
  simp only [id_eq,Real.norm_of_nonneg u.le,Real.norm_of_nonneg v.le] at ha hb
  rw [div_mul_eq_mul_div,one_mul] at ha
  rw [div_mul_eq_mul_div] at hb
  refine ⟨by omega,hl,by linarith,?_,?_⟩
  · linarith [(le_div_iff₀ p).mp ha]
  · linarith [(le_div_iff₀ (by positivity : 0 < (1+η)*slope η)).mp hb]

theorem slope_base {L η : ℝ} (he : 0 < η) (hl : 2 ≤ L)
    (h64 : log 64 ≤ η * log L / 2) :
    ∃ h y : ℕ, 1 ≤ h ∧ 7 ≤ y ∧ 16*h*L ≤ y ∧ (h : ℝ) ≤ 2 * L^(1+η) ∧
      (1+η) * log L ≤ log h ∧ log L ≤ log y ∧ log y ≤ slope η * log L := by
  let U := L^(1+η)
  let h := ⌈U⌉₊
  let y := 16*h*⌈L⌉₊
  have lp : 0 < L := by linarith
  have uh : 1 ≤ U := Real.one_le_rpow (by linarith) (by positivity)
  have h1 : U ≤ (h : ℝ) := Nat.le_ceil _
  have h2 : (h : ℝ) ≤ 2*U := by
    have t : (h : ℝ) < U+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hp : 1 ≤ h := by exact_mod_cast (show (1:ℝ) ≤ h by linarith)
  have y1 : 16*h*L ≤ (y : ℝ) := by unfold y; push_cast; gcongr; exact Nat.le_ceil _
  have y2 : (y : ℝ) ≤ 64*U*L := calc
    _ = 16*(h : ℝ)*(⌈L⌉₊ : ℝ) := by unfold y; push_cast; rfl
    _ ≤ 16*(2*U)*(2*L) := by
      have : (⌈L⌉₊ : ℝ) ≤ 2*L := by linarith [Nat.ceil_lt_add_one lp.le]
      gcongr
    _ = _ := by ring
  have y3 : L ≤ (y : ℝ) := by nlinarith
  have yp : 7 ≤ y := by exact_mod_cast (show (7:ℝ) ≤ y by nlinarith)
  have low := Real.log_le_log (by linarith : 0 < U) h1
  have up := Real.log_le_log (lp.trans_le y3) y2
  rw [Real.log_mul (by positivity) lp.ne', Real.log_mul (by norm_num) (by linarith)] at up
  unfold U at low up
  rw [Real.log_rpow lp] at low up
  unfold slope
  exact ⟨h,y,hp,yp,y1,h2,low,Real.log_le_log lp y3,by nlinarith⟩

theorem slope_count {L F η : ℝ} {k r h y : ℕ}
    (hl : 2 ≤ L) (hf : 0 < F) (hh : 1 ≤ h) (hy : 7 ≤ y)
    (h1 : 16*h*L ≤ (y : ℝ)) (h2 : (h : ℝ) ≤ 2 * L^(1+η))
    (low : F ≤ log y) (up : log y ≤ L) (hr : (r : ℝ) * log y ≤ 2*L)
    (hk : 16 * L^(2+η) ≤ (k : ℝ)*F) :
    2*h*r+1 ≤ y.primeCounting ∧ 2*h*r+1 ≤ k := by
  have p := hf.trans_le low
  have hp : (1:ℝ) ≤ h := by exact_mod_cast hh
  have p1 : ((2*h*r+1 : ℕ) : ℝ) * log y ≤ 5*h*L := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) h)]
  have p2 : 5*h*L ≤ (y : ℝ) * log 2 := by
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) y]
  have t := (Chebyshev.psi_ge_of_seven_le hy).trans (Chebyshev.psi_le_primeCounting_mul_log _)
  have hp' : 0 < L := by linarith
  have c : 5*h*L ≤ 16 * L^(2+η) := by
    rw [show 2+η = (1+η)+1 by ring, Real.rpow_add_one hp'.ne']
    nlinarith [mul_le_mul_of_nonneg_right h2 hp'.le, mul_pos hp' (by positivity : 0 < L^(1+η))]
  have u := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) (2*h*r+1))
  constructor
  · exact_mod_cast le_of_mul_le_mul_right ((p1.trans p2).trans t) p
  · exact_mod_cast le_of_mul_le_mul_right (u.trans (p1.trans (c.trans hk))) hf

theorem slope_volume {X h r y : ℕ} {η : ℝ} (he : 0 < η) (hx : 2 ≤ X) (hh : 1 ≤ h)
    (hu : (1+η)*slope η * log (log X) ≤ η * log X / 4)
    (ha : (1+η) * log (log X) ≤ log h) (hb : log y ≤ slope η * log (log X))
    (hr : 2*log X ≤ ((r : ℝ)+1) * log y) :
    (X : ℝ)^(1+extraPower η) ≤ (h : ℝ)^r := by
  have p : 0 < slope η := by unfold slope; positivity
  have hp : 0 < h := by omega
  have xp : 0 < X := by omega
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity),Real.log_pow]
  apply le_of_mul_le_mul_right _ p
  have t := hr.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have a := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 1+η)
  have b := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (r:ℝ) * slope η)
  have d := congrArg (fun w => w * log X) (slope_identity he)
  linarith

theorem slope_products {η : ℝ} (he : 0 < η) : ∀ᶠ X : ℕ in atTop,
    ∀ k : ℕ, SuperSquare η X k → ∃ j r y : ℕ, y ≤ X ∧ j+1 ≤ k ∧
      j+1 ≤ y.primeCounting ∧ y^r ≤ X^2 ∧ (X : ℝ)^(1+extraPower η) ≤ (j.choose r : ℝ) := by
  filter_upwards [slope_room he] with X hx
  intro k hk
  obtain ⟨hx,hl,h64,t,u⟩ := hx
  obtain ⟨h,y,hh,hy,h1,h2,ha,hb,hc⟩ := slope_base he hl h64
  have xp : 0 < X := by omega
  have yp : 0 < y := by omega
  have low : 0 < log (log X) := log_pos (by linarith)
  have up : log y ≤ log X := hc.trans t
  have yx : y ≤ X := by
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp up
  let r := Nat.log y (X^2)
  have rp : 0 < r := Nat.le_log_of_pow_le (by omega) (by rw [pow_one]; nlinarith)
  have rn : y^r ≤ X^2 := Nat.pow_log_le_self _ (by positivity)
  have a : (y : ℝ)^r ≤ (X : ℝ)^2 := by exact_mod_cast rn
  have b : (X : ℝ)^2 < (y : ℝ)^(r+1) := by
    exact_mod_cast (show X^2 < y^(r+1) from Nat.lt_pow_succ_log_self (by omega) _)
  have lo := Real.log_le_log (by positivity) a
  have hi := Real.log_lt_log (by positivity) b
  rw [Real.log_pow,Real.log_pow] at lo hi
  push_cast at lo hi
  obtain ⟨p,q⟩ := slope_count hl low hh hy h1 h2 hb up lo hk
  refine ⟨2*h*r,r,y,yx,q,p,rn,?_⟩
  apply (slope_volume he hx hh u ha hc hi.le).trans
  exact_mod_cast choose_lower (show 0 < h by omega) rp (le_refl _)

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Real Filter
noncomputable section

theorem sieve_loss {x a : ℝ} (hx : 2 ≤ x) (ha : 0 < a) :
    (4*x^2*x^2)^(a/6) ≤ x^a := by
  have p : 0 < x := by linarith
  have h : 4*x^2*x^2 ≤ x^6 := calc
    _ ≤ x^2*x^2*x^2 := by gcongr; nlinarith
    _ = _ := by ring
  have v := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ a/6)
  rw [← Real.rpow_natCast_mul p.le,show (↑(6:ℕ):ℝ)*(a/6) = a by push_cast; ring] at v
  exact v

theorem absorb_loss {x C a B : ℝ} (hx : 2 ≤ x) (ha : 0 < a) (hc : 0 < C)
    (u : B * x^(1+2*a) ≤ C * (4*x^2*x^2)^(a/6) * (4*x^2+x^2)) :
    B*x^a ≤ (5*C)*x := by
  have p : 0 < x := by linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < x*x^a)
  calc
    _ = B * x^(1+2*a) := by
      rw [two_mul,Real.rpow_add p,Real.rpow_add p,Real.rpow_one]
      ring
    _ ≤ _ := u
    _ ≤ C * x^a * (4*x^2+x^2) := by gcongr; exact sieve_loss hx ha
    _ = _ := by ring

theorem power_of_sieve (sq : SquareSieve) {η : ℝ} (he : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, SuperSquare η X k →
      (capacity X k : ℝ)*(X : ℝ)^(extraPower η/2) ≤ B * X := by
  let a := extraPower η / 2
  have ha : 0 < a := half_pos (extraPower_pos he)
  obtain ⟨C,hC,s⟩ := square_pairs sq (by positivity : 0 < a/6)
  refine ⟨5*C,by positivity,?_⟩
  filter_upwards [slope_room he,slope_products he] with X h u
  intro k hk
  obtain ⟨j,r,y,hy,lk,pi,v,t⟩ := u k hk
  have x : (2:ℝ) ≤ X := by exact_mod_cast h.1
  apply absorb_loss x ha hC
  rw [show 2*a = extraPower η by unfold a; ring]
  exact (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)).trans (s h.1 hy lk pi v)

theorem weighted_of_power {B a : ℝ} (hb : 0 < B) (ha : 0 < a) (A : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ w : ℝ, 0 ≤ w → w * (X : ℝ)^a ≤ B * X →
      w * (log X)^A < ε * quota X := by
  have small := (isLittleO_log_rpow_rpow_atTop (↑(A+2:ℕ)) ha).bound
    (show 0 < ε/(32*B) by positivity)
  filter_upwards [eventually_size,eventually_quota,eventually_quota_lower,
    tendsto_natCast_atTop_atTop.eventually small] with X h t q s
  intro w hw h1
  obtain ⟨hx,hl,_⟩ := h
  have p : 0 < X := by omega
  have l : 0 < log X := by linarith
  have m : 0 < (quota X : ℝ) := by exact_mod_cast t.1
  change ‖(log X)^(↑(A+2:ℕ) : ℝ)‖ ≤ ε/(32*B) * ‖(X : ℝ)^a‖ at s
  rw [Real.rpow_natCast,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div] at s
  have r := (le_div_iff₀ (by positivity : 0 < 32*B)).mp s
  have v : w * (log X)^(A+2) * (32*B) ≤ ε * B * X := calc
    _ = w * ((log X)^(A+2) * (32*B)) := by ring
    _ ≤ w * (ε * (X:ℝ)^a) := mul_le_mul_of_nonneg_left r hw
    _ = ε * (w * (X:ℝ)^a) := by ring
    _ ≤ ε * (B*X) := mul_le_mul_of_nonneg_left h1 he.le
    _ = _ := by ring
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (log X)^2 * (32*B))
  rw [pow_add] at v
  have d := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ ε*B)
  linarith [show 0 < ε * B * quota X * (log X)^2 by positivity]

theorem weighted_of_sieve (sq : SquareSieve) {η : ℝ} (he : 0 < η) (A : ℕ)
    {ε : ℝ} (hp : 0 < ε) : ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, SuperSquare η X k →
      (capacity X k : ℝ) * (log X)^A < ε * quota X := by
  obtain ⟨B,hb,g⟩ := power_of_sieve sq he
  filter_upwards [g,weighted_of_power hb (half_pos (extraPower_pos he)) A hp] with X u v
  exact fun k h => v _ (Nat.cast_nonneg _) (u k h)

end
end GoldbachResearchTail.PF06
