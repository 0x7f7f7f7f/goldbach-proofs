import Mathlib

/-!
Weighted prime supports for simultaneous translations.

The partition question in Erdős, Some Unconventional Problems in
Number Theory, item 5, motivates this result. Earlier affirmative
claims for one recurrent prime semigroup include those of Liam Price
and Yi Yu. Yu's sparse adjustment by averaging is prior inspiration.

Here the support must work for all sizes, even for weights with
unbounded spikes. Average over two ranges of divisors for each
finite family of progressions. Charge every square divisor as well,
then combine the resulting finite supports under one budget.
-/

/-!
Uniform first moment bounds for divisors in an affine progression.
-/
namespace DilateCosts

open Finset Filter

/-- Moduli dividing one of finitely many affine forms. -/
def hits (C : Finset ℕ) (k m : ℕ) : Prop :=
  ∃ c ∈ C, m ∣ 1+c*k

theorem class_count (c m X : ℕ) :
    ((Icc 1 X).filter fun k => m ∣ 1+c*k).card ≤ X/m+1 := by
  let s := (Icc 1 X).filter fun k => m ∣ 1+c*k
  have b (k : ℕ) (h : k ∈ s) : m ∣ 1+c*k := (mem_filter.mp h).2
  have same (k : ℕ) (hk : k ∈ s) (j : ℕ) (hj : j ∈ s) : k ≡ j [MOD m] := by
    have u : m.Coprime c := Nat.Coprime.of_dvd_left (b k hk)
      ((Nat.coprime_add_mul_left_left 1 c k).mpr (Nat.coprime_one_left ..))
    exact Nat.ModEq.cancel_left_of_coprime u
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1)
        ((Nat.modEq_zero_iff_dvd.mpr (b k hk)).trans (Nat.modEq_zero_iff_dvd.mpr (b j hj)).symm))
  have inj : Set.InjOn (fun k => k/m) (s : Set ℕ) := by
    intro k hk j hj h
    have a : k % m = j % m := same k hk j hj
    change k/m = j/m at h
    exact (Nat.mod_add_div k m).symm.trans (by rw [a,h,Nat.mod_add_div])
  rw [← card_range (X/m+1)]
  exact card_le_card_of_injOn _ (fun k hk =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Icc.mp (mem_filter.mp hk).1).2))) inj

open scoped Classical in
theorem hit_count (C : Finset ℕ) (m X : ℕ) :
    ((Icc 1 X).filter fun k => hits C k m).card ≤ C.card * (X/m+1) := by
  let U (c : ℕ) := (Icc 1 X).filter fun k => m ∣ 1+c*k
  have cover : ((Icc 1 X).filter fun k => hits C k m) ⊆ C.biUnion U := by
    intro k hk
    obtain ⟨hz,c,hc,b⟩ := mem_filter.mp hk
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨hz,b⟩⟩
  calc
    _ ≤ ∑ c ∈ C, (U c).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _c ∈ C, (X/m+1) := sum_le_sum fun c _ => class_count c m X
    _ = _ := by rw [sum_const,smul_eq_mul]

/-- A summable divisor weight admits uniformly cheap finite tails. -/
theorem cutoff (w : ℕ → ℝ) (h : Summable fun m : ℕ => w m / m)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℕ, ∀ s : Finset ℕ, (∀ m ∈ s, B < m) → ∑ m ∈ s, w m / m < δ := by
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp h δ hd
  refine ⟨s.sup id, fun t ht => ?_⟩
  have ds : Disjoint t s := disjoint_left.mpr (fun {x} hx g =>
    (ht _ hx).not_ge (le_sup (f:=id) g))
  exact lt_of_le_of_lt (le_abs_self _) (by simpa only [Real.norm_eq_abs] using hs t ds)

open scoped Classical in
noncomputable def cost (w : ℕ → ℝ) (C S : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ m ∈ S, if hits C k m then w m else 0

theorem average {D X N : ℕ} (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (C S : Finset ℕ) (hC : C.card ≤ N)
    (b : ∀ m ∈ S, 0 < m ∧ m ≤ D*X) :
    ∑ k ∈ Icc 1 X, cost w C S k ≤
      N * ((D:ℝ)+1) * X * ∑ m ∈ S, w m / m := by
  classical
  unfold cost
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro m hm
  obtain ⟨pos,bd⟩ := b m hm
  have hb : ((X/m+1:ℕ):ℝ) * m ≤ ((D:ℝ)+1)*X := by
    have r := Nat.div_mul_le_self X m
    exact_mod_cast (show (X/m+1)*m ≤ (D+1)*X by rw [add_mul,add_mul,one_mul,one_mul];omega)
  let U := (Icc 1 X).filter (fun k => hits C k m)
  have count : U.card ≤ N*(X/m+1) :=
    (hit_count C m X).trans (Nat.mul_le_mul_right _ hC)
  have e : (U.card:ℝ) * m ≤ N*((D:ℝ)+1)*X := by
    calc
      _ ≤ (N*(X/m+1):ℕ) * (m:ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
      _ = N * (((X/m+1:ℕ):ℝ) * m) := by rw [Nat.cast_mul,mul_assoc]
      _ ≤ _ := by rw [mul_assoc (N:ℝ)];exact mul_le_mul_of_nonneg_left hb (by positivity)
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < m)]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right e (hw m)

/-- With at most N forms, a single lower cutoff suffices even if their
coefficients are subsequently chosen arbitrarily large. -/
theorem cheap {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : Summable fun m : ℕ => w m / m) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ B, ∀ H ≥ B, ∀ C : Finset ℕ, C.card ≤ N →
      ∃ k > 0, ∃ S : Finset ℕ,
        (∀ m, m ∈ S ↔ H < m ∧ hits C k m) ∧ ∑ m ∈ S, w m < ε := by
  classical
  have cut (D : ℕ) :
      ∃ B : ℕ, ∀ T ≥ B, ∀ X : ℕ, 0 < X → ∀ C : Finset ℕ, C.card ≤ N →
        ∀ R : ℕ, R ≤ D*X →
        ∑ k ∈ Icc 1 X, cost w C (Ioc T R) k < ε/2 * X := by
    obtain ⟨B,hB⟩ := cutoff w hs
      (show 0 < ε/2 / (((N+1:ℕ):ℝ)*(D+1)) by positivity)
    refine ⟨B,fun T hT X hx C hc R hr => ?_⟩
    have e := average (D:=D) w hw C (Ioc T R) (Nat.le_succ_of_le hc)
      (fun m hm => ⟨lt_of_le_of_lt (Nat.zero_le T) (mem_Ioc.mp hm).1,
        (mem_Ioc.mp hm).2.trans hr⟩)
    have h := hB (Ioc T R) (fun m hm => hT.trans_lt (mem_Ioc.mp hm).1)
    rw [lt_div_iff₀ (by positivity)] at h
    apply e.trans_lt
    rw [mul_right_comm, mul_comm _ (∑ m ∈ Ioc T R, w m / m)]
    exact mul_lt_mul_of_pos_right h (by positivity)
  obtain ⟨B,b⟩ := cut 1
  refine ⟨B,fun H hb C hc => ?_⟩
  let D := C.sup id + 1
  obtain ⟨Y,y⟩ := cut D
  let X := H+Y+1
  have hx : 0 < X := Nat.succ_pos _
  have hdx : X ≤ D*X := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have low := b H hb X hx C hc X (by simp)
  have hi := y X (by unfold X;omega) X hx C hc (D*X) le_rfl
  have full : ∑ k ∈ Icc 1 X, cost w C (Ioc H (D*X)) k < ∑ _k ∈ Icc 1 X, ε := by
    have u := Ioc_union_Ioc_eq_Ioc (show H ≤ X by unfold X;omega) hdx
    have j : Disjoint (Ioc H X) (Ioc X (D*X)) :=
      disjoint_left.mpr fun _ ha hb => (mem_Ioc.mp hb).1.not_ge (mem_Ioc.mp ha).2
    rw [← u,sum_const,Nat.card_Icc,nsmul_eq_mul,show X+1-1=X by omega]
    simp only [cost,sum_union j,sum_add_distrib] at low hi ⊢
    exact (add_lt_add low hi).trans_eq (by ring)
  obtain ⟨k,hk,t⟩ := exists_lt_of_sum_lt full
  have kp := mem_Icc.mp hk
  refine ⟨k,kp.1,(Ioc H (D*X)).filter (hits C k),?_,?_⟩
  · intro m
    rw [mem_filter,mem_Ioc]
    refine ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,?_⟩,e.2⟩⟩
    obtain ⟨c,hc',dvd⟩ := e.2
    have c' : c ≤ C.sup id := le_sup (f:=id) hc'
    have r := Nat.mul_le_mul c' kp.2
    apply (Nat.le_of_dvd (by omega : 0 < 1+c*k) dvd).trans
    unfold D
    rw [add_mul,one_mul]
    omega
  · rw [sum_filter]
    exact t

end DilateCosts

/-! Simultaneously translating a finite block while controlling its new
prime divisors and excluding every square divisor in the cofactors. -/
namespace DilateCosts

open Finset

private def penalty (m : ℕ) : ℝ := if m.sqrt ^ 2 = m then 1 else 0

private theorem penalty_summable : Summable (fun m : ℕ => penalty m / m) := by
  have inj : Function.Injective (fun i : ℕ => i^2) := Nat.pow_left_injective (by decide)
  refine (inj.summable_iff (f:=fun m => penalty m / m) ?_).mp ?_
  · intro x hx
    have h : x.sqrt^2 ≠ x := fun e => hx ⟨x.sqrt,e⟩
    simp [penalty,h]
  · simpa [Function.comp_def,penalty,sq,Nat.sqrt_eq] using
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

def FactorStep (n t : ℕ) (E : Set ℕ) : Prop :=
  0 < t ∧ ∀ a b : ℕ, 0 < a → a ≤ n → 0 < b → b ≤ n →
    ∃ u : ℕ, a+b*t = a*u ∧ Squarefree u ∧ a.Coprime u ∧
      ∀ p : ℕ, p.Prime → p ∣ u → n < p ∧ p ∈ E

theorem FactorStep.mono {n t : ℕ} {E E' : Set ℕ} (f : FactorStep n t E) (h : E ⊆ E') :
    FactorStep n t E' := by
  refine ⟨f.1,fun a b ha la hb lb => ?_⟩
  obtain ⟨u,e,s,c,d⟩ := f.2 a b ha la hb lb
  exact ⟨u,e,s,c,fun p hp v => ⟨(d p hp v).1,h (d p hp v).2⟩⟩

/-- One seed set for every rational slope b/a of bounded height. -/
theorem finite_step {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (hs : Summable fun m : ℕ => w m / m) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ E : Finset ℕ, (∀ p ∈ E, Nat.Prime p) ∧ ∑ p ∈ E, w p < ε ∧
      ∃ t, FactorStep n t E := by
  classical
  let v (m : ℕ) := w m + penalty m
  have hp (m : ℕ) : 0 ≤ penalty m := by unfold penalty;split <;> norm_num
  have h₁ (m : ℕ) : 0 ≤ v m := add_nonneg (hw m) (hp m)
  have h₂ : Summable (fun m : ℕ => v m / m) := by
    simpa only [v,add_div] using hs.add penalty_summable
  obtain ⟨B,hB⟩ := cheap h₁ h₂ (n*n) (lt_min he zero_lt_one)
  let H := n+B
  let M := H.factorial
  let coeff (a b : ℕ) := M * ((M/a)*b)
  let A := Icc 1 n
  let C := (A ×ˢ A).image fun z => coeff z.1 z.2
  have sz : C.card ≤ n*n := card_image_le.trans (by simp [A])
  obtain ⟨k,hk,S,sel,cost⟩ := hB H (Nat.le_add_left ..) C sz
  refine ⟨S.filter Nat.Prime,fun p h => (mem_filter.mp h).2,?_,M*(M*k),?_⟩
  · calc
      _ ≤ ∑ p ∈ S, w p := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun i _ _ => hw i)
      _ ≤ ∑ p ∈ S, v p := sum_le_sum (fun i _ => le_add_of_nonneg_right (hp i))
      _ < ε := (lt_min_iff.mp cost).1
  · have hm : 0 < M := Nat.factorial_pos H
    refine ⟨by positivity,fun a b ha la hb lb => ?_⟩
    let c := coeff a b
    let u := 1+c*k
    have hc : c ∈ C := mem_image.mpr ⟨(a,b),
      mem_product.mpr ⟨mem_Icc.mpr ⟨ha,la⟩,mem_Icc.mpr ⟨hb,lb⟩⟩,rfl⟩
    have dm : M ∣ c := dvd_mul_right ..
    have cm : u.Coprime M := ((Nat.coprime_add_mul_left_left 1 c k).mpr
      (Nat.coprime_one_left ..)).of_dvd_right dm
    have aa : a ∣ M := Nat.dvd_factorial ha (la.trans (Nat.le_add_right ..))
    have hit (p : ℕ) (pr : p.Prime) (dv : p ∣ u) : H < p := by
      by_contra! z
      have t : p ∣ u.gcd M := Nat.dvd_gcd dv (Nat.dvd_factorial pr.pos z)
      rw [cm.gcd_eq_one] at t
      exact pr.not_dvd_one t
    refine ⟨u,?_,?_,(cm.of_dvd_right aa).symm,?_⟩
    · unfold u c coeff
      have div := Nat.mul_div_cancel' aa
      calc
        _ = a+M*(a*(M/a))*b*k := by rw [div];ring
        _ = _ := by ring
    · apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p pr dv
      have g := (hit p pr ((dvd_mul_right ..).trans dv)).trans_le (Nat.le_mul_of_pos_right _ pr.pos)
      have h : p*p ∈ S := (sel _).mpr ⟨g,c,hc,dv⟩
      have e := single_le_sum (f:=v) (fun x _ => h₁ x) h
      have q : penalty (p*p) = 1 := by simp [penalty,Nat.sqrt_eq,sq]
      exact (lt_min_iff.mp cost).2.not_ge ((show 1 ≤ v (p*p) by
        unfold v;rw [q];exact le_add_of_nonneg_left (hw _)).trans e)
    · intro p pr dv
      have g := hit _ pr dv
      exact ⟨(Nat.le_add_right n B).trans_lt g,
        mem_filter.mpr ⟨(sel _).mpr ⟨g,c,hc,dv⟩,pr⟩⟩

theorem union_cost {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (S : ℕ → Finset ℕ) (I : Finset ℕ) :
    ∑ p ∈ I.biUnion S, w p ≤ ∑ n ∈ I, ∑ p ∈ S n, w p := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [biUnion_insert,sum_insert ha]
    have e := sum_union_inter (s₁:=S a) (s₂:=I.biUnion S) (f:=w)
    exact (le_add_of_nonneg_right (sum_nonneg (s:=S a ∩ I.biUnion S)
      (fun i _ => hw i))).trans (e.le.trans (add_le_add le_rfl ih))

/-- An arbitrarily cheap set of primes works simultaneously at all scales.
The permitted weights may be unbounded or supported on very sparse sets. -/
theorem sparse_cofactors {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (hs : Summable fun m : ℕ => w m / m) {ε : ℝ} (he : 0 < ε) :
    ∃ E : Set ℕ, (∀ p ∈ E, Nat.Prime p) ∧
      (∀ s : Finset ℕ, (∀ p ∈ s, p ∈ E) → ∑ p ∈ s, w p ≤ ε) ∧
      ∀ n, ∃ t, FactorStep n t E := by
  classical
  choose S g using fun n : ℕ => finite_step hw hs n
    (show 0 < ε/2/2^n by positivity)
  let E : Set ℕ := {p | ∃ n, p ∈ S n}
  refine ⟨E,?_,?_,?_⟩
  · rintro p ⟨n,h⟩
    exact (g n).1 p h
  · intro s h
    change ∀ p ∈ s, ∃ n, p ∈ S n at h
    choose! f hf using h
    let I := s.image f
    have inc : s ⊆ I.biUnion S := fun p hp =>
      mem_biUnion.mpr ⟨f p,mem_image_of_mem _ hp,hf p hp⟩
    calc
      _ ≤ ∑ p ∈ I.biUnion S, w p := sum_le_sum_of_subset_of_nonneg inc (fun p _ _ => hw p)
      _ ≤ ∑ n ∈ I, ∑ p ∈ S n, w p := union_cost hw S I
      _ ≤ ∑ n ∈ I, ε/2/2^n := sum_le_sum fun n _ => (g n).2.1.le
      _ ≤ ε := ((hasSum_geometric_two' ε).summable.sum_le_tsum I (fun i _ => by positivity)).trans_eq (hasSum_geometric_two' ε).tsum_eq
  · intro n
    obtain ⟨t,ht⟩ := (g n).2.2
    exact ⟨t,ht.mono fun _ hp => ⟨n,hp⟩⟩

end DilateCosts

/-- Every nonnegative weight with summable reciprocal cost admits a
common arbitrarily cheap prime support for all finite translation grids. -/
theorem DilateCosts.weighted_statement :
    ∀ w : ℕ → ℝ, (∀ m, 0 ≤ w m) → (Summable fun m : ℕ => w m / m) →
    ∀ ε : ℝ, 0 < ε → ∃ E : Set ℕ, (∀ p ∈ E, Nat.Prime p) ∧
      (∀ s : Finset ℕ, (∀ p ∈ s, p ∈ E) → ∑ p ∈ s, w p ≤ ε) ∧
      ∀ n : ℕ, ∃ t : ℕ, 0 < t ∧ ∀ a b : ℕ, 0 < a → a ≤ n → 0 < b → b ≤ n →
        ∃ u : ℕ, a+b*t = a*u ∧ Squarefree u ∧ a.Coprime u ∧
          ∀ p : ℕ, p.Prime → p ∣ u → n < p ∧ p ∈ E :=
  fun _ hw hs _ he => DilateCosts.sparse_cofactors hw hs he

theorem Conjectures.PaperProblems.CofactorGrids : (by
  classical
  exact
    ∀ w : ℕ → ℝ, (∀ m, 0 ≤ w m) → (Summable fun m : ℕ => w m / m) →
      ∀ ε : ℝ, 0 < ε → ∃ E : Set ℕ, (∀ p ∈ E, Nat.Prime p) ∧
        (∀ s : Finset ℕ, (∀ p ∈ s, p ∈ E) → ∑ p ∈ s, w p ≤ ε) ∧
        ∀ n : ℕ, ∃ t : ℕ, 0 < t ∧ ∀ a b : ℕ, 0 < a → a ≤ n → 0 < b → b ≤ n →
          ∃ u : ℕ, a+b*t = a*u ∧ Squarefree u ∧ a.Coprime u ∧
            ∀ p : ℕ, p.Prime → p ∣ u → n < p ∧ p ∈ E) :=
  DilateCosts.weighted_statement
