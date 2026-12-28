import Mathlib

/-!
# Weighted tests for polynomial returns

Motivated by item 5 in P. Erdős, Some Unconventional Problems in
Number Theory, Mathematics Magazine 52 (1979), 67–70. This is a
criterion and does not assume that the sums of two squares recur.

The proof first converts positive translations into divisibility
conditions and an exact test by one product. The next sections
construct a sequence of shifts for multiaffine polynomials. The
last counting argument upgrades arbitrarily small relative loss
to a simultaneous hit on each fixed finite interval.
-/

/-!
Modular return times for positive translates.

A set that contains a positive translate of each of its finite
subsets also has this property with every prescribed divisor of
the shift. Zero is excluded from the samples, as in Erdős 675.
-/
namespace PositiveTranslation

/-- Every positive element of the initial segment returns. -/
def Forward (A : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, 0 < t ∧ ∀ a : ℕ, 0 < a → a ≤ n → a ∈ A → a + t ∈ A

/-- Every membership indicator in the initial segment returns. -/
def Returns (A : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, 0 < t ∧ ∀ a : ℕ, 0 < a → a ≤ n → (a ∈ A ↔ a + t ∈ A)

variable {A : Set ℕ}

theorem Returns.forward (h : Returns A) : Forward A := by
  intro n
  obtain ⟨t,ht,hA⟩ := h n
  exact ⟨t,ht,fun a ha han => (hA a ha han).mp⟩

/-- Every forward difference of this sequence works on the same window. -/
theorem Forward.differences (h : Forward A) (n : ℕ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ i j : ℕ, i ≤ j → ∀ a : ℕ, 0 < a → a ≤ n → a ∈ A →
        a + (u j - u i) ∈ A := by
  choose t ht htA using h
  let u : ℕ → ℕ := Nat.rec 0 (fun _ b => b + t (n+b))
  have hu (j : ℕ) : u (j+1) = u j + t (n+u j) := rfl
  have inc : StrictMono u := strictMono_nat_of_lt_succ fun j => by
    rw [hu]
    exact Nat.lt_add_of_pos_right (ht _)
  refine ⟨u,inc,?_⟩
  intro i j hij a ha han haA
  induction j, hij using Nat.le_induction with
  | base => simpa using haA
  | succ j hij ih =>
    have := inc.monotone hij
    rw [hu, show u j + t (n+u j) - u i = u j - u i + t (n+u j) by omega,
        ← add_assoc]
    exact htA (n+u j) _ (by omega) (by omega) ih

/-- Even one-sided recurrence admits arbitrarily prescribed moduli. -/
theorem Forward.multiple (h : Forward A) (n q : ℕ) (hq : 0 < q) :
    ∃ s : ℕ, 0 < s ∧ ∀ a : ℕ, 0 < a → a ≤ n → a ∈ A → a + q*s ∈ A := by
  obtain ⟨u,inc,hu⟩ := h.differences n
  let f (i : ℕ) : Fin q := ⟨u i % q,Nat.mod_lt _ hq⟩
  obtain ⟨i,j,ij,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨a,b,ab,he⟩ : ∃ a b, a < b ∧ f a = f b := by
    rcases ij.lt_or_gt with l | l
    · exact ⟨i,j,l,eq⟩
    · exact ⟨j,i,l,eq.symm⟩
  have hm : u a ≡ u b [MOD q] := congrArg Fin.val he
  obtain ⟨s,hs⟩ := (Nat.modEq_iff_dvd' (inc ab).le).mp hm
  have hpos : 0 < q*s := hs ▸ Nat.sub_pos_of_lt (inc ab)
  refine ⟨s,Nat.pos_of_mul_pos_left hpos,?_⟩
  rw [← hs]
  exact hu a b ab.le

end PositiveTranslation

/-!
A single product test for translation of a multiplicative set.

Only removal of coprime factors is needed. A finite product of
positive elements of a monoid supplies a common multiple whose
complementary factors still belong to the monoid.
-/
namespace PositiveTranslation

open Finset

/-- Membership in products of coprime numbers is detected factor by factor. -/
def Extract (M : Submonoid ℕ) : Prop :=
  ∀ a b : ℕ, a.Coprime b → a*b ∈ M → a ∈ M

variable {M : Submonoid ℕ}

noncomputable def samples (M : Submonoid ℕ) (n : ℕ) : Finset ℕ :=
  by classical exact {a ∈ Icc 1 n | a ∈ M}

theorem mem_samples {a n : ℕ} :
    a ∈ samples M n ↔ 0 < a ∧ a ≤ n ∧ a ∈ M := by
  classical
  simp only [samples, mem_filter, mem_Icc, Nat.succ_le_iff, and_assoc]

theorem denominators (M : Submonoid ℕ) (n : ℕ) :
    ∃ D : ℕ, 0 < D ∧
      ∀ a ∈ samples M n, ∃ b : ℕ, 0 < b ∧ b ≤ D ∧ b ∈ M ∧ D = a*b := by
  let S := samples M n
  refine ⟨∏ a ∈ S, a, prod_pos (fun a ha => (mem_samples.mp ha).1), ?_⟩
  intro a ha
  have he := mul_prod_erase S (fun x => x) ha
  refine ⟨∏ b ∈ S.erase a,b, prod_pos (fun b hb =>
    (mem_samples.mp (mem_of_mem_erase hb)).1),?_,?_,he.symm⟩
  · rw [← he]
    exact Nat.le_mul_of_pos_left _ (mem_samples.mp ha).1
  · exact M.prod_mem fun b hb => (mem_samples.mp (mem_of_mem_erase hb)).2.2

theorem coprime_one_add {a z : ℕ} (h : a ∣ z) : a.Coprime (1+z) := by
  obtain ⟨k,rfl⟩ := h
  exact (Nat.coprime_add_mul_left_right a 1 k).mpr (Nat.coprime_one_right _)

/-- Clearing all differences makes the values at distinct indices coprime. -/
theorem separate {a b n z : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hn : a ≠ b)
    (hz : n.factorial ∣ z) : (1+a*z).Coprime (1+b*z) := by
  suffices h : ∀ x y, x < y → y ≤ n → (1+x*z).Coprime (1+y*z) by
    rcases hn.lt_or_gt with l | l
    · exact h _ _ l hb
    · exact (h _ _ l ha).symm
  intro x y l hy
  refine Nat.coprime_of_dvd fun p hp hx hpy => ?_
  have h : p ∣ y-x := by
    have e : y*(1+x*z) - x*(1+y*z) = y-x := by
      rw [mul_add, mul_add x, mul_one, mul_one, mul_left_comm y x,
        Nat.add_sub_add_right]
    rw [← e]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hpy _)
  have hd : p ∣ z := h.trans ((Nat.dvd_factorial (by omega) (by omega)).trans hz)
  exact hp.not_dvd_one <| by
    have := Nat.dvd_sub hx (dvd_mul_of_dvd_right hd x)
    rwa [Nat.add_sub_cancel] at this

def SingleTest (M : Submonoid ℕ) : Prop :=
  ∀ n : ℕ, ∃ s : ℕ, 0 < s ∧
    (∏ a ∈ samples M n, (1+a*(n.factorial*s))) ∈ M

/-- Use the same common multiple to clear every denominator. -/
theorem Forward.singleTest (h : Forward (M : Set ℕ)) (hm : Extract M) :
    SingleTest M := by
  intro n
  obtain ⟨D,hD,hdiv⟩ := denominators M n
  obtain ⟨k,hk,R⟩ := h.multiple D (D*(n.factorial*D)) (by positivity)
  refine ⟨D*k,by positivity,M.prod_mem ?_⟩
  intro a ha
  obtain ⟨b,hb,hle,hmem,db⟩ := hdiv a ha
  have c : b ∣ a*(n.factorial*(D*k)) := by
    rw [db]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  apply hm _ b (coprime_one_add c).symm
  have eq : (1+a*(n.factorial*(D*k)))*b = b + D*(n.factorial*D)*k := by
    rw [db]
    ring
  exact eq.symm ▸ R b hb hle hmem

theorem SingleTest.simultaneous (h : SingleTest M) (hm : Extract M) (n : ℕ) :
    ∃ z : ℕ, 0 < z ∧ n.factorial ∣ z ∧ ∀ a ∈ samples M n, 1 + a*z ∈ M := by
  obtain ⟨s,hs,hprod⟩ := h n
  let S := samples M n
  let z := n.factorial*s
  have hz : n.factorial ∣ z := dvd_mul_right _ _
  refine ⟨z,Nat.mul_pos (Nat.factorial_pos _) hs,hz,?_⟩
  intro a ha
  let f (b : ℕ) := 1+b*z
  have he := mul_prod_erase S f ha
  apply hm _ (∏ b ∈ S.erase a, f b)
  · apply Nat.Coprime.prod_right
    intro b hb
    exact separate (mem_samples.mp ha).2.1
      (mem_samples.mp (mem_of_mem_erase hb)).2.1 (mem_erase.mp hb).1.symm hz
  · change f a * (∏ b ∈ S.erase a, f b) ∈ M
    rw [he]
    exact hprod

end PositiveTranslation

/-! From a single product value to common return times for every slope. -/
namespace PositiveTranslation

variable {M : Submonoid ℕ}

theorem extract_add (hm : Extract M) {a t : ℕ}
    (hd : a*a ∣ t) (h : a+t ∈ M) : a ∈ M := by
  obtain ⟨k,rfl⟩ := hd
  apply hm a (1+a*k) (coprime_one_add (dvd_mul_right a k))
  rwa [mul_add, mul_one, ← mul_assoc]

def Grids (M : Submonoid ℕ) : Prop :=
  ∀ n q : ℕ, 0 < q → ∃ t : ℕ, 0 < t ∧ q ∣ t ∧
    ∀ a : ℕ, 0 < a → a ≤ n → ∀ b ∈ samples M n, (a ∈ M ↔ a+b*t ∈ M)

theorem SingleTest.grids (h : SingleTest M) (hm : Extract M) : Grids M := by
  intro n q hq
  obtain ⟨D,hD,hdiv⟩ := denominators M n
  let N := q + n*n + n*D
  obtain ⟨z,hz,hd,H⟩ := h.simultaneous hm N
  have hdvd (a : ℕ) (ha : 0 < a) (hle : a ≤ N) : a ∣ z :=
    (Nat.dvd_factorial ha hle).trans hd
  refine ⟨D*z, Nat.mul_pos hD hz, dvd_mul_of_dvd_right (hdvd q hq (by unfold N; omega)) _, ?_⟩
  intro a ha han b hb
  constructor
  · intro hma
    obtain ⟨c,hc,hle,hmc,dc⟩ := hdiv a (mem_samples.mpr ⟨ha,han,hma⟩)
    obtain ⟨hb0,hbn,hmb⟩ := mem_samples.mp hb
    have hbc : b*c ∈ samples M N := by
      refine mem_samples.mpr ⟨Nat.mul_pos hb0 hc,?_,M.mul_mem hmb hmc⟩
      exact (Nat.mul_le_mul hbn hle).trans (Nat.le_add_left _ _)
    have he : a+b*(D*z) = a*(1+b*c*z) := by rw [dc]; ring
    rw [he]
    exact M.mul_mem hma (H _ hbc)
  · apply extract_add hm
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_right
    exact hdvd _ (Nat.mul_pos ha ha)
      ((Nat.mul_le_mul han han).trans (by unfold N; omega))

theorem Grids.returns (h : Grids M) : Returns (M : Set ℕ) := by
  intro n
  obtain ⟨t,ht,_,hT⟩ := h (n+1) 1 (by decide)
  refine ⟨t,ht,?_⟩
  intro a ha han
  change a ∈ M ↔ a + t ∈ M
  simpa only [one_mul] using hT a ha (by omega) 1
    (mem_samples.mpr ⟨by decide,by omega,M.one_mem⟩)

/-- One-sided returns, exact recurrence, one multiplicative test and
simultaneous return of all finite dilation patterns are equivalent. -/
theorem characterization (hm : Extract M) :
    (Forward (M : Set ℕ) ↔ Returns (M : Set ℕ)) ∧
    (Returns (M : Set ℕ) ↔ SingleTest M) ∧
    (SingleTest M ↔ Grids M) :=
  ⟨⟨fun h => ((h.singleTest hm).grids hm).returns, Returns.forward⟩,
    ⟨fun h => h.forward.singleTest hm, fun h => (h.grids hm).returns⟩,
    ⟨fun h => h.grids hm, fun h => h.returns.forward.singleTest hm⟩⟩

end PositiveTranslation

/-!
Simultaneous return for multi-affine polynomials.

At every nonempty face use a positive coefficient from the monoid.
The constant term need only be positive. The least variable index
sets the permitted coefficient bound. All finite shapes share the
same increasing sequence.
-/
namespace PositiveTranslation

open Finset

variable {M : Submonoid ℕ}

def evalBlock (x : ℕ → ℕ) (F : Finset ℕ) (c : Finset ℕ → ℕ) :=
  ∑ U ∈ F.powerset, c U * ∏ i ∈ U, x i

theorem eval_insert {i : ℕ} {F : Finset ℕ} (h : i ∉ F) (x c) :
    evalBlock x (insert i F) c = evalBlock x F c +
      evalBlock x F (fun U => c (insert i U)) * x i := by
  unfold evalBlock
  rw [sum_powerset_insert h, sum_mul]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro U hu
  rw [prod_insert (show i ∉ U from fun hi => h (mem_powerset.mp hu hi))]
  ring

theorem eval_bounds {i n : ℕ} {F : Finset ℕ} (h : ∀ j ∈ F, j < i)
    (x : ℕ → ℕ) {c : Finset ℕ → ℕ} (hc : 0 < c ∅) (hc' : ∀ U ⊆ F, c U ≤ n) :
    0 < evalBlock x F c ∧ evalBlock x F c ≤ n * ∏ j ∈ range i, (1+x j) := by
  constructor
  · have h1 := single_le_sum (f := fun U => c U * ∏ j ∈ U, x j)
      (fun _ _ => Nat.zero_le _) (mem_powerset.mpr (empty_subset F))
    rw [prod_empty,mul_one] at h1
    exact lt_of_lt_of_le hc h1
  · calc
      _ ≤ ∑ U ∈ F.powerset, n * ∏ j ∈ U, x j :=
        sum_le_sum fun U hU => Nat.mul_le_mul_right _ (hc' _ (mem_powerset.mp hU))
      _ = n * ∏ j ∈ F, (1+x j) := by rw [← mul_sum, prod_one_add]
      _ ≤ _ := Nat.mul_le_mul_left _ (prod_le_prod_of_subset_of_one_le
        (fun j hj => mem_range.mpr (h j hj)) (fun j _ _ => Nat.le_add_right 1 _))

/-- Generated shifts work even for sums of every earlier monomial. -/
def Levels (M : Submonoid ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, let L := (i+1) * ∏ j ∈ range i, (1+x j)
    ∀ a : ℕ, 0 < a → a ≤ L → ∀ b ∈ samples M L, (a ∈ M ↔ a+b*x i ∈ M)

theorem Grids.levels (h : Grids M) (f : ℕ → ℕ) :
    ∃ x : ℕ → ℕ, StrictMono x ∧ (∀ i, f i < x i ∧ (f i + 1) ∣ x i) ∧ Levels M x := by
  have step (i B : ℕ) : ∃ t, (i+1)*B < t ∧ f i < t ∧ (f i+1) ∣ t ∧
      ∀ a : ℕ, 0 < a → a ≤ (i+1)*B →
        ∀ b ∈ samples M ((i+1)*B), (a ∈ M ↔ a+b*t ∈ M) := by
    obtain ⟨t,ht,hd,hr⟩ := h ((i+1)*B) (((i+1)*B+1)*(f i+1)) (by positivity)
    have e := Nat.le_of_dvd ht hd
    have a := Nat.le_mul_of_pos_right ((i+1)*B+1) (Nat.succ_pos (f i))
    have b := Nat.le_mul_of_pos_left (f i+1) (Nat.succ_pos ((i+1)*B))
    exact ⟨t, a.trans e, b.trans e, (dvd_mul_left _ _).trans hd, hr⟩
  choose t ht hf hd he using step
  let B : ℕ → ℕ := Nat.rec 1 (fun i b => b * (1 + t i b))
  let x (i : ℕ) := t i (B i)
  have eq (i : ℕ) : B (i+1) = B i * (1+x i) := rfl
  have fac (i : ℕ) : B i = ∏ j ∈ range i, (1+x j) := by
    induction i with
    | zero => exact (prod_range_zero _).symm
    | succ i ih => rw [eq,ih,prod_range_succ]
  have bp (i : ℕ) : 0 < B i := by rw [fac]; exact prod_pos fun j _ => by omega
  refine ⟨x,strictMono_nat_of_lt_succ ?_,fun i => ⟨hf _ _,hd _ _⟩,?_⟩
  · intro i
    have h1 : x i < B (i+1) := by
      rw [eq]
      exact lt_of_lt_of_le (by omega : x i < 1+x i) (Nat.le_mul_of_pos_left _ (bp i))
    exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos (i+1))).trans_lt (ht _ _))
  · intro i
    dsimp only
    rw [← fac]
    exact he _ _

/-- A positive constant with a downward closed collection of monomials.
Each present nonconstant monomial has coefficient in M. -/
def Shape (M : Submonoid ℕ) (n : ℕ) (F : Finset ℕ) (c : Finset ℕ → ℕ) : Prop :=
  0 < c ∅ ∧ (∀ U ⊆ F, c U ≤ n) ∧
  (∀ U ⊆ F, U.Nonempty → 0 < c U → c U ∈ M) ∧
  ∀ U V : Finset ℕ, U ⊆ V → V ⊆ F → 0 < c V → 0 < c U

theorem Levels.blocks {x : ℕ → ℕ} (h : Levels M x) (n : ℕ)
    (F : Finset ℕ) (hn : ∀ i ∈ F, n ≤ i+1)
    (c : Finset ℕ → ℕ) (hc : Shape M n F c) :
    (c ∅ ∈ M ↔ evalBlock x F c ∈ M) := by
  induction F using induction_on_max generalizing c with
  | empty => simp [evalBlock]
  | insert i F hF ih =>
    obtain ⟨hc,hb,hm,hd⟩ := hc
    have sub : F ⊆ insert i F := subset_insert _ _
    have hn' : ∀ j ∈ F, n ≤ j+1 := fun j hj => hn _ (sub hj)
    have hi := hn i (mem_insert_self _ _)
    have h0 : i ∉ F := fun hif => (lt_irrefl i) (hF _ hif)
    have old : Shape M n F c :=
      ⟨hc,fun U hu => hb U (hu.trans sub),
       fun U hu => hm U (hu.trans sub),fun U V huv hv => hd U V huv (hv.trans sub)⟩
    let d (U : Finset ℕ) := c (insert i U)
    rw [eval_insert h0, ih hn' c old]
    by_cases hp : 0 < d ∅
    · have ext {U : Finset ℕ} (hu : U ⊆ F) : insert i U ⊆ insert i F :=
        insert_subset_insert i hu
      have fresh : Shape M n F d :=
        ⟨hp, fun U hu => hb _ (ext hu),
         fun U hu _ => hm _ (ext hu) (insert_nonempty _ _),
         fun U V huv hv => hd _ _ (insert_subset_insert i huv) (ext hv)⟩
      have mem : evalBlock x F d ∈ M :=
        (ih hn' d fresh).mp (hm _ (ext (empty_subset F)) (insert_nonempty _ _) hp)
      obtain ⟨ha,ha'⟩ := eval_bounds hF x hc old.2.1
      obtain ⟨hb0,hb'⟩ := eval_bounds hF x hp fresh.2.1
      exact h i _ ha (ha'.trans (Nat.mul_le_mul_right _ hi)) _
        (mem_samples.mpr ⟨hb0,hb'.trans (Nat.mul_le_mul_right _ hi),mem⟩)
    · have hz : evalBlock x F d = 0 := by
        apply sum_eq_zero
        intro U hu
        have hv : insert i U ⊆ insert i F := insert_subset_insert i (mem_powerset.mp hu)
        have neg : ¬ 0 < d U := fun he =>
          hp (hd _ _ (insert_subset_insert i (empty_subset U)) hv he)
        rw [Nat.eq_zero_of_not_pos neg,zero_mul]
      change _ ↔ evalBlock x F c + evalBlock x F d * x i ∈ M
      rw [hz,zero_mul,add_zero]

def PolynomialReturns (M : Submonoid ℕ) : Prop :=
  ∀ f : ℕ → ℕ, ∃ x : ℕ → ℕ, StrictMono x ∧
    (∀ i, f i < x i ∧ (f i + 1) ∣ x i) ∧
    ∀ n : ℕ, ∀ F : Finset ℕ, (∀ i ∈ F, n ≤ i+1) →
      ∀ c, Shape M n F c → (c ∅ ∈ M ↔ evalBlock x F c ∈ M)

theorem Grids.polynomialReturns (h : Grids M) : PolynomialReturns M := by
  intro f
  obtain ⟨x,hx,hs,hl⟩ := h.levels f
  exact ⟨x,hx,hs,hl.blocks⟩

theorem PolynomialReturns.returns (h : PolynomialReturns M) : Returns (M : Set ℕ) := by
  intro n
  obtain ⟨x,_,hx,hr⟩ := h (fun _ => 0)
  refine ⟨x n,(hx n).1,?_⟩
  intro a ha han
  let c (U : Finset ℕ) : ℕ := if U = ∅ then a else 1
  have s : Shape M n {n} c := by
    refine ⟨by simpa [c],?_,?_,?_⟩
    · intro U _
      unfold c
      split <;> omega
    · intro U _ hu _
      simp [c,hu.ne_empty]
    · intro U V _ _ _
      unfold c
      split <;> omega
  have e := hr n {n} (by simp) c s
  change a ∈ M ↔ a+x n ∈ M
  change c ∅ ∈ M ↔ evalBlock x (insert n (∅ : Finset ℕ)) c ∈ M at e
  rw [eval_insert (notMem_empty n)] at e
  simpa [evalBlock,c] using e

theorem singleTest_iff_polynomialReturns (hm : Extract M) :
    SingleTest M ↔ PolynomialReturns M :=
  ⟨fun h => (h.grids hm).polynomialReturns,
   fun h => h.returns.forward.singleTest hm⟩

end PositiveTranslation

/-!
A uniform logarithmic gap.

Approximate membership of the values 1+a*z suffices even on
arbitrarily sparse scales. Missing mass that tends to zero in
relative harmonic weight forces exact translation of every word.
-/
namespace PositiveTranslation

open Finset

variable {M : Submonoid ℕ}

noncomputable def mass (S : Finset ℕ) : ℝ := ∑ a ∈ S, (a:ℝ)⁻¹

theorem mass_ge_one {S : Finset ℕ} (h : 1 ∈ S) : 1 ≤ mass S := by
  have he := single_le_sum (f := fun a : ℕ => (a:ℝ)⁻¹) (s := S)
    (fun _ _ => by positivity) h
  simpa [mass] using he

theorem mass_tail (D X : ℕ) (hX : 0 < X) (M : Submonoid ℕ) :
    mass {a ∈ samples M X | ¬ D*a ≤ X} ≤ D := by
  let T := (samples M X).filter fun a => ¬ D*a ≤ X
  have sub : T ⊆ Icc 1 X :=
    fun a ha => (mem_samples.mp (mem_filter.mp ha).1).imp_right (fun h => h.1) |>
      mem_Icc.mpr
  have hsize : T.card ≤ X := by simpa using card_le_card sub
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hX : (0:ℝ) < X)
  unfold mass
  rw [mul_sum]
  calc
    _ ≤ ∑ _a ∈ T, (D:ℝ) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hm,hd⟩ := mem_filter.mp ha
      have hp := (mem_samples.mp hm).1
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      exact_mod_cast (lt_of_not_ge hd).le
    _ = (T.card:ℝ)*D := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity)

theorem mass_window {D X : ℕ} (hD : 0 < D) (hd : D ≤ X) (M : Submonoid ℕ) :
    mass (samples M X) ≤ ((D:ℝ)+1) * mass {a ∈ samples M X | D*a ≤ X} := by
  let S := samples M X
  have h1 : 1 ∈ S := mem_samples.mpr ⟨by decide,hD.trans_le hd,M.one_mem⟩
  have hm := mass_ge_one (mem_filter.mpr ⟨h1,by simpa using hd⟩ :
    1 ∈ S.filter (fun a => D*a ≤ X))
  have ht := mass_tail D X (hD.trans_le hd) M
  have he : mass {a ∈ S | D*a ≤ X} + mass {a ∈ S | ¬ D*a ≤ X} = mass S := by
    exact sum_filter_add_sum_filter_not S _ _
  rw [← show mass S = mass (samples M X) from rfl, ← he]
  linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) D)]

theorem charge_one (R B : Finset ℕ) {a : ℕ} (ha : 0 < a) :
    (∑ r ∈ R, if a*r ∈ B then (r:ℝ)⁻¹ else 0) ≤ a * mass B := by
  let T := R.filter (fun r => a*r ∈ B)
  have hi : Set.InjOn (fun r => a*r) (T : Set ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ha h
  have sub : T.image (fun r => a*r) ⊆ B := by
    intro b hb
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp hr).2
  calc
    _ = ∑ r ∈ T, (r:ℝ)⁻¹ := (sum_filter (fun r => a*r ∈ B) (fun r => (r:ℝ)⁻¹)).symm
    _ = a * mass (T.image (fun r => a*r)) := by
      rw [mass,sum_image hi,mul_sum]
      refine sum_congr rfl (fun r _ => ?_)
      have ha' : (a:ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ ha',one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)) (by positivity)

/-- If every candidate dilate meets a forbidden set, that set must pay
a positive portion of the total mass of all candidate multipliers. -/
theorem charge (A R B : Finset ℕ) (ha : ∀ a ∈ A, 0 < a)
    (cover : ∀ r ∈ R, ∃ a ∈ A, a*r ∈ B) :
    mass R ≤ (∑ a ∈ A, (a:ℝ)) * mass B := by
  calc
    _ ≤ ∑ r ∈ R, ∑ a ∈ A, if a*r ∈ B then (r:ℝ)⁻¹ else 0 := by
      apply sum_le_sum
      intro r hr
      obtain ⟨a,h,hb⟩ := cover r hr
      have hw := single_le_sum (s := A) (f := fun b => if b*r ∈ B then (r:ℝ)⁻¹ else 0)
        (fun b _ => by split <;> positivity) h
      simpa only [hb,ite_true] using hw
    _ ≤ _ := by
      rw [sum_comm,sum_mul]
      exact sum_le_sum fun a h => charge_one R B (ha a h)

noncomputable def misses (M : Submonoid ℕ) (X z : ℕ) :=
  by classical exact (samples M X).filter fun a => 1 + a*z ∉ M

theorem mem_misses {a X z : ℕ} :
    a ∈ misses M X z ↔ a ∈ samples M X ∧ 1 + a*z ∉ M := by
  classical
  exact mem_filter

/-- Relative logarithmic errors can be arbitrarily small along an
unbounded sequence of finite windows. The shift is unrestricted. -/
def Approx (M : Submonoid ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X z : ℕ, N ≤ X ∧ 0 < z ∧
    mass (misses M X z) < ε * mass (samples M X)

noncomputable def lossFactor (M : Submonoid ℕ) (D : ℕ) :=
  ((D:ℝ)+1) * ∑ a ∈ samples M D, (a:ℝ)

/-- A single hole at size D for every dilation entails a uniform
positive proportional gap at all larger sizes. -/
theorem persistent_gap {D : ℕ} (hD : 0 < D)
    (holes : ∀ w : ℕ, 0 < w → ∃ a ∈ samples M D, 1 + a*w ∉ M)
    {X z : ℕ} (hX : D ≤ X) (hz : 0 < z) :
    mass (samples M X) ≤ lossFactor M D * mass (misses M X z) := by
  let R := (samples M X).filter (fun r => D*r ≤ X)
  have cover : ∀ r ∈ R, ∃ a ∈ samples M D, a*r ∈ misses M X z := by
    intro r hr
    obtain ⟨h,hle⟩ := mem_filter.mp hr
    obtain ⟨hp,_,hm⟩ := mem_samples.mp h
    obtain ⟨a,ha,hole⟩ := holes (r*z) (Nat.mul_pos hp hz)
    obtain ⟨ha0,had,ham⟩ := mem_samples.mp ha
    refine ⟨a,ha,mem_misses.mpr ⟨mem_samples.mpr ⟨Nat.mul_pos ha0 hp,
      (Nat.mul_le_mul_right _ had).trans hle,M.mul_mem ham hm⟩,?_⟩⟩
    rwa [mul_assoc]
  refine (mass_window hD hX M).trans ?_
  rw [lossFactor,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (charge _ _ _ (fun a ha => (mem_samples.mp ha).1) cover) (by positivity)

theorem Approx.all_hits (h : Approx M) {D : ℕ} (hD : 0 < D) :
    ∃ w : ℕ, 0 < w ∧ ∀ a ∈ samples M D, 1 + a*w ∈ M := by
  by_contra! holes
  have hc : 0 < lossFactor M D + 1 := by unfold lossFactor; positivity
  obtain ⟨X,z,hX,hz,he⟩ := h _ (one_div_pos.mpr hc) D
  have bad := persistent_gap hD holes hX hz
  rw [one_div,inv_mul_eq_div] at he
  have ht := (lt_div_iff₀ hc).mp he
  have hn : 0 ≤ mass (misses M X z) := by unfold mass; positivity
  nlinarith

/-- Clearing finitely many denominators converts a high logarithmic
hit rate into the positive translation property. -/
theorem Approx.forward (h : Approx M) : Forward (M : Set ℕ) := by
  intro n
  obtain ⟨D,hD,H⟩ := denominators M n
  obtain ⟨w,hw,hits⟩ := h.all_hits hD
  refine ⟨D*w,Nat.mul_pos hD hw,?_⟩
  intro a ha han hm
  obtain ⟨b,hb,hbd,hbm,db⟩ := H a (mem_samples.mpr ⟨ha,han,hm⟩)
  have he : a + D*w = a*(1+b*w) := by rw [db]; ring
  rw [he]
  exact M.mul_mem hm (hits _ (mem_samples.mpr ⟨hb,hbd,hbm⟩))

theorem SingleTest.approx (h : SingleTest M) (hm : Extract M) : Approx M := by
  intro ε he N
  let X := N+1
  obtain ⟨z,hz,_,hit⟩ := h.simultaneous hm X
  have miss : misses M X z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact (mem_misses.mp ha).2 (hit a (mem_misses.mp ha).1)
  refine ⟨X,z,by omega,hz,?_⟩
  have h1 : 1 ≤ mass (samples M X) :=
    mass_ge_one (mem_samples.mpr ⟨by decide,by omega,M.one_mem⟩)
  rw [miss,show mass ∅ = 0 from sum_empty]
  exact mul_pos he (by linarith)

theorem approx_iff_polynomialReturns (hm : Extract M) :
    Approx M ↔ PolynomialReturns M :=
  ⟨fun h => (singleTest_iff_polynomialReturns hm).mp (h.forward.singleTest hm),
   fun h => ((singleTest_iff_polynomialReturns hm).mpr h).approx hm⟩

end PositiveTranslation

namespace PositiveTranslation

/-- The obstruction cannot disappear on any subsequence of scales
unless there is a single sequence working for all supported polynomials. -/
theorem criterion : (by
  classical
  exact
    ∀ M : Submonoid ℕ, (∀ a b : ℕ, a.Coprime b → a*b ∈ M → a ∈ M) →
      let S := fun X : ℕ => (Finset.Icc 1 X).filter (fun a => a ∈ M)
      let W := fun T : Finset ℕ => ∑ a ∈ T, (a:ℝ)⁻¹
      (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X z : ℕ, N ≤ X ∧ 0 < z ∧
        W ((S X).filter (fun a => 1+a*z ∉ M)) < ε * W (S X)) ↔
      (∀ f : ℕ → ℕ, ∃ x : ℕ → ℕ, StrictMono x ∧ (∀ i, f i < x i ∧ (f i+1) ∣ x i) ∧
        ∀ n : ℕ, ∀ F : Finset ℕ, (∀ i ∈ F, n ≤ i+1) →
          ∀ c : Finset ℕ → ℕ, 0 < c ∅ → (∀ U ⊆ F, c U ≤ n) →
            (∀ U ⊆ F, U.Nonempty → 0 < c U → c U ∈ M) →
            (∀ U V : Finset ℕ, U ⊆ V → V ⊆ F → 0 < c V → 0 < c U) →
            (c ∅ ∈ M ↔ (∑ U ∈ F.powerset, c U * ∏ i ∈ U, x i) ∈ M))) := by
  classical
  intro M hm
  constructor
  · intro h f
    have hs : Approx M := h
    obtain ⟨x,hx,hp,he⟩ := (approx_iff_polynomialReturns hm).mp hs f
    refine ⟨x,hx,hp,?_⟩
    intro n F hn c hc hb hcm hd
    exact he n F hn c ⟨hc,hb,hcm,hd⟩
  · intro h
    apply (approx_iff_polynomialReturns hm).mpr
    intro f
    obtain ⟨x,hx,hp,he⟩ := h f
    refine ⟨x,hx,hp,?_⟩
    rintro n F hn c ⟨hc,hb,hcm,hd⟩
    exact he n F hn c hc hb hcm hd

end PositiveTranslation

theorem Conjectures.PaperProblems.PolynomialReturns : (by
  classical
  exact
    ∀ M : Submonoid ℕ, (∀ a b : ℕ, a.Coprime b → a*b ∈ M → a ∈ M) →
      let S := fun X : ℕ => (Finset.Icc 1 X).filter (fun a => a ∈ M)
      let W := fun T : Finset ℕ => ∑ a ∈ T, (a:ℝ)⁻¹
      (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X z : ℕ, N ≤ X ∧ 0 < z ∧
        W ((S X).filter (fun a => 1+a*z ∉ M)) < ε * W (S X)) ↔
      (∀ f : ℕ → ℕ, ∃ x : ℕ → ℕ, StrictMono x ∧ (∀ i, f i < x i ∧ (f i+1) ∣ x i) ∧
        ∀ n : ℕ, ∀ F : Finset ℕ, (∀ i ∈ F, n ≤ i+1) →
          ∀ c : Finset ℕ → ℕ, 0 < c ∅ → (∀ U ⊆ F, c U ≤ n) →
            (∀ U ⊆ F, U.Nonempty → 0 < c U → c U ∈ M) →
            (∀ U V : Finset ℕ, U ⊆ V → V ⊆ F → 0 < c V → 0 < c U) →
            (c ∅ ∈ M ↔ (∑ U ∈ F.powerset, c U * ∏ i ∈ U, x i) ∈ M))) :=
  PositiveTranslation.criterion
