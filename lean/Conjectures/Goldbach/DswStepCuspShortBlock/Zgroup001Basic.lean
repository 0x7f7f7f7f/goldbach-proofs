import Conjectures.Goldbach.DswStepCuspDivisorLift
import Conjectures.TwinPrimes.OddpairEulerRemoval
import Conjectures.TwinPrimes.OddspecDivisorBudget

section zBasic

/-! Polynomial windows, monic moduli and residue characters. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical ComplexConjugate
namespace DSWBlock

variable {K : Type} [Field K] [Fintype K]

def M (K : Type) [Field K] [Fintype K] (d : ℕ) : Finset K[X] :=
  (V K d).image (fun x => X ^ d + x)

def mods (Q : K[X]) (d : ℕ) : Finset K[X] :=
  (M K d).filter (fun c => Q ∣ c)

def Kl (ψ : K → ℂ) (c a b : K[X]) : ℂ :=
  ∑ x ∈ V K c.natDegree, ∑ y ∈ V K c.natDegree,
    if c ∣ x*y-1 then E ψ c (a*x+b*y) else 0

def block (ψ : K → ℂ) (Q H : K[X]) (j d : ℕ) (f : K[X] → ℂ) (m : K[X]) : ℂ :=
  ∑ l ∈ V K j, f l * ∑ c ∈ mods Q d, Kl ψ c (H*m) l

def mass (s : Finset K[X]) (f : K[X] → ℂ) : ℝ := ∑ x ∈ s, ‖f x‖ ^ 2

omit [Fintype K] in
lemma mass_nonneg (s : Finset K[X]) (f : K[X] → ℂ) : 0 ≤ mass s f :=
  sum_nonneg fun _ _ => sq_nonneg _

structure Good (ψ : K → ℂ) : Prop where
  add : ∀ x y, ψ (x+y) = ψ x * ψ y
  norm : ∀ x, ‖ψ x‖ = 1
  nontrivial : ∃ x, ψ x ≠ 1

variable {ψ : K → ℂ} {c x y Q H : K[X]} {d i j r : ℕ}

lemma mem_M : c ∈ M K d ↔ c.Monic ∧ c.natDegree = d := by
  constructor
  · rintro hc
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
    have ht := mem_degreeLT.mp (CuspWindow.mem.mp ha)
    have ha' : a.degree < (X ^ d : K[X]).degree := by simpa using ht
    exact ⟨(monic_X_pow d).add_of_left ha',
      (natDegree_add_eq_left_of_degree_lt ha').trans (natDegree_X_pow d)⟩
  · rintro ⟨hc, he⟩
    refine mem_image.mpr ⟨c - X ^ d, CuspWindow.mem.mpr (mem_degreeLT.mpr ?_), by ring⟩
    have hd : c.degree = ↑d := by rw [degree_eq_natDegree hc.ne_zero, he]
    rw [← hd]
    exact degree_sub_lt_left (by rw [hd, degree_X_pow]) hc.ne_zero
      (hc.trans (monic_X_pow d).symm)

lemma mem_mods : c ∈ mods Q d ↔ (c.Monic ∧ c.natDegree = d) ∧ Q ∣ c := by
  rw [mods, mem_filter, mem_M]

lemma card_M (K : Type) [Field K] [Fintype K] (d : ℕ) :
    (M K d).card = Fintype.card K ^ d := by
  rw [M, card_image_of_injective _ (add_right_injective _), CuspWindow.count]

lemma mods_eq (hQ : Q.Monic) (hr : Q.natDegree = r) (hd : r ≤ d) :
    mods Q d = (M K (d-r)).image (Q * ·) := by
  ext c
  rw [mem_mods, mem_image]
  constructor
  · rintro ⟨⟨hc, he⟩, b, rfl⟩
    have hb := Monic.of_mul_monic_left hQ hc
    rw [natDegree_mul hQ.ne_zero hb.ne_zero, hr] at he
    exact ⟨b, mem_M.mpr ⟨hb, by omega⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨hm, hn⟩ := mem_M.mp hb
    exact ⟨⟨hQ.mul hm, by rw [natDegree_mul hQ.ne_zero hm.ne_zero, hr, hn]; omega⟩,
      dvd_mul_right Q b⟩

lemma card_mods (hQ : Q.Monic) (hr : Q.natDegree = r) (hd : r ≤ d) :
    (mods Q d).card = Fintype.card K ^ (d-r) := by
  rw [mods_eq hQ hr hd, card_image_of_injective _ (mul_right_injective₀ hQ.ne_zero), card_M]

lemma V_subset (h : i ≤ j) : V K i ⊆ V K j := by
  intro a ha
  exact mem_iff.mpr ((mem_iff.mp ha).imp_right (fun ht => ht.trans_le h))

lemma mod_mem (hc : c ≠ 0) (a : K[X]) : a % c ∈ V K c.natDegree := by
  rw [CuspWindow.mem, mem_degreeLT, ← degree_eq_natDegree hc]
  exact degree_mod_lt a hc

lemma dvd_sub_iff (hc : c ≠ 0) (hx : x ∈ V K c.natDegree) (hy : y ∈ V K c.natDegree) :
    c ∣ x-y ↔ x = y := by
  rw [← EuclideanDomain.mod_eq_zero, Polynomial.sub_mod, CuspFiber.lower hc hx,
    CuspFiber.lower hc hy, sub_eq_zero]

lemma mul_mod_inj (hQ : Q ≠ 0) (hH : IsCoprime Q H) (hc : Q ∣ c) (hi : i ≤ Q.natDegree) :
    Set.InjOn (fun m : K[X] => H*m % c) ↑(V K i) := by
  intro x hx y hy he
  change H*x % c = H*y % c at he
  apply (dvd_sub_iff hQ (V_subset hi hx) (V_subset hi hy)).mp
  apply hH.dvd_of_dvd_mul_left
  apply dvd_trans hc
  rw [← EuclideanDomain.mod_eq_zero, mul_sub, Polynomial.sub_mod, he, sub_self]

omit [Fintype K] in
lemma Good.E_add (hψ : Good ψ) (c a b : K[X]) : E ψ c (a+b) = E ψ c a * E ψ c b := by
  simp only [E, Polynomial.add_mod, coeff_add, hψ.add]

omit [Fintype K] in
lemma Good.E_norm (hψ : Good ψ) (c a : K[X]) : ‖E ψ c a‖ = 1 :=
  hψ.norm _

omit [Fintype K] in
lemma Good.E_sub (hψ : Good ψ) (c a b : K[X]) : E ψ c (a-b) = E ψ c a * conj (E ψ c b) := by
  have h : E ψ c b * conj (E ψ c b) = 1 := by rw [Complex.mul_conj', hψ.E_norm]; simp
  calc
    _ = E ψ c (a-b) * (E ψ c b * conj (E ψ c b)) := by rw [h, mul_one]
    _ = _ := by rw [← mul_assoc, ← hψ.E_add, sub_add_cancel]

end DSWBlock

end

end zBasic

section zDivisors

/-! Monic representatives for gcd, lcm and the divisor budget. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K]
variable {a b c m Q H : K[X]}

def common (a b : K[X]) := normalize (EuclideanDomain.gcd a b)
def joint (a b : K[X]) := normalize (EuclideanDomain.lcm a b)

lemma common_dvd_left (a b : K[X]) : common a b ∣ a :=
  normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left a b)

lemma common_dvd_right (a b : K[X]) : common a b ∣ b :=
  normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right a b)

lemma dvd_common (h₁ : c ∣ a) (h₂ : c ∣ b) : c ∣ common a b :=
  dvd_normalize_iff.mpr (EuclideanDomain.dvd_gcd h₁ h₂)

lemma common_monic (a : K[X]) (hb : b ≠ 0) : (common a b).Monic :=
  monic_normalize fun h => hb (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_right a b))

lemma common_one_iff : common a b = 1 ↔ IsCoprime a b := by
  rw [common, normalize_eq_one, EuclideanDomain.gcd_isUnit_iff]

lemma joint_monic (ha : a ≠ 0) (hb : b ≠ 0) : (joint a b).Monic :=
  monic_normalize (mt EuclideanDomain.lcm_eq_zero_iff.mp (not_or.mpr ⟨ha,hb⟩))

lemma joint_dvd : joint a b ∣ c ↔ a ∣ c ∧ b ∣ c := by
  rw [joint, normalize_dvd_iff, EuclideanDomain.lcm_dvd_iff]

lemma joint_degree (ha : a ≠ 0) (hb : b ≠ 0) :
    (common a b).natDegree + (joint a b).natDegree = a.natDegree + b.natDegree := by
  have hg : EuclideanDomain.gcd a b ≠ 0 :=
    fun h => hb (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_right a b))
  have hl : EuclideanDomain.lcm a b ≠ 0 :=
    mt EuclideanDomain.lcm_eq_zero_iff.mp (not_or.mpr ⟨ha,hb⟩)
  rw [common, joint, natDegree_normalize, natDegree_normalize, ← natDegree_mul hg hl,
    EuclideanDomain.gcd_mul_lcm, natDegree_mul ha hb]

lemma common_level_dvd (h : IsCoprime Q H) (ha : a ∣ H*m) :
    common a Q ∣ common m Q := by
  have hQ := common_dvd_right a Q
  apply dvd_common _ hQ
  have hcop : IsCoprime (common a Q) H := by
    obtain ⟨x, y, he⟩ := h
    obtain ⟨z, hz⟩ := hQ
    exact ⟨x*z,y,by rw [hz] at he; linear_combination he⟩
  exact hcop.dvd_of_dvd_mul_left ((common_dvd_left a Q).trans ha)

variable [Fintype K]

lemma divs_mem (ha : a ≠ 0) : b ∈ divs a ↔ b.Monic ∧ b ∣ a := by
  rw [divs, mem_biUnion]
  constructor
  · rintro ⟨k, _, hb⟩
    obtain ⟨hx, hd⟩ := mem_filter.mp hb
    obtain ⟨x, _, rfl⟩ := mem_image.mp hx
    exact ⟨(OddEulerRemoval.spec x).1, hd⟩
  · rintro ⟨hm, hd⟩
    exact ⟨b.natDegree, mem_range.mpr (Nat.lt_succ_of_le (natDegree_le_of_dvd hd ha)),
      mem_filter.mpr ⟨mem_image.mpr ⟨_, mem_univ _, OddEulerRemoval.recover hm rfl⟩, hd⟩⟩

lemma budget (hodd : Odd (Fintype.card K)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ a : K[X], a ≠ 0 →
      ((divs a).card : ℝ) ≤ A * (Fintype.card K : ℝ)^(δ * (a.natDegree : ℝ)) :=
  Conjectures.TwinPrimes.OddspecDivisorBudget K hodd δ hδ

lemma coprime_sieve (hc : c.Monic) (x : K[X]) :
    (∑ b ∈ (divs c).filter (fun b => b ∣ x), (UniqueFactorizationMonoid.moebius b : ℂ)) =
    if IsCoprime x c then 1 else 0 := by
  have hm := common_monic x hc.ne_zero
  have hset : (divs c).filter (fun b => b ∣ x) = divs (common x c) := by
    ext b
    rw [mem_filter, divs_mem hc.ne_zero, divs_mem hm.ne_zero]
    exact ⟨fun ⟨⟨hb,hbc⟩,hbx⟩ => ⟨hb, dvd_common hbx hbc⟩,
      fun ⟨hb,hb'⟩ => ⟨⟨hb, hb'.trans (common_dvd_right _ _)⟩,
        hb'.trans (common_dvd_left _ _)⟩⟩
  rw [hset, ← Int.cast_sum, OddEulerRemoval.sum_moebius_divs hm]
  by_cases h : IsCoprime x c <;> simp [common_one_iff, h]

omit [Fintype K] in
lemma moebius_norm (b : K[X]) : ‖(UniqueFactorizationMonoid.moebius b : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree b
  · simp [h.moebius_eq, norm_pow]
  · simp [UniqueFactorizationMonoid.moebius_of_not_squarefree h]

end DSWBlock

end

end zDivisors

section zFourier

/-! Parseval and the restricted permutation of units by inversion. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical ComplexConjugate
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {c x y z : K[X]}

def ft (ψ : K → ℂ) (c : K[X]) (g : K[X] → ℂ) (t : K[X]) : ℂ :=
  ∑ x ∈ V K c.natDegree, g x * E ψ c (t*x)

def invSum (c : K[X]) (g : K[X] → ℂ) (x : K[X]) : ℂ :=
  ∑ y ∈ V K c.natDegree, if c ∣ x*y-1 then g y else 0

def cut (s : Finset K[X]) (g : K[X] → ℂ) (x : K[X]) : ℂ :=
  if x ∈ s then g x else 0

lemma ft_mod (hc : c ≠ 0) (g : K[X] → ℂ) (t : K[X]) :
    ft ψ c g (t % c) = ft ψ c g t := by
  refine sum_congr rfl fun x _ => ?_
  unfold E
  rw [Polynomial.mul_mod (t % c), CuspFiber.lower hc (mod_mem hc t), ← Polynomial.mul_mod]

lemma pair_orth (hψ : Good ψ) (hc : c ≠ 0) (g : K[X] → ℂ)
    (hx : x ∈ V K c.natDegree) (hy : y ∈ V K c.natDegree) :
    (∑ t ∈ V K c.natDegree, (g x * E ψ c (t*x)) * conj (g y * E ψ c (t*y))) =
      if x = y then (Fintype.card K : ℂ)^c.natDegree * (g x * conj (g x)) else 0 := by
  calc
    _ = (∑ t ∈ V K c.natDegree, E ψ c (t * (x-y))) * (g x * conj (g y)) := by
      rw [sum_mul]
      refine sum_congr rfl fun t _ => ?_
      rw [mul_sub, hψ.E_sub, map_mul]
      ring
    _ = _ := by
      rw [CuspFiber.full ψ hψ.add hψ.norm hψ.nontrivial c _ hc, dvd_sub_iff hc hx hy]
      split_ifs with h
      · rw [h]
      · rw [zero_mul]

lemma mass_cast {α : Type} (s : Finset α) (g : α → ℂ) :
    ((∑ x ∈ s, ‖g x‖^2 : ℝ) : ℂ) = ∑ x ∈ s, g x * conj (g x) := by
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.mul_conj', Complex.ofReal_pow]

lemma norm_expand {α : Type} (s : Finset α) (g : α → ℂ) :
    (∑ x ∈ s, g x) * conj (∑ x ∈ s, g x) =
      ∑ x ∈ s, ∑ y ∈ s, g x * conj (g y) := by
  rw [map_sum, sum_mul]
  exact sum_congr rfl fun x _ => mul_sum _ _ _

lemma parseval (hψ : Good ψ) (hc : c ≠ 0) (g : K[X] → ℂ) :
    mass (V K c.natDegree) (ft ψ c g) =
      (Fintype.card K : ℝ)^c.natDegree * mass (V K c.natDegree) g := by
  apply Complex.ofReal_injective
  unfold mass
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, mass_cast, mass_cast, mul_sum]
  unfold ft
  simp_rw [norm_expand]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  calc
    _ = ∑ y ∈ V K c.natDegree, if x = y then
        (Fintype.card K : ℂ)^c.natDegree * (g x * conj (g x)) else 0 :=
      sum_congr rfl fun _ hy => pair_orth hψ hc g hx hy
    _ = _ := by rw [sum_ite_eq, ite_eq_left hx]

lemma inv_unique (hc : c ≠ 0)
    (hy : y ∈ V K c.natDegree) (hz : z ∈ V K c.natDegree)
    (hy' : c ∣ x*y-1) (hz' : c ∣ x*z-1) : y = z := by
  apply (dvd_sub_iff hc hy hz).mp
  have h := dvd_sub (dvd_mul_of_dvd_left hy' z) (dvd_mul_of_dvd_left hz' y)
  convert h using 1
  ring

lemma inv_fiber (hc : c ≠ 0) (g : K[X] → ℂ) (x : K[X]) :
    ‖invSum c g x‖^2 =
      ∑ y ∈ V K c.natDegree, if c ∣ x*y-1 then ‖g y‖^2 else 0 := by
  unfold invSum
  by_cases h : ∃ y ∈ V K c.natDegree, c ∣ x*y-1
  · obtain ⟨y, hy, hd⟩ := h
    have hu : ∀ z ∈ V K c.natDegree, z ≠ y → ¬c ∣ x*z-1 :=
      fun _ hz hn hh => hn (inv_unique hc hz hy hh hd)
    rw [sum_eq_single_of_mem y hy (fun z hz hn => ite_eq_right (hu z hz hn)),
        sum_eq_single_of_mem y hy (fun z hz hn => ite_eq_right (hu z hz hn)), ite_eq_left hd, ite_eq_left hd]
  · push Not at h
    rw [sum_eq_zero (fun y hy => ite_eq_right (h y hy)), sum_eq_zero (fun y hy => ite_eq_right (h y hy))]
    simp

lemma inv_contraction (hc : c ≠ 0) (g : K[X] → ℂ) :
    mass (V K c.natDegree) (invSum c g) ≤ mass (V K c.natDegree) g := by
  unfold mass
  simp_rw [inv_fiber hc]
  rw [sum_comm]
  refine sum_le_sum fun y hy => ?_
  by_cases h : ∃ x ∈ V K c.natDegree, c ∣ x*y-1
  · obtain ⟨x, hx, hd⟩ := h
    rw [sum_eq_single_of_mem x hx, ite_eq_left hd]
    intro z hz hn
    refine ite_eq_right (fun hd' => hn ?_)
    rw [mul_comm x y] at hd
    rw [mul_comm z y] at hd'
    exact inv_unique hc hz hx hd' hd
  · push Not at h
    rw [sum_eq_zero (fun x hx => ite_eq_right (h x hx))]
    exact sq_nonneg _

omit [Fintype K] in
lemma sum_cut {s t : Finset K[X]} (h : s ⊆ t) (g u : K[X] → ℂ) :
    (∑ x ∈ t, cut s g x * u x) = ∑ x ∈ s, g x * u x := by
  rw [← sum_subset h (f := fun x => cut s g x * u x)
    (fun x _ hx => by simp [cut, hx])]
  exact sum_congr rfl fun x hx => by simp [cut, hx]

omit [Fintype K] in
lemma mass_cut {s t : Finset K[X]} (h : s ⊆ t) (g : K[X] → ℂ) :
    mass t (cut s g) = mass s g := by
  unfold mass
  rw [← sum_subset h (f := fun x => ‖cut s g x‖ ^ 2)
    (fun x _ hx => by simp [cut, hx])]
  exact sum_congr rfl fun x hx => by simp [cut, hx]

end DSWBlock

end

end zFourier

section zRamanujan

/-! The zero column is a polynomial Ramanujan sum. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs mul_divByMonic_eq monic_divByMonic)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {a b c x y : K[X]}

omit [Fintype K] in
lemma coprime_of_inv (h : c ∣ x*y-1) : IsCoprime x c := by
  obtain ⟨k, he⟩ := h
  exact ⟨y, -k, by linear_combination he⟩

lemma inv_exists (hc : c ≠ 0) (h : IsCoprime x c) :
    ∃ y ∈ V K c.natDegree, c ∣ x*y-1 := by
  obtain ⟨u,v,he⟩ := h
  refine ⟨u % c, mod_mem hc _, -v - x*(u/c), ?_⟩
  linear_combination he + x * EuclideanDomain.mod_add_div u c

lemma inv_const (hc : c ≠ 0) (x : K[X]) (w : ℂ) :
    (∑ y ∈ V K c.natDegree, if c ∣ x*y-1 then w else 0) =
      (if IsCoprime x c then 1 else 0) * w := by
  by_cases h : IsCoprime x c
  · obtain ⟨y, hy, he⟩ := inv_exists hc h
    rw [sum_eq_single_of_mem y hy, ite_eq_left he, ite_eq_left h, one_mul]
    exact fun z hz hn => ite_eq_right (fun he' => hn (inv_unique hc hz hy he' he))
  · have hd (y : K[X]) : ¬c ∣ x*y-1 := fun hh => h (coprime_of_inv hh)
    simp [hd, h]

lemma kl_zero_sieve (hc : c.Monic) (ψ : K → ℂ) (a : K[X]) :
    Kl ψ c a 0 =
      ∑ b ∈ divs c, (UniqueFactorizationMonoid.moebius b : ℂ) *
        ∑ x ∈ V K c.natDegree, if b ∣ x then E ψ c (a*x) else 0 := by
  simp only [Kl, zero_mul, add_zero, inv_const hc.ne_zero, mul_sum]
  rw [sum_comm (s := divs c)]
  refine sum_congr rfl fun x _ => ?_
  rw [← coprime_sieve hc x, sum_filter, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : b ∣ x <;> simp [h]

lemma additive_multiples (hψ : Good ψ) (hb : b.Monic) (hc : c ≠ 0) (a : K[X]) :
    (∑ x ∈ V K (b*c).natDegree, if b ∣ x then E ψ (b*c) (a*x) else 0) =
      if c ∣ a then (Fintype.card K : ℂ)^c.natDegree else 0 := by
  rw [CuspFiber.multiples b c hb.ne_zero hc (fun x => E ψ (b*c) (a*x)),
    ← CuspFiber.full ψ hψ.add hψ.norm hψ.nontrivial c _ hc]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm a b x, CuspFiber.mult_char ψ hb hc, mul_comm a x]

lemma complement_divs (hc : c.Monic) (hb : b ∈ divs c) :
    c /ₘ b ∈ divs c ∧ c /ₘ (c /ₘ b) = b := by
  obtain ⟨hm, hd⟩ := (divs_mem hc.ne_zero).mp hb
  have he := mul_divByMonic_eq hm hd
  have ht := monic_divByMonic hc hm hd
  have ht' : c /ₘ b ∣ c := ⟨b, by rw [mul_comm, he]⟩
  refine ⟨(divs_mem hc.ne_zero).mpr ⟨ht, ht'⟩, mul_left_cancel₀ ht.ne_zero ?_⟩
  rw [mul_divByMonic_eq ht ht', mul_comm, he]

lemma ramanujan (hψ : Good ψ) (hc : c.Monic) (a : K[X]) :
    Kl ψ c a 0 = ∑ b ∈ divs c, (UniqueFactorizationMonoid.moebius (c /ₘ b) : ℂ) *
      (if b ∣ a then (Fintype.card K : ℂ)^b.natDegree else 0) := by
  rw [kl_zero_sieve hc]
  symm
  have hmem := fun b hb => (complement_divs hc (b := b) hb).1
  have hinv := fun b hb => (complement_divs hc (b := b) hb).2
  refine sum_nbij' (fun b => c /ₘ b) (fun b => c /ₘ b) hmem hmem hinv hinv ?_
  intro b hb
  obtain ⟨hm, hd⟩ := (divs_mem hc.ne_zero).mp hb
  have h := additive_multiples hψ (monic_divByMonic hc hm hd) hm.ne_zero a
  rw [mul_comm (c /ₘ b), mul_divByMonic_eq hm hd] at h
  rw [h]

lemma ramanujan_bound (hψ : Good ψ) (hc : c.Monic) (ha : a ≠ 0) :
    ‖Kl ψ c a 0‖ ≤
      ∑ b ∈ divs a, if b ∣ c then (Fintype.card K : ℝ)^b.natDegree else 0 := by
  rw [ramanujan hψ hc, ← sum_filter]
  have he : (divs a).filter (fun b => b ∣ c) = (divs c).filter (fun b => b ∣ a) := by
    ext b
    rw [mem_filter, mem_filter, divs_mem ha, divs_mem hc.ne_zero]
    tauto
  rw [he, sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  by_cases hb : b ∣ a
  · rw [ite_eq_left hb, ite_eq_left hb, norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity) (moebius_norm _)
  · simp [hb]

end DSWBlock

end

end zRamanujan

section zPrimitive

/-! Moving the row multiplier into the determinant. The unit condition is on
the second coordinate, even when the multiplier is not invertible modulo c. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K]
variable {ψ : K → ℂ} {c x y H : K[X]}

lemma mod_dvd_sub (x c : K[X]) : c ∣ x % c - x :=
  ⟨-(x/c), by linear_combination EuclideanDomain.mod_add_div x c⟩

lemma E_congr (ψ : K → ℂ) (hd : c ∣ x-y) : E ψ c x = E ψ c y := by
  have he := EuclideanDomain.mod_eq_zero.mpr hd
  rw [Polynomial.sub_mod, sub_eq_zero] at he
  rw [E, E, he]

lemma mul_sub_det (y z : K[X]) (hx : c ∣ x*y-1) : c ∣ z*x % c * y - z := by
  convert dvd_add (dvd_mul_of_dvd_left (mod_dvd_sub (z*x) c) y)
    (dvd_mul_of_dvd_right hx z) using 1
  ring

lemma coprime_det (hc : IsCoprime c H) (hd : c ∣ x*y-H) : IsCoprime y c := by
  obtain ⟨a,b,hab⟩ := hc
  obtain ⟨k,hk⟩ := hd
  exact ⟨b*x, a-b*k, by linear_combination hab + b*hk⟩

variable [Fintype K]

lemma det_unique {z : K[X]} (hc : c ≠ 0) (hy : IsCoprime y c)
    (hx : x ∈ V K c.natDegree) (hz : z ∈ V K c.natDegree)
    (hd : c ∣ x*y-H) (hd' : c ∣ z*y-H) : x = z := by
  apply (dvd_sub_iff hc hx hz).mp
  apply hy.symm.dvd_of_dvd_mul_right
  rw [sub_mul, ← sub_sub_sub_cancel_right (x*y) (z*y) H]
  exact dvd_sub hd hd'

lemma primitive_fiber (hc : c ≠ 0) (ψ : K → ℂ) (H m l y : K[X]) :
    (∑ x ∈ V K c.natDegree, if c ∣ x*y-1 then E ψ c (H*m*x+l*y) else 0) =
    ∑ z ∈ V K c.natDegree, if IsCoprime y c ∧ c ∣ z*y-H then E ψ c (m*z+l*y) else 0 := by
  by_cases hy : IsCoprime y c
  · obtain ⟨x,hx,he⟩ := inv_exists hc hy
    rw [mul_comm y x] at he
    have hd := mul_sub_det y H he
    have hu : ∀ z ∈ V K c.natDegree, z ≠ x → ¬c ∣ z*y-1 :=
      fun _ hz hn hd' => hn (det_unique hc hy hz hx hd' he)
    have hv : ∀ z ∈ V K c.natDegree, z ≠ H*x % c → ¬(IsCoprime y c ∧ c ∣ z*y-H) :=
      fun _ hz hn h => hn (det_unique hc hy hz (mod_mem hc _) h.2 hd)
    rw [sum_eq_single_of_mem x hx (fun _ hz hn => ite_eq_right (hu _ hz hn)),
      sum_eq_single_of_mem _ (mod_mem hc (H*x)) (fun _ hz hn => ite_eq_right (hv _ hz hn)),
      ite_eq_left he, ite_eq_left (And.intro hy hd)]
    symm
    apply E_congr
    convert dvd_mul_of_dvd_right (mod_dvd_sub (H*x) c) m using 1
    ring
  · have h (x : K[X]) : ¬ c ∣ x*y-1 := fun hd => hy (coprime_of_inv (by rwa [mul_comm]))
    simp [h, hy]

lemma kl_primitive (hc : c ≠ 0) (ψ : K → ℂ) (H m l : K[X]) :
    Kl ψ c (H*m) l =
      ∑ x ∈ V K c.natDegree, ∑ y ∈ V K c.natDegree,
        if IsCoprime y c ∧ c ∣ x*y-H then E ψ c (m*x+l*y) else 0 := by
  rw [Kl, sum_comm]
  simp_rw [primitive_fiber hc ψ H m l]
  rw [sum_comm]

end DSWBlock

end

end zPrimitive
