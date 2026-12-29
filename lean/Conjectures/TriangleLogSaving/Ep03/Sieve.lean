import Mathlib

namespace Ep03Aux

open Finset Filter
open scoped Classical

noncomputable section

/-! ### Part 1: General Selberg Lambda-Squared Upper-Bound Sieve -/

def prodP (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

def sieveSet (P : Finset ℕ) (D : ℕ) : Finset ℕ :=
  (Finset.Icc 1 D).filter (fun d => d ∣ prodP P)

def gm (g : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, g p
def hm (g : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, (g p / (1 - g p))
def fm (g : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, ((1 - g p) / g p)

lemma prodP_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : 0 < prodP P := by
  unfold prodP
  exact Finset.prod_pos fun p hp => (hP p hp).pos

lemma prodP_squarefree {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : Squarefree (prodP P) := by
  unfold prodP
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : a.Prime := hP a (mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes ha (hs p hp)).mpr (fun h => has (h ▸ hp))
    exact (Nat.squarefree_mul hcop).mpr ⟨ha.squarefree, ih hs⟩

lemma primeFactors_prodP {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (prodP P).primeFactors = P := by
  unfold prodP
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : a.Prime := hP a (mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hpos : (∏ p ∈ s, p) ≠ 0 := (Finset.prod_pos fun p hp => (hs p hp).pos).ne'
    rw [Finset.prod_insert has, Nat.primeFactors_mul ha.ne_zero hpos, ha.primeFactors, ih hs]
    ext p
    simp

lemma primeFactors_subset_of_dvd_prodP {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {d : ℕ}
    (hd : d ∣ prodP P) : d.primeFactors ⊆ P := by
  rw [← primeFactors_prodP hP]
  exact Nat.primeFactors_mono hd (prodP_pos hP).ne'

lemma squarefree_of_dvd_prodP {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {d : ℕ}
    (hd : d ∣ prodP P) : Squarefree d :=
  (prodP_squarefree hP).squarefree_of_dvd hd

lemma pos_of_dvd_prodP {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {d : ℕ}
    (hd : d ∣ prodP P) : 0 < d :=
  Nat.pos_of_dvd_of_pos hd (prodP_pos hP)

lemma one_mem_sieveSet {P : Finset ℕ} {D : ℕ} (hD : 1 ≤ D) : 1 ∈ sieveSet P D := by
  simp [sieveSet, hD]

lemma prod_primeFactors_eq_self {d : ℕ} (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d :=
  Nat.prod_primeFactors_of_squarefree hd

lemma gm_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {g : ℕ → ℝ}
    (hg0 : ∀ p ∈ P, 0 < g p) {d : ℕ} (hd : d ∣ prodP P) : 0 < gm g d := by
  unfold gm
  exact Finset.prod_pos fun p hp => hg0 p (primeFactors_subset_of_dvd_prodP hP hd hp)

lemma hm_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {g : ℕ → ℝ}
    (hg0 : ∀ p ∈ P, 0 < g p) (hg1 : ∀ p ∈ P, g p < 1) {d : ℕ} (hd : d ∣ prodP P) :
    0 < hm g d := by
  unfold hm
  exact Finset.prod_pos fun p hp => by
    have h1 := hg0 p (primeFactors_subset_of_dvd_prodP hP hd hp)
    have h2 := hg1 p (primeFactors_subset_of_dvd_prodP hP hd hp)
    exact div_pos h1 (sub_pos.mpr h2)

lemma fm_mul_hm {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {g : ℕ → ℝ}
    (hg0 : ∀ p ∈ P, 0 < g p) (hg1 : ∀ p ∈ P, g p < 1) {d : ℕ} (hd : d ∣ prodP P) :
    fm g d * hm g d = 1 := by
  unfold fm hm
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p hp => ?_
  have h1 := (hg0 p (primeFactors_subset_of_dvd_prodP hP hd hp)).ne'
  have h2 := (sub_pos.mpr (hg1 p (primeFactors_subset_of_dvd_prodP hP hd hp))).ne'
  field_simp

lemma mult_of_coprime (f : ℕ → ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : Nat.Coprime a b) :
    (∏ p ∈ (a * b).primeFactors, f p) =
      (∏ p ∈ a.primeFactors, f p) * (∏ p ∈ b.primeFactors, f p) := by
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union]
  exact hc.disjoint_primeFactors

lemma primeFactors_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, mem_union, Nat.lcm_ne_zero ha hb, ne_eq, not_false_eq_true,
    and_true, ha, hb]
  constructor
  · rintro ⟨hp, hdvd⟩
    rcases (hp.dvd_iff_one_le_factorization (Nat.lcm_ne_zero ha hb)).mp hdvd with h
    rw [Nat.factorization_lcm ha hb, Finsupp.sup_apply] at h
    rcases le_max_iff.mp h with h1 | h2
    · exact Or.inl ⟨hp, (hp.dvd_iff_one_le_factorization ha).mpr h1⟩
    · exact Or.inr ⟨hp, (hp.dvd_iff_one_le_factorization hb).mpr h2⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact ⟨hp, h.trans (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, h.trans (Nat.dvd_lcm_right a b)⟩

lemma primeFactors_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  ext p
  have hgcd : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  simp only [Nat.mem_primeFactors, mem_inter, hgcd, ha, hb, ne_eq, not_false_eq_true, and_true]
  exact ⟨fun ⟨hp, h⟩ => ⟨⟨hp, h.trans (Nat.gcd_dvd_left a b)⟩, ⟨hp, h.trans (Nat.gcd_dvd_right a b)⟩⟩,
    fun ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩ => ⟨hp, Nat.dvd_gcd h1 h2⟩⟩

lemma gm_lcm_mul_gcd (g : ℕ → ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    gm g (Nat.lcm a b) * gm g (Nat.gcd a b) = gm g a * gm g b := by
  unfold gm
  rw [primeFactors_lcm ha hb, primeFactors_gcd ha hb]
  exact Finset.prod_union_inter

lemma divisors_eq_image_powerset {d : ℕ} (hd : Squarefree d) :
    d.divisors = d.primeFactors.powerset.image (fun S => ∏ p ∈ S, p) := by
  ext e
  simp only [Nat.mem_divisors, mem_image, mem_powerset]
  constructor
  · rintro ⟨hed, hd0⟩
    refine ⟨e.primeFactors, Nat.primeFactors_mono hed hd0, ?_⟩
    exact prod_primeFactors_eq_self (hd.squarefree_of_dvd hed)
  · rintro ⟨S, hS, rfl⟩
    refine ⟨?_, hd.ne_zero⟩
    have hprod : ∏ p ∈ d.primeFactors, p = d := prod_primeFactors_eq_self hd
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hS

lemma prod_injOn_powerset {d : ℕ} (_hd : Squarefree d) :
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (d.primeFactors.powerset : Set (Finset ℕ)) := by
  intro S hS T hT heq
  dsimp only at heq
  have hS' : S ⊆ d.primeFactors := mem_powerset.mp (Finset.mem_coe.mp hS)
  have hT' : T ⊆ d.primeFactors := mem_powerset.mp (Finset.mem_coe.mp hT)
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS' hp)
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hT' hp)
  have h1 := primeFactors_prodP hSp
  have h2 := primeFactors_prodP hTp
  unfold prodP at h1 h2
  rw [← h1, ← h2, heq]

lemma sum_divisors_prod {d : ℕ} (hd : Squarefree d) (f : ℕ → ℝ) :
    ∑ e ∈ d.divisors, (∏ p ∈ e.primeFactors, f p) = ∏ p ∈ d.primeFactors, (1 + f p) := by
  rw [divisors_eq_image_powerset hd, Finset.sum_image (prod_injOn_powerset hd)]
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hS hp)
  have hpf := primeFactors_prodP hSp
  unfold prodP at hpf
  rw [hpf]

lemma inv_gm_eq_sum_fm {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {g : ℕ → ℝ}
    (hg0 : ∀ p ∈ P, 0 < g p) {d : ℕ} (hd : d ∣ prodP P) :
    (gm g d)⁻¹ = ∑ e ∈ d.divisors, fm g e := by
  unfold fm gm
  rw [sum_divisors_prod (squarefree_of_dvd_prodP hP hd), ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h1 := (hg0 p (primeFactors_subset_of_dvd_prodP hP hd hp)).ne'
  field_simp
  ring

lemma sum_hm_divisors {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {g : ℕ → ℝ}
    (hg0 : ∀ p ∈ P, 0 < g p) (hg1 : ∀ p ∈ P, g p < 1) {d : ℕ} (hd : d ∣ prodP P) :
    ∑ k ∈ d.divisors, hm g k = hm g d / gm g d := by
  unfold hm gm
  rw [sum_divisors_prod (squarefree_of_dvd_prodP hP hd), ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h1 := (hg0 p (primeFactors_subset_of_dvd_prodP hP hd hp)).ne'
  have h2 := (sub_pos.mpr (hg1 p (primeFactors_subset_of_dvd_prodP hP hd hp))).ne'
  field_simp
  ring

lemma sum_moebius_divisors_eq (q : ℕ) (hq0 : q ≠ 0) :
    ∑ k ∈ q.divisors, (ArithmeticFunction.moebius k : ℝ) = if q = 1 then 1 else 0 := by
  have hZ : ∑ k ∈ q.divisors, (ArithmeticFunction.moebius k : ℤ) = if q = 1 then 1 else 0 := by
    have h2 := congrArg (fun f => f q) ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at h2
    have hbij : ∑ k ∈ q.divisors, (ArithmeticFunction.moebius k : ℤ) =
        ∑ x ∈ q.divisorsAntidiagonal,
          ArithmeticFunction.moebius x.1 * ((if x.2 = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun k _ => (k, q / k)) ?_ ?_ ?_ ?_
      · intro k hk
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk), hq0⟩
      · intro a _ b _ h; exact (Prod.mk.inj h).1
      · rintro ⟨a, b⟩ hab
        obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
        have ha0 : a ≠ 0 := left_ne_zero_of_mul (hmul.symm ▸ hq0)
        refine ⟨a, Nat.mem_divisors.mpr ⟨⟨b, hmul.symm⟩, hq0⟩, Prod.ext rfl ?_⟩
        rw [← hmul, Nat.mul_div_cancel_left b (Nat.pos_of_ne_zero ha0)]
      · intro k hk
        have hpos : 0 < q / k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0)
          (Nat.dvd_of_mem_divisors hk)) (Nat.pos_of_mem_divisors hk)
        simp [hpos.ne']
    rw [hbij]
    exact h2
  exact_mod_cast hZ

lemma sum_moebius_between {m e : ℕ} (hm : Squarefree m) (hem : e ∣ m) :
    ∑ d ∈ m.divisors.filter (e ∣ ·), (ArithmeticFunction.moebius d : ℝ) =
      if m = e then (ArithmeticFunction.moebius e : ℝ) else 0 := by
  obtain ⟨q, rfl⟩ := hem
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hm.ne_zero
  have he0 : e ≠ 0 := left_ne_zero_of_mul hm.ne_zero
  have hcop : Nat.Coprime e q := (Nat.squarefree_mul_iff.mp hm).1
  have hfilt : (e * q).divisors.filter (e ∣ ·) = q.divisors.image (e * ·) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨hdvd, _⟩, k, rfl⟩
      exact ⟨k, ⟨(mul_dvd_mul_iff_left he0).mp hdvd, hq0⟩, rfl⟩
    · rintro ⟨k, ⟨hk, _⟩, rfl⟩
      exact ⟨⟨mul_dvd_mul_left e hk, hm.ne_zero⟩, ⟨k, rfl⟩⟩
  rw [hfilt, Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ he0 h)]
  have hmul : ∀ k ∈ q.divisors, (ArithmeticFunction.moebius (e * k) : ℝ) =
      (ArithmeticFunction.moebius e : ℝ) * (ArithmeticFunction.moebius k : ℝ) := by
    intro k hk
    have hck : Nat.Coprime e k := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hk)
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hck
  rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, sum_moebius_divisors_eq q hq0]
  by_cases hq1 : q = 1
  · subst hq1; simp
  · have hne : e * q ≠ e := fun h => hq1 (mul_left_cancel₀ he0 (by simpa using h))
    simp [hq1, hne]

lemma moebius_abs_le_one (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    simp [abs_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

theorem selberg_upper_bound {ι : Type*} (A : Finset ι) (P : Finset ℕ) (D : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hD : 1 ≤ D)
    (g : ℕ → ℝ) (hg0 : ∀ p ∈ P, 0 < g p) (hg1 : ∀ p ∈ P, g p < 1)
    (hitP : ι → ℕ → Prop) (X B : ℝ) (_hX : 0 ≤ X) (hB : 0 ≤ B)
    (hrem : ∀ d : ℕ, d ∣ prodP P → d ≤ D * D →
      |((A.filter (fun x => ∀ p ∈ d.primeFactors, hitP x p)).card : ℝ) - X * gm g d| ≤ B) :
    ((A.filter (fun x => ∀ p ∈ P, ¬ hitP x p)).card : ℝ) ≤
      X / (∑ e ∈ sieveSet P D, hm g e) + (D : ℝ) ^ 2 * B := by
  let S := sieveSet P D
  let G : ℝ := ∑ e ∈ S, hm g e
  have h1S : 1 ∈ S := one_mem_sieveSet hD
  have hGpos : 0 < G := by
    have hhm1 : hm g 1 = 1 := by simp [hm]
    have hle : hm g 1 ≤ G := Finset.single_le_sum
      (fun e he => (hm_pos hP hg0 hg1 (mem_filter.mp he).2).le) h1S
    linarith
  let lam : ℕ → ℝ := fun d =>
    (ArithmeticFunction.moebius d : ℝ) / (gm g d * G) *
      ∑ e ∈ S.filter (d ∣ ·), hm g e
  have hlam1 : lam 1 = 1 := by
    have hfilt : S.filter (1 ∣ ·) = S := by ext e; simp
    have hgm1 : gm g 1 = 1 := by simp [gm]
    simp only [lam, ArithmeticFunction.moebius_apply_one, Int.cast_one, hgm1, one_mul, hfilt]
    change 1 / G * G = 1
    field_simp [hGpos.ne']
  have hlam_abs : ∀ d ∈ S, |lam d| ≤ 1 := by
    intro d hd
    have hdP : d ∣ prodP P := (mem_filter.mp hd).2
    have hgmd : 0 < gm g d := gm_pos hP hg0 hdP
    have hsum_nonneg : 0 ≤ ∑ e ∈ S.filter (d ∣ ·), hm g e :=
      Finset.sum_nonneg fun e he => (hm_pos hP hg0 hg1 (mem_filter.mp (mem_filter.mp he).1).2).le
    have hGge : (hm g d / gm g d) * (∑ e ∈ S.filter (d ∣ ·), hm g e / hm g d) ≤ G := by
      rw [← sum_hm_divisors hP hg0 hg1 hdP, Finset.sum_mul_sum, ← Finset.sum_product']
      let Dom := d.divisors ×ˢ S.filter (d ∣ ·)
      let φ : ℕ × ℕ → ℕ := fun p => p.1 * (p.2 / d)
      have hmaps : ∀ p ∈ Dom, φ p ∈ S := by
        rintro ⟨k, e⟩ hp
        obtain ⟨hk, he⟩ := mem_product.mp hp
        obtain ⟨heS, hde⟩ := mem_filter.mp he
        obtain ⟨heI, heP⟩ := mem_filter.mp heS
        have hkd : k ∣ d := Nat.dvd_of_mem_divisors hk
        have hd0 : 0 < d := pos_of_dvd_prodP hP hdP
        have hkpos : 1 ≤ k := Nat.pos_of_mem_divisors hk
        have hqpos : 1 ≤ e / d := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp heI).1 hde) hd0
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hkpos hqpos, ?_⟩, ?_⟩
        · calc k * (e / d) ≤ d * (e / d) := Nat.mul_le_mul_right _ (Nat.le_of_dvd hd0 hkd)
            _ = e := Nat.mul_div_cancel' hde
            _ ≤ D := (mem_Icc.mp heI).2
        · have hdiv : k * (e / d) ∣ d * (e / d) := Nat.mul_dvd_mul_right hkd _
          rw [Nat.mul_div_cancel' hde] at hdiv
          exact hdiv.trans heP
      have hinj : Set.InjOn φ (Dom : Set (ℕ × ℕ)) := by
        rintro ⟨k₁, e₁⟩ hp₁ ⟨k₂, e₂⟩ hp₂ hfeq
        dsimp only [φ] at hfeq
        obtain ⟨hk₁, he₁⟩ := mem_product.mp (Finset.mem_coe.mp hp₁)
        obtain ⟨hk₂, he₂⟩ := mem_product.mp (Finset.mem_coe.mp hp₂)
        obtain ⟨he₁S, hde₁⟩ := mem_filter.mp he₁
        obtain ⟨he₂S, hde₂⟩ := mem_filter.mp he₂
        have hsq₁ : Squarefree e₁ := squarefree_of_dvd_prodP hP (mem_filter.mp he₁S).2
        have hsq₂ : Squarefree e₂ := squarefree_of_dvd_prodP hP (mem_filter.mp he₂S).2
        have hcop₁ : Nat.Coprime d (e₁ / d) := by
          have : Squarefree (d * (e₁ / d)) := by rwa [Nat.mul_div_cancel' hde₁]
          exact (Nat.squarefree_mul_iff.mp this).1
        have hcop₂ : Nat.Coprime d (e₂ / d) := by
          have : Squarefree (d * (e₂ / d)) := by rwa [Nat.mul_div_cancel' hde₂]
          exact (Nat.squarefree_mul_iff.mp this).1
        have hkd₁ : k₁ ∣ d := Nat.dvd_of_mem_divisors hk₁
        have hkd₂ : k₂ ∣ d := Nat.dvd_of_mem_divisors hk₂
        have hg1' : Nat.gcd (k₁ * (e₁ / d)) d = k₁ :=
          Nat.dvd_antisymm
            ((hcop₁.coprime_dvd_left (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _))
            (Nat.dvd_gcd (dvd_mul_right k₁ _) hkd₁)
        have hg2' : Nat.gcd (k₂ * (e₂ / d)) d = k₂ :=
          Nat.dvd_antisymm
            ((hcop₂.coprime_dvd_left (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _))
            (Nat.dvd_gcd (dvd_mul_right k₂ _) hkd₂)
        have hk_eq : k₁ = k₂ := by rw [← hg1', ← hg2', hfeq]
        subst hk_eq
        have hk0 : k₁ ≠ 0 := (Nat.pos_of_mem_divisors hk₁).ne'
        have hq_eq : e₁ / d = e₂ / d := mul_left_cancel₀ hk0 hfeq
        dsimp only at hde₁ hde₂
        have he_eq : e₁ = e₂ := by
          rw [← Nat.mul_div_cancel' hde₁, ← Nat.mul_div_cancel' hde₂, hq_eq]
        exact Prod.ext rfl he_eq
      have hterm : ∀ p ∈ Dom, hm g p.1 * (hm g p.2 / hm g d) = hm g (φ p) := by
        rintro ⟨k, e⟩ hp
        obtain ⟨hk, he⟩ := mem_product.mp hp
        obtain ⟨heS, hde⟩ := mem_filter.mp he
        dsimp only [φ] at *
        have hd0 : d ≠ 0 := (pos_of_dvd_prodP hP hdP).ne'
        have he0 : e ≠ 0 := (pos_of_dvd_prodP hP (mem_filter.mp heS).2).ne'
        have hq0 : e / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hde)
          (Nat.pos_of_ne_zero hd0)).ne'
        have hk0 : k ≠ 0 := (Nat.pos_of_mem_divisors hk).ne'
        have hsqe : Squarefree (d * (e / d)) := by
          rw [Nat.mul_div_cancel' hde]; exact squarefree_of_dvd_prodP hP (mem_filter.mp heS).2
        have hcop_de : Nat.Coprime d (e / d) := (Nat.squarefree_mul_iff.mp hsqe).1
        have hcop_kq : Nat.Coprime k (e / d) :=
          hcop_de.coprime_dvd_left (Nat.dvd_of_mem_divisors hk)
        have hme : hm g e = hm g d * hm g (e / d) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hde]
          exact mult_of_coprime _ hd0 hq0 hcop_de
        have hmkq : hm g (k * (e / d)) = hm g k * hm g (e / d) :=
          mult_of_coprime _ hk0 hq0 hcop_kq
        have hhmd0 : hm g d ≠ 0 := (hm_pos hP hg0 hg1 hdP).ne'
        rw [hme, hmkq]
        field_simp [hhmd0]
      calc ∑ p ∈ Dom, hm g p.1 * (hm g p.2 / hm g d)
          = ∑ p ∈ Dom, hm g (φ p) := Finset.sum_congr rfl hterm
        _ = ∑ y ∈ Dom.image φ, hm g y := (Finset.sum_image hinj).symm
        _ ≤ ∑ y ∈ S, hm g y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              (fun y hy _ => (hm_pos hP hg0 hg1 (mem_filter.mp hy).2).le)
    have hhmd0 : hm g d ≠ 0 := (hm_pos hP hg0 hg1 hdP).ne'
    have hsimp : (hm g d / gm g d) * (∑ e ∈ S.filter (d ∣ ·), hm g e / hm g d) =
        (∑ e ∈ S.filter (d ∣ ·), hm g e) / gm g d := by
      rw [← Finset.sum_div]
      field_simp [hhmd0, hgmd.ne']
    rw [hsimp] at hGge
    have hle1 : (∑ e ∈ S.filter (d ∣ ·), hm g e) / (gm g d * G) ≤ 1 := by
      rw [div_le_one (mul_pos hgmd hGpos)]
      exact (div_le_iff₀ hgmd).mp hGge |>.trans_eq (mul_comm G (gm g d))
    calc |lam d| = |(ArithmeticFunction.moebius d : ℝ)| *
          |((∑ e ∈ S.filter (d ∣ ·), hm g e) / (gm g d * G))| := by
            unfold lam
            rw [show (ArithmeticFunction.moebius d : ℝ) / (gm g d * G) *
                (∑ e ∈ S.filter (d ∣ ·), hm g e) =
                (ArithmeticFunction.moebius d : ℝ) *
                ((∑ e ∈ S.filter (d ∣ ·), hm g e) / (gm g d * G)) by ring, abs_mul]
      _ ≤ 1 * ((∑ e ∈ S.filter (d ∣ ·), hm g e) / (gm g d * G)) := by
            rw [abs_of_nonneg (div_nonneg hsum_nonneg (mul_pos hgmd hGpos).le)]
            exact mul_le_mul_of_nonneg_right (moebius_abs_le_one d)
              (div_nonneg hsum_nonneg (mul_pos hgmd hGpos).le)
      _ ≤ 1 := by linarith
  have hdiag : ∀ e ∈ S,
      ∑ d ∈ S.filter (e ∣ ·), lam d * gm g d =
        (ArithmeticFunction.moebius e : ℝ) * hm g e / G := by
    intro e he
    have h1 : ∀ d ∈ S.filter (e ∣ ·),
        lam d * gm g d = (ArithmeticFunction.moebius d : ℝ) / G *
          ∑ m ∈ S.filter (d ∣ ·), hm g m := by
      intro d hd
      have hdP : d ∣ prodP P := (mem_filter.mp (mem_filter.mp hd).1).2
      have hgmd : gm g d ≠ 0 := (gm_pos hP hg0 hdP).ne'
      unfold lam
      field_simp [hgmd, hGpos.ne']
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.mul_sum]
    have hswap :
        ∑ d ∈ S.filter (e ∣ ·), ∑ m ∈ S.filter (d ∣ ·),
            (ArithmeticFunction.moebius d : ℝ) / G * hm g m =
        ∑ m ∈ S.filter (e ∣ ·),
            (hm g m / G) * ∑ d ∈ m.divisors.filter (e ∣ ·), (ArithmeticFunction.moebius d : ℝ) := by
      have hL : ∑ d ∈ S.filter (e ∣ ·), ∑ m ∈ S.filter (d ∣ ·),
          (ArithmeticFunction.moebius d : ℝ) / G * hm g m =
          ∑ d ∈ S, ∑ m ∈ S, if e ∣ d ∧ d ∣ m then
            (ArithmeticFunction.moebius d : ℝ) / G * hm g m else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hed : e ∣ d
        · rw [ite_eq_left hed, Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => by simp [hed]
        · rw [ite_eq_right hed]
          symm
          exact Finset.sum_eq_zero fun m _ => by simp [hed]
      rw [hL, Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hmS => ?_
      by_cases hem : e ∣ m
      · rw [ite_eq_left hem, Finset.mul_sum]
        have hmpos : 0 < m := pos_of_dvd_prodP hP (mem_filter.mp hmS).2
        have hsub : m.divisors.filter (e ∣ ·) = S.filter (fun d => e ∣ d ∧ d ∣ m) := by
          ext d
          simp only [mem_filter, Nat.mem_divisors, S, sieveSet, mem_Icc]
          constructor
          · rintro ⟨⟨hdm, _⟩, hed⟩
            have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm hmpos
            have hdle : d ≤ D := (Nat.le_of_dvd hmpos hdm).trans (mem_Icc.mp (mem_filter.mp hmS).1).2
            exact ⟨⟨⟨hdpos, hdle⟩, hdm.trans (mem_filter.mp hmS).2⟩, hed, hdm⟩
          · rintro ⟨_, hed, hdm⟩
            exact ⟨⟨hdm, hmpos.ne'⟩, hed⟩
        rw [hsub, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
      · rw [ite_eq_right hem]
        refine Finset.sum_eq_zero fun d _ => ?_
        have : ¬ (e ∣ d ∧ d ∣ m) := fun h => hem (h.1.trans h.2)
        simp [this]
    rw [hswap]
    have hcoll : ∀ m ∈ S.filter (e ∣ ·),
        (hm g m / G) * (∑ d ∈ m.divisors.filter (e ∣ ·), (ArithmeticFunction.moebius d : ℝ)) =
        if m = e then (ArithmeticFunction.moebius e : ℝ) * hm g e / G else 0 := by
      intro m hmS
      have hmP : m ∣ prodP P := (mem_filter.mp (mem_filter.mp hmS).1).2
      have hem : e ∣ m := (mem_filter.mp hmS).2
      rw [sum_moebius_between (squarefree_of_dvd_prodP hP hmP) hem]
      split_ifs with hme
      · subst hme; ring
      · ring
    rw [Finset.sum_congr rfl hcoll, Finset.sum_ite_eq']
    have hemem : e ∈ S.filter (e ∣ ·) := mem_filter.mpr ⟨he, dvd_refl e⟩
    simp [hemem]
  let hit : ι → ℕ → Prop := fun x d => ∀ p ∈ d.primeFactors, hitP x p
  have hhit_lcm : ∀ x d₁ d₂, d₁ ∈ S → d₂ ∈ S → (hit x (Nat.lcm d₁ d₂) ↔ hit x d₁ ∧ hit x d₂) := by
    intro x d₁ d₂ hd₁ hd₂
    have h1 : d₁ ≠ 0 := (pos_of_dvd_prodP hP (mem_filter.mp hd₁).2).ne'
    have h2 : d₂ ≠ 0 := (pos_of_dvd_prodP hP (mem_filter.mp hd₂).2).ne'
    simp only [hit, primeFactors_lcm h1 h2, mem_union]
    exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
      fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩
  have hsift_le : ((A.filter (fun x => ∀ p ∈ P, ¬ hitP x p)).card : ℝ) ≤
      ∑ x ∈ A, (∑ d ∈ S, if hit x d then lam d else 0) ^ 2 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : ∀ p ∈ P, ¬ hitP x p
    · rw [ite_eq_left hx, Nat.cast_one]
      have honly : ∑ d ∈ S, (if hit x d then lam d else 0) = lam 1 := by
        rw [Finset.sum_eq_single 1]
        · have hhit1 : hit x 1 := by intro p hp; simp at hp
          simp [hhit1]
        · intro d hd hd1
          have hnot : ¬ hit x d := by
            intro hh
            have hdpos : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
            obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
            have hpmem : p ∈ d.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hp, hpd, (by omega : d ≠ 0)⟩
            exact hx p (primeFactors_subset_of_dvd_prodP hP (mem_filter.mp hd).2 hpmem) (hh p hpmem)
          simp [hnot]
        · intro h1; exact (h1 h1S).elim
      rw [honly, hlam1]
      norm_num
    · rw [ite_eq_right hx, Nat.cast_zero]
      exact sq_nonneg _
  have hexpand :
      ∑ x ∈ A, (∑ d ∈ S, if hit x d then lam d else 0) ^ 2 =
      ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        ((A.filter (fun x => hit x (Nat.lcm d₁ d₂))).card : ℝ) := by
    have h1 : ∀ x ∈ A, (∑ d ∈ S, if hit x d then lam d else 0) ^ 2 =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, if hit x (Nat.lcm d₁ d₂) then lam d₁ * lam d₂ else 0 := by
      intro x _
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
      have hiff := hhit_lcm x d₁ d₂ hd₁ hd₂
      by_cases h1' : hit x d₁ <;> by_cases h2' : hit x d₂
      · simp [h1', h2', hiff.mpr ⟨h1', h2'⟩]
      · simp [h1', h2', show ¬ hit x (Nat.lcm d₁ d₂) from fun h => h2' (hiff.mp h).2]
      · simp [h1', h2', show ¬ hit x (Nat.lcm d₁ d₂) from fun h => h1' (hiff.mp h).1]
      · simp [h1', h2', show ¬ hit x (Nat.lcm d₁ d₂) from fun h => h1' (hiff.mp h).1]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain :
      ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * (X * gm g (Nat.lcm d₁ d₂)) = X / G := by
    have hstep1 : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
        lam d₁ * lam d₂ * (X * gm g (Nat.lcm d₁ d₂)) =
        X * ((lam d₁ * gm g d₁) * (lam d₂ * gm g d₂) *
          ∑ e ∈ (Nat.gcd d₁ d₂).divisors, fm g e) := by
      intro d₁ hd₁ d₂ hd₂
      have hd₁P : d₁ ∣ prodP P := (mem_filter.mp hd₁).2
      have hd₂P : d₂ ∣ prodP P := (mem_filter.mp hd₂).2
      have h10 : d₁ ≠ 0 := (pos_of_dvd_prodP hP hd₁P).ne'
      have h20 : d₂ ≠ 0 := (pos_of_dvd_prodP hP hd₂P).ne'
      have hgP : Nat.gcd d₁ d₂ ∣ prodP P := (Nat.gcd_dvd_left d₁ d₂).trans hd₁P
      rw [← inv_gm_eq_sum_fm hP hg0 hgP]
      have hlg := gm_lcm_mul_gcd g h10 h20
      have hgg0 : gm g (Nat.gcd d₁ d₂) ≠ 0 := (gm_pos hP hg0 hgP).ne'
      have hlcm : gm g (Nat.lcm d₁ d₂) = gm g d₁ * gm g d₂ * (gm g (Nat.gcd d₁ d₂))⁻¹ := by
        rw [← hlg]; field_simp [hgg0]
      rw [hlcm]
      ring
    calc ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * (X * gm g (Nat.lcm d₁ d₂))
        = ∑ d₁ ∈ S, ∑ d₂ ∈ S, X * ((lam d₁ * gm g d₁) * (lam d₂ * gm g d₂) *
            ∑ e ∈ (Nat.gcd d₁ d₂).divisors, fm g e) :=
          Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hstep1 d₁ hd₁ d₂ hd₂
      _ = X * ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ e ∈ S,
            if e ∣ d₁ ∧ e ∣ d₂ then fm g e * (lam d₁ * gm g d₁) * (lam d₂ * gm g d₂) else 0 := by
          simp_rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
          rw [Finset.mul_sum]
          have hd₁P : d₁ ∣ prodP P := (mem_filter.mp hd₁).2
          have h1pos : 0 < d₁ := pos_of_dvd_prodP hP hd₁P
          have hsub : (Nat.gcd d₁ d₂).divisors = S.filter (fun e => e ∣ d₁ ∧ e ∣ d₂) := by
            ext e
            have hgpos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ h1pos
            simp only [Nat.mem_divisors, mem_filter, S, sieveSet, mem_Icc, Nat.dvd_gcd_iff]
            constructor
            · rintro ⟨⟨he1, he2⟩, _⟩
              have hepos : 1 ≤ e := Nat.pos_of_dvd_of_pos he1 h1pos
              have hele : e ≤ D := (Nat.le_of_dvd h1pos he1).trans (mem_Icc.mp (mem_filter.mp hd₁).1).2
              exact ⟨⟨⟨hepos, hele⟩, he1.trans hd₁P⟩, he1, he2⟩
            · rintro ⟨_, he1, he2⟩
              exact ⟨⟨he1, he2⟩, hgpos.ne'⟩
          rw [hsub, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      _ = X * ∑ e ∈ S, fm g e * (∑ d ∈ S.filter (e ∣ ·), lam d * gm g d) ^ 2 := by
          congr 1
          have hswap1 :
              ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ e ∈ S,
                (if e ∣ d₁ ∧ e ∣ d₂ then fm g e * (lam d₁ * gm g d₁) * (lam d₂ * gm g d₂) else 0) =
              ∑ e ∈ S, ∑ d₁ ∈ S, ∑ d₂ ∈ S,
                (if e ∣ d₁ ∧ e ∣ d₂ then fm g e * (lam d₁ * gm g d₁) * (lam d₂ * gm g d₂) else 0) := by
            trans ∑ d₁ ∈ S, ∑ e ∈ S, ∑ d₂ ∈ S,
              (if e ∣ d₁ ∧ e ∣ d₂ then fm g e * (lam d₁ * gm g d₁) * (lam d₂ * gm g d₂) else 0)
            · exact Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
            · exact Finset.sum_comm
          rw [hswap1]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          by_cases h1 : e ∣ d₁
          · rw [ite_eq_left h1, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₂ _ => ?_
            by_cases h2 : e ∣ d₂
            · simp [h1, h2]; ring
            · simp [h1, h2]
          · rw [ite_eq_right h1]
            exact Finset.sum_eq_zero fun d₂ _ => by simp [h1]
      _ = X * ∑ e ∈ S, hm g e / G ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun e he => ?_
          rw [hdiag e he]
          have heP : e ∣ prodP P := (mem_filter.mp he).2
          have hmob2 : (ArithmeticFunction.moebius e : ℝ) ^ 2 = 1 := by
            rw [ArithmeticFunction.moebius_apply_of_squarefree (squarefree_of_dvd_prodP hP heP)]
            push_cast
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
          have hfmhm := fm_mul_hm hP hg0 hg1 heP
          calc fm g e * ((ArithmeticFunction.moebius e : ℝ) * hm g e / G) ^ 2
              = (fm g e * hm g e) * (ArithmeticFunction.moebius e : ℝ) ^ 2 * (hm g e / G ^ 2) := by ring
            _ = hm g e / G ^ 2 := by rw [hfmhm, hmob2, one_mul, one_mul]
      _ = X / G := by
          rw [← Finset.sum_div]
          change X * (G / G ^ 2) = X / G
          field_simp [hGpos.ne']
  have hScard : (S.card : ℝ) ≤ D := by
    have hsub : S ⊆ Finset.Icc 1 D := Finset.filter_subset _ _
    have hc : S.card ≤ D := (Finset.card_le_card hsub).trans (by simp)
    exact_mod_cast hc
  have hrem_sum :
      ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        (((A.filter (fun x => hit x (Nat.lcm d₁ d₂))).card : ℝ) - X * gm g (Nat.lcm d₁ d₂)) ≤
      (D : ℝ) ^ 2 * B := by
    calc ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
            (((A.filter (fun x => hit x (Nat.lcm d₁ d₂))).card : ℝ) - X * gm g (Nat.lcm d₁ d₂))
        ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ S, B := by
          refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
          have hd₁P : d₁ ∣ prodP P := (mem_filter.mp hd₁).2
          have hd₂P : d₂ ∣ prodP P := (mem_filter.mp hd₂).2
          have hlcmP : Nat.lcm d₁ d₂ ∣ prodP P := Nat.lcm_dvd hd₁P hd₂P
          have hlcmLe : Nat.lcm d₁ d₂ ≤ D * D := by
            have h1 : d₁ ≤ D := (mem_Icc.mp (mem_filter.mp hd₁).1).2
            have h2 : d₂ ≤ D := (mem_Icc.mp (mem_filter.mp hd₂).1).2
            calc Nat.lcm d₁ d₂ ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos (pos_of_dvd_prodP hP hd₁P)
                  (pos_of_dvd_prodP hP hd₂P)) (Nat.lcm_dvd_mul d₁ d₂)
              _ ≤ D * D := Nat.mul_le_mul h1 h2
          have hr := hrem (Nat.lcm d₁ d₂) hlcmP hlcmLe
          calc lam d₁ * lam d₂ *
                (((A.filter (fun x => hit x (Nat.lcm d₁ d₂))).card : ℝ) -
                  X * gm g (Nat.lcm d₁ d₂))
              ≤ |lam d₁ * lam d₂ *
                (((A.filter (fun x => hit x (Nat.lcm d₁ d₂))).card : ℝ) -
                  X * gm g (Nat.lcm d₁ d₂))| := le_abs_self _
            _ = |lam d₁| * |lam d₂| *
                |((A.filter (fun x => hit x (Nat.lcm d₁ d₂))).card : ℝ) -
                  X * gm g (Nat.lcm d₁ d₂)| := by rw [abs_mul, abs_mul]
            _ ≤ 1 * 1 * B := by
                have h1 := hlam_abs d₁ hd₁
                have h2 := hlam_abs d₂ hd₂
                have h12 : |lam d₁| * |lam d₂| ≤ 1 * 1 :=
                  mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
                exact mul_le_mul h12 hr (abs_nonneg _) (by positivity)
            _ = B := by ring
      _ = (S.card : ℝ) ^ 2 * B := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (D : ℝ) ^ 2 * B :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hScard 2) hB
  have hsplit :
      ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        ((A.filter (fun x => hit x (Nat.lcm d₁ d₂))).card : ℝ) =
      (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * (X * gm g (Nat.lcm d₁ d₂))) +
      (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        (((A.filter (fun x => hit x (Nat.lcm d₁ d₂))).card : ℝ) - X * gm g (Nat.lcm d₁ d₂))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₂ _ => by ring
  linarith [hsift_le, hexpand, hsplit, hmain, hrem_sum]

/-! ### Part 2: Harmonic Sum & Lower Bounds on G1 and G2 -/

lemma harmonic_lower (K : ℕ) :
    Real.log ((K : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : (K + 1) ∉ Finset.Icc 1 K := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hpos1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
    have hstep : Real.log (((K : ℝ) + 2) / ((K : ℝ) + 1)) ≤ 1 / ((K : ℝ) + 1) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have h2 : ((K : ℝ) + 2) / ((K : ℝ) + 1) - 1 = 1 / ((K : ℝ) + 1) := by
        field_simp [hpos1.ne']; ring
      linarith
    rw [Real.log_div hpos2.ne' hpos1.ne'] at hstep
    have hcast : ((K + 1 : ℕ) : ℝ) + 1 = (K : ℝ) + 2 := by push_cast; ring
    have hcast1 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rw [hcast, hcast1]
    linarith

lemma harmonic_upper (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k ≤ 1 + Real.log (K : ℝ) := by
  induction K with
  | zero => omega
  | succ K ih =>
    cases K with
    | zero => simp
    | succ K' =>
      have hIcc : Finset.Icc 1 (K' + 2) = insert (K' + 2) (Finset.Icc 1 (K' + 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : (K' + 2) ∉ Finset.Icc 1 (K' + 1) := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hih := ih (by omega)
      have hpos1 : (0 : ℝ) < (K' : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < (K' : ℝ) + 2 := by positivity
      have hstep : 1 / ((K' : ℝ) + 2) ≤ Real.log ((K' : ℝ) + 2) - Real.log ((K' : ℝ) + 1) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at h1
        have h2 : ((K' : ℝ) + 1) / ((K' : ℝ) + 2) - 1 = -(1 / ((K' : ℝ) + 2)) := by
          field_simp [hpos2.ne']; ring
        linarith
      have hc1 : ((K' + 1 : ℕ) : ℝ) = (K' : ℝ) + 1 := by push_cast; ring
      have hc2 : ((K' + 2 : ℕ) : ℝ) = (K' : ℝ) + 2 := by push_cast; ring
      rw [hc1] at hih
      rw [hc2]
      linarith

lemma geom_sum_le_inv (p : ℕ) (hp : 2 ≤ p) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (1 / (p : ℝ)) ^ j ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hr : (1 / (p : ℝ)) ≠ 1 := by
    intro h
    have : (p : ℝ) = 1 := by field_simp at h; linarith
    linarith
  rw [geom_sum_eq hr]
  have hden : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith : (0 : ℝ) < p)]; exact hp1
  have heq : ((1 / (p : ℝ)) ^ (M + 1) - 1) / (1 / (p : ℝ) - 1) =
      (1 - (1 / (p : ℝ)) ^ (M + 1)) / (1 - 1 / (p : ℝ)) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [heq]
  have htop : 1 - (1 / (p : ℝ)) ^ (M + 1) ≤ 1 := by
    have : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ (M + 1) := by positivity
    linarith
  calc (1 - (1 / (p : ℝ)) ^ (M + 1)) / (1 - 1 / (p : ℝ))
      ≤ 1 / (1 - 1 / (p : ℝ)) := div_le_div_of_nonneg_right htop hden.le
    _ = (p : ℝ) / ((p : ℝ) - 1) := by
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp

lemma geom_sum_pos_le (p : ℕ) (hp : 2 ≤ p) (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, (1 / (p : ℝ)) ^ j ≤ 1 / ((p : ℝ) - 1) := by
  have hshift : ∑ j ∈ Finset.Icc 1 M, (1 / (p : ℝ)) ^ j =
      (1 / (p : ℝ)) * ∑ j ∈ Finset.range M, (1 / (p : ℝ)) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
    · intro a ha b hb h; simp only [mem_Icc] at ha hb; omega
    · intro j hj
      refine ⟨j + 1, mem_Icc.mpr ⟨by omega, by simp only [mem_range] at hj; omega⟩, by omega⟩
    · intro j hj
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
  rw [hshift]
  have hle : ∑ j ∈ Finset.range M, (1 / (p : ℝ)) ^ j ≤
      ∑ j ∈ Finset.range (M + 1), (1 / (p : ℝ)) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ M))
      (fun _ _ _ => by positivity)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    linarith
  calc (1 / (p : ℝ)) * ∑ j ∈ Finset.range M, (1 / (p : ℝ)) ^ j
      ≤ (1 / (p : ℝ)) * ((p : ℝ) / ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (hle.trans (geom_sum_le_inv p hp M)) (by positivity)
    _ = 1 / ((p : ℝ) - 1) := by field_simp [hp0.ne', hpm1.ne']

lemma split_prime_power {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ∃ j m, j ≤ k ∧ 1 ≤ m ∧ m ≤ k ∧ ¬ p ∣ m ∧ k = p ^ j * m := by
  let j := k.factorization p
  let m := k / p ^ j
  have hdvd : p ^ j ∣ k := Nat.ordProj_dvd k p
  have hmul : p ^ j * m = k := Nat.mul_div_cancel' hdvd
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    omega
  have hmpos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hjle : j ≤ k := by
    have h2 : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp.two_le j
    have h3 : j < 2 ^ j := Nat.lt_two_pow_self
    have h4 : p ^ j ≤ k := Nat.le_of_dvd (by omega) hdvd
    omega
  have hmle : m ≤ k := Nat.div_le_self k _
  have hndvd : ¬ p ∣ m := by
    intro hpm
    have h1 : p ^ (j + 1) ∣ k := by
      rw [← hmul, pow_succ]
      exact Nat.mul_dvd_mul_left (p ^ j) hpm
    have h2 := (hp.pow_dvd_iff_le_factorization (by omega : k ≠ 0)).mp h1
    omega
  exact ⟨j, m, hjle, hmpos, hmle, hndvd, hmul.symm⟩

lemma sum_inv_support_subset (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (M : ℕ) :
    ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ S), (1 : ℝ) / k ≤
      ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    have hsub : (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ ∅) ⊆ {1} := by
      intro k hk
      obtain ⟨hI, hpf⟩ := mem_filter.mp hk
      have hk1 : 1 ≤ k := (mem_Icc.mp hI).1
      have hkeq : k = 1 := by
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have : p ∈ (∅ : Finset ℕ) := hpf (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
        exact absurd this (Finset.notMem_empty p)
      simp [hkeq]
    calc ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ ∅), (1 : ℝ) / k
        ≤ ∑ k ∈ ({1} : Finset ℕ), (1 : ℝ) / k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1) := by simp
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    let A := (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ insert p s)
    let B := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ s)
    have hsub : A ⊆ (Finset.range (M + 1) ×ˢ B).image (fun z => p ^ z.1 * z.2) := by
      intro k hk
      obtain ⟨hI, hpf⟩ := mem_filter.mp hk
      obtain ⟨j, m, hj, hm1, hmle, hndvd, hkm⟩ := split_prime_power hp (mem_Icc.mp hI).1
      refine mem_image.mpr ⟨(j, m), mem_product.mpr ⟨
        mem_range.mpr (Nat.lt_succ_of_le (hj.trans (mem_Icc.mp hI).2)),
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hmle.trans (mem_Icc.mp hI).2⟩, ?_⟩⟩, hkm.symm⟩
      intro q hq
      have hqm : q ∣ k := (Nat.dvd_of_mem_primeFactors hq).trans ⟨p ^ j, by rw [mul_comm, hkm]⟩
      have hqk : q ∈ k.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hqm, by omega⟩
      rcases mem_insert.mp (hpf hqk) with rfl | hqs
      · exact (hndvd (Nat.dvd_of_mem_primeFactors hq)).elim
      · exact hqs
    have hterm : ∀ z ∈ Finset.range (M + 1) ×ˢ B,
        (1 : ℝ) / ((p ^ z.1 * z.2 : ℕ) : ℝ) = (1 / (p : ℝ)) ^ z.1 * ((1 : ℝ) / z.2) := by
      rintro ⟨j, m⟩ _
      push_cast; rw [one_div_pow]; ring
    calc ∑ k ∈ A, (1 : ℝ) / k
        ≤ ∑ k ∈ (Finset.range (M + 1) ×ˢ B).image (fun z => p ^ z.1 * z.2), (1 : ℝ) / k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ z ∈ Finset.range (M + 1) ×ˢ B, (1 : ℝ) / ((p ^ z.1 * z.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = (∑ j ∈ Finset.range (M + 1), (1 / (p : ℝ)) ^ j) * (∑ m ∈ B, (1 : ℝ) / m) := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * (∏ q ∈ s, (q : ℝ) / ((q : ℝ) - 1)) := by
          refine mul_le_mul (geom_sum_le_inv p hp.two_le M) (ih hs)
            (Finset.sum_nonneg fun _ _ => by positivity) ?_
          have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
          exact div_nonneg (by positivity) (by linarith)

lemma sum_inv_primeFactors_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (M : ℕ) :
    ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k.primeFactors = S), (1 : ℝ) / k ≤
      ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    have hsub : (Finset.Icc 1 M).filter (fun k => k.primeFactors = ∅) ⊆ {1} := by
      intro k hk
      obtain ⟨hI, hpf⟩ := mem_filter.mp hk
      have hk1 : 1 ≤ k := (mem_Icc.mp hI).1
      have hkeq : k = 1 := by
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have : p ∈ (∅ : Finset ℕ) := hpf ▸ Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
        exact absurd this (Finset.notMem_empty p)
      simp [hkeq]
    calc ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k.primeFactors = ∅), (1 : ℝ) / k
        ≤ ∑ k ∈ ({1} : Finset ℕ), (1 : ℝ) / k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 : ℝ) / ((p : ℝ) - 1) := by simp
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    let A := (Finset.Icc 1 M).filter (fun k => k.primeFactors = insert p s)
    let B := (Finset.Icc 1 M).filter (fun m => m.primeFactors = s)
    have hsub : A ⊆ (Finset.Icc 1 M ×ˢ B).image (fun z => p ^ z.1 * z.2) := by
      intro k hk
      obtain ⟨hI, hpf⟩ := mem_filter.mp hk
      obtain ⟨j, m, hj, hm1, hmle, hndvd, hkm⟩ := split_prime_power hp (mem_Icc.mp hI).1
      have hjpos : 1 ≤ j := by
        by_contra h
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, one_mul] at hkm
        have hpm : p ∈ m.primeFactors := by rw [← hkm, hpf]; exact mem_insert_self p s
        exact hndvd (Nat.dvd_of_mem_primeFactors hpm)
      have hmpf : m.primeFactors = s := by
        have hpj0 : p ^ j ≠ 0 := pow_ne_zero j hp.ne_zero
        have hm0 : m ≠ 0 := by omega
        have hpf_km : k.primeFactors = (p ^ j).primeFactors ∪ m.primeFactors := by
          rw [hkm]; exact Nat.primeFactors_mul hpj0 hm0
        rw [Nat.primeFactors_pow p (by omega : j ≠ 0), hp.primeFactors] at hpf_km
        ext q
        constructor
        · intro hqm
          have hqk : q ∈ insert p s := hpf ▸ hpf_km ▸ mem_union_right _ hqm
          rcases mem_insert.mp hqk with rfl | hqs
          · exact (hndvd (Nat.dvd_of_mem_primeFactors hqm)).elim
          · exact hqs
        · intro hqs
          have hqk : q ∈ {p} ∪ m.primeFactors := hpf_km ▸ hpf.symm ▸ mem_insert_of_mem hqs
          rcases mem_union.mp hqk with hqp | hqm
          · exact (hps ((mem_singleton.mp hqp) ▸ hqs)).elim
          · exact hqm
      exact mem_image.mpr ⟨(j, m), mem_product.mpr ⟨mem_Icc.mpr ⟨hjpos, hj.trans (mem_Icc.mp hI).2⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hmle.trans (mem_Icc.mp hI).2⟩, hmpf⟩⟩, hkm.symm⟩
    have hterm : ∀ z ∈ Finset.Icc 1 M ×ˢ B,
        (1 : ℝ) / ((p ^ z.1 * z.2 : ℕ) : ℝ) = (1 / (p : ℝ)) ^ z.1 * ((1 : ℝ) / z.2) := by
      rintro ⟨j, m⟩ _
      push_cast; rw [one_div_pow]; ring
    calc ∑ k ∈ A, (1 : ℝ) / k
        ≤ ∑ k ∈ (Finset.Icc 1 M ×ˢ B).image (fun z => p ^ z.1 * z.2), (1 : ℝ) / k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ z ∈ Finset.Icc 1 M ×ˢ B, (1 : ℝ) / ((p ^ z.1 * z.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = (∑ j ∈ Finset.Icc 1 M, (1 / (p : ℝ)) ^ j) * (∑ m ∈ B, (1 : ℝ) / m) := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]
      _ ≤ (1 / ((p : ℝ) - 1)) * (∏ q ∈ s, (1 : ℝ) / ((q : ℝ) - 1)) := by
          refine mul_le_mul (geom_sum_pos_le p hp.two_le M) (ih hs)
            (Finset.sum_nonneg fun _ _ => by positivity) ?_
          have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
          exact div_nonneg zero_le_one (by linarith)

lemma pair_geom_bound (p : ℕ) (hp : 3 ≤ p) (M : ℕ) :
    ∑ z ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun z => 1 ≤ z.1 + z.2),
        (1 / (p : ℝ)) ^ z.1 * (1 / (p : ℝ)) ^ z.2 ≤
      (2 : ℝ) / ((p : ℝ) - 2) := by
  have hp2 : 2 ≤ p := by omega
  have h1 := geom_sum_le_inv p hp2 M
  have hsplit :
      (∑ z ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun z => 1 ≤ z.1 + z.2),
        (1 / (p : ℝ)) ^ z.1 * (1 / (p : ℝ)) ^ z.2) + 1 =
      (∑ j ∈ Finset.range (M + 1), (1 / (p : ℝ)) ^ j) ^ 2 := by
    have hcomp :
        (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun z => ¬ 1 ≤ z.1 + z.2) =
        {(0, 0)} := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_range, mem_singleton, Prod.mk.injEq]
      omega
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1) ×ˢ Finset.range (M + 1))
      (fun z : ℕ × ℕ => 1 ≤ z.1 + z.2) (fun z => (1 / (p : ℝ)) ^ z.1 * (1 / (p : ℝ)) ^ z.2)
    rw [hcomp, Finset.sum_singleton] at hsum
    simp only [pow_zero, mul_one] at hsum
    rw [hsum, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, sq]
  have hsq : (∑ j ∈ Finset.range (M + 1), (1 / (p : ℝ)) ^ j) ^ 2 ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h1 2
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have halg : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 ≤ (2 : ℝ) / ((p : ℝ) - 2) := by
    have h1' : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h2' : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    rw [div_pow, sub_le_iff_le_add, div_le_iff₀ (sq_pos_of_pos h1')]
    have hmul : ((2 : ℝ) / ((p : ℝ) - 2) + 1) * ((p : ℝ) - 1) ^ 2 =
        ((p : ℝ) * ((p : ℝ) - 1) ^ 2) / ((p : ℝ) - 2) := by
      field_simp [h2'.ne']; ring
    rw [hmul, le_div_iff₀ h2']
    nlinarith
  linarith

lemma sum_inv_pair_primeFactors_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (M : ℕ) :
    ∑ z ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun z => (z.1 * z.2).primeFactors = S),
        (1 : ℝ) / ((z.1 : ℝ) * z.2) ≤
      ∏ p ∈ S, (2 : ℝ) / ((p : ℝ) - 2) := by
  induction S using Finset.induction_on with
  | empty =>
    have hsub : (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun z => (z.1 * z.2).primeFactors = ∅) ⊆
        {(1, 1)} := by
      rintro ⟨a, b⟩ hz
      obtain ⟨hI, hpf⟩ := mem_filter.mp hz
      obtain ⟨ha, hb⟩ := mem_product.mp hI
      dsimp only at *
      have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
      have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
      have hab : a * b = 1 := by
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have : p ∈ (∅ : Finset ℕ) :=
          hpf ▸ Nat.mem_primeFactors.mpr ⟨hp, hpd, Nat.mul_ne_zero (by omega) (by omega)⟩
        exact absurd this (Finset.notMem_empty p)
      have hae : a = 1 := Nat.eq_one_of_mul_eq_one_right hab
      have hbe : b = 1 := Nat.eq_one_of_mul_eq_one_left hab
      simp [hae, hbe]
    calc ∑ z ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun z => (z.1 * z.2).primeFactors = ∅),
            (1 : ℝ) / ((z.1 : ℝ) * z.2)
        ≤ ∑ z ∈ ({(1, 1)} : Finset (ℕ × ℕ)), (1 : ℝ) / ((z.1 : ℝ) * z.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (2 : ℝ) / ((p : ℝ) - 2) := by simp
  | @insert p s hps ih =>
    have hp : p.Prime := (hS p (mem_insert_self p s)).1
    have hp3 : 3 ≤ p := (hS p (mem_insert_self p s)).2
    have hs : ∀ q ∈ s, q.Prime ∧ 3 ≤ q := fun q hq => hS q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    let A := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun z => (z.1 * z.2).primeFactors = insert p s)
    let J := (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun j => 1 ≤ j.1 + j.2)
    let B := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun z => (z.1 * z.2).primeFactors = s)
    let φ : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun x => (p ^ x.1.1 * x.2.1, p ^ x.1.2 * x.2.2)
    have hsub : A ⊆ (J ×ˢ B).image φ := by
      rintro ⟨a, b⟩ hz
      obtain ⟨hI, hpf⟩ := mem_filter.mp hz
      obtain ⟨haI, hbI⟩ := mem_product.mp hI
      dsimp only at *
      obtain ⟨j₁, m₁, hj₁, hm₁1, hm₁le, hnd₁, ham₁⟩ := split_prime_power hp (mem_Icc.mp haI).1
      obtain ⟨j₂, m₂, hj₂, hm₂1, hm₂le, hnd₂, hbm₂⟩ := split_prime_power hp (mem_Icc.mp hbI).1
      have hnd_prod : ¬ p ∣ m₁ * m₂ := fun h => (hp.dvd_mul.mp h).elim hnd₁ hnd₂
      have hjpos : 1 ≤ j₁ + j₂ := by
        by_contra h
        have hj10 : j₁ = 0 := by omega
        have hj20 : j₂ = 0 := by omega
        rw [hj10, pow_zero, one_mul] at ham₁
        rw [hj20, pow_zero, one_mul] at hbm₂
        have : p ∈ (m₁ * m₂).primeFactors := by
          rw [← ham₁, ← hbm₂, hpf]; exact mem_insert_self p s
        exact hnd_prod (Nat.dvd_of_mem_primeFactors this)
      have hmpf : (m₁ * m₂).primeFactors = s := by
        have hmul : a * b = p ^ (j₁ + j₂) * (m₁ * m₂) := by
          rw [ham₁, hbm₂, pow_add]; ring
        have hpf_ab : (a * b).primeFactors = {p} ∪ (m₁ * m₂).primeFactors := by
          rw [hmul, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero)
            (Nat.mul_ne_zero (by omega) (by omega)),
            Nat.primeFactors_pow p (by omega : j₁ + j₂ ≠ 0), hp.primeFactors]
        ext q
        constructor
        · intro hqm
          have hqab : q ∈ insert p s := hpf ▸ hpf_ab ▸ mem_union_right _ hqm
          rcases mem_insert.mp hqab with rfl | hqs
          · exact (hnd_prod (Nat.dvd_of_mem_primeFactors hqm)).elim
          · exact hqs
        · intro hqs
          have hqab : q ∈ {p} ∪ (m₁ * m₂).primeFactors :=
            hpf_ab ▸ hpf.symm ▸ mem_insert_of_mem hqs
          rcases mem_union.mp hqab with hqp | hqm
          · exact (hps ((mem_singleton.mp hqp) ▸ hqs)).elim
          · exact hqm
      refine mem_image.mpr ⟨((j₁, j₂), (m₁, m₂)), mem_product.mpr ⟨
        mem_filter.mpr ⟨mem_product.mpr ⟨
          mem_range.mpr (Nat.lt_succ_of_le (hj₁.trans (mem_Icc.mp haI).2)),
          mem_range.mpr (Nat.lt_succ_of_le (hj₂.trans (mem_Icc.mp hbI).2))⟩, hjpos⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hm₁1, hm₁le.trans (mem_Icc.mp haI).2⟩,
          mem_Icc.mpr ⟨hm₂1, hm₂le.trans (mem_Icc.mp hbI).2⟩⟩, hmpf⟩⟩, ?_⟩
      exact Prod.ext ham₁.symm hbm₂.symm
    have hterm : ∀ x ∈ J ×ˢ B,
        (1 : ℝ) / (((φ x).1 : ℝ) * ((φ x).2 : ℝ)) =
        ((1 / (p : ℝ)) ^ x.1.1 * (1 / (p : ℝ)) ^ x.1.2) * ((1 : ℝ) / ((x.2.1 : ℝ) * x.2.2)) := by
      rintro ⟨⟨j₁, j₂⟩, ⟨m₁, m₂⟩⟩ _
      simp only [φ, Nat.cast_mul, Nat.cast_pow, one_div_pow]
      ring
    calc ∑ z ∈ A, (1 : ℝ) / ((z.1 : ℝ) * z.2)
        ≤ ∑ z ∈ (J ×ˢ B).image φ, (1 : ℝ) / ((z.1 : ℝ) * z.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ x ∈ J ×ˢ B, (1 : ℝ) / (((φ x).1 : ℝ) * ((φ x).2 : ℝ)) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = (∑ j ∈ J, (1 / (p : ℝ)) ^ j.1 * (1 / (p : ℝ)) ^ j.2) *
          (∑ z ∈ B, (1 : ℝ) / ((z.1 : ℝ) * z.2)) := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]
      _ ≤ ((2 : ℝ) / ((p : ℝ) - 2)) * (∏ q ∈ s, (2 : ℝ) / ((q : ℝ) - 2)) := by
          refine mul_le_mul (pair_geom_bound p hp3 M) (ih hs)
            (Finset.sum_nonneg fun _ _ => by positivity) ?_
          have : (2 : ℝ) < p := by exact_mod_cast (by omega : 2 < p)
          exact div_nonneg (by positivity) (by linarith)

lemma prime_dvd_finset_prod {ι : Type*} {S : Finset ι} {f : ι → ℕ} {q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ ∏ i ∈ S, f i) : ∃ i ∈ S, q ∣ f i := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact (hq.not_dvd_one hdvd).elim
  | @insert a s has ih =>
    rw [Finset.prod_insert has] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hqi⟩ := ih h2
      exact ⟨i, mem_insert_of_mem hi, hqi⟩

lemma split_prime_set (U : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ u v, 1 ≤ u ∧ u ≤ k ∧ 1 ≤ v ∧ v ≤ k ∧
      u.primeFactors ⊆ U ∧ Disjoint v.primeFactors U ∧ k = u * v := by
  let u := ∏ p ∈ k.primeFactors ∩ U, p ^ (k.factorization p)
  let v := ∏ p ∈ k.primeFactors \ U, p ^ (k.factorization p)
  have hk0 : k ≠ 0 := by omega
  have hprod : k = u * v := by
    have hdisj : Disjoint (k.primeFactors ∩ U) (k.primeFactors \ U) :=
      Finset.disjoint_left.mpr fun p h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
    have hunion : (k.primeFactors ∩ U) ∪ (k.primeFactors \ U) = k.primeFactors := by
      ext p
      by_cases h1 : p ∈ k.primeFactors <;> simp [h1]
    unfold u v
    rw [← Finset.prod_union hdisj, hunion, ← Nat.support_factorization k]
    exact (Nat.prod_factorization_pow_eq_self hk0).symm
  have hu1 : 1 ≤ u := Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).pos
  have hv1 : 1 ≤ v := Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos
  have hule : u ≤ k := Nat.le_of_dvd (by omega) ⟨v, hprod⟩
  have hvle : v ≤ k := Nat.le_of_dvd (by omega) ⟨u, by rw [mul_comm, hprod]⟩
  have hupf : u.primeFactors ⊆ U := by
    intro q hq
    have hqd : q ∣ u := Nat.dvd_of_mem_primeFactors hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    obtain ⟨p, hp, hqp_dvd⟩ := prime_dvd_finset_prod hqp hqd
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1
    have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hpp).mp (hqp.dvd_of_dvd_pow hqp_dvd)
    exact hqp_eq ▸ (mem_inter.mp hp).2
  have hvdisj : Disjoint v.primeFactors U := by
    refine Finset.disjoint_left.mpr fun q hq hqU => ?_
    have hqd : q ∣ v := Nat.dvd_of_mem_primeFactors hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    obtain ⟨p, hp, hqp_dvd⟩ := prime_dvd_finset_prod hqp hqd
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
    have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hpp).mp (hqp.dvd_of_dvd_pow hqp_dvd)
    exact (mem_sdiff.mp hp).2 (hqp_eq ▸ hqU)
  exact ⟨u, v, hu1, hule, hv1, hvle, hupf, hvdisj, hprod⟩

lemma G1_lower (D : ℕ) :
    Real.log ((D : ℝ) + 1) ≤
      ∑ e ∈ sieveSet ((Finset.Icc 1 D).filter Nat.Prime) D, hm (fun p => 1 / (p : ℝ)) e := by
  let P₁ := (Finset.Icc 1 D).filter Nat.Prime
  let S := sieveSet P₁ D
  have hrad_mem : ∀ k ∈ Finset.Icc 1 D, (∏ p ∈ k.primeFactors, p) ∈ S := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkD : k ≤ D := (mem_Icc.mp hk).2
    have hdvd : (∏ p ∈ k.primeFactors, p) ∣ k := Nat.prod_primeFactors_dvd k
    have hpos : 1 ≤ ∏ p ∈ k.primeFactors, p :=
      Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hle : (∏ p ∈ k.primeFactors, p) ≤ D := (Nat.le_of_dvd (by omega) hdvd).trans hkD
    have hsub : k.primeFactors ⊆ P₁ := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.pos,
        (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hkD⟩, hpp⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hle⟩, Finset.prod_dvd_prod_of_subset _ _ _ hsub⟩
  calc Real.log ((D : ℝ) + 1)
      ≤ ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / k := harmonic_lower D
    _ = ∑ e ∈ S, ∑ k ∈ (Finset.Icc 1 D).filter (fun k => (∏ p ∈ k.primeFactors, p) = e),
          (1 : ℝ) / k := by
        rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
    _ ≤ ∑ e ∈ S, hm (fun p => 1 / (p : ℝ)) e := by
        refine Finset.sum_le_sum fun e _ => ?_
        have hfilt : (Finset.Icc 1 D).filter (fun k => (∏ p ∈ k.primeFactors, p) = e) ⊆
            (Finset.Icc 1 D).filter (fun k => k.primeFactors = e.primeFactors) := by
          intro k hk
          obtain ⟨hI, hrad⟩ := mem_filter.mp hk
          refine mem_filter.mpr ⟨hI, ?_⟩
          have hkp : ∀ p ∈ k.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
          have h1 := primeFactors_prodP hkp
          unfold prodP at h1
          rw [← h1, hrad]
        have hhm : hm (fun p => 1 / (p : ℝ)) e = ∏ p ∈ e.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
          unfold hm
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
          have hpm1 : (p : ℝ) - 1 ≠ 0 := by
            have : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
            linarith
          field_simp
        rw [hhm]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hfilt (fun _ _ _ => by positivity)).trans
          (sum_inv_primeFactors_eq e.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) D)

lemma G2_lower (D n ab : ℕ) :
    let P₂ := (Finset.Icc 3 D).filter (fun p => p.Prime ∧ ¬ p ∣ ab)
    let B₁ := (Finset.Icc 1 D).filter (fun p => p.Prime ∧ (p = 2 ∨ p ∣ ab))
    let B₂ := P₂.filter (fun p => p ∣ n)
    let g₂ : ℕ → ℝ := fun p => if p ∣ n then 1 / (p : ℝ) else 2 / (p : ℝ)
    (Real.log ((Nat.sqrt D : ℝ) + 1)) ^ 2 ≤
      (∏ p ∈ B₁, (p : ℝ) / ((p : ℝ) - 1)) ^ 2 *
      (∏ p ∈ B₂, (p : ℝ) / ((p : ℝ) - 1)) *
      (∑ e ∈ sieveSet P₂ D, hm g₂ e) := by
  intro P₂ B₁ B₂ g₂
  let P₃ := P₂.filter (fun p => ¬ p ∣ n)
  let K := Nat.sqrt D
  have hP₂ : ∀ p ∈ P₂, p.Prime := fun p hp => (mem_filter.mp hp).2.1
  have hB₁ : ∀ p ∈ B₁, p.Prime := fun p hp => (mem_filter.mp hp).2.1
  have hB₂ : ∀ p ∈ B₂, p.Prime := fun p hp => hP₂ p (mem_filter.mp hp).1
  have hK_le : K ≤ D := Nat.sqrt_le_self D
  let U := (Finset.Icc 1 D).filter (fun u => u.primeFactors ⊆ B₁)
  let V₁ := (Finset.Icc 1 D).filter (fun v => v.primeFactors ⊆ B₂)
  let S₂ := sieveSet P₂ D
  have hsum_pair :
      (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k) ^ 2 ≤
      (∑ u ∈ U, (1 : ℝ) / u) ^ 2 * (∑ v ∈ V₁, (1 : ℝ) / v) * (∑ e ∈ S₂, hm g₂ e) := by
    have hlhs : (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k) ^ 2 =
        ∑ z ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, (1 : ℝ) / ((z.1 : ℝ) * z.2) := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hlhs]
    have hhm_split : ∀ e ∈ S₂,
        let e₂pf := e.primeFactors.filter (fun p => p ∣ n)
        let e₃pf := e.primeFactors.filter (fun p => ¬ p ∣ n)
        hm g₂ e =
          (∏ p ∈ e₂pf, (1 : ℝ) / ((p : ℝ) - 1)) * (∏ p ∈ e₃pf, (2 : ℝ) / ((p : ℝ) - 2)) := by
      intro e he e₂pf e₃pf
      unfold hm
      rw [← Finset.prod_filter_mul_prod_filter_not e.primeFactors (fun p => p ∣ n)]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
        have hpn : p ∣ n := (mem_filter.mp hp).2
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
        have hpm1 : (p : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
          linarith
        simp only [g₂, ite_eq_left hpn]
        field_simp
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hpP₂ : p ∈ P₂ := primeFactors_subset_of_dvd_prodP hP₂ (mem_filter.mp he).2
          (mem_filter.mp hp).1
        have hpp : p.Prime := hP₂ p hpP₂
        have hp3 : 3 ≤ p := (mem_Icc.mp (mem_filter.mp hpP₂).1).1
        have hpn : ¬ p ∣ n := (mem_filter.mp hp).2
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
        have hpm2 : (p : ℝ) - 2 ≠ 0 := by
          have : (2 : ℝ) < p := by exact_mod_cast (by omega : 2 < p)
          linarith
        simp only [g₂, ite_eq_right hpn]
        field_simp
    let fiber : ℕ → Finset (ℕ × (ℕ × ℕ)) := fun e =>
      (Finset.Icc 1 D).filter (fun v => v.primeFactors = e.primeFactors.filter (fun p => p ∣ n)) ×ˢ
      (Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter
        (fun w => (w.1 * w.2).primeFactors = e.primeFactors.filter (fun p => ¬ p ∣ n))
    have hfiber_le : ∀ e ∈ S₂,
        ∑ x ∈ fiber e, (1 : ℝ) / ((x.1 : ℝ) * ((x.2.1 : ℝ) * x.2.2)) ≤ hm g₂ e := by
      intro e he
      rw [hhm_split e he]
      have hterm : ∀ x ∈ fiber e,
          (1 : ℝ) / ((x.1 : ℝ) * ((x.2.1 : ℝ) * x.2.2)) =
          ((1 : ℝ) / x.1) * ((1 : ℝ) / ((x.2.1 : ℝ) * x.2.2)) := fun x _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum]
      have he₂ : ∀ p ∈ e.primeFactors.filter (fun p => p ∣ n), p.Prime :=
        fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      have he₃ : ∀ p ∈ e.primeFactors.filter (fun p => ¬ p ∣ n), p.Prime ∧ 3 ≤ p := by
        intro p hp
        have hpP₂ := primeFactors_subset_of_dvd_prodP hP₂ (mem_filter.mp he).2 (mem_filter.mp hp).1
        exact ⟨hP₂ p hpP₂, (mem_Icc.mp (mem_filter.mp hpP₂).1).1⟩
      refine mul_le_mul (sum_inv_primeFactors_eq _ he₂ D) (sum_inv_pair_primeFactors_eq _ he₃ D)
        (Finset.sum_nonneg fun _ _ => by positivity) ?_
      refine Finset.prod_nonneg fun p hp => ?_
      have : (1 : ℝ) < p := by exact_mod_cast (he₂ p hp).one_lt
      exact div_nonneg zero_le_one (by linarith)
    let Dom := (U ×ˢ U) ×ˢ (V₁ ×ˢ S₂.sigma fiber)
    let ψ : (ℕ × ℕ) × (ℕ × Sigma (fun _ : ℕ => ℕ × (ℕ × ℕ))) → ℕ × ℕ :=
      fun x => (x.1.1 * x.2.1 * x.2.2.2.2.1, x.1.2 * x.2.2.2.1 * x.2.2.2.2.2)
    have hcover : Finset.Icc 1 K ×ˢ Finset.Icc 1 K ⊆ Dom.image ψ := by
      rintro ⟨m₁, m₂⟩ hm
      obtain ⟨hm₁, hm₂⟩ := mem_product.mp hm
      dsimp only at *
      have hm₁1 : 1 ≤ m₁ := (mem_Icc.mp hm₁).1
      have hm₂1 : 1 ≤ m₂ := (mem_Icc.mp hm₂).1
      have hm₁K : m₁ ≤ K := (mem_Icc.mp hm₁).2
      have hm₂K : m₂ ≤ K := (mem_Icc.mp hm₂).2
      have hm₁D : m₁ ≤ D := hm₁K.trans hK_le
      have hm₂D : m₂ ≤ D := hm₂K.trans hK_le
      have hmulD : m₁ * m₂ ≤ D := (Nat.mul_le_mul hm₁K hm₂K).trans (Nat.sqrt_le D)
      obtain ⟨u₁, r₁, hu₁1, hu₁le, hr₁1, hr₁le, hu₁pf, hr₁disj, hm₁eq⟩ := split_prime_set B₁ hm₁1
      obtain ⟨v₁, w₁, hv₁1, hv₁le, hw₁1, hw₁le, hv₁pf, hw₁disj, hr₁eq⟩ := split_prime_set B₂ hr₁1
      obtain ⟨u₂, r₂, hu₂1, hu₂le, hr₂1, hr₂le, hu₂pf, hr₂disj, hm₂eq⟩ := split_prime_set B₁ hm₂1
      obtain ⟨v₂, w₂, hv₂1, hv₂le, hw₂1, hw₂le, hv₂pf, hw₂disj, hr₂eq⟩ := split_prime_set B₂ hr₂1
      have hw_sub : ∀ {r w : ℕ}, 1 ≤ r → r ≤ D → w ∣ r →
          Disjoint r.primeFactors B₁ → Disjoint w.primeFactors B₂ → w.primeFactors ⊆ P₃ := by
        intro r w hr1 hrD hwr hdisj1 hdisj2 p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpr : p ∈ r.primeFactors := Nat.primeFactors_mono hwr (by omega) hp
        have hpD : p ≤ D := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpr)).trans hrD
        have hnotB₁ : p ∉ B₁ := Finset.disjoint_left.mp hdisj1 hpr
        have hnotB₂ : p ∉ B₂ := Finset.disjoint_left.mp hdisj2 hp
        have hpne2 : p ≠ 2 := fun h => hnotB₁ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.pos, hpD⟩, hpp, Or.inl h⟩)
        have hpndab : ¬ p ∣ ab := fun h => hnotB₁ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.pos, hpD⟩, hpp, Or.inr h⟩)
        have hp3 : 3 ≤ p := by have := hpp.two_le; omega
        have hpP₂ : p ∈ P₂ := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp3, hpD⟩, hpp, hpndab⟩
        have hpndn : ¬ p ∣ n := fun h => hnotB₂ (mem_filter.mpr ⟨hpP₂, h⟩)
        exact mem_filter.mpr ⟨hpP₂, hpndn⟩
      have hw₁pf : w₁.primeFactors ⊆ P₃ := hw_sub hr₁1 (hr₁le.trans hm₁D)
        ⟨v₁, by rw [mul_comm, hr₁eq]⟩ hr₁disj hw₁disj
      have hw₂pf : w₂.primeFactors ⊆ P₃ := hw_sub hr₂1 (hr₂le.trans hm₂D)
        ⟨v₂, by rw [mul_comm, hr₂eq]⟩ hr₂disj hw₂disj
      have hw₁₂pf : (w₁ * w₂).primeFactors ⊆ P₃ := by
        rw [Nat.primeFactors_mul (by omega) (by omega)]
        exact Finset.union_subset hw₁pf hw₂pf
      let e₂ := ∏ p ∈ v₂.primeFactors, p
      let e₃ := ∏ p ∈ (w₁ * w₂).primeFactors, p
      let e := e₂ * e₃
      have he₂_dvd : e₂ ∣ v₂ := Nat.prod_primeFactors_dvd v₂
      have he₃_dvd : e₃ ∣ w₁ * w₂ := Nat.prod_primeFactors_dvd (w₁ * w₂)
      have he₂_pos : 1 ≤ e₂ := Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
      have he₃_pos : 1 ≤ e₃ := Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
      have he_le : e ≤ D := by
        have h1 : e₂ ≤ v₂ := Nat.le_of_dvd (by omega) he₂_dvd
        have h2 : e₃ ≤ w₁ * w₂ := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) he₃_dvd
        have h3 : v₂ * (w₁ * w₂) ≤ m₁ * m₂ := by
          have ha' : w₁ ≤ m₁ := hw₁le.trans hr₁le
          have hb' : v₂ * w₂ ≤ m₂ := by rw [← hr₂eq]; exact hr₂le
          calc v₂ * (w₁ * w₂) = w₁ * (v₂ * w₂) := by ring
            _ ≤ m₁ * m₂ := Nat.mul_le_mul ha' hb'
        exact (Nat.mul_le_mul h1 h2).trans (h3.trans hmulD)
      have hdisj23 : Disjoint v₂.primeFactors (w₁ * w₂).primeFactors := by
        refine Finset.disjoint_left.mpr fun p hp2 hp3 => ?_
        exact (mem_filter.mp (hw₁₂pf hp3)).2 (mem_filter.mp (hv₂pf hp2)).2
      have he_pf : e.primeFactors = v₂.primeFactors ∪ (w₁ * w₂).primeFactors := by
        have h1 := primeFactors_prodP (fun p hp => Nat.prime_of_mem_primeFactors hp : ∀ p ∈ v₂.primeFactors, p.Prime)
        have h2 := primeFactors_prodP (fun p hp => Nat.prime_of_mem_primeFactors hp : ∀ p ∈ (w₁ * w₂).primeFactors, p.Prime)
        unfold prodP at h1 h2
        rw [Nat.primeFactors_mul (by omega : e₂ ≠ 0) (by omega : e₃ ≠ 0), h1, h2]
      have he_S₂ : e ∈ S₂ := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos he₂_pos he₃_pos, he_le⟩, ?_⟩
        have he_eq : e = ∏ p ∈ v₂.primeFactors ∪ (w₁ * w₂).primeFactors, p :=
          (Finset.prod_union hdisj23).symm
        rw [he_eq]
        exact Finset.prod_dvd_prod_of_subset _ _ _
          (Finset.union_subset (hv₂pf.trans (Finset.filter_subset _ _))
            (hw₁₂pf.trans (Finset.filter_subset _ _)))
      have he_f2 : e.primeFactors.filter (fun p => p ∣ n) = v₂.primeFactors := by
        rw [he_pf]; ext p
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hp2 | hp3, hpn⟩
          · exact hp2
          · exact ((mem_filter.mp (hw₁₂pf hp3)).2 hpn).elim
        · intro hp2
          exact ⟨Or.inl hp2, (mem_filter.mp (hv₂pf hp2)).2⟩
      have he_f3 : e.primeFactors.filter (fun p => ¬ p ∣ n) = (w₁ * w₂).primeFactors := by
        rw [he_pf]; ext p
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hp2 | hp3, hpn⟩
          · exact (hpn (mem_filter.mp (hv₂pf hp2)).2).elim
          · exact hp3
        · intro hp3
          exact ⟨Or.inr hp3, (mem_filter.mp (hw₁₂pf hp3)).2⟩
      refine mem_image.mpr ⟨((u₁, u₂), (v₁, ⟨e, (v₂, (w₁, w₂))⟩)), ?_, ?_⟩
      · refine mem_product.mpr ⟨mem_product.mpr ⟨
          mem_filter.mpr ⟨mem_Icc.mpr ⟨hu₁1, hu₁le.trans hm₁D⟩, hu₁pf⟩,
          mem_filter.mpr ⟨mem_Icc.mpr ⟨hu₂1, hu₂le.trans hm₂D⟩, hu₂pf⟩⟩,
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hv₁1, (hv₁le.trans hr₁le).trans hm₁D⟩, hv₁pf⟩,
          mem_sigma.mpr ⟨he_S₂, mem_product.mpr ⟨
            mem_filter.mpr ⟨mem_Icc.mpr ⟨hv₂1, (hv₂le.trans hr₂le).trans hm₂D⟩, he_f2.symm⟩,
            mem_filter.mpr ⟨mem_product.mpr ⟨
              mem_Icc.mpr ⟨hw₁1, (hw₁le.trans hr₁le).trans hm₁D⟩,
              mem_Icc.mpr ⟨hw₂1, (hw₂le.trans hr₂le).trans hm₂D⟩⟩, he_f3.symm⟩⟩⟩⟩⟩
      · change (u₁ * v₁ * w₁, u₂ * v₂ * w₂) = (m₁, m₂)
        rw [hm₁eq, hr₁eq, hm₂eq, hr₂eq]
        exact Prod.ext (by ring) (by ring)
    have hterm_ψ : ∀ x ∈ Dom,
        (1 : ℝ) / (((ψ x).1 : ℝ) * ((ψ x).2 : ℝ)) =
        (((1 : ℝ) / x.1.1) * ((1 : ℝ) / x.1.2)) *
        (((1 : ℝ) / x.2.1) * ((1 : ℝ) / ((x.2.2.2.1 : ℝ) * ((x.2.2.2.2.1 : ℝ) * x.2.2.2.2.2)))) := by
      rintro ⟨⟨u₁, u₂⟩, ⟨v₁, ⟨e, ⟨v₂, ⟨w₁, w₂⟩⟩⟩⟩⟩ _
      simp only [ψ, Nat.cast_mul]
      ring
    have hdom_eval :
        ∑ x ∈ Dom, (1 : ℝ) / (((ψ x).1 : ℝ) * ((ψ x).2 : ℝ)) =
        (∑ u ∈ U, (1 : ℝ) / u) ^ 2 * (∑ v ∈ V₁, (1 : ℝ) / v) *
        (∑ e ∈ S₂, ∑ y ∈ fiber e, (1 : ℝ) / ((y.1 : ℝ) * ((y.2.1 : ℝ) * y.2.2))) := by
      rw [Finset.sum_congr rfl hterm_ψ]
      unfold Dom
      rw [Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum]
      rw [Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum, ← sq]
      rw [Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum, Finset.sum_sigma]
      ring
    calc ∑ z ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, (1 : ℝ) / ((z.1 : ℝ) * z.2)
        ≤ ∑ z ∈ Dom.image ψ, (1 : ℝ) / ((z.1 : ℝ) * z.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
      _ ≤ ∑ x ∈ Dom, (1 : ℝ) / (((ψ x).1 : ℝ) * ((ψ x).2 : ℝ)) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = (∑ u ∈ U, (1 : ℝ) / u) ^ 2 * (∑ v ∈ V₁, (1 : ℝ) / v) *
          (∑ e ∈ S₂, ∑ y ∈ fiber e, (1 : ℝ) / ((y.1 : ℝ) * ((y.2.1 : ℝ) * y.2.2))) := hdom_eval
      _ ≤ (∑ u ∈ U, (1 : ℝ) / u) ^ 2 * (∑ v ∈ V₁, (1 : ℝ) / v) * (∑ e ∈ S₂, hm g₂ e) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfiber_le) ?_
          exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
  have hU_le : ∑ u ∈ U, (1 : ℝ) / u ≤ ∏ p ∈ B₁, (p : ℝ) / ((p : ℝ) - 1) :=
    sum_inv_support_subset B₁ hB₁ D
  have hV_le : ∑ v ∈ V₁, (1 : ℝ) / v ≤ ∏ p ∈ B₂, (p : ℝ) / ((p : ℝ) - 1) :=
    sum_inv_support_subset B₂ hB₂ D
  have hS₂_nonneg : 0 ≤ ∑ e ∈ S₂, hm g₂ e := by
    refine Finset.sum_nonneg fun e he => ?_
    refine (hm_pos hP₂ ?_ ?_ (mem_filter.mp he).2).le
    · intro p hp
      have : (0 : ℝ) < p := by exact_mod_cast (hP₂ p hp).pos
      dsimp only [g₂]; split_ifs <;> positivity
    · intro p hp
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
      dsimp only [g₂]
      split_ifs
      · rw [div_lt_one (by linarith)]; linarith
      · rw [div_lt_one (by linarith)]; linarith
  have hharm := harmonic_lower K
  have hlog_nn : 0 ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
  calc (Real.log ((K : ℝ) + 1)) ^ 2
      ≤ (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k) ^ 2 := pow_le_pow_left₀ hlog_nn hharm 2
    _ ≤ (∑ u ∈ U, (1 : ℝ) / u) ^ 2 * (∑ v ∈ V₁, (1 : ℝ) / v) * (∑ e ∈ S₂, hm g₂ e) := hsum_pair
    _ ≤ (∏ p ∈ B₁, (p : ℝ) / ((p : ℝ) - 1)) ^ 2 *
        (∏ p ∈ B₂, (p : ℝ) / ((p : ℝ) - 1)) * (∑ e ∈ S₂, hm g₂ e) := by
        refine mul_le_mul_of_nonneg_right ?_ hS₂_nonneg
        exact mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hU_le 2)
          hV_le (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _)

/-! ### Part 3: 1D Rough-Number Count & 2D Linear-Equation Prime-Pair Count -/

lemma card_Ico_block_mod_eq (start d c : ℕ) (hd : 0 < d) (hc : c < d) :
    ((Finset.Ico start (start + d)).filter (fun x => x % d = c)).card = 1 := by
  let x₀ := start + (c + d - start % d) % d
  have hsm : start % d < d := Nat.mod_lt start hd
  have hx₀_mod : x₀ % d = c := by
    have h1 : x₀ % d = (start % d + ((c + d - start % d) % d) % d) % d := Nat.add_mod _ _ _
    rw [h1, Nat.mod_mod, Nat.add_mod_mod, show start % d + (c + d - start % d) = c + d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  have hx₀_ge : start ≤ x₀ := Nat.le_add_right _ _
  have hx₀_lt : x₀ < start + d := by
    have := Nat.mod_lt (c + d - start % d) hd
    omega
  refine Finset.card_eq_one.mpr ⟨x₀, ?_⟩
  ext x
  simp only [mem_filter, mem_Ico, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, hmod⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hdvd : d ∣ x₀ - x := (Nat.modEq_iff_dvd' hlt.le).mp (hmod.trans hx₀_mod.symm)
      have hle : d ≤ x₀ - x := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hdvd : d ∣ x - x₀ := (Nat.modEq_iff_dvd' hlt.le).mp (hx₀_mod.trans hmod.symm)
      have hle : d ≤ x - x₀ := Nat.le_of_dvd (by omega) hdvd
      omega
  · rintro rfl
    exact ⟨⟨hx₀_ge, hx₀_lt⟩, hx₀_mod⟩

lemma card_Icc_mod_eq (lo hi d c : ℕ) (hd : 0 < d) (hc : c < d) :
    |(((Finset.Icc lo hi).filter (fun x => x % d = c)).card : ℝ) -
      (((Finset.Icc lo hi).card : ℝ) / (d : ℝ))| ≤ 1 := by
  by_cases hle : hi < lo
  · have hemp : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hemp]
  · push Not at hle
    let len := hi - lo + 1
    have hcard : (Finset.Icc lo hi).card = len := by rw [Nat.card_Icc]; unfold len; omega
    rw [hcard]
    let q := len / d
    let r := len % d
    have hqr : q * d + r = len := by rw [mul_comm]; exact Nat.div_add_mod len d
    have hrlt : r < d := Nat.mod_lt len hd
    have htail : ((Finset.Ico (lo + q * d) (lo + len)).filter (fun x => x % d = c)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      obtain ⟨hxI, hxM⟩ := mem_filter.mp hx
      obtain ⟨hyI, hyM⟩ := mem_filter.mp hy
      have hx1 := (mem_Ico.mp hxI).1; have hx2 := (mem_Ico.mp hxI).2
      have hy1 := (mem_Ico.mp hyI).1; have hy2 := (mem_Ico.mp hyI).2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hdvd : d ∣ y - x := (Nat.modEq_iff_dvd' hlt.le).mp (hxM.trans hyM.symm)
        have hle' : d ≤ y - x := Nat.le_of_dvd (by omega) hdvd
        omega
      · have hdvd : d ∣ x - y := (Nat.modEq_iff_dvd' hlt.le).mp (hyM.trans hxM.symm)
        have hle' : d ≤ x - y := Nat.le_of_dvd (by omega) hdvd
        omega
    have hIcc_eq : Finset.Icc lo hi = Finset.Ico lo (lo + len) := by
      ext x; simp only [mem_Icc, mem_Ico, len]; omega
    have hsplit_q : ∀ m : ℕ,
        ((Finset.Ico lo (lo + m * d)).filter (fun x => x % d = c)).card = m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep_eq : lo + (m + 1) * d = (lo + m * d) + d := by ring
        have hunion : Finset.Ico lo (lo + (m + 1) * d) =
            Finset.Ico lo (lo + m * d) ∪ Finset.Ico (lo + m * d) ((lo + m * d) + d) := by
          ext x; simp only [mem_Ico, mem_union]; omega
        have hdisj : Disjoint (Finset.Ico lo (lo + m * d))
            (Finset.Ico (lo + m * d) ((lo + m * d) + d)) := by
          refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
          simp only [mem_Ico] at h1 h2; omega
        rw [hunion, Finset.filter_union,
          Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          ih, card_Ico_block_mod_eq (lo + m * d) d c hd hc]
    have hfull_union : Finset.Ico lo (lo + len) =
        Finset.Ico lo (lo + q * d) ∪ Finset.Ico (lo + q * d) (lo + len) := by
      ext x; simp only [mem_Ico, mem_union]; omega
    have hfull_disj : Disjoint (Finset.Ico lo (lo + q * d))
        (Finset.Ico (lo + q * d) (lo + len)) := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      simp only [mem_Ico] at h1 h2; omega
    have hcnt_eq : ((Finset.Icc lo hi).filter (fun x => x % d = c)).card =
        q + ((Finset.Ico (lo + q * d) (lo + len)).filter (fun x => x % d = c)).card := by
      rw [hIcc_eq, hfull_union, Finset.filter_union,
        Finset.card_union_of_disjoint (hfull_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        hsplit_q q]
    have hcnt_lo : (q : ℝ) ≤ ((Finset.Icc lo hi).filter (fun x => x % d = c)).card := by
      rw [hcnt_eq]; push_cast; linarith
    have hcnt_hi : (((Finset.Icc lo hi).filter (fun x => x % d = c)).card : ℝ) ≤ (q : ℝ) + 1 := by
      rw [hcnt_eq]; push_cast
      have : (((Finset.Ico (lo + q * d) (lo + len)).filter (fun x => x % d = c)).card : ℝ) ≤ 1 := by
        exact_mod_cast htail
      linarith
    have hdiv_lo : (q : ℝ) ≤ (len : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
      exact_mod_cast (by omega : q * d ≤ len)
    have hdiv_hi : (len : ℝ) / (d : ℝ) ≤ (q : ℝ) + 1 := by
      rw [div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
      have : (len : ℝ) ≤ ((q : ℝ) + 1) * (d : ℝ) := by
        exact_mod_cast (by nlinarith : len ≤ (q + 1) * d)
      linarith
    rw [abs_le]
    constructor <;> linarith

lemma nat_prod_dvd_of_prime_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {x : ℕ}
    (h : ∀ p ∈ S, p ∣ x) : (∏ p ∈ S, p) ∣ x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : a.Prime := hS a (mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes ha (hs p hp)).mpr (fun heq => has (heq ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd (h a (mem_insert_self a s))
      (ih hs (fun p hp => h p (mem_insert_of_mem hp)))

lemma rough_interval_bound (lo hi D : ℕ) (hD : 1 ≤ D) :
    (((Finset.Icc lo hi).filter (fun x => ∀ p ∈ (Finset.Icc 1 D).filter Nat.Prime, ¬ p ∣ x)).card : ℝ) ≤
      ((Finset.Icc lo hi).card : ℝ) / Real.log ((D : ℝ) + 1) + (D : ℝ) ^ 2 := by
  let P₁ := (Finset.Icc 1 D).filter Nat.Prime
  have hP₁ : ∀ p ∈ P₁, p.Prime := fun p hp => (mem_filter.mp hp).2
  let g₁ : ℕ → ℝ := fun p => 1 / (p : ℝ)
  have hg0 : ∀ p ∈ P₁, 0 < g₁ p := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast (hP₁ p hp).pos
    exact div_pos one_pos this
  have hg1 : ∀ p ∈ P₁, g₁ p < 1 := fun p hp => by
    have : (1 : ℝ) < p := by exact_mod_cast (hP₁ p hp).one_lt
    exact (div_lt_one (by linarith)).mpr this
  have hgm_eq : ∀ d, d ∣ prodP P₁ → gm g₁ d = 1 / (d : ℝ) := by
    intro d hd
    have hsq := squarefree_of_dvd_prodP hP₁ hd
    unfold gm g₁
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod,
      prod_primeFactors_eq_self hsq]
  have hrem : ∀ d, d ∣ prodP P₁ → d ≤ D * D →
      |(((Finset.Icc lo hi).filter (fun x => ∀ p ∈ d.primeFactors, p ∣ x)).card : ℝ) -
        ((Finset.Icc lo hi).card : ℝ) * gm g₁ d| ≤ 1 := by
    intro d hd _
    have hsq := squarefree_of_dvd_prodP hP₁ hd
    have hdpos : 0 < d := pos_of_dvd_prodP hP₁ hd
    have hfilt : (Finset.Icc lo hi).filter (fun x => ∀ p ∈ d.primeFactors, p ∣ x) =
        (Finset.Icc lo hi).filter (fun x => x % d = 0) := by
      ext x
      simp only [mem_filter, ← Nat.dvd_iff_mod_eq_zero]
      refine and_congr_right fun _ => ?_
      constructor
      · intro hall
        rw [← prod_primeFactors_eq_self hsq]
        exact nat_prod_dvd_of_prime_dvd (fun p hp => Nat.prime_of_mem_primeFactors hp) hall
      · intro hdx p hp
        exact (Nat.dvd_of_mem_primeFactors hp).trans hdx
    rw [hfilt, hgm_eq d hd, mul_one_div]
    exact card_Icc_mod_eq lo hi d 0 hdpos hdpos
  have hsel := selberg_upper_bound (Finset.Icc lo hi) P₁ D hP₁ hD g₁ hg0 hg1
    (fun x p => p ∣ x) ((Finset.Icc lo hi).card : ℝ) 1 (Nat.cast_nonneg _) zero_le_one
    (fun d hd hdle => by convert hrem d hd hdle)
  rw [mul_one] at hsel
  have hG1 := G1_lower D
  have hlog_pos : 0 < Real.log ((D : ℝ) + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith)
  have hfin : ((Finset.Icc lo hi).card : ℝ) / (∑ e ∈ sieveSet P₁ D, hm g₁ e) + (D : ℝ) ^ 2 ≤
      ((Finset.Icc lo hi).card : ℝ) / Real.log ((D : ℝ) + 1) + (D : ℝ) ^ 2 := by
    gcongr
  convert hsel.trans hfin

lemma int_dvd_sub_of_mod_eq {t₁ t₂ p : ℕ} (h : t₁ % p = t₂ % p) :
    (p : ℤ) ∣ ((t₁ : ℤ) - (t₂ : ℤ)) := by
  have h1 : (t₁ : ℤ) = (p : ℤ) * (t₁ / p : ℕ) + (t₁ % p : ℕ) := by
    exact_mod_cast (Nat.div_add_mod t₁ p).symm
  have h2 : (t₂ : ℤ) = (p : ℤ) * (t₂ / p : ℕ) + (t₂ % p : ℕ) := by
    exact_mod_cast (Nat.div_add_mod t₂ p).symm
  refine ⟨(t₁ / p : ℕ) - (t₂ / p : ℕ), ?_⟩
  rw [h1, h2, h]
  ring

lemma lin_hit_mod_congr (a b r₀ q₀ p t₁ t₂ : ℕ) (h : t₁ % p = t₂ % p) :
    ((p : ℤ) ∣ ((r₀ : ℤ) + (b : ℤ) * (t₁ : ℤ)) ∨ (p : ℤ) ∣ ((q₀ : ℤ) - (a : ℤ) * (t₁ : ℤ))) ↔
    ((p : ℤ) ∣ ((r₀ : ℤ) + (b : ℤ) * (t₂ : ℤ)) ∨ (p : ℤ) ∣ ((q₀ : ℤ) - (a : ℤ) * (t₂ : ℤ))) := by
  have hzd := int_dvd_sub_of_mod_eq h
  have hiff1 : (p : ℤ) ∣ ((r₀ : ℤ) + (b : ℤ) * (t₁ : ℤ)) ↔
      (p : ℤ) ∣ ((r₀ : ℤ) + (b : ℤ) * (t₂ : ℤ)) := by
    constructor
    · intro h1; have hs := dvd_sub h1 (dvd_mul_of_dvd_right hzd (b : ℤ))
      rwa [show ((r₀ : ℤ) + (b : ℤ) * (t₁ : ℤ)) - (b : ℤ) * ((t₁ : ℤ) - (t₂ : ℤ)) =
        (r₀ : ℤ) + (b : ℤ) * (t₂ : ℤ) by ring] at hs
    · intro h2; have ha := dvd_add h2 (dvd_mul_of_dvd_right hzd (b : ℤ))
      rwa [show ((r₀ : ℤ) + (b : ℤ) * (t₂ : ℤ)) + (b : ℤ) * ((t₁ : ℤ) - (t₂ : ℤ)) =
        (r₀ : ℤ) + (b : ℤ) * (t₁ : ℤ) by ring] at ha
  have hiff2 : (p : ℤ) ∣ ((q₀ : ℤ) - (a : ℤ) * (t₁ : ℤ)) ↔
      (p : ℤ) ∣ ((q₀ : ℤ) - (a : ℤ) * (t₂ : ℤ)) := by
    constructor
    · intro h1; have ha := dvd_add h1 (dvd_mul_of_dvd_right hzd (a : ℤ))
      rwa [show ((q₀ : ℤ) - (a : ℤ) * (t₁ : ℤ)) + (a : ℤ) * ((t₁ : ℤ) - (t₂ : ℤ)) =
        (q₀ : ℤ) - (a : ℤ) * (t₂ : ℤ) by ring] at ha
    · intro h2; have hs := dvd_sub h2 (dvd_mul_of_dvd_right hzd (a : ℤ))
      rwa [show ((q₀ : ℤ) - (a : ℤ) * (t₂ : ℤ)) - (a : ℤ) * ((t₁ : ℤ) - (t₂ : ℤ)) =
        (q₀ : ℤ) - (a : ℤ) * (t₁ : ℤ) by ring] at hs
  exact or_congr hiff1 hiff2

lemma crt_bad_residues_card (a b r₀ q₀ n : ℕ) (hrel : a * r₀ + b * q₀ = n)
    (P₂ : Finset ℕ) (hP₂ : ∀ p ∈ P₂, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ a * b)
    (d : ℕ) (hd : d ∣ prodP P₂) :
    (((Finset.range d).filter (fun t : ℕ =>
      ∀ p ∈ d.primeFactors,
        (p : ℤ) ∣ ((r₀ : ℤ) + (b : ℤ) * (t : ℤ)) ∨
        (p : ℤ) ∣ ((q₀ : ℤ) - (a : ℤ) * (t : ℤ)))).card : ℝ) =
      (d : ℝ) * gm (fun p => if p ∣ n then 1 / (p : ℝ) else 2 / (p : ℝ)) d := by
  have hP₂' : ∀ p ∈ P₂, p.Prime := fun p hp => (hP₂ p hp).1
  have hsq : Squarefree d := squarefree_of_dvd_prodP hP₂' hd
  have hsub : d.primeFactors ⊆ P₂ := primeFactors_subset_of_dvd_prodP hP₂' hd
  suffices hnat : ∀ S : Finset ℕ, S ⊆ P₂ →
      ((Finset.range (∏ p ∈ S, p)).filter (fun t : ℕ =>
        ∀ p ∈ S, (p : ℤ) ∣ ((r₀ : ℤ) + (b : ℤ) * (t : ℤ)) ∨
          (p : ℤ) ∣ ((q₀ : ℤ) - (a : ℤ) * (t : ℤ)))).card =
      ∏ p ∈ S, if p ∣ n then 1 else 2 by
    have h1 := hnat d.primeFactors hsub
    rw [prod_primeFactors_eq_self hsq] at h1
    rw [h1, Nat.cast_prod]
    unfold gm
    have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, prod_primeFactors_eq_self hsq]
    rw [hd_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hP₂' p (hsub hp)).ne_zero
    split_ifs <;> (push_cast; field_simp)
  intro S hSP
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp_info := hP₂ p (hSP (mem_insert_self p s))
    have hp : p.Prime := hp_info.1
    have hp_ndab : ¬ p ∣ a * b := hp_info.2.2
    have hp_nda : ¬ p ∣ a := fun h => hp_ndab (dvd_mul_of_dvd_left h b)
    have hp_ndb : ¬ p ∣ b := fun h => hp_ndab (dvd_mul_of_dvd_right h a)
    have hsP : s ⊆ P₂ := (Finset.subset_insert p s).trans hSP
    let m := ∏ q ∈ s, q
    have hcop : Nat.Coprime p m := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hP₂ q (hsP hq)).1).mpr (fun h => hps (h ▸ hq))
    rw [Finset.prod_insert hps, Finset.prod_insert hps]
    have hmpos : 0 < m := Finset.prod_pos fun q hq => (hP₂ q (hsP hq)).1.pos
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero m := ⟨hmpos.ne'⟩
    have : NeZero (p * m) := ⟨Nat.mul_ne_zero hp.ne_zero hmpos.ne'⟩
    let predP : ℕ → Prop := fun t =>
      (p : ℤ) ∣ ((r₀ : ℤ) + (b : ℤ) * (t : ℤ)) ∨ (p : ℤ) ∣ ((q₀ : ℤ) - (a : ℤ) * (t : ℤ))
    let predM : ℕ → Prop := fun t =>
      ∀ q ∈ s, (q : ℤ) ∣ ((r₀ : ℤ) + (b : ℤ) * (t : ℤ)) ∨ (q : ℤ) ∣ ((q₀ : ℤ) - (a : ℤ) * (t : ℤ))
    have hmod_m : ∀ t₁ t₂ : ℕ, t₁ % m = t₂ % m → (predM t₁ ↔ predM t₂) := by
      intro t₁ t₂ hmod
      refine forall₂_congr fun q hq => ?_
      have hqm : q ∣ m := Finset.dvd_prod_of_mem _ hq
      exact lin_hit_mod_congr a b r₀ q₀ q t₁ t₂ (by
        rw [← Nat.mod_mod_of_dvd t₁ hqm, hmod, Nat.mod_mod_of_dvd t₂ hqm])
    have hcrt_card :
        ((Finset.range (p * m)).filter (fun t => predP t ∧ predM t)).card =
        ((Finset.range p).filter predP).card * ((Finset.range m).filter predM).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun t _ => (t % p, t % m)) ?_ ?_ ?_
      · intro t ht
        obtain ⟨_, hP', hM'⟩ := mem_filter.mp ht
        refine mem_product.mpr ⟨
          mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt t hp.pos),
            (lin_hit_mod_congr a b r₀ q₀ p t (t % p) (Nat.mod_mod t p).symm).mp hP'⟩,
          mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt t hmpos),
            (hmod_m t (t % m) (Nat.mod_mod t m).symm).mp hM'⟩⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        have hpm : t₁ ≡ t₂ [MOD p * m] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        have hlt1 := mem_range.mp (mem_filter.mp ht₁).1
        have hlt2 := mem_range.mp (mem_filter.mp ht₂).1
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hpm
      · rintro ⟨x, y⟩ hxy
        obtain ⟨hx, hy⟩ := mem_product.mp hxy
        obtain ⟨hxR, hxP⟩ := mem_filter.mp hx
        obtain ⟨hyR, hyM⟩ := mem_filter.mp hy
        let e := ZMod.chineseRemainder hcop
        let z : ZMod (p * m) := e.symm ((x : ZMod p), (y : ZMod m))
        let t := z.val
        have htp : t % p = x := by
          have hz1 : (t : ZMod p) = (x : ZMod p) := by
            have he1 : (e z).1 = (x : ZMod p) := by simp [z]
            simpa [t, e, ZMod.chineseRemainder] using he1
          have h1 : (t % p : ℕ) = (x % p : ℕ) := by
            have := congrArg ZMod.val hz1
            simpa [ZMod.val_natCast] using this
          rwa [Nat.mod_eq_of_lt (mem_range.mp hxR)] at h1
        have htm : t % m = y := by
          have hz2 : (t : ZMod m) = (y : ZMod m) := by
            have he2 : (e z).2 = (y : ZMod m) := by simp [z]
            simpa [t, e, ZMod.chineseRemainder] using he2
          have h2 : (t % m : ℕ) = (y % m : ℕ) := by
            have := congrArg ZMod.val hz2
            simpa [ZMod.val_natCast] using this
          rwa [Nat.mod_eq_of_lt (mem_range.mp hyR)] at h2
        refine ⟨t, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt z),
          (lin_hit_mod_congr a b r₀ q₀ p t x (by rw [htp, Nat.mod_eq_of_lt (mem_range.mp hxR)])).mpr hxP,
          (hmod_m t y (by rw [htm, Nat.mod_eq_of_lt (mem_range.mp hyR)])).mpr hyM⟩,
          Prod.ext htp htm⟩
    have hfilt_eq :
        (Finset.range (p * m)).filter (fun t : ℕ =>
          ∀ q ∈ insert p s, (q : ℤ) ∣ ((r₀ : ℤ) + (b : ℤ) * (t : ℤ)) ∨
            (q : ℤ) ∣ ((q₀ : ℤ) - (a : ℤ) * (t : ℤ))) =
        (Finset.range (p * m)).filter (fun t => predP t ∧ predM t) := by
      ext t; simp [predP, predM]
    rw [hfilt_eq, hcrt_card, ih hsP]
    congr 1
    have : Fact p.Prime := ⟨hp⟩
    have ha0 : (a : ZMod p) ≠ 0 := fun h => hp_nda ((ZMod.natCast_eq_zero_iff a p).mp h)
    have hb0 : (b : ZMod p) ≠ 0 := fun h => hp_ndb ((ZMod.natCast_eq_zero_iff b p).mp h)
    let x₁ : ZMod p := -((r₀ : ZMod p) / (b : ZMod p))
    let x₂ : ZMod p := (q₀ : ZMod p) / (a : ZMod p)
    have hmem_iff : ∀ t ∈ Finset.range p, predP t ↔ (t : ZMod p) = x₁ ∨ (t : ZMod p) = x₂ := by
      intro t _
      have h1 : (p : ℤ) ∣ ((r₀ : ℤ) + (b : ℤ) * (t : ℤ)) ↔ (t : ZMod p) = x₁ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        constructor
        · intro h; unfold x₁; field_simp [hb0]; linear_combination h
        · intro h; rw [h]; unfold x₁; field_simp [hb0]; ring
      have h2 : (p : ℤ) ∣ ((q₀ : ℤ) - (a : ℤ) * (t : ℤ)) ↔ (t : ZMod p) = x₂ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        constructor
        · intro h; unfold x₂; field_simp [ha0]; linear_combination -h
        · intro h; rw [h]; unfold x₂; field_simp [ha0]; ring
      exact or_congr h1 h2
    have hset_eq : (Finset.range p).filter predP = {x₁.val, x₂.val} := by
      ext t
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      constructor
      · rintro ⟨htp, hpt⟩
        rcases (hmem_iff t (mem_range.mpr htp)).mp hpt with h1 | h2
        · left; have := congrArg ZMod.val h1; rwa [ZMod.val_natCast_of_lt htp] at this
        · right; have := congrArg ZMod.val h2; rwa [ZMod.val_natCast_of_lt htp] at this
      · rintro (rfl | rfl)
        · exact ⟨ZMod.val_lt x₁, (hmem_iff x₁.val (mem_range.mpr (ZMod.val_lt x₁))).mpr (Or.inl (ZMod.natCast_zmod_val x₁))⟩
        · exact ⟨ZMod.val_lt x₂, (hmem_iff x₂.val (mem_range.mpr (ZMod.val_lt x₂))).mpr (Or.inr (ZMod.natCast_zmod_val x₂))⟩
    rw [hset_eq]
    have hEq_iff : x₁.val = x₂.val ↔ p ∣ n := by
      have hval : x₁.val = x₂.val ↔ x₁ = x₂ :=
        ⟨fun h => by rw [← ZMod.natCast_zmod_val x₁, ← ZMod.natCast_zmod_val x₂, h], congrArg ZMod.val⟩
      rw [hval, ← ZMod.natCast_eq_zero_iff n p]
      have hrelZ : (a : ZMod p) * (r₀ : ZMod p) + (b : ZMod p) * (q₀ : ZMod p) = (n : ZMod p) := by
        rw [← hrel]; push_cast; rfl
      rw [← hrelZ]
      unfold x₁ x₂
      constructor
      · intro h
        have h' : -((r₀ : ZMod p) * (a : ZMod p)) = (q₀ : ZMod p) * (b : ZMod p) := by
          field_simp [ha0, hb0] at h; linear_combination h
        linear_combination -h'
      · intro h
        field_simp [ha0, hb0]
        linear_combination -h
    by_cases hpn : p ∣ n
    · rw [ite_eq_left hpn, hEq_iff.mpr hpn]; simp
    · rw [ite_eq_right hpn, Finset.card_pair (mt hEq_iff.mp hpn)]

/-- Helper: inject coprime solutions of `a*p + b*q = n` into sifted `t ∈ Icc 0 (n / (a*b))`. -/
lemma coprime_solutions_card_le_sifted (n a b r₀ q₀ D : ℕ)
    (hDn : D ^ 2 ≤ n) (hcop : Nat.Coprime a b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hr₀ : r₀ < b) (hrel : a * r₀ + b * q₀ = n) :
    let P₂ := (Finset.Icc 3 D).filter (fun p => p.Prime ∧ ¬ p ∣ a * b)
    let hitP : ℕ → ℕ → Prop := fun t p =>
      (p : ℤ) ∣ ((r₀ : ℤ) + (b : ℤ) * (t : ℤ)) ∨ (p : ℤ) ∣ ((q₀ : ℤ) - (a : ℤ) * (t : ℤ))
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun pq =>
      a * pq.1 + b * pq.2 = n ∧ pq.1.Prime ∧ pq.2.Prime ∧ n < pq.1 ^ 2 ∧ n < pq.2 ^ 2)).card ≤
    ((Finset.Icc 0 (n / (a * b))).filter (fun t => ∀ p ∈ P₂, ¬ hitP t p)).card := by
  intro P₂ hitP
  have hmod_unique : ∀ p q : ℕ, a * p + b * q = n → p % b = r₀ := by
    intro p q heq
    have h1 : a * p ≡ a * r₀ [MOD b] := by
      have : a * p + b * q = a * r₀ + b * q₀ := heq.trans hrel.symm
      rw [Nat.ModEq]
      have hL : (a * p + b * q) % b = (a * p) % b := by rw [Nat.add_mul_mod_self_left]
      have hR : (a * r₀ + b * q₀) % b = (a * r₀) % b := by rw [Nat.add_mul_mod_self_left]
      rw [← hL, ← hR, this]
    have h2 := Nat.ModEq.cancel_left_of_coprime hcop.symm h1
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hr₀] at h2
  have hreconstruct : ∀ p : ℕ, p % b = r₀ → r₀ + b * ((p - r₀) / b) = p := by
    intro p hmod
    have h1 := Nat.mod_add_div p b
    have h2 : p - r₀ = b * (p / b) := by omega
    rw [h2, Nat.mul_div_cancel_left _ hb]
    omega
  refine Finset.card_le_card_of_injOn (fun pq => (pq.1 - r₀) / b) ?_ ?_
  · rintro ⟨p, q⟩ hpq
    obtain ⟨_, heq, hp_pr, hq_pr, hpn, hqn⟩ := mem_filter.mp (Finset.mem_coe.mp hpq)
    dsimp only at *
    let t := (p - r₀) / b
    have hpt : r₀ + b * t = p := hreconstruct p (hmod_unique p q heq)
    have hqt : q + a * t = q₀ := by
      have h1 : b * (q + a * t) = b * q₀ := by
        have hmul1 : a * r₀ + a * (b * t) + b * q = a * r₀ + b * q₀ := by
          calc a * r₀ + a * (b * t) + b * q = a * (r₀ + b * t) + b * q := by ring
            _ = a * p + b * q := by rw [hpt]
            _ = n := heq
            _ = a * r₀ + b * q₀ := hrel.symm
        have hmul2 : b * (q + a * t) = a * (b * t) + b * q := by ring
        omega
      exact mul_left_cancel₀ (by omega : b ≠ 0) h1
    have ht_le : t ≤ n / (a * b) := by
      have h1 : a * b * t ≤ n := by
        calc a * b * t ≤ a * (r₀ + b * t) := by nlinarith
          _ = a * p := by rw [hpt]
          _ ≤ n := by omega
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos ha hb)).mpr (by linarith)
    refine Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, ht_le⟩, fun l hl hhit => ?_⟩)
    have hl_pr : l.Prime := (mem_filter.mp hl).2.1
    have hl_le_D : l ≤ D := (mem_Icc.mp (mem_filter.mp hl).1).2
    have hl_lt_p : l < p := by
      have : l ^ 2 ≤ n := (Nat.pow_le_pow_left hl_le_D 2).trans hDn
      nlinarith
    have hl_lt_q : l < q := by
      have : l ^ 2 ≤ n := (Nat.pow_le_pow_left hl_le_D 2).trans hDn
      nlinarith
    rcases hhit with h1 | h2
    · have h1' : (l : ℤ) ∣ (p : ℤ) := by
        have : (r₀ : ℤ) + (b : ℤ) * (t : ℤ) = (p : ℤ) := by exact_mod_cast hpt
        rwa [this] at h1
      exact hl_lt_p.ne ((Nat.prime_dvd_prime_iff_eq hl_pr hp_pr).mp (Int.ofNat_dvd.mp h1'))
    · have h2' : (l : ℤ) ∣ (q : ℤ) := by
        have : (q₀ : ℤ) - (a : ℤ) * (t : ℤ) = (q : ℤ) := by
          have : (q : ℤ) + (a : ℤ) * (t : ℤ) = (q₀ : ℤ) := by exact_mod_cast hqt
          linarith
        rwa [this] at h2
      exact hl_lt_q.ne ((Nat.prime_dvd_prime_iff_eq hl_pr hq_pr).mp (Int.ofNat_dvd.mp h2'))
  · rintro ⟨p₁, q₁⟩ hpq₁ ⟨p₂, q₂⟩ hpq₂ heq_t
    dsimp only at heq_t
    have heq1 : a * p₁ + b * q₁ = n := (mem_filter.mp (Finset.mem_coe.mp hpq₁)).2.1
    have heq2 : a * p₂ + b * q₂ = n := (mem_filter.mp (Finset.mem_coe.mp hpq₂)).2.1
    have hp1 := hreconstruct p₁ (hmod_unique p₁ q₁ heq1)
    have hp2 := hreconstruct p₂ (hmod_unique p₂ q₂ heq2)
    have hp_eq : p₁ = p₂ := by rw [← hp1, ← hp2, heq_t]
    subst hp_eq
    have hq_eq : q₁ = q₂ := mul_left_cancel₀ (by omega : b ≠ 0) (by omega)
    exact Prod.ext rfl hq_eq

/-- Helper: remainder bound for 2D linear sieve. -/
lemma linear_sieve_rem (a b r₀ q₀ n X₀ D : ℕ) (hrel : a * r₀ + b * q₀ = n)
    (P₂ : Finset ℕ) (hP₂ : ∀ p ∈ P₂, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ a * b)
    (d : ℕ) (hd : d ∣ prodP P₂) (hdle : d ≤ D * D) :
    let hitP : ℕ → ℕ → Prop := fun t p =>
      (p : ℤ) ∣ ((r₀ : ℤ) + (b : ℤ) * (t : ℤ)) ∨ (p : ℤ) ∣ ((q₀ : ℤ) - (a : ℤ) * (t : ℤ))
    let g₂ : ℕ → ℝ := fun p => if p ∣ n then 1 / (p : ℝ) else 2 / (p : ℝ)
    |(((Finset.Icc 0 X₀).filter (fun t => ∀ p ∈ d.primeFactors, hitP t p)).card : ℝ) -
      ((X₀ : ℝ) + 1) * gm g₂ d| ≤ (D : ℝ) ^ 2 := by
  intro hitP g₂
  have hP₂' : ∀ p ∈ P₂, p.Prime := fun p hp => (hP₂ p hp).1
  have hdpos : 0 < d := pos_of_dvd_prodP hP₂' hd
  let A := Finset.Icc 0 X₀
  let badRes := (Finset.range d).filter (fun c : ℕ => ∀ p ∈ d.primeFactors, hitP c p)
  have hhit_mod : ∀ t : ℕ, (∀ p ∈ d.primeFactors, hitP t p) ↔ (t % d) ∈ badRes := by
    intro t
    simp only [badRes, mem_filter, mem_range, Nat.mod_lt t hdpos, true_and]
    refine forall₂_congr fun p hp => ?_
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    exact lin_hit_mod_congr a b r₀ q₀ p t (t % d) (Nat.mod_mod_of_dvd t hpd).symm
  have hfib : ((A.filter (fun t => ∀ p ∈ d.primeFactors, hitP t p)).card : ℝ) =
      ∑ c ∈ badRes, ((A.filter (fun t => t % d = c)).card : ℝ) := by
    have h1 : A.filter (fun t => ∀ p ∈ d.primeFactors, hitP t p) =
        A.filter (fun t => t % d ∈ badRes) := by
      ext t; simp only [mem_filter]; exact and_congr_right fun _ => hhit_mod t
    rw [h1, ← Nat.cast_sum]
    congr 1
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (fun t ht => (mem_filter.mp ht).2)]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.card_eq_sum_ones]
    congr 1
    ext t
    simp only [mem_filter]
    exact ⟨fun ⟨⟨htA, _⟩, htc⟩ => ⟨htA, htc⟩, fun ⟨htA, htc⟩ => ⟨⟨htA, htc ▸ hc⟩, htc⟩⟩
  have hcrt := crt_bad_residues_card a b r₀ q₀ n hrel P₂ hP₂ d hd
  have hAcard : (A.card : ℝ) = (X₀ : ℝ) + 1 := by simp [A]
  have hmain_eq : ((X₀ : ℝ) + 1) * gm g₂ d = ∑ c ∈ badRes, ((A.card : ℝ) / (d : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, hAcard]
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
    change ((X₀ : ℝ) + 1) * gm g₂ d = (badRes.card : ℝ) * (((X₀ : ℝ) + 1) / (d : ℝ))
    have hbad_eq : (badRes.card : ℝ) = (d : ℝ) * gm g₂ d := hcrt
    rw [hbad_eq]
    field_simp [hd0]
  rw [hfib, hmain_eq, ← Finset.sum_sub_distrib]
  calc |∑ c ∈ badRes, (((A.filter (fun t => t % d = c)).card : ℝ) - (A.card : ℝ) / (d : ℝ))|
      ≤ ∑ c ∈ badRes, |((A.filter (fun t => t % d = c)).card : ℝ) - (A.card : ℝ) / (d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ badRes, (1 : ℝ) :=
        Finset.sum_le_sum fun c hc => card_Icc_mod_eq 0 X₀ d c hdpos (mem_range.mp (mem_filter.mp hc).1)
    _ = (badRes.card : ℝ) := by simp
    _ ≤ (d : ℝ) := by
        have : badRes.card ≤ d := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
        exact_mod_cast this
    _ ≤ (D : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hdle

lemma prime_pair_coprime_bound (n a b D : ℕ) (σ : ℝ)
    (hD : 1 ≤ D) (hDn : D ^ 2 ≤ n) (hcop : Nat.Coprime a b)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab_lt : a * b ≤ n)
    (hB₁_bound : (∏ p ∈ (Finset.Icc 1 D).filter (fun p => p.Prime ∧ (p = 2 ∨ p ∣ a * b)),
        (p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤ 103)
    (hB₂_bound : (∏ p ∈ ((Finset.Icc 3 D).filter (fun p => p.Prime ∧ ¬ p ∣ a * b)).filter (fun p => p ∣ n),
        (p : ℝ) / ((p : ℝ) - 1)) ≤ σ)
    (hσ_pos : 0 < σ) :
    (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun pq =>
      a * pq.1 + b * pq.2 = n ∧ pq.1.Prime ∧ pq.2.Prime ∧ n < pq.1 ^ 2 ∧ n < pq.2 ^ 2)).card : ℝ) ≤
      103 * σ * (((n / (a * b) : ℕ) : ℝ) + 1) / (Real.log ((Nat.sqrt D : ℝ) + 1)) ^ 2 + (D : ℝ) ^ 4 := by
  let S_pq := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun pq =>
    a * pq.1 + b * pq.2 = n ∧ pq.1.Prime ∧ pq.2.Prime ∧ n < pq.1 ^ 2 ∧ n < pq.2 ^ 2)
  change (S_pq.card : ℝ) ≤ _
  by_cases hemp : S_pq = ∅
  · rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨⟨p₀, q₀'⟩, hpq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  have hrel₀ : a * p₀ + b * q₀' = n := (mem_filter.mp hpq₀).2.1
  let r₀ := p₀ % b
  have hr₀_lt : r₀ < b := Nat.mod_lt p₀ hb
  have hdvd_b : b ∣ n - a * r₀ := by
    have h1 : a * r₀ ≤ a * p₀ := Nat.mul_le_mul_left a (Nat.mod_le p₀ b)
    have h2 : a * p₀ ≤ n := by omega
    have h3 : n - a * r₀ = b * q₀' + a * (p₀ - r₀) := by
      have : a * p₀ = a * r₀ + a * (p₀ - r₀) := by rw [← mul_add, Nat.add_sub_of_le (Nat.mod_le p₀ b)]
      omega
    rw [h3]
    refine dvd_add (dvd_mul_right b q₀') (dvd_mul_of_dvd_right ?_ a)
    exact ⟨p₀ / b, by have := Nat.mod_add_div p₀ b; unfold r₀; omega⟩
  let q₀ := (n - a * r₀) / b
  have hrel : a * r₀ + b * q₀ = n := by
    have h1 : a * r₀ ≤ n := (Nat.mul_le_mul_left a hr₀_lt.le).trans hab_lt
    have h2 : b * q₀ = n - a * r₀ := Nat.mul_div_cancel' hdvd_b
    omega
  let X₀ := n / (a * b)
  let P₂ := (Finset.Icc 3 D).filter (fun p => p.Prime ∧ ¬ p ∣ a * b)
  have hP₂_full : ∀ p ∈ P₂, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ a * b := fun p hp =>
    ⟨(mem_filter.mp hp).2.1, (mem_Icc.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2.2⟩
  have hP₂ : ∀ p ∈ P₂, p.Prime := fun p hp => (hP₂_full p hp).1
  let hitP : ℕ → ℕ → Prop := fun t p =>
    (p : ℤ) ∣ ((r₀ : ℤ) + (b : ℤ) * (t : ℤ)) ∨ (p : ℤ) ∣ ((q₀ : ℤ) - (a : ℤ) * (t : ℤ))
  have hcard_le := coprime_solutions_card_le_sifted n a b r₀ q₀ D hDn hcop ha hb hr₀_lt hrel
  let g₂ : ℕ → ℝ := fun p => if p ∣ n then 1 / (p : ℝ) else 2 / (p : ℝ)
  have hg0 : ∀ p ∈ P₂, 0 < g₂ p := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast (hP₂ p hp).pos
    dsimp only [g₂]; split_ifs <;> positivity
  have hg1 : ∀ p ∈ P₂, g₂ p < 1 := fun p hp => by
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (hP₂_full p hp).2.1
    dsimp only [g₂]
    split_ifs
    · rw [div_lt_one (by linarith)]; linarith
    · rw [div_lt_one (by linarith)]; linarith
  have hsel := selberg_upper_bound (Finset.Icc 0 X₀) P₂ D hP₂ hD g₂ hg0 hg1 hitP
    ((X₀ : ℝ) + 1) ((D : ℝ) ^ 2) (by positivity) (by positivity)
    (fun d hd hdle => by convert linear_sieve_rem a b r₀ q₀ n X₀ D hrel P₂ hP₂_full d hd hdle)
  let G₂ : ℝ := ∑ e ∈ sieveSet P₂ D, hm g₂ e
  have hG2 : (Real.log ((Nat.sqrt D : ℝ) + 1)) ^ 2 ≤
      (∏ p ∈ (Finset.Icc 1 D).filter (fun p => p.Prime ∧ (p = 2 ∨ p ∣ a * b)),
        (p : ℝ) / ((p : ℝ) - 1)) ^ 2 *
      (∏ p ∈ P₂.filter (fun p => p ∣ n), (p : ℝ) / ((p : ℝ) - 1)) * G₂ := by
    convert G2_lower D n (a * b)
  have hG2_pos : 0 < G₂ := by
    have hhm1 : hm g₂ 1 = 1 := by simp [hm]
    have hle : hm g₂ 1 ≤ G₂ := Finset.single_le_sum
      (fun e he => (hm_pos hP₂ hg0 hg1 (mem_filter.mp he).2).le) (one_mem_sieveSet hD)
    linarith
  have hB_prod :
      (∏ p ∈ (Finset.Icc 1 D).filter (fun p => p.Prime ∧ (p = 2 ∨ p ∣ a * b)),
        (p : ℝ) / ((p : ℝ) - 1)) ^ 2 *
      (∏ p ∈ P₂.filter (fun p => p ∣ n), (p : ℝ) / ((p : ℝ) - 1)) ≤ 103 * σ := by
    refine mul_le_mul hB₁_bound hB₂_bound ?_ (by positivity)
    refine Finset.prod_nonneg fun p hp => ?_
    have : (1 : ℝ) < p := by exact_mod_cast (hP₂ p (mem_filter.mp hp).1).one_lt
    exact div_nonneg (by positivity) (by linarith)
  have hlog_pos : 0 < (Real.log ((Nat.sqrt D : ℝ) + 1)) ^ 2 := by
    have hsq1 : 1 ≤ Nat.sqrt D := Nat.le_sqrt.mpr (by omega)
    have h1 : (1 : ℝ) < (Nat.sqrt D : ℝ) + 1 := by
      have : (1 : ℝ) ≤ Nat.sqrt D := by exact_mod_cast hsq1
      linarith
    exact sq_pos_of_pos (Real.log_pos h1)
  have hG2_lb : (Real.log ((Nat.sqrt D : ℝ) + 1)) ^ 2 / (103 * σ) ≤ G₂ := by
    rw [div_le_iff₀ (by positivity)]
    exact hG2.trans ((mul_le_mul_of_nonneg_right hB_prod hG2_pos.le).trans_eq (mul_comm _ G₂))
  have hmain_le : ((X₀ : ℝ) + 1) / G₂ ≤
      103 * σ * ((X₀ : ℝ) + 1) / (Real.log ((Nat.sqrt D : ℝ) + 1)) ^ 2 := by
    rw [div_le_div_iff₀ hG2_pos hlog_pos]
    have h1 := mul_le_mul_of_nonneg_left hG2_lb (by positivity : (0 : ℝ) ≤ ((X₀ : ℝ) + 1) * (103 * σ))
    have h2 : ((X₀ : ℝ) + 1) * (103 * σ) * ((Real.log ((Nat.sqrt D : ℝ) + 1)) ^ 2 / (103 * σ)) =
        ((X₀ : ℝ) + 1) * (Real.log ((Nat.sqrt D : ℝ) + 1)) ^ 2 := by
      field_simp [hσ_pos.ne']
    rw [h2] at h1
    linarith
  have hD4 : (D : ℝ) ^ 2 * (D : ℝ) ^ 2 = (D : ℝ) ^ 4 := by ring
  have hsel' : (((Finset.Icc 0 X₀).filter (fun t => ∀ p ∈ P₂, ¬ hitP t p)).card : ℝ) ≤
      ((X₀ : ℝ) + 1) / G₂ + (D : ℝ) ^ 2 * (D : ℝ) ^ 2 := by
    convert hsel
  have hcard_r : (S_pq.card : ℝ) ≤
      (((Finset.Icc 0 X₀).filter (fun t => ∀ p ∈ P₂, ¬ hitP t p)).card : ℝ) := by
    exact_mod_cast hcard_le
  calc (S_pq.card : ℝ) ≤ (((Finset.Icc 0 X₀).filter (fun t => ∀ p ∈ P₂, ¬ hitP t p)).card : ℝ) := hcard_r
    _ ≤ ((X₀ : ℝ) + 1) / G₂ + (D : ℝ) ^ 2 * (D : ℝ) ^ 2 := hsel'
    _ ≤ 103 * σ * ((X₀ : ℝ) + 1) / (Real.log ((Nat.sqrt D : ℝ) + 1)) ^ 2 + (D : ℝ) ^ 4 := by
        rw [hD4]; linarith


end
end Ep03Aux
