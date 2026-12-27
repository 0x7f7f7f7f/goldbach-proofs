import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.UnitOrders

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from UnitPrimes and BandsReal in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
The three-generator seven-step walk, with the second and third occurrences
of a generator using the same label up to a prescribed multiplier.
-/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Covers

open Fejer

variable {G H : Type} [AddCommGroup G] [CommGroup H]

abbrev Draw (H : Type) := Fin 3 → H

def allow (q : Expo →* H) (f : Fin 7 → H) : Prop :=
  ∃ u v w : H,
    f = ![u, v, q turn * u, w, q (Fejer.flip * grow) * u, q Fejer.flip * v, q Fejer.flip * w]

def axis : Fin 7 → Fin 3 := ![0,1,0,2,0,1,2]

def twist (q : Expo →* H) : Fin 7 → H :=
  ![1,1,q turn,1,q (Fejer.flip * grow),q Fejer.flip,q Fejer.flip]

def index (q : Expo →* H) (a : Draw H) (j : Fin 7) : H := twist q j * a (axis j)

lemma index_allow (q : Expo →* H) (a : Draw H) : allow q (index q a) := by
  refine ⟨a 0, a 1, a 2, ?_⟩
  funext j
  fin_cases j <;> simp [index, twist, axis]

/-- A walk started at zero. For the cubic unit lattice, the step indexed by
`grow` is the sum of the unit step and the step indexed by `turn`. -/
def offset (q : Expo →* H) (u : H → G) (a : Draw H) : Fin 7 → G :=
  ![0, u (a 0), u (a 0) + u (a 1), u (q grow * a 0) + u (a 1),
    u (q grow * a 0) + u (a 1) + u (a 2), u (a 1) + u (a 2), u (a 2)]

structure Step (q : Expo →* H) (u : H → G) : Prop where
  grow_add : ∀ h, u (q grow * h) = u h + u (q turn * h)
  flip_neg : ∀ h, u (q Fejer.flip * h) = -u h

def path (q : Expo →* H) (u : H → G) (c : G × Draw H) (j : Fin 7) : G × H :=
  (c.1 + offset q u c.2 j, index q c.2 j)

lemma Step.move {q : Expo →* H} {u : H → G} (h : Step q u)
    (c : G × Draw H) (j : Fin 7) :
    (path q u c j).1 + u (path q u c j).2 = (path q u c (j+1)).1 := by
  fin_cases j <;>
    norm_num [path, offset, index, axis, twist, map_mul, mul_assoc, h.flip_neg, h.grow_add] <;>
    abel

end NineCM.Covers

end
end

section

section
/-!
Finite counting identities used for sampling and for passage to product
residue fields.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Covers

def hit (p : Prop) : ℝ := if p then 1 else 0

lemma hit_yes {p : Prop} (h : p) : hit p = 1 := ite_eq_left h

lemma hit_no {p : Prop} (h : ¬p) : hit p = 0 := ite_eq_right h

lemma hit_nonneg (p : Prop) : 0 ≤ hit p := by unfold hit; split <;> norm_num

lemma hit_le_one (p : Prop) : hit p ≤ 1 := by unfold hit; split <;> norm_num

lemma hit_and (p q : Prop) : hit (p ∧ q) = hit p * hit q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hit,hp,hq]

lemma hit_mul (p : Prop) (r : ℝ) [Decidable p] : hit p * r = if p then r else 0 := by
  by_cases hp : p <;> simp [hit,hp]

lemma hit_mono {p q : Prop} (hpq : p → q) : hit p ≤ hit q := by
  by_cases hp : p
  · rw [hit_yes hp, hit_yes (hpq hp)]
  · rw [hit_no hp]
    exact hit_nonneg _

variable {A B : Type*} [Fintype A] [Fintype B]

lemma mean_prod (f : A × B → ℝ) :
    (𝔼 z, f z) = 𝔼 a, 𝔼 b, f (a,b) := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, ← sum_div]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

lemma mean_hit_eq [DecidableEq A] (a : A) (f : A → ℝ) :
    (𝔼 x : A, hit (x = a) * f x) = f a / (Fintype.card A : ℝ) := by
  simp only [hit_mul, expect_eq_sum_div_card, card_univ, sum_ite_eq', mem_univ, ite_true]

lemma mean_hit_eq_const (a : A) :
    (𝔼 x : A, hit (x = a)) = (Fintype.card A : ℝ)⁻¹ := by
  simpa using mean_hit_eq a (fun _ => (1:ℝ))

lemma mean_sum (f : A → ℝ) :
    ∑ a, f a = (Fintype.card A : ℝ) * 𝔼 a, f a := by
  rcases isEmpty_or_nonempty A with h|h
  · simp [Fintype.card_eq_zero]
  rw [expect_eq_sum_div_card, card_univ, mul_div_cancel₀ _ (by positivity)]

lemma sum_hit (s : Finset A) :
    (∑ a : A, hit (a ∈ s)) = (s.card : ℝ) := by
  rw [← sum_subset (subset_univ s) (f := fun a => hit (a ∈ s))
    (fun a _ ha => hit_no ha)]
  rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun _ ha => hit_yes ha)]
  simp

lemma mean_hit (s : Finset A) :
    (𝔼 a : A, hit (a ∈ s)) = (s.card : ℝ) / Fintype.card A := by
  rw [expect_eq_sum_div_card, sum_hit, card_univ]

lemma hit_all (p : A → Prop) : hit (∀ a, p a) = ∏ a, hit (p a) := by
  by_cases h : ∀ a, p a
  · rw [hit_yes h, prod_eq_one (fun a _ => hit_yes (h a))]
  rw [hit_no h]
  obtain ⟨a,ha⟩ := not_forall.mp h
  exact (prod_eq_zero (mem_univ a) (hit_no ha)).symm

lemma mean_hit_any (p : A → B → Prop) :
    (𝔼 b, hit (∃ a, p a b)) ≤ ∑ a, 𝔼 b, hit (p a b) := by
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro b _
  by_cases hb : ∃ a, p a b
  · rw [hit_yes hb]
    obtain ⟨a,ha⟩ := hb
    rw [← hit_yes ha]
    exact single_le_sum (f := fun a => hit (p a b)) (fun _ _ => hit_nonneg _) (mem_univ a)
  rw [hit_no hb]
  exact sum_nonneg fun _ _ => hit_nonneg _

end NineCM.Covers
end
end

section
/-!
Counting admissible translates of finite patterns by reduction to the product
of residue fields. The original finite quotient may have nilpotents.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Covers
open Fejer NineCM.Field Orders

section Hom
variable {A B : Type} [Fintype A]

lemma mean_add_image [AddGroup A] [AddGroup B] [Fintype B] (f : A →+ B)
    (hf : Function.Surjective f) (g : B → ℝ) :
    (𝔼 a, g (f a)) = 𝔼 b, g b := by
  have h (b : B) : (𝔼 a, g (b + f a)) = 𝔼 a, g (f a) := by
    obtain ⟨x,rfl⟩ := hf b
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun a => by simp
  have k (a : A) : (𝔼 b, g (b + f a)) = 𝔼 b, g b :=
    Fintype.expect_equiv (Equiv.addRight (f a)) _ _ fun _ => rfl
  calc
    _ = 𝔼 b, 𝔼 a, g (b + f a) := by simp only [h, Fintype.expect_const]
    _ = _ := by rw [expect_comm]; simp only [k, Fintype.expect_const]

end Hom

def accepts {G I : Type} [AddCommGroup G] (S : Finset G) (x : G) (b : I → G) : Prop :=
  ∀ i, x + b i ∈ S

section Count

variable {P I G : Type} [Fintype P] [DecidableEq P] {F : P → Type}
  [∀ p, Fintype (F p)] [Fintype G] [Fintype I]

lemma mean_pi (f : ∀ p, F p → ℝ) :
    (𝔼 x : ∀ p, F p, ∏ p, f p (x p)) = ∏ p, 𝔼 y, f p y := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_pi, Nat.cast_prod,
    prod_div_distrib, Fintype.prod_sum f]

def excluded {V : Type} (b : I → V) : ℕ := Nat.card (Set.range b)

lemma excluded_le {V : Type} (b : I → V) : excluded b ≤ Fintype.card I := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective

omit [Fintype I] in
lemma excluded_le_space (b : I → G) : excluded b ≤ Nat.card G :=
  Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun x => x ∈ Set.range b))

lemma excluded_eq {V : Type} {b : I → V} (h : Function.Injective b) :
    excluded b = Fintype.card I := by
  rw [excluded, Nat.card_range_of_injective h, Nat.card_eq_fintype_card]

lemma avoid_mean [AddCommGroup G] (b : I → G) :
    (𝔼 x : G, hit (∀ i, x + b i ≠ 0)) = 1 - (excluded b : ℝ) / Nat.card G := by
  let s := univ.image b
  have he (x : G) : hit (∀ i, x + b i ≠ 0) = 1 - hit (-x ∈ s) := by
    by_cases hx : -x ∈ s
    · obtain ⟨i,_,hi⟩ := mem_image.mp hx
      rw [hit_yes hx, sub_self, hit_no (fun h => h i (by rw [hi,add_neg_cancel]))]
    rw [hit_no hx, sub_zero]
    apply hit_yes
    exact fun i hi => hx (mem_image.mpr ⟨i,mem_univ i,eq_neg_of_add_eq_zero_right hi⟩)
  have hc : s.card = excluded b := by
    have hr : (s : Set G) = Set.range b := by simp [s]
    rw [excluded, ← hr]
    simp
  simp only [he, expect_sub_distrib, Fintype.expect_const]
  rw [Fintype.expect_equiv (Equiv.neg G) (fun i => hit (-i ∈ s)) (fun x => hit (x ∈ s))
      (fun _ => rfl), mean_hit, hc, Nat.card_eq_fintype_card]

lemma acceptance [AddCommGroup G] [∀ p, AddCommGroup (F p)] (S : Finset G)
    (red : ∀ p, G →+ F p) (onto : Function.Surjective (fun x p => red p x))
    (mem : ∀ x, x ∈ S ↔ ∀ p, red p x ≠ 0) (b : I → G) :
    (𝔼 x, hit (accepts S x b)) =
      ∏ p, (1 - (excluded (fun i => red p (b i)) : ℝ) / Nat.card (F p)) := by
  let proj := AddMonoidHom.pi red
  let f := fun p (y : F p) => hit (∀ i, y + red p (b i) ≠ 0)
  have h (x : G) : hit (accepts S x b) = ∏ p, f p (proj x p) := by
    unfold f
    rw [← hit_all]
    congr 1
    simp only [accepts, mem, map_add, proj, AddMonoidHom.pi_apply]
    exact propext forall_comm
  simp only [h]
  rw [mean_add_image proj onto (fun y => ∏ p, f p (y p)), mean_pi]
  exact prod_congr rfl fun p _ => avoid_mean _

end Count

variable {G H : Type} [AddCommGroup G] [CommGroup H]

structure Frame (A : Finset (Ideal O)) (S : Finset G) (q : Expo →* H) (u : H → G)
    (z : O) where
  prime : ∀ I ∈ A, Prime I
  size : ∀ I ∈ A, 3 ≤ I.absNorm
  red : ∀ I : Ideal O, G →+ (O ⧸ I)
  onto : Function.Surjective (fun x => fun I : ↥A => red I.1 x)
  mem : ∀ x, x ∈ S ↔ ∀ I ∈ A, red I x ≠ 0
  label : ∀ I : Ideal O, H →* (O ⧸ I)ˣ
  acts : ∀ I ∈ A, ∀ h, red I (u h) = Ideal.Quotient.mk I z * (label I h : O ⧸ I)
  agrees : ∀ I ∈ A, ∀ b, label I (q b) = residueUnit I b
  full : Function.Surjective q
  step : Step q u

variable {A : Finset (Ideal O)} {S : Finset G} {q : Expo →* H} {u : H → G}
  {z : O} (d : Frame A S q u z)

def prob {J V : Type} (b : J → V) : ℝ := 1 - (excluded b : ℝ) / Nat.card V

lemma quotient_norm (I : Ideal O) : Nat.card (O ⧸ I) = I.absNorm := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

include d in
lemma Frame.prob_nonneg {J : Type} {I : Ideal O} (hI : I ∈ A) (b : J → O ⧸ I) :
    0 ≤ prob b := by
  have hn : (0 : ℝ) < Nat.card (O ⧸ I) := by
    rw [quotient_norm]
    exact_mod_cast (by have := d.size _ hI; omega : 0 < I.absNorm)
  let _ := Ideal.finiteQuotientOfFreeOfNeBot I (d.prime I hI).ne_zero
  let _ := Fintype.ofFinite (O ⧸ I)
  have hc := excluded_le_space b
  exact sub_nonneg.mpr ((div_le_one hn).mpr (by exact_mod_cast hc))

lemma Frame.mean [Fintype G] {J : Type} [Fintype J] (b : J → G) :
    (𝔼 x, hit (accepts S x b)) =
      ∏ I ∈ A, prob (fun j => d.red I (b j)) := by
  let _ : ∀ I : ↥A, Finite (O ⧸ I.1) :=
    fun I => Ideal.finiteQuotientOfFreeOfNeBot I.1 (d.prime _ I.2).ne_zero
  let _ : ∀ I : ↥A, Fintype (O ⧸ I.1) := fun I => Fintype.ofFinite _
  rw [← prod_coe_sort]
  exact acceptance (F := fun I : ↥A => O ⧸ I.1) S (fun I => d.red I.1) d.onto
    (fun x => (d.mem x).trans (by simp)) b

def density [Fintype G] (S : Finset G) : ℝ := (S.card : ℝ) / Fintype.card G

def cleanFactor (I : Ideal O) : ℝ := 1 - 1 / (I.absNorm : ℝ)

include d in
lemma Frame.density_eq [Fintype G] :
    density S = ∏ I ∈ A, cleanFactor I := by
  have h := d.mean (fun _ : Unit => (0:G))
  have he (x : G) : accepts S x (fun _ : Unit => (0:G)) ↔ x ∈ S := by simp [accepts]
  simp only [he, mean_hit] at h
  rw [density,h]
  refine prod_congr rfl fun I _ => ?_
  unfold prob cleanFactor
  rw [excluded_eq (fun a b _ => Subsingleton.elim a b), quotient_norm]
  simp

def squareCost : ℝ := 6 * ∑' n : ℕ, 1 / (n : ℝ)^2
def segment (u : H → G) (h : H) : Fin 2 → G := ![0, u h]
variable [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]

omit [DecidableEq H] in
lemma degree_mean (S : Finset G) (u : H → G) :
    Net.degree S u =
      (Fintype.card G:ℝ) * 𝔼 h, 𝔼 x, hit (accepts S x (segment u h)) := by
  have he (c : G × H) : c ∈ Net.edges S u ↔ accepts S c.1 (segment u c.2) := by
    simp [Net.mem_edges, accepts, segment, Fin.forall_fin_two]
  have hm := mean_hit (Net.edges S u)
  rw [mean_prod, expect_comm] at hm
  simp only [he] at hm
  rw [hm, Net.degree, Fintype.card_prod, Nat.cast_mul]
  field_simp

lemma lower_two {P e : ℝ} (hP : 3 ≤ P) (he : e ≤ 2) :
    (1 - 1 / P)^2 ≤ (1 - e/P) * Real.exp (3 * (1/P^2)) := by
  have hp : 0 < P := by linarith
  have h : 1/3 ≤ 1 - e/P := by field_simp; linarith
  have h' : 1 - 2/P ≤ 1 - e/P := by gcongr
  calc
    _ = 1 - 2/P + 1/P^2 := by ring
    _ ≤ (1 - e/P) + (1 - e/P)*(3*(1/P^2)) := by
      have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ 3*(1/P^2) by positivity)
      exact add_le_add h' (by linarith only [h₁])
    _ = (1 - e/P)*(3*(1/P^2)+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)

omit [Fintype H] [DecidableEq G] [DecidableEq H] in
include d in
lemma Frame.two_points (h : H) :
    (density S)^2 / Real.exp (3 * squareCost) ≤ 𝔼 x, hit (accepts S x (segment u h)) := by
  rw [d.mean, d.density_eq, ← prod_pow, div_le_iff₀ (Real.exp_pos _)]
  have he : Real.exp (∑ I ∈ A, 3 * (1/(I.absNorm:ℝ)^2)) ≤
      Real.exp (3 * squareCost) := by
    rw [← mul_sum]
    exact Real.exp_monotone (mul_le_mul_of_nonneg_left (Sieve.prime_weight_inv_sq d.prime)
      (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (prod_nonneg fun _ hI => d.prob_nonneg hI _))
  rw [Real.exp_sum, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) ?_
  intro I hI
  unfold cleanFactor prob
  rw [quotient_norm]
  apply lower_two (by exact_mod_cast d.size I hI)
  exact_mod_cast (show excluded (fun k => d.red I (segment u h k)) ≤ 2 by
    simpa using excluded_le (fun k => d.red I (segment u h k)))

include d in
omit [DecidableEq H] in
theorem Frame.degree_ge :
    (Real.exp (3 * squareCost))⁻¹ * Fintype.card G * (density S)^2 ≤ Net.degree S u := by
  rw [degree_mean]
  have hh := expect_le_expect (s := (univ : Finset H)) (fun h _ => d.two_points h)
  rw [Fintype.expect_const] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Fintype.card G)))
  exact le_of_eq (by ring)

end NineCM.Covers
end
end

section
/-!
Units mod `M` can be tested in one copy of each residue field over `M`,
even at ramified primes and without assuming `M` squarefree.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Covers
open Fejer NineCM.Field Orders
open Supply (modulus phiK)

variable {M : ℕ} {I : Ideal O}

lemma above_le (hM : 0 < M) (hI : I ∈ primesAbove M) : modulus M ≤ I :=
  (Ideal.span_singleton_le_iff_mem I).mpr ((mem_primesAbove hM).mp hI).2

lemma above_prime (hM : 0 < M) (hI : I ∈ primesAbove M) : Prime I := by
  have h₀ : I ≠ ⊥ := fun h => Supply.modulus_ne hM (le_bot_iff.mp (h ▸ above_le hM hI))
  exact Ideal.prime_of_isPrime h₀ ((mem_primesAbove hM).mp hI).1

def project (M : ℕ) (I : Ideal O) : Residue.Ring M →+ (O ⧸ I) :=
  if h : modulus M ≤ I then (Ideal.Quotient.factor h).toAddMonoidHom else 0

lemma project_eq (hM : 0 < M) (hI : I ∈ primesAbove M) (x : Residue.Ring M) :
    project M I x = Ideal.Quotient.factor (above_le hM hI) x := by
  rw [project, dite_eq_left (above_le hM hI)]
  rfl

lemma project_mk (hM : 0 < M) (hI : I ∈ primesAbove M) (x : O) :
    project M I (Ideal.Quotient.mk (modulus M) x) = Ideal.Quotient.mk I x := by
  rw [project_eq hM hI, Ideal.Quotient.factor_mk]

lemma project_onto (hM : 0 < M) :
    Function.Surjective (fun x => fun I : ↥(primesAbove M) => project M I.1 x) := by
  intro t
  obtain ⟨x,hx⟩ := prime_ideals_crt (primesAbove M)
    (fun I hi => ⟨Ideal.isPrime_of_prime (above_prime hM hi), (above_prime hM hi).ne_zero⟩) t
  refine ⟨Ideal.Quotient.mk (modulus M) x, ?_⟩
  funext I
  exact (project_mk hM I.2 x).trans (congrFun hx I)

theorem unit_iff (hM : 0 < M) (x : Residue.Ring M) :
    IsUnit x ↔ ∀ I ∈ primesAbove M, project M I x ≠ 0 := by
  constructor
  · intro h I hI
    let _ := Ideal.isPrime_of_prime (above_prime hM hI)
    rw [project_eq hM hI]
    exact (h.map _).ne_zero
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  intro hx
  have hc : IsCoprime a (M:O) := by
    apply (Ideal.isCoprime_span_singleton_iff a (M:O)).mp
    apply Ideal.coprime_of_no_prime_ge
    intro I ha hm hp
    have hi := (mem_primesAbove hM (I := I)).mpr
      ⟨hp,(Ideal.span_singleton_le_iff_mem _).mp hm⟩
    exact hx I hi ((project_mk hM hi _).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem _).mp ha)))
  have hq := hc.map (Ideal.Quotient.mk (modulus M))
  rw [show Ideal.Quotient.mk (modulus M) (M:O) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))] at hq
  exact isCoprime_zero_right.mp hq

theorem units_card (M : ℕ) [Fintype (Residue.Ring M)] [DecidableEq (Residue.Ring M)] :
    (univ.filter (IsUnit : Residue.Ring M → Prop)).card = phiK M := by
  let e : (Residue.Ring M)ˣ ≃ {x : Residue.Ring M // IsUnit x} :=
    { toFun := fun u => ⟨u,u.isUnit⟩
      invFun := fun x => x.2.unit
      left_inv := fun _ => Units.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr e]
  rfl

theorem units_density (M : ℕ) [NeZero M] [Fintype (Residue.Ring M)]
    [DecidableEq (Residue.Ring M)] :
    density (univ.filter (IsUnit : Residue.Ring M → Prop)) =
      (phiK M : ℝ) / (M:ℝ)^6 := by
  rw [density, units_card, ← Nat.card_eq_fintype_card, Residue.ring_card, Nat.cast_pow]

theorem phi_product {M : ℕ} (hM : 0 < M) :
    (phiK M : ℝ) / (M:ℝ)^6 =
      ∏ I ∈ primesAbove M, (1 - 1 / (I.absNorm:ℝ)) := by
  let _ : NeZero M := ⟨hM.ne'⟩
  let _ := Residue.finite M
  let _ := Fintype.ofFinite (Residue.Ring M)
  let _ : ∀ I : ↥(primesAbove M), Finite (O ⧸ I.1) :=
    fun I => Ideal.finiteQuotientOfFreeOfNeBot I.1 (above_prime hM I.2).ne_zero
  let _ : ∀ I : ↥(primesAbove M), Fintype (O ⧸ I.1) := fun I => Fintype.ofFinite _
  let S := univ.filter (IsUnit : Residue.Ring M → Prop)
  have hmem (x : Residue.Ring M) :
      x ∈ S ↔ ∀ I : ↥(primesAbove M), project M I.1 x ≠ 0 := by
    simp [S,unit_iff hM]
  have h := acceptance (F := fun I : ↥(primesAbove M) => O ⧸ I.1) S
    (fun I => project M I.1) (project_onto hM) hmem (fun _ : Unit => 0)
  have he (x : Residue.Ring M) : accepts S x (fun _ : Unit => 0) ↔ x ∈ S := by simp [accepts]
  simp only [he, mean_hit] at h
  rw [← units_density M, density, h]
  rw [← prod_coe_sort (primesAbove M) (fun I => 1 - 1 / (I.absNorm:ℝ))]
  refine prod_congr rfl fun I _ => ?_
  rw [excluded_eq (fun a b _ => Subsingleton.elim a b), quotient_norm]
  simp

end NineCM.Covers
end
end

section
/-!
Specialization to the finite labels and the cubic ring. The quotient of
the unit lattice only needs to act through the reduction modulo M.
-/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Covers
open Fejer NineCM.Field Orders
open Supply (modulus)

variable {M E : ℕ} (he : 2 ∣ E)
    (hM : ∀ a : Expo, residueUnit (modulus M) (a ^ E) = 1)

def downLabel (I : Ideal O) : Label E →* (O ⧸ I)ˣ :=
  if hi : modulus M ≤ I then
    (Units.map (Ideal.Quotient.factor hi).toMonoidHom).comp
      (labelUnit E he (modulus M) hM)
  else 1

lemma downLabel_apply {I : Ideal O} (hi : modulus M ≤ I) (a : Expo) :
    downLabel he hM I (labelMap E a) = residueUnit I a := by
  rw [downLabel, dite_eq_left hi, MonoidHom.comp_apply, labelUnit_apply]
  apply Units.ext
  exact Ideal.Quotient.factor_mk hi (unitMap a : O)

def displace (z : Triple) (h : Label E) : Residue.Ring M :=
  Residue.res M z * (labelUnit E he (modulus M) hM h : Residue.Ring M)

lemma displace_label (z : Triple) (a : Expo) :
    displace he hM z (labelMap E a) = Residue.res M (prod (unitVec a) z) := by
  rw [displace, labelUnit_apply, Residue.res_mul, mul_comm, residueUnit_val, ← unitVec_eval]
  rfl

lemma label_relation (I : Ideal O) :
    (residueUnit I grow : O ⧸ I) = 1 + (residueUnit I turn : O ⧸ I) := by
  rw [residueUnit_val,residueUnit_val,unit_grow,unit_turn,map_add,map_one,add_comm]

lemma residue_flip (I : Ideal O) : (residueUnit I Fejer.flip : O ⧸ I) = -1 := by
  rw [residueUnit_val, ← unitVec_eval, unitVec_flip, map_neg, ofTriple_one, map_neg, map_one]

lemma displace_step (z : Triple) : Step (labelMap E) (displace he hM z) := by
  constructor
  · intro h
    simp only [displace, map_mul, Units.val_mul, labelUnit_apply, label_relation]
    ring
  · intro h
    simp only [displace, map_mul, Units.val_mul, labelUnit_apply, residue_flip]
    ring

def ringFrame [NeZero M] [Fintype (Residue.Ring M)] [DecidableEq (Residue.Ring M)] (z : Triple) :
    Frame (primesAbove M) (univ.filter (IsUnit : Residue.Ring M → Prop))
      (labelMap E) (displace he hM z) (ofTriple z) where
  prime := fun _ hi => above_prime (NeZero.pos _) hi
  size := fun _ hi => prime_absNorm_ge_three
    (Ideal.isPrime_of_prime (above_prime (NeZero.pos _) hi))
    (above_prime (NeZero.pos _) hi).ne_zero
  red := project M
  onto := project_onto (NeZero.pos _)
  mem := fun x => by simp only [mem_filter, mem_univ, true_and, unit_iff (NeZero.pos M) x]
  label := downLabel he hM
  acts := by
    intro I hi h
    rw [project_eq (NeZero.pos M) hi, displace, map_mul, downLabel,
      dite_eq_left (above_le (NeZero.pos M) hi)]
    rfl
  agrees := fun _ hi => downLabel_apply he hM (above_le (NeZero.pos M) hi)
  full := labelMap_surjective E
  step := displace_step he hM z

/-- A uniform positive lower bound for the mass of admissible edges. -/
theorem uniform_cover {z : Triple} (_hz : z ≠ 0) :
    ∃ s : ℝ, 0 < s ∧
      ∀ (M E : ℕ) [NeZero M] [NeZero E] [Fintype (Residue.Ring M)]
        [DecidableEq (Residue.Ring M)] (he : 2 ∣ E)
        (hM : ∀ a : Expo, residueUnit (modulus M) (a ^ E) = 1),
      let S := univ.filter (IsUnit : Residue.Ring M → Prop)
      let u := fun h => Residue.res M z * (labelUnit E he (modulus M) hM h : Residue.Ring M)
      let ρ := density S
      let n := (Fintype.card (Residue.Ring M) : ℝ)
      s * n * ρ^2 ≤ Net.degree S u := by
  refine ⟨(Real.exp (3 * squareCost))⁻¹, by positivity, ?_⟩
  intro M E _ _ _ _ he hM
  exact (ringFrame he hM z).degree_ge

end NineCM.Covers
end
end

end
