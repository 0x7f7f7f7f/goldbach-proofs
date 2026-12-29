import Mathlib
import Conjectures.TriangleLogSaving.Fb03

noncomputable section
namespace SharpRect
open Finset Filter Real Rect
open scoped Classical

def prim (S : Finset ℕ) := ∏ p ∈ S, p
def ker (rev : Bool) (n : ℕ) (S : Finset ℕ) (a m : ℕ) : ℝ :=
  ∏ p ∈ S, ((if (if rev then n % p = (a*m) % p else a % p = m % p)
    then (p:ℝ)-1 else 0)-1)
def BesselLaw : Prop :=
  ∀ {X n : ℕ} {D : Finset (Finset ℕ)} {A B : Finset ℕ}, Rect.Prepared X →
    (∀ S ∈ D, prim S ≤ Rect.limitQ X ∧ ∀ p ∈ S, Nat.Prime p ∧ ¬ p ∣ n) →
    A ⊆ Rect.pool X → B ⊆ Rect.pool X →
    (∑ S ∈ D, |∑ x ∈ A ×ˢ B, ker true n S x.1 x.2|) ≤ 64*((Rect.Y X:ℝ)/Real.log X)^2

-- Adapted from zhilizeng6648's FB03, Apache-2.0.
-- The CRT, prime progression and Cauchy estimates now retain the signed
-- scalar products of the two sets of projection kernels.
namespace Orthogonal
open Finset Rect
open Real (log)
open scoped Classical BigOperators

variable {p n a b m X : ℕ} {S T : Finset ℕ}

def hit (r : Bool) (n p a m : ℕ) : Prop :=
  if r then n % p = (a*m) % p else a % p = m % p

def unitK (r : Bool) (n p a m : ℕ) : ℝ :=
  (if hit r n p a m then (p:ℝ)-1 else 0)-1

lemma ker_prod (r : Bool) (n : ℕ) (S : Finset ℕ) (a m : ℕ) :
    ker r n S a m = ∏ p ∈ S, unitK r n p a m := by
  unfold ker unitK hit
  exact prod_congr rfl fun _ _ => by split_ifs <;> rfl

lemma reduced_card (d : ℕ) : (reduced d).card = d.totient := by
  rw [Nat.totient_eq_card_coprime]
  exact congrArg card (filter_congr (fun _ _ => Nat.coprime_comm))

lemma prime_card (hp : p.Prime) : ((reduced p).card : ℝ) = (p:ℝ)-1 := by
  rw [reduced_card, Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one]

lemma mod_reduced {j d : ℕ} (hd : 0 < d) (hj : j.Coprime d) :
    j % d ∈ reduced d := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),?_⟩
  rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec]
  exact hj.symm

lemma root (r : Bool) (hp : p.Prime) (hn : ¬p ∣ n) (ha : a.Coprime p) :
    ∃ t ∈ reduced p, ∀ x ∈ reduced p, hit r n p a x ↔ t = x := by
  cases r
  · refine ⟨a % p,mod_reduced hp.pos ha,fun x hx => ?_⟩
    simp [hit,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1)]
  let u := fun x : ℕ => (a*x) % p
  have hi : Set.InjOn u (reduced p : Set ℕ) := by
    intro x hx y hy h
    have he : x ≡ y [MOD p] := Nat.ModEq.cancel_left_of_coprime ha.symm h
    exact he.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
      (mem_range.mp (mem_filter.mp hy).1)
  have hu : (reduced p).image u = reduced p := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn hi).ge
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mod_reduced hp.pos (ha.mul_left (mem_filter.mp hx).2)
  have hm : n % p ∈ (reduced p).image u := hu.symm ▸ mod_reduced hp.pos
    (hp.coprime_iff_not_dvd.mpr hn).symm
  obtain ⟨t,ht,he⟩ := mem_image.mp hm
  refine ⟨t,ht,fun x hx => ?_⟩
  change n % p = u x ↔ t = x
  rw [← he]
  exact ⟨hi ht hx,congrArg u⟩

lemma column (r : Bool) (hp : p.Prime) (hn : ¬p ∣ n) (ha : a.Coprime p) (f : ℕ → ℝ) :
    ∃ t ∈ reduced p, hit r n p a t ∧
     (∑ m ∈ reduced p, unitK r n p a m * f m) =
       ((p:ℝ)-1) * f t - ∑ m ∈ reduced p, f m := by
  obtain ⟨t,ht,he⟩ := root r hp hn ha
  refine ⟨t,ht,(he t ht).mpr rfl,?_⟩
  have eq (m : ℕ) (hm : m ∈ reduced p) :
      unitK r n p a m * f m = (if t = m then ((p:ℝ)-1) * f m else 0) - f m := by
    unfold unitK
    rw [he m hm]
    split <;> ring
  rw [sum_congr rfl eq,sum_sub_distrib,sum_ite_eq,ite_eq_left ht]

lemma unit_zero (r : Bool) (hp : p.Prime) (hn : ¬p ∣ n) (ha : a.Coprime p) :
    ∑ m ∈ reduced p, unitK r n p a m = 0 := by
  obtain ⟨_,_,_,h⟩ := column r hp hn ha (fun _ => 1)
  simpa only [sum_const, nsmul_eq_mul, mul_one, prime_card hp, sub_self] using h

lemma unit_swap (r : Bool) (ht : m ∈ reduced p) (he : hit r n p a m) :
    unitK r n p b m = unitK false n p a b := by
  have eq : hit r n p b m ↔ a % p = b % p := by
    cases r
    · change a % p = m % p at he
      change b % p = m % p ↔ a % p = b % p
      rw [he,eq_comm]
    change n % p = (a*m) % p at he
    change n % p = (b*m) % p ↔ a % p = b % p
    rw [he]
    have hc : m.Coprime p := (mem_filter.mp ht).2
    exact ⟨Nat.ModEq.cancel_right_of_coprime hc.symm,fun h => Nat.ModEq.mul_right m h⟩
  unfold unitK
  rw [eq]
  simp [hit]

lemma unit_identity (r : Bool) (hp : p.Prime) (hn : ¬p ∣ n)
    (ha : a.Coprime p) (hb : b.Coprime p) :
    (𝔼 m ∈ reduced p, unitK r n p a m * unitK r n p b m) = unitK false n p a b := by
  obtain ⟨t,ht,he,eq⟩ := column r hp hn ha (unitK r n p b)
  have hpos : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  rw [expect_eq_sum_div_card,eq,unit_zero r hp hn hb,unit_swap r ht he,sub_zero,
    prime_card hp,mul_div_cancel_left₀ _ hpos.ne']

private theorem crtMean {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hc : d.Coprime e)
    (s : ℕ → Finset ℕ) (hsub : ∀ m, s m ⊆ range m)
    (hmem : ∀ x, x ∈ s (d*e) ↔ x < d*e ∧ x % d ∈ s d ∧ x % e ∈ s e)
    {f g h : ℕ → ℝ} (hf : ∀ x, f x = g (x % d) * h (x % e)) :
    (𝔼 x ∈ s (d*e), f x) = (𝔼 i ∈ s d, g i) * 𝔼 j ∈ s e, h j := by
  rw [expect_mul_expect, ← expect_product']
  refine expect_bij (fun x _ => (x % d, x % e)) ?_ (fun x _ => hf x) ?_ ?_
  · exact fun x hx => mem_product.mpr ((hmem x).mp hx).2
  · intro x hx y hy hxy
    have hm : x ≡ y [MOD d*e] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp (Prod.mk.inj hxy)
    exact hm.eq_of_lt_of_lt ((hmem x).mp hx).1 ((hmem y).mp hy).1
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    let z := Nat.chineseRemainder hc i j
    have h1 : z.val % d = i := Eq.trans z.property.1
      (Nat.mod_eq_of_lt (mem_range.mp (hsub d hi)))
    have h2 : z.val % e = j := Eq.trans z.property.2
      (Nat.mod_eq_of_lt (mem_range.mp (hsub e hj)))
    refine ⟨z.val, (hmem _).mpr ?_, Prod.ext h1 h2⟩
    exact ⟨Nat.chineseRemainder_lt_mul hc i j hd.ne' he.ne', h1.symm ▸ hi, h2.symm ▸ hj⟩

private theorem crtReduced {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hc : d.Coprime e)
    {f g h : ℕ → ℝ} (hf : ∀ x, f x = g (x % d) * h (x % e)) :
    (𝔼 x ∈ reduced (d*e), f x) = (𝔼 i ∈ reduced d, g i) * 𝔼 j ∈ reduced e, h j := by
  refine crtMean hd he hc reduced (fun _ => filter_subset _ _) ?_ hf
  intro x
  simp only [reduced, mem_filter, mem_range, Nat.mod_lt x hd, Nat.mod_lt x he, true_and,
    Nat.coprime_mul_iff_right, Nat.coprime_iff_gcd_eq_one, (Nat.mod_modEq x d).gcd_eq,
    (Nat.mod_modEq x e).gcd_eq]

lemma prim_pos (hs : ∀ p ∈ S, Nat.Prime p) : 0 < prim S :=
  prod_pos fun p hp => (hs p hp).pos

lemma prim_dvd (hp : p ∈ S) : p ∣ prim S := dvd_prod_of_mem (fun q => q) hp

lemma base_period (r : Bool) (n p a x : ℕ) {d : ℕ} (h : p ∣ d) :
    unitK r n p a (x % d) = unitK r n p a x := by
  have he : (a*(x % d)) % p = (a*x) % p := by
    rw [Nat.mul_mod a, Nat.mod_mod_of_dvd x h, ← Nat.mul_mod]
  simp only [unitK,hit,Nat.mod_mod_of_dvd x h,he]
  split_ifs <;> rfl

lemma product_mean (f : ℕ → ℕ → ℝ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hper : ∀ p ∈ S, ∀ x : ℕ, f p (x % p) = f p x) :
    (𝔼 x ∈ reduced (prim S), ∏ p ∈ S, f p x) =
      ∏ p ∈ S, 𝔼 x ∈ reduced p, f p x := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (reduced 1).Nonempty := ⟨0,by simp [reduced]⟩
    simp only [prim,prod_empty,expect_const h0]
  | @insert p S hp ih =>
    have hs : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    have ht := hS p (mem_insert_self ..)
    have hc : Nat.Coprime p (prim S) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes ht (hs q hq)).mpr (fun e => hp (e.symm ▸ hq))
    have hrec := ih hs (fun q hq => hper q (mem_insert_of_mem hq))
    rw [show prim (insert p S) = p * prim S by unfold prim; rw [prod_insert hp]]
    simp_rw [prod_insert hp]
    rw [← hrec]
    refine crtReduced ht.pos (prim_pos hs) hc fun x => ?_
    rw [hper p (mem_insert_self ..)]
    congr 1
    refine prod_congr rfl fun q hq => ?_
    have hw := hper q (mem_insert_of_mem hq)
    exact (hw x).symm.trans (by rw [← Nat.mod_mod_of_dvd x (prim_dvd hq), hw])

lemma layer_eq (r : Bool) (n a m : ℕ) {A : Finset ℕ} (hs : S ⊆ A) :
    ker r n S a m = ∏ p ∈ A, if p ∈ S then unitK r n p a m else 1 := by
  have h : A.filter (fun p => p ∈ S) = S := by
    ext p
    exact mem_filter.trans ⟨And.right,fun hp => ⟨hs hp,hp⟩⟩
  rw [ker_prod,← prod_filter,h]

lemma gram (r : Bool) (hU : ∀ p ∈ S ∪ T, Nat.Prime p ∧ ¬ p ∣ n)
    (ha : ∀ p ∈ S ∪ T, a.Coprime p) (hb : ∀ p ∈ S ∪ T, b.Coprime p) :
    (𝔼 m ∈ reduced (prim (S ∪ T)), ker r n S a m * ker r n T b m) =
      if S = T then ker false n S a b else 0 := by
  let f (p m : ℕ) :=
    (if p ∈ S then unitK r n p a m else 1) * (if p ∈ T then unitK r n p b m else 1)
  have e (m : ℕ) :
      ker r n S a m * ker r n T b m = ∏ p ∈ S ∪ T, f p m := by
    rw [layer_eq r n a m (subset_union_left (s₁ := S) (s₂ := T)),
      layer_eq r n b m (subset_union_right (s₁ := S) (s₂ := T)), ← prod_mul_distrib]
  have ht (p : ℕ) (_ : p ∈ S ∪ T) (x : ℕ) : f p (x % p) = f p x := by
    simp only [f,base_period r n p _ x (dvd_refl p)]
  rw [expect_congr rfl (fun x _ => e x),product_mean f (fun p hp => (hU p hp).1) ht]
  by_cases h : S = T
  · rw [ite_eq_left h,ker_prod]
    have heu : S ∪ T = S := by rw [← h,union_idempotent]
    refine prod_congr heu fun p hp => ?_
    have hpu : p ∈ S ∪ T := mem_union_left _ hp
    obtain ⟨h₁,h₂⟩ := hU p hpu
    have hpt : p ∈ T := h ▸ hp
    simp only [f,ite_eq_left hp,ite_eq_left hpt]
    exact unit_identity r h₁ h₂ (ha p hpu) (hb p hpu)
  rw [ite_eq_right h]
  have hne : ∃ p, ¬(p ∈ S ↔ p ∈ T) := by
    by_contra! he
    exact h (Finset.ext he)
  obtain ⟨p,hp⟩ := hne
  have hu : p ∈ S ∪ T := by rw [mem_union]; tauto
  obtain ⟨h₁,h₂⟩ := hU p hu
  refine prod_eq_zero hu ?_
  rw [expect_eq_sum_div_card]
  by_cases hs : p ∈ S
  · have ht' : p ∉ T := fun h' => hp (iff_of_true hs h')
    simp only [f,ite_eq_left hs,ite_eq_right ht',mul_one,unit_zero r h₁ h₂ (ha p hu),zero_div]
  have ht' : p ∈ T := by tauto
  simp only [f,ite_eq_right hs,ite_eq_left ht',one_mul,unit_zero r h₁ h₂ (hb p hu),zero_div]

def Valid (X n : ℕ) (S : Finset ℕ) :=
  prim S ≤ limitQ X ∧ ∀ p ∈ S, Nat.Prime p ∧ ¬ p ∣ n

def mainY (X : ℕ) : ℝ := (Y X - Y X/8 : ℕ)
def price (X : ℕ) : ℝ := (Y X:ℝ) / (limitQ X:ℝ)^2

lemma Valid.prime (hs : Valid X n S) (p : ℕ) (hp : p ∈ S) : p.Prime :=
  (hs.2 p hp).1

lemma Valid.cop (hs : Valid X n S) (hx : Prepared X) {a : ℕ} (ha : a ∈ pool X) :
    ∀ p ∈ S, a.Coprime p := by
  intro q hq
  have h₀ := (mem_filter.mp ha).2
  have hq' := hs.prime q hq
  have hqX := (Nat.le_of_dvd (prim_pos hs.prime) (prim_dvd hq)).trans hs.1
  have hcut : (limitQ X)^2 < a := (hx.2.2.2.2.2.2.1 a ha).1
  have hqa : q < a := (hqX.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans_lt hcut
  exact h₀.coprime_iff_not_dvd.mpr fun h => hqa.not_ge (Nat.le_of_dvd hq'.pos h)

lemma Valid.norm (hs : Valid X n S) (r : Bool) (a m : ℕ) :
    |ker r n S a m| ≤ (limitQ X:ℝ) := by
  refine le_trans ?_ (Nat.cast_le.mpr hs.1)
  rw [ker_prod,abs_prod,prim,Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
  have h : (2:ℝ) ≤ p := by exact_mod_cast (hs.prime p hp).two_le
  unfold unitK
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma ker_period (r : Bool) (n a m : ℕ) {d : ℕ} (h : prim S ∣ d) :
    ker r n S a (m % d) = ker r n S a m := by
  rw [ker_prod,ker_prod]
  exact prod_congr rfl fun p hp => base_period r n p a m ((prim_dvd hp).trans h)

lemma valid_card {D : Finset (Finset ℕ)} (hD : ∀ S ∈ D, Valid X n S) : D.card ≤ limitQ X := by
  have he : (Icc 1 (limitQ X)).card = limitQ X := by rw [Nat.card_Icc]; omega
  refine le_trans ?_ he.le
  refine card_le_card_of_injOn prim (fun S hS =>
    mem_Icc.mpr ⟨prim_pos (hD S hS).prime, (hD S hS).1⟩) ?_
  intro S hS T hT e
  have hs : (prim S).primeFactors = S := Nat.primeFactors_prod (hD S hS).prime
  have ht : (prim T).primeFactors = T := Nat.primeFactors_prod (hD T hT).prime
  exact hs.symm.trans ((congrArg Nat.primeFactors e).trans ht)

lemma ap_group {d : ℕ} (hd : 1 ≤ d) (hpool : ∀ m ∈ pool X, d < m)
    (z : ℕ → ℝ) (hz : ∀ m, z (m % d) = z m) :
    (∑ m ∈ pool X, log m * z m) = ∑ j ∈ reduced d, unitMass X d j * z j := by
  have hred (m : ℕ) (hm : m ∈ pool X) : m % d ∈ reduced d :=
    mod_reduced hd ((mem_filter.mp hm).2.coprime_iff_not_dvd.mpr fun h =>
      (hpool m hm).not_ge (Nat.le_of_dvd hd h))
  rw [← sum_fiberwise_of_maps_to (g := fun m => m % d) hred]
  refine sum_congr rfl fun j _ => ?_
  rw [unitMass,sum_mul]
  refine sum_congr rfl fun m hm => ?_
  rw [← (mem_filter.mp hm).2,hz]

lemma ap_total {d : ℕ} (hx : Prepared X) (hdq : d ≤ (limitQ X)^2) :
    ((reduced d).card:ℝ) * ((Y X:ℝ)/(log X)^3000 * (limitQ X:ℝ)^2) ≤ price X := by
  have hcard : ((reduced d).card:ℝ) ≤ (limitQ X:ℝ)^2 := by
    rw [reduced_card]
    exact_mod_cast (Nat.totient_le d).trans hdq
  have hq : 0 < limitQ X := hx.2.1
  have hl : 0 < log X := zero_lt_one.trans_le hx.1
  have hs : ((limitQ X:ℝ)^2)^3 ≤ (log X)^3000 := by
    exact (pow_le_pow_left₀ (by positivity) hx.2.2.1 3).trans_eq (pow_mul (log X) 1000 3).symm
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  rw [price,div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (Y X)))
  exact le_of_eq (by ring)

lemma ap_mean {d : ℕ} (hx : Prepared X) (hd : 1 ≤ d)
    (hdq : d ≤ (limitQ X)^2) (z : ℕ → ℝ) (hz : ∀ m, z (m % d) = z m)
    (hb : ∀ m, |z m| ≤ (limitQ X:ℝ)^2) :
    |(∑ m ∈ pool X, log m * z m) - mainY X * (𝔼 j ∈ reduced d, z j)| ≤ price X := by
  have ht := ap_total hx hdq
  obtain ⟨hL,_,_,_,_,_,hpool,_,hs⟩ := hx
  have hred (m : ℕ) (hm : m ∈ pool X) : d < m := hdq.trans_lt (hpool m hm).1
  rw [ap_group hd hred z hz,expect_eq_sum_div_card,reduced_card,← mul_div_assoc,
    mul_div_right_comm,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ht)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j hj => ?_
  rw [← sub_mul,abs_mul]
  exact mul_le_mul (hs d hd hdq j hj).1 (hb j) (abs_nonneg _)
    (by have : 0 < log X := zero_lt_one.trans_le hL; positivity)

lemma ap_gram (r : Bool) (hx : Prepared X) (hs : Valid X n S) (ht : Valid X n T)
    (ha : a ∈ pool X) (hb : b ∈ pool X) :
    |(∑ m ∈ pool X, log m * (ker r n S a m * ker r n T b m)) -
      mainY X * (if S = T then ker false n S a b else 0)| ≤ price X := by
  have hu : ∀ p ∈ S ∪ T, Nat.Prime p ∧ ¬p ∣ n := fun p hp =>
    (mem_union.mp hp).elim (hs.2 p) (ht.2 p)
  have hca : ∀ p ∈ S ∪ T, a.Coprime p := fun p hp =>
    (mem_union.mp hp).elim (hs.cop hx ha p) (ht.cop hx ha p)
  have hcb : ∀ p ∈ S ∪ T, b.Coprime p := fun p hp =>
    (mem_union.mp hp).elim (hs.cop hx hb p) (ht.cop hx hb p)
  have h₁ : 1 ≤ prim (S ∪ T) := prim_pos (fun p hp => (hu p hp).1)
  have h₂ : prim (S ∪ T) ≤ (limitQ X)^2 := by
    rw [sq]
    refine le_trans ?_ (Nat.mul_le_mul hs.1 ht.1)
    have he : prim (S ∪ T) * prim (S ∩ T) = prim S * prim T := prod_union_inter
    exact (Nat.le_mul_of_pos_right _ (prim_pos (fun p hp =>
      hs.prime p (mem_inter.mp hp).1))).trans_eq he
  rw [← gram r hu hca hcb]
  refine ap_mean hx h₁ h₂ (fun m => ker r n S a m * ker r n T b m) ?_ ?_
  · intro m
    rw [ker_period r n a m (show prim S ∣ prim (S ∪ T) from
          prod_dvd_prod_of_subset _ _ _ subset_union_left),
        ker_period r n b m (show prim T ∣ prim (S ∪ T) from
          prod_dvd_prod_of_subset _ _ _ subset_union_right)]
  intro m
  rw [abs_mul,sq]
  exact mul_le_mul (hs.norm r a m) (ht.norm r b m) (abs_nonneg _) (Nat.cast_nonneg _)

variable {D : Finset (Finset ℕ)} {A B : Finset ℕ}

def col (r : Bool) (n : ℕ) (D : Finset (Finset ℕ)) (A : Finset ℕ)
    (s : Finset ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ S ∈ D, ∑ a ∈ A, s S * ker r n S a m

def joint (n : ℕ) (D : Finset (Finset ℕ)) (A : Finset ℕ) : ℝ :=
  ∑ S ∈ D, ∑ a ∈ A, ∑ b ∈ A, ker false n S a b

lemma col_sq (r : Bool) (s : Finset ℕ → ℝ) (n m : ℕ) (D : Finset (Finset ℕ))
    (A : Finset ℕ) :
    (col r n D A s m)^2 = ∑ S ∈ D, ∑ T ∈ D, ∑ a ∈ A, ∑ b ∈ A,
      (s S * s T) * (ker r n S a m * ker r n T b m) := by
  rw [col,sq,sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma expand (r : Bool) (s : Finset ℕ → ℝ) (n X : ℕ)
    (D : Finset (Finset ℕ)) (A : Finset ℕ) :
    (∑ m ∈ pool X, log m * (col r n D A s m)^2) =
      ∑ S ∈ D, ∑ T ∈ D, ∑ a ∈ A, ∑ b ∈ A, (s S * s T) *
        ∑ m ∈ pool X, log m * (ker r n S a m * ker r n T b m) := by
  simp_rw [col_sq,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

lemma signed_pair (r : Bool) (s : Finset ℕ → ℝ) (hw : ∀ S, s S = 1 ∨ s S = -1)
    (hx : Prepared X) (hs : Valid X n S) (ht : Valid X n T)
    (ha : a ∈ pool X) (hb : b ∈ pool X) :
    (s S * s T) * (∑ m ∈ pool X, log m * (ker r n S a m * ker r n T b m)) ≤
      mainY X * (if S = T then ker false n S a b else 0) + price X := by
  have e := ap_gram r hx hs ht ha hb
  by_cases h : S = T
  · subst T
    have h₁ : s S * s S = 1 := by rcases hw S with h|h <;> rw [h] <;> norm_num
    rw [h₁,one_mul]
    exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) e)
  rw [ite_eq_right h,mul_zero,zero_add]
  rw [ite_eq_right h,mul_zero,sub_zero] at e
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ (V) : |s V| = 1 := by rcases hw V with h'|h' <;> simp [h']
  rw [h₁,h₁,one_mul,one_mul]
  exact e

lemma diagonal (X n : ℕ) (D : Finset (Finset ℕ)) (A : Finset ℕ) :
    (∑ S ∈ D, ∑ T ∈ D, ∑ a ∈ A, ∑ b ∈ A,
      mainY X * (if S = T then ker false n S a b else 0)) = mainY X * joint n D A := by
  rw [joint,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  simp only [← mul_sum,sum_ite_irrel,sum_const_zero,sum_ite_eq,ite_eq_left hS]

lemma price_bound (hx : Prepared X) (hD : ∀ S ∈ D, Valid X n S) (A : Finset ℕ) :
    (∑ _S ∈ D, ∑ _T ∈ D, ∑ _a ∈ A, ∑ _b ∈ A, price X) ≤ (Y X:ℝ)*A.card^2 := by
  have hq : 0 < limitQ X := hx.2.1
  have hd : (D.card:ℝ) ≤ limitQ X := Nat.cast_le.mpr (valid_card hD)
  simp only [sum_const,nsmul_eq_mul,price]
  calc
    _ ≤ (limitQ X:ℝ) * ((limitQ X:ℝ) * (A.card * (A.card * (Y X / (limitQ X:ℝ)^2)))) := by
      gcongr
    _ = _ := by field_simp

lemma energy (r : Bool) (s : Finset ℕ → ℝ) (hw : ∀ S, s S = 1 ∨ s S = -1)
    (hx : Prepared X) (hD : ∀ S ∈ D, Valid X n S) (ha : A ⊆ pool X) :
    (∑ m ∈ pool X, log m * (col r n D A s m)^2) ≤
      (Y X:ℝ) * (|joint n D A| + A.card^2) := by
  rw [expand]
  calc
    _ ≤ ∑ S ∈ D, ∑ T ∈ D, ∑ a ∈ A, ∑ b ∈ A,
        (mainY X * (if S = T then ker false n S a b else 0) + price X) := by
      refine sum_le_sum fun S hS => sum_le_sum fun T hT =>
        sum_le_sum fun a h₁ => sum_le_sum fun b h₂ => ?_
      exact signed_pair r s hw hx (hD S hS) (hD T hT) (ha h₁) (ha h₂)
    _ ≤ _ := by
      simp_rw [sum_add_distrib]
      rw [diagonal,mul_add]
      refine add_le_add ?_ (price_bound hx hD A)
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_of_nonneg (show 0 ≤ mainY X from Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (abs_nonneg _)

lemma column_cauchy {X : ℕ} (hx : 1 ≤ log X)
    (hl : ∀ m ∈ pool X, log X ≤ 4*log m) {T : Finset ℕ} (ht : T ⊆ pool X)
    (u : ℕ → ℝ) :
    |∑ m ∈ T, u m|^2 * log X ≤
      (pool X).card * 4 * (∑ m ∈ pool X, log m * (u m)^2) := by
  have hp : 0 ≤ log X := by linarith
  have hc := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) u
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  have hcard : (T.card:ℝ) ≤ (pool X).card := Nat.cast_le.mpr (card_le_card ht)
  have hsum : (∑ m ∈ T, (u m)^2) * log X ≤
      4 * (∑ m ∈ pool X, log m * (u m)^2) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg ht ?_)
    · intro m hm
      rw [mul_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hl m (ht hm)) (sq_nonneg _)
    · intro m hm _
      have hlog : 0 ≤ log m := by linarith only [hp, hl m hm]
      positivity
  rw [sq_abs]
  refine (mul_le_mul_of_nonneg_right hc hp).trans ?_
  rw [mul_assoc, mul_assoc ((pool X).card:ℝ)]
  exact mul_le_mul hcard hsum (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hp)
    (Nat.cast_nonneg _)

lemma convert_sum (r : Bool) (s : Finset ℕ → ℝ) (n : ℕ) (D : Finset (Finset ℕ))
    (A B : Finset ℕ) :
    (∑ m ∈ B, col r n D A s m) =
      ∑ S ∈ D, s S * ∑ x ∈ A ×ˢ B, ker r n S x.1 x.2 := by
  unfold col
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm,sum_product]
  simp only [Finset.mul_sum]

lemma scalar (p a x y c t L : ℝ) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hl : 0 < L) (ha : 0 ≤ a) (h₁ : p*L ≤ 8*y) (h₂ : a ≤ p)
    (hs : x^2*L ≤ p*4*(y*(c+a^2))) (he : t = y/L) :
    x^2 ≤ 32*t^2*(c+64*t^2) := by
  subst t
  have hp' : p ≤ 8*(y/L) := by rw [← mul_div_assoc,le_div_iff₀ hl]; exact h₁
  have ha' := h₂.trans hp'
  apply le_of_mul_le_mul_right _ hl
  refine hs.trans ?_
  calc
    _ ≤ (8*(y/L))*4*(y*(c+(8*(y/L))^2)) := by gcongr
    _ = 32*(y/L)^2*(c+64*(y/L)^2)*L := by field_simp; ring

lemma square_est (r : Bool) (s : Finset ℕ → ℝ) (hw : ∀ S, s S = 1 ∨ s S = -1)
    (hx : Prepared X) (hD : ∀ S ∈ D, Valid X n S) (ha : A ⊆ pool X) (hb : B ⊆ pool X) :
    |∑ S ∈ D, s S * ∑ x ∈ A ×ˢ B, ker r n S x.1 x.2|^2 ≤
      32*((Y X:ℝ)/log X)^2 * (|joint n D A| + 64*((Y X:ℝ)/log X)^2) := by
  have he := energy r s hw hx hD ha
  obtain ⟨hl,_,_,_,_,_,hm,hsize,_⟩ := hx
  have hh := column_cauchy hl (fun m h => (hm m h).2) hb (col r n D A s)
  rw [convert_sum] at hh
  exact scalar _ _ _ _ _ _ _ (Nat.cast_nonneg _) (abs_nonneg _)
    (zero_lt_one.trans_le hl) (Nat.cast_nonneg _) hsize
    (Nat.cast_le.mpr (card_le_card ha))
    (hh.trans (mul_le_mul_of_nonneg_left he (by positivity))) rfl

lemma self_scalar {z t : ℝ} (ht : 0 ≤ t) (h : z^2 ≤ 32*t*(z + 64*t)) :
    z ≤ 64*t := by
  by_contra! hne
  have hh := mul_pos (sub_pos.mpr hne) (show 0 < z + 32*t by linarith)
  nlinarith only [hh,h]

lemma self_est (hx : Prepared X) (hD : ∀ S ∈ D, Valid X n S) (ha : A ⊆ pool X) :
    |joint n D A| ≤ 64*((Y X:ℝ)/log X)^2 := by
  apply self_scalar (sq_nonneg _)
  have hh := square_est false (fun _ => 1) (fun _ => Or.inl rfl) hx hD ha ha
  simpa only [one_mul,sum_product,joint] using hh

lemma final_est (s : Finset ℕ → ℝ) (hw : ∀ S, s S = 1 ∨ s S = -1)
    (hx : Prepared X) (hD : ∀ S ∈ D, Valid X n S) (ha : A ⊆ pool X) (hb : B ⊆ pool X) :
    |∑ S ∈ D, s S * ∑ x ∈ A ×ˢ B, ker true n S x.1 x.2| ≤
      64*((Y X:ℝ)/log X)^2 := by
  apply le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide) (by positivity)
  refine (square_est true s hw hx hD ha hb).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (self_est hx hD ha) (le_refl _))
    (by positivity)).trans_eq ?_
  ring

end Orthogonal

theorem bessel : BesselLaw := by
  intro X n D A B hx hD ha hb
  let v (S : Finset ℕ) := ∑ x ∈ A ×ˢ B, ker true n S x.1 x.2
  let s := fun S => if v S < 0 then (-1 : ℝ) else 1
  have hw (S : Finset ℕ) : s S = 1 ∨ s S = -1 := by unfold s; split <;> simp
  have he (S : Finset ℕ) : |v S| = s S * v S := by
    unfold s
    split
    next h => rw [abs_of_neg h,neg_one_mul]
    next h => rw [abs_of_nonneg (le_of_not_gt h),one_mul]
  change (∑ S ∈ D, |v S|) ≤ _
  rw [sum_congr rfl (fun S _ => he S)]
  exact (le_abs_self _).trans (Orthogonal.final_est s hw hx (n := n) hD ha hb)

namespace Majorant

def cp (n p : ℕ) : ℝ := if p ∣ n then 1/((p:ℝ)-1) else -(1/((p:ℝ)-1)^2)

def kp (n p : ℕ) : ℝ := if p ∣ n then 0 else -((p:ℝ)/((p:ℝ)-1)^2)

def inv (p : ℕ) : ℝ := 1/((p:ℝ)-1)

def pair (p : ℕ) : ℝ := inv p / p

def divisorsPart (Q n : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE Q, (1 + if p ∣ n then inv p else 0)

theorem prime_two {p : ℕ} (hp : Nat.Prime p) : 2 ≤ (p:ℝ) := by
  exact_mod_cast hp.two_le

theorem inv_pos {p : ℕ} (hp : 2 ≤ p) : 0 < inv p := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  exact one_div_pos.mpr (by linarith)

theorem pair_sum (Q : ℕ) : (∑ p ∈ Nat.primesLE Q, pair p) ≤ 1 := by
  let f := fun p : ℕ => -(inv p)
  have hsub : Nat.primesLE Q ⊆ Ico 2 (Q+2) := by
    intro p hp
    obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hp
    exact mem_Ico.mpr ⟨hp.two_le,by omega⟩
  calc
    _ ≤ ∑ p ∈ Ico 2 (Q+2), pair p := by
      refine sum_le_sum_of_subset_of_nonneg hsub ?_
      intro p hp _
      exact div_nonneg (inv_pos (mem_Ico.mp hp).1).le (Nat.cast_nonneg _)
    _ = ∑ p ∈ Ico 2 (Q+2), (f (p+1)-f p) := by
      refine sum_congr rfl fun p hp => ?_
      have h : 2 ≤ (p:ℝ) := by exact_mod_cast (mem_Ico.mp hp).1
      have ha : 0 < (p:ℝ) := by linarith
      have hb : 0 < (p:ℝ)-1 := by linarith
      simp only [pair,f,inv,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      ring
    _ = f (Q+2)-f 2 := sum_Ico_sub f (by omega)
    _ ≤ _ := by
      have ht : f (Q+2) ≤ 0 := neg_nonpos.mpr (inv_pos (by omega)).le
      rw [show f 2 = -1 by norm_num [f,inv]]
      linarith

theorem prod_exp (Q : ℕ) (f : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ p : ℕ, p.Prime → 0 ≤ f p ∧ f p ≤ c*pair p) :
    (∏ p ∈ Nat.primesLE Q, (1 + f p)) ≤ exp c := by
  calc
    _ ≤ ∏ p ∈ Nat.primesLE Q, exp (c*pair p) := by
      refine prod_le_prod₀ (fun p hp => add_nonneg zero_le_one
        (hf p (Nat.mem_primesLE.mp hp).2).1) ?_
      intro p hp
      rw [add_comm]
      exact (add_le_add_left (hf p (Nat.mem_primesLE.mp hp).2).2 1).trans (Real.add_one_le_exp _)
    _ = exp (c * ∑ p ∈ Nat.primesLE Q, pair p) := by rw [mul_sum,Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_of_le_one_right hc (pair_sum Q))

theorem square_prod (Q : ℕ) :
    (∏ p ∈ Nat.primesLE Q, (1 + 1/((p:ℝ)-1)^2)) ≤ exp 2 := by
  refine prod_exp Q (fun p => 1/((p:ℝ)-1)^2) 2 (by norm_num) ?_
  intro p hp
  have h := prime_two hp
  have ha : 0 < (p:ℝ) := by linarith
  have hb : 0 < (p:ℝ)-1 := by linarith
  refine ⟨by positivity,?_⟩
  unfold pair inv
  field_simp
  linarith

theorem pair_prod (Q : ℕ) :
    (∏ p ∈ Nat.primesLE Q, (1 + pair p)) ≤ exp 1 := by
  refine prod_exp Q pair 1 zero_le_one ?_
  intro p hp
  exact ⟨div_nonneg (inv_pos hp.two_le).le (Nat.cast_nonneg _),by rw [one_mul]⟩

theorem div_factor {n : ℕ} (p : ℕ) (hp : Nat.Prime p) :
    1 + |cp n p| ≤ (1 + 1/((p:ℝ)-1)^2) * (1 + if p ∣ n then inv p else 0) := by
  have h := inv_pos hp.two_le
  by_cases hpn : p ∣ n
  · rw [cp,ite_eq_left hpn,ite_eq_left hpn]
    change 1 + |inv p| ≤ _
    rw [abs_of_pos h]
    exact le_mul_of_one_le_left (by positivity) (by simp only [le_add_iff_nonneg_right]; positivity)
  · rw [cp,ite_eq_right hpn,ite_eq_right hpn,abs_neg,abs_of_nonneg (by positivity), add_zero,mul_one]

theorem div_nonnegative {p n : ℕ} (hp : Nat.Prime p) :
    0 ≤ (1 + if p ∣ n then inv p else 0) := by
  have h := inv_pos hp.two_le
  split <;> positivity

end Majorant

def envelope (X n : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE (limitQ X), (1 + |Majorant.cp n p|)

theorem envelope_nonneg (X n : ℕ) : 0 ≤ envelope X n := by
  exact prod_nonneg fun _ _ => by positivity

namespace Majorant

theorem split (X n : ℕ) : envelope X n ≤ exp 2 * divisorsPart (limitQ X) n := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (square_prod (limitQ X))
    (show 0 ≤ divisorsPart (limitQ X) n from
      prod_nonneg fun _ hp => div_nonnegative (Nat.mem_primesLE.mp hp).2))
  rw [divisorsPart,← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => by positivity)
    (fun p hp => div_factor p (Nat.mem_primesLE.mp hp).2)

theorem multiples {X : ℕ} (hx : 1 ≤ X) {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    (((E X).filter fun n => ∀ p ∈ S, p ∣ n).card : ℝ) ≤ 2*(X:ℝ)/prim S := by
  let A := (E X).filter fun n => ∀ p ∈ S, p ∣ n
  have hpos : 0 < prim S := prod_pos fun p hp => (hs p hp).pos
  have hf (n : ℕ) (hn : n ∈ A) : 0 < n ∧ n < 2*X ∧ prim S ∣ n := by
    obtain ⟨he,hd⟩ := mem_filter.mp hn
    obtain ⟨hle,hlt⟩ := mem_Ico.mp (mem_filter.mp he).1
    have hno : 0 < n := hx.trans hle
    have hsub : S ⊆ n.primeFactors :=
      fun p hp => Nat.mem_primeFactors.mpr ⟨hs p hp,hd p hp,hno.ne'⟩
    exact ⟨hno,hlt,dvd_trans (prod_dvd_prod_of_subset S n.primeFactors (fun p => p) hsub)
      (Nat.prod_primeFactors_dvd n)⟩
  have hcount : A.card ≤ (Icc 1 (2*X/prim S)).card := by
    apply card_le_card_of_injOn (fun n => n/prim S)
    · intro n hn
      obtain ⟨hno,hlt,hdiv⟩ := hf n hn
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hno hdiv) hpos,Nat.div_le_div_right hlt.le⟩
    · intro a ha b hb he
      exact (Nat.div_mul_cancel (hf a ha).2.2).symm.trans
        ((congrArg (fun t => t * prim S) he).trans (Nat.div_mul_cancel (hf b hb).2.2))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcount
  refine (Nat.cast_le (α:=ℝ) |>.mpr hcount).trans ?_
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    (Nat.cast_div_le (α:=ℝ) (m:=2*X) (n:=prim S))

theorem layer_bound {X : ℕ} (hx : 1 ≤ X) {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    (∑ n ∈ E X, ∏ p ∈ S, (if p ∣ n then inv p else 0)) ≤
      2*(X:ℝ)*∏ p ∈ S, pair p := by
  have hn : 0 ≤ ∏ p ∈ S, inv p := prod_nonneg fun p hp => (inv_pos (hs p hp).two_le).le
  simp_rw [prod_ite_zero]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (multiples hx hs) hn).trans_eq ?_
  simp only [prim,Nat.cast_prod,pair,prod_div_distrib]
  ring

theorem div_bound {X : ℕ} (hx : 1 ≤ X) (Q : ℕ) :
    (∑ n ∈ E X, divisorsPart Q n) ≤ 2*(X:ℝ)*exp 1 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_prod Q) (by positivity))
  simp only [divisorsPart,prod_one_add]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun S hS => layer_bound hx ?_
  exact fun p hp => (Nat.mem_primesLE.mp (mem_powerset.mp hS hp)).2

end Majorant

theorem envelope_avg {X : ℕ} (hx : 1 ≤ X) :
    (∑ n ∈ E X, envelope X n) ≤ 2*(X:ℝ)*Real.exp 3 := by
  refine (sum_le_sum fun n (_ : n ∈ E X) => Majorant.split X n).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (Majorant.div_bound hx (limitQ X)) (exp_pos 2).le).trans_eq ?_
  rw [show (3:ℝ) = 2 + 1 by norm_num, exp_add]
  ring

namespace Decompose

open Majorant

def row (n a b p : ℕ) : ℝ :=
  (if n % p = (a*b) % p then (p:ℝ)-1 else 0)-1

def moduli (Q : ℕ) := (Icc 1 Q).filter Squarefree

def supports (Q n : ℕ) := (Nat.primesLE Q).powerset.filter
  fun S => prim S ≤ Q ∧ ∀ p ∈ S, ¬ p ∣ n

def carriers (Q : ℕ) (S : Finset ℕ) := (moduli Q).filter fun q => S ⊆ q.primeFactors

def base (n : ℕ) (S : Finset ℕ) (q : ℕ) := ∏ p ∈ q.primeFactors \ S, cp n p

def weight (Q n : ℕ) (S : Finset ℕ) : ℝ :=
  (∏ p ∈ S, kp n p) * (∑ q ∈ carriers Q S, base n S q)

theorem row_prod (n a b : ℕ) (S : Finset ℕ) :
    (∏ p ∈ S, row n a b p) = ker true n S a b := by
  simp [row,ker]

theorem mult_coprime {p a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (hpa : p < a) (hpb : p < b) : ¬ p ∣ a*b := by
  rw [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp ha,Nat.prime_dvd_prime_iff_eq hp hb]
  exact not_or.mpr ⟨hpa.ne,hpb.ne⟩

theorem row_split {p n a b : ℕ} (hp : p.Prime) (hcop : ¬ p ∣ a*b) :
    loc p n a b = kp n p * row n a b p + cp n p := by
  have hpm : 0 < (p:ℝ)-1 := by linarith only [prime_two hp]
  by_cases hpn : p ∣ n
  · have hne : n % p ≠ (a*b) % p := fun he =>
      hcop ((Nat.ModEq.dvd_iff (show n ≡ a*b [MOD p] from he) (dvd_refl p)).mp hpn)
    rw [loc,ite_eq_right hne,kp,ite_eq_left hpn,cp,ite_eq_left hpn,zero_mul,zero_add]
  · rw [kp,ite_eq_right hpn,cp,ite_eq_right hpn,row,loc]
    by_cases he : n % p = (a*b) % p
    · rw [ite_eq_left he,ite_eq_left he]
      field_simp
      ring
    · rw [ite_eq_right he,ite_eq_right he]
      field_simp
      ring

theorem support_data {Q n : ℕ} {S : Finset ℕ} (h : S ∈ supports Q n) :
    prim S ≤ Q ∧ ∀ p ∈ S, Nat.Prime p ∧ ¬ p ∣ n := by
  obtain ⟨hs,hle,hd⟩ := mem_filter.mp h
  exact ⟨hle, fun p hp => ⟨(Nat.mem_primesLE.mp (mem_powerset.mp hs hp)).2,hd p hp⟩⟩

theorem mod_data {Q q : ℕ} (h : q ∈ moduli Q) :
    1 ≤ q ∧ q ≤ Q ∧ Squarefree q ∧ q.primeFactors ⊆ Nat.primesLE Q := by
  obtain ⟨hi,hq⟩ := mem_filter.mp h
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  exact ⟨h1,h2,hq, fun p hp => Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_mem_primeFactors hp).trans h2,Nat.prime_of_mem_primeFactors hp⟩⟩

theorem keep {Q n q : ℕ} (h : q ∈ moduli Q) {S : Finset ℕ} (hs : S ⊆ q.primeFactors)
    (hd : ∀ p ∈ S, ¬ p ∣ n) : S ∈ supports Q n := by
  obtain ⟨h1,h2,_,hp⟩ := mod_data h
  have hv : prim S ∣ q := dvd_trans (prod_dvd_prod_of_subset S q.primeFactors (fun p => p) hs)
    (Nat.prod_primeFactors_dvd q)
  exact mem_filter.mpr ⟨mem_powerset.mpr (hs.trans hp),(Nat.le_of_dvd h1 hv).trans h2,hd⟩

theorem expand_modulus {Q n a b q : ℕ} (h : q ∈ moduli Q)
    (hab : ∀ p ∈ Nat.primesLE Q, ¬ p ∣ a*b) :
    atom q n a b =
      ∑ S ∈ (supports Q n).filter (fun S => S ⊆ q.primeFactors),
        ((∏ p ∈ S, kp n p) * base n S q) * ker true n S a b := by
  obtain ⟨_,_,hs,hsub⟩ := mod_data h
  rw [atom,ite_eq_left hs]
  have hr : (∏ p ∈ q.primeFactors, loc p n a b) =
      ∏ p ∈ q.primeFactors, (kp n p * row n a b p + cp n p) :=
    prod_congr rfl fun p hp => row_split (Nat.prime_of_mem_primeFactors hp) (hab p (hsub hp))
  rw [hr,prod_add]
  let D := (supports Q n).filter fun S => S ⊆ q.primeFactors
  have ht : D ⊆ q.primeFactors.powerset := fun S hm => mem_powerset.mpr (mem_filter.mp hm).2
  symm
  refine sum_subset_zero_on_sdiff ht ?_ ?_
  · intro S hS
    obtain ⟨hsub,hout⟩ := mem_sdiff.mp hS
    have hbad : ¬ (∀ p ∈ S, ¬ p ∣ n) := fun hd =>
      hout (mem_filter.mpr ⟨keep h (mem_powerset.mp hsub) hd,mem_powerset.mp hsub⟩)
    push Not at hbad
    obtain ⟨p,hp,hd⟩ := hbad
    rw [prod_eq_zero hp (by rw [kp,ite_eq_left hd,zero_mul]),zero_mul]
  · intro S _
    rw [prod_mul_distrib,row_prod,base]
    ring

theorem model_moduli (Q n : ℕ) (x : ℕ × ℕ) :
    model Q n x = ∑ q ∈ moduli Q, atom q n x.1 x.2 := by
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro q hq hnot
  have hn : ¬ Squarefree q := fun hh => hnot (mem_filter.mpr ⟨hq,hh⟩)
  rw [atom,ite_eq_right hn]

theorem model_supports {Q n : ℕ} (x : ℕ × ℕ)
    (hab : ∀ p ∈ Nat.primesLE Q, ¬ p ∣ x.1*x.2) :
    model Q n x = ∑ S ∈ supports Q n, weight Q n S * ker true n S x.1 x.2 := by
  rw [model_moduli]
  calc
    _ = ∑ q ∈ moduli Q, ∑ S ∈ supports Q n,
       if S ⊆ q.primeFactors then
          ((∏ p ∈ S, kp n p) * base n S q) * ker true n S x.1 x.2 else 0 := by
          refine sum_congr rfl fun q hq => ?_
          rw [← sum_filter]
          exact expand_modulus hq hab
    _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun S _ => ?_
          rw [← sum_filter, weight, mul_sum, sum_mul]
          rfl

theorem pool_coprime {X : ℕ} (h : Prepared X) {a b : ℕ} (ha : a ∈ pool X) (hb : b ∈ pool X) :
    ∀ p ∈ Nat.primesLE (limitQ X), ¬ p ∣ a*b := by
  obtain ⟨_,hq,_,_,_,_,hc,_⟩ := h
  intro p hp
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
  have hle' : p ≤ (limitQ X)^2 := hle.trans (Nat.le_self_pow (by decide) _)
  exact mult_coprime hp (mem_filter.mp ha).2 (mem_filter.mp hb).2
    (hle'.trans_lt (hc a ha).1) (hle'.trans_lt (hc b hb).1)

theorem recover {q r Q : ℕ} {S : Finset ℕ} (hq : q ∈ carriers Q S)
    (hr : r ∈ carriers Q S) (he : q.primeFactors \ S = r.primeFactors \ S) : q = r := by
  obtain ⟨hq,hqS⟩ := mem_filter.mp hq
  obtain ⟨hr,hrS⟩ := mem_filter.mp hr
  have h : q.primeFactors = r.primeFactors := by
    rw [← sdiff_union_of_subset hqS,he,sdiff_union_of_subset hrS]
  exact (Nat.prod_primeFactors_of_squarefree (mod_data hq).2.2.1).symm.trans
    ((congrArg prim h).trans (Nat.prod_primeFactors_of_squarefree (mod_data hr).2.2.1))

theorem base_bound (X n : ℕ) (S : Finset ℕ) :
    |∑ q ∈ carriers (limitQ X) S, base n S q| ≤ envelope X n := by
  let Q := limitQ X
  let rem := fun q : ℕ => q.primeFactors \ S
  let g := fun t : Finset ℕ => ∏ p ∈ t, |cp n p|
  have hi : Set.InjOn rem ↑(carriers Q S) := fun _ hq _ hr he => recover hq hr he
  have hs : (carriers Q S).image rem ⊆ (Nat.primesLE Q).powerset := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (sdiff_subset.trans (mod_data (mem_filter.mp hq).1).2.2.2)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [base,abs_prod,envelope,prod_one_add]
  change (∑ q ∈ carriers Q S, g (rem q)) ≤ ∑ t ∈ (Nat.primesLE Q).powerset, g t
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg fun _ _ => abs_nonneg _)

theorem kp_abs {n p : ℕ} (hd : ¬ p ∣ n) :
    |kp n p| = (p:ℝ)/((p:ℝ)-1)^2 := by
  rw [kp,ite_eq_right hd,abs_neg,abs_of_nonneg (by positivity)]

theorem kp_small {n p : ℕ} (he : Even n) (hp : Nat.Prime p) (hd : ¬ p ∣ n) :
    |kp n p| ≤ 1 := by
  have h2 : p ≠ 2 := fun ht => hd (ht.symm ▸ even_iff_two_dvd.mp he)
  have h : 3 ≤ p := by have := hp.two_le; omega
  have h3 : 3 ≤ (p:ℝ) := by exact_mod_cast h
  have hpm : 0 < (p:ℝ)-1 := by linarith
  rw [kp_abs hd,div_le_iff₀ (by positivity)]
  nlinarith

theorem kp_large {R : ℝ} {n p : ℕ} (hr : 0 < R) (hp : Nat.Prime p) (hd : ¬ p ∣ n)
    (hl : R < p) : |kp n p| ≤ 4/R := by
  have h := prime_two hp
  have hpm : 0 < (p:ℝ)-1 := by linarith
  rw [kp_abs hd,div_le_div_iff₀ (by positivity) hr]
  refine (mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg _)).trans ?_
  nlinarith

def near (X : ℕ) (S : Finset ℕ) := ∀ p ∈ S, (p:ℝ) ≤ log (log X)

def farSet (X n : ℕ) := (supports (limitQ X) n).filter (fun S => ¬ near X S)

def nearModel (X n : ℕ) (x : ℕ × ℕ) : ℝ :=
  ∑ S ∈ (supports (limitQ X) n).filter (near X),
    weight (limitQ X) n S * ker true n S x.1 x.2

theorem weight_bound {X n : ℕ} {S : Finset ℕ} (hr : 0 < log (log X)) (he : Even n)
    (h : S ∈ farSet X n) :
    |weight (limitQ X) n S| ≤ 4 / log (log X) * envelope X n := by
  obtain ⟨hs,hfar⟩ := mem_filter.mp h
  have data := (support_data hs).2
  unfold near at hfar
  push Not at hfar
  obtain ⟨p,hp,hl⟩ := hfar
  obtain ⟨hp',hd⟩ := data p hp
  rw [weight,abs_mul,abs_prod]
  refine mul_le_mul ?_ (base_bound X n S) (abs_nonneg _) (by positivity)
  rw [← prod_erase_mul S (fun p => |kp n p|) hp]
  have hrest : (∏ q ∈ S.erase p, |kp n q|) ≤ 1 := by
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
    intro q hq
    obtain ⟨hq',hdq⟩ := data q (mem_of_mem_erase hq)
    exact kp_small he hq' hdq
  exact (mul_le_of_le_one_left (abs_nonneg _) hrest).trans (kp_large hr hp' hd hl)

theorem period {X n : ℕ} (h : Prepared X) (hn : n ∈ E X) {S : Finset ℕ}
    (hs : S ∈ supports (limitQ X) n) (hnear : near X S) {p : ℕ} (hp : p ∈ S) : p ∣ W n := by
  have hX : (0:ℝ) < X := by
    have ht : 1 ≤ X := (Nat.one_le_pow 2 _ h.2.1).trans h.2.2.2.1
    positivity
  have h₁ : 0 < log X := zero_lt_one.trans_le h.1
  have h₂ : (X:ℝ) ≤ n := Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp hn).1).1
  have h₃ := Real.log_le_log h₁ (Real.log_le_log hX h₂)
  have hi : p ∈ Icc 1 (max 1 ⌊log (log n)⌋₊) := mem_Icc.mpr
    ⟨((support_data hs).2 p hp).1.pos,
      (Nat.le_floor ((hnear p hp).trans h₃)).trans (le_max_right _ _)⟩
  exact Finset.dvd_lcm (f := id) hi

theorem local_near {X n : ℕ} (h : Prepared X) (hn : n ∈ E X) :
    Local n (nearModel X n) := by
  intro x _ y _ h1 h2
  refine sum_congr rfl fun S hs => congrArg (fun z => weight (limitQ X) n S * z) ?_
  obtain ⟨hs,hnear⟩ := mem_filter.mp hs
  rw [← row_prod,← row_prod]
  refine prod_congr rfl fun p hp => ?_
  have hd := period h hn hs hnear hp
  have he : y.1*y.2 % p = x.1*x.2 % p :=
    (Nat.ModEq.of_dvd hd (show y.1 ≡ x.1 [MOD W n] from h1)).mul
      (Nat.ModEq.of_dvd hd (show y.2 ≡ x.2 [MOD W n] from h2))
  rw [row,row,he]

theorem far_eq {X n : ℕ} (h : Prepared X) {x : ℕ × ℕ}
    (ha : x.1 ∈ pool X) (hb : x.2 ∈ pool X) :
    model (limitQ X) n x - nearModel X n x =
      ∑ S ∈ farSet X n, weight (limitQ X) n S * ker true n S x.1 x.2 := by
  rw [model_supports x (pool_coprime h ha hb),sub_eq_iff_eq_add',nearModel,farSet]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem far_sum {X n : ℕ} {A B : Finset ℕ} (h : Prepared X)
    (ha : A ⊆ pool X) (hb : B ⊆ pool X) :
    (∑ x ∈ A ×ˢ B, (model (limitQ X) n x - nearModel X n x)) =
    ∑ S ∈ farSet X n, weight (limitQ X) n S * ∑ x ∈ A ×ˢ B, ker true n S x.1 x.2 := by
  simp_rw [mul_sum]
  rw [sum_comm (s := farSet X n)]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨ha',hb'⟩ := mem_product.mp hx
  exact far_eq h (ha ha') (hb hb')

theorem far_bound {X n : ℕ} {A B : Finset ℕ} (h : Prepared X) (hr : 0 < log (log X))
    (hb : BesselLaw) (he : Even n) (ha : A ⊆ pool X) (hm : B ⊆ pool X) :
    |∑ x ∈ A ×ˢ B, (model (limitQ X) n x - nearModel X n x)| ≤
      256 / log (log X) * envelope X n * ((Y X:ℝ)/log X)^2 := by
  have hd := hb (n := n) (D := farSet X n) h
    (fun _ hs => support_data (mem_filter.mp hs).1) ha hm
  rw [far_sum h ha hm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hn := envelope_nonneg X n
  calc
    _ ≤ ∑ S ∈ farSet X n, 4 / log (log X) * envelope X n *
        |∑ x ∈ A ×ˢ B, ker true n S x.1 x.2| := by
      refine sum_le_sum fun S hS => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (weight_bound hr he hS) (abs_nonneg _)
    _ ≤ 4 / log (log X) * envelope X n * (64*((Y X:ℝ)/log X)^2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

end Decompose

theorem upper_model {X n : ℕ} (h : Prepared X) (hr : 0 < Real.log (Real.log X))
    (hb : BesselLaw) (hn : n ∈ E X) :
    ∃ g, Local n g ∧ normCut n (fun x => model (limitQ X) n x - g x) ≤
      256 / Real.log (Real.log X) * envelope X n * ((Y X:ℝ)/Real.log X)^2 := by
  obtain ⟨hp,hm⟩ := h.2.2.2.2.2.1 n hn
  refine ⟨Decompose.nearModel X n,Decompose.local_near h hn,?_⟩
  obtain ⟨A,ha,B,hb',eq⟩ := norm_realize (n:=n)
    (fun x => model (limitQ X) n x - Decompose.nearModel X n x)
  rw [eq]
  exact Decompose.far_bound h hr hb (mem_filter.mp hn).2 (ha.trans hp) (hb'.trans hm)

def diag (n ℓ : ℕ) : ℝ :=
  ∑ x ∈ (rect n).filter (fun x =>
    x.1.Coprime ℓ ∧ x.2.Coprime ℓ ∧ Nat.ModEq ℓ (x.1*x.2) n), (avg n (F n) x - F n x)

-- SPDX-License-Identifier: Apache-2.0
-- Uses the progression estimates of PF17. The exchange of sums adapts
-- Rect.cut_flip from Conjectures.TriangleLogSaving.Fb03.Center.
namespace Forbid
variable {X n ℓ a b r q p : ℕ}

def interval (R : ℝ) := (Nat.primesLE ⌊40*R⌋₊) \ (Nat.primesLE ⌊2*R⌋₊)
def wheel (R : ℝ) := ∏ ℓ ∈ interval R, ℓ

lemma in_interval {R : ℝ} (h : ℓ ∈ interval R) :
    ℓ.Prime ∧ 2*R < (ℓ:ℝ) ∧ (ℓ:ℝ) ≤ 40*R := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  obtain ⟨h₁,hp⟩ := Nat.mem_primesLE.mp h₁
  have hgt : ⌊2*R⌋₊ < ℓ := lt_of_not_ge fun hle => h₂ (Nat.mem_primesLE.mpr ⟨hle,hp⟩)
  exact ⟨hp, (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt),
    (Nat.cast_le.mpr h₁).trans (Nat.floor_le (by
      by_contra! hn
      have : ⌊40*R⌋₊ = 0 := Nat.floor_of_nonpos hn.le
      exact hp.ne_zero (by omega)))⟩

lemma wheel_pos (R : ℝ) : 0 < wheel R := prod_pos fun _ h => (in_interval h).1.pos

lemma wheel_large :
    ∀ᶠ X : ℕ in atTop, (log X)^10 ≤ (wheel (log (log X)) : ℝ) := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  have hv : Tendsto (fun X : ℕ => 40 * log (log X)) atTop atTop :=
    hu.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop 1), hu.eventually (eventually_ge_atTop 1),
    hv.eventually (Chebyshev.tendsto_theta_div_atTop.eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))] with X hX hR hθ
  let R := log (log X)
  have h0 : 0 < R := by change 1 ≤ R at hR; linarith
  have h1 : 0 < log X := by linarith
  have hlow : 20 * R ≤ Chebyshev.theta (40*R) := by
    have hx : 1/2 < Chebyshev.theta (40*R)/(40*R) := hθ
    linarith [(lt_div_iff₀ (by positivity : 0 < 40*R)).mp hx]
  have hhigh : Chebyshev.theta (2*R) ≤ 3 * (2*R) :=
    (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
        (by positivity))
  have hsplit : wheel R * primorial ⌊2*R⌋₊ = primorial ⌊40*R⌋₊ := by
    rw [primorial_eq_prod_primesLE, primorial_eq_prod_primesLE]
    exact prod_sdiff (Nat.primesLE_mono (Nat.floor_mono (by linarith : 2*R ≤ 40*R)))
  have hW := wheel_pos R
  have hP := primorial_pos ⌊2*R⌋₊
  have he : log (wheel R) + Chebyshev.theta (2*R) = Chebyshev.theta (40*R) := by
    rw [Chebyshev.theta_eq_log_primorial, Chebyshev.theta_eq_log_primorial,
      ← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul, hsplit]
  apply (Real.log_le_log_iff (by positivity) (Nat.cast_pos.mpr hW)).mp
  rw [Real.log_pow]
  norm_num
  change 10 * R ≤ log (wheel R)
  linarith

lemma wheel_choice {R : ℝ} (hn : ¬wheel R ∣ n) :
    ∃ ℓ ∈ interval R, ¬ℓ ∣ n := by
  by_contra! h
  exact hn (prod_primes_dvd n (fun _ hp => (in_interval hp).1.prime) h)

structure Context (X : ℕ) : Prop where
  big : 128^3 ≤ X
  hl : 40 ≤ log X
  hr : 1 ≤ log (log X)
  ready : Prepared X
  sw : ∀ u q a : ℕ, PF.cut X - 1 ≤ u → u ≤ X → 1 ≤ q →
    (q:ℝ) ≤ (log X)^1000 → Nat.Coprime a q →
    |PF.θap u q a - (u:ℝ)/q.totient| ≤ (u:ℝ)/(log X)^1001

lemma ready : ∀ᶠ X : ℕ in atTop, Context X := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (128^3:ℕ), ht.eventually (eventually_ge_atTop 40),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    Rect.prepare_pool, PF.arc_sw 1000 1001] with X h1 h2 h3 h4 h5
  exact ⟨h1,h2,h3,h4,h5⟩

lemma w_mod (h : Context X) (hn : n ∈ E X) (hℓ : ℓ ∈ interval (log (log X))) :
    (W n).Coprime ℓ ∧ 1 ≤ W n ∧ W n ≤ limitQ X ∧ ℓ ≤ limitQ X := by
  obtain ⟨hx,hx'⟩ := mem_Ico.mp (mem_filter.mp hn).1
  obtain ⟨hprime,hlo,hhi⟩ := in_interval hℓ
  have h1 := h.hl
  have h2 := h.hr
  have hX : 0 < X := by have := h.big; omega
  have hXr : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have hL : 0 < log X := by linarith
  have hnL : log X ≤ log n :=
    Real.log_le_log hXr (by exact_mod_cast hx)
  have hlog : log (2*(X:ℝ)) = log 2 + log X :=
    Real.log_mul (by norm_num) hXr.ne'
  have hq : log n ≤ log (2*(X:ℝ)) :=
    Real.log_le_log (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n) (by exact_mod_cast hx'.le)
  have hl1 : 1 ≤ log n := by linarith
  have hr1 : 1 ≤ log (log n) := h2.trans (Real.log_le_log hL hnL)
  have hr2 : log (log n) ≤ 2 * log (log X) := by
    rw [two_mul, ← Real.log_mul hL.ne' hL.ne']
    exact Real.log_le_log (by linarith)
      (by nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  set w := max 1 ⌊log (log n)⌋₊
  have hw : (w:ℝ) ≤ log (log n) := by
    unfold w
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le hr1 (Nat.floor_le (by linarith))
  have hwp : 0 < W n := Nat.lcmUpto_pos w
  have hwℓ : (W n).Coprime ℓ := by
    refine (hprime.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have hp' : ℓ ∈ (Nat.lcmUpto w).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hprime,hd,hwp.ne'⟩
    rw [Nat.primeFactors_lcmUpto] at hp'
    exact hlo.not_ge ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp')).trans (hw.trans hr2))
  refine ⟨hwℓ, hwp, Nat.le_floor ?_, Nat.le_floor ?_⟩
  · have hψ := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg w)
    rw [Chebyshev.psi_eq_log_lcmUpto] at hψ
    have h4 : log 4 + 4 ≤ 240 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    have hv : log (W n) ≤ 240 * log (log (2*(X:ℝ))) :=
      hψ.trans (mul_le_mul h4 (hw.trans (Real.log_le_log (by linarith) hq)) (Nat.cast_nonneg w)
        (by norm_num))
    apply (Real.log_le_log_iff (Nat.cast_pos.mpr hwp) (pow_pos (by linarith : 0 < log (2*(X:ℝ))) _)).mp
    simpa only [Real.log_pow,Nat.cast_ofNat] using hv
  · calc (ℓ:ℝ) ≤ 40 * log (log X) := hhi
         _ ≤ log (2*(X:ℝ)) ^ 2 := by nlinarith [Real.log_le_sub_one_of_pos hL]
         _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

lemma m_band (h : Context X) (hn : n ∈ E X) :
    ∃ r : ℕ, PF.cut X - 1 ≤ 9*r ∧ 10*r ≤ X ∧ Y X ≤ 30*r ∧
      ∀ p ∈ Ioc (9*r) (10*r), Nat.Prime p → p ∈ M n := by
  obtain ⟨hx,hx'⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hb := h.big
  let r := n.sqrt / 10
  have hsq : 100 ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have h0 : 10 ≤ r := by unfold r; omega
  have hl : 10*r ≤ n.sqrt := by unfold r; omega
  have hu : n.sqrt + 1 ≤ 11*r := by unfold r; omega
  have hn1 : n < (11*r)^2 :=
    (Nat.sqrt_lt'.mp (by omega : n.sqrt < 11*r))
  have hn2 : (10*r)^2 ≤ n := Nat.le_sqrt'.mp hl
  refine ⟨r,?_,?_,?_,?_⟩
  · rw [PF.cut,Nat.add_sub_cancel]
    by_contra! hh
    have h₁ := Nat.pow_le_pow_left hh.le 3
    have h₂ : (Nat.nthRoot 3 X)^3 ≤ X := (Nat.le_nthRoot_iff (by decide)).mp le_rfl
    have h₃ : r^2 ≤ r^3 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith only [h₁,h₂,h₃,hn1,hx,sq_nonneg (r:ℤ)]
  · nlinarith
  · unfold Y
    exact Nat.sqrt_lt'.mpr (by nlinarith)
  · intro p hp hp'
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hp
    have h₃ := Nat.pow_le_pow_left h₁.le 2
    have h₄ := (Nat.pow_le_pow_left h₂ 2).trans hn2
    exact mem_filter.mpr ⟨mem_range.mpr (by nlinarith), hp', by nlinarith, h₄⟩

lemma arc_lower (h : Context X) (hlo : PF.cut X - 1 ≤ 9*r) (hhi : 10*r ≤ X)
    (hq : 1 ≤ q) (hq' : q ≤ (limitQ X)^2) (ha : a.Coprime q) :
    (r:ℝ) ≤ 2 * q.totient * (PF.θap (10*r) q a - PF.θap (9*r) q a) := by
  have hl := h.hl
  have hl0 : 0 < log X := by linarith
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hu : (q:ℝ) ≤ (log X)^1000 :=
    (Nat.cast_le.mpr hq').trans (by simpa using h.ready.2.2.1)
  have hqty : (q.totient:ℝ) ≤ (log X)^1000 :=
    (Nat.cast_le.mpr (Nat.totient_le q)).trans hu
  have hden : 40*q.totient ≤ (log X)^1001 := by
    rw [pow_succ']
    exact mul_le_mul hl hqty (Nat.cast_nonneg _) hl0.le
  have he (u : ℕ) (h₁ : PF.cut X - 1 ≤ u) (h₂ : u ≤ X) :
      |(q.totient:ℝ) * PF.θap u q a - u| ≤ (u:ℝ)/40 := by
    have hsw := h.sw u q a h₁ h₂ hq hu ha
    have hv := mul_le_mul_of_nonneg_left
      (hsw.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden)) ht.le
    rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht, mul_sub, mul_div_cancel₀ _ ht.ne'] at hv
    exact hv.trans_eq (by field_simp)
  have h₃ := (abs_le.mp (he (10*r) (by omega) hhi)).1
  have h₄ := (abs_le.mp (he (9*r) hlo (by omega))).2
  push_cast at h₃ h₄
  linarith only [h₃,h₄,Nat.cast_nonneg (α:=ℝ) r]

lemma class_lower (h : Context X) (hn : n ∈ E X)
    (hq : 1 ≤ q) (hq' : q ≤ (limitQ X)^2) (ha : a.Coprime q) :
    (Y X:ℝ) ≤ 60 * q.totient * log X *
      (((M n).filter (fun p => Nat.ModEq q p a)).card:ℝ) := by
  obtain ⟨r,hlo,hhi,hY,hM⟩ := m_band h hn
  have hh : PF.θap (10*r) q a - PF.θap (9*r) q a =
      ∑ p ∈ Ioc (9*r) (10*r), if Nat.ModEq q p a then PF.theta p else 0 := by
    rw [eq_comm,eq_sub_iff_add_eq,add_comm]
    exact sum_Ioc_consecutive _ (Nat.zero_le _) (by omega)
  let A := (Ioc (9*r) (10*r)).filter fun p => Nat.ModEq q p a
  have hA : A.filter Nat.Prime ⊆ (M n).filter fun p => Nat.ModEq q p a := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hM x hx hp,he⟩
  have hB : PF.θap (10*r) q a - PF.θap (9*r) q a ≤
      log X * (((M n).filter (fun p => Nat.ModEq q p a)).card:ℝ) := by
    rw [hh, ← sum_filter]
    change ∑ p ∈ A, PF.theta p ≤ _
    rw [show (∑ p ∈ A, PF.theta p) = ∑ p ∈ A.filter Nat.Prime, log p by
      simp only [sum_filter,PF.theta]]
    calc _ ≤ ∑ _p ∈ A.filter Nat.Prime, log X := by
           refine sum_le_sum fun p hp => ?_
           have hi := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
           exact Real.log_le_log (Nat.cast_pos.mpr (mem_filter.mp hp).2.pos)
             (Nat.cast_le.mpr (hi.trans hhi))
         _ ≤ _ := by
           rw [sum_const,nsmul_eq_mul,mul_comm]
           exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hA))
             (Real.log_natCast_nonneg X)
  have hC := (arc_lower h hlo hhi hq hq' ha).trans
    (mul_le_mul_of_nonneg_left hB (by positivity))
  have h₁ : (Y X:ℝ) ≤ 30*r := by exact_mod_cast hY
  linarith only [h₁,hC]

def lane (T : Finset ℕ) (w x : ℕ) := T.filter fun y => y % w = x % w

def avoid (n ℓ : ℕ) := (rect n).filter (fun x =>
    x.1.Coprime ℓ ∧ x.2.Coprime ℓ ∧ Nat.ModEq ℓ (x.1*x.2) n)

def selected (n ℓ p b : ℕ) := (lane (M n) (W n) b).filter fun y =>
  p.Coprime ℓ ∧ y.Coprime ℓ ∧ Nat.ModEq ℓ (p*y) n

lemma pool_unit (h : Context X) (hp : p ∈ pool X) (hq : 1 ≤ q) (hq' : q ≤ limitQ X) :
    p.Coprime q := by
  have h₁ := (h.ready.2.2.2.2.2.2.1 p hp).1
  have h₂ := hq'.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)
  exact (mem_filter.mp hp).2.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hq (h₂.trans_lt h₁))

lemma class_upper (h : Context X) (hn : n ∈ E X) (hb : b ∈ M n)
    (hw : 1 ≤ W n) (hw' : W n ≤ limitQ X) :
    ((lane (M n) (W n) b).card:ℝ) * (W n).totient * log X ≤ 8 * Y X := by
  have hM := (h.ready.2.2.2.2.2.1 n hn).2
  have hred : b % W n ∈ reduced (W n) := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hw),?_⟩
    rw [Nat.Coprime,(Nat.mod_modEq b (W n)).gcd_eq]
    exact pool_unit h (hM hb) hw hw'
  have hupper := (h.ready.2.2.2.2.2.2.2.2 _ hw
    (hw'.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)) _ hred).2
  refine le_trans ?_ hupper
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hM)))
      (Nat.cast_nonneg _)) (Real.log_natCast_nonneg X)

lemma crt_label (hℓ : ℓ.Prime) (hℓn : ¬ ℓ ∣ n)
    (hw : (W n).Coprime ℓ) (hm : b.Coprime (W n)) (hp : p.Coprime ℓ) :
    ∃ z, Nat.Coprime z (W n * ℓ) ∧ Nat.ModEq (W n) z b ∧ Nat.ModEq ℓ (p*z) n := by
  obtain ⟨y,hy,hy'⟩ := Nat.chineseRemainder hp 0 n
  obtain ⟨a,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hy
  have hc : (p*a).Coprime ℓ := by
    rw [Nat.Coprime,hy'.gcd_eq]
    exact (hℓ.coprime_iff_not_dvd.mpr hℓn).symm
  have ha := (Nat.coprime_mul_iff_left.mp hc).2
  obtain ⟨z,hz₁,hz₂⟩ := Nat.chineseRemainder hw b a
  refine ⟨z,Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩,hz₁,(hz₂.mul_left p).trans hy'⟩
  · rwa [Nat.Coprime, hz₁.gcd_eq]
  · rwa [Nat.Coprime, hz₂.gcd_eq]

lemma quota (h : Context X) (hn : n ∈ E X) (hℓ : ℓ ∈ interval (log (log X)))
    (hℓn : ¬ ℓ ∣ n) (hp : p ∈ P n) (hb : b ∈ M n) :
    ((lane (M n) (W n) b).card:ℝ) ≤ 480 * ℓ * ((selected n ℓ p b).card:ℝ) := by
  obtain ⟨hw,hw₁,hw₂,hℓQ⟩ := w_mod h hn hℓ
  have hpr := (in_interval hℓ).1
  obtain ⟨hp',hm'⟩ := h.ready.2.2.2.2.2.1 n hn
  have hpc := pool_unit h (hp' hp) hpr.one_le hℓQ
  have hmc := pool_unit h (hm' hb) hw₁ hw₂
  obtain ⟨z, hz, hz₁, hz₂⟩ := crt_label hpr hℓn hw hmc hpc
  have hsub : ((M n).filter (fun x => Nat.ModEq (W n * ℓ) x z)) ⊆ selected n ℓ p b := by
    intro m hx
    obtain ⟨hx,hz'⟩ := mem_filter.mp hx
    obtain ⟨hwz,hℓz⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hw).mpr hz'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hwz.trans hz₁⟩,hpc,
      pool_unit h (hm' hx) hpr.one_le hℓQ,(hℓz.mul_left _).trans hz₂⟩
  have hprod : W n * ℓ ≤ (limitQ X)^2 := (Nat.mul_le_mul hw₂ hℓQ).trans_eq (sq _).symm
  have hm := class_lower h hn (Nat.mul_pos hw₁ hpr.one_le) hprod hz
  rw [Nat.totient_mul hw, Nat.cast_mul] at hm
  have hL : 0 < log X := by linarith [h.hl]
  have hV : 0 < ((W n).totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hw₁)
  have hv : (ℓ.totient:ℝ) ≤ ℓ := Nat.cast_le.mpr (Nat.totient_le ℓ)
  have hx : (Y X:ℝ) ≤ 60 * ((W n).totient * (ℓ:ℝ)) * log X *
      ((selected n ℓ p b).card:ℝ) := hm.trans (by gcongr)
  apply le_of_mul_le_mul_right _ (mul_pos hV hL)
  linarith only [class_upper h hn hb hw₁ hw₂,hx]

def slot (D : Finset (ℕ × ℕ)) (w : ℕ) (x : ℕ × ℕ) :=
  D.filter fun y => y.1 % w = x.1 % w ∧ y.2 % w = x.2 % w

lemma full_slot (n : ℕ) (x : ℕ × ℕ) :
    slot (rect n) (W n) x =
      lane (P n) (W n) x.1 ×ˢ lane (M n) (W n) x.2 := by
  ext y
  simp only [lane,slot,rect,mem_filter,mem_product]
  tauto

lemma diag_slot (n ℓ : ℕ) (x : ℕ × ℕ) :
    ((slot (avoid n ℓ) (W n) x).card:ℝ) =
      ∑ p ∈ lane (P n) (W n) x.1, ((selected n ℓ p x.2).card:ℝ) := by
  have hsplit : slot (avoid n ℓ) (W n) x =
      (slot (rect n) (W n) x).filter (fun y =>
        y.1.Coprime ℓ ∧ y.2.Coprime ℓ ∧ Nat.ModEq ℓ (y.1*y.2) n) := by
    ext y
    simp only [slot,avoid,mem_filter]
    tauto
  rw [hsplit,full_slot,← sum_boole,sum_product]
  refine sum_congr rfl fun p _ => ?_
  rw [selected,← sum_boole]

lemma slot_quota (h : Context X) (hn : n ∈ E X) (hℓ : ℓ ∈ interval (log (log X)))
    (hℓn : ¬ ℓ ∣ n) (x : ℕ × ℕ) (hx : x ∈ rect n) :
    ((slot (rect n) (W n) x).card:ℝ) ≤
      480 * ℓ * ((slot (avoid n ℓ) (W n) x).card:ℝ) := by
  rw [full_slot, card_product, Nat.cast_mul, diag_slot, mul_sum, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ hp => quota h hn hℓ hℓn (mem_filter.mp hp).1 (mem_product.mp hx).2

lemma forbidden (h : Context X) (hn : n ∈ E X) (hℓ : ℓ ∈ interval (log (log X)))
    (x : ℕ × ℕ) (hx : x ∈ avoid n ℓ) : F n x = 0 := by
  rcases x with ⟨p,b⟩
  obtain ⟨hr,_,_,he⟩ := mem_filter.mp hx
  obtain ⟨hp,hb⟩ := mem_product.mp hr
  have hp' := (h.ready.2.2.2.2.2.1 n hn).1 hp
  have hℓQ := (w_mod h hn hℓ).2.2.2
  have hlt : ℓ < p := (hℓQ.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans_lt
    (h.ready.2.2.2.2.2.2.1 p hp').1
  obtain ⟨_,_,_,h₁⟩ := mem_filter.mp hp
  obtain ⟨_,hb₁,h₂,h₃⟩ := mem_filter.mp hb
  have hpb : 2*p < b := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  have hpm : p*b+p*b ≤ n := by nlinarith only [Nat.mul_le_mul_right b hpb.le,h₃]
  have h₄ : ℓ < n-p*b := by have : p ≤ p*b := Nat.le_mul_of_pos_right p hb₁.pos; omega
  have hd : ℓ ∣ n-p*b := (Nat.modEq_iff_dvd' (by omega : p*b ≤ n)).mp he
  refine ite_eq_right fun hq => ?_
  exact h₄.ne (((Nat.dvd_prime hq).mp hd).resolve_left (in_interval hℓ).1.ne_one)

lemma exchange (n : ℕ) (D : Finset (ℕ × ℕ)) :
    (∑ x ∈ D, avg n (F n) x) = ∑ y ∈ rect n,
      (((slot D (W n) y).card:ℝ) / (slot (rect n) (W n) y).card) * F n y := by
  let L := fun x : ℕ × ℕ => (x.1 % W n, x.2 % W n)
  have he : (∑ x ∈ D, (∑ y ∈ (rect n).filter (fun y => L y = L x), F n y) /
      ((rect n).filter (fun y => L y = L x)).card) =
      ∑ x ∈ D, ∑ y ∈ rect n, if L x = L y then F n y /
        ((rect n).filter (fun z => L z = L y)).card else 0 := by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_div,← sum_filter]
    have hm : ((rect n).filter fun y => L x = L y) = ((rect n).filter fun y => L y = L x) := by
      ext y
      simp only [mem_filter,eq_comm (a := L x)]
    rw [hm]
    refine sum_congr rfl fun y hy => ?_
    simp only [(mem_filter.mp hy).2]
  have hf : (∑ x ∈ D, ∑ y ∈ rect n, if L x = L y then F n y /
      ((rect n).filter (fun z => L z = L y)).card else 0) =
      ∑ y ∈ rect n, (((D.filter (fun x => L x = L y)).card:ℝ) /
        ((rect n).filter (fun x => L x = L y)).card) * F n y := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    ring
  simpa only [L,Prod.mk.injEq,slot,avg] using he.trans hf

lemma diag_lower (h : Context X) (hn : n ∈ E X) (hℓ : ℓ ∈ interval (log (log X)))
    (hℓn : ¬ ℓ ∣ n) : H n ≤ 480 * ℓ * diag n ℓ := by
  have he : diag n ℓ = ∑ x ∈ avoid n ℓ, avg n (F n) x := by
    refine sum_congr rfl fun x hx => ?_
    rw [forbidden h hn hℓ x hx,sub_zero]
  rw [he,exchange,mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hpos : 0 < ((slot (rect n) (W n) x).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl,rfl⟩⟩)
  have hq := slot_quota h hn hℓ hℓn x hx
  rw [← mul_assoc,← mul_div_assoc]
  have hF : 0 ≤ F n x := by unfold F; split <;> norm_num
  exact le_mul_of_one_le_left hF ((one_le_div hpos).mpr hq)

lemma k_nonneg (n : ℕ) : 0 ≤ K n :=
  (abs_nonneg _).trans (norm_bound _ (Subset.refl (P n)) (Subset.refl (M n)))

lemma h_upper (h : Context X) (hn : n ∈ E X) : H n ≤ 8*(X:ℝ) := by
  obtain ⟨hp, hm⟩ := h.ready.2.2.2.2.2.1 n hn
  have hcard : (pool X).card ≤ Y X :=
    (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
  calc _ ≤ ∑ _x ∈ rect n, (1:ℝ) := by
             refine sum_le_sum fun x _ => ?_
             unfold F
             split <;> norm_num
       _ = ((P n).card:ℝ) * ((M n).card:ℝ) := by simp [rect]
       _ ≤ (Y X:ℝ)^2 := by
             rw [sq]
             exact_mod_cast Nat.mul_le_mul ((card_le_card hp).trans hcard) ((card_le_card hm).trans hcard)
       _ ≤ _ := h.ready.2.2.2.2.1

def missed (X d : ℕ) := (E X).filter fun n => d ∣ n

lemma missed_count (X d : ℕ) (hx : 0 < X) (hd : 0 < d) :
    ((missed X d).card:ℝ) * d ≤ 2 * (X:ℝ) := by
  have hdiv : (missed X d).card ≤ (Icc 1 (2*X/d)).card := by
    refine card_le_card_of_injOn (fun n => n/d) ?_ ?_
    · intro n hn
      obtain ⟨hn,hdn⟩ := mem_filter.mp hn
      obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp (mem_filter.mp hn).1
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hx.trans_le hn₁) hdn) hd,
        Nat.div_le_div_right hn₂.le⟩
    · intro n hn m hm he
      have hx' := congrArg (fun b => d*b) he
      rwa [Nat.mul_div_cancel' (mem_filter.mp hn).2, Nat.mul_div_cancel' (mem_filter.mp hm).2] at hx'
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hdiv
  exact_mod_cast (Nat.mul_le_mul_right d hdiv).trans (Nat.div_mul_le_self _ _)

lemma missed_mass (h : Context X) (hd : (log X)^10 ≤ (wheel (log (log X)):ℝ)) :
    (log X)^10 * (∑ n ∈ missed X (wheel (log (log X))), H n) ≤ 16 * (X:ℝ)^2 := by
  let d := wheel (log (log X))
  have hx : 0 < X := by have := h.big; omega
  have hb : (∑ n ∈ missed X d, H n) ≤ ((missed X d).card:ℝ) * (8*X) := by
    refine (sum_le_sum (g := fun _ => 8*(X:ℝ)) ?_).trans_eq (by simp [nsmul_eq_mul])
    exact fun _ hn => h_upper h (mem_filter.mp hn).1
  calc _ ≤ (log X)^10 * (((missed X d).card:ℝ) * (8*X)) :=
             mul_le_mul_of_nonneg_left hb (by positivity)
       _ ≤ (d:ℝ) * (((missed X d).card:ℝ) * (8*X)) :=
             mul_le_mul_of_nonneg_right hd (by positivity)
       _ = (((missed X d).card:ℝ) * d) * (8*X) := by ring
       _ ≤ (2*(X:ℝ)) * (8*X) :=
             mul_le_mul_of_nonneg_right (missed_count X d hx (wheel_pos _)) (by positivity)
       _ = _ := by ring

lemma half {c : ℝ} (hc : 0 < c) (h : Context X)
    (hd : (log X)^10 ≤ (wheel (log (log X)):ℝ)) (hl : 32/c ≤ log X)
    (hmany : c*(X:ℝ)^2 ≤ (log X)^3 * ∑ n ∈ E X, H n) :
    2 * (∑ n ∈ missed X (wheel (log (log X))), H n) ≤ ∑ n ∈ E X, H n := by
  have h0 : 0 < log X := by linarith [h.hl]
  have h32 : 32 ≤ (log X)^7 * c :=
    (div_le_iff₀ hc).mp (hl.trans (le_self_pow₀ (by linarith [h.hl]) (by decide)))
  apply le_of_mul_le_mul_left _ (pow_pos h0 10)
  calc _ ≤ 32 * (X:ℝ)^2 := by linarith only [missed_mass h hd]
       _ ≤ ((log X)^7 * c) * (X:ℝ)^2 := mul_le_mul_of_nonneg_right h32 (by positivity)
       _ = (log X)^7 * (c*(X:ℝ)^2) := by ring
       _ ≤ (log X)^7 * ((log X)^3 * ∑ n ∈ E X, H n) :=
             mul_le_mul_of_nonneg_left hmany (by positivity)
       _ = _ := by ring

lemma all_mass (hdiag : ∀ n ℓ : ℕ, ℓ.Prime → diag n ℓ ≤ 4 * K n)
    (h : Context X) :
    (∑ n ∈ E X, H n) ≤ (∑ n ∈ missed X (wheel (log (log X))), H n) +
      76800 * log (log X) * (∑ n ∈ E X, K n) := by
  rw [missed,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have hK := k_nonneg n
  split
  · have hR := h.hr
    exact le_add_of_nonneg_right (by positivity)
  · next hd =>
    obtain ⟨ℓ,hℓ,hℓn⟩ := wheel_choice hd
    obtain ⟨hp,_,hu⟩ := in_interval hℓ
    rw [zero_add]
    calc H n ≤ 480 * ℓ * diag n ℓ := diag_lower h hn hℓ hℓn
         _ ≤ 480 * ℓ * (4 * K n) := mul_le_mul_of_nonneg_left (hdiag n ℓ hp) (by positivity)
         _ ≤ 480 * (40 * log (log X)) * (4 * K n) := by gcongr
         _ = _ := by ring

end Forbid

theorem lower (hdiag : ∀ n ℓ : ℕ, ℓ.Prime → diag n ℓ ≤ 4 * K n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (∑ n ∈ E X, H n) ≤ Real.log (Real.log X) * ∑ n ∈ E X, K n := by
  obtain ⟨c,hc,hX⟩ := Rect.many
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨1/153600, by norm_num, ?_⟩
  filter_upwards [Forbid.ready, Forbid.wheel_large, ht.eventually (eventually_ge_atTop (32/c)),
    hX] with X h hd hl hm
  linarith only [Forbid.half hc h hd hl hm,Forbid.all_mass hdiag h]

namespace Signs

def sign (b : Bool) : ℝ := if b then 1 else -1
variable {α : Type} [Fintype α] [DecidableEq α]

lemma ortho (a b : α) :
    (∑ f : α → Bool, sign (f a) * sign (f b)) =
      if a=b then (Fintype.card (α → Bool):ℝ) else 0 := by
  by_cases he : a=b
  · subst b
    have h (f : α → Bool) : sign (f a) * sign (f a) = 1 := by
      rw [sign];split <;> norm_num
    simp [h]
  rw [ite_eq_right he]
  let flip (f : α → Bool) := fun x => if x = a then !(f x) else f x
  refine sum_involution (fun f _ => flip f) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro f _
    simp only [flip,ite_true,Ne.symm he,ite_false]
    cases f a <;> cases f b <;> norm_num [sign]
  · intro f _ _ h
    have q := congrFun h a
    simp [flip] at q
  · intro f _
    funext x
    by_cases h : x=a <;> simp [flip,h]

lemma subrect (n : ℕ) {A B : Finset ℕ} (hA : A ⊆ P n) (hB : B ⊆ M n)
    (u v : ℕ → Bool) (b c : Bool) :
    |∑ x ∈ A ×ˢ B, if u x.1 = b ∧ v x.2 = c then F n x - avg n (F n) x else 0| ≤ K n := by
  rw [← sum_filter,filter_product (fun i => u i=b) (fun j => v j=c)]
  exact norm_bound _ ((filter_subset _ _).trans hA) ((filter_subset _ _).trans hB)

lemma signed (n : ℕ) {A B : Finset ℕ} (hA : A ⊆ P n) (hB : B ⊆ M n)
    (u v : ℕ → Bool) :
    (∑ x ∈ A ×ˢ B, sign (u x.1) * sign (v x.2) * (avg n (F n) x - F n x)) ≤ 4*K n := by
  let R := fun (b c : Bool) (x : ℕ × ℕ) =>
    if u x.1=b ∧ v x.2=c then F n x - avg n (F n) x else 0
  have e (x : ℕ × ℕ) : sign (u x.1) * sign (v x.2) * (avg n (F n) x - F n x) =
      R true false x + R false true x - R false false x - R true true x := by
    unfold R sign
    cases u x.1 <;> cases v x.2 <;> simp
  have h (i j) : |∑ x ∈ A ×ˢ B, R i j x| ≤ K n := subrect n hA hB u v i j
  simp only [e,sum_sub_distrib,sum_add_distrib]
  linarith only [(abs_le.mp (h true false)).2,(abs_le.mp (h false true)).2,
    (abs_le.mp (h true true)).1,(abs_le.mp (h false false)).1]

lemma coincidence (n : ℕ) {A B : Finset ℕ} (hA : A ⊆ P n) (hB : B ⊆ M n)
    (u v : ℕ → α) :
    (∑ x ∈ (A ×ˢ B).filter (fun x => u x.1 = v x.2), (avg n (F n) x - F n x)) ≤ 4*K n := by
  let Z := Fintype.card (α → Bool)
  have hp : (0:ℝ)<Z := by exact_mod_cast (show 0 < Z from Fintype.card_pos)
  have h := sum_le_sum (s:=univ) (fun f _ => signed n hA hB (f ∘ u) (f ∘ v))
  simp only [Function.comp_apply,sum_const,card_univ,nsmul_eq_mul] at h
  rw [sum_comm] at h
  simp only [← sum_mul,ortho,ite_mul,zero_mul] at h
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum,sum_filter]
  exact h

end Signs

theorem diagBound (n ℓ : ℕ) (hp : ℓ.Prime) : diag n ℓ ≤ 4 * K n := by
  let : Fact ℓ.Prime := ⟨hp⟩
  let A := (P n).filter fun i => i.Coprime ℓ
  let B := (M n).filter fun i => i.Coprime ℓ
  let u := fun p : ℕ => (p : ZMod ℓ)
  let v := fun m : ℕ => (n : ZMod ℓ) / (m : ZMod ℓ)
  have eq : (rect n).filter (fun x =>
      x.1.Coprime ℓ ∧ x.2.Coprime ℓ ∧ Nat.ModEq ℓ (x.1*x.2) n) =
        (A ×ˢ B).filter (fun x => u x.1 = v x.2) := by
    ext x
    simp only [A,B,rect,mem_filter,mem_product,u,v]
    by_cases h : x.2.Coprime ℓ
    · have hz := ((ZMod.isUnit_iff_coprime _ _).mpr h).ne_zero
      rw [eq_div_iff hz,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
      tauto
    · tauto
  rw [diag,eq]
  exact Signs.coincidence (A:=A) (B:=B) n (filter_subset _ _) (filter_subset _ _) u v

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach Proofs Fb03.Tiny and Fb03.Combine estimates.
-- Retain a factor of log log X and allow the local approximant to vary with n.
namespace UpperLoss
open scoped BigOperators
variable {X n : ℕ}
private theorem cycle_scalar {x u a v q w s : ℝ}
    (ha : x^4 ≤ u^4*a)
    (hb : a^4 ≤ 256*v^3*q)
    (hc : q^8 ≤ w^6*s^4*v^7) :
    x^128 ≤ 256^8 * u^128 * v^31 * w^6 * s^4 := by
  calc
    _ = (x^4)^32 := by rw [← pow_mul]
    _ ≤ (u^4*a)^32 := pow_le_pow_left₀ (by positivity) ha _
    _ = u^128*(a^4)^8 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ u^128*(256*v^3*q)^8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
    _ = u^128*(256*v^3)^8*q^8 := by rw [mul_pow _ q, mul_assoc]
    _ ≤ u^128*(256*v^3)^8*(w^6*s^4*v^7) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

private theorem compensate {A B C u w v L x y ε : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hy : 0 ≤ y) (he : 0 < ε)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hv : 0 ≤ v) (hL : 1 ≤ L)
    (h1 : u ≤ 40*y) (h2 : v ≤ A*L^4) (h3 : w ≤ B*L^3)
    (h4 : x^128 ≤ 256^8 * u^128 * v^31 * w^6 * (C/L^100)^4)
    (hs : (256:ℝ)^8 * 40^128 * A^31 * B^6 * C^4 / ε^128 ≤ L) :
    L^2 * x ≤ ε*y := by
  have hl : 0 < L := by linarith
  have hp : 256^8 * 40^128 * A^31 * B^6 * C^4 ≤ L^2 * ε^128 :=
    ((div_le_iff₀ (by positivity)).mp hs).trans (by
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hL (by decide)) (by positivity))
  apply le_of_pow_le_pow_left₀ (show 128 ≠ 0 by decide) (by positivity)
  rw [mul_pow (L^2)]
  calc
    _ ≤ (L^2)^128 * (256^8 * (40*y)^128 * (A*L^4)^31 * (B*L^3)^6 * (C/L^100)^4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine h4.trans ?_
      gcongr
    _ = y^128 * (256^8 * 40^128 * A^31 * B^6 * C^4) / L^2 := by
      field_simp
    _ ≤ y^128 * (L^2 * ε^128) / L^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ = _ := by field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1100000 in
theorem refined :
    ∀ᶠ X : ℕ in atTop, log (log X) * (log X)^2 *
      (∑ n ∈ E X, normCut n (core X n)) ≤ (X:ℝ)^2 := by
  obtain ⟨A,hA,hv⟩ := moment
  obtain ⟨B,hB,hw⟩ := collision
  obtain ⟨C,hC,hf⟩ := flat
  let P := (256:ℝ)^8 * 40^128 * A^31 * B^6 * C^4
  have hP : 0 < P := by unfold P;positivity
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := (isLittleO_log_rpow_rpow_atTop (128:ℝ) (show (0:ℝ) < 1 by simp)).bound
    (show 0 < 1/P by exact one_div_pos.mpr hP)
  filter_upwards [hv, hw, hf, to_cycle, ht.eventually he, ht.eventually (eventually_gt_atTop 1),
    eventually_ge_atTop (2:ℕ)] with X h1 h2 h3 h4 h5 h6' h7
  have h6 : 1 ≤ log (X:ℝ) := h6'.le
  let R := log (log X)
  have hr : 0 < R := log_pos h6'
  have hh : P / (1/R)^128 ≤ log X := by
    simp only [Function.comp_apply, Real.norm_eq_abs, rpow_one, rpow_ofNat,
      abs_of_nonneg (log_natCast_nonneg X),abs_of_nonneg (show 0 ≤ log (log X) ^ 128 by positivity)] at h5
    rw [one_div,inv_pow,div_inv_eq_mul]
    dsimp only [R]
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hP] at h5
    rwa [mul_comm]
  have hx : (2:ℝ) ≤ X := by exact_mod_cast h7
  have hY : (Y X:ℝ)^2 ≤ 8 * X := by
    have hh := Nat.sqrt_le' (2*X)
    have ha : 1 ≤ Nat.sqrt (2*X) := Nat.le_sqrt'.mpr (by omega)
    unfold Y
    exact_mod_cast (show (Nat.sqrt (2*X)+1)^2 ≤ 8*X by nlinarith only [hh,ha])
  have hu : (Y X:ℝ)^2 * ((4*X+1:ℕ):ℝ) ≤ 40 * (X:ℝ)^2 := by
    push_cast
    nlinarith only [hx, mul_le_mul_of_nonneg_right hY (by positivity : 0 ≤ 4*(X:ℝ)+1)]
  have hv0 : 0 ≤ fourth (signal X) := expect_nonneg fun _ _ => by positivity
  have hw0 : 0 ≤ 𝔼 s, (law X s)^2 := expect_nonneg fun _ _ => by positivity
  have hr₁ := cycle_mean (fun _ f => cycle_split f) (fun _ f a b => slice_bound f a b) (signal X)
  have hs0 := box_fourier (spectral X) (signal X) _ h3

  have hh' := compensate hA hB hC (by positivity) (by positivity : 0 < 1/R)
    (by positivity) hw0 hv0 h6 hu h1 h2 (cycle_scalar h4 hr₁ hs0) hh
  change log (X:ℝ)^2 * (∑ n ∈ E X, normCut n (core X n)) ≤
    1/R * (X:ℝ)^2 at hh'
  rw [one_div,inv_mul_eq_div,le_div_iff₀ hr] at hh'
  rw [mul_assoc, mul_comm (log (log _))]
  exact hh'
private theorem center_drop (g : ℕ × ℕ → ℝ) (h : Local n g) (l : ℝ) (hl : 0 ≤ l) :
    l*K n ≤ 2*normCut n (fun x => l*F n x - g x) := by
  let u := fun x => l*F n x - g x
  have he (x) (hx : x ∈ rect n) : l*(F n x - avg n (F n) x) = u x - avg n u x := by
    let D := (rect n).filter fun y =>
      y.1 % W n = x.1 % W n ∧ y.2 % W n = x.2 % W n
    have hd : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr
      ⟨x, mem_filter.mpr ⟨hx,rfl,rfl⟩⟩)
    have hg : (∑ y ∈ D, g y) = D.card * g x := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hy,h1,h2⟩ := mem_filter.mp hy
      exact h x hx y hy h1 h2
    change l*(F n x - (∑ y ∈ D, F n y)/D.card) =
      (l*F n x - g x) - (∑ y ∈ D, (l*F n y - g y))/D.card
    rw [sum_sub_distrib,← mul_sum,hg]
    field_simp
    ring
  obtain ⟨s,hs,t,ht,hr⟩ := norm_realize (n := n) fun x => F n x - avg n (F n) x
  have hi : s ×ˢ t ⊆ rect n := product_subset_product hs ht
  change l*K n ≤ 2*normCut n u
  rw [K,hr,← abs_of_nonneg hl,← abs_mul,mul_sum]
  rw [sum_congr rfl (fun x hx => he x (hi hx)), sum_sub_distrib,two_mul]
  exact (abs_sub _ _).trans (add_le_add (norm_bound u hs ht)
    ((norm_bound (avg n u) hs ht).trans (center_le n u)))

private theorem weight_gap (hX : 1 ≤ X) (hn : n ∈ E X) (x : ℕ × ℕ) (hx : x ∈ rect n) :
    |(log X - log (n-x.1*x.2:ℕ))*F n x| ≤ F n x := by
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  have hn' := mem_Ico.mp (mem_filter.mp hn).1
  have hp := (mem_filter.mp ha).2.2.2
  have hm := (mem_filter.mp hb).2.2.2
  have hv : 5*(x.1*x.2) ≤ 2*n := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ (0:ℕ) by decide)).mp
    calc
      _ = 25*x.1^2*x.2^2 := by ring
      _ ≤ 4*n*n := Nat.mul_le_mul hp hm
      _ = _ := by ring
  let y := n - x.1*x.2
  have hy0 : (0:ℝ) < y := Nat.cast_pos.mpr (by unfold y; omega)
  have hx0 : (0:ℝ) < X := Nat.cast_pos.mpr hX
  have hy : (y:ℝ) ≤ 2 * X := by exact_mod_cast (show y ≤ 2*X by unfold y; omega)
  have hw : (X:ℝ) ≤ 2 * y := by exact_mod_cast (show X ≤ 2*y by unfold y; omega)
  have h1 := log_le_log hy0 hy
  have h2 := log_le_log hx0 hw
  rw [log_mul (by norm_num) hx0.ne'] at h1
  rw [log_mul (by norm_num) hy0.ne'] at h2
  have h : |log X - log y| ≤ 1 := abs_le.mpr (by
    constructor <;> linarith only [log_two_lt_d9,h1,h2])
  unfold F
  split
  · rw [mul_one]; exact h
  simp

def price (X n : ℕ) :=
  256 / log (log X) * envelope X n * ((Y X:ℝ)/log X)^2

theorem point (hX : 1 ≤ X) (hn : n ∈ E X) (h : Prepared X) (hr : 0 < log (log X)) :
    log X * K n ≤ 2*(normCut n (core X n) + price X n + H n) := by
  obtain ⟨g,hg,hb⟩ := upper_model h hr bessel hn
  refine (center_drop g hg _ (log_natCast_nonneg X)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  obtain ⟨s,hs,t,ht,hg'⟩ := norm_realize (n:=n) fun x => log X * F n x - g x
  have hi : s ×ˢ t ⊆ rect n := product_subset_product hs ht
  let z := fun x : ℕ × ℕ => (log X - log (n-x.1*x.2:ℕ)) * F n x
  have he (x) : log X * F n x - g x =
      core X n x + (model (limitQ X) n x - g x) + z x := by unfold core z;ring
  rw [hg']
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (norm_bound _ hs ht) ((norm_bound _ hs ht).trans hb))) ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun x hx => weight_gap hX hn x (hi hx)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg hi (fun i _ _ => by unfold F; split <;> norm_num)

theorem price_bound (hX : 2 ≤ X) (hr : 0 < log (log X)) :
    log (log X) * log X ^ 2 * (∑ n ∈ E X, price X n) ≤ (4096*exp 3)*(X:ℝ)^2 := by
  have hY : (Y X:ℝ)^2 ≤ 8 * X := by
    have hh := Nat.sqrt_le' (2*X)
    have ha : 1 ≤ Nat.sqrt (2*X) := Nat.le_sqrt'.mpr (by omega)
    unfold Y
    exact_mod_cast (show (Nat.sqrt (2*X)+1)^2 ≤ 8*X by nlinarith only [hh,ha])
  have hl := log_pos (show (1:ℝ)<X by exact_mod_cast hX)
  unfold price
  rw [← sum_mul,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (envelope_avg (by omega : 1 ≤ X)) (by positivity)) (by positivity)) (by positivity)).trans ?_
  calc
    _ = 512 * (X:ℝ) * exp 3 * (Y X:ℝ)^2 := by field_simp;ring
    _ ≤ 512 * (X:ℝ) * exp 3 * (8*X) := mul_le_mul_of_nonneg_left hY (by positivity)
    _ = _ := by ring

theorem scalar (l r x h s t k c D : ℝ)
    (hl : 0 < l) (hr : 0 < r) (h0 : 0 < x) (hc : 0 < c) (hd : 0 ≤ D)
    (hh : c*x^2 ≤ l^3*h) (hk : l*k ≤ 2*(s+t+h))
    (hs : r*l^2*s ≤ x^2) (ht : r*l^2*t ≤ D*x^2) (hv : r ≤ l) :
    0 < h ∧ r*k ≤ (2*((1+D)/c+1))*h := by
  have hpos := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hh) (by positivity)
  refine ⟨hpos, ?_⟩
  have ha : (1+D)*x^2 ≤ (1+D)/c * (l^3*h) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (show 0 ≤ (1+D)/c by positivity))
    exact le_of_eq (by field_simp)
  have hb := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ r*l^2)
  have he := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ l^2*h)
  apply le_of_mul_le_mul_left _ (show 0 < l^3 by positivity)
  linarith only [hs,ht,ha,hb,he]

theorem sharp :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    0 < (∑ n ∈ E X, H n) ∧
      c * (∑ n ∈ E X, H n) ≤ log (log X) * ∑ n ∈ E X, K n ∧
      log (log X) * (∑ n ∈ E X, K n) ≤ C * ∑ n ∈ E X, H n := by
  obtain ⟨c,hc,hl⟩ := lower diagBound
  obtain ⟨a,ha,hm⟩ := many
  have ht : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hl.and (hm.and (refined.and (prepare_pool.and (ht.eventually (eventually_gt_atTop 1))))))
  let C := 2*((1+4096*exp 3)/a+1)
  refine ⟨c,max c C,hc,le_max_left _ _, max N 1025,le_max_right _ _,?_⟩
  intro X hX
  obtain ⟨hx,hx'⟩ := max_le_iff.mp hX
  obtain ⟨hlw,h1,h2,h3,h4⟩ := hN X hx
  have hp := log_pos h4
  have hk := sum_le_sum (s:=E X) fun n hn => point (by omega : 1 ≤ X) hn h3 hp
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib] at hk
  obtain ⟨hpos,hup⟩ := scalar _ _ _ _ _ _ _ _ _ (by linarith : 0 < log X) hp
    (by exact_mod_cast (by omega : 0 < X) : 0 < (X:ℝ)) ha
    (by positivity : (0:ℝ) ≤ 4096 * exp 3) h1 hk h2 (price_bound (by omega) hp)
    (log_le_self (log_natCast_nonneg _))
  exact ⟨hpos,hlw,hup.trans (mul_le_mul_of_nonneg_right (le_max_right c C) hpos.le)⟩

end UpperLoss
end SharpRect
end

theorem Conjectures.TriangleLogSaving.Ea05 : (open scoped Classical in
let P := fun n : ℕ => (Finset.range n).filter fun p =>
 Nat.Prime p ∧ n < 9*p^2 ∧ 25*p^2 ≤ 4*n
let M := fun n : ℕ => (Finset.range n).filter fun m =>
 Nat.Prime m ∧ 16*n < 25*m^2 ∧ m^2 ≤ n
let W := fun n : ℕ => (Finset.Icc 1 (max 1 ⌊Real.log (Real.log n)⌋₊)).lcm id
let F := fun n : ℕ => fun x : ℕ × ℕ => if Nat.Prime (n-x.1*x.2) then (1:ℝ) else 0
let rect := fun n => P n ×ˢ M n
let H := fun n => ∑ x ∈ rect n, F n x
let f := fun n (x : ℕ × ℕ) =>
 let B := (rect n).filter fun y => y.1 % W n = x.1 % W n ∧ y.2 % W n = x.2 % W n
 (∑ y ∈ B, F n y) / B.card
let K := fun n =>
 let fam := (P n).powerset ×ˢ (M n).powerset
 if h : fam.Nonempty then fam.sup' h (fun z => |∑ x ∈ z.1 ×ˢ z.2, (F n x - f n x)|) else 0
∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
 let E := (Finset.Ico X (2*X)).filter Even
 let T := ∑ n ∈ E, H n
 let S := Real.log (Real.log X) * ∑ n ∈ E, K n
 0 < T ∧ c*T ≤ S ∧ S ≤ C*T) := by
  exact SharpRect.UpperLoss.sharp
