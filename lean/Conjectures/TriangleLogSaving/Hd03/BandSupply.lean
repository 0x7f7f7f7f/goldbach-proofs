import Conjectures.TriangleLogSaving.Hd03.Composition
import Mathlib.Data.Nat.Factorization.Basic
import Conjectures.TriangleLogSaving.Hd03.BoxSupply

-- BandFiber
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Band

namespace Scale
variable (c : Scale)

/-- Each admissible coefficient has fewer than six prime divisors from either band. -/
private theorem large_divisors {a Y n m : ℕ} (hy : 2 ≤ Y) (ha : 0 < a) (hu : a ≤ 4*Y^n)
    (he : n + 2 < m*6) :
    (a.primeFactors.filter fun p => Y^m ≤ p).card ≤ 6 := by
  let S := a.primeFactors.filter fun p => Y^m ≤ p
  have hprod : (Y^m)^S.card ≤ ∏ p ∈ S, p := by
    rw [← prod_const]
    exact prod_le_prod fun _ hp => (mem_filter.mp hp).2
  have hd : (∏ p ∈ S, p) ∣ a :=
    dvd_trans (prod_dvd_prod_of_subset S a.primeFactors (fun p => p) (filter_subset _ _)) (Nat.prod_primeFactors_dvd a)
  have ha' : a < (Y^m)^6 := by
    rw [← pow_mul]
    apply lt_of_le_of_lt _ (pow_lt_pow_right₀ (show 1 < Y from hy) he)
    rw [pow_add, Nat.mul_comm (Y^n)]
    exact hu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy 2))
  by_contra! h
  have hy0 : 0 < Y := lt_of_lt_of_le (by decide) hy
  exact ha'.not_ge ((Nat.pow_le_pow_right (pow_pos hy0 m) h.le).trans
    (hprod.trans (Nat.le_of_dvd ha hd)))

private theorem recover {e e' : Entry} {b : Bool}
    (he : e ∈ c.entries b) (he' : e' ∈ c.entries b) (h : out e = out e')
    (ht : e.2.1 = e'.2.1) (hi' : e.1.1.bin (!b) = e'.1.1.bin (!b)) : e = e' := by
  obtain ⟨hr,h1,h2⟩ := c.mem_entries.mp he
  obtain ⟨hq,h3,h4⟩ := c.mem_entries.mp he'
  rw [← ht] at h3
  have hu : e.2.2 = e'.2.2 := by
    apply Nat.eq_of_mul_eq_mul_left (Box.mem_primes.mp h1).2.pos
    change e.2.1 * e.2.2 = e'.2.1 * e'.2.2 at h
    rwa [← ht] at h
  rw [← hu] at h4
  have hj := c.j_unique hr hq h1 h3
  have hi := c.i_unique hr hq h1 h3
  have hk := c.k_unique hr hq h1 h3 h2 h4
  have hp : e.1.1.2 = e'.1.1.2 := by
    cases b
    · exact Prod.ext hi' hi
    · exact Prod.ext hi hi'
  have hpk : e.1.1 = e'.1.1 := Sigma.ext hj (heq_of_eq hp)
  have hrq : e.1 = e'.1 := Sigma.ext hpk (heq_of_eq hk)
  exact Sigma.ext hrq (heq_of_eq (Prod.ext ht hu))

theorem pool_range {a : ℕ} {b : Bool} (ha : a ∈ c.pool b) :
    c.D ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4*c.D := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  obtain ⟨hr,ht,hu⟩ := c.mem_entries.mp he
  exact c.rangeA hr ht hu

theorem multiplicity {a : ℕ} {b : Bool} (ha : a ∈ c.pool b) :
    ((c.entries b).filter fun e => out e = a).card ≤ 6*c.M := by
  let F := (c.entries b).filter fun e => out e = a
  let R := a.primeFactors.filter fun p => c.Y^186800000 ≤ p
  have h0 : 0 < a := by exact_mod_cast c.dR.trans_le (c.pool_range ha).1
  have ha' : a ≤ 4*c.X := by
    exact_mod_cast (c.pool_range ha).2.trans (mul_le_mul_of_nonneg_left c.hi (by norm_num))
  have hc : R.card ≤ 6 := by
    rw [c.hx] at ha'
    exact large_divisors (m := 186800000) (n := 1000000000) c.y_two h0 ha' (by decide)
  let f (e : Entry) := (e.2.1, e.1.1.bin (!b))
  have hf : Set.InjOn f ↑F := by
    intro e he e' he' h
    obtain ⟨hem,hex⟩ := mem_filter.mp he
    obtain ⟨hem',hex'⟩ := mem_filter.mp he'
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact c.recover hem hem' (hex.trans hex'.symm) h1 h2
  have hs : F.image f ⊆ R ×ˢ range c.M := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    obtain ⟨hem,hex⟩ := mem_filter.mp he
    obtain ⟨hr,ht,_⟩ := c.mem_entries.mp hem
    have hd : e.2.1 ∣ a := by rw [← hex]; exact dvd_mul_right _ _
    exact mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨(Box.mem_primes.mp ht).2, hd, h0.ne'⟩, c.t_large hr ht⟩,
      mem_range.mpr (c.bin_lt (c.mem_keys.mp hr).1 _)⟩
  change F.card ≤ _
  rw [← card_image_of_injOn hf]
  apply (card_le_card hs).trans
  rw [card_product, card_range]
  exact Nat.mul_le_mul_right _ hc

theorem weight_bounds {a : ℕ} {b : Bool} (ha : a ∈ c.pool b) :
    0 ≤ c.weight b a ∧ c.weight b a ≤ 1 := by
  let F := (c.entries b).filter fun e => out e = a
  have h (e) (he : e ∈ F) : 0 ≤ c.score b e ∧ c.score b e ≤ 1/(10*c.M) := by
    have hh := mem_sigma.mp (mem_filter.mp he).1
    exact c.atom_bound hh.1 hh.2
  refine ⟨sum_nonneg fun e he => (h e he).1, ?_⟩
  apply (sum_le_sum (s := F) (fun e he => (h e he).2)).trans
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  have hm := zero_lt_one.trans_le c.mR
  rw [div_le_iff₀ (by positivity), one_mul]
  have hm' : (F.card:ℝ) ≤ 6*c.M := by exact_mod_cast c.multiplicity ha
  linarith

end Scale
end HD03.Band
end
end

-- BandPacket
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Band

def proportion : ℝ := 1/((10:ℝ)^24 * 2000000)

namespace Scale
variable (c : Scale)

theorem large_shape {a : ℕ} (ha : a ∈ c.pool true) : Box.Rough c.Z a := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  obtain ⟨hr,ht,hu⟩ := c.mem_entries.mp he
  exact c.high_rough hr ht hu

theorem small_shape {a : ℕ} (ha : a ∈ c.pool false) :
    ∃ t : ℕ, t.Prime ∧ t ≤ c.Y^187000000 ∧ ∃ u, a = t*u ∧ Box.Rough c.Z u := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  obtain ⟨hr,ht,hu⟩ := c.mem_entries.mp he
  exact ⟨e.2.1, (Box.mem_primes.mp ht).2, c.t_low hr ht, e.2.2, rfl, (Box.mem_rough.mp hu).2⟩

theorem separate : Disjoint (c.pool true) (c.pool false) := by
  refine disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨t,hp,ht,u,h,_⟩ := c.small_shape hb
  exact (c.large_shape ha t hp ⟨u,h⟩).not_ge (ht.trans c.t_low_z)

def label (a : ℕ) := if h : a ∈ c.pool false then (c.small_shape h).choose else 1

def w (a : ℕ) := if a ∈ c.pool false then c.weight false a else c.weight true a

theorem small_label {a : ℕ} (ha : a ∈ c.pool false) :
    (c.label a).Prime ∧ c.label a ≤ c.Y^187000000 ∧
      ∃ u, a = c.label a*u ∧ Box.Rough c.Z u := by
  rw [label, dite_eq_left ha]
  exact (c.small_shape ha).choose_spec

theorem large_label {a : ℕ} (ha : a ∈ c.pool true) :
    c.label a = 1 ∧ c.w a = c.weight true a := by
  have h := disjoint_left.mp c.separate ha
  rw [label, dite_eq_right h, w, ite_eq_right h]
  exact ⟨rfl,rfl⟩

theorem exact_large :
    (c.pool true ∪ c.pool false).filter (fun a => c.label a = 1) = c.pool true := by
  ext a
  rw [mem_filter, mem_union]
  constructor
  · rintro ⟨ha|ha, he⟩
    · exact ha
    · exact False.elim ((c.small_label ha).1.ne_one he)
  · exact fun ha => ⟨Or.inl ha, (c.large_label ha).1⟩

theorem signed (F : ℕ → ℂ) :
    (∑ a ∈ c.pool true ∪ c.pool false, ((if c.label a = 1 then c.w a else -c.w a : ℝ) : ℂ) *
      F a) = (∑ a ∈ c.pool true, (c.weight true a:ℂ) * F a) -
      ∑ a ∈ c.pool false, (c.weight false a:ℂ) * F a := by
  rw [sum_union c.separate, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro a ha
    rw [ite_eq_left (c.large_label ha).1, (c.large_label ha).2]
  · apply sum_congr rfl
    intro a ha
    rw [ite_eq_right (c.small_label ha).1.ne_one, w, ite_eq_left ha, Complex.ofReal_neg, neg_mul]

def packet : Packet c.Y c.X c.Z c.B c.M c.s c.D proportion where
  S := c.pool true ∪ c.pool false
  w := c.w
  h := c.label
  bound a ha := by
    rcases mem_union.mp ha with ht | hf
    · rw [(c.large_label ht).2]
      exact c.weight_bounds ht
    · rw [w, ite_eq_left hf]
      exact c.weight_bounds hf
  rangeA a ha := (mem_union.mp ha).elim (fun h => c.pool_range h) (fun h => c.pool_range h)
  shape a ha := (mem_union.mp ha).elim
    (fun ht => Or.inl ⟨(c.large_label ht).1, c.large_shape ht⟩)
    (fun hf => Or.inr (c.small_label hf))
  lower := by
    rw [c.exact_large]
    have h := sum_congr (rfl : c.pool true = c.pool true)
      (fun a ha => (c.large_label ha).2)
    rw [h, c.weight_total]
    exact c.total_lower
  match_small k _ hk F E he hf := by
    rw [c.signed]
    exact c.balance hk F E he hf

end Scale
end HD03.Band
end
end

-- BandSupply
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Band

open Filter

theorem supply_of
    (hs : ∀ᶠ Y : ℕ in atTop, Box.Bounds Y (Y^187500001) (Y^10000) (Y^100000)) :
    Available := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  refine ⟨proportion, by unfold proportion; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with s hns hs0
  intro Y X D hD hX
  have hY : N ≤ Y := hns.trans (Nat.lt_two_pow_self.le)
  let c : Scale := {
    s := s
    Y := Y
    X := X
    Z := Y^187500001
    B := Y^10000
    M := Y^100000
    D := D
    hs := hs0
    hy := rfl
    hx := rfl
    hz := rfl
    hb := rfl
    hm := rfl
    lo := hD
    hi := hX
    boxes := hN Y hY }
  exact ⟨c.packet⟩

theorem supply : Available := supply_of Box.supply

end HD03.Band
end
end
