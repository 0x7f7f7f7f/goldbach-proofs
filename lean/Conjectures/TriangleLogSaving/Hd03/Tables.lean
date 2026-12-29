import Conjectures.TriangleLogSaving.Hd03.Labels

-- OutEdge
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Out
open Graph

namespace Scale

variable {s Y X n : ℕ} {h g : Slot → ℕ} {x : Slot} {e : Edge} {F : Finset Edge}
variable (d : Scale s Y X n)
include d

theorem primes (he : Admissible Y X n h g e) :
    X^2 ≤ e.2.1 ∧ e.2.1 < e.1.1 := by
  obtain ⟨_,_,pl,_,ql,qu,_⟩ := he
  have hY : 1 < Y := (show 1 < 64 by decide).trans d.big
  refine ⟨(Nat.le_mul_of_pos_right _ d.yp).trans ql, ?_⟩
  exact (qu.trans_lt (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right hY (by decide : 2 < 3)) (pow_pos d.xp 2))).trans_le pl

theorem mass_lower (he : Admissible Y X n h g e) :
    (s:ℝ)^2 * (Real.log 2)^2 ≤ mass (pack e) := by
  obtain ⟨hq,hqp⟩ := d.primes he
  have hyq : Y ≤ e.2.1 := d.yx.trans ((Nat.le_self_pow (by decide) _).trans hq)
  have hl := Real.log_le_log (Nat.cast_pos.mpr d.yp) (Nat.cast_le.mpr hyq)
  have hr := Real.log_le_log (Nat.cast_pos.mpr d.yp) (Nat.cast_le.mpr (hyq.trans hqp.le))
  have hp : 0 ≤ Real.log Y := by linarith only [d.logs]
  rw [← mul_pow, ← d.ylog, pow_two]
  exact mul_le_mul hr hl hp (hp.trans hr)

theorem eligible (he : Admissible Y X n h g e) : pack e ∈ edges n := by
  obtain ⟨hq,hqp⟩ := d.primes he
  obtain ⟨ha,hb,pl,pu,ql,qu,hn⟩ := he
  have hp := hq.trans hqp.le
  have ha0 := d.positive ha
  have hb0 := d.positive hb
  have ha4 := d.left_fourth (d.lo_factor ha.low pu)
  have hb3 := d.right_cube (d.hi_factor hb.high ql)
  have hgap := d.coeff_gap ha0 (d.hi_factor ha.high pl) (d.lo_factor hb.low qu)
  have hval : e.1.2*e.1.1 + e.2.2*e.2.1 = n := by rw [mul_comm, mul_comm e.2.2]; exact hn
  have htop : e.1.2*e.1.1 ≤ n := (Nat.le_add_right _ _).trans hval.le
  have hbot : e.2.2*e.2.1 ≤ n := (Nat.le_add_left _ _).trans hval.le
  have h1 : e.1.2 ∈ Icc 1 n :=
    mem_Icc.mpr ⟨ha0,(Nat.le_mul_of_pos_right _ ha.prime.pos).trans htop⟩
  have h2 : e.2.2 ∈ Icc 1 n :=
    mem_Icc.mpr ⟨hb0,(Nat.le_mul_of_pos_right _ hb.prime.pos).trans hbot⟩
  have h3 : e.1.1 ∈ Icc 1 n :=
    mem_Icc.mpr ⟨ha.prime.pos,(Nat.le_mul_of_pos_left _ ha0).trans htop⟩
  have h4 : e.2.1 ∈ Icc 1 n :=
    mem_Icc.mpr ⟨hb.prime.pos,(Nat.le_mul_of_pos_left _ hb0).trans hbot⟩
  have hl := d.floor_lt.trans_le ha.low
  have hr := d.floor_lt.trans_le hb.low
  rw [Graph.val,mul_comm] at hl hr
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨h1,h2⟩,mem_product.mpr ⟨h3,h4⟩⟩,
    hval,hqp.ne',ha.prime,hb.prime,d.prime_square hp,d.prime_square hq,hl,?_,ha4,hb3,hgap⟩
  exact lt_of_lt_of_eq (Nat.add_lt_add_left hr _) hval

end Scale

end HD03.Out
end
end

-- OutBalance
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Out
open Graph

variable {s Y X n : ℕ} {h g : Slot → ℕ} {x : Slot} {e : Edge} {F : Finset Edge}

def same (F : Finset Edge) (h g : Slot → ℕ) : Finset Raw :=
  (F.filter (pos h g)).image pack

def opposite (F : Finset Edge) (h g : Slot → ℕ) : Finset Raw :=
  (F.filter fun e => ¬pos h g e).image pack

theorem tables_disjoint (F : Finset Edge) (h g : Slot → ℕ) :
    Disjoint (same F h g) (opposite F h g) := by
  refine disjoint_left.mpr ?_
  intro z hz hy
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  obtain ⟨f,hf,hfe⟩ := mem_image.mp hy
  have : f = e := pack_inj hfe
  subst f
  exact (mem_filter.mp hf).2 (mem_filter.mp he).2

theorem left_match (d : Scale s Y X n) (ha : ∀ e ∈ F, Admissible Y X n h g e)
    (hb : Flow.Balanced F (src h g) (dst h g)) (p t : ℕ) (ht : 0 < t) (ht' : t^16 ≤ n) :
    left (same F h g) p t = left (opposite F h g) p t := by
  let check (v : Vertex) : Prop := v.1 = true ∧ v.2.1 = p ∧ t ∣ v.2.2
  rw [left, left, same, opposite, filter_image, filter_image,
    card_image_of_injective _ pack_inj, card_image_of_injective _ pack_inj, filter_filter, filter_filter]
  refine Eq.trans ?_ ((hb.count check True).trans ?_)
  · refine congrArg Finset.card ?_
    ext e
    simp only [mem_filter]
    by_cases he : e ∈ F
    case neg => simp [he]
    simp only [he, true_and]
    have htag := d.tagged (ha e he).1 ht ht'
    by_cases hpos : pos h g e
    · simp [pack, check, src, Graph.code, hpos, htag]
    · simp [check, src, hpos]
  · refine congrArg Finset.card ?_
    ext e
    simp only [mem_filter]
    by_cases he : e ∈ F
    case neg => simp [he]
    simp only [he, true_and]
    have htag := d.tagged (ha e he).1 ht ht'
    by_cases hpos : pos h g e
    · simp [check, dst, hpos]
    · simp [pack, check, dst, Graph.code, hpos, htag]

theorem right_match (d : Scale s Y X n) (ha : ∀ e ∈ F, Admissible Y X n h g e)
    (hb : Flow.Balanced F (src h g) (dst h g)) (q t : ℕ) (ht : 0 < t) (ht' : t^16 ≤ n) :
    right (same F h g) q t = right (opposite F h g) q t := by
  let check (v : Vertex) : Prop := v.1 = false ∧ v.2.1 = q ∧ t ∣ v.2.2
  rw [right, right, same, opposite, filter_image, filter_image,
    card_image_of_injective _ pack_inj, card_image_of_injective _ pack_inj, filter_filter, filter_filter]
  refine Eq.trans ?_ ((hb.count check True).symm.trans ?_)
  · refine congrArg Finset.card ?_
    ext e
    simp only [mem_filter]
    by_cases he : e ∈ F
    case neg => simp [he]
    simp only [he, true_and]
    have htag := d.tagged (ha e he).2.1 ht ht'
    by_cases hpos : pos h g e
    · simp [pack, check, dst, Graph.code, hpos, htag]
    · simp [check, dst, hpos]
  · refine congrArg Finset.card ?_
    ext e
    simp only [mem_filter]
    by_cases he : e ∈ F
    case neg => simp [he]
    simp only [he, true_and]
    have htag := d.tagged (ha e he).2.1 ht ht'
    by_cases hpos : pos h g e
    · simp [check, src, hpos]
    · simp [pack, check, src, Graph.code, hpos, htag]

end HD03.Out
end
end

-- OutQuarter
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Out
open Graph

variable {s Y X n : ℕ} {h g : Slot → ℕ} {x : Slot} {e : Edge} {F : Finset Edge}

def paying (h g : Slot → ℕ) (e : Edge) : Prop := h e.1 = 1 ∧ g e.2 = 1

theorem paying_pos (he : paying h g e) : pos h g e := by
  simp [pos,Graph.sign,he.1,he.2]

/-- Every paying edge descends three levels. Every other edge rises by one. -/
def level (v : Vertex) : ℤ :=
  if v.1 then (if v.2.2 = 1 then 3 else 1) else (if v.2.2 = 1 then 0 else 2)

theorem level_edge (h g : Slot → ℕ) (e : Edge) :
    level (src h g e) - level (dst h g e) = (if paying h g e then 4 else 0) - 1 := by
  by_cases hl : h e.1 = 1 <;> by_cases hr : g e.2 = 1 <;>
    norm_num [level,src,dst,pos,Graph.sign,Graph.code,paying,hl,hr]

theorem quarter (hb : Flow.Balanced F (src h g) (dst h g)) :
    F.card = 4 * (F.filter (paying h g)).card := by
  have hsum := hb level
  simp_rw [level_edge] at hsum
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have he : ((F.filter (paying h g)).card:ℤ)*4 - (F.card:ℤ)*1 = 0 := hsum
  omega

theorem on_edge (d : Scale s Y X n) (he : Admissible Y X n h g e) :
    mass (pack e) * (coeff n (pack e).1.1 * coeff n (pack e).1.2) =
      if paying h g e then mass (pack e) else 0 := by
  change mass (pack e) * (coeff n e.1.2 * coeff n e.2.2) = _
  rw [d.coeff_eq he.1,d.coeff_eq he.2.1]
  by_cases hl : h e.1 = 1 <;> by_cases hr : g e.2 = 1 <;> simp [paying,hl,hr]

theorem score_same (d : Scale s Y X n) (ha : ∀ e ∈ F, Admissible Y X n h g e) :
    score n (same F h g) = ∑ e ∈ F.filter (paying h g), mass (pack e) := by
  rw [score, same, sum_image pack_inj.injOn, sum_filter, sum_filter]
  refine sum_congr rfl fun e he => ?_
  rw [on_edge d (ha e he)]
  by_cases hp : paying h g e
  · simp [hp,paying_pos hp]
  · simp [hp]

theorem score_opposite (d : Scale s Y X n) (ha : ∀ e ∈ F, Admissible Y X n h g e) :
    score n (opposite F h g) = 0 := by
  rw [score, opposite, sum_image pack_inj.injOn]
  refine sum_eq_zero ?_
  intro e he
  obtain ⟨he',hp⟩ := mem_filter.mp he
  rw [on_edge d (ha e he'), ite_eq_right (fun hh => hp (paying_pos hh))]

end HD03.Out
end
end

-- OutTables
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Out
open Graph

variable {s Y X n : ℕ} {h g : Slot → ℕ} {x : Slot} {e : Edge} {F : Finset Edge}
variable {c : ℝ}

def delta (c : ℝ) : ℝ := c * (Real.log 2)^2 / 64

theorem delta_pos (hc : 0 < c) : 0 < delta c := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold delta
  positivity

theorem difference (d : Scale s Y X n) (ha : ∀ e ∈ F, Admissible Y X n h g e)
    (hb : Flow.Balanced F (src h g) (dst h g))
    (hc : 0 < c) (hsize : c*(X:ℝ)^3 ≤ (s:ℝ)^2*F.card) :
    delta c * n ≤ |score n (same F h g) - score n (opposite F h g)| := by
  have hscore := sum_le_sum (s := F.filter (paying h g))
    (fun e he => d.mass_lower (ha e (mem_filter.mp he).1))
  rw [sum_const,nsmul_eq_mul] at hscore
  have hcard : (F.card:ℝ) = 4 * ((F.filter (paying h g)).card:ℝ) := by
    exact_mod_cast quarter hb
  have hn : (n:ℝ) ≤ 16 * (X:ℝ)^3 := by exact_mod_cast d.hi
  rw [score_same d ha, score_opposite d ha, sub_zero]
  refine le_trans ?_ (hscore.trans (le_abs_self _))
  calc
    _ ≤ delta c * (16 * (X:ℝ)^3) := mul_le_mul_of_nonneg_left hn (delta_pos hc).le
    _ = (Real.log 2)^2 / 4 * (c * (X:ℝ)^3) := by unfold delta; ring
    _ ≤ (Real.log 2)^2 / 4 * ((s:ℝ)^2 * F.card) :=
      mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = _ := by rw [hcard]; ring

theorem tables (d : Scale s Y X n) (ha : ∀ e ∈ F, Admissible Y X n h g e)
    (hb : Flow.Balanced F (src h g) (dst h g))
    (hc : 0 < c) (hsize : c*(X:ℝ)^3 ≤ (s:ℝ)^2*F.card) : Success (delta c) n := by
  have sub (A : Finset Edge) (hs : A ⊆ F) : A.image pack ⊆ edges n := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    exact d.eligible (ha e (hs he))
  refine ⟨same F h g, opposite F h g, sub _ (filter_subset _ _), sub _ (filter_subset _ _),
    tables_disjoint F h g, difference d ha hb hc hsize, ?_⟩
  intro t ht ht' p _
  exact ⟨left_match d ha hb p t (mem_Icc.mp ht).1 ht',
    right_match d ha hb p t (mem_Icc.mp ht).1 ht'⟩

end HD03.Out
end
end

-- OutComplete
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Out
open Graph

theorem complete (hs : HD03.Graph.Supply) : (
open scoped Classical in
∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ max N 4, Even n ∧
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let mass := fun e : (ℕ × ℕ) × (ℕ × ℕ) => Real.log e.2.1 * Real.log e.2.2
let Eset := Finset ((ℕ × ℕ) × (ℕ × ℕ))
let score := fun B : Eset => ∑ e ∈ B, mass e * (c e.1.1 * c e.1.2)
let left := fun (B : Eset) (p d : ℕ) => (B.filter fun e => e.2.1 = p ∧ d ∣ e.1.1).card
let right := fun (B : Eset) (q d : ℕ) => (B.filter fun e => e.2.2 = q ∧ d ∣ e.1.2).card
∃ U V : Eset, U ⊆ E ∧ V ⊆ E ∧ Disjoint U V ∧ δ*n ≤ |score U - score V| ∧
 ∀ d ∈ J, d^16 ≤ n → ∀ t ∈ J, left U t d = left V t d ∧ right U t d = right V t d
) := by
  obtain ⟨c,hc,hs⟩ := hs
  refine ⟨delta c,delta_pos hc,?_⟩
  intro N
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (12000000008 / Real.log 2)
  obtain ⟨s,hs',hsj,hsN⟩ :=
    (hs.and ((eventually_ge_atTop j).and (eventually_ge_atTop (max N 64)))).exists
  let Y : ℕ := 2^s
  have hsy : s < Y := Nat.lt_two_pow_self
  have hy : 64 < Y := lt_of_le_of_lt (le_trans (le_max_right _ _) hsN) hsy
  have hl : 12000000008 ≤ Real.log Y := by
    rw [show Y = 2^s from rfl,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact (div_le_iff₀ hlog).mp (hj.le.trans (Nat.cast_le.mpr hsj))
  obtain ⟨n,hn,he,h,g,F,ha,hb,hsize⟩ := hs'
  have d : Scale s (2^s) ((2^s)^1000000000) n :=
    ⟨rfl,rfl,hy,hl,(mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩
  have hn' : max N 4 ≤ n := (show max N 4 ≤ s by omega).trans (hsy.le.trans d.yn)
  exact ⟨n,hn',he,tables d ha hb hc hsize⟩

end HD03.Out
end
end
