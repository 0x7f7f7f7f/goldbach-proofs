import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneFrame
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.Families -/
section
/-! # Partition of primitive points by indexed projective lines -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {p r : ℕ} {S : ℝ} {x : Point} {s : Finset Point}

def visible (s : Finset Point) : Finset Point := s.filter primitive

@[simp] theorem mem_visible : x ∈ visible s ↔ x ∈ s ∧ primitive x := mem_filter

theorem size_one (hx : x ≠ 0) : 1 ≤ size x := by
  by_cases h : x.1 = 0
  · have hh : x.2 ≠ 0 := fun h₂ => hx (Prod.ext h h₂)
    exact le_trans (by exact_mod_cast Int.one_le_abs hh) (size_snd x)
  exact le_trans (by exact_mod_cast Int.one_le_abs h) (size_fst x)

namespace Frame

def distinct (t : Finset (Frame p)) : Prop := Set.InjOn (key (p := p)) (t : Set (Frame p))

theorem distinct.sub {t a : Finset (Frame p)} (ht : distinct t) (ha : a ⊆ t) :
    distinct a := fun _ hb _ hc he => ht (ha hb) (ha hc) he

theorem family [Fact p.Prime] (s : Finset Point) :
    ∃ t : Finset (Frame p), distinct t ∧ (visible s).image (line p) = t.image key := by
  let k := (visible s).image (line p)
  have ex (K : {K // K ∈ k}) : ∃ B : Frame p, B.key = K.val := by
    obtain ⟨v,hv,he⟩ := mem_image.mp K.property
    obtain ⟨B,hB⟩ := frame_exists ((mem_visible.mp hv).2.red_ne (p := p))
    exact ⟨B,hB.trans he⟩
  let F (K : {K // K ∈ k}) := (ex K).choose
  have hf (K : {K // K ∈ k}) : (F K).key = K.val := (ex K).choose_spec
  refine ⟨k.attach.image F,?_,?_⟩
  · intro B hb C hc he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    exact congrArg F (Subtype.ext ((hf i).symm.trans (he.trans (hf j))))
  · change k = _
    ext K
    constructor
    · intro hk
      exact mem_image.mpr ⟨F ⟨K,hk⟩,mem_image.mpr ⟨⟨K,hk⟩,mem_attach _ _,rfl⟩,hf _⟩
    · intro h
      obtain ⟨B,hb,rfl⟩ := mem_image.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      rw [hf]
      exact i.property

def points (B : Frame p) (s : Finset Point) :=
  (visible s).filter fun v => line p v = B.key

theorem mem_points [Fact p.Prime] {B : Frame p} :
    x ∈ B.points s ↔ (x ∈ s ∧ primitive x) ∧ x ∈ B.key := by
  rw [points,mem_filter,mem_visible]
  exact and_congr_right fun h => (in_line B.prim.red_ne h.2.red_ne).symm

theorem point_count [Fact p.Prime] (B : Frame p) (hS : (p:ℝ) ≤ S) (hs : s ⊆ square S) :
    ((B.points s).card:ℝ) ≤ 36*S^2/p :=
  line_count hS B.prim.red_ne (fun _ hx => hs (mem_points.mp hx).1.1)
    fun _ hx => (mem_points.mp hx).2

theorem partition {M : Type*} [AddCommMonoid M] {t : Finset (Frame p)} (ht : distinct t)
    (hi : (visible s).image (line p) = t.image key) (g : Point → M) :
    ∑ v ∈ visible s, g v = ∑ B ∈ t, ∑ v ∈ B.points s, g v := by
  have hm : ∀ i ∈ visible s, line p i ∈ t.image key :=
    fun i hi' => hi ▸ mem_image_of_mem _ hi'
  rw [← sum_fiberwise_of_maps_to hm, sum_image (show Set.InjOn (key (p := p)) (t : Set (Frame p)) from ht)]
  rfl

variable {t : Finset (Frame p)} {l : Fin r → Point} {Z : ℝ}

theorem distinct.card (ht : distinct t) (hb : ∀ B ∈ t, size B.b ≤ S) :
    (t.card:ℝ) ≤ 9*S^2 := by
  rcases t.eq_empty_or_nonempty with h|⟨B,hB⟩
  · rw [h,card_empty,Nat.cast_zero]; positivity
  have hm : Set.MapsTo (b (p := p)) (t : Set (Frame p)) ↑(square S) :=
    fun C hc => size_le.mp (hb C hc)
  have hi : Set.InjOn (b (p := p)) (t : Set (Frame p)) :=
    fun _ h _ g he => ht h g (congrArg (line p) he)
  exact (Nat.cast_le.mpr (card_le_card_of_injOn _ hm hi)).trans
    (square_size ((size_one B.prim.nonzero).trans (hb B hB)))

def unblocked (B : Frame p) (l : Fin r → Point) := ∀ i, perp (l i) ∉ B.key

theorem blocked_count [Fact p.Prime] (ht : distinct t) (hl : ∀ i, red p (perp (l i)) ≠ 0) :
    (t.filter (fun B => ¬ B.unblocked l)).card ≤ r := by
  let a := t.filter (fun B => ¬ B.unblocked l)
  have hj : Set.InjOn (key (p := p)) (a : Set (Frame p)) := ht.sub (filter_subset _ _)
  have hi : a.image key ⊆ univ.image (fun i => line p (perp (l i))) := by
    intro K hk
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hk
    obtain ⟨i,hi⟩ := not_forall.mp (mem_filter.mp hB).2
    exact mem_image.mpr ⟨i,mem_univ _,line_eq B.prim.red_ne (hl _) (not_not.mp hi)⟩
  exact (card_image_iff.mpr hj).symm.le.trans ((card_le_card hi).trans
    (card_image_le.trans (by simp)))

def keep (B : Frame p) (l : Fin r → Point) (Z : ℝ) :=
  B.unblocked l ∧ √p ≤ Z * size B.b

theorem discarded [Fact p.Prime] (ht : distinct t)
    (hl : ∀ i, red p (perp (l i)) ≠ 0) (hz : 0 < Z) :
    ((t.filter (fun B => ¬ B.keep l Z)).card:ℝ) ≤ r + 9*p/Z^2 := by
  let a := t.filter (fun B => ¬ B.unblocked l)
  let c := t.filter (fun B => size B.b < √p/Z)
  have hc : (c.card:ℝ) ≤ 9*p/Z^2 := by
    apply ((ht.sub (show c ⊆ t from filter_subset _ _)).card (S := √p/Z)
      fun B hB => le_of_lt (mem_filter.mp hB).2).trans_eq
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_div_assoc]
  have hi : t.filter (fun B => ¬ B.keep l Z) ⊆ a ∪ c := by
    intro B hB
    obtain ⟨hb,hk⟩ := mem_filter.mp hB
    rw [mem_union]
    by_cases h : B.unblocked l
    · have h' : Z * size B.b < √p := lt_of_not_ge fun g => hk ⟨h,g⟩
      exact Or.inr (mem_filter.mpr ⟨hb,(lt_div_iff₀ hz).mpr (by rwa [mul_comm])⟩)
    exact Or.inl (mem_filter.mpr ⟨hb,h⟩)
  refine (Nat.cast_le.mpr ((card_le_card hi).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr (blocked_count ht hl)) hc

end Frame

end Plane

end
end
end Complements
end

/- KloostermanComplements.GroupLines -/
section
/-! # Grouping lines in a fixed number of ranges -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

namespace Frame
variable {p r n : ℕ} {l : Fin r → Point} {W J : ℝ} {t : Finset (Frame p)}

structure Band (t : Finset (Frame p)) (l : Fin r → Point) (W J : ℝ) : Prop where
  separate : distinct t
  good : ∀ B ∈ t, B.unblocked l
  fits : ∀ B ∈ t, B.Fits (2*J*√p)
  card : (t.card:ℝ) ≤ 9 * W^2 * p / J^2

def rank (B : Frame p) (W : ℝ) :=
  if h : ∃ i : ℕ, √p ≤ W^i * size B.b then Nat.find h else 0

theorem ranked (hw : 1 ≤ W) {B : Frame p} (h : B.keep l (W^n)) :
    B.rank W ≤ n ∧ √p ≤ W^(B.rank W) * size B.b ∧
      size B.b ≤ W * √p / W^(B.rank W) := by
  have he : ∃ i : ℕ, √p ≤ W^i * size B.b := ⟨n,h.2⟩
  rw [rank,dite_eq_left he]
  refine ⟨Nat.find_min' he h.2, Nat.find_spec he,?_⟩
  have hw' : 0 < W := by linarith
  rw [le_div_iff₀ (by positivity)]
  cases hf : Nat.find he with
  | zero =>
    rw [pow_zero,mul_one]
    exact B.short.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hw)
  | succ i =>
    have he' : W^i * size B.b < √p := lt_of_not_ge (Nat.find_min he (by omega))
    rw [pow_succ]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he'.le hw'.le)

theorem group_band (ht : distinct t) (hw : 1 ≤ W) (n i : ℕ) :
    Band ((t.filter (fun B => B.keep l (W^n))).filter (fun B => B.rank W = i)) l W (W^i) := by
  let a := (t.filter (fun B => B.keep l (W^n))).filter (fun B => B.rank W = i)
  have ha : distinct a := ht.sub fun _ hb => (mem_filter.mp (mem_filter.mp hb).1).1
  have hk (B : Frame p) (hB : B ∈ a) :
      B.unblocked l ∧ √p ≤ W^i * size B.b ∧ size B.b ≤ W*√p/W^i := by
    have hh := (mem_filter.mp (mem_filter.mp hB).1).2
    rw [← (mem_filter.mp hB).2]
    exact ⟨hh.1,(ranked hw hh).2⟩
  refine ⟨ha,fun B hb => (hk B hb).1,
    fun B hb => B.fits_of_index (one_le_pow₀ hw) (hk B hb).2.1,?_⟩
  refine (ha.card fun B hb => (hk B hb).2.2).trans_eq ?_
  rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),← mul_div_assoc,← mul_assoc]

theorem combine [Fact p.Prime] {s : Finset Point} {S M : ℝ} (n : ℕ)
    (hw : 1 ≤ W) (hS : (p:ℝ) ≤ S) (hs : s ⊆ square S)
    (hl : ∀ i, red p (perp (l i)) ≠ 0)
    (g : Point → ℂ) (hg : ∀ v ∈ visible s, ‖g v‖ ≤ 1)
    (bound : ∀ J : ℝ, 1 ≤ J → J ≤ W^n → ∀ t : Finset (Frame p), Band t l W J →
      ‖∑ B ∈ t, ∑ v ∈ B.points s, g v‖ ≤ M) :
    ‖∑ v ∈ visible s, g v‖ ≤
      ((n:ℝ)+1)*M + (r + 9*p/(W^n)^2)*(36*S^2/p) := by
  obtain ⟨t,ht,hi⟩ := family (p := p) s
  let G (B : Frame p) := ∑ v ∈ B.points s, g v
  let a := t.filter (fun B => B.keep l (W^n))
  let c := t.filter (fun B => ¬ B.keep l (W^n))
  have eq : ∑ v ∈ visible s, g v = (∑ B ∈ a, G B) + ∑ B ∈ c, G B :=
    (partition ht hi g).trans (sum_filter_add_sum_filter_not t _ G).symm
  rw [eq]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · have hm : ∀ B ∈ a, rank B W ∈ range (n+1) :=
      fun B hb => mem_range.mpr (Nat.lt_succ_of_le (ranked hw (mem_filter.mp hb).2).1)
    rw [← sum_fiberwise_of_maps_to hm]
    have hn (i : ℕ) (hi : i ∈ range (n+1)) : W^i ≤ W^n :=
      pow_le_pow_right₀ hw (Nat.le_of_lt_succ (mem_range.mp hi))
    refine (bounded_sum _ _ M fun i h => bound _ (one_le_pow₀ hw) (hn i h) _
      (group_band ht hw n i)).trans_eq ?_
    rw [card_range,Nat.cast_add,Nat.cast_one]
  · have hu (B : Frame p) (_ : B ∈ c) : ‖G B‖ ≤ 36*S^2/p := by
      refine (bounded_sum _ g 1 fun v hv => hg _ (mem_filter.mp hv).1).trans ?_
      rw [mul_one]
      exact B.point_count hS hs
    have hz : 0 < W^n := pow_pos (by linarith) _
    exact (bounded_sum _ _ _ hu).trans
      (mul_le_mul_of_nonneg_right (discarded ht hl hz) (by positivity))

end Frame

end Plane

end
end
end Complements
end

/- KloostermanComplements.Preimage -/
section
/-! # Preimages of convex lattice domains -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {p : ℕ}

namespace Frame
variable (B : Frame p)

variable {s : Finset Point} {S L J : ℝ} {x : Point}

/-- Input box truncated by the original domain. -/
def domain (L : ℝ) (s : Finset Point) : Finset Point :=
  (square L).filter fun h => B.apply h ∈ s

@[simp] theorem mem_domain :
    x ∈ B.domain L s ↔ x ∈ square L ∧ B.apply x ∈ s := mem_filter

theorem domain_sub (L : ℝ) (s : Finset Point) :
    B.domain L s ⊆ square L := filter_subset _ _

theorem domain_filled (hs : Filled s) (L : ℝ) : Filled (B.domain L s) := by
  intro x hx y hy a b ha hb he z hz
  obtain ⟨hl,hx⟩ := (B.mem_domain (L := L)).mp hx
  obtain ⟨hr,hy⟩ := (B.mem_domain (L := L)).mp hy
  refine (B.mem_domain).mpr ⟨square_filled L hl hr a b ha hb he z hz,hs hx hy a b ha hb he _ ?_⟩
  have h₁ := congrArg Prod.fst hz
  have h₂ := congrArg Prod.snd hz
  ext <;> simp [realPt,apply,act,dot] at h₁ h₂ ⊢ <;> rw [h₁,h₂] <;> ring

def inputs (L : ℝ) (s : Finset Point) :=
  (B.domain L s).filter fun h => primitive (B.apply h)

theorem mem_inputs :
    x ∈ B.inputs L s ↔ x ∈ square L ∧ B.apply x ∈ s ∧ primitive (B.apply x) := by
  rw [inputs,mem_filter,B.mem_domain,and_assoc]

theorem points_as_inputs [Fact p.Prime] (hs : s ⊆ square S)
    (hf : B.Fits (2*J*√p)) (hl : 2*(2*J*√p)*S/p ≤ L) :
    B.points s = (B.inputs L s).image B.apply := by
  ext v
  rw [mem_points, mem_image]
  constructor
  · rintro ⟨⟨hv,hp⟩,hk⟩
    obtain ⟨x,rfl⟩ := B.lift_mem hk
    have H := (hf.preimage (size_le.mpr (hs hv))).trans hl
    exact ⟨x, B.mem_inputs.mpr ⟨size_le.mp H,hv,hp⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(B.mem_inputs.mp hx).2,B.image_mem x⟩

theorem pull_sum [Fact p.Prime] (hs : s ⊆ square S)
    (hf : B.Fits (2*J*√p)) (hl : 2*(2*J*√p)*S/p ≤ L) (g : Point → ℂ) :
    ∑ v ∈ B.points s, g v = ∑ x ∈ B.inputs L s, g (B.apply x) := by
  rw [B.points_as_inputs hs hf hl,sum_image B.inj.injOn]

theorem count_inputs [Fact p.Prime] (hs : s ⊆ square S)
    (hf : B.Fits (2*J*√p)) (hl : 2*(2*J*√p)*S/p ≤ L) (hS : (p:ℝ) ≤ S) :
    ((B.inputs L s).card:ℝ) ≤ 36*S^2/p := by
  have he := B.point_count hS hs
  rwa [B.points_as_inputs hs hf hl,card_image_iff.mpr B.inj.injOn] at he

end Frame

end Plane

end
end
end Complements
end

/- KloostermanComplements.GroupCauchy -/
section
/-! # Removing a common factor by Cauchy and splitting the ordered pairs -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {ι κ : Type*}

theorem square_mean_le (s : Finset ι) (G : ι → ℂ) (u : ι → ℂ)
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖∑ x ∈ s, u x * G x‖^2 ≤ s.card * ∑ x ∈ s, ‖G x‖^2 := by
  have he : ‖∑ x ∈ s, u x * G x‖ ≤ ∑ x ∈ s, ‖G x‖ :=
    norm_sum_le_of_le _ fun x _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hu _)
  have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => 1) (fun x => ‖G x‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (by simpa using hc)

theorem re_square (z : ℂ) : ‖z‖^2 = (z * star z).re := by
  change _ = (z * starRingEnd ℂ z).re
  rw [Complex.mul_conj,Complex.sq_norm,Complex.ofReal_re]

def cross (s : Finset ι) (G : κ → ι → ℂ) (B C : κ) :=
  ∑ x ∈ s, G B x * star (G C x)

theorem cross_sum (s : Finset ι) (t : Finset κ) (G : κ → ι → ℂ) :
    ∑ x ∈ s, ‖∑ B ∈ t, G B x‖^2 =
      ∑ B ∈ t, ∑ C ∈ t, (cross s G B C).re := by
  simp only [re_square,star_sum,sum_mul,mul_sum,Complex.re_sum,cross]
  rw [sum_comm, sum_comm (s := t) (t := t)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem row_cross (s : Finset ι) (t : Finset κ) (G : κ → ι → ℂ)
    (B : κ) (P : κ → Prop) [DecidablePred P] {M N K : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hp : ((t.filter P).card:ℝ) ≤ M)
    (ha : ∀ C ∈ t, ‖cross s G B C‖ ≤ K)
    (hb : ∀ C ∈ t, ¬ P C → ‖cross s G B C‖ ≤ N) :
    ∑ C ∈ t, (cross s G B C).re ≤ M*K + t.card*N := by
  rw [← sum_filter_add_sum_filter_not t P]
  apply add_le_add
  · have he := sum_le_sum (s := t.filter P) (fun C h =>
      (Complex.re_le_norm _).trans (ha C (mem_filter.mp h).1))
    rw [sum_const,nsmul_eq_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right hp hK)
  · have he := sum_le_sum (s := t.filter (fun C => ¬ P C)) (fun C h =>
      (Complex.re_le_norm _).trans (hb C (mem_filter.mp h).1 (mem_filter.mp h).2))
    rw [sum_const,nsmul_eq_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hN)

theorem summed_cross (s : Finset ι) (t : Finset κ) (G : κ → ι → ℂ)
    (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (P : κ → κ → Prop) [∀ j, DecidablePred (P j)]
    {M N K : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hp : ∀ B ∈ t, ((t.filter (P B)).card:ℝ) ≤ M)
    (ha : ∀ B ∈ t, ∀ C ∈ t, ‖cross s G B C‖ ≤ K)
    (hb : ∀ B ∈ t, ∀ C ∈ t, ¬ P B C → ‖cross s G B C‖ ≤ N) :
    ‖∑ x ∈ s, u x * ∑ B ∈ t, G B x‖^2 ≤ s.card * (t.card * (M*K + t.card*N)) := by
  refine (square_mean_le s _ u hu).trans ?_
  rw [cross_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (sum_le_sum fun B h => row_cross s t G B (P B) hN hK
    (hp B h) (ha B h) (hb B h)).trans_eq (by rw [sum_const,nsmul_eq_mul])

end Plane

end
end
end Complements
end
