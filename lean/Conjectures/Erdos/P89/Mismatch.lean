import Mathlib
import Conjectures.Erdos.P89.Tone

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- LowAndMiddle -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def flipX (i : Bool) (a : Segment) : Segment := (twist i a.1,a.2)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem flip_inj (i : Bool) : Function.Injective (flipX i) :=
  Function.LeftInverse.injective (g:=flipX i) (fun a => by simp [flipX])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def mass (i : Bool) (P : Finset ℂ) (g : Motion) : ℝ := Spin.freq i P g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mass_nn (i : Bool) (P : Finset ℂ) (g : Motion) : 0 ≤ mass i P g :=
  Nat.cast_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mass_ub (i : Bool) (P : Finset ℂ) (g : Motion) : mass i P g ≤ P.card :=
  Nat.cast_le.mpr (card_filter_le ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mass_ge (i : Bool) (hz : z ∈ All P) : 2 ≤ mass i P (move i z) :=
  by unfold mass; exact_mod_cast freq_two i hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cluster_pop {E : Finset Segment} (he : E ⊆ P ×ˢ P)
    (h : ∀ x ∈ dom i P g, (x,send i g x) ∈ E) :
    pop (E.image (flipX i)) g = mass i P g := by
  unfold pop mass Spin.freq
  congr 1
  apply card_bij' (fun a _ => twist i a.1)
    (fun x _ => (twist i x,send i g x))
  · intro a ha
    obtain ⟨ha,he'⟩ := mem_matchesOf.mp ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    have hm := mem_product.mp (he hp)
    simp only [flipX,twist_twice]
    have e : send i g p.1 = p.2 := he'
    exact mem_filter.mpr ⟨hm.1,e.symm ▸ hm.2⟩
  · intro x hx
    exact mem_matchesOf.mpr ⟨mem_image_of_mem (flipX i) (h x hx),rfl⟩
  · intro a ha
    simp only [twist_twice,send,(mem_matchesOf.mp ha).2]
  · exact fun x _ => twist_twice i x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pool_sub (i : Bool) (h : E ⊆ P) :
    E.image (twist i) ⊆ pool i P := (image_mono _ h).trans subset_union_right

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cluster_sub {T : Finset Segment} (i : Bool) (he : T ⊆ P ×ˢ P) :
    T.image (flipX i) ⊆ pool i P ×ˢ pool i P := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨hx,hy⟩ := mem_product.mp (he hp)
  exact mem_product.mpr ⟨pool_sub i Subset.rfl (mem_image_of_mem _ hx),mem_union_left _ hy⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fiber_first (ha : A ⊆ All P) (i : Bool) (g : Motion) :
    (fiber i A g).image Prod.fst ⊆ dom i P g ×ˢ dom i P g := by
  intro p hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  obtain ⟨hz',rfl⟩ := mem_fiber.mp hz
  exact mem_product.mpr ⟨fst_mem i (ha hz'),snd_mem i (ha hz')⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem compare_sum (ha : A ⊆ All P) (i : Bool) :
    (A.card:ℝ) ≤ ∑ g ∈ A.image (move i), mass i P g ^2 := by
  rw [card_eq_sum_card_fiberwise (s:=A) (t:=A.image (move i)) (f:=move i)
    (fun _ hz => mem_image_of_mem _ hz),Nat.cast_sum]
  refine sum_le_sum fun g hg => ?_
  have hh := card_le_card (fiber_first ha i g)
  rw [card_image_iff.mpr (source_inj ha i g),card_product,← sq] at hh
  unfold mass Spin.freq
  rw [← Nat.cast_pow]
  exact Nat.cast_le.mpr hh

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Link := Label × Label
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def piece (P : Finset ℂ) (v : ℝ) (a : Label) := P.filter fun x => label v x = a
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def people (P : Finset ℂ) (v : ℝ) (a : Label) : ℝ := (piece P v a).card
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def zone (P : Finset ℂ) (v : ℝ) (p : Link) := piece P v p.1 ×ˢ piece P v p.2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def mark (i : Bool) (v : ℝ) (g : Motion) (x : ℂ) := (label v x,label v (send i g x))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def links (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) :=
  (dom i P g).image (mark i v g)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def attend (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) (p : Link) : ℝ :=
  ((dom i P g).filter fun x => mark i v g x = p).card
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def load (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) (p : Link) :=
  charge ((piece P v p.1).image (twist i)) (piece P v p.2) g
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def tax (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) :=
  ∑ p ∈ links i P v g, load i P v g p

variable {a : Label} {l : Link}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem people_nn (P : Finset ℂ) (v : ℝ) (a : Label) : 0 ≤ people P v a := Nat.cast_nonneg _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem people_pos (ha : a ∈ labels P v) : 0 < people P v a := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem people_sum (P : Finset ℂ) (v : ℝ) :
    ∑ a ∈ labels P v, people P v a = (P.card:ℝ) := by
  unfold people piece labels
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem attend_sum (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) :
    ∑ p ∈ links i P v g, attend i P v g p = mass i P g := by
  unfold attend links mass Spin.freq
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem link_mem (hl : l ∈ links i P v g) :
    l ∈ labels P v ×ˢ labels P v := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem attend_nn (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) (l : Link) :
    0 ≤ attend i P v g l := Nat.cast_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem attend_eq (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) (l : Link) :
    attend i P v g l =
    pop (((piece P v l.1).image (twist i)) ×ˢ piece P v l.2) g := by
  unfold attend pop
  congr 1
  apply card_bij' (fun x _ => (twist i x,send i g x)) (fun p _ => twist i p.1)
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_matchesOf.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ (mem_filter.mpr ⟨ha,congrArg Prod.fst he⟩),
        mem_filter.mpr ⟨hb,congrArg Prod.snd he⟩⟩,rfl⟩
  · intro p hp
    obtain ⟨hp,he⟩ := mem_matchesOf.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨x,hx,he'⟩ := mem_image.mp ha
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hb
    have hh : send i g x = p.2 := by rw [send,he',he]
    rw [← he',twist_twice]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hh.symm ▸ hy⟩,Prod.ext h₁ ?_⟩
    exact (congrArg (label v) hh).trans h₂
  · exact fun x _ => twist_twice i x
  · intro p hp
    simp [send,(mem_matchesOf.mp hp).2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem load_nn (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) (l : Link) :
    0 ≤ load i P v g l := charge_nonneg ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem load_mul (hl : l ∈ links i P v g) (he : 2 ≤ attend i P v g l) :
    attend i P v g l ^2 =
    load i P v g l * √(people P v l.1*people P v l.2) := by
  have h₁ := people_pos (mem_product.mp (link_mem hl)).1
  have h₂ := people_pos (mem_product.mp (link_mem hl)).2
  have h₃ : 0 < √(people P v l.1*people P v l.2) := by positivity
  unfold load charge
  rw [← attend_eq,if_pos he,card_image_of_injective _ (twist_iso i).injective]
  exact (div_mul_cancel₀ _ h₃.ne').symm

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tax_nn (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) :
    0 ≤ tax i P v g := sum_nonneg fun _ _ => load_nn ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tax_sum (hC : SparseCount C) (hc : 0 ≤ C)
    (hn : P.card ≤ n) (hu : ∀ g ∈ G, ‖g.u‖ = 1) (i : Bool) (v : ℝ) :
    ∑ g ∈ G, tax i P v g ≤ 64*C*L n*n^2 := by
  let T := labels P v ×ˢ labels P v
  apply le_trans (b:=∑ g ∈ G, ∑ p ∈ T, load i P v g p) (sum_le_sum fun _ _ =>
    sum_le_sum_of_subset_of_nonneg (fun _ h => link_mem h) (fun _ _ _ => load_nn ..))
  have hl : L (pool i P).card ≤ 2*L n := by
    apply (large_log ((pool_size i P).trans (Nat.mul_le_mul_left 2 hn))).trans
    by_cases hn' : n = 0
    · simp [hn',L]
    have ht : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn'
    unfold L
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    have hs := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2*n by linarith)
    linarith
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ T, 32*C*(2*L n)*(people P v p.1*people P v p.2) := by
      refine sum_le_sum fun p _ => ?_
      have hh := hC.charge_le (P:=pool i P) hc
        (pool_sub i (show piece P v p.1 ⊆ P from filter_subset ..))
        (show piece P v p.2 ⊆ pool i P from (filter_subset ..).trans subset_union_left) hu
      rw [card_image_of_injective _ (twist_iso i).injective] at hh
      apply hh.trans
      unfold people
      gcongr
    _ = 64*C*L n*P.card^2 := by
      unfold T
      rw [← mul_sum,sum_product]
      simp only [← mul_sum,people_sum,← sum_mul]
      ring
    _ ≤ _ := by have := log_scale_nonneg n; gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def gross (P : Finset ℂ) (v : ℝ) (T : Finset Link) :=
  ∑ l ∈ T, √(people P v l.1*people P v l.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem gross_nn (P : Finset ℂ) (v : ℝ) (T : Finset Link) : 0 ≤ gross P v T :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem attend_bound {T : Finset Link} (ht : T ⊆ links i P v g) :
    ∑ l ∈ T, attend i P v g l ≤ 2*T.card + √(tax i P v g*gross P v T) := by
  let b (l : Link) := √(people P v l.1*people P v l.2)
  let a (l : Link) := load i P v g l
  have hb (l) : 0 ≤ b l := sqrt_nonneg _
  have ha (l) : 0 ≤ a l := load_nn ..
  have hh (l) (hl : l ∈ T) : attend i P v g l ≤ 2 + √(a l)*√(b l) := by
    rcases le_total (attend i P v g l) 2 with h | h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    rw [← Real.sqrt_mul (ha l),← show attend i P v g l ^2 = a l*b l from load_mul (ht hl) h,
      Real.sqrt_sq (attend_nn ..)]
    linarith
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (T.card:ℝ)]
  apply add_le_add le_rfl
  have h₁ : ∑ l ∈ T, a l ≤ tax i P v g :=
    sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => load_nn ..)
  have hc := sum_mul_sq_le_sq_mul_sq T (fun l => √(a l)) (fun l => √(b l))
  simp only [Real.sq_sqrt (ha _),Real.sq_sqrt (hb _)] at hc
  have := tax_nn i P v g
  have := gross_nn P v T
  apply Real.le_sqrt_of_sq_le
  exact hc.trans (mul_le_mul_of_nonneg_right h₁ (gross_nn ..))

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

structure ScaleOK (n : ℕ) (Z F : ℝ) : Prop where
  wide : 100 ≤ F
  large : F ≤ Z
  logs : L n ≤ F
  size : Z^330 ≤ n

namespace ScaleOK
variable (sc : ScaleOK n Z F)
include sc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Fpos : 0 < F := by linarith [sc.wide]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem largeZ : 100 ≤ Z := sc.wide.trans sc.large
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem one : 1 ≤ Z := by linarith [sc.largeZ]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pos : 0 < Z := one_pos.trans_le sc.one
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem powbig {j k : ℕ} (h : j ≤ k) : Z^j ≤ Z^k := pow_le_pow_right₀ sc.one h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem powN {j : ℕ} (h : j ≤ 330) : Z^j ≤ n := (sc.powbig h).trans sc.size
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem npos : 0 < (n:ℝ) := by simpa using lt_of_lt_of_le (zero_lt_one) (sc.powN (j:=0) (by decide))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem high {j : ℕ} (h : 1 ≤ j) : 100 ≤ Z^j :=
  sc.largeZ.trans (le_self_pow₀ sc.one (by omega))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tiny : 0 < (Z^100)⁻¹ := inv_pos.mpr (pow_pos sc.pos _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem disk : (Z^100)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ sc.one)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem min_mass : 2 ≤ Z^165 := by linarith [sc.high (j:=165) (by decide)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem good_mass : Z^165 ≤ n/Z^96 := by
  have := sc.pos
  rw [le_div_iff₀ (by positivity),← pow_add]
  exact sc.powN (by decide)
end ScaleOK

structure Traffic (P : Finset ℂ) (n : ℕ) (Z F : ℝ) : Prop extends ScaleOK n Z F where
  unit : ∀ x ∈ P, ‖x‖ ≤ 1
  card : P.card ≤ n
  spread : Spread P (n*F) (Z^100)⁻¹ 1.75
  heavy : ∀ a ∈ labels P (Z^100)⁻¹, (n:ℝ)/Z^177 ≤ people P (Z^100)⁻¹ a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Light (i : Bool) (P : Finset ℂ) (n : ℕ) (Z T : ℝ) (g : Motion) :=
  tax i P (Z^100)⁻¹ g ≤ T*mass i P g^2/n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Big (i : Bool) (P : Finset ℂ) (n : ℕ) (Z T : ℝ) (g : Motion) :=
  n/Z^96 < mass i P g ∧ Light i P n Z T g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem zone_area (P : Finset ℂ) (v : ℝ) (l : Link) :
    ((zone P v l).card:ℝ) = people P v l.1 * people P v l.2 := by
  rw [zone,card_product,Nat.cast_mul]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem zones_le (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hv : 0 < v) (hg : ‖g.u‖ = 1)
    (hh : ‖h.u‖ = 1) (he : tag v g = tag v h) :
    ∑ l ∈ links i P v g, ((zone P v l).card:ℝ) ≤ (reach i P v h).card := by
  have hu : (links i P v g).biUnion (zone P v) ⊆ reach i P v h := by
    intro a ha
    obtain ⟨l,hl,ha⟩ := mem_biUnion.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨hy,hb⟩ := mem_product.mp ha
    obtain ⟨hy,h₁⟩ := mem_filter.mp hy
    obtain ⟨hb,h₂⟩ := mem_filter.mp hb
    exact reach_exact hv hg hh hp he hy hb h₁.symm h₂.symm
  have hd : Set.PairwiseDisjoint (links i P v g : Set Link) (zone P v) := by
    intro a _ b _ hne
    apply disjoint_left.mpr
    intro z hz hw
    have eq (l) (h : z ∈ zone P v l) : (label v z.1,label v z.2) = l :=
      Prod.ext (mem_filter.mp (mem_product.mp h).1).2 (mem_filter.mp (mem_product.mp h).2).2
    exact hne ((eq a hz).symm.trans (eq b hw))
  rw [← Nat.cast_sum,← card_biUnion hd]
  exact Nat.cast_le.mpr (card_le_card hu)

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem link_volume {T m k b J : ℝ} (sc : ScaleOK n Z F)
    (hk : Z^165 ≤ k) (hJ : 0 ≤ J) (_hT : 0 ≤ T) (hb : 0 ≤ b)
    (hs : k ≤ 2*J+√(T*b)) (ht : T ≤ F*k^2/n)
    (hm : J*(n/Z^177:ℝ)^2 ≤ m) (hc : b*(n/Z^177:ℝ) ≤ m) :
    (n:ℝ)^2/Z^190 ≤ m := by
  have hz := sc.pos
  have hn := sc.npos
  have h0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  by_contra! h
  have hj : J ≤ Z^164 := by
    apply le_of_mul_le_mul_right _ (show 0 < (n/Z^177:ℝ)^2 by positivity)
    exact hm.trans (h.le.trans_eq (by field_simp))
  have hk' : 100*J ≤ k := by
    apply le_trans _ hk
    rw [show (165:ℕ)=1+164 by decide,pow_add,pow_one]
    exact mul_le_mul sc.largeZ hj hJ hz.le
  have h₁ : b ≤ n/Z^13 := by
    apply le_of_mul_le_mul_right _ (show 0 < (n/Z^177:ℝ) by positivity)
    exact hc.trans (h.le.trans_eq (by field_simp))
  have h₂ : T*b ≤ k^2/100 := by
    apply (mul_le_mul ht h₁ hb (by have := sc.Fpos; positivity)).trans
    have hf : 100*F ≤ Z^13 := by
      apply le_trans _ (sc.powbig (by decide : 2 ≤ 13))
      rw [sq]; exact mul_le_mul sc.largeZ sc.large sc.Fpos.le hz.le
    field_simp
    rwa [mul_comm]
  have hs' : √(T*b) ≤ k/2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith [sq_nonneg k]⟩
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.volume (ht : Traffic P n Z F) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1)
    (he : tag (Z^100)⁻¹ g = tag (Z^100)⁻¹ h) (hk : Z^165 ≤ mass i P g)
    (ha : Light i P n Z F g) :
    (n:ℝ)^2/Z^190 ≤ (reach i P (Z^100)⁻¹ h).card := by
  let v := (Z^100)⁻¹
  let T := links i P v g
  have hf (l) (hl : l ∈ T) : (n/Z^177:ℝ)^2 ≤ ((zone P v l).card:ℝ) := by
    rw [zone_area,sq]
    have := ht.pos
    exact mul_le_mul (ht.heavy _ (mem_product.mp (link_mem hl)).1)
      (ht.heavy _ (mem_product.mp (link_mem hl)).2) (by positivity) (people_nn ..)
  have hd := zones_le (i:=i) ht.unit ht.tiny hg hh he
  have hs := attend_bound (i:=i) (g:=g) (v:=v) (P:=P) Subset.rfl
  rw [attend_sum] at hs
  apply link_volume ht.toScaleOK hk (Nat.cast_nonneg _) (tax_nn ..) (gross_nn ..) hs ha
  · rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum hf).trans hd
  unfold gross
  rw [sum_mul]
  apply le_trans _ hd
  refine sum_le_sum fun l hl => ?_
  rw [← zone_area]
  have hl' := Real.le_sqrt_of_sq_le (hf l hl)
  exact (mul_le_mul_of_nonneg_left hl' (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ScaleOK.log_range (sc : ScaleOK n Z F) :
    1 + Real.log (n/Z^96) - Real.log (Z^165) ≤ 4*L n := by
  have hn := sc.npos
  have hz := sc.pos
  have h₁ := one_le_pow₀ (n:=96) sc.one
  have h₂ := Real.log_nonneg (one_le_pow₀ (n:=165) sc.one)
  have he := Real.log_le_log (by positivity : 0 < (n:ℝ)/Z^96) (div_le_self hn.le h₁)
  have h₃ : 1 ≤ n := Nat.cast_pos.mp hn
  linarith [log_le_L h₃,log_scale (n:=n) (by exact_mod_cast h₃)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ScaleOK.product_bound {M : ℝ} (sc : ScaleOK n Z F) (hm : (n:ℝ)^2/Z^190 ≤ M) :
    (n:ℝ)/Z^96 + 2*n/Z^165 + √M ≤ 4*(Z^95*M/n) := by
  have hn := sc.npos
  have hz := sc.pos
  have h₁ : n/Z^95 ≤ √M := by
    apply Real.le_sqrt_of_sq_le
    exact le_trans (le_of_eq (by field_simp)) hm
  have h₂ : √M ≤ Z^95*M/n := by
    rw [le_div_iff₀ hn]
    have h₃ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp h₁)
      (Real.sqrt_nonneg M)
    rw [← mul_assoc,Real.mul_self_sqrt (le_trans (by positivity) hm)] at h₃
    rwa [mul_comm (Z^95)]
  have h₃ := div_le_div_of_nonneg_left hn.le (by positivity)
    (sc.powbig (by decide : 95 ≤ 96))
  have h₄ := div_le_div_of_nonneg_left hn.le (by positivity)
    (sc.powbig (by decide : 95 ≤ 165))
  rw [mul_div_assoc]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def stage (i : Bool) (P : Finset ℂ) (n : ℕ) (Z F : ℝ) (g : Motion) : Prop :=
  ‖g.u‖ = 1 ∧ Z^165 ≤ mass i P g ∧ mass i P g ≤ n/Z^96 ∧ Light i P n Z F g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem band_bound (ht : Traffic P n Z F) (hc : SparseCount C) (hc' : 0 ≤ C)
    (hs : ∀ g ∈ G, stage i P n Z F g)
    (hh : h ∈ G) (he : ∀ g ∈ G, tag (Z^100)⁻¹ g = tag (Z^100)⁻¹ h) :
    ∑ g ∈ G, mass i P g ^ 2 ≤
      128*C*L n*Z^95/n * ((reach i P (Z^100)⁻¹ h).card:ℝ)^2 := by
  let v := (Z^100)⁻¹
  let E := reach i P v h
  let Q := E.image (flipX i)
  have hQ : Q ⊆ pool i P ×ˢ pool i P := cluster_sub i (filter_subset ..)
  have hs' (g) (hg : g ∈ G) : pop Q g = mass i P g := by
    apply cluster_pop (filter_subset ..)
    intro x hx
    have hm := mem_filter.mp hx
    exact reach_exact ht.tiny (hs g hg).1 (hs h hh).1 ht.unit (he g hg) hm.1 hm.2 rfl rfl
  have hb := (hc.band hc' hQ (fun g hg => (hs g hg).1) ht.min_mass ht.good_mass
    (fun g hg => by rw [hs' g hg]; exact ⟨(hs g hg).2.1,(hs g hg).2.2.1⟩)).1
  rw [sum_congr rfl (g:=fun g => mass i P g ^ 2) (fun g hg => by rw [hs' g hg])] at hb
  have hq : Q.card = E.card := card_image_of_injective _ (flip_inj i)
  rw [hq] at hb
  apply hb.trans
  have hl := log_scale_nonneg n
  have h₁ := hs h hh
  have hm : (n:ℝ)^2/Z^190 ≤ E.card := ht.volume h₁.1 h₁.1 rfl h₁.2.1 h₁.2.2.2
  have hp : ((pool i P).card:ℝ) ≤ 2*n := by
    exact_mod_cast (pool_size i P).trans (Nat.mul_le_mul_left 2 ht.card)
  have hz := ht.pos
  have hn := ht.npos
  have hw : 0 ≤ 1 + Real.log (n/Z^96) - Real.log (Z^165) := by
    linarith [Real.log_le_log (by positivity) ht.good_mass]
  calc
    _ ≤ 8*(C*(4*(Z^95*E.card/n))*E.card)*(4*L n) := by
      apply mul_le_mul _ ht.log_range hw (by positivity)
      have hh' := ht.product_bound hm
      gcongr
      exact le_trans (by gcongr) hh'
    _ = _ := by change _ = _ * (E.card:ℝ)^2; ring

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sum_reps {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) (w : α → ℝ) :
    ∃ B ⊆ A, Set.InjOn f B ∧
      ∑ a ∈ A, w a = ∑ b ∈ B, ∑ a ∈ A.filter (fun a => f a = f b), w a := by
  obtain ⟨B,hB,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn (f:=f) (A : Set α) (A.image f)
    (fun _ hy => by simpa using hy)
  refine ⟨B,hB,hi,?_⟩
  rw [← sum_fiberwise_of_maps_to (s:=A) (g:=f) (t:=A.image f)
    (fun _ hx => mem_image_of_mem _ hx),← he,sum_image hi]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.mid_cost (ht : Traffic P n Z F) (hc : SparseCount C) (hc' : 0 ≤ C)
    (hs : ∀ g ∈ G, stage i P n Z F g) :
    ∑ g ∈ G, mass i P g^2 ≤ 1024*C*credit*n^3 := by
  obtain ⟨B,hB,hi,he⟩ := sum_reps G (tag (Z^100)⁻¹) (fun g => mass i P g ^2)
  have hb : Separated (Z^100)⁻¹ B := ⟨ht.tiny,fun g hg => (hs g (hB hg)).1,hi⟩
  have hn := ht.npos
  have hz := ht.pos
  have hf := ht.Fpos
  have hl := log_scale_nonneg n
  have cc := credit_pos
  rw [he]
  apply (sum_le_sum fun b h => band_bound ht hc hc'
    (G:=G.filter fun g => tag (Z^100)⁻¹ g = tag (Z^100)⁻¹ b)
    (i:=i) (fun _ hg => hs _ (mem_filter.mp hg).1) (mem_filter.mpr ⟨hB h,rfl⟩)
    (fun _ hg => (mem_filter.mp hg).2)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (reach_mean hb ht.unit ht.card (by linarith [ht.wide])
    ht.one ht.spread (ht.powN (by decide)) i) (by positivity)).trans
  have hw := ht.logs.trans ht.large
  calc
    _ ≤ 128*C*Z*Z^95/n * (8*Z*(credit*(n:ℝ)^4*Z^2*(Z^100)⁻¹)) := by
      have hx := ht.large
      gcongr
    _ = 1024*C*credit*n^3/Z := by field_simp; ring
    _ ≤ _ := div_le_self (by positivity) ht.one

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ScaleOK.expensive (ht : ScaleOK n Z F) (hc : SparseCount C) (hc' : 0 ≤ C)
    (hn : P.card ≤ n) (hu : ∀ g ∈ G, ‖g.u‖ = 1)
    (hs : ∀ g ∈ G, ¬ Light i P n Z F g) :
    ∑ g ∈ G, mass i P g^2 ≤ 64*C*n^3 := by
  have hf := ht.Fpos
  have hz := ht.npos
  have hh (g) (hg : g ∈ G) : mass i P g^2 ≤ tax i P (Z^100)⁻¹ g * n/F := by
    rw [le_div_iff₀ hf,mul_comm _ F]
    exact (div_le_iff₀ hz).mp (le_of_not_ge (hs g hg))
  apply (sum_le_sum hh).trans
  rw [← sum_div,← sum_mul]
  apply le_trans (b:=64*C*F*n^2*n/F)
  · have he := (tax_sum hc hc' hn hu i (Z^100)⁻¹).trans
      (show 64*C*L n*n^2 ≤ 64*C*F*n^2 by have := ht.logs; gcongr)
    gcongr
  exact le_of_eq (by field_simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.eliminate (ht : Traffic P n Z F) (hc : SparseCount C) (hc' : 0 ≤ C)
    (ha : A ⊆ All P) (hs : ∀ z ∈ A, Z^165 ≤ mass i P (move i z) ∧
      ¬ Big i P n Z F (move i z)) :
    (A.card:ℝ) ≤ (1024*credit+64)*C*n^3 := by
  let G := A.image (move i)
  have hg (g) (h : g ∈ G) : ‖g.u‖ = 1 ∧ Z^165 ≤ mass i P g ∧ ¬ Big i P n Z F g := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨unit_move i (ha hz),hs z hz⟩
  apply (compare_sum ha i).trans
  rw [← sum_filter_add_sum_filter_not G (Light i P n Z F)]
  apply le_trans (b:=1024*C*credit*n^3+64*C*n^3)
  · apply add_le_add
    · apply ht.mid_cost hc hc'
      intro g h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      obtain ⟨hu,hk,hb⟩ := hg g h
      exact ⟨hu,hk,le_of_not_gt (fun h₀ => hb ⟨h₀,h'⟩),h'⟩
    · exact ht.expensive hc hc' ht.card (fun g h => (hg g (mem_filter.mp h).1).1)
        (fun _ h => (mem_filter.mp h).2)
  exact le_of_eq (by ring)

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ScaleOK.low (sc : ScaleOK n Z F) (hz : F^400 ≤ Z) : LowScale (Z^165) F n where
  big := sc.wide
  wide := hz.trans (le_self_pow₀ sc.one (by decide))
  small := by rw [← pow_mul]; exact sc.size
  logs := sc.logs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem scale_spread (hZ : 1 ≤ Z) (hF : 1 ≤ F) (hn : P.card ≤ n)
    (h : Spread P (n*F) (Z^100)⁻¹ 1.75) : Spread P (n*F) (Z^165)⁻¹ 1.05 := by
  intro x t ht
  have hz := one_pos.trans_le hZ
  have hf := one_pos.trans_le hF
  have hp := lt_of_lt_of_le (by positivity) ht
  rcases le_total 1 t with hb|hb
  · have hc : (disk P x t).card ≤ n := (card_filter_le ..).trans hn
    exact (Nat.cast_le.mpr hc).trans
      ((le_mul_of_one_le_right (Nat.cast_nonneg _) hF).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hb (by norm_num))))
  rcases le_total (Z^100)⁻¹ t with he|he
  · exact (h x t he).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp hb (by norm_num)) (by positivity))
  have hq : disk P x t ⊆ disk P x (Z^100)⁻¹ := fun _ hy =>
    mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.trans he⟩
  apply (Nat.cast_le.mpr (card_le_card hq)).trans
  apply (spread_inv hZ hf.le h x 100 175 (by decide) (by norm_num)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (rpow_le_rpow (by positivity) ht (by norm_num : (0:ℝ) ≤ 1.05))
  rw [inv_rpow (by positivity),← rpow_natCast_mul hz.le]
  apply inv_anti₀ (by positivity)
  exact (rpow_le_rpow_of_exponent_le hZ (by norm_num : (↑(165:ℕ):ℝ)*1.05 ≤ ↑(175:ℕ))).trans_eq
    (rpow_natCast ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Valid (P : Finset ℂ) (n : ℕ) (Z F : ℝ) (z : Comparison) :=
  ∃ i : Bool, Big i P n Z F (move i z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.invalid {M : ℝ} {B : ℕ} (ht : Traffic P n Z F) (hc : SparseCount C) (hc' : 0 ≤ C)
    (hz₀ : F^400 ≤ Z) (hM : LowCost M) (ha : A ⊆ All P) (hb : ∀ z ∈ A, LineCap P B z.1)
    (hs : ∀ z ∈ A, ¬ Valid P n Z F z) :
    (A.card:ℝ) ≤ (M*(B+1)*(1+log F) + 2*((1024*credit+64)*C))*n^3 := by
  let D (i : Bool) := A.filter fun z => Z^165 ≤ mass i P (move i z)
  let R := A.filter fun z => ∀ i, mass i P (move i z) < Z^165
  have hh : A ⊆ R ∪ D false ∪ D true := by
    intro z hz
    simp only [R,D,mem_union,mem_filter,hz,true_and,Bool.forall_bool]
    by_cases h : Z^165 ≤ mass false P (move false z)
    · exact Or.inl (Or.inr h)
    by_cases h' : Z^165 ≤ mass true P (move true z)
    · exact Or.inr h'
    exact Or.inl (Or.inl ⟨lt_of_not_ge h,lt_of_not_ge h'⟩)
  have hd (i : Bool) : ((D i).card:ℝ) ≤ (1024*credit+64)*C*n^3 :=
    ht.eliminate hc hc' ((filter_subset ..).trans ha) (fun z hz =>
      ⟨(mem_filter.mp hz).2,fun he => hs z (mem_filter.mp hz).1 ⟨i,he⟩⟩)
  have hs' := scale_spread ht.one (by linarith [ht.wide]) ht.card ht.spread
  have hr : (R.card:ℝ) ≤ M*(B+1)*(1+log F)*n^3 := by
    apply hM (ht.low hz₀) ht.card ht.unit hs' ((filter_subset ..).trans ha)
      (fun z hz => hb z (mem_filter.mp hz).1)
    intro z hz i
    exact ((mem_filter.mp hz).2 i).le.trans (le_mul_of_one_le_right
      (pow_nonneg ht.pos.le _) (one_le_pow₀ (by linarith [ht.wide])))
  have hl := (card_le_card hh).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  have hh' := Nat.cast_le (α:=ℝ) |>.mpr hl
  push_cast at hh'
  linarith only [hh',hd false,hd true,hr]

end Erdos89.Spatial

end
end


/- MassMismatch -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

open Beck

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem joined_le (hp : p ∈ P.offDiag) :
    P.filter (Spin.Joined p) ⊆ sectionOf P conj (Beck.join conj p) := by
  have ht := Beck.join_hits hp (conj : ℂ → ℂ)
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp ht
  let g := Beck.join conj p
  have h₁ : g.u*p.1+g.v = conj p.1 := (mem_section.mp ha).2
  have h₂ : g.u*p.2+g.v = conj p.2 := (mem_section.mp hb).2
  intro x hx
  obtain ⟨hx,t,he⟩ := mem_filter.mp hx
  have he' : x = (t:ℂ)*(p.2-p.1)+p.1 := sub_eq_iff_eq_add.mp he
  apply mem_section.mpr
  refine ⟨hx,?_⟩
  change g.u*x+g.v = conj x
  rw [he',map_add,map_mul,map_sub,Complex.conj_ofReal]
  linear_combination (1-(t:ℂ))*h₁ + t*h₂

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem section_sq {a : ℂ} (hx : x ∈ sectionOf P conj g)
    (ha : a ∈ sectionOf P conj g) :
    g.u*(x-a)^2 = ((dist x a:ℝ):ℂ)^2 := by
  have h₁ := (mem_section.mp hx).2
  have h₂ := (mem_section.mp ha).2
  unfold act at h₁ h₂
  rw [dist_eq_norm,← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj,map_sub]
  linear_combination (x-a)*h₁ - (x-a)*h₂

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem section_size (P : Finset ℂ) (g : Motion) :
    (sectionOf P conj g).card ≤ 2*distinctDistances P + 2 := by
  let T := sectionOf P conj g
  obtain he | ⟨a,ha⟩ := T.eq_empty_or_nonempty
  · exact le_trans (le_of_eq (show T.card = 0 by simp [he])) (Nat.zero_le _)
  have he : T.image (fun x => dist x a) ⊆ insert 0 (distanceSet P) := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    by_cases h : x = a
    · simp [h]
    exact mem_insert_of_mem (mem_distanceSet.mpr
      ⟨x,(mem_section.mp hx).1,a,(mem_section.mp ha).1,h,rfl⟩)
  have ht : ((T.image (fun x => dist x a)).card:ℝ) ≤ (distinctDistances P:ℝ)+1 :=
    by exact_mod_cast (card_le_card he).trans (card_insert_le ..)
  have hs : (T.card:ℝ) ≤ (distinctDistances P+1:ℝ)*2 := by
    refine occupancy ht (by norm_num) fun x hx => ?_
    have hd : T.filter (fun y => dist y a = dist x a) ⊆ {x,a+a-x} := by
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      rw [mem_insert,mem_singleton]
      by_cases hu : g.u = 0
      · apply Or.inl
        apply (starRingEnd ℂ).injective
        have h₁ := (mem_section.mp hx).2
        have h₂ := (mem_section.mp hy).2
        simp only [act,hu,zero_mul,zero_add] at h₁ h₂
        exact h₂.symm.trans h₁
      have hh : (y-a)^2 = (x-a)^2 := by
        apply mul_left_cancel₀ hu
        rw [section_sq hy ha,section_sq hx ha,he]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
      · exact Or.inl (sub_left_inj.mp h)
      exact Or.inr (by linear_combination h)
    exact_mod_cast (card_le_card hd).trans ((card_insert_le ..).trans (by simp :
      ({a+a-x}:Finset ℂ).card+1 ≤ 2))
  have : T.card ≤ (distinctDistances P+1)*2 := by exact_mod_cast hs
  exact this.trans_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem line_saving (P : Finset ℂ) {b : ℕ} (hb : 0 < b) :
    ((P.offDiag.filter fun p => ¬ LineCap P (8*b) p).card:ℝ) ≤
      192*P.card^2/b + (2*distinctDistances P+2:ℝ)*(P.card*(b:ℝ)) := by
  obtain he | hp := P.eq_empty_or_nonempty
  · simp [he]
  have hs := rich_pairs hp hb (section_size P)
  push_cast at hs
  apply le_trans _ hs
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,(lt_of_not_ge h).le.trans (card_le_card (joined_le hp))⟩

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Few (P : Finset ℂ) (n b : ℕ) := (distinctDistances P:ℝ)*b^10 ≤ n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Few.sub (h : Few P n b) (he : E ⊆ P) : Few E n b :=
  le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (distinctDistances_mono he))
    (pow_nonneg (Nat.cast_nonneg _) _)) h

structure Quota (n b : ℕ) (F : ℝ) : Prop where
  big : (1000:ℝ) ≤ b
  small : (b:ℝ)^10 ≤ n
  ratio : (b:ℝ) ≤ F
  slow : log F ≤ b
  sparse : ∃ C : ℝ, 1 ≤ C ∧ SparseCount C ∧ C ≤ b ∧ (1024*credit+64)*C ≤ b
  low : ∃ M, 1 ≤ M ∧ LowCost M ∧ M ≤ b

namespace Quota

variable (q : Quota n b F)
include q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem one : (1:ℝ) ≤ b := by linarith [q.big]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pos : 0 < (b:ℝ) := one_pos.trans_le q.one
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem posF : 0 < F := q.pos.trans_le q.ratio
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem oneF : 1 ≤ F := q.one.trans q.ratio
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem powN {j : ℕ} (h : j ≤ 10) : (b:ℝ)^j ≤ n :=
  (pow_le_pow_right₀ q.one h).trans q.small
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem npos : 0 < (n:ℝ) := lt_of_lt_of_le (pow_pos q.pos _) q.small

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def remove (P : Finset ℂ) (b : ℕ) :=
  P.diag ∪ P.offDiag.filter fun p => ¬ LineCap P (8*b^2) p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem remove_le (hp : P.card ≤ n) (hf : Few P n b) :
    ((remove P b).card:ℝ) ≤ 200*n^2/(b:ℝ)^2 := by
  have hb := q.pos
  have hd : ((distinctDistances P:ℝ)+1)*b^4 ≤ 2*n := by
    have h₀ := (pow_le_pow_right₀ q.one (by decide : 4 ≤ 10))
    have he := (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (distinctDistances P))).trans hf
    linarith [q.powN (j:=4) (by decide)]
  have hn := q.npos
  apply (Nat.cast_le.mpr (card_union_le ..)).trans
  rw [Nat.cast_add,diag_card]
  apply (add_le_add (Nat.cast_le.mpr hp) (line_saving P
    (b:=b^2) (pow_pos (Nat.cast_pos.mp hb) _))).trans
  rw [Nat.cast_pow]
  apply le_trans (b:=(n:ℝ)+(192*n^2/(b:ℝ)^2+(2*distinctDistances P+2:ℝ)*(n*(b:ℝ)^2)))
  · gcongr
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith [q.powN (j:=2) (by decide)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem trim (hp : P.card ≤ n) (hf : Few P n b) (hs : S ⊆ P ×ˢ P)
    (hS : (n:ℝ)^2/b ≤ S.card) :
    ∃ T ⊆ S, T ⊆ P.offDiag ∧ (∀ p ∈ T, LineCap P (8*b^2) p) ∧
      (n:ℝ)^2/(2*b) ≤ T.card := by
  have hb := q.pos
  have hn := q.npos
  let T := S \ remove P b
  have hh (p) (h : p ∈ T) : p ∈ P.offDiag ∧ LineCap P (8*b^2) p := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp h
    have ho : p ∈ P.offDiag := by
      rw [← product_sdiff_diag]; exact mem_sdiff.mpr ⟨hs h,fun he => h' (mem_union_left _ he)⟩
    exact ⟨ho,of_not_not (fun he => h' (mem_union_right _ (mem_filter.mpr ⟨ho,he⟩)))⟩
  refine ⟨T,sdiff_subset,fun p h => (hh p h).1,fun p h => (hh p h).2,?_⟩
  have ht : (S.card:ℝ) ≤ T.card + ((remove P b).card:ℝ) := by
    exact_mod_cast (card_le_card_sdiff_add_card (s:=S) (t:=remove P b))
  have hl : 200*n^2/(b:ℝ)^2 ≤ (n:ℝ)^2/(2*b) := by
    field_simp; linarith [q.big]
  have hx : (n:ℝ)^2/b = 2*((n:ℝ)^2/(2*b)) := by field_simp
  linarith [q.remove_le hp hf]

end Quota

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Quota.lots (q : Quota n b F) (hf : Few P n b) (hs : S ⊆ P.offDiag)
    (hS : (n:ℝ)^2/(2*b) ≤ S.card) :
    100*b^5*n^3 ≤ ((comparisons S lengthOf).card:ℝ) := by
  have hn := q.npos
  have hb := q.pos
  have hc : (S.card:ℝ)^2 ≤ distinctDistances P*((comparisons S lengthOf).card:ℝ) := by
    exact_mod_cast comparisons_cs (f:=lengthOf) (B:=distanceSet P)
      (fun _ h => mem_image_of_mem _ (hs h))
  have hh := (pow_le_pow_left₀ (by positivity) hS 2).trans hc
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ ((n:ℝ)^2/(2*b))^2*b^10 := by
      have hq : 400 ≤ (b:ℝ)^3 := by
        linarith [le_self_pow₀ q.one (by decide : (3:ℕ) ≠ 0),q.big]
      field_simp; linarith
    _ ≤ (distinctDistances P:ℝ)*((comparisons S lengthOf).card:ℝ)*b^10 :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (distinctDistances P:ℝ)*b^10*((comparisons S lengthOf).card:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Quota.invalid (q : Quota n b F) (ht : Traffic P n Z F) (hz : F^400 ≤ Z)
    (ha : A ⊆ All P) (hb : ∀ z ∈ A, LineCap P (8*b^2) z.1)
    (hs : ∀ z ∈ A, ¬ Valid P n Z F z) :
    (A.card:ℝ) ≤ 20*b^4*n^3 := by
  obtain ⟨C,hC,hc,hc₁,hc₂⟩ := q.sparse
  obtain ⟨M,hM,hm,hm'⟩ := q.low
  apply (ht.invalid hc (by linarith) hz hm ha hb hs).trans
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hl := Real.log_nonneg q.oneF
  have h₁ : 8*(b:ℝ)^2+1 ≤ 9*(b:ℝ)^2 := by linarith [one_le_pow₀ (n:=2) q.one]
  have h₂ : 1+log F ≤ 2*b := by linarith [q.one,q.slow]
  calc
    _ ≤ (b:ℝ)*(9*b^2)*(2*b)+2*b := by gcongr
    _ ≤ _ := by linarith [le_self_pow₀ q.one (by decide : (4:ℕ) ≠ 0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Pass (P : Finset ℂ) (n : ℕ) (Z F : ℝ) (z : Comparison) :=
  Valid P n Z F z ∧ Valid P n Z F (opposite z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Quota.both (q : Quota n b F) (ht : Traffic P n Z F) (hz : F^400 ≤ Z)
    (hf : Few P n b) (hs : S ⊆ P ×ˢ P) (hS : (n:ℝ)^2/b ≤ S.card) :
    ∃ A ⊆ comparisons S lengthOf, A ⊆ All P ∧
      (∀ z ∈ A, Pass P n Z F z) ∧ 50*b^5*n^3 ≤ (A.card:ℝ) := by
  obtain ⟨T,hts,hT,hB,hT'⟩ := q.trim ht.card hf hs hS
  let R := comparisons T lengthOf
  let I := R.filter fun z => ¬ Valid P n Z F z
  let J := R.filter fun z => ¬ Valid P n Z F (opposite z)
  let A := R.filter (Pass P n Z F)
  have hr : R ⊆ All P := comparisons_mono hT _
  have hh (z) (h : z ∈ R) := hB z.1 (mem_comparisons.mp h).1
  have hi : (I.card:ℝ) ≤ 20*b^4*n^3 :=
    q.invalid ht hz ((filter_subset ..).trans hr) (fun _ h => hh _ (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
  have hj : (J.card:ℝ) ≤ 20*b^4*n^3 := by
    rw [← card_image_of_injective _ opposite_injective]
    apply q.invalid ht hz
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact opposite_mem (hr (mem_filter.mp hz).1)
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact hh z (mem_filter.mp hz).1
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hz).2
  have hs' : R ⊆ A ∪ I ∪ J := by
    intro z h
    simp only [A,I,J,mem_union,mem_filter,h,true_and]
    unfold Pass
    tauto
  have he : (R.card:ℝ) ≤ (A.card:ℝ)+I.card+J.card := by
    exact_mod_cast (card_le_card hs').trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _))
  refine ⟨A,(filter_subset ..).trans (comparisons_mono hts _),(filter_subset ..).trans hr,
    fun _ h => (mem_filter.mp h).2,?_⟩
  have h₀ : (b:ℝ)^4*n^3 ≤ (b:ℝ)^5*n^3 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q.one (by decide)) (by positivity)
  have h₁ : 100*b^5*n^3 ≤ (R.card:ℝ) := q.lots hf hT hT'
  linarith only [hi,hj,he,h₀,h₁,mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) b) 5)
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3)]
end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def foot (t : Bool) (l : Link) := if t then l.1 else l.2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def home (i t : Bool) (g : Motion) (x : ℂ) := if t then x else send i g x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem foot_mark (i t : Bool) (g : Motion) (v : ℝ) (x : ℂ) :
    foot t (mark i v g x) = label v (home i t g x) := by cases t <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem home_dist (i t : Bool) (hg : ‖g.u‖ = 1) (x y : ℂ) :
    ‖home i t g x - home i t g y‖ = ‖x-y‖ := by
  cases t
  · simpa [dist_eq_norm,home] using send_dist i hg x y
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem foot_mem (t : Bool) {l : Link} (hl : l ∈ links i P v g) :
    foot t l ∈ labels P v := by
  cases t
  · exact (mem_product.mp (link_mem hl)).2
  exact (mem_product.mp (link_mem hl)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem footprint (hv : 0 < v) (hg : ‖g.u‖ = 1) (i t : Bool) (P : Finset ℂ)
    (a : Label) :
    (((links i P v g).filter fun l => foot t l = a).card:ℝ) ≤ 49 := by
  let T := (dom i P g).filter fun x => label v (home i t g x) = a
  let S := (links i P v g).filter fun l => foot t l = a
  have hin : Set.InjOn (foot (!t)) S := by
    intro p hp q hq he
    have hh := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    cases t
    · exact Prod.ext he hh
    exact Prod.ext hh he
  have hsu : S.image (foot (!t)) ⊆ T.image (fun x => label v (home i (!t) g x)) := by
    intro a ha
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
    obtain ⟨hl,hf⟩ := mem_filter.mp hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    rw [foot_mark] at hf ⊢
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hf⟩)
  rw [← card_image_iff.mpr hin]
  apply (Nat.cast_le.mpr (card_le_card hsu)).trans
  apply (cells_few (T:=T) (m:=2) (home i (!t) g) hv ?_).trans (by norm_num)
  intro x hx y hy
  have hh := label_diam hv ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  rw [home_dist i t hg] at hh
  rw [home_dist i (!t) hg]
  exact_mod_cast hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem foot_weight (hv : 0 < v) (hg : ‖g.u‖ = 1) (i t : Bool) (P : Finset ℂ)
    (w : Label → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∑ l ∈ links i P v g, w (foot t l) ≤ 49 * ∑ a ∈ labels P v, w a := by
  rw [← sum_fiberwise_of_maps_to (s:=links i P v g) (g:=foot t)
    (fun _ h => foot_mem t h),mul_sum]
  refine sum_le_sum fun a ha => ?_
  apply le_trans (b:=∑ _ ∈ (links i P v g).filter fun l => foot t l = a, w a)
  · exact le_of_eq (sum_congr rfl fun l hl => congrArg w (mem_filter.mp hl).2)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (footprint hv hg i t P a) (hw _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.label_count (ht : Traffic P n Z F) :
    ((labels P (Z^100)⁻¹).card:ℝ) ≤ Z^177 := by
  have hn := ht.npos
  have hz := ht.pos
  have hh := sum_le_sum ht.heavy
  rw [people_sum,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ (show 0 < n/Z^177 by positivity)
  exact hh.trans ((Nat.cast_le.mpr ht.card).trans_eq (by field_simp))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.link_count (ht : Traffic P n Z F) (hg : ‖g.u‖ = 1) (i : Bool) :
    ((links i P (Z^100)⁻¹ g).card:ℝ) ≤ 49*Z^177 := by
  have hh := foot_weight ht.tiny hg i true P (fun _ => 1) (fun _ => zero_le_one)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ht.label_count (by norm_num))

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def ratioOK (F a b : ℝ) := a ≤ F*b ∧ b ≤ F*a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ratioOK.common {a b c : ℝ} (hf : 0 ≤ F) (ha : ratioOK F a c)
    (hb : ratioOK F b c) : ratioOK (F^2) a b := by
  rw [sq]
  exact ⟨ha.1.trans ((mul_le_mul_of_nonneg_left hb.2 hf).trans_eq (mul_assoc ..).symm),
    hb.1.trans ((mul_le_mul_of_nonneg_left ha.2 hf).trans_eq (mul_assoc ..).symm)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem root_discount {a b : ℝ} (hf : 0 < F) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : ¬ratioOK (F^24) a b) : √(a*b) ≤ (a+b)/F^12 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_pow,le_div_iff₀ (by positivity),← pow_mul,show (12:ℕ)*2 = 24 by decide]
  unfold ratioOK at hh
  by_cases he : a ≤ F^24*b
  · have hh' : F^24*a < b := lt_of_not_ge (fun h => hh ⟨he,h⟩)
    nlinarith [mul_nonneg ha hb,mul_le_mul_of_nonneg_left hh'.le hb]
  have hn : F^24*b < a := lt_of_not_ge he
  nlinarith [mul_nonneg ha hb,mul_le_mul_of_nonneg_left hn.le ha]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.discount (ht : Traffic P n Z F) (hg : ‖g.u‖ = 1)
    {T : Finset Link} (he : T ⊆ links i P (Z^100)⁻¹ g)
    (hw : ∀ l ∈ T, ¬ratioOK (F^24) (people P (Z^100)⁻¹ l.1) (people P (Z^100)⁻¹ l.2)) :
    gross P (Z^100)⁻¹ T ≤ n/F^7 := by
  let v := (Z^100)⁻¹
  have hf := ht.Fpos
  have hh (t : Bool) : ∑ l ∈ T, people P v (foot t l) ≤ 49*n := by
    have ha := foot_weight ht.tiny hg i t P (people P v) (people_nn P v)
    rw [people_sum] at ha
    exact (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => people_nn ..)).trans
      (ha.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.card) (by norm_num)))
  apply (sum_le_sum fun l hl => root_discount hf (people_nn ..) (people_nn ..) (hw l hl)).trans
  rw [← sum_div,sum_add_distrib]
  apply (div_le_div_of_nonneg_right (add_le_add (hh true) (hh false)) (by positivity :
    0 ≤ F^12)).trans
  have hn := ht.npos
  field_simp
  have hw' : 100 ≤ F^5 := ht.wide.trans (le_self_pow₀ (by linarith [ht.wide]) (by decide))
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.thin (ht : Traffic P n Z F) (hg : ‖g.u‖ = 1)
    (hb : Big i P n Z F g)
    {T : Finset Link} (he : T ⊆ links i P (Z^100)⁻¹ g)
    (hw : gross P (Z^100)⁻¹ T ≤ n/F^7) :
    ∑ l ∈ T, attend i P (Z^100)⁻¹ g l ≤ 2*mass i P g/F^3 := by
  have hn := ht.npos
  have hz := ht.pos
  have hf := ht.Fpos
  have hk : Z^234 ≤ mass i P g := by
    apply le_trans _ hb.1.le
    rw [le_div_iff₀ (by positivity),← pow_add]
    exact ht.size
  have hk' := mass_nn i P g
  have ha : 2*(T.card:ℝ) ≤ mass i P g/F^3 := by
    rw [le_div_iff₀ (by positivity)]
    have hr := (Nat.cast_le.mpr (card_le_card he)).trans (ht.link_count hg i)
    have h₁ : 98 ≤ Z^54 := by linarith [ht.high (j:=54) (by decide)]
    calc
      _ ≤ 2*(49*Z^177)*Z^3 := by have := ht.large; gcongr
      _ = Z^180*98 := by ring
      _ ≤ Z^180*Z^54 := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact hk
  have hx : √(tax i P (Z^100)⁻¹ g*gross P (Z^100)⁻¹ T) ≤ mass i P g/F^3 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact (mul_le_mul hb.2 hw (gross_nn ..) (by positivity)).trans_eq (by field_simp)
  apply (attend_bound he).trans
  exact (add_le_add ha hx).trans_eq (by ring)

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem spin_sum (i : Bool) (ha : A ⊆ All P) :
    ∑ g ∈ A.image (move i), mass i P g ^2 ≤ 2*((All P).card:ℝ) := by
  let H := (All P).image (move i)
  have hG : A.image (move i) ⊆ H := image_mono _ ha
  apply (sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => sq_nonneg _)).trans
  rw [card_eq_sum_card_fiberwise (s:=All P) (t:=H) (f:=move i)
    (fun _ h => mem_image_of_mem _ h),Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro g hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact fiber_sq P i (unit_move i hz) (freq_two i hz)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem marked_spin {d : ℝ} (ha : A ⊆ All P) (i : Bool) (hd : 0 ≤ d)
    (h : ∀ g ∈ A.image (move i),
      ((fiber i A g).card:ℝ) ≤ d*mass i P g ^2) :
    (A.card:ℝ) ≤ d*(2*((All P).card:ℝ)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (spin_sum i ha) hd)
  rw [card_eq_sum_card_fiberwise (s:=A) (t:=A.image (move i)) (f:=move i)
    (fun _ h => mem_image_of_mem _ h),Nat.cast_sum,mul_sum]
  exact sum_le_sum h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem marked_foot {d : ℝ} (ha : A ⊆ All P) (i t : Bool) (hd : 0 ≤ d)
    (h : ∀ g ∈ A.image (move i),
      (((fiber i A g).image (Spin.End t)).card:ℝ) ≤ d*mass i P g) :
    (A.card:ℝ) ≤ d*(2*((All P).card:ℝ)) := by
  apply marked_spin ha i hd
  intro g hg
  let S := fiber i A g
  let B := S.image (Spin.End t)
  have hB : S.image Prod.fst ⊆
      (if t then dom i P g ×ˢ B else B ×ˢ dom i P g) := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    have hh := mem_product.mp (fiber_first ha i g (mem_image_of_mem _ hz))
    cases t
    · exact mem_product.mpr ⟨mem_image_of_mem (Spin.End false) hz,hh.2⟩
    exact mem_product.mpr ⟨hh.1,mem_image_of_mem (Spin.End true) hz⟩
  have hc : S.card ≤ B.card * (dom i P g).card := by
    rw [← card_image_iff.mpr (source_inj ha i g)]
    apply le_trans (card_le_card hB)
    split <;> simp [card_product,mul_comm]
  rw [sq,← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h g hg) (mass_nn ..))
  unfold mass Spin.freq
  exact_mod_cast hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def skew (P : Finset ℂ) (v F : ℝ) (l : Link) :=
  ¬ ratioOK (F^24) (people P v l.1) (people P v l.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem skew_dom (ht : Traffic P n Z F) (hg : ‖g.u‖ = 1)
    (hb : Big i P n Z F g) :
    (((dom i P g).filter (fun x => skew P (Z^100)⁻¹ F (mark i (Z^100)⁻¹ g x))).card:ℝ) ≤
      2*mass i P g/F^3 := by
  let v := (Z^100)⁻¹
  let T := (links i P v g).filter (skew P v F)
  have he : T ⊆ links i P v g := filter_subset ..
  let D := (dom i P g).filter fun x => skew P v F (mark i v g x)
  have hf : ∀ x ∈ D, mark i v g x ∈ T := fun x hx =>
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  apply le_trans _ (ht.thin hg hb he (ht.discount hg he (fun _ hl => (mem_filter.mp hl).2)))
  rw [card_eq_sum_card_fiberwise hf,Nat.cast_sum]
  exact sum_le_sum fun _ _ =>
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (show D ⊆ dom i P g from filter_subset ..)))

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem both_ways {α : Type*} {D : Finset α} (p : Bool → α → Prop)
    (h : ∀ x ∈ D, ∃ t, p t x)
    (ht : ∀ t B, B ⊆ D → (∀ x ∈ B, p t x) → (B.card:ℝ) ≤ M) :
    (D.card:ℝ) ≤ 2*M := by
  rw [two_mul,← card_filter_add_card_filter_not (s:=D) (p true),Nat.cast_add]
  apply add_le_add (ht true _ (filter_subset ..) (fun _ hx => (mem_filter.mp hx).2))
  apply ht false _ (filter_subset ..)
  intro x hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  obtain ⟨t,ht⟩ := h _ hx
  cases t
  · exact ht
  exact (hn ht).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def order (t : Bool) (z : Comparison) := if t then opposite z else z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem order_inj (t : Bool) : Function.Injective (order t) := by
  cases t
  · exact fun _ _ e => e
  exact opposite_injective

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem order_mem (t : Bool) (ha : z ∈ All P) : order t z ∈ All P := by
  cases t
  · exact ha
  exact opposite_mem ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Pass.order_ok (h : Pass P n Z F z) (t : Bool) :
    Valid P n Z F (order t z) := by
  cases t
  · exact h.1
  exact h.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem end_inside (i t : Bool) (ha : z ∈ All P) :
    Spin.End t z ∈ dom i P (move i z) := by
  cases t
  · exact fst_mem i ha
  exact snd_mem i ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem end_order (i t : Bool) (ha : z ∈ All P) :
    send i (move i (order t z)) (Spin.End t (order t z)) = z.2.1 := by
  cases t
  · exact send_fst i z
  exact send_snd i (opposite_mem ha)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def bias (P : Finset ℂ) (v F : ℝ) (t : Bool) (z : Comparison) :=
  skew P v F (label v (Spin.End t z),label v z.2.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem skew_cost (ht : Traffic P n Z F)
    (ha : A ⊆ All P) (hs : ∀ z ∈ A, Pass P n Z F z)
    (t : Bool) (hw : ∀ z ∈ A, bias P (Z^100)⁻¹ F t z) :
    (A.card:ℝ) ≤ 2*(2/F^3*(2*((All P).card:ℝ))) := by
  apply both_ways (fun i z => Big i P n Z F (move i (order t z)))
    (fun z hz => (hs z hz).order_ok t)
  intro i B hB hb
  have h' : B.image (order t) ⊆ All P := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact order_mem _ (ha (hB hy))
  have hf := ht.Fpos
  rw [← card_image_of_injective _ (order_inj t)]
  apply marked_foot h' i t (by positivity)
  intro g hg
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  rw [div_mul_eq_mul_div]
  apply le_trans _ (skew_dom ht (unit_move _ (h' (mem_image_of_mem _ hz))) (hb z hz))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
  obtain ⟨hr,he⟩ := mem_fiber.mp hr
  obtain ⟨w,hW,rfl⟩ := mem_image.mp hr
  rw [← he]
  refine mem_filter.mpr ⟨end_inside _ _ (order_mem _ (ha (hB hW))),?_⟩
  rw [mark,end_order i t (ha (hB hW))]
  have h₀ := hw _ (hB hW)
  cases t <;> exact h₀

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Quota.energy (q : Quota n b F) (hn : P.card ≤ n) :
    ((All P).card:ℝ) ≤ 16*b*n^3*L n := by
  obtain ⟨C,hC,hc,hc',_⟩ := q.sparse
  have hp : 0 ≤ C := by linarith
  apply (hc.energy_le hp P).trans
  have hl := large_log hn
  have := log_scale_nonneg P.card
  gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def similar (P : Finset ℂ) (v F : ℝ) (x y : ℂ) :=
  ratioOK (F^48) (people P v (label v x)) (people P v (label v y))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def misses (P : Finset ℂ) (v F : ℝ) :=
  (P ×ˢ P).filter fun p => ¬similar P v F p.1 p.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.uneven (ht : Traffic P n Z F) (hf : Few P n b)
    (q : Quota n b F) (hz : F^400 ≤ Z) :
    ((misses P (Z^100)⁻¹ F).card:ℝ) < (n:ℝ)^2/b := by
  by_contra! he
  obtain ⟨A,ha,ha',hs,hm⟩ := q.both ht hz hf (filter_subset ..) he
  have hd (z) (h : z ∈ A) : ∃ t, bias P (Z^100)⁻¹ F t z := by
    by_contra! h'
    have h₀ := (mem_filter.mp (mem_comparisons.mp (ha h)).1).2
    apply h₀
    rw [similar,show F^48 = (F^24)^2 by ring]
    exact ratioOK.common (by positivity) (of_not_not (h' false)) (of_not_not (h' true))
  have hc := both_ways _ hd (fun t B hB hu =>
    skew_cost ht (hB.trans ha') (fun _ h => hs _ (hB h)) t hu)
  have hb := q.pos
  have hn := q.npos
  have hF := q.posF
  have hL := ht.logs
  have h₁ : (b:ℝ)*L n ≤ F^3 := by
    apply le_trans (b:= F^2)
    · rw [sq]; exact mul_le_mul q.ratio hL (log_scale_nonneg _) hF.le
    exact pow_le_pow_right₀ q.oneF (by decide)
  have h₂ : (A.card:ℝ) ≤ 256*n^3 := by
    apply hc.trans
    calc
      _ ≤ 2*(2*(2/F^3*(2*(16*b*n^3*L n)))) := by have := q.energy ht.card; gcongr
      _ ≤ _ := by field_simp; linarith
  have h₃ : 1000 ≤ (b:ℝ)^5 := q.big.trans (le_self_pow₀ q.one (by decide))
  linarith [mul_le_mul_of_nonneg_right h₃ (pow_nonneg hn.le 3),pow_pos hn 3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem near_weight {α : Type*} (D : Finset α) (p : α → α → Prop) (w : ℝ)
    (hD : D.Nonempty) (h : (((D ×ˢ D).filter fun x => ¬p x.1 x.2).card:ℝ) ≤ D.card*w) :
    ∃ x ∈ D, ((D.filter fun y => ¬p x y).card:ℝ) ≤ w := by
  by_contra! he
  have hh := sum_lt_sum_of_nonempty hD he
  rw [sum_const,nsmul_eq_mul] at hh
  simp only [card_filter,Nat.cast_sum,sum_product] at h hh
  exact h.not_gt hh

end Erdos89.Spatial

end
end


/- PairedCells -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

structure Whole (v : ℝ) (E P : Finset ℂ) : Prop where
  sub : E ⊆ P
  closed : ∀ x ∈ E, ∀ y ∈ P, label v x = label v y → y ∈ E

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Whole.pieces (he : Whole v E P) (hl : l ∈ labels E v) :
    piece E v l = piece P v l := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  refine Subset.antisymm (filter_subset_filter _ he.sub) fun y hy => ?_
  obtain ⟨hy,he'⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨he.closed _ hx _ hy he'.symm,he'⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Whole.exact (he : Whole v E P) (hl : l ∈ labels E v) :
    people E v l = people P v l := by rw [people,people,he.pieces hl]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Whole.choose (P : Finset ℂ) (v : ℝ) (p : Label → Prop) :
    Whole v (P.filter fun x => p (label v x)) P :=
  ⟨filter_subset ..,fun _ hx _ hy h => mem_filter.mpr ⟨hy,h ▸ (mem_filter.mp hx).2⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.whole (ht : Traffic P n Z F) (he : Whole (Z^100)⁻¹ E P) :
    Traffic E n Z F where
  toScaleOK := ht.toScaleOK
  unit := fun _ h => ht.unit _ (he.sub h)
  card := (card_le_card he.sub).trans ht.card
  spread := ht.spread.mono he.sub
  heavy a ha := by
    rw [he.exact ha]
    exact ht.heavy _ (image_mono _ he.sub ha)

structure Cluster (P : Finset ℂ) (n : ℕ) (Z F m : ℝ) : Prop extends Traffic P n Z F where
  min : 1 ≤ m
  max : m ≤ Z^177
  bounds : ∀ a ∈ labels P (Z^100)⁻¹,
    n/(m*F^48) ≤ people P (Z^100)⁻¹ a ∧ people P (Z^100)⁻¹ a ≤ n*F^48/m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.subset (ht : Cluster P n Z F m) (he : Whole (Z^100)⁻¹ E P) :
    Cluster E n Z F m where
  toTraffic := ht.whole he
  min := ht.min
  max := ht.max
  bounds a ha := by
    rw [he.exact ha]
    exact ht.bounds _ (image_mono _ he.sub ha)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.label_cap (ht : Cluster P n Z F m) :
    ((labels P (Z^100)⁻¹).card:ℝ) ≤ m*F^48 := by
  have hh := sum_le_sum (fun a ha => (ht.bounds a ha).1)
  rw [sum_const,nsmul_eq_mul,people_sum] at hh
  have hm := one_pos.trans_le ht.min
  have hn := ht.npos
  have hf := ht.Fpos
  apply le_of_mul_le_mul_right _ (show 0 < n/(m*F^48) by positivity)
  exact hh.trans ((Nat.cast_le.mpr ht.card).trans_eq (by field_simp))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Dense (P : Finset ℂ) (n b : ℕ) (d : ℝ) :=
  d*(n:ℝ)^2 ≤ b*(P.card:ℝ)^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.get_cluster (ht : Traffic P n Z F) (hf : Few P n b)
    (q : Quota n b F) (hz : F^400 ≤ Z) (hs : Dense P n b 256) :
    ∃ (m : ℝ) (E : Finset ℂ), E ⊆ P ∧ Cluster E n Z F m ∧ Dense E n b 64 := by
  let v := (Z^100)⁻¹
  have hn := q.npos
  have hb := q.pos
  have hF := q.posF
  have hZ := ht.pos
  have h₀ := ht.uneven hf q hz
  have hP : P.Nonempty := by
    by_contra! h
    rw [Dense,h,card_empty,Nat.cast_zero] at hs
    nlinarith
  unfold Dense at hs
  have hh : ((misses P v F).card:ℝ) ≤ P.card*((P.card:ℝ)/2) := by
    apply h₀.le.trans
    rw [div_le_iff₀ hb]
    linarith [sq_nonneg (n:ℝ)]
  obtain ⟨x,hx,hd⟩ := near_weight P (similar P v F) (P.card/2) hP hh
  let a := label v x
  let k := people P v a
  let p (c : Label) := ratioOK (F^48) k (people P v c)
  let B := P.filter fun x => p (label v x)
  have hw : Whole v B P := Whole.choose P v p
  have ha : a ∈ labels P v := mem_image_of_mem _ hx
  have hk : 0 < k := people_pos ha
  refine ⟨n/k,B,hw.sub,⟨ht.whole hw,?_,?_,?_⟩,?_⟩
  · exact (one_le_div hk).mpr (Nat.cast_le.mpr ((card_filter_le ..).trans ht.card))
  · rw [div_le_iff₀ hk,mul_comm]
    exact (div_le_iff₀ (show 0 < Z^177 by positivity)).mp (ht.heavy a ha)
  · intro c hc
    rw [hw.exact hc]
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    have h' : ratioOK (F^48) k (people P v (label v y)) := (mem_filter.mp hy).2
    constructor
    · apply le_trans (b:= k/F^48) (le_of_eq (by field_simp))
      rw [div_le_iff₀ (by positivity),mul_comm]; exact h'.1
    exact h'.2.trans_eq (by field_simp)
  · have h₁ : (P.card:ℝ) ≤ 2*B.card := by
      have he := card_filter_add_card_filter_not (s:=P) (fun y => similar P v F x y)
      have he' : (B.card:ℝ) + ((P.filter fun y => ¬similar P v F x y).card:ℝ) = P.card :=
        by exact_mod_cast he
      linarith
    unfold Dense
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2) hb.le]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def hot (i : Bool) (P : Finset ℂ) (v F m : ℝ) (g : Motion) :=
  (links i P v g).filter (fun l => mass i P g*F^60/m < attend i P v g l)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def ordinary (i : Bool) (P : Finset ℂ) (v F m : ℝ) (g : Motion) :=
  (dom i P g).filter fun x => mark i v g x ∉ hot i P v F m g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.gross_upper (ht : Cluster P n Z F m) {T : Finset Link}
    (he : T ⊆ links i P (Z^100)⁻¹ g) :
    gross P (Z^100)⁻¹ T ≤ T.card*(n*F^48/m) := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  have h := mem_product.mp (link_mem (he hp))
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  apply Real.sqrt_le_iff.mpr
  rw [sq]
  exact ⟨by positivity,mul_le_mul (ht.bounds _ h.1).2 (ht.bounds _ h.2).2
    (people_nn ..) (by positivity)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.hot_cost (ht : Cluster P n Z F m) (hg : ‖g.u‖ = 1) (hb : Big i P n Z F g) :
    (((dom i P g) \ ordinary i P (Z^100)⁻¹ F m g).card:ℝ) ≤ 2*mass i P g/F^3 := by
  let v := (Z^100)⁻¹
  let T := hot i P v F m g
  have he : T ⊆ links i P v g := filter_subset ..
  have hm := one_pos.trans_le ht.min
  have hf := ht.Fpos
  have hz := ht.pos
  have hn := ht.npos
  have hk : 0 < mass i P g := lt_trans (by positivity) hb.1
  have hc : (T.card:ℝ) ≤ m/F^60 := by
    have hh := sum_le_sum (s:=T) (fun p hp => (mem_filter.mp hp).2.le)
    rw [sum_const,nsmul_eq_mul] at hh
    have ha := hh.trans ((sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => attend_nn ..)).trans_eq
      (attend_sum i P v g))
    apply le_of_mul_le_mul_right _ (show 0 < mass i P g*F^60/m by positivity)
    exact ha.trans_eq (by field_simp)
  have hh : gross P v T ≤ n/F^7 := by
    apply (ht.gross_upper he).trans
    apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    have h₁ : 1 ≤ F^5 := one_le_pow₀ (by linarith [ht.wide])
    field_simp
    exact h₁
  apply le_trans _ (ht.thin hg hb he hh)
  let D := (dom i P g) \ ordinary i P v F m g
  have hd : ∀ x ∈ D, mark i v g x ∈ T := fun x hx => by
    obtain ⟨hx,h'⟩ := mem_sdiff.mp hx
    exact of_not_not (fun h => h' (mem_filter.mpr ⟨hx,h⟩))
  rw [card_eq_sum_card_fiberwise hd,Nat.cast_sum]
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ (show D ⊆ dom i P g from sdiff_subset)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.ordinary_size (ht : Cluster P n Z F m) (hg : ‖g.u‖ = 1)
    (hb : Big i P n Z F g) :
    mass i P g/2 ≤ ((ordinary i P (Z^100)⁻¹ F m g).card:ℝ) := by
  let U := ordinary i P (Z^100)⁻¹ F m g
  have he : ((dom i P g).card:ℝ) ≤ (((dom i P g)\U).card:ℝ)+U.card :=
    by exact_mod_cast (card_le_card_sdiff_add_card (s:=dom i P g) (t:=U))
  have hf := ht.Fpos
  have hs : 2*mass i P g/F^3 ≤ mass i P g/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hp : 4 ≤ F^3 := (by linarith [ht.wide] : 4 ≤ F).trans
      (le_self_pow₀ (by linarith [ht.wide]) (by decide))
    linarith [mul_le_mul_of_nonneg_left hp (mass_nn i P g)]
  change mass i P g ≤ _ at he
  change _ ≤ (U.card:ℝ)
  have hh : (((dom i P g)\U).card:ℝ) ≤ mass i P g/2 := (ht.hot_cost hg hb).trans hs
  linarith

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.ordinary_bound (ht : Cluster P n Z F m) (hg : ‖g.u‖ = 1)
    (i : Bool) (a : Label) :
    (((ordinary i P (Z^100)⁻¹ F m g).filter fun x => label (Z^100)⁻¹ x = a).card:ℝ)
      ≤ mass i P g*F^61/m := by
  let v := (Z^100)⁻¹
  let D := (ordinary i P v F m g).filter fun x => label v x = a
  let T := D.image (mark i v g)
  have hs : D ⊆ dom i P g := (filter_subset ..).trans (filter_subset ..)
  have he : T ⊆ links i P v g := image_mono _ hs
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  have hn := mass_nn i P g
  have hc : (T.card:ℝ) ≤ 49 := by
    apply le_trans _ (footprint ht.tiny hg i true P a)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    refine mem_filter.mpr ⟨he hp,?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hx).2
  have hh : ∀ x ∈ D, mark i v g x ∈ T := fun x hx => mem_image_of_mem _ hx
  rw [card_eq_sum_card_fiberwise hh,Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (mass i P g*F^60/m) ?_).trans ?_
  · intro p hp
    apply (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans
    have h₀ := he hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact le_of_not_gt fun h =>
      (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mpr ⟨h₀,h⟩)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hc.trans (by linarith [ht.wide] : (49:ℝ) ≤ F))
    (by positivity)).trans_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.sites (ht : Cluster P n Z F m) (hg : ‖g.u‖ = 1) (hb : Big i P n Z F g) :
    m/F^62 ≤ ((labels (dom i P g) (Z^100)⁻¹).card:ℝ) := by
  let v := (Z^100)⁻¹
  let U := ordinary i P v F m g
  let k := mass i P g
  have hf := ht.Fpos
  have hn := ht.npos
  have hz := ht.pos
  have hk : 0 < k := lt_trans (by positivity) hb.1
  have hm := one_pos.trans_le ht.min
  have he : (U.card:ℝ) ≤ (labels (dom i P g) v).card*(k*F^61/m) := by
    rw [← people_sum U v]
    refine (sum_le_card_nsmul _ _ (k*F^61/m) (fun a _ => ht.ordinary_bound hg i a)).trans ?_
    rw [nsmul_eq_mul]
    have hs : labels U v ⊆ labels (dom i P g) v := image_mono _ (filter_subset ..)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < k*F^61/m by positivity)
  apply le_trans _ ((ht.ordinary_size hg hb).trans he)
  change _ ≤ k/2
  field_simp
  linarith [ht.wide]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem some_way {α : Type*} {D : Finset α} (p : Bool → α → Prop)
    (h : ∀ x ∈ D, ∃ t, p t x) :
    ∃ (t : Bool) (B : Finset α), B ⊆ D ∧ (∀ x ∈ B, p t x) ∧ (D.card:ℝ) ≤ 2*B.card := by
  let S (t : Bool) := D.filter (p t)
  have hs : D ⊆ S true ∪ S false := by
    intro x hx
    obtain ⟨t,h⟩ := h x hx
    cases t
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
  have ht := (card_le_card hs).trans (card_union_le ..)
  obtain ⟨t,ht⟩ : ∃ t, D.card ≤ 2*(S t).card := by
    by_cases h : (S true).card ≤ (S false).card
    · exact ⟨false,by omega⟩
    exact ⟨true,by omega⟩
  exact ⟨t,S t,filter_subset ..,fun _ h => (mem_filter.mp h).2,by exact_mod_cast ht⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem select_motion (q : Quota n b F) (ht : Traffic P n Z F) (ha : A ⊆ All P)
    (hv : ∀ z ∈ A, Pass P n Z F z) (hA : 50*b^5*n^3 ≤ (A.card:ℝ)) :
    ∃ (i j : Bool) (g : Motion) (D : Finset Comparison), D ⊆ A ∧
      (∀ z ∈ D, move i z = g ∧ Big j P n Z F (move j (opposite z))) ∧
      ‖g.u‖ = 1 ∧ Big i P n Z F g ∧ mass i P g ^2 / F^2 ≤ D.card := by
  obtain ⟨i,B,hB,h₁,h₁'⟩ := some_way (fun i z => Big i P n Z F (move i z))
    (fun z hz => (hv z hz).1)
  obtain ⟨j,T,hT,h₂,h₂'⟩ := some_way (fun j z => Big j P n Z F (move j (opposite z)))
    (fun z hz => (hv z (hB hz)).2)
  have hf := q.posF
  have hh : ∃ g ∈ T.image (move i), mass i P g ^2 / F^2 ≤ (fiber i T g).card := by
    by_contra! he
    have hc := marked_spin ((hT.trans hB).trans ha) i (by positivity : 0 ≤ 1/F^2)
      (fun g hg => (he g hg).le.trans_eq (by ring))
    have h₀ : (T.card:ℝ) ≤ 32*n^3 := by
      apply hc.trans
      apply le_trans (b:=1/F^2*(2*(16*F*n^3*F)))
      · have hh := q.energy ht.card
        have hl := ht.logs
        have hr := q.ratio
        have := log_scale_nonneg n
        gcongr
        exact hh.trans (by gcongr)
      exact le_of_eq (by field_simp; ring)
    have hl : 1000 ≤ (b:ℝ)^5 := q.big.trans (le_self_pow₀ q.one (by decide))
    linarith only [hA,h₁',h₂',h₀,mul_le_mul_of_nonneg_right hl (pow_nonneg q.npos.le 3),
      pow_pos q.npos 3]
  obtain ⟨g,hg,hg'⟩ := hh
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact ⟨i,j,_,fiber i T (move i z),fun _ h => hB (hT (mem_fiber.mp h).1),
    fun _ h => ⟨(mem_fiber.mp h).2,h₂ _ (mem_fiber.mp h).1⟩,
    unit_move _ (ha (hB (hT hz))),h₁ _ (hT hz),hg'⟩

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev bothLabels (v : ℝ) (p : Segment) : Link := (label v p.1,label v p.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.pair_count (ht : Cluster P n Z F m) (hg : ‖g.u‖ = 1)
    (hb : Big i P n Z F g) (hs : S ⊆ dom i P g ×ˢ dom i P g)
    (hS : mass i P g ^2 / F^2 ≤ S.card) :
    m^2/F^125 ≤ ((S.image (bothLabels (Z^100)⁻¹)).card:ℝ) := by
  let v := (Z^100)⁻¹
  let D := dom i P g
  let k := mass i P g
  let U := ordinary i P v F m g
  let R := S ∩ (U ×ˢ U)
  have hz := ht.pos
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  have hn := ht.npos
  have hk : 0 < k := lt_trans (by positivity) hb.1
  have hd : S ⊆ R ∪ ((D \ U) ×ˢ D) ∪ (D ×ˢ (D \ U)) := by
    intro p hp
    have hh : p.1 ∈ D ∧ p.2 ∈ D := mem_product.mp (hs hp)
    simp only [R,mem_union,mem_inter,mem_product,mem_sdiff,hp,hh,true_and]
    tauto
  have hR : k^2/F^3 ≤ R.card := by
    have hc : (S.card:ℝ) ≤ (R.card:ℝ)+((D\U).card:ℝ)*k+k*((D\U).card:ℝ) := by
      have he := (card_le_card hd).trans ((card_union_le ..).trans
        (Nat.add_le_add_right (card_union_le ..) _))
      rw [card_product,card_product] at he
      change _ ≤ _ + _ * (D.card:ℝ) + (D.card:ℝ) * _
      exact_mod_cast he
    have hh : ((D\U).card:ℝ) ≤ 2*k/F^3 := ht.hot_cost hg hb
    change k^2/F^2 ≤ _ at hS
    have h₁ : 5*(k^2/F^3) ≤ k^2/F^2 := by field_simp; linarith [ht.wide]
    have h₂ : ((D\U).card:ℝ)*k ≤ 2*(k^2/F^3) :=
      (mul_le_mul_of_nonneg_right hh hk.le).trans_eq (by ring)
    linarith
  have hc : (R.card:ℝ) ≤ (S.image (bothLabels v)).card*(k*F^61/m)^2 := by
    have hi := image_mono (bothLabels v) (show R ⊆ S from inter_subset_left)
    refine occupancy (Nat.cast_le.mpr (card_le_card hi)) (sq_nonneg _) fun p hp => ?_
    have hh : R.filter (fun y => bothLabels v y = bothLabels v p) ⊆
        (U.filter (fun x => label v x = label v p.1)) ×ˢ
        (U.filter (fun y => label v y = label v p.2)) := by
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_inter.mp hy).2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,congrArg Prod.fst he⟩,
        mem_filter.mpr ⟨hb,congrArg Prod.snd he⟩⟩
    apply (Nat.cast_le.mpr (card_le_card hh)).trans
    rw [card_product,Nat.cast_mul,sq]
    exact mul_le_mul (ht.ordinary_bound hg i _) (ht.ordinary_bound hg i _) (by positivity)
      (by have := mass_nn i P g; positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (k*F^61/m)^2 by positivity)
  exact le_trans (le_of_eq (by field_simp)) (hR.trans hc)

structure Sample (P : Finset ℂ) (n : ℕ) (Z F m : ℝ) (i j : Bool) (g : Motion)
    (A : Finset Comparison) : Prop where
  good : A ⊆ All P
  fixed : ∀ z ∈ A, move i z = g
  other : ∀ z ∈ A, Big j P n Z F (move j (opposite z))
  unit : ‖g.u‖ = 1
  many : m^2/F^125 ≤ A.card
  inj : Set.InjOn (fun z : Comparison => bothLabels (Z^100)⁻¹ z.1) A

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.sample (ht : Cluster P n Z F m) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Few P n b) (hs : S ⊆ P ×ˢ P) (hS : (n:ℝ)^2/b ≤ S.card) :
    ∃ i j g A, Sample P n Z F m i j g A ∧ ∀ z ∈ A, z.1 ∈ S := by
  obtain ⟨T,hT,h₁,h₂,ht'⟩ := q.both ht.toTraffic hz hf hs hS
  obtain ⟨i,j,g,D,hD,hd,hg,hb,hm⟩ := select_motion q ht.toTraffic h₁ h₂ ht'
  have he : fiber i D g = D := filter_eq_self.mpr (fun z hz => (hd z hz).1)
  have hs' := fiber_first (hD.trans h₁) i g
  have hi := source_inj (hD.trans h₁) i g
  rw [he] at hi hs'
  have hh := ht.pair_count hg hb hs' ((card_image_iff.mpr hi).symm ▸ hm)
  rw [image_image] at hh
  obtain ⟨A,ha,hj,hA⟩ := exists_subset_injOn_image_eq_of_surjOn
    (f:=bothLabels (Z^100)⁻¹ ∘ Prod.fst) (D : Set Comparison)
    (D.image (bothLabels (Z^100)⁻¹ ∘ Prod.fst)) (fun _ h => by simpa using h)
  rw [← hA,card_image_iff.mpr hj] at hh
  exact ⟨i,j,g,A,⟨fun _ h => h₁ (hD (ha h)),fun _ h => (hd _ (ha h)).1,
    fun _ h => (hd _ (ha h)).2,hg,hh,hj⟩,
    fun _ h => (mem_comparisons.mp (hT (hD (ha h)))).1⟩

end Erdos89.Spatial

end
end
