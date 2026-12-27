import Mathlib
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.Separation
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

namespace Quartic5.Tri
open Finset Filter
open scoped Classical BigOperators Topology
noncomputable section

/-! Integer slices of a triangle. Each point has three nonnegative coordinates
with fixed sum. The second sample can favor a corner of the triangle. -/

abbrev Pt := Fin 3 → ℕ

def nodes (m : ℕ) : Finset Pt :=
  (Fintype.piFinset fun _ : Fin 3 => range (m+1)).filter fun p => p 0+p 1+p 2 = m

def row (m : ℕ) (i : Fin 3) (s : ℕ) : Finset Pt :=
  (nodes m).filter fun p => p i = s

def corner (m : ℕ) (i j : Fin 3) (s : ℕ) : Finset Pt :=
  (row m i s).filter fun p => m - 2*s ≤ p j

def join (m : ℕ) (i j : Fin 3) (s b : ℕ) : Pt :=
  fun k => if k = i then s else if k = j then b else m-s-b

variable {m s b : ℕ} {i j : Fin 3} {p : Pt}

theorem coord_le (hp : p 0 + p 1 + p 2 = m) (i : Fin 3) : p i ≤ m := by
  fin_cases i <;> simp <;> omega

theorem mem_nodes : p ∈ nodes m ↔ p 0+p 1+p 2 = m := by
  simp only [nodes,mem_filter,Fintype.mem_piFinset,mem_range]
  exact ⟨And.right,fun h => ⟨fun i => Nat.lt_succ_of_le (coord_le h i),h⟩⟩

theorem mem_row : p ∈ row m i s ↔ p ∈ nodes m ∧ p i = s := mem_filter

theorem mem_corner : p ∈ corner m i j s ↔ p ∈ row m i s ∧ m-2*s ≤ p j := mem_filter

theorem coord_add_le (hp : p ∈ nodes m) (h : i ≠ j) : p i + p j ≤ m := by
  rw [mem_nodes] at hp
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

theorem join_left (m : ℕ) (i j : Fin 3) (s b : ℕ) : join m i j s b i = s := by
  simp [join]

theorem join_right (m : ℕ) (h : i ≠ j) (s b : ℕ) : join m i j s b j = b := by
  simp [join,h.symm]

theorem join_mem (h : i ≠ j) (hs : s+b ≤ m) : join m i j s b ∈ row m i s := by
  rw [mem_row,mem_nodes,join_left]
  refine ⟨?_,rfl⟩
  fin_cases i <;> fin_cases j <;> simp [join] at h ⊢ <;> omega

theorem join_coord (hp : p ∈ nodes m) (h : i ≠ j) :
    join m i j (p i) (p j) = p := by
  rw [mem_nodes] at hp
  funext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [join] at h ⊢ <;> omega

theorem row_image (h : i ≠ j) (hs : s ≤ m) :
    row m i s = (range (m-s+1)).image (join m i j s) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hm,rfl⟩ := mem_row.mp hp
    exact mem_image.mpr ⟨p j,mem_range.mpr (by have := coord_add_le hm h; omega),
      join_coord hm h⟩
  · intro hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
    rw [mem_range] at hb
    exact join_mem h (by omega)

theorem row_card (i : Fin 3) (hs : s ≤ m) : (row m i s).card = m-s+1 := by
  obtain ⟨j,hj⟩ := exists_ne i
  rw [row_image hj.symm hs,card_image_of_injective _ (show Function.Injective
      (join m i j s) from fun a b e => by
        simpa only [join_right _ hj.symm] using congrFun e j),card_range]

theorem row_nonempty (i : Fin 3) (hs : s ≤ m) : (row m i s).Nonempty :=
  card_pos.mp (by rw [row_card i hs]; omega)

theorem corner_card (h : i ≠ j) (hs : 2*s ≤ m) : (corner m i j s).card = s+1 := by
  have he : corner m i j s = (Icc (m-2*s) (m-s)).image (join m i j s) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hb⟩ := mem_corner.mp hp
      obtain ⟨hm,rfl⟩ := mem_row.mp hp
      exact mem_image.mpr ⟨p j,mem_Icc.mpr ⟨hb,by have := coord_add_le hm h; omega⟩,
        join_coord hm h⟩
    · intro hp
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
      rw [mem_Icc] at hb
      exact mem_corner.mpr ⟨join_mem h (by omega),by rw [join_right _ h]; exact hb.1⟩
  rw [he,card_image_of_injective _ (show Function.Injective (join m i j s) from
    fun a b e => by simpa only [join_right _ h] using congrFun e j),Nat.card_Icc]
  omega

theorem sum_rows {M : Type*} [AddCommMonoid M] (m : ℕ) (i : Fin 3) (g : Pt → M) :
    (∑ s ∈ range (m+1), ∑ p ∈ row m i s, g p) = ∑ p ∈ nodes m, g p :=
  sum_fiberwise_of_maps_to (s := nodes m) (t := range (m+1)) (g := fun p : Pt => p i) (fun _ hp =>
    mem_range.mpr (Nat.lt_succ_of_le (coord_le (mem_nodes.mp hp) i))) g

def width (m s : ℕ) : ℝ := ↑(m-s+1 : ℕ)

def lineMass (m : ℕ) (i : Fin 3) (p : Pt) := (width m (p i))⁻¹

def weight (m : ℕ) (p : Pt) := ((m:ℝ)+1)⁻¹ * ((∑ i : Fin 3, lineMass m i p) / 3)

def bias (m : ℕ) (i : Fin 3) (s : ℕ) (p : Pt) : ℝ :=
  if 2*s ≤ m then
    (∑ j ∈ univ.erase i, if m-2*s ≤ p j then ((s:ℝ)+1)⁻¹ else 0)/2
  else (width m s)⁻¹

def second (m : ℕ) (i : Fin 3) (s : ℕ) (p : Pt) : ℝ :=
  ((width m s)⁻¹ + bias m i s p)/2

def rise (a : ℝ) := a + (1/100000:ℝ)*a*(1-a)^2

theorem width_pos (m s : ℕ) : 0 < width m s :=
  Nat.cast_pos.mpr (Nat.succ_pos _)

theorem weight_pos (m : ℕ) (p : Pt) : 0 < weight m p := by
  apply mul_pos (by positivity)
  apply div_pos _ (by norm_num)
  exact sum_pos (fun i _ => inv_pos.mpr (width_pos m _)) univ_nonempty

end
end Quartic5.Tri

end

section

namespace Quartic5.Fejer
open Finset Filter
open Real (log exp exp_pos)
open scoped Classical BigOperators Topology
noncomputable section

open Quartic5.Rank

/-! The triangle of candidate sites, the two candidate draws on each slice,
and the finite primary pool selected from this array. -/

def gridFactor (t η : ℝ) : ℕ := 2 * (⌈1000 * step t / (η * depth t)⌉₊ + 1)

def gridRows (t η : ℝ) (T : ℕ) := ⌊(1 - 4*η) * logSize T / step t⌋₊

def gridTop (t η : ℝ) (T : ℕ) := gridFactor t η * gridRows t η T - 1

def gridRate (t η : ℝ) := step t / gridFactor t η

/-- Heights are logarithms weighted by local degree. -/
def gridLevel (t η : ℝ) (T : ℕ) (i : Fin 3) (k : ℕ) :=
  ((k:ℝ) - (4 - (mult i:ℝ)) * gridTop t η T / 4) * gridRate t η

def gridColumn (t η : ℝ) (T : ℕ) (a : ℕ) : ℤ :=
  ⌊((gridTop t η T:ℝ)/4 - a) / gridFactor t η⌋

def gridCross (t η : ℝ) (T : ℕ) (k : ℤ) (b : ℕ) : ℤ :=
  ⌊((2*(gridTop t η T:ℝ)/4 - b) * gridRate t η - k * logPlace t grow 2) / depth t⌋

def gridSite (t η : ℝ) (T : ℕ) (p : Tri.Pt × ZMod 2) : Expo :=
  let k := gridColumn t η T (p.1 0)
  let b := gridCross t η T k (p.1 2)
  expo (k - acrossCut t b) b p.2

def gridSupport (t η : ℝ) (T : ℕ) : Finset Expo :=
  ((Tri.nodes (gridTop t η T)) ×ˢ univ).image (gridSite t η T)

def gridMass (t η : ℝ) (T : ℕ) (u : Expo) : ℝ :=
  ∑ p ∈ ((Tri.nodes (gridTop t η T)) ×ˢ univ) with gridSite t η T p = u,
    Tri.weight (gridTop t η T) p.1 / 2

def drawRow (t η : ℝ) (T : ℕ) (i : Fin 3) (k : ℕ) : Finset (Tri.Pt × ZMod 2) :=
  (Tri.row (gridTop t η T) i (gridTop t η T-k)) ×ˢ univ

def draws (t η : ℝ) (T : ℕ) (i : Fin 3) (k : ℕ) : Finset (Expo × Expo) :=
  ((drawRow t η T i k) ×ˢ (drawRow t η T i k)).image
    (Prod.map (gridSite t η T) (gridSite t η T))

def drawMass (t η : ℝ) (T : ℕ) (i : Fin 3) (k : ℕ) (v : Expo × Expo) : ℝ :=
  let m := gridTop t η T
  ∑ p ∈ ((drawRow t η T i k) ×ˢ (drawRow t η T i k)) with
      Prod.map (gridSite t η T) (gridSite t η T) p = v,
    (Tri.width m (m-k))⁻¹ * Tri.second m i (m-k) p.2.1 / 4

def PrimaryCells (t : ℝ) (U : ℕ → Finset Expo) : Prop :=
  ∀ w : ℝ, 0 < w → ∃ b D : ℝ, 0 < b ∧ 0 < D ∧
    ∀ᶠ T : ℕ in atTop, ∃ I : Finset (Finset Expo),
      I.biUnion id = U T ∧ Set.PairwiseDisjoint (↑I : Set (Finset Expo)) id ∧
      (I.card:ℝ) ≤ D ∧ ∀ S ∈ I,
        (∀ u, flip * u ∈ S ↔ u ∈ S) ∧ b * (logSize T)^2 ≤ (S.card:ℝ) ∧
        ∀ x ∈ S, ∀ y ∈ S, ∀ i, |logPlace t x i - logPlace t y i| ≤ w * logSize T

def PrimarySignal {t : ℝ} (r : Root t) (η : ℝ) (U : ℕ → Finset Expo) : Prop :=
  ∀ D : Torus → ℝ, Continuous D → (∀ x, 0 ≤ D x) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℕ in atTop, ∀ ξ : Torus,
      (1-η) * (𝔼 u ∈ U T, D (r.frame.model.op u ξ)) ≤
        (∑ u ∈ gridSupport t η T, gridMass t η T u * D (r.frame.model.op u ξ)) + ε

structure PrimaryLaw (t η : ℝ) (U : ℕ → Finset Expo) : Prop where
  symm : ∀ T u, flip * u ∈ U T ↔ u ∈ U T
  pos : ∀ T, 2 ≤ T → 0 < (U T).card
  size : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, c * (logSize T)^2 ≤ ((U T).card:ℝ)
  small : ∀ᶠ T : ℕ in atTop, ∀ u ∈ U T, ∀ i, |place t u i| ≤ (T:ℝ) ^ (1-3*η)
  folner : ∀ x : Expo, Tendsto (fun T : ℕ => ((escape x (U T)).card : ℝ) / (U T).card)
      atTop (𝓝 0)
  cells : PrimaryCells t U
  signal : ∀ r : Root t, PrimarySignal r η U

def primary (t η : ℝ) : ℕ → Finset Expo :=
  if h : ∃ U, PrimaryLaw t η U then h.choose else pool t η

variable {t η : ℝ} {T : ℕ} {u : Expo}

theorem primary_law (h : ∃ U, PrimaryLaw t η U) : PrimaryLaw t η (primary t η) := by
  rw [primary, dite_eq_left h]
  exact h.choose_spec

theorem primary_flip : flip * u ∈ primary t η T ↔ u ∈ primary t η T := by
  by_cases h : ∃ U, PrimaryLaw t η U
  · exact (primary_law h).symm T u
  · rw [primary, dite_eq_right h]
    exact pool_flip

theorem Root.primary_pos (r : Root t) (hη : regular η) (hT : 2 ≤ T) :
    0 < (primary t η T).card := by
  by_cases h : ∃ U, PrimaryLaw t η U
  · exact (primary_law h).pos T hT
  · rw [primary, dite_eq_right h]
    exact r.pool_pos hη hT

theorem Root.primary_small (r : Root t) (hη : regular η) :
    ∀ᶠ T : ℕ in atTop, ∀ u ∈ primary t η T, ∀ i, |place t u i| ≤ (T:ℝ) ^ (1-3*η) := by
  by_cases h : ∃ U, PrimaryLaw t η U
  · exact (primary_law h).small
  · rw [primary, dite_eq_right h]
    exact r.pool_small hη

theorem Root.primary_folner (r : Root t) (hη : regular η) (x : Expo) :
    Tendsto (fun T : ℕ => ((escape x (primary t η T)).card : ℝ) / (primary t η T).card)
      atTop (𝓝 0) := by
  by_cases h : ∃ U, PrimaryLaw t η U
  · exact (primary_law h).folner x
  · rw [primary, dite_eq_right h]
    exact r.pool_folner hη x

theorem Root.primary_log_lower (r : Root t) (hη : regular η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, c * (logSize T)^2 ≤ ((primary t η T).card:ℝ) := by
  by_cases h : ∃ U, PrimaryLaw t η U
  · exact (primary_law h).size
  · rw [primary, dite_eq_right h]
    have ha : 0 < 4*(1-5*η)*η/(4*step t*depth t) :=
      div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hη.2)) hη.1)
        (mul_pos (mul_pos (by norm_num) r.step_pos) r.depth_pos)
    obtain ⟨c,hc,hc'⟩ := exists_between ha
    refine ⟨c,hc,?_⟩
    filter_upwards [(r.pool_ratio hη).eventually (lt_mem_nhds hc'), eventually_ge_atTop 2]
      with T hT h
    exact ((lt_div_iff₀ (pow_pos (logSize_pos h) 2)).mp hT).le

theorem Root.primary_short (h : Root t) (hη : regular η) (z : Quad) :
    ∀ᶠ T : ℕ in atTop, ∀ u ∈ primary t η T, ‖act u z‖ ≤ (T:ℝ)^(1-2*η) := by
  let C := ∑ i : Axis, ‖arch t i z‖
  have hC : 0 ≤ C := by unfold C; positivity
  have he := ((tendsto_rpow_atTop hη.1).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (distortion t * C))
  filter_upwards [h.primary_small hη, he, eventually_ge_atTop 2] with T hp hb hT u hu
  have hT' : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hi (i : Axis) : ‖arch t i (act u z)‖ ≤ C * (T:ℝ)^(1-3*η) := by
    rw [h.act_arch, mul_comm]
    exact mul_le_mul (single_le_sum (f := fun j => ‖arch t j z‖)
      (fun _ _ => by positivity) (mem_univ i)) (hp u hu i) (abs_nonneg _) hC
  apply (h.physical_size (by positivity) hi).trans
  rw [←mul_assoc, show (1:ℝ)-2*η = η+(1-3*η) by ring, Real.rpow_add hT']
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem Root.primary_physical (h : Root t) (hη : regular η) :
    ∀ᶠ T : ℕ in atTop, ∀ u ∈ primary t η T, ‖unitVec u‖ ≤ (T:ℝ)^(1-2*η) := by
  filter_upwards [h.primary_short hη one] with T ht u hu
  simpa only [act_apply,prod_comm _ one,one_prod] using ht u hu

end
end Quartic5.Fejer

end

section

namespace Quartic5.Tri
open Finset Filter
open scoped Classical BigOperators Topology
noncomputable section

/-! Single-row averages and their relation to the triangle law. -/

def avg (m : ℕ) (f : ℕ → ℝ) := ((m:ℝ)+1)⁻¹ * ∑ s ∈ range (m+1), f s

def profile (m : ℕ) (g : Pt → ℝ) (i : Fin 3) (s : ℕ) :=
  (width m s)⁻¹ * ∑ p ∈ row m i s, g p

def retry (m : ℕ) (g : Pt → ℝ) (i : Fin 3) (s : ℕ) :=
  ∑ p ∈ row m i s, second m i s p * g p

def mean (m : ℕ) (g : Pt → ℝ) := ∑ p ∈ nodes m, weight m p * g p

def gain (m : ℕ) (g : Pt → ℝ) (i : Fin 3) (s : ℕ) :=
  (1-profile m g i s) * retry m g i s

def test (m : ℕ) (g : Pt → ℝ) (i : Fin 3) (s : ℕ) :=
  ∑ p ∈ row m i s, ∑ q ∈ row m i s,
    ((width m s)⁻¹ * second m i s q) * (g p + (1-g p)*g q)

variable {m s : ℕ} {g : Pt → ℝ} {i : Fin 3}

theorem width_eq (hs : s ≤ m) : width m s = (m:ℝ)+1-s := by
  unfold width
  rw [Nat.cast_add,Nat.cast_sub hs,Nat.cast_one]
  ring

theorem avg_eq (m : ℕ) (f : ℕ → ℝ) : avg m f = 𝔼 s ∈ range (m+1), f s := by
  rw [avg,expect_eq_sum_div_card,card_range]
  push_cast
  rw [div_eq_inv_mul]

theorem avg_const (m : ℕ) (c : ℝ) : avg m (fun _ => c) = c := by
  rw [avg_eq,expect_const (nonempty_range_iff.mpr (Nat.succ_ne_zero _))]

theorem avg_nonneg {f : ℕ → ℝ} (hf : ∀ s ≤ m, 0 ≤ f s) : 0 ≤ avg m f := by
  rw [avg_eq]
  exact expect_nonneg (fun s hs => hf s (Nat.le_of_lt_succ (mem_range.mp hs)))

theorem avg_le_avg {f h : ℕ → ℝ} (hf : ∀ s ≤ m, f s ≤ h s) : avg m f ≤ avg m h :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun s hs => hf s (Nat.le_of_lt_succ (mem_range.mp hs))))
    (by positivity)

theorem profile_eq (i : Fin 3) (hs : s ≤ m) (g : Pt → ℝ) :
    profile m g i s = 𝔼 p ∈ row m i s, g p := by
  rw [profile,expect_eq_sum_div_card,row_card i hs,div_eq_inv_mul]
  rfl

theorem profile_const (i : Fin 3) (hs : s ≤ m) (c : ℝ) :
    profile m (fun _ => c) i s = c := by
  rw [profile_eq i hs,expect_const (row_nonempty i hs)]

theorem profile_sub (m : ℕ) (g h : Pt → ℝ) (i : Fin 3) (s : ℕ) :
    profile m (fun p => g p - h p) i s = profile m g i s - profile m h i s := by
  simp only [profile,sum_sub_distrib,mul_sub]

theorem profile_bounds (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (i : Fin 3) (hs : s ≤ m) :
    0 ≤ profile m g i s ∧ profile m g i s ≤ 1 := by
  rw [profile_eq i hs]
  exact ⟨expect_nonneg (fun p _ => (hg p).1),
    expect_le (row_nonempty i hs) (fun p _ => (hg p).2)⟩

theorem profile_sum (i : Fin 3) (_hs : s ≤ m) (g : Pt → ℝ) :
    width m s * profile m g i s = ∑ p ∈ row m i s, g p := by
  rw [profile,mul_inv_cancel_left₀ (width_pos m s).ne']

theorem profile_line (m : ℕ) (g : Pt → ℝ) (i : Fin 3) (s : ℕ) :
    ∑ p ∈ row m i s, lineMass m i p * g p = profile m g i s := by
  rw [profile,mul_sum]
  exact sum_congr rfl (fun p hp => by rw [lineMass,(mem_row.mp hp).2])

theorem sum_profile (m : ℕ) (g : Pt → ℝ) (i : Fin 3) :
    ∑ s ∈ range (m+1), profile m g i s = ∑ p ∈ nodes m, lineMass m i p * g p := by
  simp_rw [← profile_line]
  exact sum_rows _ _ _

theorem mean_eq (m : ℕ) (g : Pt → ℝ) :
    mean m g = 𝔼 i : Fin 3, avg m (profile m g i) := by
  rw [mean,expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  simp_rw [avg,sum_profile]
  rw [← mul_sum,sum_comm]
  simp only [weight,mul_assoc,sum_mul,div_mul_eq_mul_div]
  push_cast
  rw [← mul_sum,← sum_div,mul_div_assoc]

theorem mean_const (m : ℕ) (c : ℝ) : mean m (fun _ => c) = c := by
  rw [mean_eq]
  have e (i : Fin 3) : avg m (profile m (fun _ => c) i) = c := by
    rw [avg_eq]
    calc
      _ = 𝔼 _ ∈ range (m+1), c := expect_congr rfl (fun s hs =>
        profile_const i (Nat.le_of_lt_succ (mem_range.mp hs)) c)
      _ = c := expect_const (nonempty_range_iff.mpr (Nat.succ_ne_zero m)) c
  simp_rw [e,expect_const univ_nonempty]

theorem sum_weight (m : ℕ) : ∑ p ∈ nodes m, weight m p = 1 := by
  simpa only [mean,mul_one] using mean_const m 1

theorem bias_nonneg (m : ℕ) (i : Fin 3) (s : ℕ) (p : Pt) : 0 ≤ bias m i s p := by
  unfold bias
  split
  · apply div_nonneg _ (by norm_num)
    exact sum_nonneg (fun _ _ => by split <;> positivity)
  · exact inv_nonneg.mpr (width_pos m s).le

theorem bias_sum (i : Fin 3) (hs : s ≤ m) : ∑ p ∈ row m i s, bias m i s p = 1 := by
  by_cases h : 2*s ≤ m
  · simp only [bias,ite_eq_left h,← sum_div]
    rw [sum_comm]
    have e (j : Fin 3) (hj : j ∈ univ.erase i) :
        (∑ p ∈ row m i s, if m - 2*s ≤ p j then ((s:ℝ)+1)⁻¹ else 0) = 1 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      change ((corner m i j s).card:ℝ) * _ = _
      rw [corner_card (mem_erase.mp hj).1.symm h]
      push_cast
      exact mul_inv_cancel₀ (by positivity)
    rw [sum_congr rfl e, sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _)]
    norm_num
  · simp only [bias,ite_eq_right h,sum_const,nsmul_eq_mul,row_card i hs]
    exact mul_inv_cancel₀ (width_pos _ _).ne'

theorem second_nonneg (m : ℕ) (i : Fin 3) (s : ℕ) (p : Pt) : 0 ≤ second m i s p :=
  div_nonneg (add_nonneg (inv_nonneg.mpr (width_pos _ _).le) (bias_nonneg _ _ _ _)) (by norm_num)

theorem second_sum (i : Fin 3) (hs : s ≤ m) : ∑ p ∈ row m i s, second m i s p = 1 := by
  simp only [second,← sum_div,sum_add_distrib,bias_sum i hs,sum_const,nsmul_eq_mul,row_card i hs]
  rw [show ((m-s+1:ℕ):ℝ) = width m s from rfl,mul_inv_cancel₀ (width_pos m s).ne']
  norm_num

theorem gain_nonneg (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (i : Fin 3) (hs : s ≤ m) :
    0 ≤ gain m g i s :=
  mul_nonneg (sub_nonneg.mpr (profile_bounds hg i hs).2)
    (sum_nonneg (fun p _ => mul_nonneg (second_nonneg _ _ _ _) (hg p).1))

theorem test_eq (i : Fin 3) (hs : s ≤ m) (g : Pt → ℝ) :
    test m g i s = profile m g i s + gain m g i s := by
  have e (p : Pt) :
      (∑ q ∈ row m i s, (width m s)⁻¹ * second m i s q * (g p + (1-g p)*g q)) =
        (width m s)⁻¹ * (g p + (1-g p) * retry m g i s) := by
    simp only [mul_assoc,mul_add,sum_add_distrib,← mul_sum]
    rw [← sum_mul,second_sum i hs,one_mul]
    simp only [retry,mul_sum]
    apply congrArg ((width m s)⁻¹ * g p + ·)
    exact sum_congr rfl (fun q _ => by ring)
  rw [test]
  simp_rw [e]
  rw [← mul_sum,sum_add_distrib,← sum_mul,mul_add,← mul_assoc,← profile,
    ← profile,profile_sub,profile_const i hs]
  rfl

end
end Quartic5.Tri

end

section

namespace Quartic5.Tri
open Finset Filter
open scoped Classical BigOperators Topology
noncomputable section

/-! The square in the lower half of any two projections contains one grid
point for each pair of horizontal labels. Thus small gain forces all three
profiles towards the same endpoint on their lower halves. -/

def low (m : ℕ) := range ((m+1)/2)

def lower (m : ℕ) (g : Pt → ℝ) (i : Fin 3) :=
  ((m:ℝ)+1)⁻¹ * ∑ s ∈ low m, profile m g i s

def area (m : ℕ) (g : Pt → ℝ) := ((m:ℝ)+1)⁻¹ ^ 2 * ∑ p ∈ nodes m, g p

def cost (m : ℕ) (g : Pt → ℝ) := ∑ i : Fin 3, avg m (gain m g i)

def leftErr (m : ℕ) (g : Pt → ℝ) (i : Fin 3) (p : Pt) :=
  lineMass m i p * (profile m g i (p i) * (1-g p))

def rightErr (m : ℕ) (g : Pt → ℝ) (i : Fin 3) (p : Pt) :=
  lineMass m i p * (g p * (1-profile m g i (p i)))

variable {m s : ℕ} {i j : Fin 3} {g : Pt → ℝ}

theorem low_iff (hm : 2*((m+1)/2) = m+1) : s ∈ low m ↔ 2*s ≤ m := by
  rw [low,mem_range]
  omega

theorem low_subset (m : ℕ) : low m ⊆ range (m+1) := range_mono (Nat.div_le_self _ _)

theorem lower_compl (hm : 2*((m+1)/2) = m+1) (g : Pt → ℝ) (i : Fin 3) :
    lower m (fun p => 1 - g p) i = 1/2 - lower m g i := by
  have e : (∑ s ∈ low m, profile m (fun _ => 1) i s) = (((m+1)/2:ℕ):ℝ) := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun s hs =>
      profile_const i (Nat.le_of_lt_succ (mem_range.mp (low_subset m hs))) 1)]
    simp [low]
  have h : (2:ℝ) * (((m+1)/2:ℕ):ℝ) = (m:ℝ) + 1 := by exact_mod_cast hm
  simp only [lower,profile_sub,sum_sub_distrib,e,mul_sub]
  congr 1
  field_simp
  linarith

theorem cost_nonneg (m : ℕ) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) : 0 ≤ cost m g :=
  sum_nonneg fun i _ => avg_nonneg fun _ hs => gain_nonneg hg i hs

theorem avg_gain_le (m : ℕ) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (i : Fin 3) :
    avg m (gain m g i) ≤ cost m g :=
  single_le_sum (f := fun j => avg m (gain m g j))
    (fun j _ => avg_nonneg fun _ hs => gain_nonneg hg j hs) (mem_univ i)

theorem retry_lower (m : ℕ) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (i : Fin 3) (s : ℕ) :
    profile m g i s ≤ 2 * retry m g i s := by
  rw [profile,retry,mul_sum,mul_sum]
  apply sum_le_sum
  intro p _
  rw [second,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hg p).1
  linarith [bias_nonneg m i s p]

theorem variance_le (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (i : Fin 3) (hs : s ≤ m) :
    profile m g i s * (1-profile m g i s) ≤ 2 * gain m g i s := by
  rw [gain,mul_comm (1-_),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (retry_lower m hg i s)
    (sub_nonneg.mpr (profile_bounds hg i hs).2)

theorem left_sum (g : Pt → ℝ) (i : Fin 3) (hs : s ≤ m) :
    (∑ p ∈ row m i s, leftErr m g i p) = profile m g i s * (1-profile m g i s) := by
  have h := profile_line m (fun p => 1-g p) i s
  rw [profile_sub,profile_const i hs] at h
  rw [← h,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [leftErr,(mem_row.mp hp).2]
  ring

theorem right_sum (m : ℕ) (g : Pt → ℝ) (i : Fin 3) (s : ℕ) :
    (∑ p ∈ row m i s, rightErr m g i p) = profile m g i s * (1-profile m g i s) := by
  rw [← profile_line m g i s,sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [rightErr,(mem_row.mp hp).2,profile_line]
  ring

theorem err_bound (m : ℕ) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (i j : Fin 3) :
    ((m:ℝ)+1)⁻¹ * ∑ p ∈ nodes m, (leftErr m g i p + rightErr m g j p) ≤
      4 * cost m g := by
  rw [sum_add_distrib,mul_add,← sum_rows m i (leftErr m g i),← sum_rows m j (rightErr m g j)]
  have b (k : Fin 3) : ((m:ℝ)+1)⁻¹ *
      (∑ s ∈ range (m+1), profile m g k s * (1-profile m g k s)) ≤ 2 * cost m g := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (avg_gain_le m hg k) (by norm_num : (0:ℝ) ≤ 2))
    rw [avg,mul_left_comm (2:ℝ), mul_sum _ _ (2:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum (fun s hs => variance_le hg k (Nat.le_of_lt_succ (mem_range.mp hs))))
      (by positivity)
  rw [sum_congr rfl (g := fun s => profile m g i s * (1-profile m g i s))
    (fun s hs => left_sum g i (Nat.le_of_lt_succ (mem_range.mp hs)))]
  simp_rw [right_sum]
  linarith [b i,b j]

theorem lineMass_lower (m : ℕ) (p : Pt) (i : Fin 3) :
    ((m:ℝ)+1)⁻¹ ≤ lineMass m i p := by
  unfold lineMass
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (width_pos m (p i))
  unfold width
  push_cast
  exact add_le_add_left (Nat.cast_le.mpr (Nat.sub_le _ _)) _

theorem err_point (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (i j : Fin 3) {p : Pt}
    (hp : p ∈ nodes m) :
    ((m:ℝ)+1)⁻¹ * (profile m g i (p i) * (1-profile m g j (p j))) ≤
      leftErr m g i p + rightErr m g j p := by
  have hi := profile_bounds hg i (coord_le (mem_nodes.mp hp) i)
  have hj := profile_bounds hg j (coord_le (mem_nodes.mp hp) j)
  let x := profile m g i (p i)
  let y := profile m g j (p j)
  have h : x * (1-y) ≤ x * (1-g p) + g p * (1-y) := by
    have h₁ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hi.2) (hg p).1) (sub_nonneg.mpr hj.2)
    have h₂ := mul_nonneg (mul_nonneg hi.1 (sub_nonneg.mpr (hg p).2)) hj.1
    unfold x y
    linarith
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((m:ℝ)+1)⁻¹)).trans
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (lineMass_lower m p i)
      (mul_nonneg hi.1 (sub_nonneg.mpr (hg p).2)))
    (mul_le_mul_of_nonneg_right (lineMass_lower m p j)
      (mul_nonneg (hg p).1 (sub_nonneg.mpr hj.2)))

theorem square_count (hm : 2*((m+1)/2) = m+1) (h : i ≠ j) {f : Pt → ℝ}
    (hf : ∀ p ∈ nodes m, 0 ≤ f p) :
    (∑ s ∈ low m, ∑ b ∈ low m, f (join m i j s b)) ≤ ∑ p ∈ nodes m, f p := by
  let F (a : ℕ × ℕ) := join m i j a.1 a.2
  have hinj : Function.Injective F := by
    intro x y e
    exact Prod.ext (by simpa only [F,join_left] using congrFun e i)
      (by simpa only [F,join_right _ h] using congrFun e j)
  rw [← sum_product' (f := fun s b => f (join m i j s b))]
  change ∑ a ∈ low m ×ˢ low m, f (F a) ≤ _
  rw [← sum_image hinj.injOn]
  apply sum_le_sum_of_subset_of_nonneg _ (fun p hp _ => hf p hp)
  intro p hp
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hp
  have ha : 2*a ≤ m := (low_iff hm).mp (mem_product.mp hab).1
  have hb : 2*b ≤ m := (low_iff hm).mp (mem_product.mp hab).2
  exact (mem_row.mp (join_mem (s := a) (b := b) (m := m) h (by omega))).1

theorem lower_pair (hm : 2*((m+1)/2) = m+1) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (h : i ≠ j) :
    lower m g i * (1/2-lower m g j) ≤ 4 * cost m g := by
  let f (p : Pt) := profile m g i (p i) * (1-profile m g j (p j))
  have hf (p : Pt) (hp : p ∈ nodes m) : 0 ≤ f p :=
    mul_nonneg (profile_bounds hg i (coord_le (mem_nodes.mp hp) i)).1
      (sub_nonneg.mpr (profile_bounds hg j (coord_le (mem_nodes.mp hp) j)).2)
  have hz : lower m g i * (1/2-lower m g j) = ((m:ℝ)+1)⁻¹ * (((m:ℝ)+1)⁻¹ *
      ∑ s ∈ low m, ∑ b ∈ low m, f (join m i j s b)) := by
    rw [← lower_compl hm,lower,lower,mul_mul_mul_comm,mul_assoc,sum_mul_sum]
    refine congrArg (((m:ℝ)+1)⁻¹ * ·) ?_
    refine congrArg (((m:ℝ)+1)⁻¹ * ·) ?_
    apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro b hb
    rw [profile_sub,profile_const j (Nat.le_of_lt_succ (mem_range.mp (low_subset m hb)))]
    simp only [f,join_left,join_right _ h]
  rw [hz]
  apply le_trans _ (err_bound m hg i j)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left (square_count hm h hf) (by positivity : 0 ≤ ((m:ℝ)+1)⁻¹)).trans ?_
  rw [mul_sum]
  exact sum_le_sum (fun p hp => err_point hg i j hp)

theorem lower_cases (hm : 2*((m+1)/2) = m+1) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) :
    (∀ i, lower m g i ≤ 16 * cost m g) ∨
      (∀ i, lower m (fun p => 1-g p) i ≤ 16 * cost m g) := by
  by_cases he : ∃ i, lower m g i ≤ 1/4
  · left
    obtain ⟨i,hi⟩ := he
    have hx (j : Fin 3) (hj : j ≠ i) : lower m g j ≤ 16 * cost m g := by
      have hj' : 0 ≤ lower m g j := mul_nonneg (by positivity) (sum_nonneg fun s hs =>
        (profile_bounds hg j (Nat.le_of_lt_succ (mem_range.mp (low_subset m hs)))).1)
      linarith [lower_pair hm hg hj,mul_nonneg hj' (sub_nonneg.mpr hi)]
    intro j
    by_cases hji : j ≠ i
    · exact hx j hji
    · rw [not_ne_iff.mp hji]
      obtain ⟨k,hk⟩ := exists_ne i
      by_cases hb : lower m g k ≤ 1/4
      · have hi' : 0 ≤ lower m g i := mul_nonneg (by positivity) (sum_nonneg fun s hs =>
          (profile_bounds hg i (Nat.le_of_lt_succ (mem_range.mp (low_subset m hs)))).1)
        linarith [lower_pair hm hg hk.symm,mul_nonneg hi' (sub_nonneg.mpr hb)]
      · exact hi.trans ((le_of_not_ge hb).trans (hx k hk))
  · right
    push Not at he
    intro i
    obtain ⟨j,hj⟩ := exists_ne i
    have hp : 0 ≤ lower m (fun p => 1-g p) i := by
      apply mul_nonneg (by positivity)
      exact sum_nonneg fun s hs => mul_nonneg (inv_nonneg.mpr (width_pos _ _).le)
        (sum_nonneg fun p _ => sub_nonneg.mpr (hg p).2)
    rw [lower_compl hm] at hp ⊢
    linarith [lower_pair hm hg hj,mul_nonneg hp (sub_nonneg.mpr (he j).le)]

end
end Quartic5.Tri

end

section

namespace Quartic5.Tri
open Finset Filter
open scoped Classical BigOperators Topology
noncomputable section

/-! Squared one-dimensional expectations are uniformly controlled by the
area measure, including near a vertex where some rows have length one. -/

variable {m s : ℕ} {g : Pt → ℝ}

theorem tail_sum (m : ℕ) {s : ℕ} (hs : s ≤ m) (x : ℝ) :
    (∑ b ∈ range (m+1), if s ≤ b then x else 0) = width m s * x := by
  have he : (range (m+1)).filter (s ≤ ·) = Icc s m := by
    ext b
    simp only [mem_filter,mem_range,mem_Icc]
    omega
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,Nat.card_Icc,width,
    show m+1-s = m-s+1 by omega]

theorem square_area (m : ℕ) (f : ℕ → ℝ) (h : ∀ s ≤ m, 0 ≤ f s ∧ f s ≤ 1) :
    (∑ s ∈ range (m+1), f s)^2 ≤ 2 * ∑ s ∈ range (m+1), width m s * f s := by
  let a (s b : ℕ) := if s ≤ b then f s else 0
  have e : (∑ s ∈ range (m+1), ∑ b ∈ range (m+1), a s b) =
      ∑ s ∈ range (m+1), width m s * f s :=
    sum_congr rfl (fun s hs => tail_sum m (Nat.le_of_lt_succ (mem_range.mp hs)) (f s))
  have e' : (∑ s ∈ range (m+1), ∑ b ∈ range (m+1), a b s) =
      ∑ s ∈ range (m+1), width m s * f s := sum_comm.trans e
  rw [sq,sum_mul_sum,two_mul,← e]
  conv_rhs => rhs; rw [e,← e']
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b hb
  have h₁ := h s (Nat.le_of_lt_succ (mem_range.mp hs))
  have h₂ := h b (Nat.le_of_lt_succ (mem_range.mp hb))
  have hn (u v : ℕ) (hu : u ≤ m) : 0 ≤ a u v := by
    unfold a
    split
    · exact (h u hu).1
    · exact le_rfl
  rcases le_total s b with hsb | hbs
  · exact (mul_le_of_le_one_right h₁.1 h₂.2).trans
      ((show f s = a s b by simp [a,hsb]).le.trans
        (le_add_of_nonneg_right (hn b s (Nat.le_of_lt_succ (mem_range.mp hb)))))
  · exact (mul_le_of_le_one_left h₂.1 h₁.2).trans
      ((show f b = a b s by simp [a,hbs]).le.trans
        (le_add_of_nonneg_left (hn s b (Nat.le_of_lt_succ (mem_range.mp hs)))))

theorem profile_square (m : ℕ) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (i : Fin 3) :
    (avg m (profile m g i))^2 ≤ 2 * area m g := by
  rw [avg,mul_pow,area,mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (square_area m _ (fun _ hs => profile_bounds hg i hs)).trans_eq ?_
  rw [← sum_rows m i g]
  exact congrArg ((2:ℝ)*·) (sum_congr rfl fun s hs =>
    profile_sum i (Nat.le_of_lt_succ (mem_range.mp hs)) g)

theorem mean_bounds (m : ℕ) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) :
    0 ≤ mean m g ∧ mean m g ≤ 1 := by
  refine ⟨sum_nonneg (fun p _ => mul_nonneg (weight_pos _ _).le (hg p).1),?_⟩
  exact (sum_le_sum (s := nodes m) (f := fun p => weight m p * g p)
    (g := weight m) (fun p _ => mul_le_of_le_one_right (weight_pos _ _).le (hg p).2)).trans_eq
    (sum_weight m)

theorem mean_square (m : ℕ) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) :
    (mean m g)^2 ≤ 2 * area m g := by
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset (Fin 3))
    (fun j => avg m (profile m g j)) univ_nonempty
  have e : mean m g ≤ avg m (profile m g i) := by
    rw [mean_eq]
    exact expect_le univ_nonempty hi
  exact (pow_le_pow_left₀ (mean_bounds m hg).1 e 2).trans (profile_square m hg i)

theorem mean_compl (m : ℕ) (g : Pt → ℝ) : mean m (fun p => 1-g p) = 1-mean m g := by
  simp only [mean,mul_sub,mul_one,sum_sub_distrib,sum_weight]

def lowPart (m : ℕ) (g : Pt → ℝ) (i : Fin 3) (p : Pt) :=
  if 2*p i ≤ m then lineMass m i p * g p else 0

theorem lowPart_nonneg (m : ℕ) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (i : Fin 3) (p : Pt) :
    0 ≤ lowPart m g i p := by
  unfold lowPart
  split
  · exact mul_nonneg (inv_nonneg.mpr (width_pos _ _).le) (hg p).1
  · exact le_rfl

theorem lowPart_sum (hm : 2*((m+1)/2) = m+1) (g : Pt → ℝ) (i : Fin 3) :
    ((m:ℝ)+1)⁻¹ * ∑ p ∈ nodes m, lowPart m g i p = lower m g i := by
  rw [← sum_rows m i,lower]
  refine congrArg (((m:ℝ)+1)⁻¹ * ·) ?_
  have he : (range (m+1)).filter (fun s => 2*s ≤ m) = low m := by
    ext s
    rw [mem_filter,mem_range,low_iff hm]
    omega
  rw [← he,sum_filter]
  apply sum_congr rfl
  intro s _
  rw [← profile_line,ite_sum_zero]
  exact sum_congr rfl (fun p hp => by rw [lowPart,(mem_row.mp hp).2])

theorem area_lower (hm : 2*((m+1)/2) = m+1) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) :
    area m g ≤ ∑ i : Fin 3, lower m g i := by
  simp_rw [← lowPart_sum hm]
  rw [← mul_sum,sum_comm,area,sq,mul_assoc,mul_sum (nodes m)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
  intro p hp
  have he : ∃ i : Fin 3, 2*p i ≤ m := by
    have h := coord_add_le (i := 0) (j := 1) hp (by decide)
    by_cases h₀ : 2*p 0 ≤ m
    · exact ⟨0,h₀⟩
    · exact ⟨1,by omega⟩
  obtain ⟨i,hi⟩ := he
  refine le_trans ?_ (single_le_sum (f := fun j => lowPart m g j p)
    (fun j _ => lowPart_nonneg m hg j p) (mem_univ i))
  rw [lowPart,ite_eq_left hi]
  exact mul_le_mul_of_nonneg_right (lineMass_lower m p i) (hg p).1

theorem high_case (hm : 2*((m+1)/2) = m+1) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1)
    (h : ∀ i, lower m (fun p => 1-g p) i ≤ 16 * cost m g) :
    (1-mean m g)^2 ≤ 96 * cost m g := by
  have hc (p : Pt) : 0 ≤ 1-g p ∧ 1-g p ≤ 1 := ⟨sub_nonneg.mpr (hg p).2,sub_le_self _ (hg p).1⟩
  have hh := area_lower hm hc
  rw [Fin.sum_univ_three] at hh
  rw [← mean_compl]
  apply (mean_square m hc).trans
  linarith [h 0,h 1,h 2]

end
end Quartic5.Tri

end

section

namespace Quartic5.Tri
open Finset Filter
open scoped Classical BigOperators Topology
noncomputable section

/-! If the three profiles have low mass on their lower halves, the biased
second draw sees the upper corners. Average the resulting gain before
choosing a direction, so a single direction suffices for a mixture. -/

variable {m s : ℕ} {i j : Fin 3} {g : Pt → ℝ}

def biasMean (m : ℕ) (g : Pt → ℝ) (i : Fin 3) (s : ℕ) :=
  ∑ p ∈ row m i s, bias m i s p * g p

def lowBias (m : ℕ) (g : Pt → ℝ) (i : Fin 3) (p : Pt) :=
  if 2*p i ≤ m then bias m i (p i) p * g p else 0

theorem lowBias_nonneg (m : ℕ) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (i : Fin 3) (p : Pt) :
    0 ≤ lowBias m g i p := by
  unfold lowBias
  split
  · exact mul_nonneg (bias_nonneg _ _ _ _) (hg p).1
  · exact le_rfl

theorem biasMean_bound (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (i : Fin 3) (hs : s ≤ m) :
    biasMean m g i s ≤ profile m g i s + 2 * gain m g i s := by
  have he : biasMean m g i s ≤ 1 :=
    (sum_le_sum (s := row m i s) (f := fun p => bias m i s p * g p)
      (g := bias m i s) (fun p _ => mul_le_of_le_one_right (bias_nonneg _ _ _ _) (hg p).2)).trans_eq
      (bias_sum i hs)
  have hb : biasMean m g i s ≤ 2 * retry m g i s := by
    rw [biasMean,retry,mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [second,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hg p).1
    linarith [inv_nonneg.mpr (width_pos m s).le]
  have hp := profile_bounds hg i hs
  unfold gain
  linarith [mul_nonneg hp.1 (sub_nonneg.mpr he),
    mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hb)]

theorem lowBias_bound (hm : 2*((m+1)/2) = m+1) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (i : Fin 3) :
    ((m:ℝ)+1)⁻¹ * ∑ p ∈ nodes m, lowBias m g i p ≤ lower m g i + 2 * cost m g := by
  have h : (∑ p ∈ nodes m, lowBias m g i p) = ∑ s ∈ low m, biasMean m g i s := by
    rw [← sum_rows m i]
    have he : (range (m+1)).filter (fun s => 2*s ≤ m) = low m := by
      ext s
      rw [mem_filter,mem_range,low_iff hm]
      omega
    rw [← he,sum_filter]
    apply sum_congr rfl
    intro s _
    rw [biasMean,ite_sum_zero]
    exact sum_congr rfl (fun p hp => by rw [lowBias,(mem_row.mp hp).2])
  rw [h]
  have hb := sum_le_sum (s := low m) fun s hs =>
    biasMean_bound hg i (Nat.le_of_lt_succ (mem_range.mp (low_subset m hs)))
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ((m:ℝ)+1)⁻¹)).trans
  rw [sum_add_distrib,← mul_sum,mul_add,mul_left_comm _ 2]
  refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply le_trans _ (avg_gain_le m hg i)
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (low_subset m)
    (fun s hs _ => gain_nonneg hg i (Nat.le_of_lt_succ (mem_range.mp hs)))) (by positivity)

theorem corner_exists {p : Pt} (hp : p ∈ nodes m) (i : Fin 3) :
    ∃ j : Fin 3, i ≠ j ∧ m - 2*p j ≤ p i := by
  rw [mem_nodes] at hp
  fin_cases i
  · by_cases h : m - 2*p 1 ≤ p 0
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,by simpa using (show m - 2*p 2 ≤ p 0 by omega)⟩
  · by_cases h : m - 2*p 0 ≤ p 1
    · exact ⟨0,by decide,h⟩
    · exact ⟨2,by decide,by simpa using (show m - 2*p 2 ≤ p 1 by omega)⟩
  · by_cases h : m - 2*p 0 ≤ p 2
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,by simpa using (show m - 2*p 1 ≤ p 2 by omega)⟩

theorem bias_cover {p : Pt} (hp : p ∈ nodes m) (hij : i ≠ j) (hs : 2*p j ≤ m)
    (hc : m-2*p j ≤ p i) : lineMass m i p ≤ 2 * bias m j (p j) p := by
  have h₁ : lineMass m i p ≤ ((p j:ℝ)+1)⁻¹ := by
    rw [lineMass,← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    unfold width
    exact_mod_cast (show p j+1 ≤ m-p i+1 by have := coord_add_le hp hij; omega)
  apply h₁.trans
  rw [bias,ite_eq_left hs,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨hij,mem_univ _⟩
  have hh := single_le_sum (s := univ.erase j)
    (f := fun k => if m-2*p j ≤ p k then ((p j:ℝ)+1)⁻¹ else 0)
    (fun _ _ => by split <;> positivity) hi
  rwa [ite_eq_left hc] at hh

theorem low_cover (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (i : Fin 3) {p : Pt} (hp : p ∈ nodes m) :
    lineMass m i p * g p ≤ lowPart m g i p + 2 * ∑ j : Fin 3, lowBias m g j p := by
  by_cases h : 2*p i ≤ m
  · rw [lowPart,ite_eq_left h]
    exact le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (sum_nonneg fun j _ => lowBias_nonneg m hg j p))
  · rw [lowPart,ite_eq_right h,zero_add]
    obtain ⟨j,hij,hc⟩ := corner_exists hp i
    have hs : 2*p j ≤ m := by have := coord_add_le hp hij; omega
    have hh := single_le_sum (s := univ) (f := fun j => lowBias m g j p)
      (fun j _ => lowBias_nonneg m hg j p) (mem_univ j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
    rw [lowBias,ite_eq_left hs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bias_cover hp hij hs hc) (hg p).1

theorem low_case (hm : 2*((m+1)/2) = m+1) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1)
    (h : ∀ i, lower m g i ≤ 16 * cost m g) : mean m g ≤ 124 * cost m g := by
  rw [mean_eq]
  apply expect_le univ_nonempty
  intro i _
  rw [avg,sum_profile]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun p hp => low_cover hg i hp))
    (by positivity : 0 ≤ ((m:ℝ)+1)⁻¹)).trans
  rw [sum_add_distrib,← mul_sum,sum_comm,mul_add,lowPart_sum hm,mul_left_comm _ 2,mul_sum]
  have hh (j : Fin 3) : ((m:ℝ)+1)⁻¹ * ∑ p ∈ nodes m, lowBias m g j p ≤ 18 * cost m g := by
    linarith [lowBias_bound hm hg j,h j]
  rw [Fin.sum_univ_three]
  linarith [h i,hh 0,hh 1,hh 2]

theorem mean_gain (hm : 2*((m+1)/2) = m+1) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) :
    rise (mean m g) ≤ mean m g + cost m g / 3 := by
  obtain ⟨hn,hu⟩ := mean_bounds m hg
  have hc := cost_nonneg m hg
  rw [rise]
  rcases lower_cases hm hg with h|h
  · have he : (1-mean m g)^2 ≤ 1 := by nlinarith
    linarith [low_case hm hg h,mul_nonneg hn (sub_nonneg.mpr he)]
  · linarith [high_case hm hg h,mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (1-mean m g))]

theorem triangle_gain (hm : 2*((m+1)/2) = m+1) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) :
    rise (mean m g) ≤ 𝔼 i : Fin 3, 𝔼 s ∈ range (m+1), test m g i s := by
  apply (mean_gain hm hg).trans_eq
  rw [mean_eq]
  have he : cost m g / 3 = 𝔼 i : Fin 3, avg m (gain m g i) := by
    rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,cost]
    push_cast
    rfl
  rw [he,← expect_add_distrib]
  refine expect_congr rfl fun i _ => ?_
  rw [avg_eq,avg_eq,← expect_add_distrib]
  exact expect_congr rfl (fun s hs => (test_eq i (Nat.le_of_lt_succ (mem_range.mp hs)) g).symm)

end
end Quartic5.Tri

end

section

namespace Quartic5.Tri
open Finset Filter
open scoped Classical BigOperators Topology
noncomputable section

/-! A bound uniform in the mesh for discarding a thin strip along each
side of the triangle. Use the area estimate to allow nonuniform weights. -/

def strip (m : ℕ) (ρ : ℝ) (i : Fin 3) (p : Pt) : ℝ :=
  if (p i:ℝ)+1 ≤ ρ*((m:ℝ)+1) then 1 else 0

def fringe (m : ℕ) (ρ : ℝ) (p : Pt) : ℝ :=
  if ∃ i : Fin 3, (p i:ℝ)+1 ≤ ρ*((m:ℝ)+1) then 1 else 0

variable {ρ : ℝ}

theorem strip_card (m : ℕ) (hρ : 0 ≤ ρ) (i : Fin 3) :
    (∑ p ∈ nodes m, strip m ρ i p) ≤ ρ*((m:ℝ)+1)*((m:ℝ)+1) := by
  let r := ρ*((m:ℝ)+1)
  let f (s : ℕ) : ℝ := if s < ⌊r⌋₊ then (m:ℝ)+1 else 0
  have h₁ (s : ℕ) (hs : s ≤ m) : (∑ p ∈ row m i s, strip m ρ i p) ≤ f s := by
    by_cases h : s < ⌊r⌋₊
    · rw [show f s = (m:ℝ)+1 from ite_eq_left h]
      apply le_trans (sum_le_sum (s := row m i s) (g := fun _ => (1:ℝ))
        (fun p _ => by unfold strip; split <;> norm_num))
      rw [sum_const,nsmul_eq_mul,mul_one,row_card i hs]
      push_cast
      exact add_le_add_left (Nat.cast_le.mpr (Nat.sub_le _ _)) _
    · have h' : ¬ (s:ℝ)+1 ≤ r := fun e => h (Nat.le_floor (by simpa using e : ((s+1:ℕ):ℝ) ≤ r))
      rw [show f s = 0 from ite_eq_right h]
      apply le_of_eq
      exact sum_eq_zero (fun p hp => by
        rw [strip,(mem_row.mp hp).2]
        exact ite_eq_right h')
  rw [← sum_rows m i]
  apply (sum_le_sum (fun s hs => h₁ s (Nat.le_of_lt_succ (mem_range.mp hs)))).trans
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc : ((range (m+1)).filter (· < ⌊r⌋₊)).card ≤ ⌊r⌋₊ :=
    (card_le_card (t := range ⌊r⌋₊) (fun s hs => mem_range.mpr (mem_filter.mp hs).2)).trans_eq
      (card_range _)
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans
    (Nat.floor_le (mul_nonneg hρ (by positivity)))) (by positivity)

theorem fringe_bounds (m : ℕ) (ρ : ℝ) (p : Pt) : 0 ≤ fringe m ρ p ∧ fringe m ρ p ≤ 1 := by
  unfold fringe
  split <;> norm_num

theorem fringe_area (m : ℕ) (hρ : 0 ≤ ρ) : area m (fringe m ρ) ≤ 3*ρ := by
  have he (p : Pt) : fringe m ρ p ≤ ∑ i : Fin 3, strip m ρ i p := by
    have hn (i : Fin 3) : 0 ≤ strip m ρ i p := by unfold strip; split <;> norm_num
    unfold fringe
    split
    · next h =>
      obtain ⟨i,hi⟩ := h
      apply le_trans _ (single_le_sum (f := fun j => strip m ρ j p)
        (fun j _ => hn j) (mem_univ i))
      rw [strip,ite_eq_left hi]
    · exact sum_nonneg fun i _ => hn i
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (s := nodes m) fun p _ => he p)
    (sq_nonneg (((m:ℝ)+1)⁻¹))) ?_
  rw [sum_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ => strip_card m hρ i)
    (sq_nonneg (((m:ℝ)+1)⁻¹)))
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  push_cast
  field_simp
  exact le_rfl

theorem fringe_mean (m : ℕ) {η : ℝ} (hη : 0 < η) :
    mean m (fringe m ((η/100)^2)) ≤ η/20 := by
  have h := (mean_square m (fringe_bounds m ((η/100)^2))).trans
    (mul_le_mul_of_nonneg_left (fringe_area m (sq_nonneg (η/100))) (by norm_num : (0:ℝ) ≤ 2))
  nlinarith

end
end Quartic5.Tri

end

section

namespace Quartic5.Fejer
open Finset Filter
open Real (log exp exp_pos)
open scoped Classical BigOperators Topology
noncomputable section

/-! Push the single-site and two-site laws to the unit lattice. Both signs
are uniform conditional on the point of the underlying triangle. -/

theorem push_sum {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (w : α → ℝ) (D : β → ℝ) :
    (∑ b ∈ s.image f, (∑ a ∈ s with f a = b, w a) * D b) = ∑ a ∈ s, w a * D (f a) := by
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image f) (g := f)
    (fun a ha => mem_image_of_mem _ ha) (fun a => w a * D (f a))]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  exact sum_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2])

def siteMean (t η : ℝ) (T : ℕ) (D : Expo → ℝ) (p : Tri.Pt) : ℝ :=
  𝔼 s : ZMod 2, D (gridSite t η T (p,s))

variable {t η : ℝ} {T k : ℕ} {i : Fin 3}

theorem siteMean_bounds (t η : ℝ) (T : ℕ) {D : Expo → ℝ}
    (h : ∀ u, 0 ≤ D u ∧ D u ≤ 1) (p : Tri.Pt) :
    0 ≤ siteMean t η T D p ∧ siteMean t η T D p ≤ 1 :=
  ⟨expect_nonneg (fun _ _ => (h _).1), expect_le univ_nonempty (fun _ _ => (h _).2)⟩

theorem siteMean_const (t η : ℝ) (T : ℕ) (c : ℝ) :
    siteMean t η T (fun _ => c) = fun _ => c := by
  funext p
  rw [siteMean,expect_const univ_nonempty]

theorem gridMass_nonneg (t η : ℝ) (T : ℕ) (u : Expo) : 0 ≤ gridMass t η T u :=
  sum_nonneg (fun _ _ => div_nonneg (Tri.weight_pos _ _).le (by norm_num))

theorem gridMass_eq (t η : ℝ) (T : ℕ) (D : Expo → ℝ) :
    (∑ u ∈ gridSupport t η T, gridMass t η T u * D u) =
      Tri.mean (gridTop t η T) (siteMean t η T D) := by
  unfold gridMass gridSupport
  rw [push_sum,sum_product,Tri.mean]
  refine sum_congr rfl fun p _ => ?_
  rw [siteMean,expect_eq_sum_div_card,card_univ,ZMod.card]
  simp only [← mul_sum]
  push_cast
  ring

theorem gridMass_sum (t η : ℝ) (T : ℕ) :
    (∑ u ∈ gridSupport t η T, gridMass t η T u) = 1 := by
  simpa only [mul_one,siteMean_const,Tri.mean_const] using
    gridMass_eq t η T (fun _ => 1)

theorem gridSupport_nonempty (t η : ℝ) (T : ℕ) : (gridSupport t η T).Nonempty := by
  by_contra! h
  simpa only [h,sum_empty,zero_ne_one] using gridMass_sum t η T

theorem drawMass_nonneg (t η : ℝ) (T : ℕ) (i : Fin 3) (k : ℕ) (v : Expo × Expo) :
    0 ≤ drawMass t η T i k v :=
  sum_nonneg fun _ _ => div_nonneg (mul_nonneg
    (inv_nonneg.mpr (Tri.width_pos _ _).le) (Tri.second_nonneg _ _ _ _)) (by norm_num)

theorem drawMass_eq (t η : ℝ) (T : ℕ) (i : Fin 3) (k : ℕ) (D : Expo → ℝ) :
    (∑ v ∈ draws t η T i k, drawMass t η T i k v * (D v.1 + (1-D v.1)*D v.2)) =
      Tri.test (gridTop t η T) (siteMean t η T D) i (gridTop t η T-k) := by
  unfold drawMass draws
  dsimp only
  rw [push_sum,sum_product,Tri.test]
  simp only [drawRow,sum_product,Prod.map_fst,Prod.map_snd]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  let c := (Tri.width (gridTop t η T) (gridTop t η T-k))⁻¹ *
    Tri.second (gridTop t η T) i (gridTop t η T-k) q
  let f (x : Tri.Pt) (a : ZMod 2) := D (gridSite t η T (x,a))
  change (∑ a, ∑ b, c/4 * (f p a + (1-f p a)*f q b)) =
    c * ((𝔼 a, f p a) + (1-(𝔼 a, f p a)) * (𝔼 b, f q b))
  simp only [expect_eq_sum_div_card,← mul_sum,sum_add_distrib,sum_const,
    nsmul_eq_mul,card_univ,ZMod.card,← sum_mul,sum_sub_distrib]
  push_cast
  ring

theorem drawMass_sum (t η : ℝ) (T : ℕ) (i : Fin 3) (k : ℕ) :
    (∑ v ∈ draws t η T i k, drawMass t η T i k v) = 1 := by
  let m := gridTop t η T
  have hs : m-k ≤ m := Nat.sub_le _ _
  have h := drawMass_eq t η T i k (fun _ => 1)
  rw [siteMean_const,Tri.test_eq i hs,Tri.gain,Tri.profile_const i hs] at h
  simpa only [sub_self,zero_mul,add_zero,mul_one] using h

theorem draws_nonempty (t η : ℝ) (T : ℕ) (i : Fin 3) (k : ℕ) :
    (draws t η T i k).Nonempty := by
  by_contra! h
  simpa only [h,sum_empty,zero_ne_one] using drawMass_sum t η T i k

end
end Quartic5.Fejer

end

section

namespace Quartic5.Fejer
open Finset Filter
open Real (log exp exp_pos)
open scoped Classical BigOperators Topology
noncomputable section

open Quartic5.Rank

/-! The triangle is sampled on a finer lattice before rounding to the
actual unit lattice. A common spacing applies to all three directions. -/

variable {t η : ℝ} {T k : ℕ} {v : Expo × Expo} {i : Fin 3}

theorem gridFactor_pos (t η : ℝ) : 0 < gridFactor t η := by
  unfold gridFactor
  omega

theorem gridFactor_pos' (t η : ℝ) : 0 < (gridFactor t η : ℝ) :=
  Nat.cast_pos.mpr (gridFactor_pos _ _)

theorem Root.gridRate_pos (r : Root t) (η : ℝ) : 0 < gridRate t η :=
  div_pos r.step_pos (gridFactor_pos' _ _)

theorem gridFactor_mul_rate (t η : ℝ) : gridFactor t η * gridRate t η = step t := by
  rw [gridRate,mul_div_cancel₀ _ (gridFactor_pos' _ _).ne']

theorem regular.grid_pos (hη : regular η) : 0 < 1-4*η := by linarith [hη.1,hη.2]

theorem Root.gridRows_lim (r : Root t) (hη : regular η) :
    Tendsto (gridRows t η) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [((logSize_lim.const_mul_atTop hη.grid_pos).atTop_div_const r.step_pos).eventually
    (eventually_ge_atTop (n:ℝ))] with T hT
  exact Nat.le_floor hT

theorem gridTop_succ (h : 0 < gridRows t η T) :
    gridTop t η T + 1 = gridFactor t η * gridRows t η T := by
  have := Nat.mul_pos (gridFactor_pos t η) h
  unfold gridTop
  omega

theorem gridTop_odd (h : 0 < gridRows t η T) :
    2 * ((gridTop t η T + 1) / 2) = gridTop t η T + 1 := by
  rw [gridTop_succ h,gridFactor,mul_assoc]
  omega

theorem Root.gridTop_lim (r : Root t) (hη : regular η) :
    Tendsto (gridTop t η) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [(r.gridRows_lim hη).eventually (eventually_ge_atTop (n+1))] with T hT
  have := Nat.le_mul_of_pos_left (gridRows t η T) (gridFactor_pos t η)
  unfold gridTop
  omega

theorem grid_extent (h : 0 < gridRows t η T) :
    ((gridTop t η T:ℝ)+1) * gridRate t η = gridRows t η T * step t := by
  rw [← Nat.cast_add_one,gridTop_succ h,Nat.cast_mul,mul_comm (gridFactor t η:ℝ),
    mul_assoc,gridFactor_mul_rate]

theorem Root.grid_extent_bounds (r : Root t) (hη : regular η) (hT : 2 ≤ T)
    (h : 0 < gridRows t η T) :
    (1-4*η)*logSize T - step t ≤ ((gridTop t η T:ℝ)+1) * gridRate t η ∧
      ((gridTop t η T:ℝ)+1) * gridRate t η ≤ (1-4*η)*logSize T := by
  rw [grid_extent h,gridRows]
  constructor
  · have e := (div_lt_iff₀ r.step_pos).mp
      (Nat.lt_floor_add_one ((1-4*η)*logSize T / step t))
    linarith
  · exact (le_div_iff₀ r.step_pos).mp
      (Nat.floor_le (div_nonneg (mul_nonneg hη.grid_pos.le (logSize_pos hT).le) r.step_pos.le))

def gridHeight (t η : ℝ) (T : ℕ) (i : Fin 3) (s : ℕ) :=
  ((mult i:ℝ) * (gridTop t η T : ℝ) / 4 - s) * gridRate t η

theorem gridHeight_level (hk : k ≤ gridTop t η T) :
    gridHeight t η T i (gridTop t η T-k) = gridLevel t η T i k := by
  unfold gridHeight gridLevel
  rw [Nat.cast_sub hk]
  ring

theorem gridHeight_sum {p : Tri.Pt} (hp : p ∈ Tri.nodes (gridTop t η T)) :
    gridHeight t η T 0 (p 0) + gridHeight t η T 1 (p 1) + gridHeight t η T 2 (p 2) = 0 := by
  have e : (p 0 : ℝ) + p 1 + p 2 = gridTop t η T := by exact_mod_cast Tri.mem_nodes.mp hp
  simp only [gridHeight, show mult 0 = 1 by rfl, show mult 1 = 1 by rfl,
     show mult 2 = 2 by rfl, Nat.cast_one, Nat.cast_ofNat]
  rw [← add_mul, ← add_mul]
  convert zero_mul (gridRate t η) using 2
  linarith only [e]

theorem Root.gridColumn_est (r : Root t) (η : ℝ) (T s : ℕ) :
    |(gridColumn t η T s:ℝ) * step t - gridHeight t η T 0 s| ≤ step t := by
  let a := ((gridTop t η T:ℝ)/4-s) / gridFactor t η
  have e : gridHeight t η T 0 s = a * step t := by
    unfold a gridHeight gridRate
    rw [show mult 0 = 1 by rfl, Nat.cast_one]
    ring
  rw [e,← sub_mul,abs_mul,abs_of_pos r.step_pos]
  apply mul_le_of_le_one_left r.step_pos.le
  change |(⌊a⌋:ℝ) - a| ≤ 1
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one a],by linarith [Int.floor_le a]⟩

theorem Root.gridSite_est (r : Root t) {p : Tri.Pt} (hp : p ∈ Tri.nodes (gridTop t η T))
    (s : ZMod 2) (i : Axis) :
    |logPlace t (gridSite t η T (p,s)) i - gridHeight t η T i (p i)| ≤ slack t + step t := by
  let k := gridColumn t η T (p 0)
  let b := gridCross t η T k (p 2)
  let j := (gridHeight t η T 2 (p 2) - k * logPlace t grow 2) / depth t
  have hb : b = ⌊j⌋ := by
    unfold b j gridHeight gridCross
    rw [show mult 2 = 2 by rfl, Nat.cast_ofNat]
  have e : |logPlace t (gridSite t η T (p,s)) i - line t k j i| ≤ slack t := by
    apply r.round_est (a := k-acrossCut t b) (b := b)
    · unfold acrossCut
      push_cast
      exact abs_le.mpr ⟨by linarith [Int.floor_le ((b:ℝ)*slope t)],
        by linarith [Int.lt_floor_add_one ((b:ℝ)*slope t)]⟩
    · rw [hb]
      exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one j],by linarith [Int.floor_le j]⟩
  apply (abs_sub_le _ (line t k j i) _).trans
  apply add_le_add e
  have e₀ : |line t k j 0 - gridHeight t η T 0 (p 0)| ≤ step t := by
    rw [r.line_zero]
    exact r.gridColumn_est _ _ _
  have e₂ : line t k j 2 = gridHeight t η T 2 (p 2) := by
    rw [line_two]
    unfold j
    rw [div_mul_cancel₀ _ r.depth_pos.ne']
    ring
  fin_cases i
  · exact e₀
  · have e' := r.line_sum k j
    rw [Fin.sum_univ_three,e₂] at e'
    change |line t k j 1 - gridHeight t η T 1 (p 1)| ≤ step t
    rw [show line t k j 1 - gridHeight t η T 1 (p 1)
      = -(line t k j 0 - gridHeight t η T 0 (p 0)) by linarith [gridHeight_sum hp],abs_neg]
    exact e₀
  · change |line t k j 2 - gridHeight t η T 2 (p 2)| ≤ step t
    rw [e₂,sub_self,abs_zero]
    exact r.step_pos.le

theorem drawRow_mem {p : Tri.Pt × ZMod 2} (hp : p ∈ drawRow t η T i k) :
    p.1 ∈ Tri.nodes (gridTop t η T) ∧ p.1 i = gridTop t η T - k :=
  Tri.mem_row.mp (mem_product.mp hp).1

theorem draws_mem (hv : v ∈ draws t η T i k) :
    v.1 ∈ gridSupport t η T ∧ v.2 ∈ gridSupport t η T := by
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hv
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  exact ⟨mem_image.mpr ⟨p,mem_product.mpr ⟨(drawRow_mem hp).1,mem_univ _⟩,rfl⟩,
    mem_image.mpr ⟨q,mem_product.mpr ⟨(drawRow_mem hq).1,mem_univ _⟩,rfl⟩⟩

theorem Root.draws_level (r : Root t) (hk : k ≤ gridTop t η T)
    (hv : v ∈ draws t η T i k) :
    |logPlace t v.1 i - gridLevel t η T i k| ≤ slack t + step t ∧
    |logPlace t v.2 i - gridLevel t η T i k| ≤ slack t + step t := by
  have he (p : Tri.Pt × ZMod 2) (hp : p ∈ drawRow t η T i k) :
      |logPlace t (gridSite t η T p) i - gridLevel t η T i k| ≤ slack t + step t := by
    rw [← gridHeight_level hk,← (drawRow_mem hp).2]
    exact r.gridSite_est (drawRow_mem hp).1 _ _
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hv
  exact ⟨he p (mem_product.mp hpq).1,he q (mem_product.mp hpq).2⟩

theorem Root.grid_small (r : Root t) (hη : regular η) :
    ∀ᶠ T : ℕ in atTop, ∀ u ∈ gridSupport t η T, ∀ i, |place t u i| ≤ (T:ℝ) ^ (1-3*η) := by
  have ht := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hη.1
  filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop (slack t + step t)),
    (r.gridRows_lim hη).eventually (eventually_gt_atTop 0)] with T hT h hQ u hu i
  obtain ⟨⟨p,s⟩,hp,rfl⟩ := mem_image.mp hu
  have eh := (abs_le.mp (r.gridSite_est (mem_product.mp hp).1 s i)).2
  have ew := (r.grid_extent_bounds hη hT hQ).2
  rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < T by omega))]
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (r.place_ne _ _))).mp
  change slack t + step t ≤ η * Real.log T at h
  rw [logPlace_mult] at eh
  unfold gridHeight at eh
  unfold logSize at ew
  have hl := mul_nonneg (Nat.cast_nonneg (α := ℝ) (p i)) (r.gridRate_pos η).le
  have hm : (mult i:ℝ) = 1 ∨ (mult i:ℝ) = 2 := by fin_cases i <;> norm_num [mult]
  rcases hm with hi | hi <;> rw [hi] at eh <;> linarith only [eh,ew,h,hl,r.gridRate_pos η,
    slack_nonneg t,r.step_pos]


end
end Quartic5.Fejer

end

section

namespace Quartic5.Fejer
open Finset Filter
open Real (log exp exp_pos)
open scoped Classical BigOperators Topology
noncomputable section

variable {t η : ℝ}

theorem reverse_bins (m : ℕ) (f : ℕ → ℝ) :
    (𝔼 k ∈ range (m+1), f (m-k)) = 𝔼 k ∈ range (m+1), f k := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
  have he (k : ℕ) (_ : k ∈ range (m+1)) : m-k ∈ range (m+1) :=
    mem_range.mpr (by omega)
  have hi (k : ℕ) (hk : k ∈ range (m+1)) : m-(m-k) = k := by
    rw [mem_range] at hk
    omega
  exact congrArg (· / ((range (m+1)).card:ℝ))
    (sum_nbij' (m-·) (m-·) he he hi hi (fun _ _ => rfl))

theorem draw_gain (t η : ℝ) {T : ℕ} (h : 0 < gridRows t η T)
    (D : Expo → ℝ) (hD : ∀ u, 0 ≤ D u ∧ D u ≤ 1) :
    Tri.rise (∑ u ∈ gridSupport t η T, gridMass t η T u * D u) ≤
      𝔼 i : Fin 3, 𝔼 k ∈ range (gridTop t η T+1),
        ∑ v ∈ draws t η T i k, drawMass t η T i k v * (D v.1 + (1-D v.1) * D v.2) := by
  rw [gridMass_eq]
  apply (Tri.triangle_gain (gridTop_odd h) (siteMean_bounds t η T hD)).trans_eq
  refine expect_congr rfl fun i _ => ?_
  rw [← reverse_bins]
  exact expect_congr rfl fun k _ => (drawMass_eq t η T i k D).symm

theorem Root.draw_gain (r : Root t) (hη : regular η) :
    ∀ᶠ T : ℕ in atTop, ∀ D : Expo → ℝ, (∀ u, 0 ≤ D u ∧ D u ≤ 1) →
      Tri.rise (∑ u ∈ gridSupport t η T, gridMass t η T u * D u) ≤
        𝔼 i : Fin 3, 𝔼 k ∈ range (gridTop t η T+1),
          ∑ v ∈ draws t η T i k, drawMass t η T i k v * (D v.1 + (1-D v.1) * D v.2) := by
  filter_upwards [(r.gridRows_lim hη).eventually (eventually_gt_atTop 0)] with T h
  exact Fejer.draw_gain t η h

end
end Quartic5.Fejer

end
