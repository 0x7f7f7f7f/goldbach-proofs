import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.TriangularLattice
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.BoundedSupport
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

namespace Quartic5.Fejer
open Finset Filter
open Real (log exp exp_pos)
open scoped Classical BigOperators Topology
noncomputable section

open Quartic5.Rank

/-! A fibre of the rounding map in the interior is an integer rectangle
in coordinates zero and two. One side has exactly integral length. -/

def primaryBand (a d : ℝ) : Finset ℤ := Ioc ⌊a-d⌋ ⌊a⌋

theorem primaryBand_mem {a d : ℝ} {z : ℤ} :
    z ∈ primaryBand a d ↔ a-d < (z:ℝ) ∧ (z:ℝ) ≤ a := by
  rw [primaryBand,mem_Ioc,Int.floor_lt,Int.le_floor]

theorem primaryBand_nat (a : ℝ) (n : ℕ) : (primaryBand a n).card = n := by
  rw [primaryBand,Int.card_Ioc,Int.floor_sub_natCast,sub_sub_cancel,Int.toNat_natCast]

theorem primaryBand_real (a : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    d-1 ≤ ((primaryBand a d).card:ℝ) ∧ ((primaryBand a d).card:ℝ) ≤ d+1 := by
  have hz : 0 ≤ ⌊a⌋ - ⌊a-d⌋ := sub_nonneg.mpr (Int.floor_mono (sub_le_self a hd))
  rw [primaryBand,Int.card_Ioc,← Int.cast_natCast,Int.toNat_of_nonneg hz,Int.cast_sub]
  constructor <;>
    linarith [Int.floor_le a,Int.floor_le (a-d),Int.lt_floor_add_one a,Int.lt_floor_add_one (a-d)]

def gridBias (t η : ℝ) := depth t / gridRate t η

def gridBand₀ (t η : ℝ) (T : ℕ) (k : ℤ) : Finset ℤ :=
  primaryBand ((mult 0:ℝ)*(gridTop t η T:ℝ)/4-k*gridFactor t η) (gridFactor t η)

def gridBand₂ (t η : ℝ) (T : ℕ) (k b : ℤ) : Finset ℤ :=
  primaryBand ((mult 2:ℝ)*(gridTop t η T:ℝ)/4-(k*logPlace t grow 2 + b*depth t)/gridRate t η)
    (gridBias t η)

def gridPad (t : ℝ) := slack t + step t + depth t

def gridInside (t η : ℝ) (T : ℕ) (u : Expo) :=
  ∀ i, logPlace t u i ≤ (mult i:ℝ)*(gridTop t η T:ℝ)/4 * gridRate t η - gridPad t

def gridFibre (t η : ℝ) (T : ℕ) (u : Expo) : Finset (Tri.Pt × ZMod 2) :=
  ((Tri.nodes (gridTop t η T)) ×ˢ univ).filter (fun p => gridSite t η T p = u)

def gridUnit (t : ℝ) (k b : ℤ) (s : ZMod 2) : Expo := expo (k - acrossCut t b) b s

variable {t η : ℝ} {T : ℕ} {k b : ℤ} {s : ZMod 2} {u : Expo}

theorem gridUnit_split (t : ℝ) (u : Expo) : ∃ k b s, u = gridUnit t k b s := by
  obtain ⟨a,b,s,rfl⟩ := expo_split u
  exact ⟨a+acrossCut t b,b,s,by rw [gridUnit,add_sub_cancel_right]⟩

theorem gridUnit_eq {k' b' : ℤ} {s' : ZMod 2} :
    gridUnit t k b s = gridUnit t k' b' s' ↔ k = k' ∧ b = b' ∧ s = s' := by
  simp only [gridUnit,expo,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨h,rfl,rfl⟩
    exact ⟨by omega,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

theorem gridBand₀_mem {a : ℕ} :
    (a:ℤ) ∈ gridBand₀ t η T k ↔ gridColumn t η T a = k := by
  rw [gridBand₀,primaryBand_mem,Int.cast_natCast,gridColumn,Int.floor_eq_iff,
    le_div_iff₀ (gridFactor_pos' _ _),div_lt_iff₀ (gridFactor_pos' _ _)]
  norm_num [mult]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem Root.gridBand₂_iff (r : Root t) {z : ℤ} :
    z ∈ gridBand₂ t η T k b ↔
    (k:ℝ)*logPlace t grow 2 + b*depth t ≤ ((mult 2:ℝ)*(gridTop t η T:ℝ)/4-z)*gridRate t η ∧
    ((mult 2:ℝ)*(gridTop t η T:ℝ)/4-z)*gridRate t η < k*logPlace t grow 2 + (b+1:ℝ)*depth t := by
  rw [gridBand₂,primaryBand_mem,gridBias,sub_sub,← add_div,sub_lt_comm,
    lt_div_iff₀ (r.gridRate_pos η),le_sub_comm,div_le_iff₀ (r.gridRate_pos η)]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem Root.gridBand₂_mem (r : Root t) {z : ℕ} :
    (z:ℤ) ∈ gridBand₂ t η T k b ↔ gridCross t η T k z = b := by
  rw [r.gridBand₂_iff,Int.cast_natCast,gridCross,Int.floor_eq_iff,
    le_div_iff₀ r.depth_pos,div_lt_iff₀ r.depth_pos]
  norm_num [mult]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem Root.gridFibre_mem (r : Root t) {p : Tri.Pt × ZMod 2} :
    p ∈ gridFibre t η T (gridUnit t k b s) ↔
      p.1 ∈ Tri.nodes (gridTop t η T) ∧ (p.1 0:ℤ) ∈ gridBand₀ t η T k ∧
      (p.1 2:ℤ) ∈ gridBand₂ t η T k b ∧ p.2 = s := by
  rw [gridFibre,mem_filter,mem_product,gridBand₀_mem,r.gridBand₂_mem]
  change (_ ∧ p.2 ∈ univ) ∧ gridUnit t (gridColumn t η T (p.1 0))
    (gridCross t η T (gridColumn t η T (p.1 0)) (p.1 2)) p.2 = _ ↔ _
  rw [gridUnit_eq]
  constructor
  · rintro ⟨⟨hp,_⟩,rfl,rfl,rfl⟩
    exact ⟨hp,rfl,rfl,rfl⟩
  · rintro ⟨hp,rfl,rfl,rfl⟩
    exact ⟨⟨hp,mem_univ _⟩,rfl,rfl,rfl⟩

theorem Root.gridUnit_est (r : Root t) (k b : ℤ) (s : ZMod 2) (i : Axis) :
    |logPlace t (gridUnit t k b s) i - line t k b i| ≤ slack t := by
  apply r.round_est
  · unfold acrossCut
    push_cast
    exact abs_le.mpr ⟨by linarith [Int.floor_le ((b:ℝ)*slope t)],
      by linarith [Int.lt_floor_add_one ((b:ℝ)*slope t)]⟩
  · rw [sub_self,abs_zero]
    norm_num

theorem Root.band_triangle (r : Root t) (hu : gridInside t η T (gridUnit t k b s))
    {a z : ℤ} (ha : a ∈ gridBand₀ t η T k) (hz : z ∈ gridBand₂ t η T k b) :
    0 ≤ a ∧ 0 ≤ z ∧ a + z ≤ (gridTop t η T:ℤ) := by
  let R := gridRate t η
  let M := (gridTop t η T:ℝ)/4
  have h₀ : (k:ℝ)*step t ≤ (M-a)*R ∧ (M-a)*R < (k+1:ℝ)*step t := by
    rw [gridBand₀,primaryBand_mem] at ha
    have ha₀ : (k:ℝ)*gridFactor t η ≤ M-a := by unfold M; norm_num [mult] at ha; linarith
    have ha₁ : M-a < (k+1:ℝ)*gridFactor t η := by unfold M; norm_num [mult] at ha; linarith
    have e₀ := mul_le_mul_of_nonneg_right ha₀ (r.gridRate_pos η).le
    have e₁ := mul_lt_mul_of_pos_right ha₁ (r.gridRate_pos η)
    rw [mul_assoc,gridFactor_mul_rate] at e₀
    rw [mul_assoc (k+1:ℝ),gridFactor_mul_rate] at e₁
    exact ⟨e₀,e₁⟩
  have h₂ : line t k b 2 ≤ (2*M-z)*R ∧ (2*M-z)*R < line t k b 2 + depth t := by
    obtain ⟨h₁,h₂⟩ := r.gridBand₂_iff.mp hz
    norm_num [mult] at h₁ h₂
    constructor <;> rw [line_two] <;> unfold M R <;> linarith
  have he (i : Axis) : line t k b i ≤ (mult i:ℝ)*M*R - step t - depth t := by
    have h := hu i
    unfold gridPad at h
    unfold M R
    linarith [(abs_le.mp (r.gridUnit_est k b s i)).1]
  have he₀ := he 0
  have he₁ := he 1
  have he₂ := he 2
  norm_num [mult] at he₀ he₁ he₂
  have h₁ := r.line_sum k b
  rw [Fin.sum_univ_three,r.line_zero] at h₁
  have ha' : 0 ≤ (a:ℝ)*R := by
    have h := he₀
    rw [r.line_zero] at h
    linarith [r.depth_pos]
  have hz' : 0 ≤ (z:ℝ)*R := by linarith [he₂,r.step_pos]
  have hsz : ((a:ℝ)+z)*R ≤ (gridTop t η T:ℝ)*R := by
    rw [show (gridTop t η T:ℝ) = 4*M by unfold M; ring]
    linarith [he₁,r.step_pos,r.depth_pos]
  have hR : 0 < R := r.gridRate_pos _
  exact ⟨by exact_mod_cast (nonneg_of_mul_nonneg_left ha' hR),
    by exact_mod_cast (nonneg_of_mul_nonneg_left hz' hR),
    by exact_mod_cast le_of_mul_le_mul_right hsz hR⟩

theorem Root.gridFibre_card (r : Root t) (hu : gridInside t η T (gridUnit t k b s)) :
    (gridFibre t η T (gridUnit t k b s)).card = gridFactor t η * (gridBand₂ t η T k b).card := by
  have e : (gridBand₀ t η T k).card = gridFactor t η := primaryBand_nat _ _
  conv_rhs => lhs; rw [← e]
  rw [← card_product]
  refine card_bij (fun p _ => ((p.1 0:ℤ),(p.1 2:ℤ))) ?_ ?_ ?_
  · intro p hp
    obtain ⟨_,ha,hz,_⟩ := r.gridFibre_mem.mp hp
    exact mem_product.mpr ⟨ha,hz⟩
  · rintro ⟨p,x⟩ hp ⟨q,y⟩ hq he
    obtain ⟨hp,_,_,hx⟩ := r.gridFibre_mem.mp hp
    obtain ⟨hq,_,_,hy⟩ := r.gridFibre_mem.mp hq
    dsimp only at hp hq he
    have e₀ : p 0 = q 0 := by exact_mod_cast (Prod.mk.inj he).1
    have e₂ : p 2 = q 2 := by exact_mod_cast (Prod.mk.inj he).2
    refine Prod.ext ?_ (hx.trans hy.symm)
    exact (Tri.join_coord hp (show (0:Fin 3) ≠ 2 by decide)).symm.trans
      (by rw [e₀,e₂,Tri.join_coord hq (show (0:Fin 3) ≠ 2 by decide)])
  · rintro ⟨a,z⟩ haz
    obtain ⟨ha,hz⟩ := mem_product.mp haz
    obtain ⟨ha',hz',hs⟩ := r.band_triangle hu ha hz
    let p := Tri.join (gridTop t η T) 0 2 a.toNat z.toNat
    have hp : p ∈ Tri.nodes (gridTop t η T) :=
      (Tri.mem_row.mp (Tri.join_mem (i := 0) (j := 2) (by decide) (by omega))).1
    have ep : (p 0:ℤ) = a := Int.toNat_of_nonneg ha'
    have eq : (p 2:ℤ) = z := Int.toNat_of_nonneg hz'
    refine ⟨(p,s),r.gridFibre_mem.mpr ⟨hp,?_,?_,rfl⟩,Prod.ext ep eq⟩
    · exact ep.symm ▸ ha
    · exact eq.symm ▸ hz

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

/-! Uniform lower mass on the interior. The leading constant in this
estimate only depends on the lattice, even as the mesh is refined. -/

variable {t η : ℝ} {T : ℕ} {u : Expo}

theorem Root.gridBias_pos (r : Root t) (η : ℝ) : 0 < gridBias t η :=
  div_pos r.depth_pos (r.gridRate_pos η)

theorem Root.gridBias_large (r : Root t) (hη : regular η) :
    1000 ≤ η * gridBias t η := by
  have h : 1000 * step t / (η * depth t) ≤ (gridFactor t η : ℝ) := by
    apply (Nat.le_ceil _).trans
    exact Nat.cast_le.mpr (by unfold gridFactor; omega)
  rw [div_le_iff₀ (mul_pos hη.1 r.depth_pos)] at h
  rw [gridBias,← mul_div_assoc,le_div_iff₀ (r.gridRate_pos η),gridRate,
    ← mul_div_assoc,div_le_iff₀ (gridFactor_pos' _ _),mul_comm _ (gridFactor t η:ℝ)]
  exact h

theorem Root.gridBias_area (r : Root t) (η : ℝ) :
    gridFactor t η * (gridBias t η * gridRate t η ^ 2) = step t * depth t := by
  rw [sq,← mul_assoc (gridBias t η),gridBias,div_mul_cancel₀ _ (r.gridRate_pos η).ne',
    mul_comm (depth t),← mul_assoc,gridFactor_mul_rate]

theorem Root.gridFibre_bounds (r : Root t) (hη : regular η) (hu : gridInside t η T u) :
    (1-η/1000) * (step t * depth t) ≤ (gridFibre t η T u).card * gridRate t η ^ 2 ∧
    (gridFibre t η T u).card * gridRate t η ^ 2 ≤ (1+η/1000) * (step t * depth t) := by
  obtain ⟨k,b,s,rfl⟩ := gridUnit_split t u
  let c := ((gridBand₂ t η T k b).card:ℝ)
  have hc : gridBias t η - 1 ≤ c ∧ c ≤ gridBias t η + 1 :=
    primaryBand_real _ (r.gridBias_pos η).le
  have hl : (1-η/1000) * gridBias t η ≤ c := by linarith [r.gridBias_large hη]
  have hr : c ≤ (1+η/1000) * gridBias t η := by linarith [r.gridBias_large hη]
  rw [r.gridFibre_card hu,Nat.cast_mul,← r.gridBias_area η]
  have hn : 0 ≤ (gridFactor t η:ℝ) * gridRate t η ^ 2 := by positivity
  constructor
  · convert mul_le_mul_of_nonneg_right hl hn using 1 <;> (try unfold c) <;> ring
  · convert mul_le_mul_of_nonneg_right hr hn using 1 <;> (try unfold c) <;> ring

theorem Root.gridFibre_area (r : Root t) (hη : regular η) (hu : gridInside t η T u) :
    step t * depth t / 2 ≤ (gridFibre t η T u).card * gridRate t η ^ 2 ∧
      (gridFibre t η T u).card * gridRate t η ^ 2 ≤ 2 * (step t * depth t) := by
  have hp := mul_pos r.step_pos r.depth_pos
  obtain ⟨hl,hr⟩ := r.gridFibre_bounds hη hu
  constructor
  · apply le_trans _ hl
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [hη.2]) hp.le
  · apply hr.trans
    exact mul_le_mul_of_nonneg_right (by linarith [hη.2]) hp.le

theorem Root.inside_support (r : Root t) (hη : regular η) (hu : gridInside t η T u) :
    u ∈ gridSupport t η T := by
  have hp : 0 < ((gridFibre t η T u).card:ℝ) * gridRate t η ^ 2 :=
    lt_of_lt_of_le (half_pos (mul_pos r.step_pos r.depth_pos)) (r.gridFibre_area hη hu).1
  have hh : 0 < (gridFibre t η T u).card := Nat.cast_pos.mp (pos_of_mul_pos_left hp (sq_nonneg _))
  obtain ⟨p,hp⟩ := card_pos.mp hh
  exact mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

theorem gridMass_eq_fibre (t η : ℝ) (T : ℕ) (u : Expo) :
    gridMass t η T u = ∑ p ∈ gridFibre t η T u, Tri.weight (gridTop t η T) p.1 / 2 := rfl

theorem gridWeight_lower (m : ℕ) (p : Tri.Pt) :
    1 ≤ Tri.weight m p * ((m:ℝ)+1)^2 := by
  have h (i : Fin 3) : ((m:ℝ)+1)⁻¹ ≤ Tri.lineMass m i p := by
    rw [Tri.lineMass,← one_div,← one_div]
    apply one_div_le_one_div_of_le (Tri.width_pos _ _)
    unfold Tri.width
    push_cast
    exact add_le_add_left (Nat.cast_le.mpr (Nat.sub_le _ _)) _
  have he : ((m:ℝ)+1)⁻¹ ≤ (∑ i : Fin 3, Tri.lineMass m i p) / 3 := by
    rw [Fin.sum_univ_three]
    linarith [h 0,h 1,h 2]
  rw [Tri.weight]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((m:ℝ)+1)⁻¹)) (sq_nonneg _))
  rw [← sq,inv_pow,inv_mul_cancel₀ (by positivity)]

theorem Root.gridMass_lower (r : Root t) (hη : regular η) (hT : 2 ≤ T)
    (hq : 0 < gridRows t η T) (hu : gridInside t η T u) :
    step t * depth t / 4 ≤ gridMass t η T u * (logSize T)^2 := by
  have h : ((gridTop t η T:ℝ)+1) * gridRate t η ≤ logSize T :=
    (r.grid_extent_bounds hη hT hq).2.trans
      (mul_le_of_le_one_left (logSize_pos hT).le (by linarith [hη.1]))
  have e (p : Tri.Pt × ZMod 2) : gridRate t η ^ 2 / 2 ≤
      Tri.weight (gridTop t η T) p.1 / 2 * logSize T ^ 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (by positivity) (r.gridRate_pos η).le) h 2)
      (div_nonneg (Tri.weight_pos _ _).le (by norm_num)))
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right
      (gridWeight_lower (gridTop t η T) p.1) (sq_nonneg (gridRate t η))]
  rw [gridMass_eq_fibre,sum_mul]
  apply le_trans _ (sum_le_sum (s := gridFibre t η T u) fun p _ => e p)
  rw [sum_const,nsmul_eq_mul]
  linarith [(r.gridFibre_area hη hu).1]

theorem Root.grid_extent_late (r : Root t) (hη : regular η) :
    ∀ᶠ T : ℕ in atTop, logSize T / 10 ≤ (gridTop t η T:ℝ) * gridRate t η ∧
      ((gridTop t η T:ℝ)+1) * gridRate t η ≤ logSize T := by
  have h := logSize_lim.eventually (eventually_ge_atTop (10 * (step t + gridRate t η)))
  filter_upwards [h,eventually_ge_atTop 2,(r.gridRows_lim hη).eventually (eventually_gt_atTop 0)]
    with T h hT hq
  obtain ⟨hl,hr⟩ := r.grid_extent_bounds hη hT hq
  have h₁ := mul_le_mul_of_nonneg_right (show 1/5 ≤ 1-4*η by linarith [hη.2]) (logSize_pos hT).le
  exact ⟨by linarith,hr.trans (mul_le_of_le_one_left (logSize_pos hT).le (by linarith [hη.1]))⟩

theorem Root.primary_center (r : Root t) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, regular η → η ≤ 1/100 →
      ∀ᶠ T : ℕ in atTop, ∀ u : Expo, (∀ i, |logPlace t u i| ≤ logSize T / 50) →
        u ∈ gridSupport t η T ∧ c ≤ gridMass t η T u * (Real.log T)^2 := by
  refine ⟨step t * depth t / 64,div_pos (mul_pos r.step_pos r.depth_pos) (by norm_num),?_⟩
  intro η hη _
  filter_upwards [r.grid_extent_late hη,logSize_lim.eventually (eventually_ge_atTop (200*gridPad t)),
    eventually_ge_atTop 2,(r.gridRows_lim hη).eventually (eventually_gt_atTop 0)] with T h h' hT hq u hu
  have hi : gridInside t η T u := by
    intro i
    have hm : (1:ℝ) ≤ mult i := by exact_mod_cast mult_pos i
    linarith [h.1,(abs_le.mp (hu i)).2,logSize_pos hT,mul_le_mul_of_nonneg_right hm (show 0 ≤ (gridTop t η T:ℝ) * gridRate t η from mul_nonneg (Nat.cast_nonneg _) (r.gridRate_pos η).le)]
  refine ⟨r.inside_support hη hi,?_⟩
  have hl := r.gridMass_lower hη hT hq hi
  unfold logSize at hl
  linarith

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

/-! Keep enough interior of the triangle to retain nearly all of the
probability. A second, thinner inset permits entire lattice squares. -/

def gridTrim (η : ℝ) := (η/100)^2 / 100

def gridCore (t η : ℝ) (T : ℕ) (u : Expo) :=
  ∀ i, logPlace t u i ≤ (mult i:ℝ)*(gridTop t η T:ℝ)/4 * gridRate t η - gridTrim η * logSize T

def gridBulk (t η : ℝ) (T : ℕ) :=
  (gridSupport t η T).filter (fun u =>
    ∀ i, logPlace t u i ≤ (mult i:ℝ)*(gridTop t η T:ℝ)/4 * gridRate t η - 3*gridTrim η * logSize T)

def gridWidth (η : ℝ) := gridTrim η * η / 1000

variable {t η : ℝ} {T : ℕ} {u v : Expo}

theorem regular.trim_pos (hη : regular η) : 0 < gridTrim η := by
  have := hη.1
  unfold gridTrim
  positivity

theorem regular.width_pos (hη : regular η) : 0 < gridWidth η :=
  div_pos (mul_pos hη.trim_pos hη.1) (by norm_num)

theorem regular.width_le (hη : regular η) : gridWidth η ≤ gridTrim η := by
  unfold gridWidth
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right hη.trim_pos.le (by linarith [hη.2])

theorem gridCore_of_close (hη : regular η) (hT : 2 ≤ T)
    (hu : u ∈ gridBulk t η T) (hv : ∀ i, |logPlace t v i - logPlace t u i| ≤ gridWidth η * logSize T) :
    gridCore t η T v := by
  intro i
  have h := (mem_filter.mp hu).2 i
  linarith [(abs_le.mp (hv i)).2,mul_le_mul_of_nonneg_right hη.width_le (logSize_pos hT).le,
    mul_pos hη.trim_pos (logSize_pos hT)]

theorem Root.gridPad_pos (r : Root t) : 0 < gridPad t := by
  exact add_pos (add_pos_of_nonneg_of_pos (slack_nonneg _) r.step_pos) r.depth_pos

theorem gridCore_inside (h : gridPad t ≤ gridTrim η * logSize T) (hu : gridCore t η T u) :
    gridInside t η T u := fun i => (hu i).trans (sub_le_sub_left h _)

theorem Root.gridBulk_late (r : Root t) (hη : regular η) :
    ∀ᶠ T : ℕ in atTop, 1-η/20 ≤ ∑ u ∈ gridBulk t η T, gridMass t η T u := by
  filter_upwards [r.grid_extent_late hη,
    (logSize_lim.const_mul_atTop hη.trim_pos).eventually
      (eventually_ge_atTop (slack t + step t + gridRate t η)),
    eventually_ge_atTop 2] with T he hs hT
  let D (u : Expo) : ℝ := if u ∈ gridBulk t η T then 1 else 0
  let m := gridTop t η T
  let ρ := (η/100)^2
  have hM : 1 - η/20 ≤ Tri.mean m (fun p => 1 - Tri.fringe m ρ p) := by
    rw [Tri.mean_compl]
    exact sub_le_sub_left (Tri.fringe_mean m hη.1) _
  have hs' : slack t + step t + gridRate t η ≤ gridTrim η * logSize T := hs
  have hR : (logSize T)/10 ≤ ((m:ℝ)+1) * gridRate t η := by
    unfold m
    linarith [he.1,r.gridRate_pos η]
  have hw (p : Tri.Pt) (hp : p ∈ Tri.nodes m) (s : ZMod 2) :
      1 - Tri.fringe m ρ p ≤ D (gridSite t η T (p,s)) := by
    unfold Tri.fringe
    split
    · unfold D
      split <;> norm_num
    · next hh =>
      push Not at hh
      have hi : gridSite t η T (p,s) ∈ gridBulk t η T := by
        refine mem_filter.mpr ⟨mem_image.mpr ⟨(p,s),mem_product.mpr ⟨hp,mem_univ _⟩,rfl⟩,fun i => ?_⟩
        have h₁ := mul_lt_mul_of_pos_right (hh i) (r.gridRate_pos η)
        have h₂ := mul_le_mul_of_nonneg_left hR (show 0 ≤ ρ from sq_nonneg _)
        have h₃ := (abs_le.mp (r.gridSite_est hp s i)).2
        unfold gridHeight at h₃
        have hd : gridTrim η = ρ/100 := rfl
        rw [hd] at hs' ⊢
        change logPlace t _ i ≤ (mult i:ℝ)*(m:ℝ)/4 * _ - _
        linarith [mul_pos hη.trim_pos (logSize_pos hT),r.step_pos,slack_nonneg t,r.gridRate_pos η]
      rw [show D (gridSite t η T (p,s)) = 1 from ite_eq_left hi,sub_zero]
  have hu : (∑ u ∈ gridBulk t η T, gridMass t η T u) = Tri.mean m (siteMean t η T D) := by
    rw [← gridMass_eq]
    have h₁ : gridBulk t η T ⊆ gridSupport t η T := filter_subset _ _
    have h₂ : (gridSupport t η T).filter (· ∈ gridBulk t η T) = gridBulk t η T := by
      ext x
      exact mem_filter.trans ⟨And.right,fun h => ⟨h₁ h,h⟩⟩
    conv_lhs => rw [← h₂,sum_filter]
    exact sum_congr rfl (fun x _ => by simp [D])
  rw [hu]
  apply hM.trans
  apply sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_left _ (Tri.weight_pos m p).le
  exact le_expect univ_nonempty (fun s _ => hw p hp s)

theorem gridFibre_site {p : Tri.Pt × ZMod 2} (hp : p ∈ gridFibre t η T u) :
    p.1 ∈ Tri.nodes (gridTop t η T) ∧ gridSite t η T p = u :=
  ⟨(mem_product.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩

theorem Root.gridFibre_est (r : Root t) {p : Tri.Pt × ZMod 2}
    (hp : p ∈ gridFibre t η T u) (i : Axis) :
    |logPlace t u i - gridHeight t η T i (p.1 i)| ≤ slack t + step t := by
  rw [← (gridFibre_site hp).2]
  exact r.gridSite_est (gridFibre_site hp).1 _ _

theorem Root.gridFibre_width (r : Root t) (h : 2*gridPad t ≤ gridTrim η * logSize T)
    (hu : gridCore t η T u) {p : Tri.Pt × ZMod 2} (hp : p ∈ gridFibre t η T u) (i : Axis) :
    gridTrim η * logSize T / 2 ≤ Tri.width (gridTop t η T) (p.1 i) * gridRate t η := by
  obtain ⟨j,hj⟩ := exists_ne i
  have h₁ := (abs_le.mp (r.gridFibre_est hp j)).1
  have h₂ := Tri.coord_add_le (gridFibre_site hp).1 hj
  have h₃ : (p.1 j:ℝ) ≤ Tri.width (gridTop t η T) (p.1 i) := by
    unfold Tri.width
    exact_mod_cast (show p.1 j ≤ gridTop t η T-p.1 i+1 by omega)
  unfold gridHeight at h₁
  unfold gridPad at h
  linarith [hu j,r.depth_pos,mul_le_mul_of_nonneg_right h₃ (r.gridRate_pos η).le]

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

/-! Uniform comparability of the lattice weights in small squares. This
also gives deterministic positive lower and upper sampling densities. -/

def gridFloor (t : ℝ) := step t * depth t / 4

def gridCeil (t η : ℝ) := 4 * (step t * depth t) / gridTrim η ^ 2

def gridLarge (t η : ℝ) (T : ℕ) :=
  2 ≤ T ∧ 0 < gridRows t η T ∧ 2*gridPad t ≤ gridWidth η * logSize T

variable {t η : ℝ} {T : ℕ} {u v : Expo} {p q : Tri.Pt × ZMod 2}

theorem Root.gridFloor_pos (r : Root t) : 0 < gridFloor t :=
  div_pos (mul_pos r.step_pos r.depth_pos) (by norm_num)

theorem Root.gridCeil_pos (r : Root t) (hη : regular η) : 0 < gridCeil t η :=
  div_pos (mul_pos (by norm_num) (mul_pos r.step_pos r.depth_pos)) (pow_pos hη.trim_pos _)

theorem regular.gridLarge_late (hη : regular η) (r : Root t) :
    ∀ᶠ T : ℕ in atTop, gridLarge t η T := by
  filter_upwards [eventually_ge_atTop 2,(r.gridRows_lim hη).eventually (eventually_gt_atTop 0),
    (logSize_lim.const_mul_atTop hη.width_pos).eventually (eventually_ge_atTop (2*gridPad t))]
    with T ha hb hc
  exact ⟨ha,hb,hc⟩

theorem gridLarge.pad (h : gridLarge t η T) (hη : regular η) :
    2 * gridPad t ≤ gridTrim η * logSize T :=
  h.2.2.trans (mul_le_mul_of_nonneg_right hη.width_le (logSize_pos h.1).le)

theorem gridLarge.inside (h : gridLarge t η T) (r : Root t) (hη : regular η)
    (hu : gridCore t η T u) : gridInside t η T u :=
  gridCore_inside (by linarith [h.pad hη,r.gridPad_pos]) hu

theorem gridLarge.support (h : gridLarge t η T) (r : Root t) (hη : regular η)
    (hu : gridCore t η T u) : u ∈ gridSupport t η T :=
  r.inside_support hη (h.inside r hη hu)

theorem gridLarge.lower (h : gridLarge t η T) (r : Root t) (hη : regular η)
    (hu : gridCore t η T u) : gridFloor t ≤ gridMass t η T u * (logSize T)^2 :=
  r.gridMass_lower hη h.1 h.2.1 (h.inside r hη hu)

theorem gridLarge.weight_upper (h : gridLarge t η T) (r : Root t) (hη : regular η)
    (hu : gridCore t η T u) (hp : p ∈ gridFibre t η T u) :
    Tri.weight (gridTop t η T) p.1 * (logSize T)^2 ≤ (2*gridRate t η / gridTrim η)^2 := by
  let m := gridTop t η T
  have he (i : Fin 3) : Tri.lineMass m i p.1 * logSize T ≤ 2*gridRate t η / gridTrim η := by
    rw [Tri.lineMass,inv_mul_eq_div,div_le_div_iff₀ (Tri.width_pos _ _) hη.trim_pos]
    unfold m
    linarith [r.gridFibre_width (h.pad hη) hu hp i]
  have hf : ((m:ℝ)+1)⁻¹ * logSize T ≤ 2*gridRate t η / gridTrim η :=
    (mul_le_mul_of_nonneg_right (Tri.lineMass_lower m p.1 0) (logSize_pos h.1).le).trans (he 0)
  have hg : ((∑ i : Fin 3, Tri.lineMass m i p.1) / 3) * logSize T ≤
      2*gridRate t η / gridTrim η := by
    rw [Fin.sum_univ_three]
    linarith [he 0,he 1,he 2]
  rw [Tri.weight,sq,sq,mul_mul_mul_comm]
  have ht := logSize_pos h.1
  have hr := r.gridRate_pos η
  have hd := hη.trim_pos
  have hs : 0 ≤ (∑ i : Fin 3, Tri.lineMass m i p.1) :=
    sum_nonneg fun i _ => inv_nonneg.mpr (Tri.width_pos _ _).le
  exact mul_le_mul hf hg (by positivity) (by positivity)

theorem gridLarge.upper (h : gridLarge t η T) (r : Root t) (hη : regular η)
    (hu : gridCore t η T u) : gridMass t η T u * (logSize T)^2 ≤ gridCeil t η := by
  rw [gridMass_eq_fibre,sum_mul]
  have he (p : Tri.Pt × ZMod 2) (hp : p ∈ gridFibre t η T u) :
      Tri.weight (gridTop t η T) p.1 / 2 * (logSize T)^2 ≤
      (2*gridRate t η / gridTrim η)^2 / 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h.weight_upper r hη hu hp) (by norm_num)
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul,gridCeil]
  have hc := (r.gridFibre_area hη (h.inside r hη hu)).2
  calc
    _ = (2 * (((gridFibre t η T u).card:ℝ) * gridRate t η ^ 2)) / gridTrim η ^ 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem gridLarge.width_compare (h : gridLarge t η T) (r : Root t) (hη : regular η)
    (hu : gridCore t η T u) (hp : p ∈ gridFibre t η T u) (hq : q ∈ gridFibre t η T v)
    (he : ∀ i, |logPlace t u i - logPlace t v i| ≤ gridWidth η * logSize T) (i : Axis) :
    Tri.width (gridTop t η T) (q.1 i) ≤ (1+η/100) * Tri.width (gridTop t η T) (p.1 i) := by
  have h₀ := r.gridFibre_width (h.pad hη) hu hp i
  have h₁ := (abs_le.mp (r.gridFibre_est hp i)).2
  have h₂ := (abs_le.mp (r.gridFibre_est hq i)).1
  have h₃ := (abs_le.mp (he i)).1
  have hw := h.2.2
  unfold gridPad at hw
  unfold gridHeight at h₁ h₂
  have h₄ : ((p.1 i:ℝ)-q.1 i)*gridRate t η ≤ 2*gridWidth η * logSize T := by
    linarith [r.depth_pos]
  apply le_of_mul_le_mul_right _ (r.gridRate_pos η)
  rw [Tri.width_eq (Tri.coord_le (Tri.mem_nodes.mp (gridFibre_site hq).1) _),
    Tri.width_eq (Tri.coord_le (Tri.mem_nodes.mp (gridFibre_site hp).1) _)]
  rw [Tri.width_eq (Tri.coord_le (Tri.mem_nodes.mp (gridFibre_site hp).1) _)] at h₀
  unfold gridWidth at h₄
  linarith [mul_le_mul_of_nonneg_left h₀ hη.1.le,
    mul_pos (mul_pos hη.trim_pos hη.1) (logSize_pos h.1)]

theorem gridLarge.weight_compare (h : gridLarge t η T) (r : Root t) (hη : regular η)
    (hu : gridCore t η T u) (hp : p ∈ gridFibre t η T u) (hq : q ∈ gridFibre t η T v)
    (he : ∀ i, |logPlace t u i - logPlace t v i| ≤ gridWidth η * logSize T) :
    Tri.weight (gridTop t η T) p.1 ≤ (1+η/100) * Tri.weight (gridTop t η T) q.1 := by
  have hl (i : Fin 3) : Tri.lineMass (gridTop t η T) i p.1 ≤
      (1+η/100) * Tri.lineMass (gridTop t η T) i q.1 := by
    rw [Tri.lineMass,Tri.lineMass,← one_div,← div_eq_mul_inv,
      div_le_div_iff₀ (Tri.width_pos _ _) (Tri.width_pos _ _),one_mul]
    exact h.width_compare r hη hu hp hq he i
  rw [Tri.weight,Tri.weight,mul_left_comm (1+_)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => hl i) (by norm_num)

theorem gridLarge.card_compare (h : gridLarge t η T) (r : Root t) (hη : regular η)
    (hu : gridCore t η T u) (hv : gridCore t η T v) :
    ((gridFibre t η T u).card:ℝ) ≤ (1+η/100) * (gridFibre t η T v).card := by
  have h₁ := (r.gridFibre_bounds hη (h.inside r hη hu)).2
  have h₂ := (r.gridFibre_bounds hη (h.inside r hη hv)).1
  have e : 1 + η/1000 ≤ (1+η/100) * (1-η/1000) := by
    nlinarith [hη.1,hη.2]
  apply le_of_mul_le_mul_right _ (pow_pos (r.gridRate_pos η) 2)
  rw [mul_assoc]
  have he := hη.1
  refine h₁.trans ((mul_le_mul_of_nonneg_right e (mul_pos r.step_pos r.depth_pos).le).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

theorem gridLarge.close (h : gridLarge t η T) (r : Root t) (hη : regular η)
    (hu : gridCore t η T u) (hv : gridCore t η T v)
    (he : ∀ i, |logPlace t u i - logPlace t v i| ≤ gridWidth η * logSize T) :
    (1-η/10)*gridMass t η T u ≤ gridMass t η T v := by
  let a := 1+η/100
  have ha : 0 < a := by unfold a; linarith [hη.1]
  have hc : 0 < ((gridFibre t η T v).card:ℝ) :=
    pos_of_mul_pos_left (lt_of_lt_of_le (half_pos (mul_pos r.step_pos r.depth_pos))
      (r.gridFibre_area hη (h.inside r hη hv)).1) (sq_nonneg _)
  have h₁ : ((gridFibre t η T v).card:ℝ) * gridMass t η T u ≤
      (gridFibre t η T u).card * (a * gridMass t η T v) := by
    rw [gridMass_eq_fibre,gridMass_eq_fibre,← nsmul_eq_mul,← sum_const,
      ← nsmul_eq_mul,← sum_const,sum_comm]
    apply sum_le_sum
    intro p hp
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.weight_compare r hη hu hp hq he) (by norm_num)
  have h₂ : gridMass t η T u ≤ a^2 * gridMass t η T v := by
    apply le_of_mul_le_mul_left _ hc
    apply h₁.trans
    apply (mul_le_mul_of_nonneg_right (h.card_compare r hη hu hv)
      (mul_nonneg ha.le (gridMass_nonneg _ _ _ _))).trans_eq
    unfold a
    ring
  have h₃ : (1-η/10)*a^2 ≤ 1 := by
    unfold a
    nlinarith [hη.1,hη.2,mul_nonneg hη.1.le (sq_nonneg η)]
  apply (mul_le_mul_of_nonneg_left h₂ (by linarith [hη.2] : 0 ≤ 1-η/10)).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (gridMass_nonneg _ _ _ _) h₃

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
namespace Tiles

/-! Exact aligned square subdivisions of the sheared lattice. Sizes are
natural numbers and origins are indexed by pairs of signed integers. -/

abbrev Bin := ℤ × ℤ

def interval (n : ℕ) (a : ℤ) := Icc (a*n) ((a+1)*n-1)

def up (n : ℕ) (b : Bin) : Bin := (b.1 / n,b.2 / n)

def children (n : ℕ) (b : Bin) := interval n b.1 ×ˢ interval n b.2

def coord (t : ℝ) (u : Expo) : Bin :=
  (((shear t).symm u).1,((shear t).symm u).2.1)

def key (t : ℝ) (n : ℕ) (u : Expo) := up n (coord t u)

def tile (t : ℝ) (n : ℕ) (b : Bin) :=
  region t (interval n b.1) (interval n b.2)

def deck (t : ℝ) (n : ℕ) (I : Finset Bin) := I.biUnion (tile t n)

variable {t : ℝ} {k n : ℕ} {a b : Bin} {u v : Expo} {I : Finset Bin}

theorem interval_card (n : ℕ) (a : ℤ) : (interval n a).card = n := by
  rw [interval,Int.card_Icc,show (a+1)*(n:ℤ)-1+1-a*n = n by ring,Int.toNat_natCast]

theorem mem_interval {a z : ℤ} (hn : 0 < n) :
    z ∈ interval n a ↔ z / (n:ℤ) = a := by
  have h : 0 < (n:ℤ) := by exact_mod_cast hn
  rw [interval,mem_Icc,← Int.le_ediv_iff_mul_le h,show z ≤ (a+1)*(n:ℤ)-1 ↔ z < (a+1)*(n:ℤ) by omega,
    ← Int.ediv_lt_iff_lt_mul h]
  omega

theorem up_up (k n : ℕ) (a : Bin) : up k (up n a) = up (k*n) a := by
  simp only [up,Int.ediv_ediv,Nat.cast_mul,show (k:ℤ)*n = n*k by ring]
  simp

theorem key_up (t : ℝ) (k n : ℕ) (u : Expo) : up k (key t n u) = key t (k*n) u :=
  up_up _ _ _

theorem children_card (n : ℕ) (a : Bin) : (children n a).card = n*n := by
  rw [children,card_product,interval_card,interval_card]

theorem tile_card (t : ℝ) (n : ℕ) (a : Bin) : (tile t n a).card = n*n*2 := by
  rw [tile,region_card,interval_card,interval_card]

theorem tile_nonempty (t : ℝ) (hn : 0 < n) (a : Bin) : (tile t n a).Nonempty := by
  rw [← card_pos,tile_card]
  positivity

theorem mem_children (hn : 0 < n) : a ∈ children n b ↔ up n a = b := by
  rw [children,mem_product,mem_interval hn,mem_interval hn]
  rw [Prod.ext_iff]
  rfl

theorem mem_tile (hn : 0 < n) : u ∈ tile t n b ↔ key t n u = b := by
  rw [tile,mem_region,mem_interval hn,mem_interval hn]
  rw [Prod.ext_iff]
  rfl

theorem mem_deck (hn : 0 < n) : u ∈ deck t n I ↔ key t n u ∈ I := by
  simp only [deck,mem_biUnion,mem_tile hn]
  exact ⟨by rintro ⟨_,hi,rfl⟩; exact hi,fun h => ⟨_,h,rfl⟩⟩

theorem tile_flip : flip * u ∈ tile t n b ↔ u ∈ tile t n b := region_flip

theorem deck_flip : flip * u ∈ deck t n I ↔ u ∈ deck t n I := by
  simp only [deck,mem_biUnion,tile_flip]

theorem children_disjoint (hn : 0 < n) (I : Finset Bin) :
    Set.PairwiseDisjoint (↑I : Set Bin) (children n) := by
  rw [Finset.pairwiseDisjoint_iff]
  rintro a _ b _ ⟨x,hx⟩
  rw [mem_inter,mem_children hn,mem_children hn] at hx
  exact hx.1.symm.trans hx.2

theorem tile_disjoint (t : ℝ) (hn : 0 < n) (I : Finset Bin) :
    Set.PairwiseDisjoint (↑I : Set Bin) (tile t n) := by
  rw [Finset.pairwiseDisjoint_iff]
  rintro a _ b _ ⟨x,hx⟩
  rw [mem_inter,mem_tile hn,mem_tile hn] at hx
  exact hx.1.symm.trans hx.2

theorem deck_card (t : ℝ) (hn : 0 < n) (I : Finset Bin) :
    (deck t n I).card = I.card * (n*n*2) := by
  rw [deck,card_biUnion (tile_disjoint _ hn I)]
  simp only [tile_card,sum_const,smul_eq_mul]

theorem refine_card (hn : 0 < n) (I : Finset Bin) :
    (I.biUnion (children n)).card = I.card * (n*n) := by
  rw [card_biUnion (children_disjoint hn I)]
  simp only [children_card,sum_const,smul_eq_mul]

theorem children_mul (hk : 0 < k) (hn : 0 < n) (a : Bin) :
    children (k*n) a = (children k a).biUnion (children n) := by
  ext b
  simp only [mem_children (Nat.mul_pos hk hn),mem_biUnion,mem_children hk,mem_children hn]
  exact ⟨fun e => ⟨_,(up_up _ _ _).trans e,rfl⟩,
    by rintro ⟨_,he,rfl⟩; exact (up_up _ _ _).symm.trans he⟩

theorem tile_mul (t : ℝ) (hk : 0 < k) (hn : 0 < n) (a : Bin) :
    tile t (k*n) a = deck t n (children k a) := by
  ext u
  rw [mem_tile (Nat.mul_pos hk hn),mem_deck hn,mem_children hk,key_up]

theorem deck_mul (t : ℝ) (hk : 0 < k) (hn : 0 < n) (I : Finset Bin) :
    deck t (k*n) I = deck t n (I.biUnion (children k)) := by
  rw [deck,deck,biUnion_biUnion]
  exact biUnion_congr rfl fun a _ => tile_mul t hk hn a

theorem tile_sub_parent (t : ℝ) (hk : 0 < k) (hn : 0 < n) (hab : b ∈ children k a) :
    tile t n b ⊆ tile t (k*n) a := by
  rw [tile_mul t hk hn]
  exact fun _ hu => mem_biUnion.mpr ⟨b,hab,hu⟩

theorem mem_refine (hk : 0 < k) : b ∈ I.biUnion (children k) ↔ up k b ∈ I := by
  simp only [mem_biUnion,mem_children hk]
  exact ⟨by rintro ⟨_,hi,rfl⟩; exact hi,fun h => ⟨_,h,rfl⟩⟩

theorem interval_diam {x y a : ℤ} (hx : x ∈ interval n a) (hy : y ∈ interval n a) :
    |(x:ℝ)-y| ≤ n := by
  rw [interval,mem_Icc,add_mul,one_mul] at hx hy
  rw [abs_le]
  constructor
  · exact_mod_cast (show -(n:ℤ) ≤ x-y by omega)
  · exact_mod_cast (show x-y ≤ (n:ℤ) by omega)

theorem tile_diam (r : Root t) (hu : u ∈ tile t n b) (hv : v ∈ tile t n b) (i : Axis) :
    |logPlace t u i - logPlace t v i| ≤ 2*slack t + n*(step t + depth t) := by
  obtain ⟨⟨k,j,s⟩,rfl⟩ := (shear t).surjective u
  obtain ⟨⟨l,m,x⟩,rfl⟩ := (shear t).surjective v
  rw [tile,shear_apply,atSite_mem] at hu hv
  rw [shear_apply,shear_apply,abs_le]
  have e₁ := abs_le.mp (interval_diam hu.1 hv.1)
  have e₂ := abs_le.mp (interval_diam hu.2 hv.2)
  have hk := mul_le_mul_of_nonneg_right e₁.1 r.step_pos.le
  have hl := mul_le_mul_of_nonneg_right e₁.2 r.step_pos.le
  have hj := mul_le_mul_of_nonneg_right e₂.1 r.depth_pos.le
  have hm := mul_le_mul_of_nonneg_right e₂.2 r.depth_pos.le
  have h₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) r.step_pos.le
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) r.depth_pos.le
  fin_cases i
  · simp only [Fin.zero_eta]
    constructor <;> linarith [abs_le.mp (r.site_first k j s),abs_le.mp (r.site_first l m x)]
  · change _ ≤ logPlace t _ 1 - logPlace t _ 1 ∧ logPlace t _ 1 - logPlace t _ 1 ≤ _
    constructor <;> linarith [abs_le.mp (r.site_second k j s),abs_le.mp (r.site_second l m x)]
  · change _ ≤ logPlace t _ 2 - logPlace t _ 2 ∧ logPlace t _ 2 - logPlace t _ 2 ≤ _
    constructor <;> linarith [abs_le.mp (r.site_third k j s),abs_le.mp (r.site_third l m x)]

theorem deck_escape (r : Root t) (g : Expo) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ I : Finset Bin,
      n * (escape g (deck t n I)).card ≤ C * (deck t n I).card := by
  obtain ⟨C,hC⟩ := r.escape_bound g
  refine ⟨4*C,fun n hn I => ?_⟩
  have h₁ : escape g (deck t n I) ⊆ I.biUnion (fun b => escape g (tile t n b)) := by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨a,ha,hya⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hya,fun h => he (mem_biUnion.mpr ⟨a,ha,h⟩)⟩⟩
  have h₂ (b : Bin) : (escape g (tile t n b)).card ≤ 4*C*(n+n) := by
    have hm := hC (b.1*n) ((b.1+1)*n-1) (b.2*n) ((b.2+1)*n-1)
    change (escape g (tile t n b)).card ≤ 4*C*((interval n b.1).card+(interval n b.2).card) at hm
    rwa [interval_card,interval_card] at hm
  have h₃ := ((card_le_card h₁).trans card_biUnion_le).trans (sum_le_sum (fun b _ => h₂ b))
  refine (Nat.mul_le_mul_left n h₃).trans_eq ?_
  rw [sum_const,smul_eq_mul,deck_card t hn]
  ring

end Tiles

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
namespace Tiles

/-! At each scale take every coarse square hit by the retained grid.
The entire square lies in the wider core. The number of squares stays
bounded as the height grows. -/

def pitch (t η : ℝ) := gridWidth η / (2 * (step t + depth t))

def binBound (t η : ℝ) := 2 / (gridFloor t * pitch t η ^ 2)

def coarse (t η : ℝ) (T W : ℕ) := (gridBulk t η T).image (key t W)

def canvas (t η : ℝ) (T W : ℕ) := deck t W (coarse t η T W)

structure Plate (t η : ℝ) (T W : ℕ) : Prop where
  root : Root t
  reg : regular η
  large : gridLarge t η T
  bulk : 1-η/20 ≤ ∑ u ∈ gridBulk t η T, gridMass t η T u
  pos : 0 < W
  lower : pitch t η * logSize T / 2 ≤ (W:ℝ)
  upper : (W:ℝ) ≤ pitch t η * logSize T
  pad : 4 * slack t ≤ gridWidth η * logSize T
  small : ∀ u ∈ gridSupport t η T, ∀ i, |place t u i| ≤ (T:ℝ) ^ (1-3*η)
  phys : ∀ u ∈ gridSupport t η T, ‖unitVec u‖ ≤ (T:ℝ)

variable {t η : ℝ} {T W : ℕ} {u v : Expo} {a : Bin}

theorem pitch_pos (r : Root t) (hη : regular η) : 0 < pitch t η :=
  div_pos hη.width_pos (mul_pos (by norm_num) (add_pos r.step_pos r.depth_pos))

theorem binBound_pos (r : Root t) (hη : regular η) : 0 < binBound t η :=
  div_pos (by norm_num) (mul_pos r.gridFloor_pos (pow_pos (pitch_pos r hη) _))

theorem grid_phys_late (r : Root t) (hη : regular η) :
    ∀ᶠ T : ℕ in atTop, ∀ u ∈ gridSupport t η T, ‖unitVec u‖ ≤ (T:ℝ) := by
  have he := ((tendsto_rpow_atTop (show 0 < 3*η by linarith [hη.1])).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (distortion t))
  filter_upwards [r.grid_small hη,he,eventually_ge_atTop 2] with T hg he hT u hu
  have ht : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  refine (r.physical_size (R := (T:ℝ)^(1-3*η)) (by positivity) (fun i => by rw [← abs_place]; exact hg u hu i)).trans ?_
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (T:ℝ)^(1-3*η))).trans_eq
  change (T:ℝ)^(3*η) * (T:ℝ)^(1-3*η) = T
  rw [← Real.rpow_add ht,add_sub_cancel,Real.rpow_one]

theorem plate_late (r : Root t) (hη : regular η) {R : ℕ} (hR : 0 < R) :
    ∀ᶠ T : ℕ in atTop, ∃ M : ℕ, 0 < M ∧ Plate t η T (R*(M*R)) := by
  have h := (logSize_lim.const_mul_atTop (pitch_pos r hη)).eventually
    (eventually_ge_atTop (2 * (R:ℝ)^2))
  filter_upwards [h,hη.gridLarge_late r,r.gridBulk_late hη,
    (logSize_lim.const_mul_atTop hη.width_pos).eventually (eventually_ge_atTop (4*slack t)),
    r.grid_small hη,grid_phys_late r hη] with T hT hl hb hd hs hp
  let x := pitch t η * logSize T
  let M := ⌊x / (R:ℝ)^2⌋₊
  have h₁ : 2*(R:ℝ)^2 ≤ x := hT
  have h₂ : 0 < (R:ℝ)^2 := by positivity
  have hx : 0 < x := by linarith
  have h₃ : (M:ℝ) * (R:ℝ)^2 ≤ x :=
    (le_div_iff₀ h₂).mp (Nat.floor_le (div_pos hx h₂).le)
  have h₄ : x < ((M:ℝ)+1) * (R:ℝ)^2 :=
    (div_lt_iff₀ h₂).mp (Nat.lt_floor_add_one _)
  have hM : 0 < M := Nat.le_floor (by rw [Nat.cast_one,le_div_iff₀ h₂]; linarith)
  refine ⟨M,hM,r,hη,hl,hb,by positivity,?_,?_,hd,hs,hp⟩
  · push_cast
    change x/2 ≤ _
    linarith
  · push_cast
    change _ ≤ x
    linarith

theorem Plate.log_pos (h : Plate t η T W) : 0 < logSize T := logSize_pos h.large.1

theorem Plate.close (h : Plate t η T W) (hu : u ∈ tile t W a) (hv : v ∈ tile t W a) (i : Axis) :
    |logPlace t u i - logPlace t v i| ≤ gridWidth η * logSize T := by
  apply (tile_diam h.root hu hv i).trans
  have e := mul_le_mul_of_nonneg_right h.upper
    (mul_pos (by norm_num : (0:ℝ)<2) (add_pos h.root.step_pos h.root.depth_pos)).le
  rw [mul_right_comm (pitch t η),pitch,div_mul_cancel₀ _
    (mul_pos (by norm_num : (0:ℝ)<2) (add_pos h.root.step_pos h.root.depth_pos)).ne'] at e
  linarith [h.pad]

theorem Plate.mem_canvas (h : Plate t η T W) : u ∈ canvas t η T W ↔ key t W u ∈ coarse t η T W :=
  mem_deck h.pos

theorem Plate.bulk_sub (h : Plate t η T W) : gridBulk t η T ⊆ canvas t η T W :=
  fun _ hu => h.mem_canvas.mpr (mem_image_of_mem _ hu)

theorem Plate.tile_sub (ha : a ∈ coarse t η T W) : tile t W a ⊆ canvas t η T W :=
  fun _ hu => mem_biUnion.mpr ⟨_,ha,hu⟩

theorem Plate.core (h : Plate t η T W) (hu : u ∈ canvas t η T W) : gridCore t η T u := by
  obtain ⟨v,hv,hvu⟩ := mem_image.mp (h.mem_canvas.mp hu)
  exact gridCore_of_close h.reg h.large.1 hv
    (h.close ((mem_tile h.pos).mpr rfl) ((mem_tile h.pos).mpr hvu))

theorem Plate.support (h : Plate t η T W) : canvas t η T W ⊆ gridSupport t η T :=
  fun _ hu => h.large.support h.root h.reg (h.core hu)

theorem Plate.canvas_count (h : Plate t η T W) :
    ((canvas t η T W).card:ℝ) * gridFloor t ≤ logSize T ^ 2 := by
  have e := sum_le_sum (s := canvas t η T W)
    fun u hu => h.large.lower h.root h.reg (h.core hu)
  rw [sum_const,nsmul_eq_mul,← sum_mul] at e
  apply e.trans
  apply mul_le_of_le_one_left (sq_nonneg _)
  exact (sum_le_sum_of_subset_of_nonneg h.support
    (fun u _ _ => gridMass_nonneg _ _ _ u)).trans_eq (gridMass_sum _ _ _)

theorem Plate.count (h : Plate t η T W) : ((coarse t η T W).card:ℝ) ≤ binBound t η := by
  have e := h.canvas_count
  rw [canvas,deck_card _ h.pos] at e
  push_cast at e
  rw [binBound,le_div_iff₀ (mul_pos h.root.gridFloor_pos (pow_pos (pitch_pos h.root h.reg) 2))]
  apply le_of_mul_le_mul_right _ (pow_pos h.log_pos 2)
  have h₁ := pow_le_pow_left₀ (div_nonneg
    (mul_pos (pitch_pos h.root h.reg) h.log_pos).le (by norm_num)) h.lower 2
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (coarse t η T W).card) h.root.gridFloor_pos.le)
  linarith

end Tiles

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
namespace Tiles

/-! Each coarse square is assigned one sampling probability, using its
least site weight. The normalized expected measure is dominated by the
grid law up to a factor no larger than the prescribed discount. -/

def leastSite (t η : ℝ) (T W : ℕ) (a : Bin) : Expo :=
  if h : (tile t W a).Nonempty then
    (exists_min_image (tile t W a) (gridMass t η T) h).choose
  else 1

def fill (t η : ℝ) (T W : ℕ) (a : Bin) :=
  gridMass t η T (leastSite t η T W a) * logSize T ^ 2 / gridCeil t η

def density (t η : ℝ) := gridFloor t / gridCeil t η

def rate (t η : ℝ) := 1 / (2 * gridCeil t η)

def raw (t η : ℝ) (T W : ℕ) (u : Expo) : ℝ :=
  if u ∈ canvas t η T W then fill t η T W (key t W u) else 0

def capacity (t η : ℝ) (T W : ℕ) := ∑ u ∈ gridSupport t η T, raw t η T W u

def law (t η : ℝ) (T W : ℕ) (u : Expo) := raw t η T W u / capacity t η T W

variable {t η : ℝ} {T W : ℕ} {u : Expo} {a : Bin}

theorem density_pos (r : Root t) (hη : regular η) : 0 < density t η :=
  div_pos r.gridFloor_pos (r.gridCeil_pos hη)

theorem rate_pos (r : Root t) (hη : regular η) : 0 < rate t η :=
  div_pos one_pos (mul_pos (by norm_num) (r.gridCeil_pos hη))

theorem Plate.least (h : Plate t η T W) (a : Bin) :
    leastSite t η T W a ∈ tile t W a ∧
      ∀ u ∈ tile t W a, gridMass t η T (leastSite t η T W a) ≤ gridMass t η T u := by
  have h₀ := tile_nonempty t h.pos a
  rw [leastSite,dite_eq_left h₀]
  exact (exists_min_image (tile t W a) (gridMass t η T) h₀).choose_spec

theorem Plate.fill_bounds (h : Plate t η T W) (ha : a ∈ coarse t η T W) :
    density t η ≤ fill t η T W a ∧ fill t η T W a ≤ 1 := by
  have hl := h.core (Plate.tile_sub ha (h.least a).1)
  have hp := h.root.gridCeil_pos h.reg
  exact ⟨div_le_div_of_nonneg_right (h.large.lower h.root h.reg hl) hp.le,
    (div_le_one hp).mpr (h.large.upper h.root h.reg hl)⟩

theorem Plate.raw_nonneg (h : Plate t η T W) (u : Expo) : 0 ≤ raw t η T W u := by
  unfold raw
  split
  · next h' => exact (density_pos h.root h.reg).le.trans (h.fill_bounds (h.mem_canvas.mp h')).1
  · exact le_rfl

theorem Plate.raw_bounds (h : Plate t η T W) (hu : u ∈ canvas t η T W) :
    (1-η/10) * gridMass t η T u * logSize T ^ 2 ≤ raw t η T W u * gridCeil t η ∧
    raw t η T W u * gridCeil t η ≤ gridMass t η T u * logSize T ^ 2 := by
  let b := key t W u
  have h₁ : u ∈ tile t W b := (mem_tile h.pos).mpr rfl
  have h₂ := h.least b
  have h₃ := h.core (Plate.tile_sub (h.mem_canvas.mp hu) h₂.1)
  have he := h.large.close h.root h.reg (h.core hu) h₃ (h.close h₁ h₂.1)
  rw [raw,ite_eq_left hu,fill,div_mul_cancel₀ _ (h.root.gridCeil_pos h.reg).ne']
  exact ⟨mul_le_mul_of_nonneg_right he (sq_nonneg _),
    mul_le_mul_of_nonneg_right (h₂.2 u h₁) (sq_nonneg _)⟩

theorem Plate.capacity_lower (h : Plate t η T W) :
    (1-η/2)*logSize T ^ 2 ≤ capacity t η T W * gridCeil t η := by
  have he : 1-η/2 ≤ (1-η/10)*(1-η/20) := by nlinarith [h.reg.1]
  apply (mul_le_mul_of_nonneg_right
    (he.trans (mul_le_mul_of_nonneg_left h.bulk (by linarith [h.reg.2] : 0 ≤ 1-η/10)))
      (sq_nonneg (logSize T))).trans
  rw [capacity,mul_sum,sum_mul,sum_mul]
  apply le_trans (sum_le_sum (s := gridBulk t η T)
    (fun u hu => (h.raw_bounds (h.bulk_sub hu)).1))
  apply sum_le_sum_of_subset_of_nonneg (h.bulk_sub.trans h.support)
  exact fun u _ _ => mul_nonneg (h.raw_nonneg u) (h.root.gridCeil_pos h.reg).le

theorem Plate.rate_lower (h : Plate t η T W) :
    rate t η * logSize T ^ 2 ≤ capacity t η T W := by
  apply le_of_mul_le_mul_right _ (h.root.gridCeil_pos h.reg)
  apply le_trans _ h.capacity_lower
  rw [mul_right_comm,rate,show 1/(2*gridCeil t η)*gridCeil t η = 1/2 by
    have := h.root.gridCeil_pos h.reg
    field_simp]
  exact mul_le_mul_of_nonneg_right (by linarith [h.reg.2]) (sq_nonneg _)

theorem Plate.capacity_pos (h : Plate t η T W) : 0 < capacity t η T W :=
  (mul_pos (rate_pos h.root h.reg) (pow_pos h.log_pos 2)).trans_le h.rate_lower

theorem Plate.law_nonneg (h : Plate t η T W) (u : Expo) : 0 ≤ law t η T W u :=
  div_nonneg (h.raw_nonneg u) h.capacity_pos.le

theorem Plate.law_sum (h : Plate t η T W) :
    (∑ u ∈ gridSupport t η T, law t η T W u) = 1 := by
  simp only [law,← sum_div]
  exact div_self h.capacity_pos.ne'

theorem Plate.law_bound (h : Plate t η T W) (u : Expo) :
    (1-η) * law t η T W u ≤ gridMass t η T u := by
  by_cases hu : u ∈ canvas t η T W
  · rw [law,← mul_div_assoc,div_le_iff₀ h.capacity_pos]
    apply le_of_mul_le_mul_right _ (h.root.gridCeil_pos h.reg)
    rw [mul_assoc,mul_assoc]
    have h₁ := mul_le_mul_of_nonneg_left (h.raw_bounds hu).2
      (show 0 ≤ 1-η by linarith [h.reg.2])
    have h₂ : (1-η)*logSize T^2 ≤ capacity t η T W * gridCeil t η :=
      (mul_le_mul_of_nonneg_right (by linarith [h.reg.1] : 1-η ≤ 1-η/2)
        (sq_nonneg _)).trans h.capacity_lower
    rw [mul_left_comm (1-η) (gridMass t η T u)] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (gridMass_nonneg t η T u))
  · simpa only [law,raw,ite_eq_right hu,zero_div,mul_zero] using gridMass_nonneg t η T u

theorem Plate.raw_sum (h : Plate t η T W) {R S : ℕ} (hR : 0 < R) (hS : 0 < S)
    (hw : W = R*S) (f : Expo → ℂ) :
    (∑ u ∈ gridSupport t η T, (raw t η T W u:ℂ) * f u) =
      ∑ a ∈ (coarse t η T W).biUnion (children R),
        (fill t η T W (up R a):ℂ) * ∑ u ∈ tile t S a, f u := by
  have hc : canvas t η T W =
      deck t S ((coarse t η T W).biUnion (children R)) := by
    rw [canvas,hw,deck_mul t hR hS]
  rw [← sum_subset h.support (f := fun u => (raw t η T W u:ℂ)*f u)
    (fun u _ hu => by simp [raw,hu]),hc,deck,sum_biUnion (tile_disjoint _ hS _)]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  have hcu : u ∈ canvas t η T W := hc.symm ▸ (show u ∈ deck t S
    ((coarse t η T W).biUnion (children R)) from mem_biUnion.mpr ⟨a,ha,hu⟩)
  have he : up R a = key t W u := by
    rw [← (mem_tile hS).mp hu,key_up,hw]
  rw [raw,ite_eq_left hcu,he]

end Tiles

end
end Quartic5.Fejer

end

section

/-! A mesh of polynomial size controls all the characters on a cube of integer frequencies. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic5.Fejer.Rounding

open Quartic5.Rank

abbrev Mesh (T : ℕ) := Coord → Fin (T^2)
def node {T : ℕ} (j : Mesh T) : Torus := fun i =>
  (((j i).val:ℝ)/(T:ℝ)^2 : ℝ)

lemma mesh_card (T : ℕ) : (Fintype.card (Mesh T) : ℝ) = (T:ℝ)^8 := by
  unfold Mesh Coord
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  push_cast
  ring

lemma phase_apply (x : (Coord → ℝ)) (v : Quad) :
    pairing (fun i => (x i : AddCircle (1:ℝ))) v =
      ((∑ i, (entries v i : ℝ)*x i : ℝ) : AddCircle (1:ℝ)) := by
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change ∑ i, entries v i • q (x i) = q (∑ i, (entries v i : ℝ)*x i)
  rw [map_sum]
  exact sum_congr rfl (fun i _ => by rw [← zsmul_eq_mul,map_zsmul])

lemma entry_bound (v : Quad) (i : Coord) :
    ‖(entries v i : ℝ)‖ ≤ ‖v‖ := by
  rw [Int.norm_cast_real,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

lemma torus_lip {x y : (Coord → ℝ)} {T : ℕ} (hT : 0 < T)
    (h : ∀ i, ‖x i - y i‖ ≤ 1/(T:ℝ)^2) {v : Quad} (hv : ‖v‖ ≤ T) :
    ‖chi (fun i => (x i : AddCircle (1:ℝ))) v -
      chi (fun i => (y i : AddCircle (1:ℝ))) v‖ ≤ 8*Real.pi/T := by
  rw [chi_apply,chi_apply,phase_apply,phase_apply]
  refine (chi_lift_sub _ _).trans ?_
  rw [← sum_sub_distrib]
  have hs : ‖∑ i, ((entries v i:ℝ) * x i - (entries v i:ℝ) * y i)‖ ≤
      ∑ _ : Coord, (T:ℝ) * (1/(T:ℝ)^2) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← mul_sub,norm_mul]
    exact mul_le_mul ((entry_bound v i).trans hv) (h i) (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*Real.pi)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card Coord = 4 by decide]
  push_cast
  field_simp
  ring

lemma mesh_close {T : ℕ} (hT : 0 < T) (ξ : Torus) :
    ∃ j : Mesh T, ∀ v : Quad, ‖v‖ ≤ T → ‖chi ξ v - chi (node j) v‖ ≤ 8*Real.pi/T := by
  let _ : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩
  let x : (Coord → ℝ) := fun i => (AddCircle.equivIco (1:ℝ) 0 (ξ i)).val
  have hx (i : Coord) : 0 ≤ x i ∧ x i < 1 := by
    have h := (AddCircle.equivIco (1:ℝ) 0 (ξ i)).property
    simpa only [Set.mem_Ico,zero_add] using h
  have he : (fun i => (x i : AddCircle (1:ℝ))) = ξ :=
    funext fun _ => AddCircle.coe_equivIco
  let j : Mesh T := fun i => ⟨⌊x i * (T:ℝ)^2⌋₊,by
    rw [Nat.floor_lt (mul_nonneg (hx i).1 (sq_nonneg _)),Nat.cast_pow]
    exact mul_lt_of_lt_one_left (by positivity) (hx i).2⟩
  let y : (Coord → ℝ) := fun i => (j i).val / (T:ℝ)^2
  have hc (i : Coord) : ‖x i - y i‖ ≤ 1/(T:ℝ)^2 := by
    have h1 : ((j i).val:ℝ) ≤ x i*(T:ℝ)^2 := Nat.floor_le (mul_nonneg (hx i).1 (sq_nonneg _))
    have h2 : x i * (T:ℝ)^2 < ((j i).val:ℝ)+1 := Nat.lt_floor_add_one _
    have h3 : y i ≤ x i := (div_le_iff₀ (by positivity)).mpr h1
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h3)]
    unfold y
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
    linarith only [h2]
  refine ⟨j,fun v hv => ?_⟩
  have h := torus_lip hT hc hv
  rw [he] at h
  exact h

end Quartic5.Fejer.Rounding

end
end

section

/-! Simultaneous control of the discrepancies of bounded complex-valued tests under independent Bernoulli rounding. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic5.Fejer.Rounding

open Trials

variable {I J : Type} [Fintype I] [Fintype J]
  {C p D V : ℝ}

def fluctuation (p : ℝ) (x : I → ℝ) (l : I → Bool) :=
  ∑ i, (bit (l i)-p)*x i

lemma coin_tail (x : I → ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hC : 0 ≤ C) (hx : ∀ i, |x i| ≤ C) (hV : 0 < V)
    (hv : (Fintype.card I:ℝ)*C^2 ≤ V) (hD : 0 ≤ D) :
    (∑ l : I → Bool, if D ≤ |fluctuation p x l|
      then ∏ i, coin p (l i) else 0) ≤ 2*Real.exp (-(D^2)/(2*V)) := by
  let Y (i : I) (b : Bool) := (bit b - p)*x i
  have hmean (i : I) : ∑ b, coin p b * Y i b = 0 := by
    simp [coin,bit,Y]
    ring
  have hbound (i : I) (b : Bool) : |Y i b| ≤ C := by
    have hb : |bit b - p| ≤ 1 := by
      rw [abs_le]
      cases b <;> norm_num [bit] <;> constructor <;> linarith [hp.1,hp.2]
    unfold Y
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (hx i)
  exact centered_concentration (p:=fun (_ : I) => coin p) (x:=Y)
    (fun _ => coin_pos hp) (fun _ => coin_sum p) hmean (fun _ => hC) hbound hV
    (by simpa only [sum_const,card_univ,nsmul_eq_mul]) hD

lemma simultaneous (f : J → I → ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hC : 0 ≤ C) (hf : ∀ j i, |f j i| ≤ C) (hV : 0 < V)
    (hv : (Fintype.card I:ℝ)*C^2 ≤ V) (hD : 0 ≤ D)
    (he : (Fintype.card J:ℝ) * (2*Real.exp (-(D^2)/(2*V))) < 1) :
    ∃ l : I → Bool, ∀ j, |fluctuation p (f j) l| < D := by
  by_contra! hb
  let mass := fun l : I → Bool => ∏ i, coin p (l i)
  let bad := fun (l : I → Bool) (j : J) =>
    if D ≤ |fluctuation p (f j) l| then mass l else 0
  have h1 : 1 ≤ (∑ l, ∑ j, bad l j) := by
    rw [← total I p]
    refine sum_le_sum fun l _ => ?_
    obtain ⟨j,hj⟩ := hb l
    have hn (j) (_ : j ∈ (univ : Finset J)) : 0 ≤ bad l j := by
      unfold bad mass
      split
      · exact prod_nonneg fun _ _ => coin_pos hp _
      · exact le_rfl
    refine le_trans (b:=bad l j) ?_ (single_le_sum hn (mem_univ j))
    exact (ite_eq_left hj).symm.le
  rw [sum_comm] at h1
  refine (not_lt_of_ge h1) ?_
  refine lt_of_le_of_lt (sum_le_sum fun j _ => coin_tail (f j) hp hC (hf j) hV hv hD) ?_
  rwa [sum_const,card_univ,nsmul_eq_mul]

def funcPart (b : Bool) (z : ℂ) := if b then z.re else z.im

lemma complex_rounding (f : J → I → ℂ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hC : 0 ≤ C) (hf : ∀ j i, ‖f j i‖ ≤ C) (hV : 0 < V)
    (hv : (Fintype.card I:ℝ)*C^2 ≤ V) (hD : 0 ≤ D)
    (he : (Fintype.card J:ℝ) * 2 * (2*Real.exp (-(D^2)/(2*V))) < 1) :
    ∃ l : I → Bool, ∀ j, ‖∑ i, ((↑(bit (l i)-p)):ℂ) * f j i‖ ≤ 2*D := by
  let g := fun (q : J × Bool) i => funcPart q.2 (f q.1 i)
  have h0 (q : J × Bool) (i : I) : |g q i| ≤ C := by
    refine le_trans ?_ (hf q.1 i)
    unfold g funcPart
    split
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  obtain ⟨l,hl⟩ := simultaneous g hp hC h0 hV hv hD
    (by simpa only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat])
  refine ⟨l,fun j => (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  rw [two_mul,Complex.re_sum,Complex.im_sum]
  simp only [Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  exact add_le_add (hl (j,true)).le (hl (j,false)).le

lemma subset_rounding {ι : Type} (S : Finset ι) (f : J → ι → ℂ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hC : 0 ≤ C) (hf : ∀ j, ∀ i ∈ S, ‖f j i‖ ≤ C) (hV : 0 < V)
    (hv : (S.card:ℝ)*C^2 ≤ V) (hD : 0 ≤ D)
    (he : (Fintype.card J:ℝ) * 2 * (2*Real.exp (-(D^2)/(2*V))) < 1) :
    ∃ A : Finset ι, A ⊆ S ∧ ∀ j, ‖(∑ i ∈ A, f j i) - (p:ℂ)*(∑ i ∈ S, f j i)‖ ≤ 2*D := by
  obtain ⟨l,hl⟩ := complex_rounding (fun j (i : ↥S) => f j i) hp hC
    (fun j i => hf j _ i.property) hV (by simpa) hD he
  let keep (i : ι) : Prop := ∃ hi : i ∈ S, l ⟨i,hi⟩ = true
  let A := S.filter keep
  refine ⟨A,filter_subset _ _,fun j => ?_⟩
  have hs : (∑ i ∈ A, f j i) = ∑ i : ↥S, (↑(bit (l i)) : ℂ)*f j i := by
    rw [show A = S.filter keep from rfl,sum_filter,sum_subtype S (p:=fun i => i ∈ S)
      (fun _ => Iff.rfl)]
    refine sum_congr rfl fun i _ => ?_
    have hk : keep i ↔ l i = true := ⟨fun ⟨_,h⟩ => h,fun h => ⟨i.property,h⟩⟩
    change (if keep i.val then f j i.val else 0) = ↑(bit (l i)) * f j i.val
    by_cases hi : l i = true
    · rw [ite_eq_left (hk.mpr hi)]
      simp [bit,hi]
    · rw [ite_eq_right (mt hk.mp hi)]
      simp [bit,hi]
  rw [hs,sum_subtype S (p:=fun i => i ∈ S) (fun _ => Iff.rfl) (f j),mul_sum,← sum_sub_distrib]
  simpa only [Complex.ofReal_sub,sub_mul] using hl j

end Quartic5.Fejer.Rounding

end
end

section

/-! Uniform rounding of finite blocks of cubic units. A single Bernoulli realization works on the whole dual torus. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic5.Fejer

open Quartic5.Rank

namespace Rounding

variable {T : ℕ} {ε C : ℝ}

lemma error_budget (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      (Fintype.card (Mesh T):ℝ)*2*
        (2*Real.exp (-((ε/4*(logSize T)^2)^2)/(2*(C^3*(logSize T)^2)))) < 1 := by
  filter_upwards [eventually_gt_atTop 0,
    logSize_lim.eventually (eventually_gt_atTop (Real.log 4)),
    logSize_lim.eventually (eventually_ge_atTop (3 * (32*C^3) / ε^2)),
    logSize_lim.eventually (eventually_gt_atTop 0)] with T ht h4 hlarge hL
  have hT : (0:ℝ)<T := by positivity
  have hb : 3 * logSize T ≤ (ε/4*(logSize T)^2)^2/(2*(C^3*(logSize T)^2)) := by
    have hu := (div_le_iff₀ (by positivity)).mp hlarge
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg hL.le 3)]
  rw [mesh_card,mul_assoc,←mul_assoc (2:ℝ) 2,←mul_assoc,show (2:ℝ)*2=4 by norm_num]
  rw [← Real.log_lt_log_iff (by positivity) zero_lt_one,Real.log_one,
    Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,neg_div]
  norm_num only [Nat.cast_ofNat]
  unfold logSize at h4 hb ⊢
  linarith only [h4,hb]

lemma mesh_budget (_hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, C^2 * (8*Real.pi/T) ≤ ε/4 := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (C^2*(8*Real.pi)/(ε/4)))] with T ht h
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (ε/4)]
  exact (div_le_iff₀ (by positivity)).mp h

variable {ι : Type}

def item (U : ι → Finset Expo) (x : Torus) (i : ι) :=
  ∑ u ∈ U i, chi x (unitVec u)

lemma item_bound (U : ι → Finset Expo) (x : Torus) (i : ι) :
    ‖item U x i‖ ≤ ((U i).card:ℝ) :=
  (norm_sum_le _ _).trans (by simp [chi_norm])

lemma sum_change {A : Finset ι} (U : ι → Finset Expo) (x y : Torus) (hC : 0 < C)
    (hT : 0 < T) (hm : C^2*(8*Real.pi/T) ≤ ε/4)
    (hs : (A.card:ℝ) ≤ C*(logSize T)^2)
    (hl : ∀ i ∈ A, ((U i).card:ℝ) ≤ C)
    (hu : ∀ i ∈ A, ∀ u ∈ U i, ‖unitVec u‖ ≤ (T:ℝ))
    (hc : ∀ v : Quad, ‖v‖ ≤ T → ‖chi x v - chi y v‖ ≤ 8*Real.pi/T) :
    ‖(∑ i ∈ A, item U x i) - (∑ i ∈ A, item U y i)‖ ≤ ε/4*(logSize T)^2 := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hi (i) (ha : i ∈ A) : ‖item U x i - item U y i‖ ≤ C * (8*Real.pi/T) := by
    rw [item,item,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun u h => hc _ (hu i ha u h)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hl i ha) (by positivity)
  refine (sum_le_sum hi).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (logSize T))]

lemma uniformize {A S : Finset ι} {U : ι → Finset Expo} {p : ℝ} (hC : 0 < C)
    (hT : 0 < T) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (_hε : 0 < ε) (hm : C^2*(8*Real.pi/T) ≤ ε/4)
    (hs : (S.card:ℝ) ≤ C*(logSize T)^2)
    (hl : ∀ i ∈ S, ((U i).card:ℝ) ≤ C)
    (hu : ∀ i ∈ S, ∀ u ∈ U i, ‖unitVec u‖ ≤ (T:ℝ))
    (ha : A ⊆ S) (hf : ∀ j : Mesh T, ‖(∑ i ∈ A, item U (node j) i) -
      (p:ℂ)*(∑ i ∈ S, item U (node j) i)‖ ≤ 2*(ε/4*(logSize T)^2)) (ξ : Torus) :
    ‖(∑ i ∈ A, item U ξ i) - (p:ℂ)*(∑ i ∈ S, item U ξ i)‖ ≤ ε*(logSize T)^2 := by
  obtain ⟨j,hj⟩ := mesh_close hT ξ
  have h1 := sum_change U ξ (node j) hC hT hm hs hl hu hj
  have h2 := sum_change (A:=A) U ξ (node j) hC hT hm
    ((Nat.cast_le.mpr (card_le_card ha)).trans hs)
    (fun i hi => hl i (ha hi)) (fun i hi => hu i (ha hi)) hj
  have h3 : ‖(p:ℂ)*(∑ i ∈ S, item U (node j) i) - (p:ℂ)*(∑ i ∈ S, item U ξ i)‖ ≤
      ε/4*(logSize T)^2 := by
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp').trans h1
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ i ∈ A, item U (node j) i) _).trans ?_
  have h4 := norm_sub_le_norm_sub_add_norm_sub (∑ i ∈ A, item U (node j) i)
    ((p:ℂ)*(∑ i ∈ S, item U (node j) i)) ((p:ℂ)*(∑ i ∈ S, item U ξ i))
  linarith only [h2,h3,h4,hf j]

end Rounding

open Rounding

theorem thin_sites (C ε : ℝ) (hC : 0<C) (he : 0<ε) :
    ∀ᶠ T : ℕ in atTop, ∀ (ι : Type) (S : Finset ι) (U : ι → Finset Expo) (p : ℝ),
      0 ≤ p → p ≤ 1 → (S.card:ℝ) ≤ C * (logSize T)^2 →
      (∀ i ∈ S, ((U i).card:ℝ) ≤ C) →
      (∀ i ∈ S, ∀ u ∈ U i, ‖unitVec u‖ ≤ (T:ℝ)) →
      ∃ A : Finset ι, A ⊆ S ∧ ∀ ξ : Torus,
        ‖(∑ i ∈ A, ∑ u ∈ U i, chi ξ (unitVec u)) -
          (p:ℂ) * (∑ i ∈ S, ∑ u ∈ U i, chi ξ (unitVec u))‖ ≤ ε*(logSize T)^2 := by
  filter_upwards [error_budget hC he,mesh_budget hC he,eventually_ge_atTop 2]
    with T hE hm ht ι S U p hp hp' hs hl hu
  have hL := logSize_pos ht
  have hv : (S.card:ℝ)*C^2 ≤ C^3*(logSize T)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg C)]
  obtain ⟨A,ha,hf⟩ := subset_rounding S (fun j : Mesh T => item U (node j)) ⟨hp,hp'⟩ hC.le
    (fun _ i hi => (item_bound _ _ _).trans (hl i hi)) (by positivity) hv (by positivity) hE
  exact ⟨A,ha,uniformize hC (by omega) hp hp' he hm hs hl hu ha hf⟩

end Quartic5.Fejer

end
end

section

namespace Quartic5.Fejer
open Finset Filter
open Real (log exp exp_pos)
open scoped Classical BigOperators Topology
noncomputable section

open Quartic5.Rank
namespace Tiles

/-! Apply finite Fourier rounding separately inside each of the finer
squares. One choice keeps both signs and a whole microtile together. -/

def fine (t η : ℝ) (T R S : ℕ) := (coarse t η T (R*S)).biUnion (children R)

def wave (A : Finset Expo) (ξ : Torus) := ∑ u ∈ A, chi ξ (unitVec u)

def expected (t η : ℝ) (T W : ℕ) (ξ : Torus) :=
  ∑ u ∈ gridSupport t η T, (raw t η T W u : ℂ) * chi ξ (unitVec u)

def localTol (t η : ℝ) (R : ℕ) (δ : ℝ) :=
  min (δ / (binBound t η * (R:ℝ)^2)) (density t η * pitch t η ^ 2 / (4*(R:ℝ)^2))

structure Batch (t η : ℝ) (T R M : ℕ) (δ : ℝ) (a : Bin) (A : Finset Bin) : Prop where
  sub : A ⊆ children M a
  approx : ∀ ξ : Torus, ‖wave (deck t R A) ξ -
    (fill t η T (R*(M*R)) (up R a):ℂ) * wave (tile t (M*R) a) ξ‖ ≤
      localTol t η R δ * logSize T ^ 2

variable {t η δ : ℝ} {T R S M : ℕ} {a : Bin} {A : Finset Bin}

theorem wave_zero (U : Finset Expo) : wave U 0 = (U.card:ℂ) := by
  simp [wave,chi_apply,pairing_coord]

theorem expected_zero (t η : ℝ) (T W : ℕ) :
    expected t η T W 0 = (capacity t η T W : ℂ) := by
  simp [expected,capacity,chi_apply,pairing_coord]

theorem localTol_pos (r : Root t) (hη : regular η) (hR : 0 < R) (hδ : 0 < δ) :
    0 < localTol t η R δ := by
  have hb := binBound_pos r hη
  have hd := density_pos r hη
  have hp := pitch_pos r hη
  unfold localTol
  positivity

theorem Plate.fine_card (h : Plate t η T (R*S)) (hR : 0 < R) :
    ((fine t η T R S).card:ℝ) ≤ binBound t η * (R:ℝ)^2 := by
  rw [fine,refine_card hR,Nat.cast_mul,Nat.cast_mul,sq]
  exact mul_le_mul_of_nonneg_right h.count (by positivity)

theorem fine_sub (hR : 0 < R) (hS : 0 < S) (ha : a ∈ fine t η T R S) :
    tile t S a ⊆ canvas t η T (R*S) := by
  rw [canvas,deck_mul t hR hS]
  exact fun _ hu => mem_biUnion.mpr ⟨a,ha,hu⟩

theorem Batch.cover (h : Batch t η T R M δ a A) (hR : 0 < R) (hM : 0 < M) :
    deck t R A ⊆ tile t (M*R) a := by
  rw [tile_mul t hM hR]
  exact fun y hy => (mem_deck hR).mpr (h.sub ((mem_deck hR).mp hy))

theorem Batch.mass (h : Batch t η T R M δ a A) :
    |((deck t R A).card:ℝ) - fill t η T (R*(M*R)) (up R a) * (tile t (M*R) a).card| ≤
      localTol t η R δ * logSize T ^ 2 := by
  have e := h.approx 0
  rw [wave_zero,wave_zero] at e
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  exact e

theorem Batch.dense (h : Batch t η T R M δ a A) (hR : 0 < R)
    (hp : Plate t η T (R*(M*R))) (ha : a ∈ fine t η T R (M*R)) :
    density t η / 2 * ((tile t (M*R) a).card:ℝ) ≤ ((deck t R A).card:ℝ) := by
  have hd := density_pos hp.root hp.reg
  have hp' := pitch_pos hp.root hp.reg
  have hl := hp.log_pos
  have hc := hp.lower
  rw [Nat.cast_mul] at hc
  have e : localTol t η R δ * logSize T ^ 2 ≤
      density t η / 2 * ((tile t (M*R) a).card:ℝ) := by
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    rw [tile_card,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (mul_pos hp' hl).le (by norm_num)) hc 2) hd.le
    linarith
  have hb := (hp.fill_bounds ((mem_refine hR).mp ha)).1
  linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (tile t (M*R) a).card),
    (abs_le.mp h.mass).1]

theorem batch_late (r : Root t) (hη : regular η) (hR : 0 < R) (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, ∀ M : ℕ, 0 < M → Plate t η T (R*(M*R)) →
      ∀ a ∈ fine t η T R (M*R), ∃ A : Finset Bin, Batch t η T R M δ a A := by
  let C := pitch t η ^ 2 + (R:ℝ)^2*2
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [thin_sites C (localTol t η R δ) hC (localTol_pos r hη hR hδ)] with T h
  intro M hM hp a ha
  have hf := hp.fill_bounds ((mem_refine hR).mp ha)
  have h₁ : ((children M a).card:ℝ) ≤ C * (logSize T)^2 := by
    have e₁ : M ≤ R*(M*R) := le_trans (Nat.le_mul_of_pos_right _ hR) (Nat.le_mul_of_pos_left _ hR)
    have e₂ := (Nat.cast_le (α := ℝ) |>.mpr e₁).trans hp.upper
    rw [children_card,Nat.cast_mul,← sq]
    apply (pow_le_pow_left₀ (by positivity) e₂ 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  have h₂ (b : Bin) (_ : b ∈ children M a) : ((tile t R b).card:ℝ) ≤ C := by
    rw [tile_card]
    push_cast
    unfold C
    rw [sq (R:ℝ)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h₃ (b : Bin) (hb : b ∈ children M a) (u : Expo) (hu : u ∈ tile t R b) :
      ‖unitVec u‖ ≤ (T:ℝ) :=
    hp.phys u (hp.support (fine_sub hR (Nat.mul_pos hM hR) ha
      (tile_sub_parent t hM hR hb hu)))
  obtain ⟨A,hA,he⟩ := h Bin (children M a) (tile t R) _
    ((density_pos r hη).le.trans hf.1) hf.2 h₁ h₂ h₃
  refine ⟨A,hA,fun ξ => ?_⟩
  rw [tile_mul t hM hR,wave,wave,deck,deck,sum_biUnion (tile_disjoint _ hR A),
    sum_biUnion (tile_disjoint _ hR _)]
  exact he ξ

end Tiles

end
end Quartic5.Fejer

end

section

/-! Transfer uniform exponential-sum estimates to continuous observations on the
dual torus. Mathlib's density theorem for the complex trigonometric polynomials
on a finite product of unit circles applies directly. -/
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Fejer

variable {t η : ℝ}

private def leftProduct (v : Quad) : Quad →+ Quad where
  toFun := prod v
  map_zero' := by simpa using prod_sub v 0 0
  map_add' x y := by
    have h := prod_sub v (x+y) y
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm

private def transposeFreq (v : Quad) (ξ : Torus) : Torus :=
  fun i => pairing ξ (prod v (axisVec i))

private lemma transpose_chi (r : Root t) (v : Quad) (u : Expo) (ξ : Torus) :
    chi (r.frame.model.op u ξ) v = chi (transposeFreq v ξ) (unitVec u) := by
  have he := congrArg (pairing ξ) (congrArg (leftProduct v) (entries_expand (unitVec u)))
  simp only [map_sum,map_zsmul] at he
  rw [r.chi_act,act_apply,prod_comm,chi_apply,chi_apply,pairing_apply _ (unitVec u)]
  exact congrArg (fun y : AddCircle (1:ℝ) => (AddCircle.toCircle y : ℂ)) he.symm

private lemma monomial (n : Coord → ℤ) (ξ : Torus) :
    UnitAddTorus.mFourier n ξ = chi ξ (n 0,n 1,n 2,n 3) := by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,Fin.prod_univ_four,
    fourier_apply,chi_apply,pairing_coord,AddCircle.toCircle_add,Circle.coe_mul]

private def discrepancy (r : Root t) (η : ℝ) (U : ℕ → Finset Expo) (ν : ℕ → Expo → ℝ)
    (T : ℕ) (ξ : Torus) (F : C(Torus,ℂ)) :=
  (𝔼 u ∈ U T, F (r.frame.model.op u ξ)) -
    ∑ u ∈ gridSupport t η T, (ν T u:ℂ)*F (r.frame.model.op u ξ)

private lemma discrepancy_add (r : Root t) (η : ℝ) (U : ℕ → Finset Expo) (ν : ℕ → Expo → ℝ)
    (T : ℕ) (ξ : Torus) (F G : C(Torus,ℂ)) :
    discrepancy r η U ν T ξ (F+G) =
      discrepancy r η U ν T ξ F + discrepancy r η U ν T ξ G := by
  simp only [discrepancy,ContinuousMap.add_apply,expect_add_distrib,mul_add,sum_add_distrib]
  ring

private lemma discrepancy_smul (r : Root t) (η : ℝ) (U : ℕ → Finset Expo) (ν : ℕ → Expo → ℝ)
    (T : ℕ) (ξ : Torus) (F : C(Torus,ℂ)) (c : ℂ) :
    discrepancy r η U ν T ξ (c • F) = c * discrepancy r η U ν T ξ F := by
  simp only [discrepancy,ContinuousMap.smul_apply,smul_eq_mul,mul_sub,mul_expect,mul_sum,
    mul_left_comm c (↑(ν T _))]

private lemma discrepancy_bound (r : Root t) (η : ℝ) (U : ℕ → Finset Expo) (ν : ℕ → Expo → ℝ)
    (T : ℕ) (ξ : Torus) (F : C(Torus,ℂ))
    (hu : (U T).Nonempty) (hn : ∀ u ∈ gridSupport t η T, 0 ≤ ν T u)
    (hm : ∑ u ∈ gridSupport t η T, ν T u = 1) :
    ‖discrepancy r η U ν T ξ F‖ ≤ 2*‖F‖ := by
  rw [discrepancy,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_expect_le_avg _ _).trans (expect_le hu fun _ _ => F.norm_coe_le_norm _)
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ u ∈ gridSupport t η T, ν T u * ‖F‖ := by
        refine sum_le_sum fun u h => ?_
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hn u h)]
        exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (hn u h)
      _ = ‖F‖ := by rw [← sum_mul,hm,one_mul]

private lemma polynomial_signal (r : Root t) (U : ℕ → Finset Expo) (ν : ℕ → Expo → ℝ)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∀ ξ : Torus,
      ‖(𝔼 u ∈ U T, chi ξ (unitVec u)) -
        ∑ u ∈ gridSupport t η T, (ν T u:ℂ)*chi ξ (unitVec u)‖ ≤ ε)
    (F : C(Torus,ℂ)) (hF : F ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d:=Coord)))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∀ ξ : Torus, ‖discrepancy r η U ν T ξ F‖ ≤ ε := by
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n,rfl⟩ := h
    intro ε hε
    filter_upwards [hw ε hε] with T hT ξ
    simp only [discrepancy,monomial,transpose_chi]
    exact hT _
  | zero =>
    intro ε hε
    exact Eventually.of_forall fun T ξ => by simpa [discrepancy] using hε.le
  | add F G _ _ hf hg =>
    intro ε hε
    filter_upwards [hf _ (half_pos hε),hg _ (half_pos hε)] with T h₁ h₂ ξ
    rw [discrepancy_add]
    exact (norm_add_le _ _).trans ((add_le_add (h₁ ξ) (h₂ ξ)).trans_eq (add_halves _))
  | smul c F _ hf =>
    intro ε hε
    have hc : 0 < ‖c‖+1 := by positivity
    filter_upwards [hf _ (div_pos hε hc)] with T hT ξ
    rw [discrepancy_smul,norm_mul]
    refine le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (hT ξ) (norm_nonneg _) hc.le) ?_
    exact (mul_div_cancel₀ ε hc.ne').le

private lemma continuous_signal (r : Root t) (U : ℕ → Finset Expo) (ν : ℕ → Expo → ℝ)
    (hU : ∀ᶠ T : ℕ in atTop, (U T).Nonempty)
    (hn : ∀ᶠ T : ℕ in atTop, ∀ u ∈ gridSupport t η T, 0 ≤ ν T u)
    (h1 : ∀ᶠ T : ℕ in atTop, ∑ u ∈ gridSupport t η T, ν T u = 1)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∀ ξ : Torus,
      ‖(𝔼 u ∈ U T, chi ξ (unitVec u)) -
        ∑ u ∈ gridSupport t η T, (ν T u:ℂ)*chi ξ (unitVec u)‖ ≤ ε)
    (F : C(Torus,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ ξ : Torus, ‖discrepancy r η U ν T ξ F‖ ≤ ε := by
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (UnitAddTorus.span_mFourier_closure_eq_top (d := Coord))
  obtain ⟨P,hP,hnear⟩ := Metric.mem_closure_iff.mp (hd F) (ε/4) (by positivity)
  rw [dist_eq_norm] at hnear
  filter_upwards [hU,hn,h1,polynomial_signal r U ν hw P hP _ (half_pos hε)]
    with T hu hv hsum hp ξ
  have hs := discrepancy_bound r η U ν T ξ (F-P) hu hv hsum
  have he := discrepancy_add r η U ν T ξ (F-P) P
  rw [sub_add_cancel] at he
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hs (hp ξ)).trans (by linarith only [hnear]))

theorem Root.signal_of_waves (r : Root t) (hη : regular η)
    (U : ℕ → Finset Expo) (ν : ℕ → Expo → ℝ)
    (hU : ∀ᶠ T : ℕ in atTop, (U T).Nonempty)
    (hn : ∀ᶠ T : ℕ in atTop, ∀ u ∈ gridSupport t η T, 0 ≤ ν T u)
    (h1 : ∀ᶠ T : ℕ in atTop, ∑ u ∈ gridSupport t η T, ν T u = 1)
    (hb : ∀ᶠ T : ℕ in atTop, ∀ u ∈ gridSupport t η T, (1-η)*ν T u ≤ gridMass t η T u)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∀ ξ : Torus,
      ‖(𝔼 u ∈ U T, chi ξ (unitVec u)) -
        ∑ u ∈ gridSupport t η T, (ν T u:ℂ)*chi ξ (unitVec u)‖ ≤ ε) :
    PrimarySignal r η U := by
  intro D hD hpos ε hε
  let F : C(Torus,ℂ) := ⟨fun ξ => (D ξ : ℂ),Complex.continuous_ofReal.comp hD⟩
  filter_upwards [continuous_signal r U ν hU hn h1 hw F hε,hb] with T ht h ξ
  have hh := (Complex.re_le_norm _).trans (ht ξ)
  simp only [discrepancy,Complex.sub_re,Complex.re_expect,Complex.re_sum,F,
    ContinuousMap.coe_mk,Complex.ofReal_re,Complex.re_ofReal_mul] at hh
  have hr := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-η by linarith only [hη.1,hη.2])
  have hm := sum_le_sum (s := gridSupport t η T) (fun u hu =>
    mul_le_mul_of_nonneg_right (h u hu) (hpos (r.frame.model.op u ξ)))
  simp only [mul_assoc,← mul_sum] at hm
  linarith only [hm,hr,mul_nonneg hη.1.le hε.le]

end Quartic5.Fejer

end
end
