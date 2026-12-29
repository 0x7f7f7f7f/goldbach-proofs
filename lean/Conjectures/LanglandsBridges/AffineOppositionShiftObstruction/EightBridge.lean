import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.EightSigns
import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.EightOrder

noncomputable section
namespace Shift.Eight
open EIC Matrix

variable {F : Type} [Field F] {a : Fin 120 → L}

theorem x_auto (h₂ : IsUnit (2 : F)) {b : L} (hb : Rt b) (t : F) :
    Auto (x b t) (x b (-t)) where
  inv v := by rw [← mul_apply_eq_comp,x_add b hb,add_neg_cancel,x_zero]; rfl
  rev v := by rw [← mul_apply_eq_comp,x_add b hb,neg_add_cancel,x_zero]; rfl
  br v w := LinearMap.congr_fun (x_ad_of_unit h₂ hb t v) w

def Lifts (ha : ECO.Good 5 a) (M : Matrix J J F) :=
  ∃ g h : Op F, Auto g h ∧ ∀ v, ECO.eightBridge ha F (M.mulVec v) =
    g (ECO.eightBridge ha F v)

theorem step_lifts (ha : ECO.Good 5 a) (h₂ : IsUnit (2 : F)) (u : Bool × Fin 120 × F) :
    Lifts ha (signed a 5 u) := by
  rcases u with ⟨_ | _,i,t⟩
  · exact ⟨_,_,x_auto h₂ (rt_neg (ECO.rt_eight ha i)) t,neg_bridge ha i t⟩
  · exact ⟨_,_,x_auto h₂ (ECO.rt_eight ha i) t,ECO.eightBridge_step ha i t⟩

theorem word_lifts (ha : ECO.Good 5 a) (h₂ : IsUnit (2 : F))
    (l : List (Bool × Fin 120 × F)) : Lifts ha (l.map (signed a 5)).prod := by
  induction l with
  | nil =>
    exact ⟨1,1,⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩,fun v => by simp⟩
  | cons t l ih =>
    obtain ⟨g,h,hg,eg⟩ := step_lifts ha h₂ t
    obtain ⟨u,w,hu,eu⟩ := ih
    refine ⟨_,_,hg.mul hu,fun v => ?_⟩
    rw [List.map_cons,List.prod_cons,← mulVec_mulVec,eg,eu,mul_apply_eq_comp]

def read (a : Fin 120 → L) (v : Space F) : J → F :=
  Sum.elim v.1 (fun j => coord v (ECO.root a (.inr j)))

theorem read_bridge (ha : ECO.Good 5 a) (v : J → F) : read a (ECO.eightBridge ha F v) = v := by
  funext j
  cases j with
  | inl _ => rfl
  | inr j => exact ECO.eightBridge_coord ha v j

theorem bridge_read (ha : ECO.Good 5 a) (v : Space F) : ECO.eightBridge ha F (read a v) = v := by
  refine space_ext (fun _ => rfl) ?_
  intro b hb
  obtain ⟨j,rfl⟩ := root_slot ha hb
  rw [ECO.eightBridge_coord]
  rfl

def dual (a : Fin 120 → L) (y : J → F) : Dual F where
  toFun v := y ⬝ᵥ read a v
  map_add' v w := by
    have hr : read a (v+w) = read a v + read a w := by
      funext j
      cases j <;> simp [read]
    rw [hr,dotProduct_add]
  map_smul' t v := by
    have hr : read a (t • v) = t • read a v := by
      funext j
      cases j <;> simp [read]
    rw [hr,dotProduct_smul]
    rfl

theorem dual_bridge (ha : ECO.Good 5 a) (y : J → F) (M : Matrix J J F)
    (g : Op F) (hg : ∀ v, ECO.eightBridge ha F (M.mulVec v) = g (ECO.eightBridge ha F v))
    (v : Space F) : dual a y (g v) = dual a (vecMul y M) v := by
  change y ⬝ᵥ read a (g v) = (vecMul y M) ⬝ᵥ read a v
  have h := hg (read a v)
  rw [bridge_read] at h
  rw [← h,read_bridge,dotProduct_mulVec]

theorem dual_root (ha : ECO.Good 5 a) (y : J → F) (j : Bool × Fin 120) :
    dual a y (rv F (ECO.root a (.inr j))) = y (.inr j) := by
  rw [← ECO.eightBridge_root ha F j]
  change y ⬝ᵥ read a (ECO.eightBridge ha F (Pi.single (.inr j) 1)) = _
  rw [read_bridge,dotProduct_single,mul_one]

variable {k : Type} [Field k]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem initial (ha : ECO.Good 5 a) {d : ℤ} {y : J → K k}
    (hy : Generic 30 d (fun i => ht (ECO.root a i)) y) :
    ∃ u, Initial d (dual a y) u := by
  obtain ⟨b,hb,hg⟩ := hy
  refine ⟨dual a b,?_⟩
  constructor
  · intro q v c hv
    change Gr 30 (d+q) (y ⬝ᵥ read a v) (b ⬝ᵥ read a c)
    unfold dotProduct
    apply Gr.sum
    intro i _
    have hr : Gr 30 (q + ht (ECO.root a i)) (read a v i) (read a c i) := by
      cases i with
      | inl i =>
        rw [ECO.root_cart,show ht 0 = 0 by simp [ht],add_zero]
        exact hv.h i
      | inr j => exact hv.r _ (ECO.root_eight ha j)
    exact (hb i).mulEq hr (by decide) (by dsimp only; omega)
  · intro u hu hs
    obtain ⟨j,rfl⟩ := root_slot ha hu
    rw [dual_root ha]
    exact (hg _).mpr hs

theorem heights (ha : ECO.Good 5 a) (hwt : ∀ i, ECO.wt a i < 30) : Heights := by
  intro u hu
  obtain ⟨⟨s,i⟩,rfl⟩ := root_slot ha hu
  have hi := ECO.ht_pos ha i
  have hw := ECO.ht_wt ha i
  have hm := hwt i
  change -30 < ECO.ht _ ∧ ECO.ht _ < 30 ∧ ECO.ht _ ≠ 0
  cases s <;> simp only [ECO.root_neg,ECO.root_pos,ECO.ht_neg] <;> omega

theorem no_shift [CharP k 5] [CharP (K k) 5] (ha : ECO.Good 5 a)
    (hwt : ∀ i, ECO.wt a i < 30)
    (y : J → K k) (hy : Generic 30 1 (fun i => ht (ECO.root a i)) y)
    (l : List (Bool × Fin 120 × K k)) (d : ℤ) (hd : d % 30 = 29)
    (hz : Generic 30 d (fun i => ht (ECO.root a i)) (vecMul y (l.map (signed a 5)).prod)) :
    False := by
  have h₂ : IsUnit (2 : K k) := by
    rw [isUnit_iff_ne_zero,Ne,← Nat.cast_ofNat,CharP.cast_eq_zero_iff (K k) 5]
    decide
  obtain ⟨u,hu⟩ := initial ha hy
  obtain ⟨w,hw⟩ := initial ha hz
  obtain ⟨g,h,hg,he⟩ := word_lifts ha h₂ l
  exact obstruction (heights ha hwt) hg hu hw (by decide) hd (dual_bridge ha y _ g he)

end Shift.Eight
