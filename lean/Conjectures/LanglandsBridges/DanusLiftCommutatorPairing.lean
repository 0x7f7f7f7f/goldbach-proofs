import Mathlib
open scoped commutatorElement

set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.DanusLiftCommutatorPairing : (by
  classical
  exact
    ∀ (A E G : Type) [CommGroup A] [Group E] [Group G]
      (p : E →* G) (r : A →* G),
      p.ker ≤ Subgroup.center E →
      (∀ x, ∃ u, p u = r x) →
      ∃! z : A → A → E,
        (∀ x y u v, p u = r x → p v = r y → z x y = u*v*u⁻¹*v⁻¹) ∧
        (∀ x y, z x y ∈ p.ker) ∧
        (∀ x, z x x = 1) ∧
        (∀ x y t, z (x*y) t = z x t * z y t ∧ z t (x*y) = z t x * z t y) ∧
        ((∀ x y, z x y = 1) ↔
          (∀ u v, p u ∈ r.range → p v ∈ r.range → Commute u v))) := by
  classical
  intro A E G _ _ _ p r hc h
  choose s hs using h
  let z (x y : A) := ⁅s x,s y⁆
  have cen (a : E) (ha : p a = 1) (b : E) : b*a = a*b :=
    Subgroup.mem_center_iff.mp (hc (show a ∈ p.ker from ha)) b
  have val (x y : A) (u v : E) (hu : p u = r x) (hv : p v = r y) : z x y = ⁅u,v⁆ := by
    have h1 : ⁅(s x)⁻¹*u,v⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
      (cen ((s x)⁻¹*u) (by rw [map_mul,map_inv,hs,hu,inv_mul_cancel]) v).symm
    have h2 : ⁅s x,(s y)⁻¹*v⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
      (cen ((s y)⁻¹*v) (by rw [map_mul,map_inv,hs,hv,inv_mul_cancel]) _)
    rw [← mul_inv_cancel_left (s x) u,commutatorElement_mul_left_eq_conj_mul,h1,mul_one,mul_inv_cancel,one_mul]
    rw [← mul_inv_cancel_left (s y) v,commutatorElement_mul_right_eq_mul_conj,h2,mul_one,mul_inv_cancel_right]
  have ker (x y : A) : z x y ∈ p.ker := by
    change p ⁅s x,s y⁆ = 1
    rw [map_commutatorElement,hs,hs,commutatorElement_eq_one_iff_mul_comm,← map_mul,← map_mul,mul_comm x y]
  refine ⟨z,⟨val,ker,fun x => commutatorElement_eq_one_iff_mul_comm.mpr rfl,?_,?_⟩,?_⟩
  · intro x y t
    have hp : p (s x*s y) = r (x*y) := by rw [map_mul,map_mul,hs,hs]
    constructor
    · rw [val _ _ _ _ hp (hs t),commutatorElement_mul_left_eq_conj_mul]
      change s x * z y t * (s x)⁻¹ * z x t = _
      rw [cen _ (ker y t),mul_inv_cancel_right,cen _ (ker x t)]
    · rw [val _ _ _ _ (hs t) hp,commutatorElement_mul_right_eq_mul_conj, mul_assoc (⁅s t,s x⁆)]
      change z t x * (s x * z t y) * (s x)⁻¹ = _
      rw [cen _ (ker t y),← mul_assoc,mul_inv_cancel_right]
  · constructor
    · rintro hz u v ⟨x,hx⟩ ⟨y,hy⟩
      exact commutatorElement_eq_one_iff_commute.mp ((val x y u v hx.symm hy.symm).symm.trans (hz x y))
    · exact fun h x y => commutatorElement_eq_one_iff_commute.mpr (h _ _ ⟨x,(hs x).symm⟩ ⟨y,(hs y).symm⟩)
  · intro w hw
    funext x y
    exact hw.1 x y _ _ (hs x) (hs y)
