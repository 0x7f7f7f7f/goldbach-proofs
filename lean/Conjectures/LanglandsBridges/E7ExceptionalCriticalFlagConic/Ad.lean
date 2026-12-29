import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Operators
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.FiniteRoots

noncomputable section
open scoped Classical
namespace EFC

noncomputable instance rootFintype : Fintype Root := Fintype.ofFinite Root

variable {K : Type} [CommRing K]

def ad (v : Space K) : Op K :=
  torOp v.1 + ∑ b : Root, v.2 b • rootOp K b.val

@[simp] theorem torOp_zero (K : Type) [CommRing K] : torOp (0 : I → K) = 0 := by
  ext v <;> simp [torOp]

theorem torOp_add (h h' : I → K) : torOp (h+h') = torOp h + torOp h' := by
  ext v <;> simp [torOp, add_mul]

theorem torOp_smul (t : K) (h : I → K) : torOp (t • h) = t • torOp h := by
  ext v <;> simp [torOp, mul_assoc]

@[simp] theorem ad_zero (K : Type) [CommRing K] : ad (0 : Space K) = 0 := by
  simp [ad]

@[simp] theorem ad_add (u v : Space K) : ad (u+v) = ad u + ad v := by
  simp only [ad, Prod.fst_add, Prod.snd_add, Pi.add_apply, torOp_add, add_smul,
    Finset.sum_add_distrib]
  abel

@[simp] theorem ad_smul (t : K) (v : Space K) : ad (t • v) = t • ad v := by
  simp only [ad, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, torOp_smul, smul_add,
    Finset.smul_sum, smul_eq_mul, mul_smul]

theorem ad_neg (v : Space K) : ad (-v) = -ad v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ad_add, neg_add_cancel, ad_zero]

theorem ad_sub (u v : Space K) : ad (u-v) = ad u - ad v := by
  rw [sub_eq_add_neg, ad_add, ad_neg, sub_eq_add_neg]

theorem ad_sum {α : Type} (s : Finset α) (f : α → Space K) :
    ad (∑ i ∈ s, f i) = ∑ i ∈ s, ad (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ad_add, ih]

theorem ad_cart (h : I → K) : ad (cart h) = torOp h := by simp [ad, cart]

theorem ad_rv (K : Type) [CommRing K] {a : L} (ha : Rt a) : ad (rv K a) = rootOp K a := by
  classical
  rw [ad, Finset.sum_eq_single (⟨a,ha⟩ : Root)]
  · simp [rv]
  · intro b _ h
    have hb : b.val ≠ a := fun h' => h (Subtype.ext h')
    simp [rv,hb]
  · simp

theorem space_decomp (v : Space K) :
    v = cart v.1 + ∑ b : Root, v.2 b • rv K b.val := by
  classical
  apply space_ext
  · intro i
    simp [cart, Prod.fst_sum, rv]
  · intro a ha
    rw [coord_add, coord_cart, coord_sum, zero_add, Finset.sum_eq_single (⟨a,ha⟩ : Root)]
    · rw [coord_smul, coord_rv _ _ ha, ite_eq_left rfl, mul_one, coord_rt _ ha]
    · intro b _ hb
      rw [coord_smul, coord_rv _ _ ha, ite_eq_right (fun h => hb (Subtype.ext h.symm)), mul_zero]
    · simp

theorem op_ext {A B : Op K} (h : ∀ u, A (cart u) = B (cart u))
    (g : ∀ a : L, Rt a → A (rv K a) = B (rv K a)) : A = B := by
  apply LinearMap.ext
  intro v
  rw [space_decomp v, map_add, map_add, h, map_sum, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul, map_smul, g b.val b.property]

end EFC
