import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Common
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Operators
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Lattice

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [CommRing K]

theorem cor_add (K : Type) [CommRing K] (a b : L) :
    cor K (a + b) = cor K a + cor K b := by
  apply Prod.ext
  · funext i
    simp [cor, cart]
  · simp [cor, cart]

theorem cor_neg (K : Type) [CommRing K] (a : L) :
    cor K (-a) = -cor K a := by
  apply Prod.ext
  · funext i
    simp [cor, cart]
  · simp [cor, cart]

theorem charge_add_left (a b : L) (h : I → K) :
    charge (a + b) h = charge a h + charge b h := by
  simp [charge, ip_add_left, add_mul, Finset.sum_add_distrib]

theorem charge_neg_left (a : L) (h : I → K) :
    charge (-a) h = -charge a h := by
  simp [charge, ip_neg_left, Finset.sum_neg_distrib]

theorem charge_cor (K : Type) [CommRing K] (a b : L) :
    charge a (cor K b).1 = (ip a b : K) := by
  let f : L →+ ℤ := ⟨⟨ip a, ip_zero_right a⟩, ip_add_right a⟩
  have hb : ∑ i, b i • e i = b := by
    funext j
    simp [Finset.sum_apply, e]
  have hip := congrArg f hb
  rw [map_sum] at hip
  change ∑ i, ip a (b i • e i) = ip a b at hip
  simp_rw [ip_smul_right] at hip
  rw [← hip]
  simp [charge, cor, cart, Int.cast_sum, mul_comm]

theorem torOp_cart (h g : I → K) : torOp h (cart g) = 0 := by
  apply Prod.ext
  · rfl
  · funext b
    simp [torOp, cart]

theorem torOp_rv (h : I → K) (a : L) :
    torOp h (rv K a) = charge a h • rv K a := by
  apply Prod.ext
  · simp [torOp, rv]
  · funext b
    by_cases he : b.val = a <;> simp [torOp, rv, he]

theorem rootOp_cart (a : L) (h : I → K) :
    rootOp K a (cart h) = (-charge a h) • rv K a := by
  apply space_ext
  · intro i
    change -(coord (cart h) (-a) * (a i : K)) = _
    simp [rv]
  · intro b hb
    rw [coord_rootOp _ _ hb, coord_smul, coord_rv _ _ hb, coord_cart]
    by_cases he : b = a <;> simp [he, cart]

theorem rootOp_cor (K : Type) [CommRing K] (a b : L) :
    rootOp K a (cor K b) = -(ip a b : K) • rv K a := by
  rw [← charge_cor K a b]
  exact rootOp_cart a (cor K b).1

private theorem coord_rv_src (K : Type) [CommRing K] {b : L} (hb : Rt b) (c : L) :
    coord (rv K b) c = if c = b then 1 else 0 := by
  by_cases hc : Rt c
  · exact coord_rv K b hc
  · have hne : c ≠ b := fun h => hc (h.symm ▸ hb)
    rw [coord_not _ hc, ite_eq_right hne]

theorem rootOp_rv (K : Type) [CommRing K] {a b : L} (ha : Rt a) (hb : Rt b) :
    rootOp K a (rv K b) = (if b = -a then -cor K a
      else if Rt (a + b) then sign K a b • rv K (a + b) else 0) := by
  apply space_ext
  · intro i
    change -(coord (rv K b) (-a) * (a i : K)) = _
    rw [coord_rv K b (rt_neg ha)]
    by_cases he : b = -a
    · simp [he, cor, cart]
    · rw [ite_eq_right (Ne.symm he), ite_eq_right he]
      split <;> simp [rv]
  · intro c hc
    rw [coord_rootOp _ _ hc, coord_rv_src K hb]
    have hsub : c - a = b ↔ c = a + b := by rw [sub_eq_iff_eq_add, add_comm b]
    have hz : charge a (rv K b).1 = 0 := charge_zero a
    simp only [hz, neg_zero, ite_self, zero_add, hsub]
    by_cases he : c = a + b
    · have hs : Rt (a + b) := he ▸ hc
      have hn : b ≠ -a := by
        intro h
        apply rt_ne_zero hs
        rw [h, add_neg_cancel]
      rw [ite_eq_left he, ite_eq_right hn, ite_eq_left hs, coord_smul, coord_rv K _ hc,
        ite_eq_left he, hsub.mpr he]
    · rw [ite_eq_right he, mul_zero]
      split_ifs <;> simp [cor, coord_rv K _ hc, he]

end EFC
