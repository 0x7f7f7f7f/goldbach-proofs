import Conjectures.LanglandsBridges.HighestRootCommonFibres.SmallTrack
import Conjectures.LanglandsBridges.HighestRootCommonFibres.LatticeOps

noncomputable section
open scoped Classical
namespace HRC.Fund
open EIC
open ERL (F Intg intg_sum intg_intCast)

variable {n : ℕ} {k : Type} [Field k] {r : L} {v v' : Space (F k)}

-- Restrict the bracket to a fundamental block. Its matrix entries record
-- the subsystem root coordinates and the charges on the Cartan subspace.
def restrict (n : ℕ) (r : L) (v : Space (F k)) (w : X n k) :=
  proj n k r (ad v (embed n k r w))

def Tests (n : ℕ) (r : L) (v : Space (F k)) : Prop :=
  ∀ w : X n k, ok w → ok (restrict n r v w)

theorem test_of_reg (hv : reg v) (hr : Block n r) : Tests n r v := by
  intro w hw
  apply ok_proj _ hr
  rw [embed_apply,map_sum]
  apply reg.sum
  intro j _
  rw [map_smul,ad_rv_right _ (hr j)]
  exact reg.smul ((intg_sign_iff _ _ _).mpr (hw j)) (hv.rootOp _).neg

theorem Track.restrict_eq {i : Fin n} {d : ℕ} {g : Op (F k)} {f : X n k → X n k}
    (h : Track i d g f) (hr : Block n r) (v : Space (F k)) (w : X n k) :
    restrict n r (g v) (f w) = f (restrict n r v w) := by
  have hb := LinearMap.congr_fun (h.bracket v) (embed n k r w)
  rw [mul_apply_eq_comp,mul_apply_eq_comp,h.emb r hr] at hb
  have hp := congrArg (proj n k r) hb
  rw [h.pos r hr] at hp
  simp only [map_smul] at hp
  exact (smul_right_inj (pow_ne_zero d (factor_ne k i r))).mp hp.symm

theorem Tests.entry (ht : Tests n r v) (hr : Block n r) (a b : Fin n) :
    Intg ((if wt r a = wt r b then -charge (wt r b) v.1 else 0) +
      sign (F k) (wt r b) (wt r a - wt r b) * coord v (wt r a - wt r b)) := by
  have h := ht (unitV k b) (unit_ok k b) a
  rw [restrict,proj_apply,intg_sign_iff,embed_unit,map_smul,ad_rv_right _ (hr b),
    coord_smul,intg_sign_iff,coord_neg,coord_rootOp _ _ (hr a)] at h
  simpa only [neg_neg] using h.neg

theorem Tests.charge_int (ht : Tests n r v) (hr : Block n r) (a : Fin n) :
    Intg (charge (wt r a) v.1) := by
  have h := ht.entry hr a a
  rw [ite_eq_left rfl,sub_self,coord_not _ (show ¬ Rt 0 from fun hz => rt_ne_zero hz rfl),
    mul_zero,add_zero] at h
  simpa only [neg_neg] using h.neg

theorem Tests.coord_int (ht : Tests n r v) (hr : Block n r) (hn : n = 2 ∨ n = 3)
    {a b : Fin n} (hab : a ≠ b) : Intg (coord v (Aroot a b)) := by
  have h := ht.entry hr a b
  rwa [ite_eq_right ((wt_inj hn r).ne hab),zero_add,intg_sign_iff,wt_sub] at h

theorem Tests.sum_int (ht : Tests n r v) (hr : Block n r) (l : I) :
    Intg (∑ j : Fin n, charge (wt r j) v.1 * (xi j l : F k)) :=
  intg_sum _ fun j _ => (ht.charge_int hr j).mul (intg_intCast _)

theorem recover (hv : reg v) (hr : Block n r) (ht : Tests n r v')
    (he : ∀ l, rest n r v l = rest n r v' l) (l : I) : Intg (v'.1 l) := by
  have h : Intg (rest n r v l) := (hv.1 l).sub ((test_of_reg hv hr).sum_int hr l)
  rw [he,rest] at h
  simpa only [sub_add_cancel] using h.add (ht.sum_int hr l)

end HRC.Fund
