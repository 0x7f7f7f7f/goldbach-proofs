import Conjectures.LanglandsBridges.HighestRootCommonFibres.SmallRow
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Scale

noncomputable section
open scoped Classical
namespace HRC.Fund
open EIC
open ERL (F O inc tau tau_ne)

variable {n : ℕ} {k : Type} [Field k] {r : L}

def factor (k : Type) [Field k] (i : Fin n) (r : L) : F k := tau k ^ (-ip (beta i) r)

theorem factor_ne (k : Type) [Field k] (i : Fin n) (r : L) : factor k i r ≠ 0 :=
  zpow_ne_zero _ (tau_ne k)

theorem factor_coord (hn : n = 2 ∨ n = 3) (k : Type) [Field k] (i j : Fin n) (r : L) :
    tau k ^ (-ip (beta i) (wt r j)) =
      factor k i r * (if j.val = 0 then (tau k)⁻¹ else 1) := by
  rw [factor,wt,ip_add_right,beta_xi hn,neg_add,zpow_add₀ (tau_ne k)]
  split <;> simp [mul_comm]

theorem proj_scale (hn : n = 2 ∨ n = 3) (i : Fin n) (r : L) (v : Space (F k)) :
    proj n k r (scale k (beta i) v) = factor k i r • diag (proj n k r v) := by
  funext j
  simp only [proj_apply,coord_scale,factor_coord hn,Pi.smul_apply,diag,smul_eq_mul]
  ring

theorem dual_scale (hn : n = 2 ∨ n = 3) (i : Fin n) (r : L) (v : Space (F k)) (w : X n k) :
    pair (dual n k r (scale k (beta i) v)) (diag w) =
      (factor k i r)⁻¹ * pair (dual n k r v) w := by
  rw [pair,pair,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [dual_apply,dual_apply,coord_scale,ip_neg_right,zpow_neg _ (-ip (beta i) (wt r j)),
    factor_coord hn,diag]
  split
  · field_simp [tau_ne,factor_ne]
  · simp only [mul_one,one_mul]
    ring

theorem embed_scale (hn : n = 2 ∨ n = 3) (i : Fin n) (hr : Block n r) (w : X n k) :
    scale k (beta i) (embed n k r w) = embed n k r (factor k i r • diag w) := by
  rw [embed_apply,embed_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,scale,tor_rv _ _ (hr j),ip_neg_left,factor_coord hn,smul_smul]
  simp only [Pi.smul_apply,smul_eq_mul,diag]
  congr 1
  ring

-- Remove the component reconstructed by the diagonal entries of the
-- restricted adjoint action. This formula also works when n is zero in k.
def rest (n : ℕ) (r : L) (v : Space (F k)) (l : I) : F k :=
  v.1 l - ∑ j : Fin n, charge (wt r j) v.1 * (xi j l : F k)

theorem rest_scale (n : ℕ) (r a : L) (v : Space (F k)) (l : I) :
    rest n r (scale k a v) l = rest n r v l := rfl

theorem rest_x (hn : n = 2 ∨ n = 3) (hr : Block n r) (a b : Fin n) (t : F k)
    (v : Space (F k)) (l : I) : rest n r (x (Aroot a b) t v) l = rest n r v l := by
  let c := -(t * coord v (-Aroot a b))
  have he : (x (Aroot a b) t v).1 = v.1 + c • (cor (F k) (Aroot a b)).1 := by
    funext s
    simp [x_apply,c,rootOp,rv,cor,cart]
    ring
  rw [rest,rest,he]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,charge_add,charge_smul,charge_cor,
    wt_ar hn hr,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,add_mul,mul_sub,
    sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp [mul_ite,ite_mul,cor,cart,Aroot]
  ring

end HRC.Fund
