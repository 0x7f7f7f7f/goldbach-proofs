import Conjectures.LanglandsBridges.HighestRootCommonFibres.SmallLinear
import Conjectures.LanglandsBridges.HighestRootCommonFibres.SmallWeights

noncomputable section
open scoped Classical
namespace HRC.Fund
open EIC
open ERL (F Intg intg_one intg_zero intg_sum intg_intCast)

variable {n : ℕ} {k : Type} [Field k] {r : L}

def proj (n : ℕ) (k : Type) [Field k] (r : L) : Space (F k) →ₗ[F k] X n k where
  toFun v j := sign (F k) (xi j) r * coord v (wt r j)
  map_add' _ _ := by funext j; simp [mul_add]
  map_smul' _ _ := by funext j; simp [mul_left_comm]

def dual (n : ℕ) (k : Type) [Field k] (r : L) : Space (F k) →ₗ[F k] X n k where
  toFun v j := sign (F k) (xi j) r * coord v (-wt r j)
  map_add' _ _ := by funext j; simp [mul_add]
  map_smul' _ _ := by funext j; simp [mul_left_comm]

def embed (n : ℕ) (k : Type) [Field k] (r : L) : X n k →ₗ[F k] Space (F k) where
  toFun w := ∑ j, (sign (F k) (xi j) r * w j) • rv (F k) (wt r j)
  map_add' _ _ := by simp [mul_add,add_smul,Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
    simp [mul_left_comm]

theorem proj_apply (r : L) (v : Space (F k)) (j : Fin n) :
    proj n k r v j = sign (F k) (xi j) r * coord v (wt r j) := rfl

theorem dual_apply (r : L) (v : Space (F k)) (j : Fin n) :
    dual n k r v j = sign (F k) (xi j) r * coord v (-wt r j) := rfl

theorem embed_apply (r : L) (w : X n k) :
    embed n k r w = ∑ j, (sign (F k) (xi j) r * w j) • rv (F k) (wt r j) := rfl

theorem embed_unit (k : Type) [Field k] (r : L) (j : Fin n) :
    embed n k r (unitV k j) = sign (F k) (xi j) r • rv (F k) (wt r j) := by
  simp [embed_apply,unitV,mul_ite,ite_smul]

theorem embed_at (hn : n = 2 ∨ n = 3) (hr : Block n r) (w : X n k) (j : Fin n) :
    coord (embed n k r w) (wt r j) = sign (F k) (xi j) r * w j := by
  rw [embed_apply,coord_sum]
  simp only [coord_smul,coord_rv _ _ (hr j),(wt_inj hn r).eq_iff,mul_ite,mul_zero,mul_one]
  simp

theorem ok_proj {v : Space (F k)} (hv : reg v) (hr : Block n r) : ok (proj n k r v) := by
  intro j
  rw [proj_apply,intg_sign_iff]
  exact hv.2 _ (hr j)

theorem ok_dual {v : Space (F k)} (hv : reg v) (hr : Block n r) : ok (dual n k r v) := by
  intro j
  rw [dual_apply,intg_sign_iff]
  exact hv.2 _ (rt_neg (hr j))

theorem reg_embed (hn : n = 2 ∨ n = 3) (hr : Block n r) (w : X n k) :
    reg (embed n k r w) ↔ ok w := by
  constructor
  · intro h j
    have he := h.2 _ (hr j)
    rwa [embed_at hn hr,intg_sign_iff] at he
  intro h
  constructor
  · intro l
    rw [embed_apply]
    simp only [Prod.fst_sum,Finset.sum_apply,Prod.smul_fst,rv,
      Pi.zero_apply,smul_zero,Finset.sum_const_zero]
    exact intg_zero
  · intro b hb
    rw [embed_apply,coord_sum]
    refine intg_sum _ fun j _ => ?_
    rw [coord_smul,coord_rv _ _ hb]
    by_cases he : b = wt r j
    · rw [ite_eq_left he,mul_one,intg_sign_iff]
      exact h j
    · rw [ite_eq_right he,mul_zero]
      exact intg_zero

end HRC.Fund
