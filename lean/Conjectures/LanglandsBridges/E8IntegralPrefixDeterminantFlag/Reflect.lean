import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Exchange
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Plane
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Minor

noncomputable section
namespace Flag8.Lab
open Matrix EIC
variable {l : Lab} {K : Type} [Field K] {a b d : L} {w : Dim → J}

def weight (a b : L) (v : K) := if ip a b = -1 then v * sign K a b else 1

theorem x_reflect {u v : K} (he : v*u = -1) (ha : Rt a) (hb : Rt b)
    (hi : ip a b = -1 ∨ ip a b = 0) :
    x a v (rv K b) = weight a b v • x (-a) u (rv K (EIC.refl a b)) := by
  rcases hi with hi|hi
  · have hc := (rt_add_iff ha hb).mpr hi
    have hs : ip (-a) (a+b) = -1 := by rw [ip_neg_left,ip_add_right,ip_self ha,hi]; omega
    have hmul : (v * sign K a b) * (u * sign K (-a) (a+b)) = 1 := by
      rw [mul_mul_mul_comm,he,sign_mul_neg_add K ha,neg_mul_neg,one_mul]
    rw [x_raise ha hb hi,weight,ite_eq_left hi,EIC.refl,hi,neg_one_smul,sub_neg_eq_add,add_comm b,
      x_raise (rt_neg ha) hc hs,neg_add_cancel_left,smul_add,smul_smul,hmul,
      one_smul,add_comm]
  have hs : ip (-a) b = 0 := by rw [ip_neg_left,hi,neg_zero]
  rw [weight,hi,ite_eq_right (by decide),one_smul,EIC.refl,hi,zero_smul,sub_zero,
    x_stay ha hb (le_of_eq hi.symm),x_stay (rt_neg ha) hb (le_of_eq hs.symm)]

theorem col_vector (hw : l.plane d w) (i : Dim) :
    (pick w : Frame K).col i = l.read (rv K (l.root (w i))) := by
  rw [pick_col]
  funext j
  simp only [Pi.single_apply,l.read_rv (hw.rt i),← l.eq_j_iff (hw.rt i) j,hw.j_eq]

theorem reflect_matrix (h : l.Layer d w) (ha : Rt a) (had : ip a d = 1)
    {u v : K} (he : v*u = -1) :
    l.X a v * pick (K:=K) w =
      l.X (-a) u * pick (K:=K) (l.reflectSlots a w) * diagonal (fun i => weight a (l.root (w i)) v) := by
  let w' := l.reflectSlots a w
  have hw' := (h.reflected ha).basis
  have hc (i : Dim) : (l.X a v * pick (K:=K) w : Frame K).col i =
      weight a (l.root (w i)) v • (l.X (-a) u * pick (K:=K) w' : Frame K).col i := by
    rw [col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,col_vector h.basis,col_vector hw',
      l.X_apply ha,l.X_apply (rt_neg ha),x_reflect he ha (h.basis.rt i) (h.level ha had i),map_smul]
    have hr : l.root (w' i) = EIC.refl a (l.root (w i)) :=
      l.root_j (rt_refl ha (h.basis.rt i))
    rw [hr]
  ext j i
  have hh := congrFun (hc i) j
  rw [Pi.smul_apply,smul_eq_mul,mul_comm] at hh
  rw [mul_diagonal]
  exact hh

end Flag8.Lab
