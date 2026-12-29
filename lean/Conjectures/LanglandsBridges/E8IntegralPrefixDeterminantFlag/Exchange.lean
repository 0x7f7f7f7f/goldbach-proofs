import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Words

noncomputable section
namespace Flag8.Lab
open EIC Matrix
variable {K : Type} [Field K] {a b : L}

theorem x_cartan (a d : L) (t : K) :
    x a t (cor K d) = cor K d + (t * -(ip a d : K)) • rv K a := by
  rw [x_apply,rootOp_cor,smul_smul]
  simp only [cor,coord_cart,zero_smul,smul_zero,add_zero]

theorem x_raise (ha : Rt a) (hb : Rt b) (hi : ip a b = -1) (t : K) :
    x a t (rv K b) = rv K b + (t * sign K a b) • rv K (a+b) := by
  have hn : b ≠ -a := by intro h; rw [h,ip_neg_right,ip_self ha] at hi; omega
  rw [x_apply,rootOp_rv K ha hb,ite_eq_right hn,ite_eq_left ((rt_add_iff ha hb).mpr hi),
    coord_rv K b (rt_neg ha),ite_eq_right (Ne.symm hn),zero_smul,smul_zero,add_zero,smul_smul]

theorem x_stay (ha : Rt a) (hb : Rt b) (hi : 0 ≤ ip a b) (t : K) :
    x a t (rv K b) = rv K b := by
  have hn : b ≠ -a := by intro h; rw [h,ip_neg_right,ip_self ha] at hi; omega
  have hs : ¬Rt (a+b) := by rw [rt_add_iff ha hb]; omega
  rw [x_apply,rootOp_rv K ha hb,ite_eq_right hn,ite_eq_right hs,coord_rv K b (rt_neg ha),
    ite_eq_right (Ne.symm hn),zero_smul,smul_zero,smul_zero,add_zero,add_zero]

theorem exchange (l : Lab) [CharP K 3] (ha : Rt a) (hb : Rt b) (hc : Rt (a+b))
    (d : L) (hda : ip a d = 0) (hdb : ip b d = 1) (s t : K) :
    l.X a s * l.X b t = l.X b t * l.X (a+b) (t * (s * sign K a b)) * l.X a s := by
  have hn : b ≠ -a := by intro h; rw [h,ip_neg_left,hda] at hdb; omega
  obtain ⟨v,hv⟩ : ∃ v : K, l.X a s * l.X b t = l.X b t * l.X (a+b) v * l.X a s := by
    rcases l.X_swap ha hb hn s t with h | ⟨_,h⟩
    · exact ⟨0,by rw [l.X_zero,mul_one,h]⟩
    exact h
  have h := congrArg (fun M : Mat K => M *ᵥ l.read (cor K d)) hv
  simp only [← mulVec_mulVec,l.X_apply ha,l.X_apply hb,l.X_apply hc] at h
  have hr := l.read_inj h
  have hi := (rt_add_iff ha hb).mp hc
  have hi' : 0 ≤ ip b (a+b) := by rw [ip_add_right,ip_comm b a,hi,ip_self hb]; omega
  rw [x_cartan,x_cartan,hda,Int.cast_zero,neg_zero,mul_zero,zero_smul,add_zero,
    x_cartan,map_add,map_add,map_smul,map_smul,x_cartan,x_cartan,x_raise ha hb hi,x_stay hb hc hi'] at hr
  have h' := congrArg (fun w : Space K => coord w (a+b)) hr
  simp only [ip_add_left,hda,hdb,zero_add,Int.cast_zero,Int.cast_one,coord_add,coord_smul,
    coord_rv K _ hc,ite_true,mul_one,neg_zero,mul_zero] at h'
  have eq : v = t * (s * sign K a b) := by linear_combination h'
  rw [← eq]
  exact hv

end Flag8.Lab
