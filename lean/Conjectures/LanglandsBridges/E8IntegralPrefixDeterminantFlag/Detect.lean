import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Triangle
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Diag

/-! Each negative outside root is detected in one of two extremal rows. -/
noncomputable section
open scoped Classical
namespace Flag8.Lab
open EIC Matrix
variable {K : Type} [Field K] {l : Lab} {a b : L}

def Tested (l : Lab) (S : Set K) (M : Mat K) : Prop :=
  ∀ u, u = -θ ∨ u = -η → ∀ j, M (l.j u) j ∈ S

theorem detector (ha : Rt a) (hn : extNeg a) :
    ∃ b, (b = -θ ∨ b = -η) ∧ Rt b ∧ 0 < ip b a := by
  have h₁ : 0 < -a 7 ∨ 0 < -(a 6 - a 7) := by
    have := (neg_iff ha).mp hn
    omega
  rcases h₁ with h|h
  · exact ⟨-θ,.inl rfl,rt_neg θ_rt,by rw [ip_neg_left,θ_ip]; exact h⟩
  · exact ⟨-η,.inr rfl,rt_neg η_rt,by rw [ip_neg_left,η_ip]; exact h⟩

theorem X_read (l : Lab) (ha : Rt a) (t : K)
    (hb : Rt b) (hd : b = -θ ∨ b = -η) (hp : 0 < ip b a) :
    ∃ j, l.root (l.j b) - l.root j = a ∧ ∃ z : K, (z = t ∨ z = -t) ∧
      (l.X a t).col j = Pi.single j 1 + z • Pi.single (l.j b) 1 := by
  rw [l.root_j hb]
  by_cases he : b = a
  · subst b
    have hh : ip a (e 7) = 1 ∨ ip a (e 7) = -1 := by
      rcases hd with rfl|rfl <;> decide +kernel
    refine ⟨.inl 7,by rw [l.cart,sub_zero],-((ip a (e 7) : ℤ) : K)*t,?_,?_⟩
    · rcases hh with h|h <;> simp [h]
    · funext i
      simp only [col_apply,X,of_apply,Pi.add_apply,Pi.single_apply,Pi.smul_apply,
        smul_eq_mul,← l.eq_j_iff ha,mul_ite,mul_one,mul_zero]
  have hn : a ≠ -b := by
    intro h
    rw [h,ip_neg_right,ip_self hb] at hp
    omega
  have hr := rt_sub_iff hb ha
  have h' := ip_bound hb ha (Ne.symm he) hn
  have hu := hr.mpr (by omega)
  have hx : b-a ≠ -a := fun h => rt_ne_zero hb (by rw [← sub_add_cancel b a,h,neg_add_cancel])
  refine ⟨l.j (b-a),by rw [l.root_j hu,sub_sub_cancel],t * sign K a (b-a),?_,?_⟩
  · unfold sign
    split <;> simp
  · funext i
    rw [col_apply]
    unfold j
    rw [l.X_right,l.idx_val hu,ite_eq_right hx,show a + (b-a) = b by abel]
    simp only [Pi.add_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,sign]
    by_cases hi : i = Sum.inr (l.idx b)
    · rw [ite_eq_left ((l.eq_j_iff hb i).mp hi),ite_eq_left hi,mul_one]
      split_ifs <;> simp
    · rw [ite_eq_right (mt (l.eq_j_iff hb i).mpr hi),ite_eq_right hi,mul_zero]

variable {k : Type} [Field k] {M N : Mat (F k)} {t : F k}

theorem read_param {S : Subring (F k)} (ha : Rt a) (hn : extNeg a)
    {R : L → Prop} (hr : ¬R a) (h : l.Tri height (ht a) R M)
    (hm : l.Tested S (M * l.X a t)) : t ∈ S := by
  obtain ⟨b,hd,hb,hp⟩ := detector ha hn
  obtain ⟨j,hj,z,hz,hx⟩ := l.X_read ha t hb hd hp
  have hij : l.j b ≠ j := fun he => rt_ne_zero ha (by rw [← hj,he,sub_self])
  have hq := h.eq (l.j b) j (Or.inr (by rw [hj]; exact ⟨rfl,hr⟩))
  rw [Matrix.one_apply,ite_eq_right hij] at hq
  have hval := hm b hd j
  change ((M * l.X a t).col j) (l.j b) ∈ S at hval
  rw [← mulVec_single_one,← mulVec_mulVec,mulVec_single_one,hx,mulVec_add,mulVec_smul,
    mulVec_single_one,mulVec_single_one,Pi.add_apply,Pi.smul_apply,smul_eq_mul,col_apply,
    col_apply,hq,h.diag hn.1,zero_add,mul_one] at hval
  rcases hz with rfl|rfl
  · exact hval
  · exact S.neg_mem_iff.mp hval

theorem over_test {S : Subring (F k)} (h : Over S M) : l.Tested S M := by
  intro u _ j
  exact h _ _

theorem tested_mul (h : l.Tested (reg k) M) (hn : Over (reg k) N) :
    l.Tested (reg k) (M*N) := by
  intro u hu j
  rw [Matrix.mul_apply]
  apply (reg k).sum_mem
  intro i _
  exact (reg k).mul_mem (h u hu i) (hn i j)

end Flag8.Lab
