import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Levi

noncomputable section
namespace Flag8
open EIC Matrix HahnSeries
variable {k : Type} [Field k] {M N : Mat (F k)}

def Near (M : Mat (F k)) := Over (reg k) M ∧ initial M = 1

theorem Near.one : Near (1 : Mat (F k)) := ⟨.one _,initial_one⟩

theorem Near.mul (h : Near M) (g : Near N) : Near (M*N) :=
  ⟨h.1.mul g.1,by rw [initial_mul h.1 g.1,h.2,g.2,one_mul]⟩

namespace Lab
variable {l : Lab} {d : L}

set_option maxHeartbeats 750000 in
theorem near_X (l : Lab) (a : L) {t : F k} (ht : t ∈ reg k) (hz : t.coeff 0 = 0) :
    Near (l.X a t) := by
  refine ⟨X_over ht _,?_⟩
  have hm (x : ℤ) : (-(x : F k)*t).coeff 0 = 0 := by
    rw [coeff_mul_zero ((reg k).neg_mem (intCast_mem _ _)) ht,hz,mul_zero]
  have hp : (t^2).coeff 0 = 0 := by rw [pow_two,coeff_mul_zero ht ht,hz,mul_zero]
  rw [← initial_one (k:=k)]
  ext i j
  simp only [initial,of_apply,Matrix.one_apply]
  cases i <;> cases j <;> dsimp only [X,of_apply] <;>
    rw [coeff_add,add_eq_left] <;>
    split_ifs <;> simp only [hm,hp,hz,coeff_neg,neg_zero,coeff_zero]

theorem near_single (l : Lab) (a : L) {i : ℤ} (hi : 0 < i) (z : k) :
    Near (l.X a (single i z)) := by
  apply near_X
  · intro j hj
    rw [coeff_single,ite_eq_right (show j ≠ i by omega)]
  rw [coeff_single,ite_eq_right (show 0 ≠ i by omega)]

def Shallow (l : Lab) (d : L) (M : Mat (F k)) :=
  ∃ N, Near N ∧ l.T (-d) * M = N * l.T (-d)

theorem Shallow.mul (h : l.Shallow d M) (g : l.Shallow d N) : l.Shallow d (M*N) := by
  obtain ⟨A,hA,eA⟩ := h
  obtain ⟨B,hB,eB⟩ := g
  exact ⟨A*B,hA.mul hB,by rw [← mul_assoc,eA,mul_assoc,eB,mul_assoc]⟩

theorem shallow_X (l : Lab) {a : L} (h : ip a d = 0) {i : ℤ} (hi : 0 < i) (z : k) :
    l.Shallow d (l.X a (single i z)) := by
  refine ⟨_,l.near_single a hi z,?_⟩
  rw [l.TX,ip_neg_right,h,neg_zero,mul_zero,mono_zero,one_mul]

theorem shallow_zero (hd : Small d) (hr : d 6 % 3 = 0) (h : l.Wd eligible M) :
    l.Shallow d M := by
  induction h with
  | one => exact ⟨1,.one,by rw [mul_one,one_mul]⟩
  | @step a t M ha ht _ ih =>
    obtain ⟨hp,h6,h7,m,he,z,rfl⟩ := ht
    have he' := hd.levi_ip (u:=a) ⟨h6,h7⟩
    rw [hr,ite_eq_right (by decide),ite_eq_right (by decide)] at he'
    exact (l.shallow_X he' (show 0 < (m : ℤ) by omega) z).mul ih

theorem shift_X (l : Lab) {a : L} (h : ip a d = 1) (m : ℤ) (z : k) :
    l.T (-d) * l.X a (single m z) = l.X a (single (m-3) z) * l.T (-d) := by
  rw [l.TX,ip_neg_right,h,mono,single_mul_single,one_mul,show 3 * -(1 : ℤ)+m = m-3 by omega]

end Lab
end Flag8
