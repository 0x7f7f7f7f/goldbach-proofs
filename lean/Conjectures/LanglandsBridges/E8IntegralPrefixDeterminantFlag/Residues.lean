import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Transport
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Factor

noncomputable section
namespace Flag8.Lab
open Matrix EIC HahnSeries
variable {l : Lab} {k : Type} [Field k] {w : Dim → J} {d : L} {B : Mat (F k)}

theorem transport_zero (hw : l.plane ν w) (hd : Small d) (hr : d 6 % 3 = 0)
    (h : l.Wd eligible B) :
    l.Transport w (δ d) (14*d 6) (l.T (-d) * B) := by
  have he := hd.exponent
  rw [hr,ite_eq_left rfl,add_zero] at he
  obtain ⟨N,hN,e⟩ := shallow_zero hd hr h
  rw [e,← he,δ,hr,ite_eq_left rfl,sub_zero]
  exact (transport_T hw d).left hN

theorem keep_step (l : Lab) {K : Type} [Field K] (a : L) (t : K) (h : Rt a ∧ a 3 ≤ 0) :
    l.Keep (l.X a t) := .single h.1 h.2

theorem keep_last (l : Lab) {K : Type} [Field K] (t : K) :
    l.Keep (l.X u3 t * l.X u2 (-t) * l.X u0 t) :=
  ((l.keep_step _ _ (by decide +kernel)).mul (l.keep_step _ _ (by decide +kernel))).mul
    (l.keep_step _ _ (by decide +kernel))

variable [CharP (F k) 3]

theorem transport_one (hw : l.plane ν w) (hd : Small d) (hr : d 6 % 3 = 1)
    {z : k} (hz : z ≠ 0) :
    l.Transport w (δ d) (14*d 6) (l.T (-d) * l.shape (single (1:ℤ) z)) := by
  have hv (a : L) (h : levi a) : ip a d = a 3 := by
    rw [hd.levi_ip h,hr,ite_eq_left rfl]
  have h := transport_pair hw (show Rt u1 by decide +kernel) (show Rt u4 by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (hv u1 ⟨rfl,rfl⟩) (hv u4 ⟨rfl,rfl⟩) hz (show (1:ℤ) < 3 by decide)
  have he := hd.exponent
  rw [hr,ite_eq_right (by decide),ite_eq_left rfl] at he
  have ht : δ d = ν - (u1+u4) := by
    rw [δ,hr,ite_eq_right (by decide),ite_eq_left rfl]
    decide +kernel
  rw [show -14*(3-(1:ℤ))+21*d 3 = 14*d 6 by omega,← ht] at h
  let t : F k := single (1:ℤ) z
  have hA : l.Shallow d (l.X u2 t * l.X u0 (-t)) := by
    unfold t
    rw [← HahnSeries.single_neg]
    exact (l.shallow_X (hv u2 ⟨rfl,rfl⟩) (by decide) _).mul
      (l.shallow_X (hv u0 ⟨rfl,rfl⟩) (by decide) _)
  have hB : l.Keep (l.X u0 t * l.X u2 (-t) * l.X u3 t * l.X u2 (-t) * l.X u0 t) := by
    rw [mul_assoc (l.X u0 _ * _) _ (l.X u2 _),mul_assoc (l.X u0 _ * _) _ (l.X u0 _)]
    exact ((l.keep_step _ _ (by decide +kernel)).mul
      (l.keep_step _ _ (by decide +kernel))).mul (l.keep_last t)
  rw [l.first_case,← mul_assoc]
  exact (h.shift hA).right hw hB

theorem transport_two (hw : l.plane ν w) (hd : Small d) (hr : d 6 % 3 = 2)
    {z : k} (hz : z ≠ 0) :
    l.Transport w (δ d) (14*d 6) (l.T (-d) * l.shape (single (1:ℤ) z)) := by
  have hv (a : L) (h : levi a) : ip a d = a 5 := by
    rw [hd.levi_ip h,hr,ite_eq_right (by decide),ite_eq_left rfl]
  have h := transport_pair hw (show Rt u5 by decide +kernel) (show Rt u6 by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (hv u5 ⟨rfl,rfl⟩) (hv u6 ⟨rfl,rfl⟩) (pow_ne_zero 2 hz)
    (show (2:ℤ) < 3 by decide)
  have he := hd.exponent
  rw [hr,ite_eq_right (by decide),ite_eq_right (by decide)] at he
  have ht : δ d = ν - (u5+u6) := by
    rw [δ,hr,ite_eq_right (by decide),ite_eq_right (by decide)]
    decide +kernel
  rw [show -14*(3-(2:ℤ))+21*d 3 = 14*d 6 by omega,← ht] at h
  let t : F k := single (1:ℤ) z
  have hA : l.Shallow d (l.X u1 t * l.X u4 (-t)) := by
    unfold t
    rw [← HahnSeries.single_neg]
    exact (l.shallow_X (hv u1 ⟨rfl,rfl⟩) (by decide) _).mul
      (l.shallow_X (hv u4 ⟨rfl,rfl⟩) (by decide) _)
  have hf := (h.shift hA).right hw (l.keep_last t)
  unfold shape norm
  rw [single_pow,show (2:ℕ) • (1:ℤ) = 2 by decide]
  simp only [t,mul_assoc] at hf ⊢
  exact hf

theorem transport [IsAlgClosed k] {x : k} (hx : x ≠ 0) (hw : l.plane ν w) (hd : Small d)
    (hB : l.Wd eligible B) (h : B *ᵥ l.source = l.target x) :
    l.Transport w (δ d) (14*d 6) (l.T (-d) * B) := by
  by_cases hr : d 6 % 3 = 0
  · exact transport_zero hw hd hr hB
  obtain ⟨z,hz,rfl⟩ := parameters hx hB h
  by_cases hr' : d 6 % 3 = 1
  · exact transport_one hw hd hr' hz
  exact transport_two hw hd (by omega) hz

end Flag8.Lab
