import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Coordinates
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Reduced

noncomputable section
namespace Flag8.Lab
open EIC Matrix HahnSeries
variable {k : Type} [Field k] {l : Lab}

theorem solve {x : k} {a b c d e f g : F k}
    (h : l.norm a b c d e f g *ᵥ l.source = l.target x) :
    b = a ∧ c = -a ∧ d = a ∧ e = -a ∧ f = a^2 ∧ g = -(a^2) ∧
      a^3 = single (3 : ℤ) x := by
  have h8 := l.result8 a b c d e f g
  rw [h,target,l.source_zero r8 (by decide +kernel),l.root_j (show Rt r8 by decide +kernel),
    ite_eq_right (show r8 ≠ beta by decide +kernel),zero_add] at h8
  have h10 := l.result10 a b c d e f g
  rw [h,target,l.source_zero r10 (by decide +kernel),l.root_j (show Rt r10 by decide +kernel),
    ite_eq_right (show r10 ≠ beta by decide +kernel),zero_add] at h10
  have h11 := l.result11 a b c d e f g
  rw [h,target,l.source_zero r11 (by decide +kernel),l.root_j (show Rt r11 by decide +kernel),
    ite_eq_right (show r11 ≠ beta by decide +kernel),zero_add] at h11
  have h12 := l.result12 a b c d e f g
  rw [h,target,l.source_zero r12 (by decide +kernel),l.root_j (show Rt r12 by decide +kernel),
    ite_eq_right (show r12 ≠ beta by decide +kernel),zero_add] at h12
  have h13 := l.result13 a b c d e f g
  rw [h,target,l.source_zero r13 (by decide +kernel),l.root_j (show Rt r13 by decide +kernel),
    ite_eq_right (show r13 ≠ beta by decide +kernel),zero_add] at h13
  have h15 := l.result15 a b c d e f g
  rw [h,target,l.source_zero r15 (by decide +kernel),l.root_j (show Rt r15 by decide +kernel),
    ite_eq_left (show r15 = beta by rfl),zero_add] at h15
  have h16 := l.result16 a b c d e f g
  rw [h,target,l.source_zero r16 (by decide +kernel),l.root_j (show Rt r16 by decide +kernel),
    ite_eq_right (show r16 ≠ beta by decide +kernel),zero_add] at h16
  have hc := eq_neg_of_add_eq_zero_right h8.symm
  subst c
  have hd := (eq_neg_of_add_eq_zero_right h10.symm).trans (neg_neg _)
  subst d
  have he := eq_neg_of_add_eq_zero_right h12.symm
  subst e
  have hb := (eq_neg_of_add_eq_zero_left h16.symm).trans (neg_neg _)
  subst b
  have hf : f = a^2 := by rw [eq_neg_of_add_eq_zero_right h11.symm]; ring
  subst f
  have hg : g = -(a^2) := by rw [eq_neg_of_add_eq_zero_right h13.symm]; ring
  subst g
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [h15]
  ring

def shape {K : Type} [Field K] (l : Lab) (t : K) :=
  l.norm t t (-t) t (-t) (t^2) (-(t^2))

theorem parameters [IsAlgClosed k] [CharP (F k) 3] {x : k} (hx : x ≠ 0)
    {B : Mat (F k)} (hB : l.Wd eligible B) (h : B *ᵥ l.source = l.target x) :
    ∃ z : k, z ≠ 0 ∧ B = l.shape (single (1 : ℤ) z) := by
  obtain ⟨a,b,c,d,e,f,g,rfl⟩ := normalize (to_us hB)
  obtain ⟨hb,hd,he,hi,hj,hk,hc⟩ := solve h
  subst b c d e f g
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0 < (3 : ℕ) by decide)
  have hne : z ≠ 0 := by intro he; rw [he,zero_pow (by decide)] at hz; exact hx hz.symm
  have eq : a = single (1 : ℤ) z := by
    apply frobenius_inj (F k) 3
    change a^3 = single (1 : ℤ) z ^ 3
    rw [hc,single_pow,hz,show (3 : ℕ) • (1 : ℤ) = 3 by decide]
  exact ⟨z,hne,by rw [eq]; rfl⟩

end Flag8.Lab
