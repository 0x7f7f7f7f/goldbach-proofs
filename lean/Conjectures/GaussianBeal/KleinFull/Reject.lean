import Conjectures.GaussianBeal.KleinFull.Lattice
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity

namespace GKlein.Cub

theorem prime3 : Prime (3:G) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3).mpr rfl

namespace Reject

def dead (f : Form) (g d : G) : Bool :=
  decide (N d ≠ 1) && divides d g && divides d (M f) &&
    divides d (f.b*f.d-f.a*f.e) && divides d (f.d^2-f.b*f.e)

theorem dead_false {c x : G} {f : Form} {p q g d : G} (h : Data c x f p q)
    (hg : Matched c x g) (hc : dead f g d = true) : False := by
  simp only [dead,Bool.and_eq_true,decide_eq_true_eq,divides_iff] at hc
  obtain ⟨⟨⟨⟨hu,hd⟩,hm⟩,hb⟩,he⟩ := hc
  have hv : d ∣ x := by
    rw [← h.hess]
    exact dvd_add
      (dvd_add (dvd_mul_of_dvd_left hm _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _))
      (dvd_mul_of_dvd_left he _)
  exact hu (Zsqrtd.norm_eq_one_iff.mpr (hg.2.2.isUnit_of_dvd' hv hd))

theorem every {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    (hc : (3:G) ∣ c) (hx : ¬(3:G) ∣ x) (r s : G) : (3:G) ∣ V f r s := by
  have hv := (dvd_pow_self c (by decide : 2 ≠ 0))
  rw [← h.value] at hv
  have ht := hc.trans hv
  have hu : ¬(3:G) ∣ J f p q := by
    intro he
    have h₂ : (3:G) ∣ UAt f p q := dvd_add (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_right ht _)
    have h₃ := h₂.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    rw [uAt_square,h.hess] at h₃
    have h₄ : (3:G) ∣ 4*x^3 := (dvd_add_left (dvd_mul_of_dvd_right
        (ht.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _)).mp h₃
    exact hx (prime3.dvd_of_dvd_pow ((prime3.dvd_or_dvd h₄).resolve_left
      (by rw [←divides_iff];decide)))
  have hh : (3:G) ∣ (p*s-q*r)*(Disc f*(p*s-q*r)^2 + 3*H f p q*H f r s) := by
    rw [h.dc]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc _) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) _
  rw [cross] at hh
  exact (prime3.dvd_or_dvd ((dvd_sub_left (dvd_mul_of_dvd_right ht _)).mp hh)).resolve_left hu

private theorem linear (f : Form) (L : Mat) (i j : G) :
    H f (L.x i j) (L.y i j) =
      H f L.a L.b*(i^2+i*j)+H f L.d L.e*(j^2+i*j)-H f (L.a-L.d) (L.b-L.e)*(i*j) := by
  unfold H Mat.x Mat.y
  ring

def third (c : G) (f : Form) (L : Mat) : Bool :=
  divides 3 c && !divides 9 c &&
    (!divides 3 f.a || !divides 3 f.e ||
     (divides 3 (H f L.a L.b) && divides 3 (H f L.d L.e) &&
        divides 3 (H f (L.a-L.d) (L.b-L.e))))

theorem third_false {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    {L : Mat} (hl : L.inL p q) (ht : third c f L = true) : False := by
  simp only [third,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,
    divides_iff] at ht
  obtain ⟨⟨hc,h9⟩,hd⟩ := ht
  have hx := h.three hc h9
  rcases hd with (ha|he)|⟨⟨hu,hv⟩,hw⟩
  · exact ha (by simpa [V] using every h hc hx 1 0)
  · exact he (by simpa [V] using every h hc hx 0 1)
  · obtain ⟨i,j,hi,hj⟩ := hl
    apply hx
    rw [←h.hess,hi,hj,linear]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hv _))
      (dvd_mul_of_dvd_left hw _)

end Reject
end GKlein.Cub
