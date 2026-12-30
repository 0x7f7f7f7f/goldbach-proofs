import Conjectures.Liuxiv.OddOrthogonalIntegralRoots.Defs

namespace RootO
variable {R U : Type} [CommRing R] [IsLocalRing R] [AddCommGroup U] [Module R U] [Module.Free R U] [Module.Finite R U]

omit [Module.Free R U] [Module.Finite R U] in
theorem pivot (h : R) (B : LinearMap.BilinForm R U) (hh : 2*h=1) (hu : ∃ t, IsUnit (B t t))
    (hs : B.IsSymm) (x y : Sp R U) (hxy : H B x y = 1) :
    ∃ p : U, IsUnit (X h B p x).1 := by
  by_contra! hn
  obtain ⟨t, ht⟩ := hu
  let I := IsLocalRing.maximalIdeal R
  have hp (p : U) : x.1 - B p x.2.1 - h * B p p * x.2.2 ∈ I := hn p
  have ha : x.1 ∈ I := by simpa using hp 0
  have hb : B t t * x.2.2 ∈ I := by
    have m := I.sub_mem (I.add_mem ha ha) (I.add_mem (hp t) (hp (-t)))
    simp only [map_neg, LinearMap.neg_apply, neg_neg] at m
    convert m using 1
    linear_combination - B t t * x.2.2 * hh
  have hc : x.2.2 ∈ I := by
    obtain ⟨r, hr⟩ := ht.exists_left_inv
    simpa only [← mul_assoc, hr, one_mul] using I.mul_mem_left r hb
  have hd : B y.2.1 x.2.1 ∈ I := by
    have m := I.sub_mem (I.sub_mem ha (hp y.2.1)) (I.mul_mem_left (h * B y.2.1 y.2.1) hc)
    convert m using 1
    ring
  have he : H B x y ∈ I := by
    unfold H
    rw [hs.eq x.2.1 y.2.1]
    exact I.add_mem (I.add_mem (I.mul_mem_right _ ha) hd) (I.mul_mem_right _ hc)
  rw [hxy] at he
  exact (show ¬ IsUnit (1 : R) from he) isUnit_one

end RootO
