import Conjectures.GaussianBeal.QuarticSevenLow.Defs

namespace GQ7L.Fourth

private def hit (m code : ℕ) (x : G) : Bool :=
  let i := (x.re % (m:ℤ)).toNat*m + (x.im % (m:ℤ)).toNat
  ((code >>> i) &&& 1) == 1

private def Eqv (m : ℤ) (x y : G) : Prop :=
  Int.ModEq m x.re y.re ∧ Int.ModEq m x.im y.im

private theorem double {m : ℤ} {x y : G} (h : Eqv m x y) : Eqv m (x*x) (y*y) := by
  unfold Eqv
  rw [Zsqrtd.re_mul,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.im_mul]
  exact ⟨(h.1.mul h.1).add ((h.2.mul_left _).mul h.2),
    (h.1.mul h.2).add (h.2.mul h.1)⟩

private theorem rem (m : ℕ) (hm : 0 < m) (x : ℤ) :
    ∃ i : Fin m, Int.ModEq (m:ℤ) x i.val := by
  have hp : (0:ℤ) < m := by exact_mod_cast hm
  refine ⟨⟨(x % m).toNat, by have := Int.emod_lt_of_pos x hp; omega⟩,?_⟩
  change x % m = ((x % m).toNat:ℤ) % m
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'),Int.emod_emod]

private theorem hit_eq {m code : ℕ} {x y : G} (h : Eqv m x y) :
    hit m code x = hit m code y := by
  obtain ⟨hr,hi⟩ := h
  unfold Int.ModEq at hr hi
  unfold hit
  rw [hr,hi]

private theorem checked (m code : ℕ) (hm : 0 < m)
    (ht : ∀ i j : Fin m,
      let v := (⟨i.val,j.val⟩ : G)^4
      hit m code v = true ∧ hit m code (-v) = true)
    (x : G) (hx : Fourth x) : hit m code x = true := by
  obtain ⟨z,_,hz⟩ := hx
  obtain ⟨i,hi⟩ := rem m hm z.re
  obtain ⟨j,hj⟩ := rem m hm z.im
  let w : G := ⟨i.val,j.val⟩
  have he : Eqv m (z^4) (w^4) := by
    rw [show z^4 = z*z*(z*z) by ring, show w^4 = w*w*(w*w) by ring]
    exact double (double ⟨hi,hj⟩)
  rcases hz with h|h
  · rw [h,hit_eq he]
    exact (ht i j).1
  · have he' : Eqv m (-(z^4)) (-(w^4)) := by
      unfold Eqv
      rw [Zsqrtd.re_neg,Zsqrtd.re_neg,Zsqrtd.im_neg,Zsqrtd.im_neg]
      exact ⟨he.1.neg,he.2.neg⟩
    rw [h,hit_eq he']
    exact (ht i j).2

def test (x : G) : Bool :=
  hit 13 0x129400040030c250a285218400100094a0002001 x &&
  hit 16 0x1000000000001000000000100000001000000000000010000000000010001 x &&
  hit 17 0x1018000000000200000420012010008800402400210000000001000000c0000032013 x

set_option maxHeartbeats 1600000 in
theorem sound (x : G) (hx : Fourth x) : test x = true := by
  simp only [test,Bool.and_eq_true]
  exact ⟨⟨checked _ _ (by decide) (by decide +kernel) _ hx,
    checked _ _ (by decide) (by decide +kernel) _ hx⟩,
    checked _ _ (by decide) (by decide +kernel) _ hx⟩

end GQ7L.Fourth
