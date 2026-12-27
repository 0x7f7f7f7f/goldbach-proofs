import Conjectures.GaussianBeal.CubesEleven.Rates

noncomputable section
namespace CubesEleven
open SeventeenThreeHighMaster
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Fiber

variable {p : Nat.Primes} {i w : PadicAlgCl p.val}

private lemma side_split {x z : PadicAlgCl p.val} {t u v : ℝ}
    (hx : small p x) (hz : small p z)
    (vx : VExact p.val x u) (vz : VExact p.val z v)
    (cop : min u v = 0) (tot : u+v=t)
    (prod : Side p (x*z) t) : Side p x u := by
  have unit (h : u = 0) := hx.exact (show VExact p.val x 0 by rwa [← h])
  by_cases h : u = 0
  · refine ⟨Or.inl h,?_,unit⟩
    rw [h]
    exact (unit h).mono (by split <;> linarith [tax_le p.val])
  have hv : v = 0 := by
    rcases min_choice u v with e|e
    · exact (h (e.symm.trans cop)).elim
    · exact e.symm.trans cop
  have hu : u = t := by linarith
  have j : JExact z 0 (0 - (if p.val = 2 then 3/2 else 1)) :=
    (hz.exact (show VExact p.val z 0 by rwa [← hv])).mono
      (by split <;> linarith [tax_le p.val])
  have dj := prod.jet.div_loss j
  rw [mul_div_cancel_right₀ _ j.val.ne,sub_zero] at dj
  exact ⟨hu.symm ▸ prod.deep,hu.symm ▸ dj,unit⟩

namespace Data
variable (s : Data)

lemma split (hi : i^2 = -1) (hw : hex.Root w) :
    let f := embG i hi
    let x := s.X f w
    let y := s.Y f w
    let z := s.Z f w
    Side p x (padVal x) ∧ Side p y (s.vy f) ∧ Side p z (padVal z) ∧
      min (padVal x) (padVal z) = 0 ∧ min (s.vy f) (padVal z) = 0 ∧
      padVal x + padVal z = weight s.r (f s.e) := by
  let f := embG i hi
  let x := s.X f w
  let z := s.Z f w
  let y := s.Y f w
  have sum : x+z=y := by simp [x,z,y,Z]
  have sy := s.Y_side hi hw
  have prod : Side p (x*z) (weight s.r (f s.e)) := by
    dsimp only [x,z]
    rw [s.XZ f hw]
    have ge := gauss_power hi s.he0 s.hr
    have hk := s.hk
    rcases (show s.k = 0 ∨ s.k = 1 by omega) with h|h
    · simpa [h,f] using ge
    · simpa [h,f] using ge.neg
  have hx : VExact p.val x (padVal x) := vExact_padVal (left_ne_zero_of_mul prod.jet.val.ne)
  have hz : VExact p.val z (padVal z) := vExact_padVal (right_ne_zero_of_mul prod.jet.val.ne)
  obtain ⟨bx,bz⟩ := s.X_bound hi hw
  have ux := hx.bound_iff.mp bx.val
  have uz := hz.bound_iff.mp bz.val
  have total := (hx.mul hz).unique prod.jet.val
  have disj : ¬ (0 < s.vy f ∧ 0 < weight s.r (f s.e)) := by
    rintro ⟨h1,h2⟩
    have nn : 0 ≤ correction s.k p.val :=
      mul_nonneg (by positivity) (mul_nonneg (by norm_num) (hex.vd_nonneg _))
    have h3 := sub_pos.mp h1
    exact coprime_not_both_pos hi s.hde
      (vExact_padVal (embG_ne_zero i hi s.hd0)) (vExact_padVal (embG_ne_zero i hi s.he0))
      ⟨pos_of_mul_pos_right (nn.trans_lt h3) (by positivity),
        pos_of_mul_pos_right h2 (by positivity)⟩
  have cop : min (padVal x) (padVal z) = 0 := by
    refine le_antisymm ?_ (le_min ux uz)
    by_contra! h
    have high := (sy.jet.val.bound_iff.mp (show VBound p.val y (min (padVal x) (padVal z)) by
      rw [← sum]
      exact hx.bound.add_min hz.bound))
    exact disj ⟨h.trans_le high,by linarith [min_le_left (padVal x) (padVal z)]⟩
  have cop' : min (s.vy f) (padVal z) = 0 := by
    refine le_antisymm ?_ (le_min sy.nn uz)
    by_contra! h
    obtain ⟨h1,h2⟩ := lt_min_iff.mp h
    exact disj ⟨h1,by linarith⟩
  exact ⟨side_split bx bz hx hz cop total prod, sy,
    side_split (t := weight s.r (f s.e)) bz bx hz hx (by rwa [min_comm]) (by rw [add_comm]; exact total)
      (by rw [mul_comm]; exact prod),cop,cop',total⟩

def earning (b : Bool) (f : GaussianInt →+* PadicAlgCl p.val) (w : PadicAlgCl p.val) :=
  if b then s.vy f else padVal (s.X f w)

lemma at_place (hc : six.Valid 11 0.4619) (hn : six.Valid 9 0.459) (b : Bool) (hi : i^2 = -1) (hw : hex.Root w) :
    let f := embG i hi
    Ticket p (s.lhs b f w) (s.rhs b f w) (0.4619*s.earning b f w-fee s.k p.val) := by
  obtain ⟨hx,hy,hz,cop,cop',_⟩ := s.split hi hw
  cases b
  · apply ticket s.k hc hn hy hz cop'
    · simpa [Z,earning] using hx
    · exact fun hp hk => .inr (.inl (s.corrected hi hk hp))
  · apply ticket s.k hc hn hx hz.neg cop
    · simpa [Z,earning] using hy
    · exact fun hp hk => .inl (s.corrected hi hk hp)

lemma at_place_swap (hc : six.Valid 11 0.4619) (hn : six.Valid 9 0.459) (b : Bool) (hi : i^2 = -1) (hw : hex.Root w) :
    let f := embG i hi
    Ticket p (s.rhs b f w) (s.lhs b f w) (0.4619*s.earning b f w-fee s.k p.val) := by
  obtain ⟨hx,hy,hz,cop,cop',_⟩ := s.split hi hw
  cases b
  · apply ticket s.k hc hn hz hy (by rwa [min_comm])
    · rw [← neg_sub]
      simpa [Z,earning] using hx.neg
    · exact fun hp hk => .inr (.inr (s.corrected hi hk hp))
  · apply ticket s.k hc hn hz.neg hx (by rwa [min_comm])
    · rw [← neg_sub]
      simpa [Z,earning] using hy.neg
    · exact fun hp hk => .inl (s.corrected hi hk hp)

end Data
end CubesEleven
