import Conjectures.GaussianBeal.CubesSeven.Local
import Conjectures.GaussianBeal.CubesSeven.Geometry

noncomputable section
namespace CubesSeven
open SeventeenThreeHighMaster
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Fiber

variable {p : Nat.Primes} {i w : PadicAlgCl p.val}

abbrev small (p : Nat.Primes) (x : PadicAlgCl p.val) := JBound x 0 (-tax p.val)

lemma small.mul {x y : PadicAlgCl p.val} (hx : small p x) (hy : small p y) :
    small p (x*y) := by simpa [small] using JBound.mul hx hy

lemma scalar_small (hi : i^2 = -1) (b : GaussianInt) :
    small p (embG i hi b) := by
  have h : square.Root i := by simp [Root,Shape.e,hi]
  have j : small p i := h.jet.bound.mono le_rfl (by
    by_cases hh : p.val = 2 <;> simp [tax,vd,wild,n,hh] <;> positivity)
  have n (x : ℤ) : small p x := (JBound.intCast _).mono le_rfl (neg_nonpos.mpr (tax_nn _))
  rw [embG_apply]
  exact (n _).add (small.mul (n _) j)

def weight (r : ℕ) (x : PadicAlgCl p.val) : ℝ := r * padVal x

lemma exact_weight (r : ℕ) {x : PadicAlgCl p.val} (hx : x ≠ 0) :
    VExact p.val (x^r) (weight r x) := (vExact_padVal hx).pow r

lemma gauss_power (hi : i^2 = -1) {z : GaussianInt} (hz : z ≠ 0)
    {r : ℕ} (hr : 7 ≤ r) :
    Side p (embG i hi (z^r)) (weight r (embG i hi z)) := by
  let k := (gN z).factorization 2
  have val : VExact p.val (embG i hi (z^r)) (weight r (embG i hi z)) := by
    rw [map_pow]
    exact exact_weight r (embG_ne_zero i hi hz)
  have hj (hv : weight r (embG i hi z) = 0) :
      JExact (embG i hi (z^r)) 0 (-tax p.val) := (scalar_small hi _).exact (hv ▸ val)
  refine ⟨?_,?_,hj⟩
  all_goals
    by_cases hp : p.val = 2
    · by_cases h2 : 2 ∣ gN z
      · have h := embG_two_pow_jet hp hi z hz (m:=r) (by omega) h2
        dsimp only at h
        rw [val.unique h.val]
        have hk := Nat.prime_two.factorization_pos_of_dvd (gN_pos_iff.mpr hz).ne' h2
        first
        | right; have le : (7:ℝ) ≤ ((r * (gN z).factorization 2 : ℕ) : ℝ) :=
            by exact_mod_cast hr.trans (Nat.le_mul_of_pos_right _ hk)
          rw [ite_eq_left hp]; linarith
        | apply h.mono; rw [if_pos hp]; split <;> linarith
      · have hu := (embG_two_unit_rough hp hi h2).val.pow r
        rw [mul_zero,← map_pow] at hu
        have h0 := val.unique hu
        first
        | exact Or.inl h0
        | rw [h0]; exact (hj h0).mono (by rw [if_pos hp]; linarith [tax_le p.val])
    · obtain ⟨u,v,_,h,_⟩ := odd_p_embG_jets hp hi z hz
      have hh := embG_pow_jet (m:=r) h
      rw [← map_pow] at hh
      rw [val.unique hh.val]
      first
      | by_cases hu : u = 0
        · exact Or.inl (by simp [hu])
        · right
          have le : (7:ℝ) ≤ ((r*u : ℕ) : ℝ) := by
            exact_mod_cast hr.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hu))
          rw [ite_eq_right hp]; split <;> linarith
      | rw [if_neg hp]
        apply hh.mono
        by_cases hu : u = 0
        · norm_num [hu]
        · simp [hu]

lemma det_small (hw : hex.Root w) : small p (hex.det w) := by
  apply (hw.jet.bound.add hw.jet_vel).mono le_rfl
  unfold tax
  split <;> linarith

def correction (k : ℕ) (p : ℕ) : ℝ := (k:ℝ) * (3 * hex.vd p)

lemma det_power (hw : hex.Root w) (k : ℕ) :
    JExact ((3:PadicAlgCl p.val)^k * (hex.det w)^k) (correction k p.val)
      (correction k p.val - (if p.val = 2 then 3/2 else 1)) := by
  rw [← mul_pow]
  have h := hw.jet_det
  have h3 := (h.pow_loss 2).neg
  rw [Data.det_sq hw,neg_neg,Nat.cast_ofNat] at h3
  have j := (h3.mul_loss h).pow_loss k
  rw [show 2*hex.vd p.val + hex.vd p.val = 3*hex.vd p.val by ring] at j
  exact j.mono (by unfold correction; split <;> linarith)

namespace Data
variable (s : Data)

def vy (f : GaussianInt →+* PadicAlgCl p.val) :=
  weight s.r (f s.d) - correction s.k p.val

lemma corrected (hi : i^2 = -1) (hk : s.k = 1) (hp : p.val = 3) :
    5.5 ≤ s.vy (embG i hi) := by
  have h3 : VExact p.val (3 : PadicAlgCl p.val) 1 := by
    simpa [n,wild,hp] using hex.val_n p.val
  have v : VBound p.val (embG i hi s.d) 1 := by
    obtain ⟨x,hx⟩ := s.hk3 hk
    rw [hx,map_mul,map_ofNat]
    simpa using h3.bound.mul (embG_val_nonneg hi x)
  have h := (vExact_padVal (embG_ne_zero i hi s.hd0)).bound_iff.mp v
  have hr : (7:ℝ) ≤ s.r := by exact_mod_cast s.hr
  have hge := mul_le_mul hr h (by norm_num) (by positivity)
  unfold vy weight correction
  norm_num [vd,wild,n,hp,hk]
  linarith

lemma Y_side (hi : i^2 = -1) (hw : hex.Root w) :
    Side p (s.Y (embG i hi) w) (s.vy (embG i hi)) := by
  have g := gauss_power hi s.hd0 s.hr
  have j : JExact (s.Y (embG i hi) w) (s.vy (embG i hi))
      (s.vy (embG i hi) - (if p.val = 2 then 3/2 else 1)) := by
    rw [s.Y_eq]
    exact g.jet.div_loss (det_power hw s.k)
  refine ⟨?_, j, ?_⟩
  · by_cases h : s.k = 1 ∧ p.val = 3
    · exact .inr (by simpa [h.2] using s.corrected hi h.1 h.2)
    have z : correction s.k p.val = 0 := by
      by_cases hp : p.val = 3
      · have : s.k = 0 := by have := s.hk; omega
        simp [correction,this]
      · simp [correction,vd,wild,n,hp]
    simpa [vy,z] using g.deep
  intro hv
  have b : small p (s.Y (embG i hi) w) := by
    unfold Y
    rcases (show s.k = 0 ∨ s.k = 1 by have := s.hk; omega) with h|h
    · simpa only [h,pow_zero,div_one] using scalar_small hi (s.a+s.b)
    · have hp : p.val ≠ 3 := fun hp => by linarith [s.corrected hi h hp]
      have d : VExact p.val (hex.det w) 0 := by simpa [vd,wild,n,hp] using hw.val_det
      rw [h,pow_one]
      simpa [small] using (scalar_small hi (s.a+s.b)).div ((det_small hw).exact d)
  exact b.exact (hv ▸ j.val)

lemma X_bound (hi : i^2 = -1) (hw : hex.Root w) :
    small p (s.X (embG i hi) w) ∧ small p (s.Z (embG i hi) w) := by
  have hy := s.Y_side hi hw
  have y : small p (s.Y (embG i hi) w) := by
    rcases hy.big with h|h
    · exact (hy.unit h).bound
    · exact hy.jet.bound.mono (by linarith) (by split <;> linarith [tax_nn p.val])
  have h : small p (-w) := hw.jet.neg.bound.mono le_rfl (by unfold tax; split <;> linarith)
  have b : small p ((hex.det w)^(1-s.k)) := by
    rcases (show s.k = 0 ∨ s.k = 1 by have := s.hk; omega) with h|h
    · simpa [h] using det_small hw
    · rw [h,Nat.sub_self,pow_zero]
      exact JExact.one.bound.mono le_rfl (neg_nonpos.mpr (tax_nn _))
  have x : small p (s.X (embG i hi) w) :=
    (small.mul h y).add (small.mul b (scalar_small hi s.b))
  exact ⟨x,y.sub x⟩

end Data
end CubesSeven
