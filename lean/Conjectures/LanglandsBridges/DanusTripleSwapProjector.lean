import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Algebra.CharZero.Defs

theorem Conjectures.LanglandsBridges.DanusTripleSwapProjector : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      (p s : Module.End k V),
      s^2 = 1 → Commute p s →
      let e := (2:k)⁻¹ • (1+s)
      let a := 1-e
      (p + 4) * (p - 26) * e = 0 → p * a = 2 * a →
      let P := (30:k)⁻¹ • ((p+4)*e)
      P^2 = P ∧ p*P = 26*P ∧
        (1 : Module.End k V) = (15/2:k) • P + (- (4:k)⁻¹) • (p*e) + (2:k)⁻¹ • (p*a)) := by
  intro k V _ _ _ _ p s hs hc e a hp ha P
  have hnum (n : ℕ) (x : Module.End k V) : (n : Module.End k V) * x = (n : k) • x := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have hs' : s * s = 1 := by simpa only [pow_two] using hs
  have he0 : (1+s)*(1+s) = (2:k) • (1+s) := by
    simp only [add_mul, mul_add, one_mul, mul_one, hs']
    rw [show (2:k) = 1+1 by norm_num, add_smul, one_smul]
    abel
  have he : e*e=e := by
    dsimp [e]
    rw [smul_mul_smul_comm, he0, smul_smul]
    congr 1
    norm_num
  have hpe : Commute p e := (Commute.one_right p |>.add_right hc).smul_right _
  let B : Module.End k V := (p+4)*e
  have hB : (p-26)*B = 0 := by
    change (p-26)*((p+4)*e) = 0
    calc
      _ = (p+4)*(p-26)*e := by noncomm_ring
      _ = 0 := hp
  have hpb : p*B=26*B := by
    rw [sub_mul, sub_eq_zero] at hB
    exact hB
  have heB : e*B=B := by
    change e*((p+4)*e) = (p+4)*e
    have hx : e*(p+4)=(p+4)*e := by
      rw [mul_add, add_mul, ← hpe.eq]
      noncomm_ring
    rw [← mul_assoc, hx, mul_assoc, he]
  have hbb : B*B=30*B := by
    calc
      B*B = (p+4)*(e*B) := by simp only [B, mul_assoc]
      _ = 30*B := by rw [heB, add_mul, hpb]; noncomm_ring
  have hP : P=(30:k)⁻¹ • B := rfl
  have hb : B=p*e+(4:k)•e := by
    change (p+4)*e=p*e+(4:k)•e
    have h4 : (4 : Module.End k V)*e=(4:k)•e := hnum 4 e
    rw [add_mul, h4]
  have ha' : p*a=(2:k)•a := ha.trans (hnum 2 a)
  refine ⟨?_, ?_, ?_⟩
  · have h30 : (30 : Module.End k V)*B=(30:k)•B := hnum 30 B
    rw [pow_two, hP, smul_mul_smul_comm, hbb, h30, smul_smul]
    congr 1
    norm_num
  · simp only [hP, mul_smul_comm, hpb]
  · rw [hP, hb, smul_add, smul_smul, smul_smul, ha', smul_smul]
    calc
      (1 : Module.End k V) = e+a := by dsimp [a]; abel
      _ = _ := by match_scalars <;> norm_num


