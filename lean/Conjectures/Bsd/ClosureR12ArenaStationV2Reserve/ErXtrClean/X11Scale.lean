import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.InitialSpecs.IS01HxSysFixed
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X02Empirical
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I04OpFsAndFee
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
import Conjectures.Bsd.ShaAvJetsComplete.M09aGrowth
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.InitialFixedIntegrator.HXFixed
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2
open W2.HX (Obs Knobs Sig)
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit
open W3.XTR (Packet Tape Lane Menu Preserves Pure hpermApply Temp htail accuracy certRadius lanes)
namespace Conjectures.Bsd.ErXtrClean.XTR.Player
open W1.ScaleSeq (Q QN)
open ScaleExt

private theorem changeBase {x y z : Hy ℝ} (h : W1.Grow y x 1)
    (k : W1.Grow x z 1) : W1.Grow y z 1 := by
  obtain ⟨m,hm⟩ := k
  obtain ⟨n,hn⟩ := h
  rw [abs_one,mul_one] at hn hm
  have h1 : (1 : Hy ℝ) ≤ max 2 |y| := le_trans (by norm_num) (le_max_left _ _)
  have h2 : max 2 |x| ≤ max 2 |y| ^ max 1 n := by
    apply max_le
    · exact (le_max_left (2 : Hy ℝ) |y|).trans
        ((pow_one _).symm.le.trans (pow_le_pow_right₀ h1 (le_max_left _ _)))
    · exact hn.trans (pow_le_pow_right₀ h1 (le_max_right _ _))
  refine ⟨max 1 n * m, ?_⟩
  rw [abs_one,mul_one,pow_mul]
  exact hm.trans (pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) h2 m)

theorem scaleOf_mod {x z : Hy ℝ} (h : W1.BelowHorizon x) :
    (Scale.of x h).Mod z ↔ W1.Grow x z 1 := by
  let S := Scale.of x h
  change W1.Grow S.v z 1 ↔ _
  have r : W1.scaleSetoid.r S.cls.out x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk W1.scaleSetoid x))
  unfold W1.Scale.v
  split
  · rename_i he
    have eq : W1.scaleSetoid.r (2 : Hy ℝ) x := Quotient.exact (congrArg W1.Scale.cls he.symm)
    exact ⟨changeBase eq.1,changeBase eq.2⟩
  · have e : W1.Grow (max 2 |S.cls.out|) z 1 ↔ W1.Grow S.cls.out z 1 := by
      have ne : 0 ≤ max (2 : Hy ℝ) |S.cls.out| := le_trans (by norm_num) (le_max_left _ _)
      unfold W1.Grow Growth.Grow
      rw [abs_of_nonneg ne,max_eq_right (le_max_left _ _)]
    exact e.trans ⟨changeBase r.1,changeBase r.2⟩

private def qnat (i : ℕ) (s : Sample) := 2 ^ (2 ^ (s.idx ^ (i+1)))

private theorem qn_repr (i : ℕ) : QN i = germ Stage.first (qnat i) := by
  simp only [QN,ShaAvImpossibleV1.scriptQN,ShaAvImpossibleV1.scriptQbits,
    ShaAvImpossibleV1.scriptIdx,hyMap_germ]
  rfl

private theorem q_repr (i : ℕ) : Q i = germ Stage.first (fun s => (qnat i s : ℝ)) := by
  change hnatToReal (QN i) = _
  rw [qn_repr,hnatToReal,hyMap_germ]

theorem q_ge_two (i : ℕ) : 2 ≤ Q i := by
  have two : (2 : Hy ℝ) = germ Stage.first (fun _ => 2) := by
    rw [germ_const,show (2 : ℝ) = 1+1 by norm_num,show (2 : Hy ℝ) = 1+1 by norm_num]
    exact hyMap₂_std (· + ·) (1 : ℝ) 1
  rw [two,q_repr]
  apply (hyPred₂_iff (· ≤ ·)).mpr
  refine Eventually.of_forall fun s => ?_
  have e : 2^1 ≤ qnat i s := Nat.pow_le_pow_right (by decide) Nat.one_le_two_pow
  norm_num at e
  exact_mod_cast e

private theorem sep_nat {i j m n : ℕ} (h : i < j) (hn : n + 2 ≤ m) :
    (2 ^ (2 ^ (m ^ (i+1))) : ℕ)^n ≤ 2 ^ (2 ^ (m ^ (j+1))) := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hm : 0 < m := by omega
  have p : m ≤ m^(i+1) := Nat.le_self_pow (by omega) _
  have l : m^(i+1) + m ≤ m^(j+1) := by
    calc
      _ ≤ m^(i+1) * 2 := by omega
      _ ≤ m^(i+1) * m := Nat.mul_le_mul_left _ (by omega)
      _ = m^(i+1+1) := (pow_succ ..).symm
      _ ≤ _ := Nat.pow_le_pow_right hm (by omega)
  calc
    _ ≤ 2^(m^(i+1)) * 2^m := Nat.mul_le_mul_left _ ((show n ≤ m by omega).trans Nat.lt_two_pow_self.le)
    _ = _ := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) l

theorem q_separate {i j : ℕ} (h : i < j) (n : ℕ) : Q i ^ n ≤ Q j := by
  have pw (f : Sample → ℝ) (m : ℕ) :
      germ Stage.first f ^ m = germ Stage.first (fun s => f s ^ m) := by
    induction m with
    | zero => simp only [pow_zero,germ_const]; rfl
    | succ m ih =>
      rw [pow_succ,ih]
      change hyMap₂ (· * ·) _ _ = _
      rw [hyMap₂_germ]
      simp only [pow_succ]
  rw [q_repr,q_repr,pw]
  apply (hyPred₂_iff (· ≤ ·)).mpr
  have he : ∀ᶠ s in base Stage.first, n+2 ≤ s.idx :=
    (ShelfModel.idx_ge (fun _ => n+2)).mono fun _ hi => hi
  refine he.mono fun s hs => ?_
  exact_mod_cast (show qnat i s ^ n ≤ qnat j s from sep_nat h hs)

theorem q_bound {i j : ℕ} {hi : i ≤ 510000000} (h : i < j) {x : Hy ℝ}
    (m : (W3.XTR.qScale i hi).Mod x) : |x| ≤ Q j := by
  obtain ⟨n,l⟩ := (scaleOf_mod (W3.XTR.qBelow i hi)).mp m
  rw [abs_one,mul_one,abs_of_nonneg (le_trans (by norm_num) (q_ge_two i)),
    max_eq_right (q_ge_two i)] at l
  exact l.trans (q_separate h n)

theorem q_mod {i j : ℕ} {hj : j ≤ 510000000} (h : i < j) :
    (W3.XTR.qScale j hj).Mod (Q i) := by
  apply (scaleOf_mod (W3.XTR.qBelow j hj)).mpr
  refine ⟨1,?_⟩
  rw [pow_one,abs_one,mul_one,abs_of_nonneg (le_trans (by norm_num) (q_ge_two i))]
  exact (by simpa only [pow_one] using q_separate h 1 : Q i ≤ Q j).trans
    ((le_abs_self _).trans (le_max_right _ _))

end Conjectures.Bsd.ErXtrClean.XTR.Player
end
