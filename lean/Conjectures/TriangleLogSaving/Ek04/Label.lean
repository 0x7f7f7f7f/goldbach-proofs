import Conjectures.TriangleLogSaving.Ek04.Part
import Conjectures.TriangleLogSaving.Ek04.Cutoff
import Conjectures.TriangleLogSaving.Ek04.CubeEdge

open Finset
noncomputable section
namespace EK04

variable {U R Y Z d P z u v n k m g b t : ℕ} {σ τ : ℤ}

private theorem aligned_upper (a : Params U R Y Z d P)
    (hn : n ≤ 75*Z*Y^2000) (hl : d < 2*(t*b)) : n < (3*(t*b))^16 := by
  have hm : n ≤ 75*d^16 := by rw [a.sc.dval, ← mul_assoc]; exact hn
  have he : 75*d^16 ≤ 75*(2*(t*b))^16 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl.le _)
  have hh : 0 < t*b := by have := a.sc.dpos; omega
  refine (hm.trans he).trans_lt ?_
  rw [mul_pow,mul_pow 3,← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos hh)

namespace Part

def label (x : Part R Y d σ k u) (m : ℕ) := 3*m*x.seed

theorem label_mul (x : Part R Y d σ k u) (m : ℕ) : x.label m * x.p = 3*m*u := by
  rw [label,mul_assoc,x.seed_mul]

theorem label_odd (x : Part R Y d σ k u) (hu : Odd u) (hm : Odd m) : Odd (x.label m) :=
  ((show Odd 3 by decide).mul hm).mul (x.seed_odd hu)

private theorem residual_bound {h : ℕ} (hr : 200 ≤ R) (hb : h ≤ R^7)
    (hm : m ≤ R) : 3*m*h ≤ R^10 := by
  have h3 : 3 ≤ R := by omega
  have hh := Nat.mul_le_mul (Nat.mul_le_mul h3 hm) hb
  rw [← sq,← pow_add] at hh
  exact powUp hh (by omega) (by decide)

theorem label_good (x : Part R Y d σ k u) (a : Params U R Y Z d P)
    (hd : d^16 ≤ n) (hn : n ≤ 75*Z*Y^2000)
    (hu : Odd u) (hm : Odd m) (hl : 0 < m) (hb : m ≤ R) :
    wt n (x.label m) = (σ : ℝ) := by
  obtain ⟨g,b,t,hi,ht,hv⟩ := x.tag
  obtain ⟨hp,h₁,h₂⟩ := (mem_tip hi.bpos).mp ht
  let C := 3*m*x.h
  have hC : 1 < C := lt_of_lt_of_le (show 1 < 3*m by omega)
    (Nat.le_mul_of_pos_right _ x.hpos)
  have hR : C ≤ R^10 := residual_bound a.rbig x.hhi hb
  have hCy := hR.trans (a.rbound (by decide))
  have hc : g.Coprime C := by
    by_contra h
    obtain ⟨q,hq,hg,hw⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (hi.rough _ hq hg).not_ge ((Nat.le_of_dvd (by omega) hw).trans
      (powUp hR (by have := a.rbig; omega) (by decide)))
  have hsmall : g*C ≤ Y^2 := by rw [sq]; exact Nat.mul_le_mul hi.small hCy
  have htc := (powUp hsmall a.sc.hy (by decide : 2 ≤ 124)).trans_lt (hi.above a.sc ht)
  have ho : Odd C := by
    rw [← x.value] at hu
    exact ((show Odd 3 by decide).mul hm).mul (Nat.odd_mul.mp hu).2
  have hkn : (g*C)^16 ≤ n := by
    refine le_trans ?_ hd
    exact Nat.pow_le_pow_left ((powUp hsmall a.sc.hy (by decide : 2 ≤ 125)).trans
      ((Nat.le_mul_of_pos_left _ Nat.zero_lt_two).trans a.sc.dlow)) _
  have hgr : 1 < g*C := hC.trans_le (Nat.le_mul_of_pos_left _ hi.pos)
  have hval : x.label m = t*(g*C)*x.r := by
    rw [label,seed,← hv]
    unfold C
    ac_rfl
  have hnr : n < x.r^16 :=
    Cube.large_power a.sc (Cube.edge_top a.sc hn) x.rlo.le (by decide)
  rw [Cell.wt_prime hval hgr hp htc hkn x.rp hnr]
  exact Cell.isolated_value hi hc
    ((show 3 ≤ R by have := a.rbig; omega).trans (Nat.le_self_pow (by decide) _))
    hC hR ho ((Nat.pow_le_pow_left h₂ 16).trans hd) (aligned_upper a hn h₁)

theorem edge (A : Part R Y d σ 1456 u) (B : Part R Y d τ 1376 v)
    (s : Scale Y Z d P) (hn : n ≤ 75*Z*Y^2000) (i j : ℕ)
    (h : 3*i*u + 3*j*v = n) (hl : Y^2000 ≤ 3*i*u) (hr : Y^2000 ≤ 3*j*v) :
    ((A.label i,B.label j),(A.p,B.p)) ∈ edges n := by
  refine edge_pass s _ _ _ _ _ ?_ ?_ ?_ hn A.prime B.prime A.lower
    (powUp A.upper s.hy (by decide)) B.lower (powUp B.upper s.hy (by decide))
  · rwa [A.label_mul,B.label_mul]
  · rwa [A.label_mul]
  · rwa [B.label_mul]

end Part
end EK04
