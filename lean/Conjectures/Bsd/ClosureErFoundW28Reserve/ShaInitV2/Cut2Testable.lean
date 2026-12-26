import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Cast
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2ResidueLaw
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut1Subtype

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Size bounds for plots. Based on openai/math, RankCircuits.NSA.{Legal,Scale,ResidueLaw}
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel

theorem Rep.le_nat {j : Stage} {x y : Hy ℕ} {a b : Sample → ℕ}
    (hx : Rep j x a) (hy : Rep j y b) : Transfer.Tr j (x ≤ y) (fun i => a i ≤ b i) := by
  rw [hx.unique (rep_germ _ _), hy.unique (rep_germ _ _)]
  exact hyPred₂_iff (· ≤ ·)

theorem Rep.mul_nat {j : Stage} {x y : Hy ℕ} {a b : Sample → ℕ}
    (hx : Rep j x a) (hy : Rep j y b) : Rep j (x*y) (fun i => a i * b i) := by
  rw [hx.unique (rep_germ _ _), hy.unique (rep_germ _ _)]
  change Rep j (hyMap₂ (· * ·) (germ j a) (germ j b)) _
  rw [hyMap₂_germ]
  exact rep_germ _ _

theorem hcard_prod (A B : Obj.{0}) :
    hcard (ProdObj A B) = hcard A * hcard B := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy A B
  exact ((ha.prod hb).card.eq_iff (ha.card.mul_nat hb.card)).mpr
    (Eventually.of_forall fun _ => Nat.card_prod _ _)

theorem hcard_isub {A : Obj.{0}} (p : IPred A) (h : IsHFinite A) :
    hcard (ISub p) ≤ hcard A := by
  obtain ⟨j,a,ha⟩ := exists_rep_hy A
  obtain ⟨r,v,hp⟩ := (ha.arr (rep_std j Prop)).exists_rep p
  have hi := ha.reidx r
  apply ((hi.subtype hp).card.le_nat hi.card).mpr
  refine (hi.finite.mp h).mono ?_
  intro i hfin
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

theorem hnatToReal_le {m n : Hy ℕ} : hnatToReal m ≤ hnatToReal n ↔ m ≤ n :=
  hnatCast_le (α:=ℝ)

theorem hnatToReal_pow (m : Hy ℕ) (n : ℕ) :
    hnatToReal (m^n) = (hnatToReal m)^n := hnatCast_pow (α:=ℝ) m n

theorem hnatToReal_mul (m n : Hy ℕ) :
    hnatToReal (m*n) = hnatToReal m * hnatToReal n := hnatCast_mul (α:=ℝ) m n

end Conjectures.Bsd.ShaAvArenaV2.NSA

namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Growth

theorem horizon_inf : 0 < W1.horizonH ∧ Much 2 1 W1.horizonH := by
  have p : (0 : Hy ℝ) < W1.horizonH := by
    have e := (hnatCast_lt (α:=ℝ)).mpr (horizonN_gt 0)
    rw [hnatCast_std, Nat.cast_zero] at e
    exact e
  have e := W1.Scale.below ⊥
  rw [W1.Scale.v_bot] at e
  exact ⟨p,e⟩

theorem horizon_two_le : 2 ≤ W1.horizonH := by
  have e := (hnatCast_lt (α:=ℝ)).mpr (horizonN_gt 2)
  rw [hnatCast_std, Nat.cast_ofNat] at e
  exact e.le

theorem testable_iff_card (I : Obj.{0}) [fin : HFinite I] :
    Testable I ↔ Grow W1.horizonH (hnatToReal (hcard I)) 1 := by
  unfold Grow
  rw [abs_of_pos horizon_inf.1, max_eq_right horizon_two_le,
    abs_of_nonneg (trop_hnatCast _), abs_one]
  simp only [mul_one]
  have e (n : ℕ) : hnatToReal (hcard I) ≤ W1.horizonH ^ n ↔ underN W1.horizonN (hcard I) n := by
    rw [W1.horizonH, ← hnatToReal_pow, hnatToReal_le]
    rfl
  simp only [e]
  exact ⟨fun h => h.card, fun h => ⟨fin.out,h⟩⟩

theorem testable_card (I : Obj.{0}) [h : Testable I] :
    Grow W1.horizonH (hnatToReal (hcard I)) 1 := by
  letI : HFinite I := ⟨h.finite⟩
  exact (testable_iff_card I).mp h

theorem testable_of_bound {I : Obj.{0}} [fin : HFinite I]
    (h : hnatToReal (hcard I) ≤ W1.horizonH) : Testable I :=
  ⟨fin.out,1,by rw [underN, pow_one]; exact hnatToReal_le.mp h⟩

theorem testable_of_small {G : W1.Scale} {I : Obj.{0}} (h : G.Small I) : Testable I := by
  letI : HFinite I := ⟨h.1⟩
  apply testable_of_bound
  have e : Much G.v (hnatToReal (hcard I)) W1.horizonH :=
    Grow.trans_much h.2 G.below
  have b := e.abs_lt
  rw [abs_of_nonneg (trop_hnatCast _), abs_of_pos horizon_inf.1] at b
  exact b.le

instance testable_prod (A B : Obj.{0}) [ha : Testable A] [hb : Testable B] :
    Testable (ProdObj A B) := by
  letI : HFinite A := ⟨ha.finite⟩
  letI : HFinite B := ⟨hb.finite⟩
  apply (testable_iff_card _).mpr
  rw [hcard_prod, hnatToReal_mul]
  simpa using (testable_card A).mul (testable_card B)

instance testable_sub (A : Obj.{0}) (p : IPred A) [ha : Testable A] :
    Testable (ISub p) := by
  letI : HFinite A := ⟨ha.finite⟩
  obtain ⟨n,hn⟩ := ha.card
  exact ⟨(inferInstance : HFinite (ISub p)).out,n,(hcard_isub p ha.finite).trans hn⟩

end Conjectures.Bsd.ShaInitialV2.W2

namespace Conjectures.Bsd.ShaInitialV2.W1.Scale
variable (G : Scale) (I : Obj.{0})

theorem small_hFinite (h : G.Small I) : HFinite I := ⟨h.1⟩
theorem small_mod (h : G.Small I) : G.Mod (hnatToReal (hcard I)) := h.2
theorem Small.testable (h : G.Small I) : W2.Testable I := W2.testable_of_small h

end Conjectures.Bsd.ShaInitialV2.W1.Scale
