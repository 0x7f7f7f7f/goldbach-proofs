import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve

open Conjectures.Bsd.ShaInitialV2

-- The mass law ranges over every positive moderate width. Residues of
-- positive coefficient-field elements therefore cannot be bounded by B.
private theorem unboundedWidths (G : W1.Scale) (B c : G.R) (hc : c = 1)
    (d : W1.Hy ℝ → G.R)
    (mass : ∀ {x : W1.Hy ℝ}, 0 < x ∧ G.Mod x → d x = c * W2.ScaleExt.res G x)
    (bound : ∀ x, d x ≤ c * B) : False := by
  let w : G.R := max 0 B + 1
  have hw : 0 < w := lt_of_le_of_lt (le_max_left 0 B) (lt_add_one _)
  have hb : B < w := lt_of_le_of_lt (le_max_right 0 B) (lt_add_one _)
  have hm : G.Mod w.val := W2.ScaleExt.mod_mem (G := G) w.property
  have he := mass (x := w.val) ⟨hw, hm⟩
  have h := bound w.val
  rw [he, W2.ScaleExt.res_val, hc, one_mul, one_mul] at h
  exact hb.not_ge h

-- Invited script from Conjectures/Bsd/ShaAvImpossibleV2GlueToArena.lean, lines 197–433.
-- Goldbach-Proofs commit 3961b3d152 (jiazhenz026), namespace renamed.
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvImpossibleV1
open Filter

noncomputable section
namespace R9InvitedScript

abbrev SF := Conjectures.Bsd.ShaAvArenaV2.ShelfModel.Stage.first
abbrev Smp := Conjectures.Bsd.ShaAvArenaV2.ShelfModel.Sample

theorem idxGe (k : ℕ) : ∀ᶠ i in base SF, k ≤ i.idx := by
  have h := Conjectures.Bsd.ShaAvArenaV2.ShelfModel.idx_ge (fun _ => k)
  exact h

def pE (i : Smp) : ℕ := i.idx ^ (1000000000 + 1)
def qb (i : Smp) : ℕ := 2 ^ pE i
def cardF (i : Smp) : ℕ := 2 ^ (i.idx * qb i)

def mS : Hy ℕ := germ SF cardF
def SS : Obj.{0} := HFin mS

theorem tokSS : SS.token = g SF (fun i => Fin (cardF i)) := by
  rw [SS, HFin, Obj.token_ofToken, mS, germ, Equiv.apply_symm_apply]
  exact G.map_g _ _ _

theorem tokFin : (FintObj SS).token = g SF (fun i => Fintype (Fin (cardF i))) := by
  rw [FintObj, obj₁, Obj.token_ofToken, tokSS]
  exact G.map_g _ _ _

theorem tokDec : (DecEqObj SS).token = g SF (fun i => DecidableEq (Fin (cardF i))) := by
  rw [DecEqObj, obj₁, Obj.token_ofToken, tokSS]
  exact G.map_g _ _ _

instance idxSS : HIdx SS where
  idxFin := fromPayload _ (pay SF (fun i => (inferInstance : Fintype (Fin (cardF i)))))
    ((tok_pay _ _).trans tokFin.symm)
  idxDec := fromPayload _ (pay SF (fun i => (inferInstance : DecidableEq (Fin (cardF i)))))
    ((tok_pay _ _).trans tokDec.symm)

theorem cardF_pos (i : Smp) : 0 < cardF i := by
  unfold cardF; positivity

theorem neSS : Nonempty SS :=
  ⟨fromPayload _ (pay SF (fun i => (⟨0, cardF_pos i⟩ : Fin (cardF i))))
    ((tok_pay _ _).trans tokSS.symm)⟩

theorem hcardSS : hcard SS = germ SF cardF := by
  rw [hcard, tokSS]
  change germ SF (fun i => Nat.card (Fin (cardF i))) = germ SF cardF
  apply germ_eq.mpr
  exact Eventually.of_forall fun i => Nat.card_eq_fintype_card.trans (Fintype.card_fin _)

def nn : Hy ℕ := scriptQN 1000000000

theorem nnEq : nn = germ SF (fun i => 2 ^ qb i) := by
  simp only [nn, scriptQN, scriptQbits, scriptIdx, hyMap_germ]
  rfl

theorem zeroGerm (x : Smp → ℝ) (hx : ∀ᶠ i in base SF, 0 ≤ x i) : (0 : Hy ℝ) ≤ germ SF x := by
  change hyPred₂ (· ≤ ·) (std 0) (germ SF x)
  rw [← germ_const SF (0 : ℝ)]
  exact (hyPred₂_iff (· ≤ ·)).mpr hx

theorem twoGerm : (2 : Hy ℝ) = germ SF (fun _ => (2 : ℝ)) := by
  rw [germ_const]
  change std ((2 : ℕ) : ℝ) = std (2 : ℝ)
  norm_num

theorem muchG (x y : Smp → ℝ) (hx : ∀ᶠ i in base SF, 0 ≤ x i)
    (h : ∀ k : ℕ, ∀ᶠ i in base SF, 2 ^ k * x i < y i) :
    Much 2 (germ SF x) (germ SF y) := by
  rintro ⟨k, hk⟩
  have h2 : |(2 : Hy ℝ)| = 2 := abs_of_pos two_pos
  rw [h2, max_self, abs_of_nonneg (zeroGerm x hx), twoGerm] at hk
  have hk' := (le_abs_self _).trans hk
  change hyPred₂ (· ≤ ·) (germ SF y)
    (hyMap₂ (· * ·) (hyMap (fun z => z ^ k) (germ SF fun _ => (2 : ℝ))) (germ SF x)) at hk'
  rw [hyMap_germ, hyMap₂_germ, hyPred₂_iff] at hk'
  obtain ⟨i, h1, h2⟩ := ((h k).and hk').exists
  exact absurd h2 (not_le.mpr h1)


theorem pE_ge (i : Smp) : i.idx ≤ pE i := Nat.le_self_pow (by norm_num) _

theorem hnnR : hnatToReal nn = germ SF (fun i => ((2 ^ qb i : ℕ) : ℝ)) := by
  rw [nnEq, hnatToReal, hyMap_germ]

theorem hcardR : hnatToReal (hcard SS) = germ SF (fun i => ((cardF i : ℕ) : ℝ)) := by
  rw [hcardSS, hnatToReal, hyMap_germ]

theorem fitsLarge : Much 2 (1 : Hy ℝ) (hnatToReal nn) := by
  rw [hnnR, show (1 : Hy ℝ) = germ SF (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
  refine muchG _ _ (Eventually.of_forall fun _ => zero_le_one) fun k => ?_
  filter_upwards [idxGe (k + 1)] with i hi
  rw [mul_one]
  have h1 : k < qb i := by
    have := pE_ge i
    have := Nat.lt_two_pow_self (n := pE i)
    unfold qb; omega
  have h2 : (2 : ℝ) ^ k < (2 : ℝ) ^ qb i := pow_lt_pow_right₀ (by norm_num) h1
  exact_mod_cast h2

theorem three_lt (P : ℕ) (hP : 4 ≤ P) : 3 * P < 2 ^ P := by
  induction P, hP using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

theorem fitsSmall : Much 2 (hlog (hnatToReal (hcard SS))) (hnatToReal nn) := by
  rw [hnnR, hcardR, hlog, hyMap_germ]
  refine muchG _ _ (Eventually.of_forall fun i => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (cardF_pos i).ne')) fun k => ?_
  filter_upwards [idxGe (k + 4)] with i hi
  have hp := pE_ge i
  have hc : Real.log ((cardF i : ℕ) : ℝ) = (i.idx * qb i : ℕ) * Real.log 2 := by
    rw [cardF, Nat.cast_pow, Real.log_pow]; push_cast; ring
  rw [hc]
  have hl : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : 2 ^ k * (i.idx * qb i) < 2 ^ qb i := by
    have e1 : 2 ^ k * (i.idx * qb i) ≤ 2 ^ i.idx * (2 ^ i.idx * 2 ^ pE i) := by
      apply Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact Nat.mul_le_mul (Nat.lt_two_pow_self).le le_rfl
    have e2 : 2 ^ i.idx * (2 ^ i.idx * 2 ^ pE i) = 2 ^ (i.idx + i.idx + pE i) := by
      rw [pow_add, pow_add]; ring
    have e3 : i.idx + i.idx + pE i < qb i := by
      have := three_lt (pE i) (by omega)
      unfold qb; omega
    have e4 : 2 ^ (i.idx + i.idx + pE i) < 2 ^ qb i := Nat.pow_lt_pow_right (by norm_num) e3
    omega
  have hR : (2 : ℝ) ^ k * ((i.idx * qb i : ℕ) : ℝ) < ((2 ^ qb i : ℕ) : ℝ) := by exact_mod_cast hN
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ k * ((i.idx * qb i : ℕ) : ℝ) := by positivity
  calc (2 : ℝ) ^ k * (((i.idx * qb i : ℕ) : ℝ) * Real.log 2)
      = ((2 : ℝ) ^ k * ((i.idx * qb i : ℕ) : ℝ)) * Real.log 2 := by ring
    _ ≤ (2 : ℝ) ^ k * ((i.idx * qb i : ℕ) : ℝ) := mul_le_of_le_one_right hpos hl.le
    _ < _ := hR

theorem roomSS : Room SS nn := by
  refine ⟨⟨germ SF (fun i => i.idx * qb i), ?_⟩, fun k => ?_⟩
  · rw [hcardSS, hyMap_germ]; rfl
  · rw [hcardSS, nnEq, hyMap_germ]
    change hyPred₂ (· ≤ ·) _ _
    rw [hyPred₂_iff]
    filter_upwards [idxGe k] with i hi
    rw [← pow_mul, cardF, mul_comm (i.idx)]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hi)


abbrev KQ := CyclotomicField 4 ℚ

instance neZ4 : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩

instance cycKQ : IsCyclotomicExtension {4} ℚ KQ := CyclotomicField.isCyclotomicExtension 4 ℚ

theorem existsI : ∃ x : KQ, x ^ 2 = -1 := by
  have hz := IsCyclotomicExtension.zeta_spec 4 ℚ KQ
  refine ⟨IsCyclotomicExtension.zeta 4 ℚ KQ, ?_⟩
  set z := IsCyclotomicExtension.zeta 4 ℚ KQ
  have h4 : (z ^ 2) * (z ^ 2) = 1 := by
    rw [← pow_add]; exact hz.pow_eq_one
  have hne : z ^ 2 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by norm_num : (2 : ℕ) ≠ 0) (by norm_num)
  rcases mul_self_eq_one_iff.mp h4 with h | h
  · exact absurd h hne
  · exact h

theorem twoPowLe (y : ℕ) (hy : 32 ≤ y) : 2 * y ^ 4 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
      have hm3 : 32 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right _ hm
      have : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) _
      nlinarith
    rw [pow_succ 2 m]; omega

theorem cloudNat (i : Smp) (hi : 32 ≤ i.idx) :
    i.idx * qb i ≤ 2 ^ (2 ^ (i.idx ^ (510000000 + 1)) / i.idx ^ 650000000) := by
  set x := i.idx with hx
  have hx1 : 1 ≤ x := by omega
  have hP : x ≤ pE i := pE_ge i
  have hA : (x + pE i) * x ^ 650000000 ≤ 2 ^ (x ^ (510000000 + 1)) := by
    have e1 : (x + pE i) * x ^ 650000000 ≤ 2 * x ^ (1000000000 + 1 + 650000000) := by
      rw [pow_add x (1000000000 + 1)]
      have : x + pE i ≤ 2 * x ^ (1000000000 + 1) := by
        have h : pE i = x ^ (1000000000 + 1) := rfl
        omega
      calc (x + pE i) * x ^ 650000000 ≤ 2 * x ^ (1000000000 + 1) * x ^ 650000000 :=
            Nat.mul_le_mul_right _ this
        _ = _ := by ring
    have e2 : x ^ (1000000000 + 1 + 650000000) ≤ (x ^ (510000000 + 1)) ^ 4 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right hx1 (by norm_num)
    have e3 : 32 ≤ x ^ (510000000 + 1) := hi.trans (Nat.le_self_pow (by norm_num) _)
    have e4 := twoPowLe _ e3
    omega
  have hB : x + pE i ≤ 2 ^ (x ^ (510000000 + 1)) / x ^ 650000000 :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr hA
  calc x * qb i ≤ 2 ^ x * 2 ^ pE i := Nat.mul_le_mul (Nat.lt_two_pow_self).le le_rfl
    _ = 2 ^ (x + pE i) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hB

theorem cloudSS : hnatToReal (hcard SS) ≤ scriptCloud 650000000 := by
  rw [hcardR]
  simp only [scriptCloud, scriptSlack, hexp, hnatToReal, scriptQbits, scriptIdx, hyMap_germ,
    hyMap₂_germ]
  change hyPred₂ (· ≤ ·) _ _
  rw [hyPred₂_iff]
  filter_upwards [idxGe 32] with i hi
  have hN := cloudNat i hi
  set M := 2 ^ (2 ^ (i.idx ^ (510000000 + 1)) / i.idx ^ 650000000) with hM
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1; linarith
  calc ((cardF i : ℕ) : ℝ) = (2 : ℝ) ^ (i.idx * qb i) := by rw [cardF]; push_cast; rfl
    _ ≤ (Real.exp 1) ^ (i.idx * qb i) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp ((i.idx * qb i : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ Real.exp ((M : ℕ) : ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast hN)

def DD : Script where
  K := KQ
  field := inferInstance
  numberField := inferInstance
  galois := IsCyclotomicExtension.isGalois {4} ℚ KQ
  S := SS
  n := nn
  idx := idxSS
  ne := neSS
  fits := ⟨fitsLarge, fitsSmall⟩

theorem invDD : scriptInvites DD := ⟨existsI, rfl, cloudSS⟩

theorem roomDD : Room DD.S DD.n := roomSS

end R9InvitedScript
end

theorem Conjectures.Cuts.Refute7d31979bc0cc1fe91d75b208 : ¬ ((∃ κ₀ : ℝ, 10 ^ 12 ≤ κ₀ ∧ ∀ D : Conjectures.Bsd.ShaAvArenaV2.Script, Conjectures.Bsd.ShaAvImpossibleV1.scriptInvites D → Conjectures.Bsd.ShaAvArenaV2.Room D.S D.n → ∃ u : Conjectures.Bsd.ShaInitialV2.W4.Play, u.d = D ∧ u.κ = κ₀ ∧ Conjectures.Bsd.ShaInitialV2.W5.Play.Paid u)) := by
  rintro ⟨_, _, h⟩
  obtain ⟨u, _⟩ := h R9InvitedScript.DD R9InvitedScript.invDD R9InvitedScript.roomDD
  let z := u.z
  exact unboundedWidths z.G z.B z.unit z.unit_eq (fun x => (z.V x).dim)
    (fun {_} hx => z.pages.dim_V_mass hx) z.pages.dim_V_bound_mass
