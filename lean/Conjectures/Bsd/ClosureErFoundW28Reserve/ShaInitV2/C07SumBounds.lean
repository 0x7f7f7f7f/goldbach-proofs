import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07Sum
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07Bounds

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   RankCircuits/NSA/RSum.lean, Square/WC/Rebate.lean.
   Extremal summands give bounds through the residue, including the empty case. -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2.Cut7

open Filter Conjectures.Bsd.ShaAvArenaV2.NSA Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Square.Curve.Bundle ScaleExt

variable {A : Type} [Nonempty A] {G : W1.Scale} {u : HFinset (fixed A)}

theorem sumRaw_bounds (u : HFinset (fixed A)) (f : Arr (fixed A) HReal) :
    sumRaw u f = 0 ∨ ∃ i j : Hy A, i ∈ u ∧ j ∈ u ∧
      ieval f i * hnatToReal (HFinset.card u) ≤ sumRaw u f ∧
      sumRaw u f ≤ ieval f j * hnatToReal (HFinset.card u) := by
  classical
  obtain ⟨r,a,ha⟩ := exists_pay ((tok_payload u).trans (finset_at A Stage.first))
  obtain ⟨q,b,hb⟩ := exists_pay ((tok_payload f).trans
    (arrTok (fixed_at A r.stage) (fixed_at ℝ r.stage)))
  let j := q.stage
  let v := fun k => a (q k)
  have hu : payload u = pay j v := ha.symm.trans (pay_reidx q a).symm
  have hf : payload f = pay j b := hb.symm
  rw [sumRaw_at (fixed_at A j) hu hf, card_at (fixed_at A j) hu]
  rcases (Ultrafilter.eventually_or (f := uf.map (trim j))).mp
    (Eventually.of_forall fun k => Classical.em ((v k).Nonempty)) with hn|he
  · right
    have ex (k : Sample) : ∃ i l : A, (v k).Nonempty → i ∈ v k ∧ l ∈ v k ∧
        b k i * ((v k).card : ℝ) ≤ ∑ x ∈ v k, b k x ∧
        ∑ x ∈ v k, b k x ≤ b k l * ((v k).card : ℝ) := by
      by_cases hk : (v k).Nonempty
      · obtain ⟨i,hi,li⟩ := Finset.exists_min_image (v k) (b k) hk
        obtain ⟨l,hl,lu⟩ := Finset.exists_max_image (v k) (b k) hk
        refine ⟨i,l,fun _ => ⟨hi,hl,?_,?_⟩⟩
        · simpa only [Finset.sum_const,nsmul_eq_mul, mul_comm (b k i)] using
            (Finset.sum_le_sum (s := v k) (f := fun _ => b k i) (g := b k) li)
        · simpa only [Finset.sum_const,nsmul_eq_mul, mul_comm (b k l)] using
            (Finset.sum_le_sum (s := v k) (f := b k) (g := fun _ => b k l) lu)
      · exact ⟨Classical.arbitrary A,Classical.arbitrary A,fun h => (hk h).elim⟩
    choose i l h using ex
    have ev (x : Sample → A) : ieval f (germ j x) = germ j (fun k => b k (x k)) := by
      apply payload_inj (I := HReal)
      exact (evalPay (fixed_at ℝ j) hf (elem_at j x)).trans (elem_at j _).symm
    refine ⟨germ j i,germ j l,(mem_at (elem_at j i) hu).mpr (hn.mono fun k hk => (h k hk).1),
      (mem_at (elem_at j l) hu).mpr (hn.mono fun k hk => (h k hk).2.1),?_⟩
    rw [ev i,ev l,hnatToReal,hyMap_germ]
    have mul (x y : Sample → ℝ) : germ j x * germ j y = germ j (fun k => x k * y k) :=
      hyMap₂_germ (· * ·) _ _ _
    rw [mul,mul]
    exact ⟨(hyPred₂_iff (· ≤ ·)).mpr (hn.mono fun k hk => (h k hk).2.2.1),
      (hyPred₂_iff (· ≤ ·)).mpr (hn.mono fun k hk => (h k hk).2.2.2)⟩
  · left
    change _ = std (0 : ℝ)
    rw [← germ_const j (0 : ℝ),germ_eq]
    exact he.mono fun k hk => by simp [Finset.not_nonempty_iff_eq_empty.mp hk]

theorem c07_transfer_le {x y : Hy ℝ} {a b : G.R} (h : x ≤ y)
    (ha : G.EqMod x a.val) (hb : G.EqMod y b.val) : a ≤ b := by
  by_contra! hh
  have hlt : b.val < a.val := hh
  apply nontiny_mem (G.coefficient.sub_mem a.property b.property) (sub_ne_zero.mpr hlt.ne')
  have ht : G.Tiny (-(x-a.val) + (y-b.val)) := tiny_add (tiny_neg ha) hb
  apply tiny_of_abs_le ht
  change |a.val - b.val| ≤ |-(x-a.val) + (y-b.val)|
  rw [abs_of_pos (sub_pos.mpr hlt)]
  exact le_trans (by linarith only [h]) (le_abs_self _)

theorem c07_mul_approx {x y : Hy ℝ} {a : G.R} (hx : G.EqMod x a.val) (hy : G.Mod y) :
    G.EqMod (x*y) (a * res G y).val := by
  change G.Tiny (x*y - a.val * (res G y).val)
  rw [show x*y - a.val * (res G y).val =
    (x-a.val)*y + (y-(res G y).val)*a.val by ring]
  exact tiny_add (tiny_mul_mod hx hy) (tiny_mul_mod (res_approx hy) (mod_mem a.property))

theorem res_of_not_mod {x : Hy ℝ} (h : ¬ G.Mod x) : res G x = 0 := by
  unfold res
  exact dite_eq_right h

theorem sumOn_bounds (u : HFinset (fixed A)) [hu : Light G u] (f : Hy A → G.R) :
    sumOn u f = 0 ∨ ∃ i j : Hy A, i ∈ u ∧ j ∈ u ∧
      f i * res G (hnatToReal (HFinset.card u)) ≤ sumOn u f ∧
      sumOn u f ≤ f j * res G (hnatToReal (HFinset.card u)) := by
  classical
  by_cases h : ∃ z : Arr (fixed A) HReal, ∀ i, i ∈ u → G.EqMod (ieval z i) (f i).val
  · rw [sumOn_rep u f h]
    by_cases hm : G.Mod (sumRaw u h.choose)
    · rcases sumRaw_bounds u h.choose with hz | ⟨i,j,hi,hj,hlo,hup⟩
      · left
        rw [hz]
        exact res_val (0 : G.R)
      · exact Or.inr ⟨i,j,hi,hj,
          c07_transfer_le hlo (c07_mul_approx (h.choose_spec i hi) hu.bound) (res_approx hm),
          c07_transfer_le hup (res_approx hm) (c07_mul_approx (h.choose_spec j hj) hu.bound)⟩
    · left
      rw [res_of_not_mod hm]
  · left
    rw [sumOn,dite_eq_right h]

omit [Nonempty A] in
theorem card_res_nonneg (u : HFinset (fixed A)) : 0 ≤ res G (hnatToReal (HFinset.card u)) := by
  obtain ⟨j,x,hx⟩ := hy_single_germ (HFinset.card u)
  have h0 : 0 ≤ hnatToReal (HFinset.card u) := by
    rw [← hx]
    change hyPred₂ (· ≤ ·) (std (0 : ℝ)) (hyMap (fun n : ℕ => (n : ℝ)) _)
    rw [← germ_const j (0 : ℝ),hyMap_germ]
    exact (hyPred₂_iff _).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  by_cases hm : G.Mod (hnatToReal (HFinset.card u))
  · have he := res_approx (mod_zero G)
    rw [show res G 0 = 0 from res_val (0 : G.R)] at he
    exact c07_transfer_le h0 he (res_approx hm)
  · rw [res_of_not_mod hm]

theorem sumOn_nonneg (u : HFinset (fixed A)) [Light G u] {f : Hy A → G.R}
    (h : ∀ i, i ∈ u → 0 ≤ f i) : 0 ≤ sumOn u f := by
  rcases sumOn_bounds u f with hz | ⟨i,_,hi,_,hl,_⟩
  · exact hz.ge
  · exact (mul_nonneg (h i hi) (card_res_nonneg u)).trans hl

theorem sumOn_zero (u : HFinset (fixed A)) [Light G u] {f : Hy A → G.R}
    (h : ∀ i, i ∈ u → f i = 0) : sumOn u f = 0 := by
  rcases sumOn_bounds u f with hz | ⟨i,j,hi,hj,hl,hu⟩
  · exact hz
  · rw [h i hi,zero_mul] at hl
    rw [h j hj,zero_mul] at hu
    exact le_antisymm hu hl

end Conjectures.Bsd.ShaInitialV2.W2.Cut7
