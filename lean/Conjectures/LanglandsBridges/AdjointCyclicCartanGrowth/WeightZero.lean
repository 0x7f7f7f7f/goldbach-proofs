import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.HighBasics
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Form

noncomputable section
open scoped Classical
open EIC
namespace ACG

private def dualCartan : I → L :=
  ![![30,15,20,10,24,18,12,6], ![15,8,10,5,12,9,6,3],
    ![20,10,14,7,16,12,8,4], ![10,5,7,4,8,6,4,2],
    ![24,12,16,8,20,15,10,5], ![18,9,12,6,15,12,8,4],
    ![12,6,8,4,10,8,6,3], ![6,3,4,2,5,4,3,2]]

private theorem dual_ip : ∀ i j : I, ip (e i) (dualCartan j) = if i = j then 1 else 0 := by
  decide +kernel

private theorem dual_sum {K : Type} [Field K] (u : I → K) (j : I) :
    ∑ i, charge (e i) (cor K (dualCartan j)).1 * u i = u j := by
  simp [charge_cor, dual_ip]

private def oppositeRoot (a : Root) : Root := ⟨-a.val, rt_neg a.property⟩

private theorem root_cost_pos (a : Root) : 0 < cost (.inl a) := by
  have hn : ht a.val ≠ 0 := by
    rcases root_sign a.property with hp | hp
    · exact hp.ht_pos.ne'
    · have hh := hp.ht_pos
      rw [ht_neg] at hh
      omega
  exact pow_pos (Int.natAbs_pos.mpr hn) 2

private theorem cart_ad_entry {K : Type} [Field K] (x y : Space K) (i : I) :
    (ad x y).1 i = ∑ a : Root, x.2 a * (-(coord y (-a.val) * (a.val i : K))) := by
  rw [ad, LinearMap.add_apply, LinearMap.sum_apply, Prod.fst_add, Prod.fst_sum,
    Pi.add_apply, Finset.sum_apply]
  change 0 + _ = _
  rw [zero_add]
  rfl

private theorem double_cart_high {K : Type} [Field K] (h : I → K) (i : I) :
    (fun x : ↥(Cone K) => (ad x.val (ad x.val (cart h))).1 i) ∈ high K 0 := by
  have he : (fun x : ↥(Cone K) => (ad x.val (ad x.val (cart h))).1 i) =
      ∑ a : Root, (charge (-a.val) h * (a.val i : K)) •
        pairV K (.inl a) (.inl (oppositeRoot a)) := by
    funext x
    rw [cart_ad_entry, ad_cart_right, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coord_neg, coord_rt _ (rt_neg a.property)]
    change x.val.2 a * (-(-(charge (-a.val) h * x.val.2 (oppositeRoot a)) * (a.val i : K))) =
      (charge (-a.val) h * (a.val i : K)) * (x.val.2 a * x.val.2 (oppositeRoot a))
    ring
  rw [he]
  apply (high K 0).sum_mem
  intro a _
  apply (high K 0).smul_mem
  exact pair_high K _ _ (Nat.add_pos_left (root_cost_pos a) _)

theorem straight_zero (K : Type) [Field K] [CharZero K] (i j : I) :
    pairV K (.inr i) (.inr j) ∈ high K 0 := by
  let h := (cor K (dualCartan j)).1
  have hmul : (-2 : K) • pairV K (.inr i) (.inr j) =
      (fun x : ↥(Cone K) => (ad x.val (ad x.val (cart h))).1 i) := by
    funext x
    rw [extremal_cart, Prod.smul_fst, Pi.smul_apply, dual_sum]
    change (-2 : K) * (x.val.1 i * x.val.1 j) = (-2 * x.val.1 j) * x.val.1 i
    ring
  apply ((high K 0).smul_mem_iff (neg_ne_zero.mpr (two_ne_zero : (2 : K) ≠ 0))).mp
  rw [hmul]
  exact double_cart_high h i

end ACG
