import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Common
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.GradingBasic
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Bounds
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Ad

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [CommRing K] {a : L} {m n v : Space K} {d : ℤ}

-- The Cartan component has degree zero, and the degree of a root is its last coordinate.
private def atLeast (d : ℤ) (v : Space K) : Prop :=
  (0 < d → v.1 = 0) ∧ ∀ b : L, b 6 < d → coord v b = 0

private theorem out_raises (ha : out a) (hv : atLeast d v) :
    atLeast (d + 1) (rootOp K a v) := by
  have ha₆ := ha.2
  constructor
  · intro hd
    have he : (-a) 6 < d := by rw [Pi.neg_apply]; omega
    funext i
    change -(coord v (-a) * (a i : K)) = 0
    rw [hv.2 _ he, zero_mul, neg_zero]
  · intro b hb
    by_cases hr : Rt b
    · have he : (b - a) 6 < d := by rw [Pi.sub_apply]; omega
      rw [coord_rootOp a v hr, hv.2 _ he, mul_zero, add_zero]
      split
      · subst b
        rw [hv.1 (by omega), charge_zero, neg_zero]
      · rfl
    · exact coord_not _ hr

private theorem ad_raises (hm : top m) (hv : atLeast d v) : atLeast (d + 1) (ad m v) := by
  rw [ad, hm.1, torOp_zero, zero_add, LinearMap.sum_apply]
  have hterm (b : Root) : atLeast (d + 1) ((m.2 b • rootOp K b.val) v) := by
    rw [LinearMap.smul_apply]
    by_cases hb : out b.val
    · have hr := out_raises hb hv
      constructor
      · intro hd
        rw [Prod.smul_fst, hr.1 hd, smul_zero]
      · intro c hc
        rw [coord_smul, hr.2 c hc, mul_zero]
    · have hz : m.2 b = 0 := (coord_rt m b.property).symm.trans (hm.2 _ hb)
      rw [hz, zero_smul]
      exact ⟨fun _ => rfl, fun c _ => coord_zero c⟩
  constructor
  · intro hd
    rw [Prod.fst_sum]
    exact Finset.sum_eq_zero (fun b _ => (hterm b).1 hd)
  · intro c hc
    rw [coord_sum]
    exact Finset.sum_eq_zero (fun b _ => (hterm b).2 c hc)

private theorem atLeast_two_zero (hv : atLeast 2 v) : v = 0 := by
  apply space_ext
  · intro i
    rw [hv.1 (by decide)]
    rfl
  · intro b hb
    have h := degree_bound hb
    rw [hv.2 b (by omega), coord_zero]

theorem ad_top (hm : top m) (hn : top n) : ad m n = 0 := by
  have h : atLeast 1 n := by
    refine ⟨fun _ => hn.1, fun b hb => hn.2 b ?_⟩
    exact fun he => (ne_of_lt hb) he.2
  exact atLeast_two_zero (ad_raises hm h)

theorem positive_triple {k : Space K} (hk : top k) (hm : top m) (hn : top n) (v : Space K) :
    ad k (ad m (ad n v)) = 0 := by
  have h : atLeast (-1) v := by
    refine ⟨fun hd => by omega, fun b hb => coord_not _ ?_⟩
    exact fun hr => (not_lt_of_ge (degree_bound hr).1) hb
  apply atLeast_two_zero
  simpa only [neg_add_cancel, zero_add, one_add_one_eq_two] using
    ad_raises hk (ad_raises hm (ad_raises hn h))

end EFC
