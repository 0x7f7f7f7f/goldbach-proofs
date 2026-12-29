import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Rate
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Estimate
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.CoreLimit
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.TraceBound
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.CocycleBound
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.FilterRanks
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.DelBound
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.PBWRank

noncomputable section
open scoped Classical
open Module
namespace ACG

variable {A K X : Type} [Fintype A] [DecidableEq A] [Field K] [CharZero K]
  {N : A → A → Prop} {S : Finset A} {q : A → X → K} {b : A → ℕ}

theorem cyclic_bound (hg : GrowthData N S) (hb : BasisOK N b q) :
    40 ≤ rate (numH N) ∧ Est (rate (numH N)) (fun n => finrank K (DefTrace q n)) := by
  obtain ⟨hR,u,hu,he⟩ := rate_positive_eigen hg
  have hm := miss_small hg (by linarith : 0 < rate (numH N)) hu he
  have hd := core_trace_limit K hg hR hu he hm
  have h12 := hg.2.2.2.2.1
  have h248 := hg.2.2.2.2.2.1
  refine ⟨hR,estimate (b := fun n => finrank K (GraphTrace K N n)) hR hd hm
    (fun n => (filter_ranks hb n).1) (core_le_trace K N S) ?_ ?_⟩
  · intro n hn
    exact (trace_bound K hg hn).trans (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ h12) _) _)
  · intro n hn
    have h1 := cocycle_bound K hg hn
    have h2 := pbw_rank hg.1 hb (n+1)
    have h3 := del_bound (q := q) (n+1)
    have h4 := (filter_ranks hb (n+1)).2
    have h5 := Nat.mul_le_mul_right (finrank K (GraphTrace K N n)) h12
    have h6 := Nat.mul_le_mul_right (missN N S n) h248
    omega

end ACG
