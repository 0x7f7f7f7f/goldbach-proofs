import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Wall

/-
SPDX-License-Identifier: Apache-2.0
Use rational signs on the two sides to choose countably many crossing times.
-/
namespace SepDims359.Wall
open Set Topology
variable {D : Coloring} (B : Wall D)

def L (z : Step) := vertical D z ⁻¹' B.left
def R (z : Step) := vertical D z ⁻¹' B.right

theorem open_L (z : Step) : IsOpen (B.L z) := B.ol.preimage (vertical_continuous _ _)
theorem open_R (z : Step) : IsOpen (B.R z) := B.oright.preimage (vertical_continuous _ _)

def Crossing (z : Step) (t : ℝ) := t ∈ closure (B.L z) ∧ t ∈ closure (B.R z)

theorem on_border {z : Step} {t : ℝ} (cross : B.Crossing z t) :
    vertical D z t ∈ B.border := by
  rw [B.edge]
  constructor
  · intro h
    obtain ⟨y,hy,yr⟩ := mem_closure_iff.mp cross.2 _ (B.open_L z) h
    exact disjoint_left.mp B.dis hy yr
  · intro h
    obtain ⟨y,hy,yl⟩ := mem_closure_iff.mp cross.1 _ (B.open_R z) h
    exact disjoint_left.mp B.dis yl hy

private theorem cover (z : Step) : univ ⊆ closure (B.L z) ∪ closure (B.R z) := by
  by_contra bad
  obtain ⟨x,_,hx⟩ := not_subset.mp bad
  let O := (closure (B.L z) ∪ closure (B.R z))ᶜ
  have op : IsOpen O := (isClosed_closure.union isClosed_closure).isOpen_compl
  obtain ⟨a,b,ab,sub⟩ := op.exists_Ioo_subset ⟨x,hx⟩
  obtain ⟨u,au,ub⟩ := exists_between ab
  obtain ⟨v,uv,vb⟩ := exists_between ub
  apply B.no_vertical z uv
  intro t ht
  have nope := sub (show t ∈ Ioo a b from ⟨au.trans_le ht.1,ht.2.trans_lt vb⟩)
  exact (B.edge _).mpr ⟨fun h => nope (Or.inl (subset_closure h)),
    fun h => nope (Or.inr (subset_closure h))⟩

theorem crossing_between (z : Step) {a b : ℝ} (ha : a ∈ B.L z) (hb : b ∈ B.R z) :
    ∃ t ∈ uIcc a b, B.Crossing z t :=
  isPreconnected_closed_iff.mp isPreconnected_uIcc _ _ isClosed_closure isClosed_closure
    ((subset_univ _).trans (B.cover z)) ⟨a,left_mem_uIcc,subset_closure ha⟩
    ⟨b,right_mem_uIcc,subset_closure hb⟩

private theorem rational_near {S : Set ℝ} (o : IsOpen S) {t : ℝ} (ht : t ∈ closure S)
    {ε : ℝ} (ep : 0 < ε) : ∃ q : ℚ, (q : ℝ) ∈ S ∧ dist (q : ℝ) t < ε := by
  have h : (S ∩ Metric.ball t ε).Nonempty := by
    obtain ⟨x,hx,mem⟩ := mem_closure_iff.mp ht _ Metric.isOpen_ball (Metric.mem_ball_self ep)
    exact ⟨x,mem,hx⟩
  obtain ⟨_,⟨s,d⟩,⟨q,rfl⟩⟩ := (show Dense (range (fun q : ℚ => (q : ℝ))) from Rat.denseRange_cast).inter_open_nonempty _
    (o.inter Metric.isOpen_ball) h
  exact ⟨q,s,d⟩

theorem near_crossing {z : Step} {t : ℝ} (h : B.Crossing z t) {ε : ℝ} (ep : 0 < ε) :
    ∃ a b : ℚ, (a : ℝ) ∈ B.L z ∧ (b : ℝ) ∈ B.R z ∧
      ∀ s ∈ uIcc (a : ℝ) b, dist s t ≤ ε := by
  obtain ⟨a,ha,da⟩ := rational_near (B.open_L z) h.1 ep
  obtain ⟨b,hb,db⟩ := rational_near (B.open_R z) h.2 ep
  rw [Real.dist_eq, abs_lt] at da db
  have sub : uIcc (a : ℝ) b ⊆ Icc (t-ε) (t+ε) := uIcc_subset_Icc
    ⟨by linarith [da.1],by linarith [da.2]⟩ ⟨by linarith [db.1],by linarith [db.2]⟩
  refine ⟨a,b,ha,hb,fun s hs => ?_⟩
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [(sub hs).1],by linarith [(sub hs).2]⟩

theorem times :
    ∃ t : Step → ℚ → ℚ → ℝ, ∀ z (a b : ℚ), (a : ℝ) ∈ B.L z → (b : ℝ) ∈ B.R z →
      t z a b ∈ uIcc (a : ℝ) b ∧ B.Crossing z (t z a b) := by
  classical
  have ex (z : Step) (a b : ℚ) : ∃ s : ℝ, (a : ℝ) ∈ B.L z → (b : ℝ) ∈ B.R z →
      s ∈ uIcc (a : ℝ) b ∧ B.Crossing z s := by
    by_cases h : (a : ℝ) ∈ B.L z ∧ (b : ℝ) ∈ B.R z
    · obtain ⟨s,hs⟩ := B.crossing_between z h.1 h.2
      exact ⟨s,fun _ _ => hs⟩
    · exact ⟨0,fun l r => (h ⟨l,r⟩).elim⟩
  choose t ht using ex
  exact ⟨t,ht⟩

end SepDims359.Wall
