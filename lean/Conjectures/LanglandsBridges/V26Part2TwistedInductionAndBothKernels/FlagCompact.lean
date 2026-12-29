import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.FlagStep

/-! Compact representatives for both spaces of flags. The even group is
used as an abstract subgroup, so no assertion of topological closedness
via the parity condition on ranks is required. -/
noncomputable section
namespace TJ.Flag
open LiuInert LiuInert.Inert LiuInert.IW
open Topology
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n m : ℕ}
  {g : G →* M k n} {H : Subgroup G}
namespace Data
variable (D : Data g H m)

open scoped Pointwise
variable [LocallyCompactSpace k] [TopologicalSpace G] [IsTopologicalGroup G]
    (emb : Topology.IsClosedEmbedding g)
include emb

theorem stages (l : ℕ) (hl : l ≤ m) :
    ∃ C : Set G, IsCompact C ∧ C ⊆ H ∧ ∀ a ∈ H, ∃ t ∈ C, D.Stage l (t*a) := by
  induction l with
  | zero =>
    exact ⟨{1},isCompact_singleton,Set.singleton_subset_iff.mpr H.one_mem,
      fun _ _ => ⟨1,rfl,fun i hi => (Nat.not_lt_zero _ hi).elim⟩⟩
  | succ l ih =>
    let i : Fin m := ⟨l,hl⟩
    obtain ⟨C,hc,hC,hs⟩ := ih (Nat.le_of_succ_le hl)
    obtain ⟨V,hv,hV,hm⟩ := D.cover emb i
    refine ⟨V*C,hv.mul hc,?_,?_⟩
    · rintro _ ⟨v,hv',t,ht,rfl⟩
      exact H.mul_mem (hV hv') (hC ht)
    intro a ha
    obtain ⟨t,ht,ha'⟩ := hs a ha
    obtain ⟨c,hcn,hcx⟩ := D.normalized (i:=i) (H.mul_mem (hC ht) ha) ha'
    obtain ⟨v,hv',hmv⟩ := hm _ hcx
    refine ⟨v*t,⟨v,hv',t,ht,rfl⟩,?_⟩
    rw [mul_assoc]
    exact D.advance ha' hcn hmv

theorem compact :
    ∃ C : Set G, IsCompact C ∧ C ⊆ H ∧ ∀ a ∈ H, ∃ b ∈ H, D.Stage m b ∧ ∃ t ∈ C, a=b*t := by
  obtain ⟨C,hc,hC,hs⟩ := D.stages emb m le_rfl
  refine ⟨C,hc,hC,fun a ha => ?_⟩
  obtain ⟨t,ht,hs'⟩ := hs _ (H.inv_mem ha)
  exact ⟨(t*a⁻¹)⁻¹,H.inv_mem (H.mul_mem (hC ht) (H.inv_mem ha)),D.stage_inv hs',t,ht,
    by simp [mul_assoc]⟩

end Data

theorem clean_all : Clean (⊤ : Submodule k (P k n)) := by
  intro x _ hq h
  have he (i : J n) : x (e i) = 0 := by
    rw [← fpol x i,pol_swap]
    exact h _ (Submodule.mem_top)
  have hf (i : J n) : x (f i) = 0 := by
    rw [← epol x i,pol_swap]
    exact h _ (Submodule.mem_top)
  have hz : x z = 0 := by simpa [Q,he] using hq
  funext i
  rcases i with j|j|⟨⟩
  · exact he j
  · exact hf j
  exact hz

def big (hg : model g) : Data g ⊤ (2*n) where
  hg := hg
  tag := id
  inj := Function.injective_id
  T := ⊤
  clean := clean_all
  dim := by
    rw [finrank_top]
    simp only [P,I,J,Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_fin,
      Fintype.card_unit]
    omega
  left := fun _ => Submodule.mem_top
  right := fun _ => Submodule.mem_top
  stable := fun _ _ _ _ => Submodule.mem_top
  lift := by
    intro a _ b _ ha hb
    obtain ⟨h,he⟩ := pair_lift hg ha hb
    exact ⟨h,Subgroup.mem_top _,he⟩

variable {L : P k n →ₗ[k] k}

def small (hn : 2 ≤ n) (hg : model g) (hs : Hspec g L H)
    (hz : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hl : ∀ i : Fin (n-1), L (std (e (Inert.tail i))) = 0 ∧
      L (std (f (Inert.tail i))) = 0) : Data g H (n-1) where
  hg := hg
  tag := Inert.tail
  inj := by
    intro i j he
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val he)
  T := space L
  clean := fun x hx _ h => hz _ hx h
  dim := by have := space_dim_ge L; omega
  left := by
    intro i
    refine ⟨(mid_eq _).mpr ?_,(hl i).1⟩
    intro j hj
    rw [std_ap,ite_eq_right (by rintro rfl;exact hj (lev_tail i))]
  right := by
    intro i
    refine ⟨(mid_eq _).mpr ?_,(hl i).2⟩
    intro j hj
    rw [std_ap,ite_eq_right (by rintro rfl;exact hj (lev_tail_f i))]
  stable := fun a ha => ((hs a).mp ha).1
  lift := by
    intro a ha b hb haq hbq
    by_cases h : ∃ x, (reflM b).mulVec ((reflM a).mulVec x) ≠ x
    · obtain ⟨x,hx⟩ := h
      exact pair_mem hg hz hs ha hb (free_of_motion haq hbq hx) haq hbq
    push Not at h
    refine ⟨1,H.one_mem,?_⟩
    ext i j
    rw [← mul_std (g 1) i j,← mul_std (reflM b * reflM a) i j,map_one,
      Matrix.one_mulVec,← Matrix.mulVec_mulVec,h]

def upper (g : G →* M k n) (a : G) :=
  ∀ i : Fin (n-1), ∀ j : I n,
    g a j (e (Inert.tail i)) ≠ 0 → ∃ r : Fin (n-1), r ≤ i ∧ j = e (Inert.tail r)

variable [LocallyCompactSpace k] [TopologicalSpace G] [IsTopologicalGroup G]
    (emb : Topology.IsClosedEmbedding g)
include emb

theorem ambient (hg : model g) :
    ∃ C : Set G, IsCompact C ∧ ∀ a : G, ∃ b ∈ parSub hg, ∃ c ∈ C, a=b*c := by
  obtain ⟨C,hc,_,h⟩ := (big hg).compact emb
  refine ⟨C,hc,fun a => ?_⟩
  obtain ⟨b,_,hb,ht⟩ := h a (Subgroup.mem_top _)
  refine ⟨b,bpar (btest hg ?_),ht⟩
  intro i t hi
  apply hb i i.isLt t
  rintro ⟨j,hj,rfl⟩
  rw [ge] at hi
  change i.val < j.val at hi
  omega

theorem middle_group (hn : 2 ≤ n) (hg : model g) (hs : Hspec g L H)
    (hz : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hl : ∀ i : Fin (n-1), L (std (e (Inert.tail i))) = 0 ∧
      L (std (f (Inert.tail i))) = 0) :
    ∃ C : Set G, IsCompact C ∧ C ⊆ H ∧
      ∀ a ∈ H, ∃ b ∈ H, upper g b ∧ ∃ c ∈ C, a=b*c := by
  obtain ⟨C,hc,hC,h⟩ := (small hn hg hs hz hl).compact emb
  refine ⟨C,hc,hC,fun a ha => ?_⟩
  obtain ⟨b,hb,hb',ht⟩ := h a ha
  refine ⟨b,hb,?_,ht⟩
  intro i j hij
  by_contra hno
  apply hij
  apply hb' i i.isLt j
  rintro ⟨r,hr,he⟩
  exact hno ⟨r,Nat.le_of_lt_succ hr,he⟩

end TJ.Flag
