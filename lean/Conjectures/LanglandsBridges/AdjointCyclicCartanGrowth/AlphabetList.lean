import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Alphabet
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RootOrder

noncomputable section
open scoped Classical
open EIC
namespace ACG

def posList : List L :=
  [
    ![0,0,0,0,0,0,0,1], ![0,0,0,0,0,0,1,0], ![0,0,0,0,0,1,0,0], ![0,0,0,0,1,0,0,0],
    ![0,0,0,1,0,0,0,0], ![0,0,1,0,0,0,0,0], ![0,1,0,0,0,0,0,0], ![1,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,1,1], ![0,0,0,0,0,1,1,0], ![0,0,0,0,1,1,0,0], ![0,0,1,1,0,0,0,0],
    ![1,0,0,0,1,0,0,0], ![1,0,1,0,0,0,0,0], ![1,1,0,0,0,0,0,0], ![0,0,0,0,0,1,1,1],
    ![0,0,0,0,1,1,1,0], ![1,0,0,0,1,1,0,0], ![1,0,1,0,1,0,0,0], ![1,0,1,1,0,0,0,0],
    ![1,1,0,0,1,0,0,0], ![1,1,1,0,0,0,0,0], ![0,0,0,0,1,1,1,1], ![1,0,0,0,1,1,1,0],
    ![1,0,1,0,1,1,0,0], ![1,0,1,1,1,0,0,0], ![1,1,0,0,1,1,0,0], ![1,1,1,0,1,0,0,0],
    ![1,1,1,1,0,0,0,0], ![1,0,0,0,1,1,1,1], ![1,0,1,0,1,1,1,0], ![1,0,1,1,1,1,0,0],
    ![1,1,0,0,1,1,1,0], ![1,1,1,0,1,1,0,0], ![1,1,1,1,1,0,0,0], ![2,1,1,0,1,0,0,0],
    ![1,0,1,0,1,1,1,1], ![1,0,1,1,1,1,1,0], ![1,1,0,0,1,1,1,1], ![1,1,1,0,1,1,1,0],
    ![1,1,1,1,1,1,0,0], ![2,1,1,0,1,1,0,0], ![2,1,1,1,1,0,0,0], ![1,0,1,1,1,1,1,1],
    ![1,1,1,0,1,1,1,1], ![1,1,1,1,1,1,1,0], ![2,1,1,0,1,1,1,0], ![2,1,1,0,2,1,0,0],
    ![2,1,1,1,1,1,0,0], ![2,1,2,1,1,0,0,0], ![1,1,1,1,1,1,1,1], ![2,1,1,0,1,1,1,1],
    ![2,1,1,0,2,1,1,0], ![2,1,1,1,1,1,1,0], ![2,1,1,1,2,1,0,0], ![2,1,2,1,1,1,0,0],
    ![2,1,1,0,2,1,1,1], ![2,1,1,0,2,2,1,0], ![2,1,1,1,1,1,1,1], ![2,1,1,1,2,1,1,0],
    ![2,1,2,1,1,1,1,0], ![2,1,2,1,2,1,0,0], ![2,1,1,0,2,2,1,1], ![2,1,1,1,2,1,1,1],
    ![2,1,1,1,2,2,1,0], ![2,1,2,1,1,1,1,1], ![2,1,2,1,2,1,1,0], ![3,1,2,1,2,1,0,0],
    ![2,1,1,0,2,2,2,1], ![2,1,1,1,2,2,1,1], ![2,1,2,1,2,1,1,1], ![2,1,2,1,2,2,1,0],
    ![3,1,2,1,2,1,1,0], ![3,2,2,1,2,1,0,0], ![2,1,1,1,2,2,2,1], ![2,1,2,1,2,2,1,1],
    ![3,1,2,1,2,1,1,1], ![3,1,2,1,2,2,1,0], ![3,2,2,1,2,1,1,0], ![2,1,2,1,2,2,2,1],
    ![3,1,2,1,2,2,1,1], ![3,1,2,1,3,2,1,0], ![3,2,2,1,2,1,1,1], ![3,2,2,1,2,2,1,0],
    ![3,1,2,1,2,2,2,1], ![3,1,2,1,3,2,1,1], ![3,2,2,1,2,2,1,1], ![3,2,2,1,3,2,1,0],
    ![3,1,2,1,3,2,2,1], ![3,2,2,1,2,2,2,1], ![3,2,2,1,3,2,1,1], ![4,2,2,1,3,2,1,0],
    ![3,1,2,1,3,3,2,1], ![3,2,2,1,3,2,2,1], ![4,2,2,1,3,2,1,1], ![4,2,3,1,3,2,1,0],
    ![3,2,2,1,3,3,2,1], ![4,2,2,1,3,2,2,1], ![4,2,3,1,3,2,1,1], ![4,2,3,2,3,2,1,0],
    ![4,2,2,1,3,3,2,1], ![4,2,3,1,3,2,2,1], ![4,2,3,2,3,2,1,1], ![4,2,2,1,4,3,2,1],
    ![4,2,3,1,3,3,2,1], ![4,2,3,2,3,2,2,1], ![4,2,3,1,4,3,2,1], ![4,2,3,2,3,3,2,1],
    ![4,2,3,2,4,3,2,1], ![5,2,3,1,4,3,2,1], ![5,2,3,2,4,3,2,1], ![5,3,3,1,4,3,2,1],
    ![5,2,4,2,4,3,2,1], ![5,3,3,2,4,3,2,1], ![5,3,4,2,4,3,2,1], ![6,3,4,2,4,3,2,1],
    ![6,3,4,2,5,3,2,1], ![6,3,4,2,5,4,2,1], ![6,3,4,2,5,4,3,1], ![6,3,4,2,5,4,3,2]]

theorem posList_length : posList.length = 120 := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem posList_nodup : posList.Nodup := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem posList_correct : ∀ a ∈ posList, Rt a ∧ ∀ i, 0 ≤ a i := by decide +kernel

private theorem posList_simple : ∀ i, e i ∈ posList := by decide +kernel

set_option maxHeartbeats 50000000 in
private theorem posList_closed :
    ∀ a ∈ posList, ∀ i, Rt (a + e i) → a + e i ∈ posList := by
  decide +kernel

private theorem posList_complete {a : L} (n : ℕ)
    (hr : Rt a) (hp : Positive a) (hn : ht a ≤ n) : a ∈ posList := by
  induction n generalizing a with
  | zero =>
    have := hp.ht_pos
    omega
  | succ n ih =>
    by_cases h : ∃ i, a = e i
    · obtain ⟨i, rfl⟩ := h
      exact posList_simple i
    obtain ⟨i, hb, hb'⟩ := simple_sub hr hp (not_exists.mp h)
    have hmem := ih hb hb' (by rw [ht_sub_simple]; omega)
    have hrt : Rt (a - e i + e i) := by rwa [sub_add_cancel]
    simpa only [sub_add_cancel] using posList_closed _ hmem i hrt

theorem mem_posList {a : L} : a ∈ posList ↔ Rt a ∧ Positive a := by
  constructor
  · intro h
    obtain ⟨hr, hn⟩ := posList_correct a h
    exact ⟨hr, hn, rt_ne_zero hr⟩
  · rintro ⟨hr, hp⟩
    exact posList_complete (ht a).toNat hr hp (Int.self_le_toNat _)

-- In the graph the eight simple roots occur in index order.
def graphPos : List L := (posList.take 8).reverse ++ posList.drop 8

theorem graphPos_perm : graphPos.Perm posList := by
  have h := (List.reverse_perm (posList.take 8)).append_right (posList.drop 8)
  rw [List.take_append_drop] at h
  exact h

theorem mem_graphPos {a : L} : a ∈ graphPos ↔ Rt a ∧ Positive a :=
  graphPos_perm.mem_iff.trans mem_posList

def graphRoots : List Root :=
  graphPos.attachWith Rt (fun _ h => (mem_graphPos.mp h).1)

theorem mem_graphRoots (a : Root) : a ∈ graphRoots ↔ Positive a.val := by
  rw [graphRoots, List.mem_attachWith, mem_graphPos]
  exact and_iff_right a.property

theorem graphRoots_nodup : graphRoots.Nodup := by
  rw [graphRoots, List.nodup_attachWith]
  exact graphPos_perm.nodup_iff.mpr posList_nodup

def alphabetList : List Letter :=
  graphRoots.map Sum.inl ++ (List.finRange 8).map Sum.inr ++
    graphRoots.map (fun b => Sum.inl ⟨-b.val, rt_neg b.property⟩)

theorem alphabetList_length : alphabetList.length = 248 := by
  have hg : graphRoots.length = 120 := by
    rw [graphRoots, List.length_attachWith, graphPos_perm.length_eq, posList_length]
  simp [alphabetList, hg]

theorem mem_alphabetList (x : Letter) : x ∈ alphabetList := by
  rw [alphabetList, List.mem_append, List.mem_append]
  rcases x with a | i
  · rcases root_sign a.property with h | h
    · exact Or.inl (Or.inl (List.mem_map.mpr ⟨a, (mem_graphRoots a).mpr h, rfl⟩))
    · let b : Root := ⟨-a.val, rt_neg a.property⟩
      refine Or.inr (List.mem_map.mpr ⟨b, (mem_graphRoots b).mpr h, ?_⟩)
      exact congrArg Sum.inl (Subtype.ext (neg_neg a.val))
  · exact Or.inl (Or.inr (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

theorem alphabetList_nodup : alphabetList.Nodup := by
  unfold alphabetList
  apply List.Nodup.append
  · apply List.Nodup.append
    · exact graphRoots_nodup.map Sum.inl_injective
    · exact (List.nodup_finRange 8).map Sum.inr_injective
    · apply List.disjoint_left.mpr
      intro x hx hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, h⟩ := List.mem_map.mp hy
      cases h
  · apply graphRoots_nodup.map
    intro a b h
    exact Subtype.ext (neg_inj.mp (congrArg Subtype.val (Sum.inl.inj h)))
  · apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨b, hb, he⟩ := List.mem_map.mp h
      have hval : b.val = -a.val := congrArg Subtype.val (Sum.inl.inj he)
      exact ((mem_graphRoots a).mp ha).not_neg (hval ▸ (mem_graphRoots b).mp hb)
    · obtain ⟨_, _, he⟩ := List.mem_map.mp h
      cases he

theorem alphabetList_toFinset : alphabetList.toFinset = Finset.univ := by
  ext x
  simp only [List.mem_toFinset, mem_alphabetList, Finset.mem_univ]

theorem card_letter : Fintype.card Letter = 248 := by
  rw [← Finset.card_univ, ← alphabetList_toFinset,
    List.toFinset_card_of_nodup alphabetList_nodup, alphabetList_length]

end ACG
