import Conjectures.SampleCompression.QuadraticBound.Sparse
import Mathlib.Data.Fintype.Powerset

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Teaching.Encoding

open SampleCompression.Prefix SampleCompression.RootEdges
  Prediction TraceEntropy Positive Sparse Finset OneInclusion

variable {H Z : Type*} {n m M k : ℕ} {A : Design}

abbrev TestSet (k M : ℕ) := Finset (Fin k × Fin M)

def observe (Y : H → Mask n) (S : Finset (Fin n)) (i : H) : Mask n :=
  fun b => if b ∈ S then Y i b else false

theorem observe_iff (Y : H → Mask n) (S : Finset (Fin n)) (i j : H) :
    observe Y S i = observe Y S j ↔ ∀ b ∈ S, Y i b = Y j b := by
  constructor
  · intro h b hb
    simpa [observe, hb] using congrFun h b
  · intro h
    funext b
    by_cases hb : b ∈ S
    · simp [observe, hb, h b hb]
    · simp [observe, hb]

theorem read_of_agree (Y : H → Mask n) (g : Mask n) (i j : H)
    (h : ∀ b ∈ positions g, Y i b = Y j b) :
    RootEdges.read Y g i = RootEdges.read Y g j := by
  funext b
  cases hb : g b
  · simp [RootEdges.read, hb]
  · simp [RootEdges.read, hb, h b (by simp [positions, hb])]

abbrev Keys (A : Design) (n : ℕ) :=
  Fin (A.depth n) × Fin (⌊A.limit⌋₊ + 1) × Fin (A.selectorLength n + 1)

abbrev DesignData (A : Design) (n : ℕ) := Code.Metadata (Mask n) (Keys A n) n

instance keys_nonempty : Nonempty (Keys A n) :=
  ⟨⟨0, by simp [Design.depth]⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩

def bits (L T : Finset (Fin n)) : Code.Bits n :=
  ⟨⟨L.card, Nat.lt_succ_of_le (by simpa using L.card_le_univ)⟩, (Hash.marks L T).2⟩

def dropBound (b : Code.Bits n) : Σ l : ℕ, Fin l → Bool := ⟨b.1.val,b.2⟩

structure Scheme (A : Design) (Y : H → Mask n) (z : H → Z) (m M k : ℕ) where
  vc : VC Y A.d
  g₀ : Mask n
  g₁ : Row n
  c : H → Mask n
  pred : determines (fun i => (z i, RootEdges.read Y g₀ i)) c
  table : List (Row n)
  table_size : table.length = A.selectorLength n
  f : Fin k → Fin n → Fin M
  size₀ : width g₀ = m
  size₁ : OneInclusion.size g₁ ≤ m
  bucket : ∀ U, M * (Hash.reads univ f U).card ≤ U.card * (2*n)
  selectors : ∀ e : A.Entry n, ∃ j : Fin table.length, ∀ U,
    Hash.tests f ((ones e.x ∩ Hash.reads univ f U) ∩ ones (table.get j)) ∩ U =
      Hash.tests f (ones (e.address g₁)) ∩ U

namespace Scheme
variable {Y : H → Mask n} {z : H → Z} (s : Scheme A Y z m M k)

def G := positions s.g₀ ∪ positions (unpack s.g₁)
def V := Hash.reads univ s.f
def row := entry A Y s.vc s.c
def T (i : H) := ones ((s.row i).address s.g₁)
def virtual (i : H) := Hash.tests s.f (s.T i)
def rowTag (i : H) := Hash.tag univ s.f (s.T i)
def selector (e : A.Entry n) := (s.selectors e).choose
def legal (i : H) := OneInclusion.size (displaced (Y i) (s.c i)) ≤ A.κ
def good (i : H) := s.legal i ∧ (s.row i).failed s.g₁ = 0

def keys (e : A.Entry n) (h : e.failed s.g₁ = 0) : Keys A n :=
  ⟨⟨e.layer, e.layer_spec.1⟩,
   ⟨e.index s.g₁ (e.address s.g₁), Nat.lt_succ_of_lt
     (e.index_lt _ _ (e.address_certificate _ h))⟩,
   ⟨(s.selector e).val, Nat.lt_succ_of_lt ((s.selector e).isLt.trans_eq s.table_size)⟩⟩

def tagBits (i : H) := bits (Hash.candidates univ s.f (s.virtual i)) (s.T i)

open scoped Classical in
def metadata (i : H) : DesignData A n :=
  if h : s.good i then .inr (s.keys (s.row i) h.2, s.tagBits i) else .inl (Y i)

def common (i : H) := (z i, observe Y s.G i)
def augmented (i : H) := (s.common i, s.metadata i)

theorem G_bound : s.G.card ≤ 2*m := by
  apply (card_union_le _ _).trans
  change width s.g₀ + width (unpack s.g₁) ≤ _
  rw [s.size₀, width_unpack]
  have := s.size₁
  omega

theorem sparse_tests (i : H) : (s.virtual i).card ≤ k * (8*A.d) := by
  apply (Hash.sparse_tests _ _).trans
  unfold T
  rw [card_ones]
  exact Nat.mul_le_mul_left _ ((s.row i).address_bounds _).1

theorem pred_eq (i j : H) (h : s.common i = s.common j) : s.c i = s.c j := by
  obtain ⟨hz, hr⟩ := Prod.mk.inj h
  apply s.pred
  refine Prod.ext hz (read_of_agree Y s.g₀ i j ?_)
  exact fun b hb => (observe_iff _ _ _ _).mp hr b (mem_union_left _ hb)

theorem row_eq (i j : H) (hy : Y i = Y j) (hc : s.c i = s.c j) :
    s.row i = s.row j :=
  entry_eq A Y s.vc s.c i j hy hc

theorem full_determines :
    determines (fun i => (z i,Y i)) (fun i => (s.augmented i,s.virtual i)) := by
  intro i j h
  obtain ⟨hz, hy⟩ := Prod.mk.inj h
  have hco : s.common i = s.common j :=
    Prod.ext hz ((observe_iff _ _ _ _).mpr (fun b _ => congrFun hy b))
  have hc := s.pred_eq i j hco
  have hr := s.row_eq i j hy hc
  have hT : s.T i = s.T j := by unfold T; rw [hr]
  have hv : s.virtual i = s.virtual j := by unfold virtual; rw [hT]
  have htag : s.tagBits i = s.tagBits j := by unfold tagBits; rw [hv,hT]
  have hg : s.good i ↔ s.good j := by unfold good legal; rw [hy, hc, hr]
  refine Prod.ext (Prod.ext hco ?_) hv
  change s.metadata i = s.metadata j
  by_cases hi : s.good i
  · rw [metadata, metadata, dite_eq_left hi, dite_eq_left (hg.mp hi), htag]
    have hk : s.keys (s.row i) hi.2 = s.keys (s.row j) (hg.mp hi).2 := by
      unfold keys
      simp [hr]
    rw [hk]
  · rw [metadata, metadata, dite_eq_right hi, dite_eq_right (mt hg.mpr hi), hy]

theorem left_metadata (i : H) (x : Mask n) (h : s.metadata i = .inl x) : Y i = x := by
  unfold metadata at h
  split at h
  · contradiction
  · exact Sum.inl.inj h

theorem different_case (i j : H) (hm : s.metadata i = s.metadata j)
    (hi : ¬ s.good i) : Y i = Y j := by
  rw [metadata, dite_eq_right hi] at hm
  exact (s.left_metadata j _ hm.symm).symm

theorem key_eq (i j : H) (hm : s.metadata i = s.metadata j)
    (hi : s.good i) (hj : s.good j) :
    (s.row i).layer = (s.row j).layer ∧
    (s.row i).index s.g₁ ((s.row i).address s.g₁) =
      (s.row j).index s.g₁ ((s.row j).address s.g₁) ∧
    s.selector (s.row i) = s.selector (s.row j) ∧ s.rowTag i = s.rowTag j := by
  rw [metadata, metadata, dite_eq_left hi, dite_eq_left hj] at hm
  obtain ⟨hk, ht⟩ := Prod.mk.inj (Sum.inr.inj hm)
  obtain ⟨hl, he⟩ := Prod.mk.inj hk
  obtain ⟨hu, hs⟩ := Prod.mk.inj he
  exact ⟨congrArg Fin.val hl, congrArg Fin.val hu, Fin.ext (congrArg (fun x : Fin (A.selectorLength n + 1) => x.val) hs),
    congrArg dropBound ht⟩

theorem residual_read (i j : H) (hco : s.common i = s.common j)
    (hi : s.good i) (hj : s.good j) :
    (selected s.g₁).read (s.row i).x = (selected s.g₁).read (s.row j).x := by
  unfold row
  rw [entry_read _ _ _ _ i hi.1, entry_read _ _ _ _ j hj.1]
  apply pack_read
  funext b
  cases hb : unpack s.g₁ b
  · simp [RootEdges.read, hb]
  · have hy : Y i b = Y j b := (observe_iff _ _ _ _).mp (Prod.mk.inj hco).2 b
      (mem_union_right _ (by simp [positions, hb]))
    simp [RootEdges.read, hb, Sparse.flip, hy, s.pred_eq _ _ hco]

theorem recover_full :
    determines (fun i => (s.augmented i,s.virtual i)) (fun i => (z i,Y i)) := by
  intro i j h
  obtain ⟨ha, hv⟩ := Prod.mk.inj h
  obtain ⟨hco, hm⟩ := Prod.mk.inj ha
  refine Prod.ext (Prod.mk.inj hco).1 ?_
  by_cases hi : s.good i
  · by_cases hj : s.good j
    · obtain ⟨hl,hu,_,ht⟩ := s.key_eq i j hm hi hj
      have hc := s.pred_eq i j hco
      have hr := Design.Entry.recover_tests (s.row i) (s.row j) s.g₁ _ _ s.f
        (family_eq A Y s.vc s.c i j hc hi.1 hj.1) hl (s.residual_read i j hco hi hj)
        ((s.row i).address_bounds s.g₁).2 ((s.row j).address_bounds s.g₁).2 hu hv ht
      unfold row at hr
      rw [entry_read _ _ _ _ i hi.1, entry_read _ _ _ _ j hj.1, hc] at hr
      have he := congrArg (fun x => Sparse.flip (unpack x) (s.c j)) hr
      simpa [Sparse.flip_flip] using he
    · exact (s.different_case j i hm.symm hj).symm
  · exact s.different_case i j hm hi

theorem observed_ones (U : TestSet k M) (i j : H)
    (hco : s.common i = s.common j) (hi : s.good i) (hj : s.good j)
    (hv : observe Y (s.V U) i = observe Y (s.V U) j) :
    ones (s.row i).x ∩ s.V U = ones (s.row j).x ∩ s.V U := by
  ext b
  by_cases hb : b ∈ s.V U
  · have hy := (observe_iff _ _ _ _).mp hv b hb
    unfold row
    rw [entry_read _ _ _ _ i hi.1, entry_read _ _ _ _ j hj.1]
    simp [mem_ones, hb, Sparse.flip, hy, s.pred_eq _ _ hco]
  · simp [hb]

theorem recover_selected (U : TestSet k M) :
    determines (fun i => (s.augmented i, observe Y (s.V U) i)) (fun i => s.virtual i ∩ U) := by
  intro i j h
  obtain ⟨ha, hv⟩ := Prod.mk.inj h
  obtain ⟨hco, hm⟩ := Prod.mk.inj ha
  by_cases hg : s.good i ∧ s.good j
  · obtain ⟨_,_,hs,_⟩ := s.key_eq i j hm hg.1 hg.2
    have h₁ := (s.selectors (s.row i)).choose_spec U
    have h₂ := (s.selectors (s.row j)).choose_spec U
    unfold selector at hs
    rw [hs] at h₁
    have he := s.observed_ones U i j hco hg.1 hg.2 hv
    unfold V at he
    rw [he] at h₁
    exact h₁.symm.trans h₂
  · have hy : Y i = Y j := by
      by_cases hi : s.good i
      · exact (s.different_case j i hm.symm (fun hj => hg ⟨hi,hj⟩)).symm
      · exact s.different_case i j hm hi
    unfold virtual T
    dsimp only
    rw [s.row_eq i j hy (s.pred_eq i j hco)]

end Scheme

end SampleCompression.Teaching.Encoding
end
