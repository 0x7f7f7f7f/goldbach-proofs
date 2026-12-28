import Conjectures.ArxivProblems.FourHomogeneous.Part01

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- OSPairDef -/
section
namespace Chroma.OS

def disk (b : ℕ) : Table :=
  if b = 4 then [[1],[0]]
  else if b = 6 then [[3],[3],[3],[0,1,2]]
  else [[3],[4],[3,4],[0,2,4],[1,2,3]]

def slots (s : Table) : List ℕ :=
  (List.range s.length).flatMap fun i => List.replicate (3 - (typed s i).card) i

/-- Choose the partner of the first free slot, then repeat on the remaining slots.
The counter specifies the exact number of pairs. -/
def pairRest : ℕ → List ℕ → List (List ℕ)
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | _ + 1, [] => []
  | k + 1, a :: t => t.flatMap fun b =>
      (pairRest k (t.erase b)).map fun u => a :: b :: u

def pairs (b : ℕ) (l : List ℕ) : List (List ℕ) :=
  if b = 5 then l.flatMap fun a => (pairRest 2 (l.erase a)).map fun u => u ++ [a]
  else pairRest (b / 2) l

end Chroma.OS
end

/- OSPairSupply -/
section
namespace Chroma.OS
open Finset
variable {V : Type} [DecidableEq V] {H : Frame V} {D X : Finset V}
  {s : Table} {v : ℕ → V} {l : List ℕ} {i a : ℕ} {x : V}

theorem slot_lt (hi : i ∈ slots s) : i < s.length := by
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hi
  rw [(List.mem_replicate.mp h).2]
  exact List.mem_range.mp hj

theorem slot_count (hi : i < s.length) : (slots s).count i = 3 - (typed s i).card := by
  let f (t) := List.replicate (3 - (typed s t).card) t
  have aux (n : ℕ) : ((List.range n).flatMap f).count i =
      if i < n then 3 - (typed s i).card else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.count_append,ih]
      unfold f
      simp only [List.count_replicate,beq_iff_eq]
      by_cases h : n = i
      · subst n
        simp
      split_ifs <;> omega
  exact (aux s.length).trans (ite_eq_left hi)

theorem outside_card (hc : H.Cubic) (m : (H.restrict D).Models s v)
    (hw : WellFormed s) (hi : i < s.length) :
    (H.nb (v i) \ D).card = 3 - (typed s i).card := by
  have ht := m.copy.verts (mem_image_of_mem v (mem_range.mpr hi))
  have h := card_sdiff_add_card_inter (H.nb (v i)) D
  rw [← H.restrict_nb (mem_inter.mp ht).2,m.nb i hi,m.copy.card hi hw,
    hc _ (mem_inter.mp ht).1] at h
  omega

/-- Each occurrence records one edge, including at repeated exterior labels. -/
structure Supply (H : Frame V) (s : Table) (v : ℕ → V) (X : Finset V) (l : List ℕ) : Prop where
  small : ∀ i ∈ l, i < s.length
  count : ∀ i < s.length, l.count i = (H.nb (v i) ∩ X).card

namespace Supply

theorem initial (hc : H.Cubic) (m : (H.restrict (H.verts \ D)).Models s v)
    (hw : WellFormed s) : Supply H s v D (slots s) := by
  refine ⟨fun _ hi => slot_lt hi,?_⟩
  intro i hi
  rw [slot_count hi, ← outside_card hc m hw hi]
  congr 1
  ext y
  rw [mem_sdiff,mem_sdiff,mem_inter]
  exact ⟨fun e => ⟨e.1,by_contra fun hn => e.2 ⟨H.sub e.1,hn⟩⟩,
    fun e => ⟨e.1,fun h => h.2 e.2⟩⟩

theorem incident (h : Supply H s v X l) (hi : i < s.length) (hx : x ∈ X)
    (he : v i ∈ H.nb x) : i ∈ l := by
  rw [← List.count_pos_iff,h.count i hi]
  exact card_pos.mpr ⟨x,mem_inter.mpr ⟨H.symm he,hx⟩⟩

private theorem index (m : (H.restrict (H.verts \ D)).Models s v) {y : V}
    (hy : y ∈ H.nb x \ D) : ∃ i < s.length, v i = y := by
  have he : y ∈ (H.restrict (H.verts \ D)).verts := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hy
    exact mem_inter.mpr ⟨H.sub ha,mem_sdiff.mpr ⟨H.sub ha,hb⟩⟩
  rw [m.verts] at he
  obtain ⟨i,hi,e⟩ := mem_image.mp he
  exact ⟨i,mem_range.mp hi,e⟩

private theorem ext_mem (m : (H.restrict (H.verts \ D)).Models s v) (hi : i < s.length) :
    x ∈ H.nb (v i) ↔ v i ∈ H.nb x \ D := by
  have hn := (mem_sdiff.mp (mem_inter.mp
    (m.copy.verts (mem_image_of_mem v (mem_range.mpr hi)))).2).2
  rw [H.mem_swap,mem_sdiff,and_iff_left hn]

theorem single (h : Supply H s v X l) (m : (H.restrict (H.verts \ D)).Models s v)
    (hx : x ∈ X) (hc : (H.nb x \ D).card = 1) :
    ∃ a ∈ l, v a ∈ H.nb x ∧ Supply H s v (X.erase x) (l.erase a) := by
  obtain ⟨y,he⟩ := card_eq_one.mp hc
  obtain ⟨a,ha,rfl⟩ := index (x := x) m (show y ∈ H.nb x \ D by rw [he]; simp)
  have hy := (mem_sdiff.mp (show v a ∈ H.nb x \ D by rw [he]; simp)).1
  refine ⟨a,h.incident ha hx hy,hy,fun _ e => h.small _ (List.mem_of_mem_erase e),?_⟩
  intro i hi
  simp only [List.count_erase,beq_iff_eq,h.count i hi,inter_erase]
  by_cases u : a = i
  · subst i
    rw [ite_eq_left rfl,card_erase_of_mem (mem_inter.mpr ⟨H.symm hy,hx⟩)]
  · have hn : x ∉ H.nb (v i) := by
      rw [ext_mem m hi,he,mem_singleton]
      exact fun e => u (m.inj (mem_range.mpr ha) (mem_range.mpr hi) e.symm)
    rw [ite_eq_right u,Nat.sub_zero,erase_eq_of_notMem (fun e => hn (mem_inter.mp e).1)]

private theorem partner (h : Supply H s v X (a :: l))
    (m : (H.restrict (H.verts \ D)).Models s v) (hx : x ∈ X)
    (hc : (H.nb x \ D).card = 2) (he : v a ∈ H.nb x) :
    ∃ b ∈ l, a ≠ b ∧ v b ∈ H.nb x ∧ Supply H s v (X.erase x) (l.erase b) := by
  have ha := h.small a List.mem_cons_self
  have hu := (ext_mem (x := x) m ha).mp (H.symm he)
  have ht : ((H.nb x \ D).erase (v a)).card = 1 := by rw [card_erase_of_mem hu,hc]
  obtain ⟨y,hy⟩ := card_eq_one.mp ht
  have ho := mem_erase.mp (show y ∈ (H.nb x \ D).erase (v a) by rw [hy]; simp)
  obtain ⟨b,hb,rfl⟩ := index m ho.2
  have hd : b ≠ a := fun e => ho.1 (congrArg v e)
  have hev := (mem_sdiff.mp ho.2).1
  have hl := (List.mem_cons.mp (h.incident hb hx hev)).resolve_left hd
  have hnb : H.nb x \ D = {v a,v b} := by rw [← hy,insert_erase hu]
  refine ⟨b,hl,hd.symm,hev,fun i e =>
    h.small i (List.mem_cons_of_mem _ (List.mem_of_mem_erase e)),?_⟩
  intro i hi
  have hm := h.count i hi
  simp only [List.count_cons,beq_iff_eq] at hm
  simp only [List.count_erase,beq_iff_eq,inter_erase]
  by_cases h₁ : a = i
  · subst i
    rw [ite_eq_left rfl] at hm
    rw [ite_eq_right hd,card_erase_of_mem (mem_inter.mpr ⟨H.symm he,hx⟩)]
    omega
  rw [ite_eq_right h₁,Nat.add_zero] at hm
  by_cases h₂ : b = i
  · subst i
    rw [ite_eq_left rfl,hm,card_erase_of_mem (mem_inter.mpr ⟨H.symm hev,hx⟩)]
  have hn : x ∉ H.nb (v i) := by
    rw [ext_mem m hi,hnb,mem_insert,mem_singleton]
    exact fun e => e.elim
      (fun f => h₁ (m.inj (mem_range.mpr ha) (mem_range.mpr hi) f.symm))
      (fun f => h₂ (m.inj (mem_range.mpr hb) (mem_range.mpr hi) f.symm))
  rw [ite_eq_right h₂,Nat.sub_zero,hm,erase_eq_of_notMem (fun e => hn (mem_inter.mp e).1)]

private def ahead (x : V) (p : ℕ → V) : ℕ → V
  | 0 => x
  | n+1 => p n

private theorem ahead_image (x : V) (p : ℕ → V) (k : ℕ) :
    (range (k+1)).image (ahead x p) = insert x ((range k).image p) := by
  ext y
  rw [mem_image,mem_insert,mem_image]
  constructor
  · rintro ⟨_|n,hn,e⟩
    · exact .inl e.symm
    · exact .inr ⟨n,mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp hn)),e⟩
  · rintro (rfl|⟨n,hn,rfl⟩)
    · exact ⟨0,mem_range.mpr (Nat.zero_lt_succ _),rfl⟩
    · exact ⟨n+1,mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hn)),rfl⟩

/-- Greedy pairing is complete even with repeated exterior labels. Each
step removes a vertex and its two edges. The two labels cannot coincide. -/
theorem order {k : ℕ} (h : Supply H s v X l) (m : (H.restrict (H.verts \ D)).Models s v)
    (hc : X.card = k) (hd : ∀ x ∈ X, (H.nb x \ D).card = 2) :
    ∃ w ∈ pairRest k l, ∃ p, (range k).image p = X ∧ w.length = 2*k ∧
      (∀ j < 2*k, w.getD j 0 < s.length ∧ v (w.getD j 0) ∈ H.nb (p (j/2))) ∧
      (∀ j < k, w.getD (2*j) 0 ≠ w.getD (2*j+1) 0) := by
  induction k generalizing X l with
  | zero =>
    have hx := card_eq_zero.mp hc
    have hl : l = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun a ha => ?_
      have ht := h.count _ (h.small a ha)
      rw [hx,inter_empty,card_empty] at ht
      exact List.count_eq_zero.mp ht ha
    subst l X
    exact ⟨[],by simp [pairRest],v,by simp,rfl,by simp,by simp⟩
  | succ k ih =>
    cases l with
    | nil =>
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (H.nb x \ D).card by rw [hd _ hx]; decide)
      obtain ⟨i,hi,rfl⟩ := index m hy
      exact (List.not_mem_nil (h.incident hi hx (mem_sdiff.mp hy).1)).elim
    | cons a t =>
      have ha := h.small a List.mem_cons_self
      have hne : 0 < (H.nb (v a) ∩ X).card := by
        rw [← h.count a ha]
        exact List.count_pos_iff.mpr List.mem_cons_self
      obtain ⟨x,hx⟩ := card_pos.mp hne
      obtain ⟨he,hx⟩ := mem_inter.mp hx
      obtain ⟨b,hb,hdiff,heb,hr⟩ := h.partner m hx (hd x hx) (H.symm he)
      obtain ⟨w,hw,p,hp,hle,had,hde⟩ := ih hr (by rw [card_erase_of_mem hx,hc]; rfl)
        (fun y hy => hd y (mem_erase.mp hy).2)
      refine ⟨a :: b :: w,?_,ahead x p,?_,?_,?_,?_⟩
      · exact List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨w,hw,rfl⟩⟩
      · rw [ahead_image,hp,insert_erase hx]
      · simp only [List.length_cons,hle]
        omega
      · rintro (_|_|j) hj
        · exact ⟨ha,H.symm he⟩
        · exact ⟨h.small b (List.mem_cons_of_mem _ hb),heb⟩
        · rw [List.getD_cons_succ,List.getD_cons_succ,show (j+1+1)/2 = j/2+1 by omega]
          exact had j (by omega)
      · rintro (_|j) hj
        · exact hdiff
        · rw [Nat.mul_succ]
          exact hde j (by omega)

end Supply
end Chroma.OS
end

/- OSPairPerm -/
section
namespace Chroma.OS
variable {w l : List ℕ} {k b : ℕ}

private theorem ordered_min (hw : w.length = 2*k)
    (hi : ∀ j < k, w.getD (2*j) 0 ≤ w.getD (2*j+1) 0)
    (hl : ∀ i j, i < j → j < k → w.getD (2*i) 0 ≤ w.getD (2*j) 0)
    (x : ℕ) (hx : x ∈ w) : w.getD 0 0 ≤ x := by
  obtain ⟨i,he,eq⟩ := List.mem_iff_getElem.mp hx
  have hg : w.getD i 0 = x := (List.getD_eq_getElem _ _ he).trans eq
  have hlt : i/2 < k := by omega
  have hle : w.getD 0 0 ≤ w.getD (2*(i/2)) 0 := by
    by_cases e : 0 < i/2
    · exact hl 0 _ e hlt
    rw [show 2*(i/2) = 0 by omega]
  rw [← hg]
  rcases Nat.mod_two_eq_zero_or_one i with h|h
  · rwa [show 2*(i/2) = i by omega] at hle
  · have := hle.trans (hi _ hlt)
    rwa [show 2*(i/2)+1 = i by omega] at this

private theorem ordered_rest (hw : w.length = 2*k) (hp : w.Perm l)
    (hs : l.Pairwise (· ≤ ·))
    (hi : ∀ j < k, w.getD (2*j) 0 ≤ w.getD (2*j+1) 0)
    (hl : ∀ i j, i < j → j < k → w.getD (2*i) 0 ≤ w.getD (2*j) 0) :
    w ∈ pairRest k l := by
  induction k generalizing w l with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp hw
    subst w
    rw [hp.symm.eq_nil]
    exact List.mem_cons_self
  | succ k ih =>
    obtain ⟨a,c,t,rfl⟩ : ∃ a c t, w = a :: c :: t := by
      match w with
      | [] => simp at hw
      | [_] => simp at hw; omega
      | a :: c :: t => exact ⟨a,c,t,rfl⟩
    cases l with
    | nil => exact (List.not_mem_nil (hp.subset List.mem_cons_self)).elim
    | cons z u =>
      have ea : a = z := by
        apply le_antisymm
        · exact ordered_min hw hi hl z (hp.symm.subset List.mem_cons_self)
        · rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl|ha
          · exact le_rfl
          exact (List.pairwise_cons.mp hs).1 _ ha
      subst z
      obtain ⟨hc,hp'⟩ := List.cons_perm_iff_perm_erase.mp hp.cons_inv
      refine List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨t,?_,rfl⟩⟩
      refine ih (by simp only [List.length_cons] at hw; omega) hp'
        ((List.pairwise_cons.mp hs).2.erase c) ?_ ?_
      · intro j hj
        have := hi (j+1) (by omega)
        rw [Nat.mul_succ] at this
        exact this
      · intro i j hij hj
        have := hl (i+1) (j+1) (by omega) (by omega)
        rw [Nat.mul_succ,Nat.mul_succ] at this
        exact this

/-- Enumerating the partner of the least remaining label reaches every
internally sorted pairing whose first entries are nondecreasing. -/
theorem ordered_pairs (hb : 4 ≤ b ∧ b ≤ 6) (hw : w.length = b) (hp : w.Perm l)
    (hs : l.Pairwise (· ≤ ·))
    (hi : ∀ j < b/2, w.getD (2*j) 0 ≤ w.getD (2*j+1) 0)
    (hl : ∀ i j, i < j → j < b/2 → w.getD (2*i) 0 ≤ w.getD (2*j) 0) :
    w ∈ pairs b l := by
  by_cases e : b = 5
  · rw [e] at hw hi hl ⊢
    obtain ⟨a,t,rfl⟩ : ∃ a t, w = t ++ [a] := by
      cases w using List.reverseRecOn with
      | nil => simp at hw
      | append_singleton t a => exact ⟨a,t,rfl⟩
    have ht : t.length = 4 := by
      simp only [List.length_append,List.length_cons,List.length_nil] at hw
      omega
    have h : (a :: t).Perm l := (List.perm_append_comm (l₁ := [a])).trans hp
    obtain ⟨ha,hr⟩ := List.cons_perm_iff_perm_erase.mp h
    rw [pairs,ite_eq_left rfl]
    refine List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨t,?_,rfl⟩⟩
    refine ordered_rest ht hr (hs.erase a) ?_ ?_
    · intro j hj
      have h := hi j hj
      rwa [List.getD_append _ _ _ _ (by omega),List.getD_append _ _ _ _ (by omega)] at h
    · intro i j hij hj
      have h := hl i j hij hj
      rwa [List.getD_append _ _ _ _ (by omega),List.getD_append _ _ _ _ (by omega)] at h
  rw [pairs,ite_eq_right e]
  exact ordered_rest (by omega) hp hs hi hl

end Chroma.OS
end

/- SpecialTables -/
section
namespace Chroma

def specT2x2 : Table :=
  [[1,2,4],[0,3,5],[0,3],[1,2],[0,5],[1,4]]

def specT2x4 : Table :=
  [[1,2,4],[0,3,7],[0,3],[1,2],[0,5],[4,6],[5,7],[1,6]]

def specT2x6 : Table :=
  [[1,2,4],[0,3,9],[0,3],[1,2],[0,5],[4,6],[5,7],[6,8],[7,9],[1,8]]

def specT2x8 : Table :=
  [[1,2,4],[0,3,11],[0,3],[1,2],[0,5],[4,6],[5,7],[6,8],[7,9],[8,10],[9,11],[1,10]]

def specT2x10 : Table :=
  [[1,2,4],[0,3,13],[0,3],[1,2],[0,5],[4,6],[5,7],[6,8],[7,9],[8,10],[9,11],[10,12],[11,13],[1,12]]

def specT4x4 : Table :=
  [[1,2,6],[0,5,9],[0,3],[2,4],[3,5],[1,4],[0,7],[6,8],[7,9],[1,8]]

def specT4x6 : Table :=
  [[1,2,6],[0,5,11],[0,3],[2,4],[3,5],[1,4],[0,7],[6,8],[7,9],[8,10],[9,11],[1,10]]

def specT4x8 : Table :=
  [[1,2,6],[0,5,13],[0,3],[2,4],[3,5],[1,4],[0,7],[6,8],[7,9],[8,10],[9,11],[10,12],[11,13],[1,12]]

def specT4x10 : Table :=
  [[1,2,6],[0,5,15],[0,3],[2,4],[3,5],[1,4],[0,7],[6,8],[7,9],[8,10],[9,11],[10,12],[11,13],[12,14],[13,15],[1,14]]

def specT6x6 : Table :=
  [[1,2,8],[0,7,13],[0,3],[2,4],[3,5],[4,6],[5,7],[1,6],[0,9],[8,10],[9,11],[10,12],[11,13],[1,12]]

def specT6x8 : Table :=
  [[1,2,8],[0,7,15],[0,3],[2,4],[3,5],[4,6],[5,7],[1,6],[0,9],[8,10],[9,11],[10,12],[11,13],[12,14],[13,15],[1,14]]

def specT6x10 : Table :=
  [[1,2,8],[0,7,17],[0,3],[2,4],[3,5],[4,6],[5,7],[1,6],[0,9],[8,10],[9,11],[10,12],[11,13],[12,14],[13,15],[14,16],[15,17],[1,16]]

def specT8x8 : Table :=
  [[1,2,10],[0,9,17],[0,3],[2,4],[3,5],[4,6],[5,7],[6,8],[7,9],[1,8],[0,11],[10,12],[11,13],[12,14],[13,15],[14,16],[15,17],[1,16]]

def specT8x10 : Table :=
  [[1,2,10],[0,9,19],[0,3],[2,4],[3,5],[4,6],[5,7],[6,8],[7,9],[1,8],[0,11],[10,12],[11,13],[12,14],[13,15],[14,16],[15,17],[16,18],[17,19],[1,18]]

def specT10x10 : Table :=
  [[1,2,12],[0,11,21],[0,3],[2,4],[3,5],[4,6],[5,7],[6,8],[7,9],[8,10],[9,11],[1,10],[0,13],[12,14],[13,15],[14,16],[15,17],[16,18],[17,19],[18,20],[19,21],[1,20]]

def specQ : Table :=
  [[1,4,5],[0,6,7],[3,4,6],[2,5,7],[0,2],[0,3],[1,2],[1,3]]

def specB2 : Table :=
  [[2,3,6],[2,4,6],[0,1,7],[0,4,5],[1,3,5],[3,4,8],[0,1],[2,8],[5,7]]

def specB4 : Table :=
  [[2,3,6],[2,4,6],[0,1,7],[0,4,5],[1,3,5],[3,4,10],[0,1],[2,8],[7,9],[8,10],[5,9]]

def specB6 : Table :=
  [[2,3,6],[2,4,6],[0,1,7],[0,4,5],[1,3,5],[3,4,12],[0,1],[2,8],[7,9],[8,10],[9,11],[10,12],[5,11]]

def specB8 : Table :=
  [[2,3,6],[2,4,6],[0,1,7],[0,4,5],[1,3,5],[3,4,14],[0,1],[2,8],[7,9],[8,10],[9,11],[10,12],[11,13],[12,14],[5,13]]

def specB10 : Table :=
  [[2,3,6],[2,4,6],[0,1,7],[0,4,5],[1,3,5],[3,4,16],[0,1],[2,8],[7,9],[8,10],[9,11],[10,12],[11,13],[12,14],[13,15],[14,16],[5,15]]

def specD1 : Table :=
  [[2,5,6],[4,5,9],[0,5,7],[6,7,8],[1,8,9],[0,1,2],[0,3],[2,3],[3,4],[1,4]]

def specD3 : Table :=
  [[2,5,6],[4,5,9],[0,5,7],[6,7,8],[1,8,11],[0,1,2],[0,3],[2,3],[3,4],[1,10],[9,11],[4,10]]

def specD5 : Table :=
  [[2,5,6],[4,5,9],[0,5,7],[6,7,8],[1,8,13],[0,1,2],[0,3],[2,3],[3,4],[1,10],[9,11],[10,12],[11,13],[4,12]]

def specD7 : Table :=
  [[2,5,6],[4,5,9],[0,5,7],[6,7,8],[1,8,15],[0,1,2],[0,3],[2,3],[3,4],[1,10],[9,11],[10,12],[11,13],[12,14],[13,15],[4,14]]

def specD9 : Table :=
  [[2,5,6],[4,5,9],[0,5,7],[6,7,8],[1,8,17],[0,1,2],[0,3],[2,3],[3,4],[1,10],[9,11],[10,12],[11,13],[12,14],[13,15],[14,16],[15,17],[4,16]]

def specD11 : Table :=
  [[2,5,6],[4,5,9],[0,5,7],[6,7,8],[1,8,19],[0,1,2],[0,3],[2,3],[3,4],[1,10],[9,11],[10,12],[11,13],[12,14],[13,15],[14,16],[15,17],[16,18],[17,19],[4,18]]

def specialTables : List Table :=
  [specT2x2,specT2x4,specT2x6,specT2x8,specT2x10,
   specT4x4,specT4x6,specT4x8,specT4x10,
   specT6x6,specT6x8,specT6x10,
   specT8x8,specT8x10,specT10x10,
   specQ,
   specB2,specB4,specB6,specB8,specB10,
   specD1,specD3,specD5,specD7,specD9,specD11]

end Chroma
end

/- PortAtlas -/
section
/-! Positions are always in increasing table order. Each additional
constraint is an interval that must contain a restored port. -/
namespace Chroma.PortAtlas

structure Atlas where
  s : Table
  slots : List ℕ
  required : List (List ℕ)

def aT2x2 : Atlas :=
  ⟨specT2x2,[2,3,4,5],[[2,3],[4,5]]⟩

def aT2x4 : Atlas :=
  ⟨specT2x4,[2,3,4,5,6,7],[[2,3],[4,5,6,7]]⟩

def aT2x6 : Atlas :=
  ⟨specT2x6,[2,3,4,5,6,7,8,9],[[2,3],[4,5,6,7,8,9]]⟩

def aT2x8 : Atlas :=
  ⟨specT2x8,[2,3,4,5,6,7,8,9,10,11],[[2,3],[4,5,6,7,8,9,10,11]]⟩

def aT2x10 : Atlas :=
  ⟨specT2x10,[2,3,4,5,6,7,8,9,10,11,12,13],[[2,3],[4,5,6,7,8,9,10,11,12,13]]⟩

def aT4x4 : Atlas :=
  ⟨specT4x4,[2,3,4,5,6,7,8,9],[[2,3,4,5],[6,7,8,9]]⟩

def aT4x6 : Atlas :=
  ⟨specT4x6,[2,3,4,5,6,7,8,9,10,11],[[2,3,4,5],[6,7,8,9,10,11]]⟩

def aT4x8 : Atlas :=
  ⟨specT4x8,[2,3,4,5,6,7,8,9,10,11,12,13],[[2,3,4,5],[6,7,8,9,10,11,12,13]]⟩

def aT4x10 : Atlas :=
  ⟨specT4x10,[2,3,4,5,6,7,8,9,10,11,12,13,14,15],[[2,3,4,5],[6,7,8,9,10,11,12,13,14,15]]⟩

def aT6x6 : Atlas :=
  ⟨specT6x6,[2,3,4,5,6,7,8,9,10,11,12,13],[[2,3,4,5,6,7],[8,9,10,11,12,13]]⟩

def aT6x8 : Atlas :=
  ⟨specT6x8,[2,3,4,5,6,7,8,9,10,11,12,13,14,15],[[2,3,4,5,6,7],[8,9,10,11,12,13,14,15]]⟩

def aT6x10 : Atlas :=
  ⟨specT6x10,[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[[2,3,4,5,6,7],[8,9,10,11,12,13,14,15,16,17]]⟩

def aT8x8 : Atlas :=
  ⟨specT8x8,[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[[2,3,4,5,6,7,8,9],[10,11,12,13,14,15,16,17]]⟩

def aT8x10 : Atlas :=
  ⟨specT8x10,[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],[[2,3,4,5,6,7,8,9],[10,11,12,13,14,15,16,17,18,19]]⟩

def aT10x10 : Atlas :=
  ⟨specT10x10,[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],[[2,3,4,5,6,7,8,9,10,11],[12,13,14,15,16,17,18,19,20,21]]⟩

def aQ : Atlas :=
  ⟨specQ,[4,5,6,7],[[4,5,6,7]]⟩

def aB2 : Atlas :=
  ⟨specB2,[6,7,8],[[6],[7,8]]⟩

def aB4 : Atlas :=
  ⟨specB4,[6,7,8,9,10],[[6],[7,8,9,10]]⟩

def aB6 : Atlas :=
  ⟨specB6,[6,7,8,9,10,11,12],[[6],[7,8,9,10,11,12]]⟩

def aB8 : Atlas :=
  ⟨specB8,[6,7,8,9,10,11,12,13,14],[[6],[7,8,9,10,11,12,13,14]]⟩

def aB10 : Atlas :=
  ⟨specB10,[6,7,8,9,10,11,12,13,14,15,16],[[6],[7,8,9,10,11,12,13,14,15,16]]⟩

def aD1 : Atlas :=
  ⟨specD1,[6,7,8,9],[[6,7],[9]]⟩

def aD3 : Atlas :=
  ⟨specD3,[6,7,8,9,10,11],[[6,7],[9,10,11]]⟩

def aD5 : Atlas :=
  ⟨specD5,[6,7,8,9,10,11,12,13],[[6,7],[9,10,11,12,13]]⟩

def aD7 : Atlas :=
  ⟨specD7,[6,7,8,9,10,11,12,13,14,15],[[6,7],[9,10,11,12,13,14,15]]⟩

def aD9 : Atlas :=
  ⟨specD9,[6,7,8,9,10,11,12,13,14,15,16,17],[[6,7],[9,10,11,12,13,14,15,16,17]]⟩

def aD11 : Atlas :=
  ⟨specD11,[6,7,8,9,10,11,12,13,14,15,16,17,18,19],[[6,7],[9,10,11,12,13,14,15,16,17,18,19]]⟩

def diagrams : List Atlas :=
  [aT2x2,aT2x4,aT2x6,aT2x8,aT2x10,
   aT4x4,aT4x6,aT4x8,aT4x10,aT6x6,
   aT6x8,aT6x10,aT8x8,aT8x10,aT10x10,
   aQ,aB2,aB4,aB6,aB8,
   aB10,aD1,aD3,aD5,aD7,
   aD9,aD11]

theorem tables : diagrams.map Atlas.s = specialTables := rfl

/-- If i is skipped, the last restored vertex must reach this lower
bound. A positive bound comes from a required interval or a string
of d edges joining consecutive slots. -/
def Atlas.threshold (a : Atlas) (d i : ℕ) : ℕ :=
  let need := a.required.foldr
    (fun c k => if c.getLastD 0 = i then max (c.headD 0) k else k) 0
  let run := (List.range d).all fun j =>
    a.slots.contains (i-j-1) && (a.s[i-j]?.getD []).contains (i-j-1)
  max need (if run then i-d else 0)

def Atlas.gates (a : Atlas) (d : ℕ) : List (ℕ × ℕ) :=
  a.slots.map fun i => (i,a.threshold d i)

/-- At each slot either take the slot or keep the previous port.
The bound discards an initial segment as soon as a required interval is lost. -/
def scan : List (ℕ × ℕ) → ℕ → ℕ → List (List ℕ)
  | [], r, _ => if r = 0 then [[]] else []
  | (i,k) :: tail, r, prev =>
    let skip := if k ≤ prev then scan tail r prev else []
    match r with
    | 0 => skip
    | n+1 => (scan tail n i).map (i :: ·) ++ skip

def Atlas.choices (a : Atlas) (r d : ℕ) : List (List ℕ) :=
  scan (a.gates d) r 0

end Chroma.PortAtlas
end

/- RouteCut -/
section
namespace Chroma.Frame.Routes
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} (R : G.Routes)
  {S : Finset V} {x a y v : V}

theorem zone_in : S ⊆ R.zone S := subset_union_left

theorem zone_sub (hs : S ⊆ G.joints) : R.zone S ⊆ G.verts := by
  intro v hv
  rcases R.zone_mem.mp hv with hm | ⟨x,hx,a,ha,_,hv⟩
  · exact (mem_filter.mp (hs hm)).1
  · exact (R.arm (hs hx) ha).in_verts hv

theorem zone_joint (hs : S ⊆ G.joints) (hx : x ∈ G.joints) :
    x ∈ R.zone S ↔ x ∈ S := by
  refine ⟨fun h => ?_,fun h => R.zone_in h⟩
  rcases R.zone_mem.mp h with hm | ⟨u,hu,b,hb,_,hk⟩
  · exact hm
  have he := (R.arm (hs hu) hb).degree hk
  rw [mem_joints.mp hx] at he
  contradiction

theorem zone_ssub (hs : S ⊂ G.joints) : R.zone S ⊂ G.verts := by
  refine ⟨R.zone_sub hs.1,fun h => hs.2 ?_⟩
  exact fun x hx => (R.zone_joint hs.1 hx).mp (h (mem_filter.mp hx).1)

theorem zone_inside (hs : S ⊆ G.joints) (hv : v ∈ R.zone S) (hn : v ∉ S) :
    G.nb v ⊆ R.zone S := by
  obtain ⟨u,hu,b,hb,hj,hk⟩ := (R.zone_mem.mp hv).resolve_left hn
  intro m hm
  have h := (R.arm (hs hu) hb).nb_subset hk hm
  simp only [mem_insert, List.mem_toFinset] at h
  rcases h with rfl|rfl|hm'
  · exact R.zone_in hu
  · exact R.zone_in hj
  · exact R.zone_mem.mpr (.inr ⟨u,hu,b,hb,hj,hm'⟩)

theorem zone_touch (hs : S ⊆ G.joints) (hx : x ∈ S) (ha : a ∈ G.nb x) :
    a ∈ R.zone S ↔ R.dst x a ∈ S := by
  have p := R.arm (hs hx) ha
  have he := R.head (hs hx) ha
  by_cases emp : R.path x a = []
  · rw [emp,List.headD_nil] at he
    exact (show a ∈ R.zone S ↔ R.dst x a ∈ R.zone S by
      exact iff_of_eq (congrArg (fun u => u ∈ R.zone S) he.symm)).trans
        (R.zone_joint hs (R.dst_joint (hs hx) ha))
  have ha' : a ∈ R.path x a := by
    have aux : ∀ (l : List V) (v : V), l ≠ [] → l.headD v ∈ l := by
      intro l v hh
      cases l with
      | nil => contradiction
      | cons => simp
    have ha0 := aux (R.path x a) (R.dst x a) emp
    rw [he] at ha0
    exact ha0
  refine ⟨fun h => ?_, fun h => R.zone_mem.mpr (.inr ⟨x,hx,a,ha,h,ha'⟩)⟩
  rcases R.zone_mem.mp h with hm | ⟨u,hu,b,hb,hj,hk⟩
  · have hw := p.degree ha'
    rw [mem_joints.mp (hs hm)] at hw
    contradiction
  rcases p.overlap (R.arm (hs hu) hb) ha' hk with h1|h2
  · exact h1.2.1.symm ▸ hj
  · exact h2.2.1.symm ▸ hu

theorem zone_cross (hs : S ⊆ G.joints) : G.cross (R.zone S) = R.crossing S := by
  unfold cross crossing
  rw [← sum_subset (s₁ := S) R.zone_in (fun i hi hn =>
    show (G.nb i \ R.zone S).card = 0 by rw [sdiff_eq_empty_iff_subset.mpr
      (R.zone_inside hs hi hn), card_empty])]
  apply sum_congr rfl
  intro x hx
  congr 1
  ext a
  rw [mem_sdiff,mem_filter]
  exact and_congr_right fun ha => not_congr (R.zone_touch hs hx ha)

theorem stable {k : ℕ} (hl : G.Linked k) : R.Stable k := by
  intro U hu hn
  rw [← R.zone_cross hu.1]
  exact hl _ (R.zone_ssub hu) (hn.mono R.zone_in)

end Chroma.Frame.Routes
end

/- RouteSolid -/
section
/-! The simple frame underlying the routes. Distinct exits at a joint cannot
have the same destination when every proper nonempty cut has at least
three outgoing routes and there are more than two joints. -/
namespace Chroma.Frame.Routes
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} (R : G.Routes)
  {x y a b : V} {S : Finset V}

private theorem crossing_at_le_one (ha : a ∈ G.nb x) (hb : b ∈ G.nb x)
    (hne : a ≠ b) (ea : R.dst x a ∈ S) (eb : R.dst x b ∈ S) :
    ((G.nb x).filter fun i => R.dst x i ∉ S).card ≤ 1 := by
  have hsub : ({a,b} : Finset V) ⊆ G.nb x := by
    intro i hi
    rw [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  have hi : ((G.nb x).filter fun i => R.dst x i ∉ S) ⊆ G.nb x \ {a,b} := by
    intro i h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨h,fun e => h' ?_⟩
    rw [mem_insert,mem_singleton] at e
    rcases e with rfl | rfl <;> assumption
  have hc := card_sdiff_add_card_eq_card hsub
  rw [card_pair hne] at hc
  have := G.bound x
  exact (card_le_card hi).trans (by omega)

/-- Two parallel routes isolate their endpoints behind at most two edges. -/
theorem crossing_pair_le_two (hx : x ∈ G.joints) (ha : a ∈ G.nb x) (hb : b ∈ G.nb x)
    (hne : a ≠ b) (ed : R.dst x a = R.dst x b) :
    R.crossing {x,R.dst x a} ≤ 2 := by
  have hback : R.back x a ≠ R.back x b := by
    intro he
    have h := R.back_back hx ha
    rw [ed,he,R.back_back hx hb] at h
    exact hne h.symm
  have bb : R.back x b ∈ G.nb (R.dst x a) := by rw [ed]; exact R.back_mem hx hb
  have eb : R.dst (R.dst x a) (R.back x b) = x := by rw [ed]; exact (R.undo hx hb).1
  rw [crossing,sum_pair (R.arm hx ha).ne]
  change _ ≤ 1 + 1
  apply Nat.add_le_add
  · exact R.crossing_at_le_one ha hb hne (by simp) (by simp [ed])
  · exact R.crossing_at_le_one (R.back_mem hx ha) bb hback
      (by rw [(R.undo hx ha).1]; simp) (by rw [eb]; simp)

theorem simple_of_stable (h : R.Stable 3) (hn : 3 ≤ G.joints.card) : R.Simple := by
  intro x hx a ha b hb ed
  by_contra hne
  have hy := R.dst_joint hx ha
  have hsub : ({x,R.dst x a} : Finset V) ⊂ G.joints := by
    refine ⟨?_,fun e => ?_⟩
    · intro i hi
      rw [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    · have := card_le_card e
      rw [card_pair (R.arm hx ha).ne] at this
      omega
  have := h _ hsub (insert_nonempty _ _)
  have := R.crossing_pair_le_two hx ha hb hne ed
  omega

private theorem core_nb_mem :
    y ∈ (if x ∈ G.joints then (G.nb x).image (R.dst x) else ∅) ↔
      x ∈ G.joints ∧ ∃ a ∈ G.nb x, R.dst x a = y := by
  by_cases hx : x ∈ G.joints <;> simp [hx]

/-- Contract the chains of degree-two vertices and forget multiplicities. -/
def core : Frame V where
  verts := G.joints
  nb x := if x ∈ G.joints then (G.nb x).image (R.dst x) else ∅
  sub := by
    intro x y hy
    obtain ⟨hx,a,ha,rfl⟩ := R.core_nb_mem.mp hy
    exact R.dst_joint hx ha
  symm := by
    intro x y hy
    obtain ⟨hx,a,ha,rfl⟩ := R.core_nb_mem.mp hy
    exact R.core_nb_mem.mpr ⟨R.dst_joint hx ha,_,R.back_mem hx ha,(R.undo hx ha).1⟩
  loop := by
    intro x h
    obtain ⟨hx,a,ha,he⟩ := R.core_nb_mem.mp h
    exact (R.arm hx ha).ne he.symm
  bound := by
    intro x
    split
    · exact card_image_le.trans (G.bound x)
    · simp

theorem core_verts : R.core.verts = G.joints := rfl

theorem core_nb (hx : x ∈ G.joints) : R.core.nb x = (G.nb x).image (R.dst x) :=
  ite_eq_left hx

theorem core_mem : y ∈ R.core.nb x ↔ x ∈ G.joints ∧ ∃ a ∈ G.nb x, R.dst x a = y :=
  R.core_nb_mem

theorem core_cubic (hs : R.Simple) : R.core.Cubic := by
  intro x hx
  rw [R.core_nb hx,card_image_of_injOn (hs x hx),mem_joints.mp hx]

theorem core_cubic_iff : R.core.Cubic ↔ R.Simple := by
  refine ⟨fun h x hx => card_image_iff.mp ?_,R.core_cubic⟩
  rw [← R.core_nb hx,h x hx,mem_joints.mp hx]

theorem core_cross (hs : R.Simple) (hu : S ⊆ G.joints) :
    R.core.cross S = R.crossing S := by
  unfold cross crossing
  apply sum_congr rfl
  intro x hx
  rw [R.core_nb (hu hx),sdiff_eq_filter,filter_image]
  exact card_image_of_injOn ((hs x (hu hx)).mono (coe_subset.mpr (filter_subset _ _)))

theorem stable_iff (hs : R.Simple) {k : ℕ} : R.Stable k ↔ R.core.Linked k := by
  constructor
  · intro h S hu he
    rw [R.core_cross hs hu.1]
    exact h S hu he
  · intro h S hu he
    rw [← R.core_cross hs hu.1]
    exact h S hu he

theorem core_mem_iff_arm : y ∈ R.core.nb x ↔ ∃ l, G.Arm x y l := by
  constructor
  · intro hy
    obtain ⟨hx,a,ha,rfl⟩ := R.core_mem.mp hy
    exact ⟨_,R.arm hx ha⟩
  · rintro ⟨l,p⟩
    exact R.core_mem.mpr ⟨p.left_joint,_,p.head_mem,(R.of_arm p).1⟩

theorem core_unique_exit (hs : R.Simple) (hy : y ∈ R.core.nb x) :
    ∃! a, a ∈ G.nb x ∧ R.dst x a = y := by
  obtain ⟨hx,a,ha,rfl⟩ := R.core_mem.mp hy
  exact ⟨a,⟨ha,rfl⟩,fun _ e => hs x hx e.1 ha e.2⟩

theorem arm_unique (hs : R.Simple) {l m : List V} (p : G.Arm x y l) (q : G.Arm x y m) :
    l = m :=
  (p.unique q (hs x p.left_joint p.head_mem q.head_mem
    ((R.of_arm p).1.trans (R.of_arm q).1.symm))).2

theorem core_unique_arm (hs : R.Simple) (hy : y ∈ R.core.nb x) :
    ∃! l, G.Arm x y l := by
  obtain ⟨l,p⟩ := R.core_mem_iff_arm.mp hy
  exact ⟨l,p,fun _ q => R.arm_unique hs q p⟩

theorem size_of_simple (hs : R.Simple) (hj : G.joints.Nonempty) :
    4 ≤ G.joints.card := by
  obtain ⟨x,hx⟩ := hj
  have hsub : R.core.nb x ⊂ R.core.verts :=
    ⟨R.core.nb_sub x,fun h => R.core.loop x (h hx)⟩
  have hc := card_lt_card hsub
  rw [R.core_cubic hs x hx,R.core_verts] at hc
  omega

theorem two_or_simple (h : R.Stable 3) (hj : G.joints.Nonempty) :
    G.joints.card = 2 ∨ (4 ≤ G.joints.card ∧ R.Simple) := by
  by_cases ht : 3 ≤ G.joints.card
  · have hs := R.simple_of_stable h ht
    exact Or.inr ⟨R.size_of_simple hs hj,hs⟩
  obtain ⟨x,hx⟩ := hj
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (G.nb x).card by rw [mem_joints.mp hx]; decide)
  have hsub : ({x,R.dst x a} : Finset V) ⊆ G.joints := by
    intro i hi
    rw [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hx
    · exact R.dst_joint hx ha
  have hc := card_le_card hsub
  rw [card_pair (R.arm hx ha).ne] at hc
  exact Or.inl (by omega)

end Chroma.Frame.Routes
end

/- RouteResidue -/
section
/-! Cuts and connectivity after deleting a union of whole routes. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S U T : Finset V} {x y v : V}

/-- Splitting a shore counts each edge inside it across the split twice. -/
theorem cross_partition (G : Frame V) (hs : S ⊆ G.verts) (hu : U ⊆ S) :
    G.cross U + G.cross (S \ U) = 2 * (G.restrict S).cross U + G.cross S := by
  have ht : U ⊆ (G.restrict S).verts := by rw [G.restrict_verts hs]; exact hu
  have h := (G.restrict S).boundary_compl ht
  rw [G.restrict_verts hs, G.boundary_restrict hu, G.boundary_restrict sdiff_subset,
    G.holes_restrict hs, G.boundary_eq, G.boundary_eq, G.boundary_eq] at h
  have := sum_sdiff hu (f := fun w => 3 - (G.nb w).card)
  omega

theorem Linked.restrict_small_cross {k : ℕ} (hl : G.Linked k) (hs : S ⊆ G.verts)
    (hc : G.cross S < 2 * k) : (G.restrict S).Linked 1 := by
  intro U hu hn
  rw [G.restrict_verts hs] at hu
  obtain ⟨x,hx,hex⟩ := not_subset.mp hu.2
  have h1 := hl U ⟨hu.1.trans hs,fun h => hu.2 (hs.trans h)⟩ hn
  have h2 := hl (S \ U) ⟨sdiff_subset.trans hs,fun h => by
    obtain ⟨y,hy⟩ := hn
    exact (mem_sdiff.mp (h (hs (hu.1 hy)))).2 hy⟩ ⟨x,mem_sdiff.mpr ⟨hx,hex⟩⟩
  have he := G.cross_partition hs hu.1
  omega

/-- A predicate invariant along edges is constant on a connected frame. -/
theorem linked_one_iff_const (G : Frame V) :
    G.Linked 1 ↔ ∀ P : V → Prop, (∀ ⦃u w⦄, w ∈ G.nb u → (P u ↔ P w)) →
      ∀ ⦃u w⦄, u ∈ G.verts → w ∈ G.verts → (P u ↔ P w) := by
  classical
  constructor
  · intro hl P h
    have full {u w : V} (hu : u ∈ G.verts) (hw : w ∈ G.verts) (hp : P u) : P w := by
      by_contra hn
      have hc := hl (G.verts.filter P)
        ⟨filter_subset _ _,fun e => hn (mem_filter.mp (e hw)).2⟩
        ⟨u,mem_filter.mpr ⟨hu,hp⟩⟩
      have hz : G.cross (G.verts.filter P) = 0 := by
        apply sum_eq_zero
        intro a ha
        apply card_eq_zero.mpr
        apply sdiff_eq_empty_iff_subset.mpr
        intro b hb
        exact mem_filter.mpr ⟨G.sub hb,(h hb).mp (mem_filter.mp ha).2⟩
      omega
    exact fun _ _ hu hw => ⟨full hu hw,full hw hu⟩
  · intro h U hu hn
    by_contra! hc
    have step {u w : V} (he : w ∈ G.nb u) (ha : u ∈ U) : w ∈ U := by
      have hl : (G.nb u \ U).card ≤ G.cross U :=
        single_le_sum (f := fun a => (G.nb a \ U).card) (fun _ _ => Nat.zero_le _) ha
      exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)) he
    obtain ⟨u,h₁⟩ := hn
    exact hu.2 fun w hw => (h (· ∈ U) (fun _ _ he => ⟨step he,step (G.symm he)⟩)
      (hu.1 h₁) hw).mp h₁

theorem Line.const_on {l : List V} (p : G.Line y x l) {P : V → Prop}
    (h : ∀ ⦃u w⦄, w ∈ (G.restrict T).nb u → (P u ↔ P w)) (hx : x ∈ T)
    (hl : ∀ w ∈ l, w ∈ T) :
    (∀ w ∈ l, P x ↔ P w) ∧ (y ∈ T → (P x ↔ P y)) := by
  induction l generalizing x with
  | nil =>
    rw [Line] at p
    exact ⟨by simp,fun hy => h (G.restrict_mem.mpr ⟨hx,p,hy⟩)⟩
  | cons a l ih =>
    rw [Line] at p
    have ha := hl a (List.mem_cons_self ..)
    have e := h (G.restrict_mem.mpr ⟨hx,p.1,ha⟩)
    have i := ih p.2.2.2 ha (fun w hw => hl w (List.mem_cons_of_mem _ hw))
    refine ⟨fun w hw => ?_,fun hy => e.trans (i.2 hy)⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact e
    · exact e.trans (i.1 w hw)

namespace Routes
variable (R : G.Routes) {D : Finset V} {l : List V}

theorem core_residue_linked (hR : R.Simple) (ht : R.Stable 3) (hd : D ⊆ G.joints)
    (hc : R.crossing D ≤ 5) : (R.core.restrict (G.joints \ D)).Linked 1 := by
  apply ((R.stable_iff hR).mp ht).restrict_small_cross sdiff_subset
  rw [R.core.cross_compl hd, R.core_cross hR hd]
  omega

theorem arm_mem_zone_iff (hd : D ⊆ G.joints) (p : G.Arm x y l) (hv : v ∈ l) :
    v ∈ R.zone D ↔ x ∈ D ∧ y ∈ D := by
  constructor
  · intro he
    rcases R.zone_mem.mp he with he | ⟨u,hu,b,hb,hw,ha⟩
    · have hk := p.degree hv
      rw [mem_joints.mp (hd he)] at hk
      contradiction
    rcases p.overlap (R.arm (hd hu) hb) hv ha with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
    · exact ⟨hu,hw⟩
    · exact ⟨hw,hu⟩
  · rintro ⟨hx,hy⟩
    refine R.zone_mem.mpr (.inr ⟨x,hx,_,p.head_mem,?_,?_⟩)
    · rwa [(R.of_arm p).1]
    · rwa [(R.of_arm p).2]

theorem residue_joint (hd : D ⊆ G.joints) (hx : x ∈ G.joints \ D) :
    x ∈ G.verts \ R.zone D := by
  obtain ⟨hj,he⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨(mem_filter.mp hj).1,fun h => he ((R.zone_joint hd hj).mp h)⟩

theorem residue_arm (hd : D ⊆ G.joints) (hx : x ∈ G.joints \ D)
    (p : G.Arm x y l) (hv : v ∈ l) : v ∈ G.verts \ R.zone D :=
  mem_sdiff.mpr ⟨p.in_verts hv,fun h =>
    (mem_sdiff.mp hx).2 ((R.arm_mem_zone_iff hd p hv).mp h).1⟩

theorem residue_cases (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hs : (G.joints \ D).Nonempty)
    (hv : v ∈ G.verts \ R.zone D) :
    v ∈ G.joints \ D ∨ ∃ x ∈ G.joints \ D, ∃ y l, G.Arm x y l ∧ v ∈ l := by
  obtain ⟨hv,he⟩ := mem_sdiff.mp hv
  rcases joint_or_arm hl hn (hs.mono sdiff_subset) hv with hv | ⟨u,w,m,p,hv⟩
  · exact .inl (mem_sdiff.mpr ⟨hv,fun h => he (R.zone_in h)⟩)
  right
  by_cases hu : u ∈ D
  · have hw : w ∉ D := by
      intro hw
      apply he
      refine R.zone_mem.mpr (.inr ⟨u,hu,_,p.head_mem,?_,?_⟩)
      · rwa [(R.of_arm p).1]
      · rwa [(R.of_arm p).2]
    exact ⟨w,mem_sdiff.mpr ⟨p.right_joint,hw⟩,u,_,p.reverse,List.mem_reverse.mpr hv⟩
  · exact ⟨u,mem_sdiff.mpr ⟨p.left_joint,hu⟩,w,m,p,hv⟩

/-- Deleting a zone leaves the arms crossing its boundary attached to the
surviving joint at their opposite end. -/
theorem residue_linked (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hd : D ⊆ G.joints)
    (hs : (G.joints \ D).Nonempty) (hc : (R.core.restrict (G.joints \ D)).Linked 1) :
    (G.restrict (G.verts \ R.zone D)).Linked 1 := by
  rw [linked_one_iff_const] at hc ⊢
  rw [R.core.restrict_verts (S := G.joints \ D) sdiff_subset] at hc
  rw [G.restrict_verts sdiff_subset]
  intro P h u w hu hw
  have step : ∀ ⦃x y⦄, y ∈ (R.core.restrict (G.joints \ D)).nb x → (P x ↔ P y) := by
    intro x y hy
    obtain ⟨hx,he,hy⟩ := R.core.restrict_mem.mp hy
    obtain ⟨m,p⟩ := R.core_mem_iff_arm.mp he
    exact (p.line.const_on h (R.residue_joint hd hx)
      (fun _ hv => R.residue_arm hd hx p hv)).2 (R.residue_joint hd hy)
  have cover {v : V} (hv : v ∈ G.verts \ R.zone D) :
      ∃ x ∈ G.joints \ D, P x ↔ P v := by
    rcases R.residue_cases hl hn hs hv with hv | ⟨x,hx,y,m,p,hm⟩
    · exact ⟨v,hv,Iff.rfl⟩
    exact ⟨x,hx,(p.line.const_on h (R.residue_joint hd hx)
      (fun _ ha => R.residue_arm hd hx p ha)).1 v hm⟩
  obtain ⟨x,hx,ex⟩ := cover hu
  obtain ⟨y,hy,ey⟩ := cover hw
  exact ex.symm.trans ((hc P step hx hy).trans ey)

end Routes
end Chroma.Frame
end

/- RoutePair -/
section
/-! An arm crossing a cut between joints has one directed end on each shore.
In a stable skeleton, the two ends on a shore of a cut of size two belong
to different joints. -/
namespace Chroma.Frame.Routes
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} (R : G.Routes)
  {S : Finset V} {x y a b : V}

private def cutEnds (S : Finset V) : Finset (Σ _ : V, V) :=
  S.sigma fun u => (G.nb u).filter fun c => R.dst u c ∉ S

private theorem cutEnds_card (S : Finset V) : (R.cutEnds S).card = R.crossing S :=
  card_sigma _ _

private theorem cutEnds_mem : (⟨x,a⟩ : Σ _ : V, V) ∈ R.cutEnds S ↔
    x ∈ S ∧ a ∈ G.nb x ∧ R.dst x a ∉ S := by
  rw [cutEnds,mem_sigma,mem_filter]

private def reverseEnd (p : Σ _ : V, V) : Σ _ : V, V :=
  ⟨R.dst p.1 p.2,R.back p.1 p.2⟩

private theorem reverseEnd_twice (hs : S ⊆ G.joints) {p : Σ _ : V, V}
    (hp : p ∈ R.cutEnds S) : R.reverseEnd (R.reverseEnd p) = p := by
  obtain ⟨u,c⟩ := p
  obtain ⟨hu,hc,_⟩ := R.cutEnds_mem.mp hp
  change (⟨R.dst (R.dst u c) (R.back u c),R.back (R.dst u c) (R.back u c)⟩ :
    Σ _ : V, V) = ⟨u,c⟩
  rw [(R.undo (hs hu) hc).1,R.back_back (hs hu) hc]

private theorem reverseEnd_inj (hs : S ⊆ G.joints) :
    Set.InjOn R.reverseEnd (↑(R.cutEnds S)) := by
  intro p hp q hq e
  exact (R.reverseEnd_twice hs hp).symm.trans
    ((congrArg R.reverseEnd e).trans (R.reverseEnd_twice hs hq))

private theorem reverseEnd_mem (hs : S ⊆ G.joints) {p : Σ _ : V, V}
    (hp : p ∈ R.cutEnds S) : R.reverseEnd p ∈ R.cutEnds (G.joints \ S) := by
  obtain ⟨u,c⟩ := p
  obtain ⟨hu,hc,hd⟩ := R.cutEnds_mem.mp hp
  refine R.cutEnds_mem.mpr ⟨mem_sdiff.mpr ⟨R.dst_joint (hs hu) hc,hd⟩,
    R.back_mem (hs hu) hc,?_⟩
  rw [(R.undo (hs hu) hc).1]
  exact fun e => (mem_sdiff.mp e).2 hu

theorem crossing_compl (hs : S ⊆ G.joints) : R.crossing (G.joints \ S) = R.crossing S := by
  have he : R.cutEnds (G.joints \ S) = (R.cutEnds S).image R.reverseEnd := by
    ext p
    constructor
    · intro hp
      have h := R.reverseEnd_mem sdiff_subset hp
      rw [Finset.sdiff_sdiff_eq_self hs] at h
      exact mem_image.mpr ⟨_,h,R.reverseEnd_twice sdiff_subset hp⟩
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact R.reverseEnd_mem hs hq
  rw [← R.cutEnds_card,he,card_image_of_injOn (R.reverseEnd_inj hs),R.cutEnds_card]

private theorem cutEnds_pair (hc : R.crossing S = 2)
    (h₁ : (⟨x,a⟩ : Σ _ : V, V) ∈ R.cutEnds S)
    (h₂ : (⟨y,b⟩ : Σ _ : V, V) ∈ R.cutEnds S)
    (hne : (⟨x,a⟩ : Σ _ : V, V) ≠ ⟨y,b⟩) :
    R.cutEnds S = {⟨x,a⟩,⟨y,b⟩} := by
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [R.cutEnds_card,hc,card_pair hne])
  exact insert_subset h₁ (singleton_subset_iff.mpr h₂)

private theorem first_distinct (hl : R.Stable 2) (hs : S ⊆ G.joints)
    (hc : R.crossing S = 2)
    (h₁ : (⟨x,a⟩ : Σ _ : V, V) ∈ R.cutEnds S)
    (h₂ : (⟨y,b⟩ : Σ _ : V, V) ∈ R.cutEnds S)
    (hne : (⟨x,a⟩ : Σ _ : V, V) ≠ ⟨y,b⟩) : x ≠ y := by
  rintro rfl
  have he := R.cutEnds_pair hc h₁ h₂ hne
  obtain ⟨hx,ha,ha'⟩ := R.cutEnds_mem.mp h₁
  obtain ⟨_,hb,hb'⟩ := R.cutEnds_mem.mp h₂
  have hab : a ≠ b := fun h => hne (by rw [h])
  have ht : S.erase x ⊂ G.joints :=
    ⟨(erase_subset _ _).trans hs,fun h => notMem_erase _ _ (h (hs hx))⟩
  have hn : (S.erase x).Nonempty := by
    by_contra hem
    have es : S = {x} := by
      rw [← insert_erase hx,not_nonempty_iff_eq_empty.mp hem]
      rfl
    have hf : ((G.nb x).filter fun c => R.dst x c ∉ ({x} : Finset V)) = G.nb x := by
      refine filter_true_of_mem ?_
      exact fun i hi h => (R.arm (hs hx) hi).ne (mem_singleton.mp h).symm
    rw [es,crossing,sum_singleton,hf,mem_joints.mp (hs hx)] at hc
    contradiction
  have small : (G.nb x \ {a,b}).card = 1 := by
    rw [card_sdiff_of_subset (insert_subset ha (singleton_subset_iff.mpr hb)),
      card_pair hab,mem_joints.mp (hs hx)]
  have sub : ((R.cutEnds (S.erase x)).image R.reverseEnd) ⊆
      ({x} : Finset V).sigma (fun _ => G.nb x \ {a,b}) := by
    intro p hp
    obtain ⟨⟨u,c⟩,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨hu,hc,hd⟩ := R.cutEnds_mem.mp hu
    obtain ⟨hne',hu⟩ := mem_erase.mp hu
    have hd' : R.dst u c = x := by
      by_contra hk
      have hm := R.cutEnds_mem.mpr ⟨hu,hc,fun hs' => hd (mem_erase.mpr ⟨hk,hs'⟩)⟩
      rw [he,mem_insert,mem_singleton] at hm
      exact hm.elim (fun e => hne' (congrArg Sigma.fst e)) (fun e => hne' (congrArg Sigma.fst e))
    have hb₁ := R.back_mem (hs hu) hc
    have hb₂ := (R.undo (hs hu) hc).1
    rw [hd'] at hb₁ hb₂
    refine mem_sigma.mpr ⟨mem_singleton.mpr hd',mem_sdiff.mpr ⟨hb₁,?_⟩⟩
    intro hm
    have hret : R.dst x (R.back u c) ∈ S := hb₂.symm ▸ hu
    rw [mem_insert,mem_singleton] at hm
    exact hm.elim (fun e => ha' (e ▸ hret)) (fun e => hb' (e ▸ hret))
  have hle := card_le_card sub
  rw [card_image_of_injOn (R.reverseEnd_inj ht.1),R.cutEnds_card,
    card_sigma,sum_singleton,small] at hle
  exact (by decide : ¬ (2 : ℕ) ≤ 1) ((hl _ ht hn).trans hle)

theorem crossing_two (hl : R.Stable 2) (hs : S ⊆ G.joints) (hc : R.crossing S = 2) :
    ∃ x y a b, x ∈ S ∧ y ∈ S ∧ a ∈ G.nb x ∧ b ∈ G.nb y ∧
      R.dst x a ∉ S ∧ R.dst y b ∉ S ∧ x ≠ y ∧ R.dst x a ≠ R.dst y b := by
  obtain ⟨⟨x,a⟩,⟨y,b⟩,h₁,h₂,hne⟩ := one_lt_card_iff.mp
    (show 1 < (R.cutEnds S).card by rw [R.cutEnds_card,hc]; decide)
  obtain ⟨hx,ha,ha'⟩ := R.cutEnds_mem.mp h₁
  obtain ⟨hy,hb,hb'⟩ := R.cutEnds_mem.mp h₂
  exact ⟨x,y,a,b,hx,hy,ha,hb,ha',hb',R.first_distinct hl hs hc h₁ h₂ hne,
    R.first_distinct hl sdiff_subset ((R.crossing_compl hs).trans hc)
      (R.reverseEnd_mem hs h₁) (R.reverseEnd_mem hs h₂)
      (fun e => hne (R.reverseEnd_inj hs h₁ h₂ e))⟩

/-- The two exits are specified by their source joint and first neighbour. -/
structure TwoCut (S : Finset V) (x y a b : V) : Prop where
  sub : S ⊆ G.joints
  count : R.crossing S = 2
  left : x ∈ S
  right : y ∈ S
  first : a ∈ G.nb x
  second : b ∈ G.nb y
  out₁ : R.dst x a ∉ S
  out₂ : R.dst y b ∉ S
  src_ne : x ≠ y
  dst_ne : R.dst x a ≠ R.dst y b

namespace TwoCut
variable {R} (h : R.TwoCut S x y a b) {u c : V}
include h

theorem swap : R.TwoCut S y x b a :=
  ⟨h.sub,h.count,h.right,h.left,h.second,h.first,h.out₂,h.out₁,h.src_ne.symm,h.dst_ne.symm⟩

theorem reverse : R.TwoCut (G.joints \ S)
    (R.dst x a) (R.dst y b) (R.back x a) (R.back y b) := by
  have hx := h.sub h.left
  have hy := h.sub h.right
  refine ⟨sdiff_subset,(R.crossing_compl h.sub).trans h.count,
    mem_sdiff.mpr ⟨R.dst_joint hx h.first,h.out₁⟩,mem_sdiff.mpr ⟨R.dst_joint hy h.second,h.out₂⟩,
    R.back_mem hx h.first,R.back_mem hy h.second,?_,?_,h.dst_ne,?_⟩
  · rw [(R.undo hx h.first).1]
    exact fun e => (mem_sdiff.mp e).2 h.left
  · rw [(R.undo hy h.second).1]
    exact fun e => (mem_sdiff.mp e).2 h.right
  · rw [(R.undo hx h.first).1,(R.undo hy h.second).1]
    exact h.src_ne

theorem only (hu : u ∈ S) (hc : c ∈ G.nb u) (hd : R.dst u c ∉ S) :
    (u = x ∧ c = a) ∨ (u = y ∧ c = b) := by
  have he := R.cutEnds_pair h.count (R.cutEnds_mem.mpr ⟨h.left,h.first,h.out₁⟩)
    (R.cutEnds_mem.mpr ⟨h.right,h.second,h.out₂⟩) (fun e => h.src_ne (congrArg Sigma.fst e))
  have hm := R.cutEnds_mem.mpr ⟨hu,hc,hd⟩
  rw [he,mem_insert,mem_singleton] at hm
  exact hm.imp
    (fun e => ⟨congrArg Sigma.fst e,congrArg (fun p : Σ _ : V, V => p.2) e⟩)
    (fun e => ⟨congrArg Sigma.fst e,congrArg (fun p : Σ _ : V, V => p.2) e⟩)

theorem off_nb (hu : u ∈ S) (hx : u ≠ x) (hy : u ≠ y) :
    (G.restrict (R.zone S)).nb u = G.nb u := by
  rw [G.restrict_nb (R.zone_in hu)]
  apply inter_eq_left.mpr
  intro c hc
  apply (R.zone_touch h.sub hu hc).mpr
  by_contra hd
  exact (h.only hu hc hd).elim (fun e => hx e.1) (fun e => hy e.1)

theorem first_out : a ∉ R.zone S :=
  fun ha => h.out₁ ((R.zone_touch h.sub h.left h.first).mp ha)

theorem port_nb : G.nb x = insert a ((G.restrict (R.zone S)).nb x) := by
  ext c
  rw [G.restrict_nb (R.zone_in h.left),mem_insert,mem_inter]
  constructor
  · intro hc
    by_cases hd : R.dst x c ∈ S
    · exact .inr ⟨hc,(R.zone_touch h.sub h.left hc).mpr hd⟩
    exact .inl (((h.only h.left hc hd).resolve_right (fun e => h.src_ne e.1)).2)
  · exact fun hm => hm.elim (fun e => e.symm ▸ h.first) And.left

theorem port_card : ((G.restrict (R.zone S)).nb x).card = 2 := by
  have hn : a ∉ (G.restrict (R.zone S)).nb x := fun e => h.first_out (G.restrict_mem.mp e).2.2
  have he := mem_joints.mp (h.sub h.left)
  rw [h.port_nb,card_insert_of_notMem hn] at he
  omega

end TwoCut

end Chroma.Frame.Routes
end

/- RouteShore -/
section
/-! A shore with two outgoing arms has a two-edge boundary. Removing
the joint of one exit leaves a three-edge boundary. Neither can split
into two nonempty pieces in a graph with no cut smaller than two. -/
namespace Chroma.Frame.Routes.TwoCut
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S : Finset V} {x y a b : V} (h : R.TwoCut S x y a b)
include h

theorem cross : G.cross (R.zone S) = 2 := (R.zone_cross h.sub).trans h.count

theorem erase_cross : G.cross ((R.zone S).erase x) = 3 := by
  have hc := G.cross_partition (R.zone_sub h.sub)
    (singleton_subset_iff.mpr (R.zone_in h.left))
  rw [G.cross_single,mem_joints.mp (h.sub h.left),sdiff_singleton_eq_erase,
    (G.restrict _).cross_single,h.port_card,h.cross] at hc
  omega

theorem linked (hl : G.Linked 2) : (G.restrict (R.zone S)).Linked 1 :=
  hl.restrict_small_cross (R.zone_sub h.sub) (by rw [h.cross]; decide)

theorem erase_linked (hl : G.Linked 2) : (G.restrict ((R.zone S).erase x)).Linked 1 :=
  hl.restrict_small_cross ((erase_subset _ _).trans (R.zone_sub h.sub))
    (by rw [h.erase_cross]; decide)

end Chroma.Frame.Routes.TwoCut
end

/- EdgeCap -/
section
/-! Collapsing the far shore of a small cut to a single vertex. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S U : Finset V} {x y z : V}

def cutTips (G : Frame V) (S : Finset V) : Finset V :=
  S.filter fun x => 0 < (G.nb x \ S).card

theorem mem_cutTips (G : Frame V) :
    x ∈ G.cutTips S ↔ x ∈ S ∧ (G.nb x \ S).Nonempty := by
  rw [cutTips,mem_filter,card_pos]

theorem cutTips_card (G : Frame V) (hs : ∀ x ∈ S, (G.nb x \ S).card ≤ 1) :
    (G.cutTips S).card = G.cross S := by
  calc
    _ = ∑ _ ∈ G.cutTips S, 1 := by simp
    _ = G.cross S := by
      rw [cutTips,sum_filter,cross]
      apply sum_congr rfl
      intro x hx
      have := hs x hx
      split <;> omega

/-- Retain the subframe on S, attaching the new vertex z exactly once
to each vertex of S that had an outside neighbour. -/
structure EdgeCap (G : Frame V) (S : Finset V) (z : V) (H : Frame V) : Prop where
  sub : S ⊆ G.verts
  fresh : z ∉ S
  verts : H.verts = insert z S
  internal : ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → (y ∈ H.nb x ↔ y ∈ G.nb x)
  rim : ∀ ⦃x : V⦄, x ∈ S → (z ∈ H.nb x ↔ (G.nb x \ S).Nonempty)

theorem edge_cap (G : Frame V) (hs : S ⊆ G.verts) (hz : z ∉ S)
    (hc : (G.cutTips S).card ≤ 3) : ∃ H : Frame V, G.EdgeCap S z H := by
  let P := G.cutTips S
  let A := G.restrict S
  let N := fun u => if u = z then P else if u ∈ P then insert z (A.nb u) else A.nb u
  have hp : P ⊆ S := filter_subset _ _
  have hzp : z ∉ P := fun h => hz (hp h)
  have hza : z ∉ A.verts := by rw [show A.verts = S from G.restrict_verts hs]; exact hz
  have mem (u v : V) : v ∈ N u ↔ v ∈ A.nb u ∨
      (u = z ∧ v ∈ P) ∨ (v = z ∧ u ∈ P) := by
    by_cases hu : u = z
    · subst u
      simp [N,A.nb_eq_empty hza,hzp]
    by_cases h : u ∈ P
    · simp [N,hu,h,or_comm]
    · simp [N,hu,h]
  have sub : ∀ {u v}, v ∈ N u → v ∈ insert z S := by
    intro u v hv
    rcases (mem u v).mp hv with h | ⟨_,h⟩ | ⟨rfl,_⟩
    · exact mem_insert_of_mem (G.restrict_mem.mp h).2.2
    · exact mem_insert_of_mem (hp h)
    · exact mem_insert_self _ _
  have sym : ∀ {u v}, v ∈ N u → u ∈ N v := by
    intro u v hv
    rw [mem] at hv ⊢
    rcases hv with h | h | h
    · exact .inl (A.symm h)
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  have ir (u : V) : u ∉ N u := by
    intro h
    rcases (mem u u).mp h with e | e | e
    · exact A.loop _ e
    · exact hzp (e.1 ▸ e.2)
    · exact hzp (e.1 ▸ e.2)
  have cap (u : V) : (N u).card ≤ 3 := by
    unfold N
    split
    · exact hc
    split
    · rename_i hu
      have h1 := (G.mem_cutTips.mp hu).2
      have h2 := card_pos.mpr h1
      have h3 := card_sdiff_add_card_inter (G.nb u) S
      have h4 := G.bound u
      apply (card_insert_le _ _).trans
      rw [show A.nb u = G.nb u ∩ S from G.restrict_nb (hp hu)]
      omega
    · exact A.bound _
  let H : Frame V := ⟨insert z S,N,sub,sym,ir,cap⟩
  refine ⟨H,hs,hz,rfl,?_,?_⟩
  · intro u v hu hv
    have hu' : u ≠ z := fun e => hz (e ▸ hu)
    have hv' : v ≠ z := fun e => hz (e ▸ hv)
    change v ∈ N u ↔ _
    rw [mem]
    simp only [A,G.restrict_mem,hu,hv,hu',hv',false_and,or_false,and_true,true_and]
  · intro u hu
    have hu' : u ≠ z := fun e => hz (e ▸ hu)
    change z ∈ N u ↔ _
    rw [mem]
    simp only [A,G.restrict_mem,hz,hu',false_and,and_false,false_or,true_and,
      P,G.mem_cutTips,hu]

namespace EdgeCap

theorem tip (h : G.EdgeCap S z H) : H.nb z = G.cutTips S := by
  ext x
  rw [G.mem_cutTips]
  constructor
  · intro hx
    have hx' := H.sub hx
    rw [h.verts,mem_insert] at hx'
    have hs := hx'.resolve_left (H.ne hx).symm
    exact ⟨hs,(h.rim hs).mp (H.symm hx)⟩
  · exact fun e => H.symm ((h.rim e.1).mpr e.2)

theorem nb_inter (h : G.EdgeCap S z H) (hx : x ∈ S) (hu : U ⊆ S) :
    H.nb x ∩ U = G.nb x ∩ U := by
  ext a
  rw [mem_inter,mem_inter]
  exact ⟨fun e => ⟨(h.internal hx (hu e.2)).mp e.1,e.2⟩,
    fun e => ⟨(h.internal hx (hu e.2)).mpr e.1,e.2⟩⟩

theorem nb (h : G.EdgeCap S z H) (hx : x ∈ S) :
    H.nb x = if x ∈ G.cutTips S then insert z (G.nb x ∩ S) else G.nb x ∩ S := by
  ext y
  by_cases he : y = z
  · subst y
    rw [h.rim hx]
    split
    · rename_i h'
      exact iff_of_true (G.mem_cutTips.mp h').2 (mem_insert_self ..)
    · rename_i h'
      exact iff_of_false (fun e => h' (G.mem_cutTips.mpr ⟨hx,e⟩))
        (fun e => h.fresh (mem_inter.mp e).2)
  have ev : y ∈ H.nb x ↔ y ∈ G.nb x ∩ S := by
    rw [← h.nb_inter hx (Subset.refl _),mem_inter]
    refine ⟨fun hy => ⟨hy,?_⟩,And.left⟩
    have hm := H.sub hy
    rw [h.verts,mem_insert] at hm
    exact hm.resolve_left he
  split
  · rw [mem_insert,or_iff_right he,ev]
  · exact ev

theorem degree (h : G.EdgeCap S z H) (hx : x ∈ S) (he : (G.nb x \ S).card ≤ 1) :
    (H.nb x).card = (G.nb x).card := by
  have hi : z ∉ G.nb x ∩ S := fun e => h.fresh (mem_inter.mp e).2
  have hl := card_sdiff_add_card_inter (G.nb x) S
  rw [h.nb hx]
  split
  · rename_i h'
    have := card_pos.mpr (G.mem_cutTips.mp h').2
    rw [card_insert_of_notMem hi]
    omega
  · rename_i h'
    have : ¬ 0 < (G.nb x \ S).card := fun e => h' (G.mem_cutTips.mpr ⟨hx,card_pos.mp e⟩)
    omega

theorem cross_of_single (h : G.EdgeCap S z H) (he : ∀ a ∈ S, (G.nb a \ S).card ≤ 1)
    (hu : U ⊆ S) : H.cross U = G.cross U := by
  unfold cross
  apply sum_congr rfl
  intro a ha
  have h1 := card_sdiff_add_card_inter (H.nb a) U
  have h2 := card_sdiff_add_card_inter (G.nb a) U
  rw [h.nb_inter (hu ha) hu,h.degree (hu ha) (he a (hu ha))] at h1
  omega

theorem linked_of_single {k : ℕ} (h : G.EdgeCap S z H) (hl : G.Linked k)
    (hs : S ⊂ G.verts) (he : ∀ a ∈ S, (G.nb a \ S).card ≤ 1) : H.Linked k := by
  have side (U : Finset V) (hu : U ⊆ H.verts) (hn : U.Nonempty) (hz : z ∉ U) :
      k ≤ H.cross U := by
    have hu' : U ⊆ S := by
      intro x hx
      have hx' := hu hx
      rw [h.verts,mem_insert] at hx'
      exact hx'.resolve_left (fun e => hz (e ▸ hx))
    rw [h.cross_of_single he hu']
    exact hl U ⟨hu'.trans h.sub,fun e => hs.2 (e.trans hu')⟩ hn
  intro U hu hn
  by_cases hz : z ∈ U
  · obtain ⟨x,hx,he'⟩ := not_subset.mp hu.2
    rw [← H.cross_compl hu.1]
    exact side _ sdiff_subset ⟨x,mem_sdiff.mpr ⟨hx,he'⟩⟩ (fun e => (mem_sdiff.mp e).2 hz)
  exact side U hu.1 hn hz

theorem card (h : G.EdgeCap S z H) : H.verts.card = S.card + 1 := by
  rw [h.verts,card_insert_of_notMem h.fresh]

theorem smaller (h : G.EdgeCap S z H) (ht : 2 ≤ (G.verts \ S).card) :
    H.verts.card < G.verts.card := by
  rw [h.card]
  have := card_sdiff_add_card_eq_card h.sub
  omega

end EdgeCap
end Chroma.Frame
end

/- StarPartition -/
section
/-! When deleting a closed neighbourhood disconnects a frame, each of the
two components meets every neighbour of the deleted centre exactly once. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T : Finset V} {x y v w : V}

/-- Count a cut at the vertices on its other shore that can receive edges. -/
theorem cross_at_receivers (G : Frame V) (hs : S ⊆ G.verts) (ht : T ⊆ G.verts \ S)
    (he : ∀ ⦃a b⦄, a ∈ S → b ∈ G.nb a → b ∉ S → b ∈ T) :
    G.cross S = ∑ b ∈ T, (G.nb b ∩ S).card := by
  have hnb (b : V) : G.nb b \ (G.verts \ S) = G.nb b ∩ S := by
    ext a
    rw [mem_sdiff,mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.1,by_contra fun e => h.2 ⟨G.sub h.1,e⟩⟩,
      fun h => ⟨h.1,fun e => e.2 h.2⟩⟩
  rw [← G.cross_compl hs,cross]
  simp_rw [hnb]
  symm
  refine sum_subset ht fun b hb he' => ?_
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨ha,hm⟩ := mem_inter.mp ha
  exact he' (he hm (G.symm ha) (mem_sdiff.mp hb).2)

theorem cross_insert_balance (G : Frame V) (hs : S ⊆ G.verts)
    (hx : x ∈ G.verts) (he : x ∉ S) :
    G.cross (insert x S) + 2 * (G.nb x ∩ S).card = G.cross S + (G.nb x).card := by
  have hi := G.cross_partition (insert_subset hx hs)
    (singleton_subset_iff.mpr (mem_insert_self x S))
  have hdiff : insert x S \ {x} = S := by
    ext y
    simp only [mem_sdiff,mem_insert,mem_singleton]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun h => ⟨.inr h,fun e => he (e ▸ h)⟩⟩
  have eq : G.nb x ∩ insert x S = G.nb x ∩ S := by
    ext y
    rw [mem_inter,mem_insert,mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.resolve_left (G.ne h.1).symm⟩,
      fun h => ⟨h.1,.inr h.2⟩⟩
  rw [hdiff,G.cross_single,(G.restrict _).cross_single,G.restrict_nb
    (mem_insert_self x S),eq] at hi
  omega

theorem cross_closed_nb_le (G : Frame V) (v : V) :
    G.cross (insert v (G.nb v)) ≤ 6 := by
  rw [cross,sum_insert (G.loop v),sdiff_eq_empty_iff_subset.mpr (subset_insert _ _),
    card_empty,zero_add]
  calc
    _ ≤ ∑ _ ∈ G.nb v, 2 := by
      apply sum_le_sum
      intro w hw
      have hp := card_pos.mpr (show (G.nb w ∩ insert v (G.nb v)).Nonempty from
        ⟨v,mem_inter.mpr ⟨G.symm hw,mem_insert_self _ _⟩⟩)
      have := card_sdiff_add_card_inter (G.nb w) (insert v (G.nb v))
      have := G.bound w
      omega
    _ ≤ 6 := by rw [sum_const,smul_eq_mul]; have := G.bound v; omega

/-- One side after removing a centre and all its neighbours. -/
structure StarPart (G : Frame V) (v : V) (S : Finset V) : Prop where
  sub : S ⊆ G.verts \ insert v (G.nb v)
  cut : G.cross S = 3
  out : ∀ ⦃a b⦄, a ∈ S → b ∈ G.nb a → b ∉ S → b ∈ G.nb v

private theorem starPart_of_zero (hs : S ⊆ G.verts \ insert v (G.nb v)) (hc : G.cross S = 3)
    (hz : (G.restrict (G.verts \ insert v (G.nb v))).cross S = 0) :
    G.StarPart v S := by
  refine ⟨hs,hc,?_⟩
  intro a b ha hb h
  have hne : b ≠ v := by
    rintro rfl
    exact (mem_sdiff.mp (hs ha)).2 (mem_insert_of_mem (G.symm hb))
  by_contra he
  have hb' := mem_sdiff.mpr ⟨G.sub hb,show b ∉ insert v (G.nb v) from
    fun e => (mem_insert.mp e).elim hne he⟩
  let H := G.restrict (G.verts \ insert v (G.nb v))
  have h1 : (H.nb a \ S).card ≤ H.cross S :=
    single_le_sum (f := fun u => (H.nb u \ S).card) (fun _ _ => Nat.zero_le _) ha
  have h2 : 0 < (H.nb a \ S).card := card_pos.mpr
    ⟨b,mem_sdiff.mpr ⟨G.restrict_mem.mpr ⟨hs ha,hb,hb'⟩,h⟩⟩
  exact (Nat.ne_of_gt (h2.trans_le h1)) hz

theorem Linked.split_star (hl : G.Linked 3) (hv : v ∈ G.verts)
    (hbad : ¬ (G.restrict (G.verts \ insert v (G.nb v))).Linked 1) :
    ∃ S, G.StarPart v S ∧ G.StarPart v ((G.verts \ insert v (G.nb v)) \ S) := by
  let D := insert v (G.nb v)
  let U := G.verts \ D
  have hd : D ⊆ G.verts := insert_subset hv (G.nb_sub v)
  have hu : U ⊆ G.verts := sdiff_subset
  change ¬ (G.restrict U).Linked 1 at hbad
  unfold Linked at hbad
  push Not at hbad
  obtain ⟨S,hs,hsn,hz⟩ := hbad
  rw [G.restrict_verts hu] at hs
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hs.2
  have htn : (U \ S).Nonempty := ⟨a,mem_sdiff.mpr ⟨ha,ha'⟩⟩
  have hlt : ¬ G.verts ⊆ U := fun h => (mem_sdiff.mp (h hv)).2 (mem_insert_self _ _)
  have h1 := hl S ⟨hs.1.trans hu,fun e => hlt (e.trans hs.1)⟩ hsn
  have h2 := hl (U \ S) ⟨sdiff_subset.trans hu,fun e => hlt (e.trans sdiff_subset)⟩ htn
  have h3 := G.cross_partition hu hs.1
  have h4 : G.cross U ≤ 6 := (G.cross_compl hd).le.trans (G.cross_closed_nb_le _)
  have he : (G.restrict U).cross S = 0 := by omega
  refine ⟨S,starPart_of_zero hs.1 (by omega) he,
    starPart_of_zero (S := U \ S) sdiff_subset (by omega) ?_⟩
  have hs' : S ⊆ (G.restrict U).verts := by rw [G.restrict_verts hu]; exact hs.1
  have h := (G.restrict U).cross_compl hs'
  rw [G.restrict_verts hu,he] at h
  exact h

namespace StarPart

theorem subset (h : G.StarPart v S) : S ⊆ G.verts := h.sub.trans sdiff_subset

theorem avoids (h : G.StarPart v S) (hx : x ∈ S) : x ∉ G.nb v :=
  fun e => (mem_sdiff.mp (h.sub hx)).2 (mem_insert_of_mem e)

theorem omit_center (h : G.StarPart v S) : v ∉ S :=
  fun e => (mem_sdiff.mp (h.sub e)).2 (mem_insert_self ..)

theorem linked (h : G.StarPart v S) (hl : G.Linked 3) : (G.restrict S).Linked 1 :=
  hl.restrict_small_cross h.subset (by rw [h.cut]; decide)

theorem count (h : G.StarPart v S) (hl : G.Linked 3) (hw : w ∈ G.nb v) :
    (G.nb w ∩ S).card = 1 := by
  have le {u : V} (hu : u ∈ G.nb v) : (G.nb u ∩ S).card ≤ 1 := by
    have he : u ∉ S := fun e => h.avoids e hu
    have hv : v ∉ insert u S :=
      fun h' => (mem_insert.mp h').elim (G.ne hu) h.omit_center
    have h1 := hl (insert u S) ⟨insert_subset (G.sub hu) h.subset,
      fun e => hv (e (G.src hu))⟩ (insert_nonempty ..)
    have h2 := G.cross_insert_balance h.subset (G.sub hu) he
    have h3 := G.bound u
    rw [h.cut] at h2
    omega
  have hnb : G.nb v ⊆ G.verts \ S :=
    fun _ e => mem_sdiff.mpr ⟨G.sub e,fun h' => h.avoids h' e⟩
  have he := G.cross_at_receivers h.subset hnb h.out
  rw [h.cut] at he
  refine le_antisymm (le hw) ?_
  by_contra! hn
  have hlt : (∑ u ∈ G.nb v, (G.nb u ∩ S).card) < ∑ _ ∈ G.nb v, 1 :=
    sum_lt_sum (fun _ hu => le hu) ⟨w,hw,hn⟩
  rw [sum_const,smul_eq_mul,mul_one,← he] at hlt
  exact (G.bound v).not_gt hlt

theorem neighbor (h : G.StarPart v S) (hl : G.Linked 3) (hw : w ∈ G.nb v) :
    ∃ a ∈ S, a ∈ G.nb w := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (G.nb w ∩ S).card by rw [h.count hl hw]; decide)
  exact ⟨a,(mem_inter.mp ha).2,(mem_inter.mp ha).1⟩

end StarPart
end Chroma.Frame
end

/- ThreeCap -/
section
/-! Contraction of a three-edge cut. The retained shore must have more
than one vertex so that its three ports are distinct. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S U : Finset V} {x y z : V}

/-- Removing a port from the shore cannot leave a cut of size less than
three. Consequently every vertex on the shore has at least two internal neighbours. -/
theorem Linked.three_port_limit (hl : G.Linked 3) (hc : G.Cubic)
    (hs : S ⊆ G.verts) (hsize : 2 ≤ S.card) (hcut : G.cross S = 3) :
    ∀ x ∈ S, (G.nb x \ S).card ≤ 1 := by
  intro x hx
  have h1 := singleton_subset_iff.mpr hx
  have hu : S \ {x} ⊆ G.verts := sdiff_subset.trans hs
  have hn : (S \ {x}).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset h1,card_singleton]
    omega
  have h2 := hl _ ⟨hu,fun e => (mem_sdiff.mp (e (hs hx))).2 (mem_singleton_self x)⟩ hn
  have h3 : {x} ⊆ (G.restrict S).verts := by rw [G.restrict_verts hs]; exact h1
  have h4 := (G.restrict S).boundary_compl h3
  rw [G.restrict_verts hs,(G.restrict _).boundary_single,G.boundary_restrict sdiff_subset,
    (G.restrict _).cross_single,G.restrict_nb hx,G.holes_restrict hs,hc.boundary hs,
    hc.boundary hu,hcut] at h4
  have h5 := card_sdiff_add_card_inter (G.nb x) S
  have h6 := G.bound x
  omega

/-- The retained shore with its three outgoing edges now incident to z. -/
structure ThreeCap (G : Frame V) (S : Finset V) (z : V) (H : Frame V) : Prop
    extends G.EdgeCap S z H where
  size : 2 ≤ S.card
  cut : G.cross S = 3
  one : ∀ x ∈ S, (G.nb x \ S).card ≤ 1
  cubic : H.Cubic
  linked : H.Linked 3
  cross : ∀ ⦃U : Finset V⦄, U ⊆ S → H.cross U = G.cross U

theorem Linked.three_cap (hl : G.Linked 3) (hc : G.Cubic)
    (hs : S ⊆ G.verts) (hsize : 2 ≤ S.card) (hcut : G.cross S = 3) (hz : z ∉ S) :
    ∃ H : Frame V, G.ThreeCap S z H := by
  have he := hl.three_port_limit hc hs hsize hcut
  have ht := (G.cutTips_card he).trans hcut
  obtain ⟨H,h⟩ := G.edge_cap hs hz ht.le
  have hss : S ⊂ G.verts := by
    refine ⟨hs,fun e => ?_⟩
    have hn : G.cross S = 0 := sum_eq_zero fun a _ =>
      card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr ((G.nb_sub a).trans e))
    omega
  refine ⟨H,h,hsize,hcut,he,?_,h.linked_of_single hl hss he,fun _ hu => h.cross_of_single he hu⟩
  intro x hx
  rw [h.verts,mem_insert] at hx
  rcases hx with rfl | hx
  · rw [h.tip,ht]
  · rw [h.degree hx (he x hx),hc x (hs hx)]

namespace ThreeCap

theorem ports (h : G.ThreeCap S z H) : (G.cutTips S).card = 3 :=
  (G.cutTips_card h.one).trans h.cut

theorem unique_exit (h : G.ThreeCap S z H) (hx : x ∈ H.nb z) :
    ∃! y, y ∈ G.nb x ∧ y ∉ S := by
  rw [h.tip,G.mem_cutTips] at hx
  obtain ⟨hs,he⟩ := hx
  have e : (G.nb x \ S).card = 1 :=
    le_antisymm (h.one x hs) (Nat.succ_le_of_lt (card_pos.mpr he))
  obtain ⟨y,hy⟩ := card_eq_one.mp e
  refine ⟨y,mem_sdiff.mp (hy.symm ▸ mem_singleton_self y),?_⟩
  intro a ha
  have hm := mem_sdiff.mpr ha
  rwa [hy,mem_singleton] at hm

theorem internal_degree (h : G.ThreeCap S z H) (hx : x ∈ H.nb z) :
    (G.nb x ∩ S).card = 2 := by
  have hs := (G.mem_cutTips.mp (h.tip ▸ hx)).1
  have hc := h.cubic x (H.sub hx)
  have he : x ∈ G.cutTips S := h.tip ▸ hx
  rw [h.nb hs,ite_eq_left he,card_insert_of_notMem (fun e => h.fresh (mem_inter.mp e).2)] at hc
  omega

end ThreeCap
end Chroma.Frame
end

/- ZoneColor -/
section
namespace Chroma.Frame.Routes
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V}

/-- A local extension criterion on the contracted graph. At each outgoing
edge the sighting is any finite colour and the joint must be infinite. -/
def CanFill (R : G.Routes) (D : Finset V) : Prop :=
  ∀ t : V → V → Hue,
    (∀ x ∈ D, ∀ y ∈ R.core.nb x, y ∉ D → t x y ≠ topHue) →
    ∃ f : V → Hue, ∃ r : V → V → Hue,
      (∀ x ∈ D, ((R.core.nb x).image (r x)).card = 2) ∧
      (∀ x ∈ D, ∀ y ∈ R.core.nb x, y ∉ D → f x = topHue ∧ r x y = t x y) ∧
      ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → x ∈ D → y ∈ D →
        ArmFit l.length (f x) (r x y) (f y) (r y x)

end Chroma.Frame.Routes
end

/- ZoneBans -/
section
namespace Chroma
open Finset

theorem sight_avoid (a b : Hue) : ∃ c : Hue, c ≠ topHue ∧ c ≠ a ∧ c ≠ b := by
  revert a b
  decide

private theorem sight_pair : ∀ a b : Hue, a ≠ topHue → b ≠ topHue →
    ∃ d : Hue, d ≠ topHue ∧ ∀ c : Hue, c ≠ topHue → c ≠ d →
      ({c,a,b} : Finset Hue).card = 2 := by decide

namespace Frame

variable {V : Type} [DecidableEq V] {G : Frame V} {x y : V}

/-- For a cubic joint with two finite sightings already set, it suffices to
avoid one finite colour at the remaining exit. -/
theorem sight_ban (hc : G.Cubic) (hy : y ∈ G.nb x) (t : V → Hue)
    (ht : ∀ z ∈ G.nb x, z ≠ y → t z ≠ topHue) :
    ∃ b : Hue, b ≠ topHue ∧ ∀ r : V → Hue, r y ≠ topHue → r y ≠ b →
      (∀ z ∈ G.nb x, z ≠ y → r z = t z) → ((G.nb x).image r).card = 2 := by
  have htwo : ((G.nb x).erase y).card = 2 := by
    rw [card_erase_of_mem hy,hc x (G.src hy)]
  obtain ⟨u,v,_,huv⟩ := card_eq_two.mp htwo
  obtain ⟨hn,hu⟩ := mem_erase.mp (show u ∈ (G.nb x).erase y by rw [huv]; simp)
  obtain ⟨hm,hv⟩ := mem_erase.mp (show v ∈ (G.nb x).erase y by rw [huv]; simp)
  obtain ⟨b,hb,h⟩ := sight_pair (t u) (t v) (ht u hu hn) (ht v hv hm)
  refine ⟨b,hb,fun r hr hne he => ?_⟩
  rw [← insert_erase hy,huv,image_insert,image_insert,image_singleton,he u hu hn,he v hv hm]
  exact h _ hr hne

end Frame
end Chroma
end

/- TriangleLegs -/
section
/-! A triangle has three distinct outer neighbours. A small shore with only
three crossing edges cannot gain a vertex adjacent to two of its members.
We use that observation first at the triangle, then at the enlarged shore
formed by adjoining the two ends of an outer edge. -/

namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {H : Frame V} {S : Finset V}
  {x a b i j k I J K : V}

private theorem leg_rise (hs : S ⊆ H.verts) (hx : x ∉ S)
    (ha : a ∈ S) (he : a ∈ H.nb x) :
    H.cross (insert x S) ≤ H.cross S + 1 := by
  have := H.cross_insert_balance hs (H.src he) hx
  have := H.bound x
  have := card_pos.mpr (show (H.nb x ∩ S).Nonempty from ⟨a,mem_inter.mpr ⟨he,ha⟩⟩)
  omega

private theorem leg_fall (hs : S ⊆ H.verts) (hx : x ∉ S)
    (ha : a ∈ S) (hb : b ∈ S) (hxa : a ∈ H.nb x) (hxb : b ∈ H.nb x)
    (hne : a ≠ b) : H.cross (insert x S) + 1 ≤ H.cross S := by
  have := H.cross_insert_balance hs (H.src hxa) hx
  have := H.bound x
  have := one_lt_card_iff.mpr
    ⟨a,b,show a ∈ H.nb x ∩ S from mem_inter.mpr ⟨hxa,ha⟩,
      mem_inter.mpr ⟨hxb,hb⟩,hne⟩
  omega

private theorem leg_exclusive (hl : H.Linked 3) (hn : 8 ≤ H.verts.card)
    (hs : S ⊆ H.verts) (hk : S.card ≤ 5) (hc : H.cross S ≤ 3) (hx : x ∉ S)
    (ha : a ∈ S) (hb : b ∈ S) (hxa : a ∈ H.nb x) (hne : a ≠ b) :
    b ∉ H.nb x := by
  intro hxb
  have hlt : insert x S ⊂ H.verts := by
    refine ⟨insert_subset (H.src hxa) hs,fun e => ?_⟩
    have := card_le_card e
    have := card_insert_le x S
    omega
  have := hl _ hlt (insert_nonempty _ _)
  have := leg_fall hs hx ha hb hxa hxb hne
  omega

private theorem leg_third (hc : H.Cubic) (ha : a ∈ H.nb x) (hb : b ∈ H.nb x)
    (hne : a ≠ b) : ∃ y ∈ H.nb x, y ∉ ({x,a,b} : Finset V) ∧ H.nb x = {a,b,y} := by
  have hns : ¬ H.nb x ⊆ {a,b} := by
    intro h
    have := card_le_card h
    rw [hc x (H.src ha),card_pair hne] at this
    omega
  obtain ⟨y,hy,he⟩ := not_subset.mp hns
  refine ⟨y,hy,fun e => he ((mem_insert.mp e).resolve_left (H.ne hy).symm),?_⟩
  have hya : a ≠ y := fun e => he (mem_insert.mpr (.inl e.symm))
  have hyb : b ≠ y := fun e => he (mem_insert.mpr (.inr (mem_singleton.mpr e.symm)))
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    rw [mem_insert,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  rw [card_insert_of_notMem (by simp [hne,hya]),card_pair hyb]
  exact H.bound x

/-- An ordered triangle and its three legs in a large cubic skeleton. -/
structure Legs (H : Frame V) (i j k I J K : V) : Prop where
  hl : H.Linked 3
  hc : H.Cubic
  hn : 8 ≤ H.verts.card
  hij : j ∈ H.nb i
  hik : k ∈ H.nb i
  hjk : k ∈ H.nb j
  hiI : I ∈ H.nb i
  hjJ : J ∈ H.nb j
  hkK : K ∈ H.nb k
  outI : I ∉ ({i,j,k} : Finset V)
  outJ : J ∉ ({i,j,k} : Finset V)
  outK : K ∉ ({i,j,k} : Finset V)

theorem Linked.triangle_legs (hl : H.Linked 3) (hc : H.Cubic) (hn : 8 ≤ H.verts.card)
    (hij : j ∈ H.nb i) (hik : k ∈ H.nb i) (hjk : k ∈ H.nb j) :
    ∃ I J K, H.Legs i j k I J K := by
  obtain ⟨I,hiI,hI,_⟩ := leg_third hc hij hik (H.ne hjk)
  obtain ⟨J,hjJ,hJ,_⟩ := leg_third hc (H.symm hij) hjk (H.ne hik)
  obtain ⟨K,hkK,hK,_⟩ := leg_third hc (H.symm hik) (H.symm hjk) (H.ne hij)
  refine ⟨I,J,K,hl,hc,hn,hij,hik,hjk,hiI,hjJ,hkK,hI,?_,?_⟩
  · rwa [insert_comm i j]
  · rwa [pair_comm j k,insert_comm i k]

namespace Legs

variable (h : H.Legs i j k I J K)
include h

theorem rot : H.Legs j k i J K I := by
  have he : ({j,k,i} : Finset V) = {i,j,k} := by rw [pair_comm k i,insert_comm j i]
  exact ⟨h.hl,h.hc,h.hn,h.hjk,H.symm h.hij,H.symm h.hik,h.hjJ,h.hkK,h.hiI,
    he.symm ▸ h.outJ,he.symm ▸ h.outK,he.symm ▸ h.outI⟩

theorem flip : H.Legs j i k J I K := by
  have he : ({j,i,k} : Finset V) = {i,j,k} := insert_comm _ _ _
  exact ⟨h.hl,h.hc,h.hn,H.symm h.hij,h.hjk,h.hik,h.hjJ,h.hiI,h.hkK,
    he.symm ▸ h.outJ,he.symm ▸ h.outI,he.symm ▸ h.outK⟩

private theorem tri_sub : ({i,j,k} : Finset V) ⊆ H.verts :=
  insert_subset (H.src h.hij) (insert_subset (H.sub h.hij) (singleton_subset_iff.mpr (H.sub h.hik)))

private theorem tri_card : ({i,j,k} : Finset V).card = 3 := by
  rw [card_insert_of_notMem (by simp [H.ne h.hij,H.ne h.hik]),card_pair (H.ne h.hjk)]

private theorem tri_cross : H.cross {i,j,k} ≤ 3 := by
  have hk : ({k} : Finset V) ⊆ H.verts := singleton_subset_iff.mpr (H.sub h.hjk)
  have hjk := insert_subset (H.src h.hjk) hk
  have := leg_rise hk (show j ∉ ({k} : Finset V) by simp [H.ne h.hjk])
    (mem_singleton_self k) h.hjk
  have := leg_fall hjk (show i ∉ ({j,k} : Finset V) by simp [H.ne h.hij,H.ne h.hik])
    (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self k)) h.hij h.hik (H.ne h.hjk)
  have hc : H.cross {k} ≤ 3 := by rw [H.cross_single]; exact H.bound k
  omega

theorem hjI : I ∉ H.nb j := fun e =>
  leg_exclusive h.hl h.hn h.tri_sub (by rw [h.tri_card]; decide) h.tri_cross h.outI
    (by simp) (by simp) (H.symm h.hiI) (H.ne h.hij) (H.symm e)

theorem hkI : I ∉ H.nb k := fun e =>
  leg_exclusive h.hl h.hn h.tri_sub (by rw [h.tri_card]; decide) h.tri_cross h.outI
    (by simp) (by simp) (H.symm h.hiI) (H.ne h.hik) (H.symm e)

theorem hiJ : J ∉ H.nb i := h.flip.hjI
theorem hkJ : J ∉ H.nb k := h.flip.hkI
theorem hiK : K ∉ H.nb i := h.rot.rot.hjI
theorem hjK : K ∉ H.nb j := h.rot.rot.hkI

theorem neIJ : I ≠ J := fun e => h.hjI (e.symm ▸ h.hjJ)
theorem neIK : I ≠ K := h.rot.rot.neIJ.symm
theorem neJK : J ≠ K := h.rot.neIJ

omit h in
private theorem pair_eq : ({i,j,k,I,J} : Finset V) = insert J (insert I {i,j,k}) := by
  ext
  simp only [mem_insert,mem_singleton,or_comm,or_left_comm]

private theorem out_pair : J ∉ insert I ({i,j,k} : Finset V) :=
  fun e => (mem_insert.mp e).elim h.neIJ.symm h.outJ

theorem hd : ({i,j,k,I,J} : Finset V).card = 5 := by
  rw [pair_eq,card_insert_of_notMem h.out_pair,card_insert_of_notMem h.outI,h.tri_card]

theorem sub : ({i,j,k,I,J} : Finset V) ⊆ H.verts := by
  rw [pair_eq]
  exact insert_subset (H.sub h.hjJ) (insert_subset (H.sub h.hiI) h.tri_sub)

theorem cross_le : H.cross {i,j,k,I,J} ≤ 5 := by
  have := leg_rise h.tri_sub h.outI (by simp) (H.symm h.hiI)
  have := leg_rise (insert_subset (H.sub h.hiI) h.tri_sub) h.out_pair
    (by simp) (H.symm h.hjJ)
  have := h.tri_cross
  rw [pair_eq]
  omega

theorem linked : (H.restrict (H.verts \ {i,j,k,I,J})).Linked 1 := by
  apply h.hl.restrict_small_cross sdiff_subset
  rw [H.cross_compl h.sub]
  exact lt_of_le_of_lt h.cross_le (by decide)

private theorem pair_tight (e : J ∈ H.nb I) : H.cross {i,j,k,I,J} ≤ 3 := by
  have := leg_rise h.tri_sub h.outI (by simp) (H.symm h.hiI)
  have := leg_fall (insert_subset (H.sub h.hiI) h.tri_sub) h.out_pair
    (by simp) (mem_insert_self _ _) (H.symm h.hjJ) (H.symm e)
    (fun a => h.outI (a ▸ (show j ∈ ({i,j,k} : Finset V) by simp)))
  have := h.tri_cross
  rw [pair_eq]
  omega

theorem sparse (e : J ∈ H.nb I) : K ∉ H.nb I ∧ K ∉ H.nb J := by
  have hK : K ∉ ({i,j,k,I,J} : Finset V) := by
    rw [pair_eq,mem_insert,mem_insert]
    exact fun t => t.elim h.neJK.symm (fun u => u.elim h.neIK.symm h.outK)
  have ho {b : V} (hb : b ∈ ({i,j,k,I,J} : Finset V)) (hne : k ≠ b) (he : K ∈ H.nb b) :=
    leg_exclusive h.hl h.hn h.sub h.hd.le (h.pair_tight e) hK
      (by simp) hb (H.symm h.hkK) hne (H.symm he)
  exact ⟨ho (by simp) (fun a => h.outI (a ▸ (show k ∈ ({i,j,k} : Finset V) by simp))),
    ho (by simp) (fun a => h.outJ (a ▸ (show k ∈ ({i,j,k} : Finset V) by simp)))⟩

/-- If the two outer vertices touch, neither can lie on any triangle. -/
theorem no_triangle (e : J ∈ H.nb I) :
    ∀ x ∈ H.nb I, ∀ y ∈ H.nb I, y ∉ H.nb x := by
  have hiJ : i ≠ J := fun a => h.outJ (a ▸ (show i ∈ ({i,j,k} : Finset V) by simp))
  obtain ⟨p,hp,hp',he⟩ := leg_third h.hc (H.symm h.hiI) e hiJ
  have ho : p ∉ ({i,j,k,I,J} : Finset V) := by
    intro ha
    rw [mem_insert,mem_insert,mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hp' (by simp)
    · exact h.hjI (H.symm hp)
    · exact h.hkI (H.symm hp)
    · exact H.loop _ hp
    · exact hp' (by simp)
  have ht {b : V} (hb : b ∈ ({i,j,k,I,J} : Finset V)) (hne : I ≠ b) : b ∉ H.nb p :=
    leg_exclusive h.hl h.hn h.sub h.hd.le (h.pair_tight e) ho
      (by simp) hb (H.symm hp) hne
  have hpi : i ∉ H.nb p := ht (by simp) (H.ne h.hiI).symm
  have hpJ : J ∉ H.nb p := ht (by simp) (H.ne e)
  intro x hx y hy
  rw [he,mem_insert,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact H.loop _
  · exact h.hiJ
  · exact fun a => hpi (H.symm a)
  · exact fun a => h.hiJ (H.symm a)
  · exact H.loop _
  · exact fun a => hpJ (H.symm a)
  · exact hpi
  · exact hpJ
  · exact H.loop _

theorem nbi : H.nb i = {j,k,I} := by
  obtain ⟨y,_,_,he⟩ := leg_third h.hc h.hij h.hik (H.ne h.hjk)
  have hi := h.hiI
  rw [he,mem_insert,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact (h.outI (by simp)).elim
  · exact (h.outI (by simp)).elim
  · exact he

theorem nbj : H.nb j = {i,k,J} := h.flip.nbi

theorem nbk : H.nb k = {i,j,K} := h.rot.rot.nbi

theorem nodup : [i,j,k,I,J,K].Nodup := by
  change ([i,j,k] ++ [I,J,K]).Nodup
  refine List.nodup_append.mpr ⟨by simp [H.ne h.hij,H.ne h.hik,H.ne h.hjk],
    by simp [h.neIJ,h.neIK,h.neJK],?_⟩
  intro y hy
  have ht : y ∈ ({i,j,k} : Finset V) := by simpa using hy
  have hI : y ≠ I := fun e => h.outI (e ▸ ht)
  have hJ : y ≠ J := fun e => h.outJ (e ▸ ht)
  have hK : y ≠ K := fun e => h.outK (e ▸ ht)
  simp [hI,hJ,hK]

theorem card_six : ({i,j,k,I,J,K} : Finset V).card = 6 := by
  simpa using List.toFinset_card_of_nodup h.nodup

end Legs
end Chroma.Frame
end

/- TriangleRows -/
section
namespace Chroma.Frame.Routes
open Finset

variable {V : Type} [DecidableEq V] {H : Frame V} {i j k I J x y z a : V}

namespace TriangleRows

theorem distinct (hd : ({i,j,k,I,J} : Finset V).card = 5) :
    i ≠ j ∧ i ≠ k ∧ i ≠ I ∧ i ≠ J ∧ j ≠ k ∧ j ≠ I ∧ j ≠ J ∧ k ≠ I ∧ k ≠ J ∧ I ≠ J := by
  let v := fun n : ℕ => ([i,j,k,I,J][n]?).getD i
  have hv : (range 5).image v = {i,j,k,I,J} := by
    rw [show range 5 = {0,1,2,3,4} by decide,image_insert,image_insert,
      image_insert,image_insert,image_singleton]
    rfl
  have hin : Set.InjOn v (↑(range 5) : Set ℕ) := card_image_iff.mp (by rw [hv,hd,card_range])
  have h (s t : ℕ) (e : s < 5 ∧ t < 5 ∧ s ≠ t) : v s ≠ v t :=
    fun he => e.2.2 (hin (mem_range.mpr e.1) (mem_range.mpr e.2.1) he)
  exact ⟨h 0 1 (by decide),h 0 2 (by decide),h 0 3 (by decide),h 0 4 (by decide),
    h 1 2 (by decide),h 1 3 (by decide),h 1 4 (by decide),h 2 3 (by decide),
    h 2 4 (by decide),h 3 4 (by decide)⟩

theorem full (hy : y ∈ H.nb x) (hz : z ∈ H.nb x) (ha : a ∈ H.nb x)
    (hyz : y ≠ z) (hya : y ≠ a) (hza : z ≠ a) : H.nb x = {y,z,a} := by
  symm
  apply eq_of_subset_of_card_le
  · intro u hu
    rw [mem_insert,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> assumption
  · rw [card_insert_of_notMem (by simp [hyz,hya]),card_pair hza]
    exact H.bound _

theorem independent (hkI : I ∉ H.nb k) (hkJ : J ∉ H.nb k) (hIJ : J ∉ H.nb I) :
    ∀ x ∈ ({k,I,J} : Finset V), ∀ y ∈ ({k,I,J} : Finset V), y ∉ H.nb x := by
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  · exact H.loop _
  · exact hkI
  · exact hkJ
  · exact fun h => hkI (H.symm h)
  · exact H.loop _
  · exact hIJ
  · exact fun h => hkJ (H.symm h)
  · exact fun h => hIJ (H.symm h)
  · exact H.loop _

theorem third (hc : H.Cubic) (hi : i ∈ H.nb k) (hj : j ∈ H.nb k) (hij : i ≠ j)
    (hkI : I ∉ H.nb k) (hkJ : J ∉ H.nb k) :
    ∃ z, z ∈ H.nb k ∧ z ∉ ({i,j,k,I,J} : Finset V) ∧ H.nb k = {i,j,z} := by
  have hm := mem_erase.mpr (show j ≠ i ∧ j ∈ H.nb k from ⟨hij.symm,hj⟩)
  have hn : (((H.nb k).erase i).erase j).card = 1 := by
    rw [card_erase_of_mem hm,card_erase_of_mem hi,hc k (H.src hi)]
  obtain ⟨z,he⟩ := card_eq_one.mp hn
  have hz : z ∈ ((H.nb k).erase i).erase j := by rw [he]; simp
  obtain ⟨hzj,hu⟩ := mem_erase.mp hz
  obtain ⟨hzi,hz⟩ := mem_erase.mp hu
  refine ⟨z,hz,?_,by rw [← he,insert_erase hm,insert_erase hi]⟩
  simp only [mem_insert,mem_singleton,not_or]
  exact ⟨hzi,hzj,(H.ne hz).symm,fun e => hkI (e ▸ hz),fun e => hkJ (e ▸ hz)⟩

structure Shape (H : Frame V) (i j k I J : V) : Prop where
  row_i : H.nb i = {j,k,I}
  row_j : H.nb j = {i,k,J}
  row_k : ∃ z, z ∈ H.nb k ∧ z ∉ ({i,j,k,I,J} : Finset V) ∧ H.nb k = {i,j,z}
  only_i : ∀ z ∈ H.nb I, z ≠ i → z ∉ ({i,j,k,I,J} : Finset V)
  only_j : ∀ z ∈ H.nb J, z ≠ j → z ∉ ({i,j,k,I,J} : Finset V)
  free : ∀ x ∈ ({k,I,J} : Finset V), ∀ y ∈ ({k,I,J} : Finset V), y ∉ H.nb x

theorem shape (hc : H.Cubic) (hd : ({i,j,k,I,J} : Finset V).card = 5)
    (hij : j ∈ H.nb i) (hik : k ∈ H.nb i) (hjk : k ∈ H.nb j)
    (hiI : I ∈ H.nb i) (hjJ : J ∈ H.nb j)
    (hkI : I ∉ H.nb k) (hkJ : J ∉ H.nb k) (hIJ : J ∉ H.nb I) :
    Shape H i j k I J := by
  obtain ⟨dij,dik,_,diJ,djk,djI,_,dkI,dkJ,dIJ⟩ := distinct hd
  have ni := full hij hik hiI djk djI dkI
  have nj := full (H.symm hij) hjk hjJ dik diJ dkJ
  have hf := independent hkI hkJ hIJ
  refine ⟨ni,nj,third hc (H.symm hik) (H.symm hjk) dij hkI hkJ,?_,?_,hf⟩
  · intro z hz hn h
    rcases mem_insert.mp ((mem_insert.mp h).resolve_left hn) with rfl|he
    · have := H.symm hz
      rw [nj,mem_insert,mem_insert,mem_singleton] at this
      exact this.elim (H.ne hiI).symm (fun h => h.elim dkI.symm dIJ)
    exact hf _ (by simp) _ he hz
  · intro z hz hn h
    rcases mem_insert.mp h with rfl|he
    · have := H.symm hz
      rw [ni,mem_insert,mem_insert,mem_singleton] at this
      exact this.elim (H.ne hjJ).symm (fun h => h.elim dkJ.symm dIJ.symm)
    exact hf _ (by simp) _ ((mem_insert.mp he).resolve_left hn) hz

end TriangleRows
end Chroma.Frame.Routes
end

/- ForkFill -/
section
/-! A star in the contracted graph, with at least one short marked arm.
The leaves receive the infinite colour. Each imposes a single forbidden
finite colour on the sighting towards its centre. -/

namespace Chroma.Frame.Routes
open Finset

private def Spoke (n : ℕ) (b c p u : Hue) : Prop :=
  u ≠ topHue ∧ u ≠ b ∧ ArmFit n c p topHue u

private theorem spoke_direct {c b : Hue} (hc : c ≠ topHue) (hb : c ≠ b) :
    Spoke 0 b c topHue c :=
  ⟨hc,hb,armFit_zero.mpr ⟨hc,rfl,rfl⟩⟩

private theorem spoke_mark {c b p : Hue} (hc : c ≠ topHue) (hp : p ≠ topHue)
    (hb : p ≠ b) (hne : c ≠ p) : Spoke 1 b c p p := by
  refine ⟨hp,hb,armFit_one.mpr ⟨hne,hp.symm,hp,hp,rfl,?_⟩⟩
  rw [pair_comm c topHue,insert_idem,card_pair hc.symm]

private theorem spoke_triple {m n : ℕ} (hm : m ≤ 1) (hn : n ≤ 1)
    (a b d : Hue) (ha : a ≠ topHue) :
    ∃ c p q r u w z : Hue, ({p,q,r} : Finset Hue).card = 2 ∧
      Spoke 1 a c p u ∧ Spoke m b c q w ∧ Spoke n d c r z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm'
  · rcases Nat.eq_zero_or_pos n with rfl | hn'
    · obtain ⟨c,hc,hb,hd⟩ := sight_avoid b d
      obtain ⟨p,hp,hpa,hpc⟩ := sight_avoid a c
      refine ⟨c,p,topHue,topHue,p,c,c,?_,spoke_mark hc hp hpa hpc.symm,
        spoke_direct hc hb,spoke_direct hc hd⟩
      rw [insert_eq_of_mem (mem_singleton_self topHue),card_pair hp]
    rw [show n = 1 by omega]
    obtain ⟨p,hp,hpa,hpd⟩ := sight_avoid a d
    obtain ⟨c,hc,hcp,hcb⟩ := sight_avoid p b
    refine ⟨c,p,topHue,p,p,c,p,?_,spoke_mark hc hp hpa hcp,
      spoke_direct hc hcb,spoke_mark hc hp hpd hcp⟩
    rw [pair_comm topHue p,insert_idem,card_pair hp]
  rw [show m = 1 by omega]
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · obtain ⟨p,hp,hpa,hpb⟩ := sight_avoid a b
    obtain ⟨c,hc,hcp,hcd⟩ := sight_avoid p d
    refine ⟨c,p,p,topHue,p,p,c,?_,spoke_mark hc hp hpa hcp,
      spoke_mark hc hp hpb hcp,spoke_direct hc hcd⟩
    rw [insert_idem,card_pair hp]
  rw [show n = 1 by omega]
  obtain ⟨q,hq,hqa,hqb⟩ := sight_avoid a b
  obtain ⟨p,hp,hpa,hpq⟩ := sight_avoid a q
  have hm₁ := spoke_mark ha hp hpa hpa.symm
  have hm₂ := spoke_mark ha hq hqb hqa.symm
  by_cases hpd : p = d
  · refine ⟨a,p,q,q,p,q,q,?_,hm₁,hm₂,spoke_mark ha hq (hpd ▸ hpq.symm) hqa.symm⟩
    rw [insert_eq_of_mem (mem_singleton_self q),card_pair hpq]
  refine ⟨a,p,q,p,p,q,p,?_,hm₁,hm₂,spoke_mark ha hp hpd hpa.symm⟩
  rw [pair_comm q p,insert_idem,card_pair hpq]

variable {V : Type} [DecidableEq V] {G : Frame V} (R : G.Routes) {v : V}

private theorem star_palette (hs : R.Simple) (hv : v ∈ G.joints)
    (hshort : ∀ ⦃x : V⦄ ⦃l : List V⦄, G.Arm v x l → l.length ≤ 1)
    (hmark : ∃ x l, G.Arm v x l ∧ l.length = 1)
    (b : V → Hue) (hb : ∀ x ∈ R.core.nb v, b x ≠ topHue) :
    ∃ c : Hue, ∃ g d : V → Hue, ((R.core.nb v).image g).card = 2 ∧
      ∀ ⦃x : V⦄ ⦃l : List V⦄, G.Arm v x l → Spoke l.length (b x) c (g x) (d x) := by
  obtain ⟨x,l,px,hl⟩ := hmark
  have hx := R.core_mem_iff_arm.mpr ⟨l,px⟩
  have ht : ((R.core.nb v).erase x).card = 2 := by
    rw [card_erase_of_mem hx,R.core_cubic hs v hv]
  obtain ⟨y,z,hyz,he⟩ := card_eq_two.mp ht
  obtain ⟨hyx,hy⟩ := mem_erase.mp (show y ∈ (R.core.nb v).erase x by rw [he]; simp)
  obtain ⟨hzx,hz⟩ := mem_erase.mp (show z ∈ (R.core.nb v).erase x by rw [he]; simp)
  have hn : R.core.nb v = {x,y,z} := by rw [← he,insert_erase hx]
  obtain ⟨m,py⟩ := R.core_mem_iff_arm.mp hy
  obtain ⟨n,pz⟩ := R.core_mem_iff_arm.mp hz
  obtain ⟨c,p,q,r,u,w,t,hc,hx',hy',hz'⟩ :=
    spoke_triple (hshort py) (hshort pz) (b x) (b y) (b z) (hb x hx)
  refine ⟨c,(fun i => if i = x then p else if i = y then q else r),
    (fun i => if i = x then u else if i = y then w else t),?_,?_⟩
  · simpa only [hn,image_insert,image_singleton,ite_true,hyx,hzx,hyz.symm,ite_false] using hc
  intro i s h
  have hi := R.core_mem_iff_arm.mpr ⟨s,h⟩
  rw [hn,mem_insert,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · simpa only [R.arm_unique hs h px,hl,ite_true] using hx'
  · simpa only [R.arm_unique hs h py,hyx,ite_false,ite_true] using hy'
  · simpa only [R.arm_unique hs h pz,hzx,hyz.symm,ite_false] using hz'

/-- The four joints in a star with independent leaves can always be filled
when all its arms have length at most one and some arm is marked. -/
theorem canFill_star (hs : R.Simple) (hv : v ∈ G.joints)
    (htri : ∀ x ∈ R.core.nb v, ∀ y ∈ R.core.nb v, y ∉ R.core.nb x)
    (hshort : ∀ ⦃x : V⦄ ⦃l : List V⦄, G.Arm v x l → l.length ≤ 1)
    (hmark : ∃ x l, G.Arm v x l ∧ l.length = 1) :
    R.CanFill (insert v (R.core.nb v)) := by
  intro t ht
  have bans (x : V) (hx : x ∈ R.core.nb v) :=
    sight_ban (R.core_cubic hs) (R.core.symm hx) (t x) (by
      intro y hy hn
      refine ht x (mem_insert_of_mem hx) y hy ?_
      intro h
      exact htri x hx y ((mem_insert.mp h).resolve_left hn) hy)
  choose! b hb hh using bans
  obtain ⟨c,g,d,hg,hd⟩ := R.star_palette hs hv hshort hmark b hb
  let f : V → Hue := fun x => if x = v then c else topHue
  let r : V → V → Hue := fun x y =>
    if x = v then g y else if y = v then d x else t x y
  have main {x : V} {l : List V} (h : G.Arm v x l) :
      ArmFit l.length (f v) (r v x) (f x) (r x v) := by
    simpa only [f,r,h.ne.symm,ite_false,ite_true] using (hd h).2.2
  refine ⟨f,r,?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simpa only [r,ite_true] using hg
    have hn := (R.core.ne hx).symm
    obtain ⟨l,h⟩ := R.core_mem_iff_arm.mp hx
    apply hh x hx
    · simpa only [r,hn,ite_false,ite_true] using (hd h).1
    · simpa only [r,hn,ite_false,ite_true] using (hd h).2.1
    · intro y _ hy
      simp only [r,hn,hy,ite_false]
  · intro x _ y hy hout
    have hne : x ≠ v := by
      rintro rfl
      exact hout (mem_insert_of_mem hy)
    have hyne : y ≠ v := fun e => hout (mem_insert.mpr (.inl e))
    exact ⟨ite_eq_right hne,by simp only [r,hne,hyne,ite_false]⟩
  · intro x y l h hx hy
    rcases mem_insert.mp hx with rfl | hx
    · exact main h
    rcases mem_insert.mp hy with rfl | hy
    · rw [← List.length_reverse]
      exact (main h.reverse).symm
    exact (htri x hx y hy (R.core_mem_iff_arm.mpr ⟨l,h⟩)).elim

end Chroma.Frame.Routes
end

/- StarSwitch -/
section
/-! Switching a star at a marked edge. If both endpoints disconnect their
respective complements, two cuts of size three would intersect in a set
with at most two outgoing edges. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S T : Finset V} {v w z : V}

namespace StarPart

theorem leaf_triangle_free (hs : G.StarPart v S) (ht : G.StarPart v T)
    (hd : Disjoint S T) (hl : G.Linked 3) (he : w ∈ G.nb v) :
    ∀ x ∈ G.nb w, ∀ y ∈ G.nb w, y ∉ G.nb x := by
  obtain ⟨a,ha,ha'⟩ := hs.neighbor hl he
  obtain ⟨b,hb,hb'⟩ := ht.neighbor hl he
  have hva : v ≠ a := fun e => hs.omit_center (e.symm ▸ ha)
  have hvb : v ≠ b := fun e => ht.omit_center (e.symm ▸ hb)
  have hbs : b ∉ S := fun e => disjoint_left.mp hd e hb
  have hab : a ≠ b := fun e => hbs (e ▸ ha)
  have hne : b ∉ G.nb a := fun e => ht.avoids hb (hs.out ha e hbs)
  have eq : G.nb w = {v,a,b} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      rw [mem_insert,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact G.symm he
      · exact ha'
      · exact hb'
    · rw [card_insert_of_notMem (by simp [hva,hvb]),card_pair hab]
      exact G.bound w
  intro x hx y hy
  rw [eq,mem_insert,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact G.loop _
  · exact hs.avoids ha
  · exact ht.avoids hb
  · exact fun e => hs.avoids ha (G.symm e)
  · exact G.loop _
  · exact hne
  · exact fun e => ht.avoids hb (G.symm e)
  · exact fun e => hne (G.symm e)
  · exact G.loop _

/-- A cell common to both partitions can send edges only to one neighbour
of each centre. Each of those neighbours receives at most one edge. -/
theorem disjoint_of_adj (hs : G.StarPart v S) (ht : G.StarPart w T)
    (hl : G.Linked 3) (he : w ∈ G.nb v) (hsep : ∀ b ∈ G.nb v, b ∉ G.nb w) :
    Disjoint S T := by
  let U := S ∩ T
  let E := (G.nb v ∩ T) ∪ (G.nb w ∩ S)
  have hu : U ⊆ G.verts := inter_subset_left.trans hs.subset
  have hsub : E ⊆ G.verts \ U := by
    intro b hb
    rcases mem_union.mp hb with h | h
    · have h' := (mem_inter.mp h).1
      exact mem_sdiff.mpr ⟨G.sub h',fun e => hs.avoids (mem_inter.mp e).1 h'⟩
    · have h' := (mem_inter.mp h).1
      exact mem_sdiff.mpr ⟨G.sub h',fun e => ht.avoids (mem_inter.mp e).2 h'⟩
  have out : ∀ ⦃a b⦄, a ∈ U → b ∈ G.nb a → b ∉ U → b ∈ E := by
    intro a b ha hb hn
    obtain ⟨ha,ha'⟩ := mem_inter.mp ha
    by_cases h : b ∈ S
    · exact mem_union.mpr (.inr (mem_inter.mpr
        ⟨ht.out ha' hb (fun e => hn (mem_inter.mpr ⟨h,e⟩)),h⟩))
    have he' := hs.out ha hb h
    exact mem_union.mpr (.inl (mem_inter.mpr ⟨he',by_contra fun e =>
      hsep b he' (ht.out ha' hb e)⟩))
  have bound : G.cross U ≤ 2 := by
    rw [G.cross_at_receivers hu hsub out]
    calc
      _ ≤ ∑ _ ∈ E, 1 := by
        apply sum_le_sum
        intro b hb
        rcases mem_union.mp hb with h | h
        · rw [← hs.count hl (mem_inter.mp h).1]
          exact card_le_card (inter_subset_inter (Subset.refl _) inter_subset_left)
        · rw [← ht.count hl (mem_inter.mp h).1]
          exact card_le_card (inter_subset_inter (Subset.refl _) inter_subset_right)
      _ ≤ 2 := by
        rw [sum_const,smul_eq_mul,mul_one]
        exact (card_union_le _ _).trans
          (Nat.add_le_add (ht.count hl (G.symm he)).le (hs.count hl he).le)
  apply disjoint_left.mpr
  intro z hz hz'
  have hlt : U ⊂ G.verts := ⟨hu,fun e =>
    hs.omit_center (mem_inter.mp (e (G.src he))).1⟩
  have := hl U hlt ⟨z,mem_inter.mpr ⟨hz,hz'⟩⟩
  omega

end StarPart

theorem Linked.star_neighbor_triangle_free (hl : G.Linked 3) (he : w ∈ G.nb v)
    (hbad : ¬ (G.restrict (G.verts \ insert v (G.nb v))).Linked 1) :
    ∀ x ∈ G.nb w, ∀ y ∈ G.nb w, y ∉ G.nb x := by
  obtain ⟨_,hs,ht⟩ := hl.split_star (G.src he) hbad
  exact hs.leaf_triangle_free ht (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a) hl he

theorem Linked.star_part_at (hl : G.Linked 3) (hv : v ∈ G.verts)
    (hbad : ¬ (G.restrict (G.verts \ insert v (G.nb v))).Linked 1)
    (hz : z ∈ G.verts \ insert v (G.nb v)) :
    ∃ S, G.StarPart v S ∧ z ∈ S := by
  obtain ⟨S,hs,ht⟩ := hl.split_star hv hbad
  by_cases h : z ∈ S
  · exact ⟨S,hs,h⟩
  · exact ⟨_,ht,mem_sdiff.mpr ⟨hz,h⟩⟩

/-- Outside the six-vertex case, a failed star deletion forces a successful
one at any neighbour. -/
theorem Linked.switch_star (hl : G.Linked 3) (hn : 7 ≤ G.verts.card) (he : w ∈ G.nb v)
    (hbad : ¬ (G.restrict (G.verts \ insert v (G.nb v))).Linked 1) :
    (∀ x ∈ G.nb w, ∀ y ∈ G.nb w, y ∉ G.nb x) ∧
    (G.restrict (G.verts \ insert w (G.nb w))).Linked 1 := by
  have htri := hl.star_neighbor_triangle_free he hbad
  refine ⟨htri,?_⟩
  by_contra hbad'
  have hlt : ¬ G.verts ⊆ G.nb v ∪ G.nb w := by
    intro h
    have hle := (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add (G.bound v) (G.bound w)))
    omega
  obtain ⟨z,hz,hnz⟩ := not_subset.mp hlt
  have hnv : z ∉ G.nb v := fun h => hnz (mem_union.mpr (.inl h))
  have hnw : z ∉ G.nb w := fun h => hnz (mem_union.mpr (.inr h))
  obtain ⟨_,hs,ha⟩ := hl.star_part_at (G.src he) hbad (z := z)
    (mem_sdiff.mpr ⟨hz,fun h => hnw ((mem_insert.mp h).resolve_right hnv ▸ G.symm he)⟩)
  obtain ⟨_,ht,hb⟩ := hl.star_part_at (G.sub he) hbad' (z := z)
    (mem_sdiff.mpr ⟨hz,fun h => hnv ((mem_insert.mp h).resolve_right hnw ▸ he)⟩)
  exact disjoint_left.mp (hs.disjoint_of_adj ht hl he
    (fun b hb' h => htri v (G.symm he) b h hb')) ha hb

end Chroma.Frame
end

/- CapArm -/
section
/-! Preserving chains inside a shore of the contracted graph. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H A : Frame V} {S : Finset V}
  {x y z v : V} {l : List V}

theorem direct_arm (hx : x ∈ G.joints) (hy : y ∈ G.joints) (he : y ∈ G.nb x) :
    G.Arm x y [] :=
  ⟨mem_joints.mp hx,mem_joints.mp hy,by simp [G.ne he],by rw [Line]; exact he⟩

theorem Line.copy_inside (p : G.Line y x l) (hh : l.headD y ∈ H.nb x)
    (h : ∀ v ∈ l, H.nb v = G.nb v) : H.Line y x l := by
  induction l generalizing x with
  | nil => rw [Line]; exact hh
  | cons a l ih =>
    rw [Line] at p ⊢
    have ha := h a (List.mem_cons_self ..)
    refine ⟨hh,ha.trans p.2.1,p.2.2.1,ih p.2.2.2 ?_ (fun v hv => h v (List.mem_cons_of_mem _ hv))⟩
    rw [ha]
    exact p.2.2.2.head_mem

theorem Arm.has_mark (p : G.Arm x y l) (hl : 0 < l.length) : 0 < G.holes := by
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp hl
  have h : 3 - (G.nb v).card ≤ G.holes :=
    single_le_sum (f := fun a => 3 - (G.nb a).card) (fun _ _ => Nat.zero_le _) (p.in_verts hv)
  rw [p.degree hv] at h
  omega

namespace Routes
variable (R : G.Routes)

/-- Each outgoing arm is seen at its initial joint in the expanded zone. -/
theorem cutTips_zone (hs : S ⊆ G.joints) :
    G.cutTips (R.zone S) = R.core.cutTips S := by
  ext x
  rw [G.mem_cutTips,R.core.mem_cutTips]
  constructor
  · rintro ⟨hx,a,ha⟩
    obtain ⟨ha,he⟩ := mem_sdiff.mp ha
    have hx' : x ∈ S := by_contra fun e => he (R.zone_inside hs hx e ha)
    exact ⟨hx',_,mem_sdiff.mpr ⟨R.core_mem.mpr ⟨hs hx',a,ha,rfl⟩,
      fun h => he ((R.zone_touch hs hx' ha).mpr h)⟩⟩
  · rintro ⟨hx,y,hy⟩
    obtain ⟨hy,he⟩ := mem_sdiff.mp hy
    obtain ⟨_,a,ha,rfl⟩ := R.core_mem.mp hy
    exact ⟨R.zone_in hx,a,mem_sdiff.mpr ⟨ha,fun h => he ((R.zone_touch hs hx ha).mp h)⟩⟩

theorem zone_outer_count (hR : R.Simple) (hs : S ⊆ G.joints) (hx : x ∈ S) :
    (G.nb x \ R.zone S).card = (R.core.nb x \ S).card := by
  have h : R.core.nb x \ S = (G.nb x \ R.zone S).image (R.dst x) := by
    ext y
    rw [mem_sdiff,mem_image]
    constructor
    · rintro ⟨hy,he⟩
      obtain ⟨_,a,ha,rfl⟩ := R.core_mem.mp hy
      exact ⟨a,mem_sdiff.mpr ⟨ha,mt (R.zone_touch hs hx ha).mp he⟩,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨ha,he⟩ := mem_sdiff.mp ha
      exact ⟨R.core_mem.mpr ⟨hs hx,a,ha,rfl⟩,mt (R.zone_touch hs hx ha).mpr he⟩
  rw [h,card_image_of_injOn ((hR x (hs hx)).mono (coe_subset.mpr sdiff_subset))]

theorem zone_one (hR : R.Simple) (hc : R.core.ThreeCap S z A) :
    ∀ x ∈ R.zone S, (G.nb x \ R.zone S).card ≤ 1 := by
  intro x hx
  by_cases h : x ∈ S
  · rw [R.zone_outer_count hR hc.sub h]
    exact hc.one _ h
  rw [sdiff_eq_empty_iff_subset.mpr (R.zone_inside hc.sub hx h),card_empty]
  decide

/-- Agreement of internal adjacency and degrees preserves each complete arm. -/
theorem copy_arm (hs : S ⊆ G.joints)
    (hi : ∀ ⦃a b⦄, a ∈ R.zone S → b ∈ R.zone S → (b ∈ H.nb a ↔ b ∈ G.nb a))
    (hd : ∀ a ∈ R.zone S, (H.nb a).card = (G.nb a).card)
    (hx : x ∈ S) (hy : y ∈ S) (p : G.Arm x y l) : H.Arm x y l := by
  have hh : l.headD y ∈ R.zone S :=
    (R.zone_touch hs hx p.head_mem).mpr (by rwa [(R.of_arm p).1])
  refine ⟨(hd x (R.zone_in hx)).trans p.1,(hd y (R.zone_in hy)).trans p.2.1,p.2.2.1,
    p.line.copy_inside ((hi (R.zone_in hx) hh).mpr p.head_mem) ?_⟩
  intro v hv
  have hv' := (R.arm_mem_zone_iff hs p hv).mpr ⟨hx,hy⟩
  have hn : v ∉ S := by
    intro h
    have he := p.degree hv
    rw [mem_joints.mp (hs h)] at he
    contradiction
  symm
  apply eq_of_subset_of_card_le _ (hd v hv').le
  exact fun _ e => (hi hv' (R.zone_inside hs hv' hn e)).mpr e

/-- Direct crossing arms leave no degree-two vertices between the zones. -/
theorem zone_compl_direct (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hs : S ⊆ G.joints) (hne : S.Nonempty)
    (hd : ∀ ⦃a b : V⦄ ⦃m : List V⦄, G.Arm a b m → a ∈ S → b ∉ S → m = []) :
    R.zone (G.joints \ S) = G.verts \ R.zone S := by
  ext a
  by_cases ha : a ∈ G.verts
  · rw [mem_sdiff,and_iff_right ha]
    rcases joint_or_arm hl hn (hne.mono hs) ha with hj | ⟨u,w,m,p,hm⟩
    · rw [R.zone_joint sdiff_subset hj,R.zone_joint hs hj,mem_sdiff,and_iff_right hj]
    have he : u ∈ S ↔ w ∈ S := by
      constructor
      · intro hu
        by_contra hw
        rw [hd p hu hw] at hm
        contradiction
      · intro hw
        by_contra hu
        rw [List.reverse_eq_nil_iff.mp (hd p.reverse hw hu)] at hm
        contradiction
    rw [R.arm_mem_zone_iff sdiff_subset p hm,R.arm_mem_zone_iff hs p hm,
      mem_sdiff,mem_sdiff,and_iff_right p.left_joint,and_iff_right p.right_joint,he]
    simp
  · exact iff_of_false (fun e => ha (R.zone_sub sdiff_subset e))
      (fun e => ha (mem_sdiff.mp e).1)

end Routes
end Chroma.Frame
end

/- LongResidue -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x y : V} {l : List V}

theorem Cubic.cross_pair (hc : G.Cubic) (he : y ∈ G.nb x) : G.cross {x,y} = 4 := by
  have two (u v : V) (hv : v ∈ G.nb u) : (G.nb u \ {u,v}).card = 2 := by
    have h : G.nb u \ {u,v} = (G.nb u).erase v := by
      ext w
      rw [mem_sdiff,mem_insert,mem_singleton,mem_erase]
      exact ⟨fun h => ⟨fun e => h.2 (.inr e),h.1⟩,
        fun h => ⟨h.2,fun e => (G.ne h.2).symm (e.resolve_right h.1)⟩⟩
    rw [h,card_erase_of_mem hv,hc u (G.src hv)]
  rw [cross,sum_pair (G.ne he),two x y he,pair_comm x y,two y x (G.symm he)]

namespace Routes
variable (R : G.Routes)

theorem crossing_arm (hR : R.Simple) (p : G.Arm x y l) : R.crossing {x,y} = 4 := by
  have hd : ({x,y} : Finset V) ⊆ G.joints :=
    insert_subset p.left_joint (singleton_subset_iff.mpr p.right_joint)
  rw [← R.core_cross hR hd]
  exact (R.core_cubic hR).cross_pair (R.core_mem_iff_arm.mpr ⟨l,p⟩)

theorem core_residue_arm (hR : R.Simple) (ht : R.Stable 3) (p : G.Arm x y l) :
    (R.core.restrict (G.joints \ {x,y})).Linked 1 := by
  have hd : ({x,y} : Finset V) ⊆ G.joints :=
    insert_subset p.left_joint (singleton_subset_iff.mpr p.right_joint)
  exact R.core_residue_linked hR ht hd (by rw [R.crossing_arm hR p]; decide)

end Routes
end Chroma.Frame
end
