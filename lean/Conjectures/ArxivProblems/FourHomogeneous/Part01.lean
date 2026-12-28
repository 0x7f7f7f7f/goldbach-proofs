import Conjectures.ArxivProblems.FourHomogeneous.Base

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- FrameForm -/
section
namespace Chroma
open Finset

abbrev Table := List (List ℕ)

def typed (s : Table) (i : ℕ) : Finset ℕ := (s[i]?.getD []).toFinset

namespace Frame
variable {V : Type} [DecidableEq V]

structure Models (G : Frame V) (s : Table) (f : ℕ → V) : Prop where
  verts : G.verts = (range s.length).image f
  inj : Set.InjOn f (↑(range s.length) : Set ℕ)
  nb : ∀ i < s.length, G.nb (f i) = (typed s i).image f

def Has (G : Frame V) (s : Table) : Prop := ∃ f : ℕ → V, G.Models s f

end Frame

def LegalOn {A : Type} [DecidableEq A] (s : Table) (c : ℕ → A) : Prop :=
  ∀ i < s.length, c i ∉ (typed s i).image c ∧
    ((typed s i).card = 3 → ((typed s i).image c).card = 2)

def WellFormed (s : Table) : Prop := ∀ i < s.length, typed s i ⊆ range s.length

end Chroma
end

/- FrameCases -/
section
/- Eight obstructions to frame colouring. The list of sizes is suggested by
the historical mathematical argument of August Norman, December 22, 2026.
The adjacency tables here were constructed and checked independently. -/
namespace Chroma

def kFour : Table :=
  [[1,2,3],
  [0,2,3],
  [0,1,3],
  [0,1,2]]

def capSeven : Table :=
  [[2,3,6],
  [2,4,6],
  [0,1,5],
  [0,4,5],
  [1,3,5],
  [2,3,4],
  [0,1]]

def tenA : Table :=
  [[1,2,3],
  [0,4,5],
  [0,6,7],
  [0,4,8],
  [1,3,9],
  [1,6,9],
  [2,5,7],
  [2,6,8],
  [3,7,9],
  [4,5,8]]

def tenB : Table :=
  [[1,2,3],
  [0,4,5],
  [0,6,7],
  [0,4,8],
  [1,3,6],
  [1,8,9],
  [2,4,7],
  [2,6,9],
  [3,5,9],
  [5,7,8]]

def petersenSeven : Table :=
  [[1,6,7],
  [0,2,8],
  [1,3,9],
  [2,4,10],
  [3,5,11],
  [4,6,12],
  [0,5,13],
  [0,9,12],
  [1,10,13],
  [2,7,11],
  [3,8,12],
  [4,9,13],
  [5,7,10],
  [6,8,11]]

def tenC : Table :=
  [[2,3,4],
  [2,3,5],
  [0,1,3],
  [0,1,2],
  [0,6,7],
  [1,6,8],
  [4,5,9],
  [4,8,9],
  [5,7,9],
  [6,7,8]]

def chainSixteen : Table :=
  [[3,4,10],
  [2,3,5],
  [1,3,11],
  [0,1,2],
  [0,6,7],
  [1,6,8],
  [4,5,9],
  [4,8,9],
  [5,7,9],
  [6,7,8],
  [0,12,13],
  [2,12,14],
  [10,11,15],
  [10,14,15],
  [11,13,15],
  [12,13,14]]

def chainTwentyTwo : Table :=
  [[3,4,10],
  [3,5,16],
  [3,11,17],
  [0,1,2],
  [0,6,7],
  [1,6,8],
  [4,5,9],
  [4,8,9],
  [5,7,9],
  [6,7,8],
  [0,12,13],
  [2,12,14],
  [10,11,15],
  [10,14,15],
  [11,13,15],
  [12,13,14],
  [1,18,19],
  [2,18,20],
  [16,17,21],
  [16,20,21],
  [17,19,21],
  [18,19,20]]

def badEight : List Table :=
  [kFour, capSeven, tenA, tenB, petersenSeven,
   tenC, chainSixteen, chainTwentyTwo]

def Frame.Exceptional {V : Type} [DecidableEq V] (G : Frame V) : Prop :=
  ∃ s ∈ badEight, G.Has s

end Chroma
end

/- FrameMin -/
section
namespace Chroma
open Finset

namespace Frame
variable {V : Type} [DecidableEq V]

/-- Copies without the induced-subgraph requirement. -/
structure Copy (G : Frame V) (s : Table) (f : ℕ → V) : Prop where
  verts : (range s.length).image f ⊆ G.verts
  inj : Set.InjOn f (↑(range s.length) : Set ℕ)
  nb : ∀ i < s.length, (typed s i).image f ⊆ G.nb (f i)

def Clear (G : Frame V) : Prop := ∀ s ∈ badEight, ∀ f : ℕ → V, ¬ G.Copy s f

structure Least (G : Frame V) : Prop where
  clear : G.Clear
  bad : ¬ G.Paint
  less : ∀ H : Frame V, H.verts.card < G.verts.card → H.Clear → H.Paint
  more : ∀ H : Frame V, H.verts.card = G.verts.card → G.mass < H.mass → H.Clear → H.Paint

end Frame

end Chroma
end

/- FrameAllow -/
section
/-! Allowed colours at the missing neighbour of a vertex.
The one-edge gluing argument follows August Norman, Hexagon 2612.08707v1,
section 3.1. -/

namespace Chroma.Frame
open Finset

variable {V : Type} {G : Frame V} {c : V → Hue}

/-- A new neighbour of colour t preserves properness at x and, when x
reaches degree three, leaves exactly two colours in its neighbourhood. -/
def Allow (G : Frame V) (c : V → Hue) (x : V) (t : Hue) : Prop :=
  c x ≠ t ∧ ((G.nb x).card = 2 → (insert t ((G.nb x).image c)).card = 2)

theorem Proper.notMem_image {A : Type} [DecidableEq A] {f : V → A}
    (hc : G.Proper f) (x : V) : f x ∉ (G.nb x).image f := by
  intro h
  obtain ⟨y, hy, he⟩ := mem_image.mp h
  exact hc hy he.symm

private theorem two_outside_hue (T : Finset Hue) (hT : T.card ≤ 2) :
    ∃ s t : Hue, s ≠ t ∧ s ∉ T ∧ t ∉ T := by
  have hlarge : 1 < ((univ : Finset Hue) \ T).card := by
    rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, t, hs, ht, hne⟩ := one_lt_card_iff.mp hlarge
  exact ⟨s, t, hne, (mem_sdiff.mp hs).2, (mem_sdiff.mp ht).2⟩

theorem two_allow (hc : G.Valid c) (x : V) :
    ∃ s t : Hue, s ≠ t ∧ G.Allow c x s ∧ G.Allow c x t := by
  by_cases hd : (G.nb x).card = 2
  · let T := (G.nb x).image c
    have hproper : c x ∉ T := hc.1.notMem_image x
    have hle : T.card ≤ 2 := card_image_le.trans hd.le
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (G.nb x).card by omega)
    have hpos : 0 < T.card := card_pos.mpr ⟨c y, mem_image_of_mem c hy⟩
    by_cases hone : T.card = 1
    · have hsize : (insert (c x) T).card ≤ 2 := by
        rw [card_insert_of_notMem hproper, hone]
      obtain ⟨s, t, hne, hs, ht⟩ := two_outside_hue _ hsize
      have ok : ∀ u ∉ insert (c x) T, G.Allow c x u := by
        intro u hu
        refine ⟨fun e => hu (mem_insert.mpr (.inl e.symm)), fun _ => ?_⟩
        have hn : u ∉ T := fun hm => hu (mem_insert.mpr (.inr hm))
        change (insert u T).card = 2
        rw [card_insert_of_notMem hn, hone]
      exact ⟨s, t, hne, ok s hs, ok t ht⟩
    · have htwo : T.card = 2 := by omega
      obtain ⟨s, t, hs, ht, hne⟩ := one_lt_card_iff.mp (show 1 < T.card by omega)
      have ok : ∀ u ∈ T, G.Allow c x u := by
        intro u hu
        refine ⟨fun e => hproper (e.symm ▸ hu), fun _ => ?_⟩
        change (insert u T).card = 2
        rw [insert_eq_of_mem hu, htwo]
      exact ⟨s, t, hne, ok s hs, ok t ht⟩
  · obtain ⟨s, t, hne, hs, ht⟩ := two_outside_hue {c x} (by simp)
    exact ⟨s, t, hne, ⟨fun e => hs (mem_singleton.mpr e.symm), fun h => (hd h).elim⟩,
      ⟨fun e => ht (mem_singleton.mpr e.symm), fun h => (hd h).elim⟩⟩

theorem exists_allow (hc : G.Valid c) (x : V) : ∃ t, G.Allow c x t := by
  obtain ⟨s, _, _, hs, _⟩ := two_allow hc x
  exact ⟨s, hs⟩

theorem move_two_hue {a b x y : Hue} (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ e : Equiv.Perm Hue, e a = x ∧ e b = y := by
  let u := Equiv.swap a x
  have huv : u a = x := Equiv.swap_apply_left _ _
  have hbx : x ≠ u b := huv ▸ (u.injective.ne hab)
  refine ⟨u.trans (Equiv.swap (u b) y), ?_, ?_⟩
  · change Equiv.swap (u b) y (u a) = x
    rw [huv, Equiv.swap_apply_of_ne_of_ne hbx hxy]
  · exact Equiv.swap_apply_left _ _

theorem Valid.permute (hc : G.Valid c) (e : Equiv.Perm Hue) :
    G.Valid (e ∘ c) := by
  refine ⟨fun _ _ h => e.injective.ne (hc.1 h), ?_⟩
  intro x hx hn
  rw [← image_image, card_image_of_injective _ e.injective, hc.2 x hx hn]

theorem Allow.permute {x : V} {t : Hue} (h : G.Allow c x t) (e : Equiv.Perm Hue) :
    G.Allow (e ∘ c) x (e t) := by
  refine ⟨e.injective.ne h.1, fun hn => ?_⟩
  rw [← image_image, ← image_insert, card_image_of_injective _ e.injective, h.2 hn]

end Chroma.Frame
end

/- FrameBasic -/
section
namespace Chroma
open Finset

namespace Frame
variable {V : Type} [DecidableEq V] {G H : Frame V} {s : Table} {f : ℕ → V}

theorem Models.copy (hf : G.Models s f) : G.Copy s f :=
  ⟨hf.verts.ge,hf.inj,fun i hi => (hf.nb i hi).ge⟩

theorem Has.verts_card (h : G.Has s) : G.verts.card = s.length := by
  obtain ⟨f,hf⟩ := h
  rw [hf.verts,card_image_of_injOn hf.inj,card_range]

theorem Copy.card (hf : G.Copy s f) {i : ℕ} (hi : i < s.length) (hs : WellFormed s) :
    ((typed s i).image f).card = (typed s i).card :=
  card_image_of_injOn (hf.inj.mono (show ↑(typed s i) ⊆ (↑(range s.length) : Set ℕ) from hs i hi))

theorem Copy.legal {A : Type} [DecidableEq A] {c : V → A}
    (hf : G.Copy s f) (hs : WellFormed s) (hc : G.Valid c) :
    LegalOn s (c ∘ f) := by
  intro i hi
  have he := hf.nb i hi
  rw [← image_image]
  constructor
  · intro h
    obtain ⟨y,hy,hc'⟩ := mem_image.mp h
    exact hc.1 (he hy) hc'.symm
  · intro hw
    have h3 : (G.nb (f i)).card = 3 :=
      le_antisymm (G.bound _) (by rw [← hw, ← hf.card hi hs]; exact card_le_card he)
    have hnb := eq_of_subset_of_card_le he (by rw [hf.card hi hs,hw,h3])
    rw [hnb]
    exact hc.2 (f i) (hf.verts (mem_image_of_mem f (mem_range.mpr hi))) h3

theorem Models.valid {A : Type} [DecidableEq A] {c : V → A}
    (hf : G.Models s f) (hs : WellFormed s) (hc : LegalOn s (c ∘ f)) :
    G.Valid c := by
  have hv : ∀ x ∈ G.verts, ∃ i < s.length, f i = x := by
    intro x hx
    rw [hf.verts] at hx
    obtain ⟨i,hi,ef⟩ := mem_image.mp hx
    exact ⟨i,mem_range.mp hi,ef⟩
  refine ⟨?_,?_⟩
  · intro x y ha eq
    obtain ⟨i,hi,rfl⟩ := hv x (G.src ha)
    have hn := (hc i hi).1
    rw [← image_image,← hf.nb i hi] at hn
    exact hn (mem_image.mpr ⟨y,ha,eq.symm⟩)
  · intro x hx he
    obtain ⟨i,hi,rfl⟩ := hv x hx
    rw [hf.nb i hi,hf.copy.card hi hs] at he
    rw [hf.nb i hi,image_image]
    exact (hc i hi).2 he

theorem Models.paint (hf : G.Models s f) (hs : WellFormed s) {c : ℕ → Hue}
    (hc : LegalOn s c) : G.Paint := by
  classical
  let g := Function.invFunOn f (↑(range s.length) : Set ℕ)
  have hg : ∀ i ∈ range s.length, g (f i) = i :=
    fun _ hi => hf.inj.leftInvOn_invFunOn hi
  refine ⟨c ∘ g,hf.valid hs ?_⟩
  intro i hi
  have he : (typed s i).image ((c ∘ g) ∘ f) = (typed s i).image c := by
    apply image_congr
    intro j hj
    simp only [Function.comp_apply,hg _ (hs i hi hj)]
  rw [he,Function.comp_apply,Function.comp_apply,hg _ (mem_range.mpr hi)]
  exact hc i hi

theorem Clear.mono (hc : G.Clear) (hv : H.verts ⊆ G.verts)
    (he : ∀ x, H.nb x ⊆ G.nb x) : H.Clear := by
  intro s hs f hf
  exact hc s hs f ⟨hf.verts.trans hv,hf.inj,fun i hi => (hf.nb i hi).trans (he _)⟩

theorem Clear.restrict (hc : G.Clear) (S : Finset V) : (G.restrict S).Clear :=
  hc.mono inter_subset_left (G.restrict_sub S)

theorem Least.smaller (h : G.Least) {S : Finset V} (hs : S ⊂ G.verts) :
    (G.restrict S).Paint :=
  h.less _ (by rw [G.restrict_verts hs.1]; exact card_lt_card hs) (h.clear.restrict S)

theorem Least.not_exceptional (h : G.Least) : ¬ G.Exceptional := by
  rintro ⟨s,hs,f,hf⟩
  exact h.clear s hs f hf.copy

theorem Least.exists_of_bad (hc : G.Clear) (hb : ¬ G.Paint) :
    ∃ H : Frame V, H.Least := by
  classical
  let P (k : ℕ) := ∃ H : Frame V, H.Clear ∧ ¬ H.Paint ∧ H.verts.card = k
  have hP : ∃ k, P k := ⟨_,G,hc,hb,rfl⟩
  let n := Nat.find hP
  let Q (m : ℕ) := ∃ H : Frame V, H.Clear ∧ ¬ H.Paint ∧ H.verts.card = n ∧ H.holes = m
  have hQ : ∃ m, Q m := by
    obtain ⟨H,h1,h2,h3⟩ := Nat.find_spec hP
    exact ⟨_,H,h1,h2,h3,rfl⟩
  obtain ⟨H,h1,h2,h3,h4⟩ := Nat.find_spec hQ
  refine ⟨H,h1,h2,?_,?_⟩
  · intro F hlt hcl
    by_contra hbad
    rw [h3] at hlt
    exact (Nat.find_min hP hlt) ⟨F,hcl,hbad,rfl⟩
  · intro F he hlt hcl
    by_contra hbad
    have hm : F.holes < Nat.find hQ := by
      have h5 := F.mass_holes
      have h6 := H.mass_holes
      omega
    exact (Nat.find_min hQ hm) ⟨F,hcl,hbad,he.trans h3,rfl⟩

end Frame
end Chroma
end

/- FrameBridge -/
section
/-! Gluing along a matching with compatible endpoint colours and,
in particular, along a cut of size at most one. -/

namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V}

theorem cross_unique_of_le_one {S : Finset V} (hk : G.cross S ≤ 1)
    {x y u v : V} (hx : x ∈ S) (hy : y ∈ G.nb x) (hy' : y ∉ S)
    (hu : u ∈ S) (hv : v ∈ G.nb u) (hv' : v ∉ S) : x = u ∧ y = v := by
  let E : Finset (Σ _ : V, V) := S.sigma fun w => G.nb w \ S
  have he : E.card ≤ 1 := by
    rw [show E = S.sigma (fun w => G.nb w \ S) from rfl, card_sigma]
    exact hk
  have hl : (⟨x, y⟩ : Σ _ : V, V) ∈ E :=
    mem_sigma.mpr ⟨hx, mem_sdiff.mpr ⟨hy, hy'⟩⟩
  have hr : (⟨u, v⟩ : Σ _ : V, V) ∈ E :=
    mem_sigma.mpr ⟨hu, mem_sdiff.mpr ⟨hv, hv'⟩⟩
  have h := card_le_one.mp he _ hl _ hr
  exact ⟨congrArg Sigma.fst h, congrArg (fun p : Σ _ : V, V => p.2) h⟩

/-- Validity on one side of a cut when every crossing has a permitted
colour and the cut has at most one edge at each vertex on this side. -/
theorem valid_on_side {S : Finset V} {a c : V → Hue} (hs : S ⊆ G.verts)
    (ha : (G.restrict S).Valid a) (hc : ∀ x ∈ S, c x = a x)
    (hcross : ∀ x ∈ S, ∀ y ∈ G.nb x, y ∉ S →
      (G.restrict S).Allow a x (c y) ∧ ∀ z ∈ G.nb x, z ∉ S → z = y) :
    (∀ x ∈ S, ∀ y ∈ G.nb x, c x ≠ c y) ∧
      (∀ x ∈ S, (G.nb x).card = 3 → ((G.nb x).image c).card = 2) := by
  constructor
  · intro x hx y hy
    rw [hc x hx]
    by_cases h : y ∈ S
    · rw [hc y h]
      exact ha.1 (G.restrict_mem.mpr ⟨hx, hy, h⟩)
    · exact (hcross x hx y hy h).1.1
  · intro x hx hdeg
    have himg : ((G.restrict S).nb x).image c = ((G.restrict S).nb x).image a :=
      image_congr fun z hz => hc z (G.restrict_mem.mp hz).2.2
    by_cases hsub : G.nb x ⊆ S
    · have he : (G.restrict S).nb x = G.nb x := by
        rw [G.restrict_nb hx, inter_eq_left.mpr hsub]
      rw [← he, himg]
      exact ha.2 x (mem_inter.mpr ⟨hs hx, hx⟩) (he.symm ▸ hdeg)
    obtain ⟨y, hy, hy'⟩ := not_subset.mp hsub
    obtain ⟨hp, hu⟩ := hcross x hx y hy hy'
    have he : G.nb x = insert y ((G.restrict S).nb x) := by
      apply Subset.antisymm
      · intro z hz
        by_cases hz' : z ∈ S
        · exact mem_insert.mpr (.inr (G.restrict_mem.mpr ⟨hx, hz, hz'⟩))
        · exact mem_insert.mpr (.inl (hu z hz hz'))
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hy
        · exact G.restrict_sub S x hz
    have hn : y ∉ (G.restrict S).nb x := fun h => hy' (G.restrict_mem.mp h).2.2
    rw [he, card_insert_of_notMem hn] at hdeg
    rw [he, image_insert, himg]
    exact hp.2 (by omega)

/-- A matching cut may be reassembled if both sides permit the given
colour across every cut edge. -/
theorem paint_cut_matching {S : Finset V} {a b : V → Hue} (hs : S ⊆ G.verts)
    (ha : (G.restrict S).Valid a) (hb : (G.restrict (G.verts \ S)).Valid b)
    (hcross : ∀ x ∈ S, ∀ y ∈ G.nb x, y ∉ S →
      (G.restrict S).Allow a x (b y) ∧ (G.restrict (G.verts \ S)).Allow b y (a x) ∧
      (∀ z ∈ G.nb x, z ∉ S → z = y) ∧ (∀ z ∈ G.nb y, z ∈ S → z = x)) :
    G.Paint := by
  let T := G.verts \ S
  let c := fun x => if x ∈ S then a x else b x
  have hc : ∀ x ∈ S, c x = a x := fun x hx => ite_eq_left hx
  have hc' : ∀ x ∈ T, c x = b x := fun x hx => ite_eq_right (mem_sdiff.mp hx).2
  have ht : T ⊆ G.verts := sdiff_subset
  have cover : ∀ x ∈ G.verts, x ∈ S ∨ x ∈ T := by
    intro x hx
    by_cases h : x ∈ S
    · exact Or.inl h
    · exact Or.inr (mem_sdiff.mpr ⟨hx, h⟩)
  have hl := valid_on_side hs ha hc (by
    intro x hx y hy hy'
    have h := hcross x hx y hy hy'
    rw [hc' y ((cover y (G.sub hy)).resolve_left hy')]
    exact ⟨h.1, h.2.2.1⟩)
  have hr := valid_on_side ht hb hc' (by
    intro y hy x hx hx'
    have hxS := (cover x (G.sub hx)).resolve_right hx'
    have h := hcross x hxS y (G.symm hx) (mem_sdiff.mp hy).2
    rw [hc x hxS]
    exact ⟨h.2.1, fun z hz hz' =>
      h.2.2.2 z hz ((cover z (G.sub hz)).resolve_right hz')⟩)
  refine ⟨c, ?_, ?_⟩
  · intro x y hxy
    rcases cover x (G.src hxy) with hx | hx
    · exact hl.1 x hx y hxy
    · exact hr.1 x hx y hxy
  · intro x hx
    rcases cover x hx with h | h
    · exact hl.2 x h
    · exact hr.2 x h

/-- Once both sides have colourings, a cut of size at most one always
admits a compatible permutation of the second palette. -/
theorem paint_cut_one (S : Finset V) (hs : S ⊆ G.verts) (hk : G.cross S ≤ 1)
    (ha : (G.restrict S).Paint) (hb : (G.restrict (G.verts \ S)).Paint) : G.Paint := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  by_cases he : ∃ x ∈ S, ∃ y ∈ G.nb x, y ∉ S
  · obtain ⟨x, hx, y, hy, hy'⟩ := he
    obtain ⟨s, hs'⟩ := exists_allow ha x
    obtain ⟨t, ht'⟩ := exists_allow hb y
    obtain ⟨e, he₁, he₂⟩ := move_two_hue ht'.1 hs'.1.symm
    apply paint_cut_matching hs ha (hb.permute e)
    intro u hu v hv hv'
    obtain ⟨rfl, rfl⟩ := cross_unique_of_le_one hk hx hy hy' hu hv hv'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rwa [Function.comp_apply, he₁]
    · rw [← he₂]
      exact ht'.permute e
    · intro z hz hz'
      exact (cross_unique_of_le_one hk hx hz hz' hx hy hy').2
    · intro z hz hz'
      exact (cross_unique_of_le_one hk hz' (G.symm hz) hy' hx hy hy').1
  · apply paint_cut_matching hs ha hb
    intro x hx y hy hy'
    exact (he ⟨x, hx, y, hy, hy'⟩).elim

end Chroma.Frame
end

/- FramePorts -/
section
namespace Chroma.Frame
open Finset
variable {V : Type}

def PureEq (G : Frame V) (x y : V) : Prop :=
  ∀ c : V → Hue, G.Valid c → c x = c y

def PureBan (G : Frame V) (x y : V) : Prop :=
  ∀ c : V → Hue, G.Valid c → c x ≠ c y ∧ ¬ G.Allow c x (c y) ∧ ¬ G.Allow c y (c x)

def PureApart (G : Frame V) (x y : V) : Prop :=
  ∀ c : V → Hue, G.Valid c → ∀ a : Hue, G.Allow c x a → ¬ G.Allow c y a

def PairWorks (A B : Frame V) (x y z w : V) : Prop :=
  ∃ c d : V → Hue, A.Valid c ∧ B.Valid d ∧
    A.Allow c x (d z) ∧ A.Allow c y (d w) ∧ B.Allow d z (c x) ∧ B.Allow d w (c y)

end Chroma.Frame
end

/- FrameSeam -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V]

structure Seam (G : Frame V) (S : Finset V) (x y z w : V) : Prop where
  sub : S ⊆ G.verts
  xS : x ∈ S
  yS : y ∈ S
  zT : z ∈ G.verts \ S
  wT : w ∈ G.verts \ S
  xy : x ≠ y
  zw : z ≠ w
  xz : z ∈ G.nb x
  yw : w ∈ G.nb y
  only : ∀ a ∈ S, ∀ b ∈ G.nb a, b ∉ S → (a = x ∧ b = z) ∨ (a = y ∧ b = w)

def Deep (G : Frame V) : Prop :=
  ∀ S ⊆ G.verts, 2 ≤ S.card → 2 ≤ (G.verts \ S).card → 3 ≤ G.cross S

end Chroma.Frame
end

/- FrameEdge -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {A B : Frame V} {x y : V}

structure Adds (A B : Frame V) (x y : V) : Prop where
  verts : B.verts = A.verts
  hx : x ∈ A.verts
  hy : y ∈ A.verts
  ne : x ≠ y
  fresh : y ∉ A.nb x
  nb : ∀ u v, v ∈ B.nb u ↔ v ∈ A.nb u ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)

omit [DecidableEq V] in
theorem Adds.symm (h : Adds A B x y) : Adds A B y x := by
  refine ⟨h.verts,h.hy,h.hx,h.ne.symm,fun e => h.fresh (A.symm e),?_⟩
  intro u v
  rw [h.nb,or_comm (b := u = y ∧ v = x)]

omit [DecidableEq V] in
theorem Adds.sub (h : Adds A B x y) (u : V) : A.nb u ⊆ B.nb u :=
  fun v hv => (h.nb u v).mpr (.inl hv)

omit [DecidableEq V] in
theorem Adds.edge (h : Adds A B x y) : y ∈ B.nb x :=
  (h.nb x y).mpr (.inr (.inl ⟨rfl,rfl⟩))

theorem Adds.at_left (h : Adds A B x y) : B.nb x = insert y (A.nb x) := by
  ext v
  simp [h.nb,h.ne,or_comm]

theorem Adds.remove (h : Adds A B x y) : A.nb x = (B.nb x).erase y := by
  rw [h.at_left,erase_insert h.fresh]

omit [DecidableEq V] in
theorem Adds.other (h : Adds A B x y) {u : V} (hx : u ≠ x) (hy : u ≠ y) :
    B.nb u = A.nb u := by
  ext v
  simp [h.nb,hx,hy]

theorem Adds.up (h : Adds A B x y) : A.mass < B.mass := by
  unfold mass
  rw [h.verts]
  apply sum_lt_sum (fun u _ => card_le_card (h.sub u))
  exact ⟨x,h.hx,by rw [h.at_left,card_insert_of_notMem h.fresh]; exact Nat.lt_succ_self _⟩

omit [DecidableEq V] in
theorem Adds.restriction (h : Adds A B x y) {C : Type} [DecidableEq C] {c : V → C}
    (hc : B.Valid c) : A.Valid c := by
  refine ⟨fun _ _ e => hc.1 (h.sub _ e),fun u hu he => ?_⟩
  have e : A.nb u = B.nb u :=
    eq_of_subset_of_card_le (h.sub u) (by rw [he]; exact B.bound u)
  rw [e] at he ⊢
  exact hc.2 u (h.verts.symm ▸ hu) he

theorem Adds.permit (h : Adds A B x y) {c : V → Hue} (hc : B.Valid c) :
    A.Allow c x (c y) := by
  refine ⟨hc.1 h.edge, fun he => ?_⟩
  have hb : (B.nb x).card = 3 := by rw [h.at_left,card_insert_of_notMem h.fresh,he]
  rw [← image_insert,← h.at_left]
  exact hc.2 _ (h.verts.symm ▸ h.hx) hb

theorem Adds.exists_of_free (hx : x ∈ A.verts) (hy : y ∈ A.verts)
    (hne : x ≠ y) (hn : y ∉ A.nb x)
    (dx : (A.nb x).card ≤ 2) (dy : (A.nb y).card ≤ 2) : ∃ B, Adds A B x y := by
  let N := fun u => if u = x then insert y (A.nb x) else
    if u = y then insert x (A.nb y) else A.nb u
  have mem (u v : V) : v ∈ N u ↔ v ∈ A.nb u ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
    by_cases e : u = x
    · subst u
      simp [N,hne,or_comm]
    by_cases g : u = y
    · subst u
      simp [N,e,or_comm]
    simp [N,e,g]
  have sub : ∀ {u v}, v ∈ N u → v ∈ A.verts := by
    intro u v hv
    rcases (mem u v).mp hv with h|⟨_,rfl⟩|⟨_,rfl⟩
    · exact A.sub h
    · exact hy
    · exact hx
  have sym : ∀ {u v}, v ∈ N u → u ∈ N v := by
    intro u v hv
    rw [mem] at hv ⊢
    rcases hv with h|⟨h,k⟩|⟨h,k⟩
    · exact .inl (A.symm h)
    · exact .inr (.inr ⟨k,h⟩)
    · exact .inr (.inl ⟨k,h⟩)
  have ir (u : V) : u ∉ N u := by
    rw [mem]
    rintro (h|⟨h,k⟩|⟨h,k⟩)
    · exact A.loop _ h
    · exact hne (h.symm.trans k)
    · exact hne (k.symm.trans h)
  have cap (u : V) : (N u).card ≤ 3 := by
    unfold N
    split
    · exact (card_insert_le _ _).trans (Nat.succ_le_succ dx)
    split
    · exact (card_insert_le _ _).trans (Nat.succ_le_succ dy)
    · exact A.bound u
  exact ⟨⟨A.verts,N,sub,sym,ir,cap⟩,rfl,hx,hy,hne,hn,mem⟩

end Chroma.Frame
end

/- SeamProof -/
section
/-! Cuts of size two in a subcubic frame with no smaller disconnecting cut. -/

namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {x y z w : V}

theorem Least.linked (h : G.Least) : G.Linked 2 := by
  intro S hs hn
  by_contra hk
  obtain ⟨x, hx⟩ := hn
  have ht : G.verts \ S ⊂ G.verts :=
    ⟨sdiff_subset, fun hsub => (mem_sdiff.mp (hsub (hs.1 hx))).2 hx⟩
  exact h.bad (paint_cut_one S hs.1 (by omega) (h.smaller hs) (h.smaller ht))

theorem Linked.two_edges (h : G.Linked 2) (hs : S ⊂ G.verts) (hn : S.Nonempty) :
    ∃ x ∈ S, ∃ z ∈ G.nb x, z ∉ S ∧
      ∃ y ∈ S, ∃ w ∈ G.nb y, w ∉ S ∧ (x ≠ y ∨ z ≠ w) := by
  let E : Finset (Σ _ : V, V) := S.sigma fun u => G.nb u \ S
  have he : 1 < E.card := by
    rw [show E = S.sigma (fun u => G.nb u \ S) from rfl, card_sigma]
    exact h S hs hn
  obtain ⟨⟨x, z⟩, ⟨y, w⟩, hx, hy, hne⟩ := one_lt_card_iff.mp he
  obtain ⟨hxS, hz⟩ := mem_sigma.mp hx
  obtain ⟨hyS, hw⟩ := mem_sigma.mp hy
  exact ⟨x, hxS, z, (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2,
    y, hyS, w, (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2,
    or_iff_not_imp_left.mpr fun hxy hzw =>
      hne (by rw [not_ne_iff.mp hxy, hzw])⟩

/-- If two exit edges at x are the only exits from S, removing x from S
would leave a nonempty proper set with at most one exit. -/
private theorem no_single_exit_vertex (h : G.Linked 2) (hs : S ⊆ G.verts)
    (hl : 2 ≤ S.card) (hx : x ∈ S) (hz : z ∈ G.nb x) (hz' : z ∉ S)
    (hw : w ∈ G.nb x) (hw' : w ∉ S) (hzw : z ≠ w)
    (honly : ∀ a ∈ S, ∀ b ∈ G.nb a, b ∉ S → a = x) : False := by
  have hsub : S.erase x ⊂ G.verts :=
    ⟨(erase_subset _ _).trans hs, fun he => notMem_erase _ _ (he (hs hx))⟩
  have hn : (S.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
  have only : ∀ a ∈ S.erase x, ∀ b ∈ G.nb a, b ∉ S.erase x → b = x := by
    intro a ha b hb hnot
    by_contra hne
    exact (mem_erase.mp ha).1 (honly a (mem_erase.mp ha).2 b hb
      (fun hbS => hnot (mem_erase.mpr ⟨hne, hbS⟩)))
  obtain ⟨a, ha, b, hb, hb', c, hc, d, hd, hd', hne⟩ := h.two_edges hsub hn
  have hbx := only a ha b hb hb'
  subst b
  have hdx := only c hc d hd hd'
  subst d
  have hsmall : (G.nb x \ {z, w}).card ≤ 1 := by
    have hpair : ({z, w} : Finset V) ⊆ G.nb x := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact hz
      · rwa [mem_singleton.mp ht]
    rw [card_sdiff_of_subset hpair, card_pair hzw]
    have := G.bound x
    omega
  have hrem : ∀ u ∈ S.erase x, x ∈ G.nb u → u ∈ G.nb x \ {z, w} := by
    intro u hu hu'
    refine mem_sdiff.mpr ⟨G.symm hu', ?_⟩
    intro hmem
    have huS := (mem_erase.mp hu).2
    rcases mem_insert.mp hmem with h | h
    · exact hz' (h ▸ huS)
    · exact hw' (mem_singleton.mp h ▸ huS)
  exact (hne.resolve_right (not_not.mpr rfl))
    (card_le_one.mp hsmall _ (hrem a ha hb) _ (hrem c hc hd))

private theorem reverse_exit {a b : V} (ha : a ∈ G.verts \ S)
    (hb : b ∈ G.nb a) (hb' : b ∉ G.verts \ S) :
    b ∈ S ∧ a ∈ G.nb b ∧ a ∉ S := by
  refine ⟨?_, G.symm hb, (mem_sdiff.mp ha).2⟩
  by_contra hs
  exact hb' (mem_sdiff.mpr ⟨G.sub hb, hs⟩)

theorem Linked.get_seam (h : G.Linked 2) (hs : S ⊆ G.verts)
    (hl : 2 ≤ S.card) (hr : 2 ≤ (G.verts \ S).card) (hc : G.cross S ≤ 2) :
    ∃ x y z w, G.Seam S x y z w := by
  have hss : S ⊂ G.verts := by
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (G.verts \ S).card by omega)
    exact ⟨hs, fun hsub => (mem_sdiff.mp hz).2 (hsub (mem_sdiff.mp hz).1)⟩
  obtain ⟨x, hx, z, hz, hz', y, hy, w, hw, hw', hne⟩ :=
    h.two_edges hss (card_pos.mp (by omega))
  have hzT : z ∈ G.verts \ S := mem_sdiff.mpr ⟨G.sub hz, hz'⟩
  have hwT : w ∈ G.verts \ S := mem_sdiff.mpr ⟨G.sub hw, hw'⟩
  have only : ∀ a ∈ S, ∀ b ∈ G.nb a, b ∉ S →
      (a = x ∧ b = z) ∨ (a = y ∧ b = w) := by
    let E : Finset (Σ _ : V, V) := S.sigma fun u => G.nb u \ S
    have he : E.card ≤ 2 := by
      rw [show E = S.sigma (fun u => G.nb u \ S) from rfl, card_sigma]
      exact hc
    have hn : (⟨x, z⟩ : Σ _ : V, V) ≠ ⟨y, w⟩ := by
      intro heq
      exact hne.elim (fun n => n (congrArg Sigma.fst heq))
        (fun n => n (congrArg (fun p : Σ _ : V, V => p.2) heq))
    have hpair : ({⟨x, z⟩, ⟨y, w⟩} : Finset (Σ _ : V, V)) ⊆ E := by
      intro t ht
      rcases mem_insert.mp ht with h | h
      · rw [h]
        exact mem_sigma.mpr ⟨hx, mem_sdiff.mpr ⟨hz, hz'⟩⟩
      · rw [mem_singleton.mp h]
        exact mem_sigma.mpr ⟨hy, mem_sdiff.mpr ⟨hw, hw'⟩⟩
    have het := eq_of_subset_of_card_le hpair (by rw [card_pair hn]; exact he)
    intro a ha b hb hb'
    have hm : (⟨a, b⟩ : Σ _ : V, V) ∈ E :=
      mem_sigma.mpr ⟨ha, mem_sdiff.mpr ⟨hb, hb'⟩⟩
    rw [← het, mem_insert, mem_singleton] at hm
    exact hm.imp
      (fun e => ⟨congrArg Sigma.fst e, congrArg (fun p : Σ _ : V, V => p.2) e⟩)
      (fun e => ⟨congrArg Sigma.fst e, congrArg (fun p : Σ _ : V, V => p.2) e⟩)
  have hxy : x ≠ y := by
    rintro rfl
    apply no_single_exit_vertex h hs hl hx hz hz' hw hw' (hne.resolve_left (not_not.mpr rfl))
    intro a ha b hb hb'
    exact (only a ha b hb hb').elim And.left And.left
  have hzw : z ≠ w := by
    rintro rfl
    apply no_single_exit_vertex h sdiff_subset hr hzT (G.symm hz)
      (fun ht => (mem_sdiff.mp ht).2 hx) (G.symm hw) (fun ht => (mem_sdiff.mp ht).2 hy) hxy
    intro a ha b hb hb'
    obtain ⟨hbS, ha', haS⟩ := reverse_exit ha hb hb'
    exact (only b hbS a ha' haS).elim And.right And.right
  exact ⟨x, y, z, w, hs, hx, hy, hzT, hwT, hxy, hzw, hz, hw, only⟩

theorem Seam.swap (h : G.Seam S x y z w) : G.Seam (G.verts \ S) z w x y := by
  refine ⟨sdiff_subset, h.zT, h.wT, ?_, ?_, h.zw, h.xy, G.symm h.xz, G.symm h.yw, ?_⟩
  · exact mem_sdiff.mpr ⟨h.sub h.xS, fun ht => (mem_sdiff.mp ht).2 h.xS⟩
  · exact mem_sdiff.mpr ⟨h.sub h.yS, fun ht => (mem_sdiff.mp ht).2 h.yS⟩
  · intro a ha b hb hb'
    obtain ⟨hbS, ha', haS⟩ := reverse_exit ha hb hb'
    exact (h.only b hbS a ha' haS).imp And.symm And.symm

theorem Seam.out_x (h : G.Seam S x y z w) {v : V} (hv : v ∈ G.nb x)
    (hv' : v ∉ S) : v = z :=
  ((h.only x h.xS v hv hv').resolve_right (fun he => h.xy he.1)).2

theorem Seam.out_y (h : G.Seam S x y z w) {v : V} (hv : v ∈ G.nb y)
    (hv' : v ∉ S) : v = w :=
  ((h.only y h.yS v hv hv').resolve_left (fun he => h.xy he.1.symm)).2

theorem Seam.paint (h : G.Seam S x y z w)
    (hp : PairWorks (G.restrict S) (G.restrict (G.verts \ S)) x y z w) : G.Paint := by
  obtain ⟨c, d, hc, hd, hx, hy, hz, hw⟩ := hp
  apply paint_cut_matching h.sub hc hd
  intro a ha b hb hb'
  rcases h.only a ha b hb hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hx, hz, fun _ h₁ h₂ => h.out_x h₁ h₂,
      fun _ h₁ h₂ => h.swap.out_x h₁ (fun ht => (mem_sdiff.mp ht).2 h₂)⟩
  · exact ⟨hy, hw, fun _ h₁ h₂ => h.out_y h₁ h₂,
      fun _ h₁ h₂ => h.swap.out_y h₁ (fun ht => (mem_sdiff.mp ht).2 h₂)⟩

end Chroma.Frame
end

/- FrameCone -/
section
namespace Chroma.Frame
open Finset

/-- Cap a two-edge boundary by one fresh vertex. -/
structure Cone {V : Type} [DecidableEq V] (A B : Frame V) (x y z : V) : Prop where
  verts : B.verts = insert z A.verts
  hx : x ∈ A.verts
  hy : y ∈ A.verts
  ne : x ≠ y
  fresh : z ∉ A.verts
  nb : ∀ u v, v ∈ B.nb u ↔ v ∈ A.nb u ∨
    (u = z ∧ (v = x ∨ v = y)) ∨ (v = z ∧ (u = x ∨ u = y))

end Chroma.Frame
end

/- SeamClose -/
section
/-! Closing one side of a cut of size two. Every cut in the closed
frame can be compared with a cut of the original frame. -/

namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {A B G : Frame V} {S : Finset V}
  {x y z w : V}

theorem cross_compl (G : Frame V) (_hs : S ⊆ G.verts) :
    G.cross (G.verts \ S) = G.cross S := by
  let E := fun T : Finset V => T.sigma fun u => G.nb u \ T
  have he (T : Finset V) : G.cross T = (E T).card := by
    unfold E
    rw [card_sigma]
    rfl
  rw [he, he]
  refine card_bij (fun p _ => (⟨p.2, p.1⟩ : Σ _ : V, V)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := mem_sigma.mp h
    obtain ⟨hb, hb'⟩ := mem_sdiff.mp hb
    have hbS : b ∈ S := by
      by_contra hnot
      exact hb' (mem_sdiff.mpr ⟨G.sub hb, hnot⟩)
    exact mem_sigma.mpr ⟨hbS, mem_sdiff.mpr ⟨G.symm hb, (mem_sdiff.mp ha).2⟩⟩
  · rintro ⟨a, b⟩ _ ⟨u, v⟩ _ h
    exact congrArg (fun p : Σ _ : V, V => (⟨p.2, p.1⟩ : Σ _ : V, V)) h
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := mem_sigma.mp h
    obtain ⟨hb, hb'⟩ := mem_sdiff.mp hb
    refine ⟨⟨b, a⟩, ?_, rfl⟩
    exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨G.sub hb, hb'⟩, mem_sdiff.mpr
      ⟨G.symm hb, fun ht => (mem_sdiff.mp ht).2 ha⟩⟩

theorem Cone.exists_of_free (hx : x ∈ A.verts) (hy : y ∈ A.verts)
    (hne : x ≠ y) (hz : z ∉ A.verts)
    (dx : (A.nb x).card ≤ 2) (dy : (A.nb y).card ≤ 2) :
    ∃ B, Cone A B x y z := by
  let N := fun u => if u = z then ({x, y} : Finset V) else
    if u = x ∨ u = y then insert z (A.nb u) else A.nb u
  have hzx : z ≠ x := fun e => hz (e.symm ▸ hx)
  have hzy : z ≠ y := fun e => hz (e.symm ▸ hy)
  have mem (u v : V) : v ∈ N u ↔ v ∈ A.nb u ∨
      (u = z ∧ (v = x ∨ v = y)) ∨ (v = z ∧ (u = x ∨ u = y)) := by
    by_cases hu : u = z
    · subst u
      simp [N, A.nb_eq_empty hz, hzx, hzy]
    by_cases he : u = x ∨ u = y
    · simp [N, hu, he, or_comm]
    · simp [N, hu, he]
  have sub : ∀ {u v}, v ∈ N u → v ∈ insert z A.verts := by
    intro u v hv
    rcases (mem u v).mp hv with h | ⟨_, rfl | rfl⟩ | ⟨rfl, _⟩
    · exact mem_insert_of_mem (A.sub h)
    · exact mem_insert_of_mem hx
    · exact mem_insert_of_mem hy
    · exact mem_insert_self _ _
  have sym : ∀ {u v}, v ∈ N u → u ∈ N v := by
    intro u v hv
    rw [mem] at hv ⊢
    rcases hv with h | h | h
    · exact .inl (A.symm h)
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  have ir (u : V) : u ∉ N u := by
    intro hu
    rcases (mem u u).mp hu with h | h | h
    · exact A.loop _ h
    · exact h.2.elim (fun e => hzx (h.1.symm.trans e)) (fun e => hzy (h.1.symm.trans e))
    · exact h.2.elim (fun e => hzx (h.1.symm.trans e)) (fun e => hzy (h.1.symm.trans e))
  have cap (u : V) : (N u).card ≤ 3 := by
    unfold N
    split
    · rw [card_pair hne]
      decide
    split
    · rename_i hu
      apply (card_insert_le _ _).trans
      rcases hu with rfl | rfl
      · exact Nat.succ_le_succ dx
      · exact Nat.succ_le_succ dy
    · exact A.bound u
  exact ⟨⟨insert z A.verts, N, sub, sym, ir, cap⟩, rfl, hx, hy, hne, hz, mem⟩

private theorem card_restrict_exit {a b : V} (hb : b ∈ G.nb a) (hb' : b ∉ S) :
    ((G.restrict S).nb a).card ≤ 2 := by
  have hss : (G.restrict S).nb a ⊂ G.nb a :=
    ⟨G.restrict_sub _ _, fun h => hb' (G.restrict_mem.mp (h hb)).2.2⟩
  have := card_lt_card hss
  have := G.bound a
  omega

theorem Seam.cap_x (h : G.Seam S x y z w) : ((G.restrict S).nb x).card ≤ 2 :=
  card_restrict_exit h.xz (mem_sdiff.mp h.zT).2

theorem Seam.cap_y (h : G.Seam S x y z w) : ((G.restrict S).nb y).card ≤ 2 :=
  card_restrict_exit h.yw (mem_sdiff.mp h.wT).2

theorem Seam.out_unique (h : G.Seam S x y z w) {a b d : V} (ha : a ∈ S)
    (hb : b ∈ G.nb a) (hb' : b ∉ S) (hd : d ∈ G.nb a) (hd' : d ∉ S) : b = d := by
  rcases h.only a ha b hb hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (h.out_x hd hd').symm
  · exact (h.out_y hd hd').symm

/-- Use the side of any cut avoiding c. For a bridge across the two
ports c is the second port, and for a cone it is the new vertex. -/
private theorem Seam.linked_cap (h : G.Seam S x y z w) (hl : G.Linked 2)
    {c : V} (hv : ∀ a ∈ B.verts, a ≠ c → a ∈ S)
    (hkeep : ∀ a, (G.restrict S).nb a ⊆ B.nb a)
    (hadd : ∀ a ∈ S, a ≠ c → ∀ b ∈ G.nb a, b ∉ S →
      c ∈ B.nb a ∧ c ∉ (G.restrict S).nb a) : B.Linked 2 := by
  have one : ∀ U ⊆ B.verts, U.Nonempty → c ∉ U → 2 ≤ B.cross U := by
    intro U hu hn hcU
    have hne : ∀ a ∈ U, a ≠ c := fun _ ha e => hcU (e ▸ ha)
    have hsub : U ⊆ S := fun a ha => hv a (hu ha) (hne a ha)
    have hss : U ⊂ G.verts :=
      ⟨hsub.trans h.sub, fun he => (mem_sdiff.mp h.zT).2 (hsub (he (mem_sdiff.mp h.zT).1))⟩
    refine (hl U hss hn).trans ?_
    unfold cross
    apply sum_le_sum
    intro a ha
    have haS := hsub ha
    have hnew := hadd a haS (hne a ha)
    refine card_le_card_of_injOn (fun b => if b ∈ S then b else c) ?_ ?_
    · intro b hb
      obtain ⟨hb, hb'⟩ := mem_sdiff.mp hb
      by_cases hbS : b ∈ S
      · simp only [ite_eq_left hbS]
        exact mem_sdiff.mpr ⟨hkeep a (G.restrict_mem.mpr ⟨haS, hb, hbS⟩), hb'⟩
      · simp only [ite_eq_right hbS]
        exact mem_sdiff.mpr ⟨(hnew b hb hbS).1, hcU⟩
    · intro b hb d hd he
      have hbG := (mem_sdiff.mp hb).1
      have hdG := (mem_sdiff.mp hd).1
      by_cases hbS : b ∈ S
      · by_cases hdS : d ∈ S
        · simpa only [ite_eq_left hbS, ite_eq_left hdS] using he
        · simp only [ite_eq_left hbS, ite_eq_right hdS] at he
          exact ((hnew d hdG hdS).2 (he ▸ G.restrict_mem.mpr ⟨haS, hbG, hbS⟩)).elim
      · by_cases hdS : d ∈ S
        · simp only [ite_eq_right hbS, ite_eq_left hdS] at he
          exact ((hnew b hbG hbS).2 (he.symm ▸ G.restrict_mem.mpr ⟨haS, hdG, hdS⟩)).elim
        · exact h.out_unique haS hbG hbS hdG hdS
  intro U hu hn
  by_cases hcU : c ∈ U
  · obtain ⟨a, ha, ha'⟩ := not_subset.mp hu.2
    rw [← B.cross_compl hu.1]
    exact one _ sdiff_subset ⟨a, mem_sdiff.mpr ⟨ha, ha'⟩⟩
      (fun ht => (mem_sdiff.mp ht).2 hcU)
  · exact one U hu.1 hn hcU

theorem Seam.finish_edge (h : G.Seam S x y z w) (hl : G.Linked 2) (hn : y ∉ G.nb x) :
    ∃ B, Adds (G.restrict S) B x y ∧ B.Linked 2 := by
  obtain ⟨B, hb⟩ := Adds.exists_of_free (A := G.restrict S)
    (show x ∈ (G.restrict S).verts by rw [G.restrict_verts h.sub]; exact h.xS)
    (show y ∈ (G.restrict S).verts by rw [G.restrict_verts h.sub]; exact h.yS)
    h.xy (fun hy => hn (G.restrict_sub S x hy)) h.cap_x h.cap_y
  refine ⟨B, hb, h.linked_cap hl (c := y) ?_ hb.sub ?_⟩
  · intro a ha _
    rw [hb.verts, G.restrict_verts h.sub] at ha
    exact ha
  · intro a ha hne b hb' hnot
    have he := ((h.only a ha b hb' hnot).resolve_right (fun e => hne e.1)).1
    rw [he]
    exact ⟨hb.edge, hb.fresh⟩

theorem Seam.finish_cone (h : G.Seam S x y z w) (hl : G.Linked 2) :
    ∃ B, Cone (G.restrict S) B x y z ∧ B.Linked 2 := by
  obtain ⟨B, hb⟩ := Cone.exists_of_free (A := G.restrict S) (z := z)
    (show x ∈ (G.restrict S).verts by rw [G.restrict_verts h.sub]; exact h.xS)
    (show y ∈ (G.restrict S).verts by rw [G.restrict_verts h.sub]; exact h.yS)
    h.xy (by rw [G.restrict_verts h.sub]; exact (mem_sdiff.mp h.zT).2) h.cap_x h.cap_y
  refine ⟨B, hb, h.linked_cap hl (c := z) ?_ ?_ ?_⟩
  · intro a ha hne
    rw [hb.verts, G.restrict_verts h.sub] at ha
    exact (mem_insert.mp ha).resolve_left hne
  · intro a b hmem
    exact (hb.nb a b).mpr (.inl hmem)
  · intro a ha _ b hb' hnot
    have he := (h.only a ha b hb' hnot).imp And.left And.left
    exact ⟨(hb.nb a z).mpr (.inr (.inr ⟨rfl, he⟩)),
      fun hz => hb.fresh ((G.restrict S).sub hz)⟩

end Chroma.Frame
end

/- FrameBoundary -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] (G : Frame V)

theorem boundary_eq (S : Finset V) :
    G.boundary S = G.cross S + ∑ x ∈ S, (3 - (G.nb x).card) := by
  unfold boundary cross
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h := card_sdiff_add_card_inter (G.nb x) S
  have := G.bound x
  omega

theorem cross_le_boundary (S : Finset V) : G.cross S ≤ G.boundary S := by
  rw [G.boundary_eq]
  exact Nat.le_add_right _ _

theorem boundary_single (x : V) : G.boundary {x} = 3 := by
  have he : G.nb x ∩ {x} = ∅ := by
    ext y
    simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
    rintro ⟨h,rfl⟩
    exact G.loop _ h
  simp [boundary,he]

theorem cross_single (x : V) : G.cross {x} = (G.nb x).card := by
  have he : G.nb x \ {x} = G.nb x := by
    ext y
    simp only [mem_sdiff,mem_singleton]
    exact ⟨fun z => z.1, fun z => ⟨z,(G.ne z).symm⟩⟩
  simp [cross,he]

theorem boundary_compl {S : Finset V} (hs : S ⊆ G.verts) :
    G.boundary S + G.boundary (G.verts \ S) = 2 * G.cross S + G.holes := by
  rw [G.boundary_eq,G.boundary_eq,G.cross_compl hs]
  have h := sum_sdiff hs (f := fun x => 3 - (G.nb x).card)
  unfold holes
  omega

theorem boundary_restrict {U S : Finset V} (hu : U ⊆ S) :
    (G.restrict S).boundary U = G.boundary U := by
  unfold boundary
  refine sum_congr rfl fun x hx => ?_
  rw [G.restrict_nb (hu hx),inter_assoc,inter_eq_right.mpr hu]

theorem holes_restrict {S : Finset V} (hs : S ⊆ G.verts) :
    (G.restrict S).holes = G.boundary S := by
  unfold holes boundary
  rw [G.restrict_verts hs]
  exact sum_congr rfl fun x hx => by rw [G.restrict_nb hx]

variable {G}

theorem P3.linked_two (h : G.P3) (hk : G.holes ≤ 3) : G.Linked 2 := by
  intro S hs hn
  have he := G.boundary_compl hs.1
  have hu : G.verts \ S ⊂ G.verts := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨sdiff_subset,fun e => (mem_sdiff.mp (e (hs.1 hx))).2 hx⟩
  obtain ⟨x,hx,hy⟩ := ssubset_iff_of_subset hs.1 |>.mp hs
  have h₁ := h S hs hn
  have h₂ := h _ hu ⟨x,mem_sdiff.mpr ⟨hx,hy⟩⟩
  omega

theorem P3.restrict (h : G.P3) {S : Finset V} (hs : S ⊆ G.verts) : (G.restrict S).P3 := by
  intro U hu hn
  rw [G.restrict_verts hs] at hu
  rw [G.boundary_restrict hu.1]
  exact h U ⟨hu.1.trans hs,fun e => hu.2 (hs.trans e)⟩ hn

theorem Deep.restrict_p3 (hd : G.Deep) {S : Finset V} (hs : S ⊂ G.verts) :
    (G.restrict S).P3 := by
  intro U hu hn
  rw [G.restrict_verts hs.1] at hu
  rw [G.boundary_restrict hu.1]
  by_cases hc : U.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp hc
    rw [G.boundary_single]
  have hsub := hu.1.trans hs.1
  have hp := card_pos.mpr hn
  have hl := card_lt_card hs
  have hr := card_lt_card hu
  have hk := card_sdiff_add_card_eq_card hsub
  exact (hd _ hsub (by omega) (by omega)).trans (G.cross_le_boundary U)

theorem Cubic.boundary (h : G.Cubic) {S : Finset V} (hs : S ⊆ G.verts) :
    G.boundary S = G.cross S := by
  rw [G.boundary_eq,sum_eq_zero (fun x hx => by rw [h x (hs hx)]; decide),add_zero]

theorem Deep.linked_three (hd : G.Deep) (hc : G.Cubic) : G.Linked 3 := by
  intro S hs hn
  by_cases h : S.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    rw [G.cross_single,hc x (hs.1 (mem_singleton_self x))]
  have hu := card_lt_card hs
  have hk := card_sdiff_add_card_eq_card hs.1
  by_cases h' : (G.verts \ S).card = 1
  · obtain ⟨x,hx⟩ := card_eq_one.mp h'
    have hx' : x ∈ G.verts := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)).1
    rw [← G.cross_compl hs.1,hx,G.cross_single,hc x hx']
  have hp := card_pos.mpr hn
  exact hd S hs.1 (by omega) (by omega)

end Chroma.Frame
end

/- TubeDef -/
section
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V]

/-- The middle vertices of a chain use exactly their two displayed neighbours. -/
def Line (G : Frame V) (y : V) : V → List V → Prop
  | x, [] => y ∈ G.nb x
  | x, a :: l => a ∈ G.nb x ∧ G.nb a = {x, l.headD y} ∧
    x ≠ l.headD y ∧ Line G y a l

def Arm (G : Frame V) (x y : V) (l : List V) : Prop :=
  (G.nb x).card = 3 ∧ (G.nb y).card = 3 ∧ (x :: (l ++ [y])).Nodup ∧ G.Line y x l

def joints (G : Frame V) : Finset V :=
  G.verts.filter fun v => (G.nb v).card = 3

def Circle (G : Frame V) (l : List V) : Prop :=
  ∃ u v t, l = u :: v :: t ∧ t ≠ [] ∧ l.Nodup ∧ G.Line u u (v :: t) ∧
    G.nb u = {v, (v :: t).getLast (by simp)}

end Chroma.Frame
end

/- TubeBasic -/
section
/-! Maximal chains in two-edge-connected subcubic frames. -/
namespace Chroma.Frame
open Finset

variable {V : Type} {G : Frame V}
  {x y z a u v : V} {l m r : List V}

private theorem tube_head (l : List V) (a : V) (r : List V) (y : V) :
    (l ++ a :: r).headD y = l.headD a := by
  cases l <;> rfl

private theorem tube_head_cases (l : List V) (x : V) :
    l.headD x = x ∨ l.headD x ∈ l := by
  cases l with
  | nil => exact Or.inl rfl
  | cons a l => exact Or.inr (List.mem_cons_self ..)

theorem tube_lastD (l : List V) (x : V) : l.reverse.headD x = l.getLastD x := by
  simp

variable [DecidableEq V]

private theorem line_split_iff :
    G.Line y x (l ++ a :: r) ↔
      G.Line a x l ∧ G.nb a = {l.reverse.headD x, r.headD y} ∧
        l.reverse.headD x ≠ r.headD y ∧ G.Line y a r := by
  induction l generalizing x with
  | nil => simp only [List.nil_append, List.reverse_nil, List.headD_nil, Line]
  | cons b l ih =>
    simp only [List.cons_append, Line, List.reverse_cons, tube_head, ih, and_assoc]

theorem Line.split_at (p : G.Line y x (l ++ a :: r)) :
    G.Line a x l ∧ G.nb a = {l.reverse.headD x, r.headD y} ∧
      l.reverse.headD x ≠ r.headD y ∧ G.Line y a r :=
  line_split_iff.mp p

theorem Line.reverse (p : G.Line y x l) : G.Line x y l.reverse := by
  induction l generalizing x with
  | nil =>
    rw [List.reverse_nil, Line]
    rw [Line] at p
    exact G.symm p
  | cons a l ih =>
    rw [Line] at p
    rw [List.reverse_cons, line_split_iff, List.reverse_reverse, List.headD_nil, Line]
    exact ⟨ih p.2.2.2, p.2.1.trans (pair_comm _ _), p.2.2.1.symm, G.symm p.1⟩

theorem Line.head_mem (p : G.Line y x l) : l.headD y ∈ G.nb x := by
  cases l with
  | nil => rw [Line] at p; exact p
  | cons a l => rw [Line] at p; exact p.1

theorem Line.degree (p : G.Line y x l) (ha : a ∈ l) : (G.nb a).card = 2 := by
  obtain ⟨L,R,rfl⟩ := List.append_of_mem ha
  obtain ⟨_,he,hn,_⟩ := p.split_at
  rw [he,card_pair hn]

theorem Line.in_verts (p : G.Line y x l) (ha : a ∈ l) : a ∈ G.verts := by
  obtain ⟨b,hb⟩ := card_pos.mp ((p.degree ha).symm ▸ (by decide : 0 < 2))
  exact G.src hb

theorem Line.nb_subset (p : G.Line y x l) (ha : a ∈ l) :
    G.nb a ⊆ insert x (insert y l.toFinset) := by
  obtain ⟨L,R,rfl⟩ := List.append_of_mem ha
  rw [p.split_at.2.1]
  intro b hb
  simp only [mem_insert,mem_singleton] at hb
  simp only [mem_insert,List.mem_toFinset,List.mem_append,List.mem_cons]
  rcases hb with rfl | rfl
  · rcases tube_head_cases L.reverse x with h | h
    · exact Or.inl h
    · exact Or.inr (.inr (.inl (List.mem_reverse.mp h)))
  · rcases tube_head_cases R y with h | h
    · exact Or.inr (.inl h)
    · exact Or.inr (.inr (.inr (.inr h)))

theorem Arm.reverse (p : G.Arm x y l) : G.Arm y x l.reverse := by
  refine ⟨p.2.1,p.1,?_,p.2.2.2.reverse⟩
  simpa only [List.reverse_cons,List.reverse_append,List.reverse_nil,List.nil_append,
    List.cons_append] using (List.nodup_reverse.mpr p.2.2.1)

theorem Arm.head_mem (p : G.Arm x y l) : l.headD y ∈ G.nb x :=
  p.2.2.2.head_mem

theorem Arm.ne (p : G.Arm x y l) : x ≠ y := by
  rintro rfl
  exact (List.nodup_cons.mp p.2.2.1).1 (by simp)

theorem Arm.degree (p : G.Arm x y l) (ha : a ∈ l) : (G.nb a).card = 2 :=
  p.2.2.2.degree ha

theorem Arm.in_verts (p : G.Arm x y l) (ha : a ∈ l) : a ∈ G.verts :=
  p.2.2.2.in_verts ha

theorem Arm.nb_subset (p : G.Arm x y l) (ha : a ∈ l) :
    G.nb a ⊆ insert x (insert y l.toFinset) :=
  p.2.2.2.nb_subset ha

/-- Determinism along the chain only needs the degree of its far endpoint. -/
theorem Line.unique (p : G.Line y x l) (q : G.Line z x m)
    (dy : (G.nb y).card = 3) (dz : (G.nb z).card = 3)
    (he : l.headD y = m.headD z) : y = z ∧ l = m := by
  induction l generalizing x m with
  | nil =>
    cases m with
    | nil => exact ⟨he,rfl⟩
    | cons b m =>
      change y = b at he
      subst b
      have := q.degree (List.mem_cons_self ..)
      omega
  | cons a l ih =>
    cases m with
    | nil =>
      change a = z at he
      subst a
      have := p.degree (List.mem_cons_self ..)
      omega
    | cons b m =>
      change a = b at he
      subst b
      rw [Line] at p q
      have eq : l.headD y = m.headD z := by
        have hn := p.2.2.2.head_mem
        rw [q.2.1,mem_insert,mem_singleton] at hn
        exact hn.resolve_left p.2.2.1.symm
      obtain ⟨hy,hl⟩ := ih p.2.2.2 q.2.2.2 eq
      exact ⟨hy, congrArg (List.cons a) hl⟩

theorem Arm.unique (p : G.Arm x y l) (q : G.Arm x z m)
    (he : l.headD y = m.headD z) : y = z ∧ l = m :=
  p.2.2.2.unique q.2.2.2 p.2.1 q.2.1 he

private theorem tube_pair {a b c d : V} (h : ({a,b} : Finset V) = {c,d})
    (hab : a ≠ b) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c,d} : Finset V) := h ▸ mem_insert_self _ _
  have hb : b ∈ ({c,d} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self b)
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with ha | ha
  · exact Or.inl ⟨ha,hb.resolve_left (ha ▸ hab.symm)⟩
  · exact Or.inr ⟨ha,hb.resolve_right (ha ▸ hab.symm)⟩

theorem Arm.overlap (p : G.Arm x y l) (q : G.Arm u v m) (ha : a ∈ l) (hb : a ∈ m) :
    (x = u ∧ y = v ∧ l = m) ∨ (x = v ∧ y = u ∧ l = m.reverse) := by
  obtain ⟨L,R,rfl⟩ := List.append_of_mem ha
  obtain ⟨M,N,rfl⟩ := List.append_of_mem hb
  obtain ⟨p₁,e₁,h₁,p₂⟩ := p.2.2.2.split_at
  obtain ⟨q₁,e₂,_,q₂⟩ := q.2.2.2.split_at
  rcases tube_pair (e₁.symm.trans e₂) h₁ with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · obtain ⟨ex,el⟩ := p₁.reverse.unique q₁.reverse p.1 q.1 hl
    obtain ⟨ey,er⟩ := p₂.unique q₂ p.2.1 q.2.1 hr
    exact Or.inl ⟨ex,ey,by rw [List.reverse_inj.mp el,er]⟩
  · obtain ⟨ex,el⟩ := p₁.reverse.unique q₂ p.1 q.2.1 hl
    obtain ⟨ey,er⟩ := p₂.unique q₁.reverse p.2.1 q.1 hr
    exact Or.inr ⟨ex,ey,by simp [← el,er]⟩

theorem Arm.line (p : G.Arm x y l) : G.Line y x l :=
  p.2.2.2

theorem Arm.left_joint (p : G.Arm x y l) : x ∈ G.joints :=
  mem_filter.mpr ⟨G.src p.head_mem,p.1⟩

theorem Arm.right_joint (p : G.Arm x y l) : y ∈ G.joints :=
  p.reverse.left_joint

theorem Arm.nodup (p : G.Arm x y l) : l.Nodup :=
  (List.nodup_append.mp (List.nodup_cons.mp p.2.2.1).2).1

theorem Arm.left_notMem (p : G.Arm x y l) : x ∉ l :=
  fun h => (List.nodup_cons.mp p.2.2.1).1 (List.mem_append_left _ h)

theorem Arm.right_notMem (p : G.Arm x y l) : y ∉ l :=
  fun h => p.reverse.left_notMem (List.mem_reverse.mpr h)

private theorem tube_end_nb (p : G.Line y x l) (hy : y ∉ l)
    (ha : a ∈ l) (ea : y ∈ G.nb a) :
    (y = x ∧ a = l.headD y) ∨ a = l.reverse.headD x := by
  obtain ⟨L,R,rfl⟩ := List.append_of_mem ha
  rw [p.split_at.2.1,mem_insert,mem_singleton] at ea
  rcases ea with e | e
  · left
    have hL : L.reverse = [] := by
      cases h : L.reverse with
      | nil => rfl
      | cons b t =>
        rw [h] at e
        exact (hy (List.mem_append_left _ (List.mem_reverse.mp (by rw [h,e]; simp)))).elim
    have h : L = [] := List.reverse_eq_nil_iff.mp hL
    subst L
    exact ⟨e,rfl⟩
  · right
    cases R with
    | nil => simp
    | cons b t =>
      exact (hy (List.mem_append_right _ (List.mem_cons_of_mem _ (by rw [e]; simp)))).elim

theorem Arm.last_eq (p : G.Arm x y l) (ha : a ∈ l) (ea : a ∈ G.nb y) :
    a = l.reverse.headD x :=
  (tube_end_nb p.line p.right_notMem ha (G.symm ea)).resolve_left (fun e => p.ne e.1.symm)

theorem Arm.head_eq (p : G.Arm x y l) (ha : a ∈ l) (ea : a ∈ G.nb x) :
    a = l.headD y := by
  simpa only [List.reverse_reverse] using p.reverse.last_eq (List.mem_reverse.mpr ha) ea

private theorem tube_min_degree (h : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hx : x ∈ G.verts) : 2 ≤ (G.nb x).card := by
  rw [← G.cross_single x]
  refine h _ ⟨singleton_subset_iff.mpr hx,fun he => ?_⟩ (singleton_nonempty x)
  have := card_le_card he
  rw [card_singleton] at this
  omega

private theorem tube_next (h : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (ha : a ∈ G.nb y) (dy : (G.nb y).card ≠ 3) :
    ∃ z, G.nb y = {a,z} ∧ a ≠ z ∧ z ∈ G.nb y := by
  have hl := tube_min_degree h hn (G.src ha)
  have hu := G.bound y
  have hc : ((G.nb y).erase a).card = 1 := by rw [card_erase_of_mem ha]; omega
  obtain ⟨z,hz⟩ := card_eq_one.mp hc
  obtain ⟨hne,he⟩ := mem_erase.mp (hz.symm ▸ mem_singleton_self z : z ∈ (G.nb y).erase a)
  exact ⟨z,by rw [← hz,insert_erase ha],hne.symm,he⟩

/-- Following an edge through vertices of degree two ends at a joint or returns
to its start. An earlier interior vertex has both incident edges occupied. -/
private theorem tube_finish (h : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (p : G.Line y x l) (nd : (x :: (l ++ [y])).Nodup)
    (fuel : ℕ) (hf : G.verts.card < l.length + fuel) :
    (∃ z m, (G.nb z).card = 3 ∧ (x :: (m ++ [z])).Nodup ∧ G.Line z x m ∧
      m.headD z = l.headD y) ∨
    (∃ m, (x :: m).Nodup ∧ G.Line x x m) := by
  induction fuel generalizing y l with
  | zero =>
    have hsub : l.toFinset ⊆ G.verts := fun _ e => p.in_verts (List.mem_toFinset.mp e)
    have hc := card_le_card hsub
    rw [List.toFinset_card_of_nodup (List.nodup_append.mp (List.nodup_cons.mp nd).2).1] at hc
    omega
  | succ n ih =>
    by_cases dy : (G.nb y).card = 3
    · exact Or.inl ⟨y,l,dy,nd,p,rfl⟩
    obtain ⟨z,hz,hne,he⟩ := tube_next h hn p.reverse.head_mem dy
    have q : G.Line z x (l ++ [y]) := line_split_iff.mpr ⟨p,hz,hne,by rw [Line]; exact he⟩
    by_cases hzx : z = x
    · subst z
      exact Or.inr ⟨_,nd,q⟩
    have hy : y ∉ l := by
      intro e
      simpa using (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.2 y e
    have hxy : x ≠ y := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    have hz' : z ∉ l := fun e =>
      (tube_end_nb p hy e (G.symm he)).elim (fun a => hxy a.1.symm) hne.symm
    have hz'' : z ∉ x :: (l ++ [y]) := by simp [hzx,hz',(G.ne he).symm]
    have nd' : (x :: ((l ++ [y]) ++ [z])).Nodup := by
      change ((x :: (l ++ [y])) ++ [z]).Nodup
      refine List.nodup_append.mpr ⟨nd,by simp,?_⟩
      intro b hb
      have hne' : b ≠ z := fun e => hz'' (e ▸ hb)
      simpa using hne'
    have hf' : G.verts.card < (l ++ [y]).length + n := by simp; omega
    simpa only [tube_head] using ih q nd' hf'


private theorem tube_full (h : G.Linked 2) {S : Finset V}
    (hs : S ⊆ G.verts) (he : S.Nonempty) (hc : G.cross S ≤ 1) : S = G.verts := by
  refine Subset.antisymm hs ?_
  by_contra hu
  have := h S ⟨hs,hu⟩ he
  omega

omit [DecidableEq V] in
private theorem tube_head_reverse (x a : V) (r : List V) (hr : r ≠ []) :
    (a :: r).reverse.headD x ∈ r := by
  rw [List.reverse_cons,tube_head]
  apply List.mem_reverse.mp
  cases h : r.reverse with
  | nil => exact (hr (List.reverse_eq_nil_iff.mp h)).elim
  | cons b s => exact List.mem_cons_self ..

/-- A closed chain has at most one outgoing edge, so it exhausts the frame.
The start vertex is then adjacent precisely to the two ends of its interior. -/
private theorem tube_loop (h : G.Linked 2) (nd : (x :: m).Nodup) (p : G.Line x x m) :
    (G.nb x).card = 2 ∧ G.Circle (x :: m) ∧ (x :: m).toFinset = G.verts := by
  cases m with
  | nil => exact (G.loop x p.head_mem).elim
  | cons a r =>
    have hr : r ≠ [] := by
      rintro rfl
      rw [Line] at p
      exact p.2.2.1 rfl
    let b := (a :: r).reverse.headD x
    have hb : b ∈ r := tube_head_reverse x a r hr
    have hab : a ≠ b := fun e =>
      (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (e.symm ▸ hb)
    let S := insert x (a :: r).toFinset
    have hx : x ∈ S := mem_insert_self _ _
    have hs : S ⊆ G.verts := by
      intro t ht
      rcases mem_insert.mp ht with rfl | e
      · exact G.src p.head_mem
      · exact p.in_verts (List.mem_toFinset.mp e)
    have hin : ({a,b} : Finset V) ⊆ G.nb x ∩ S := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact mem_inter.mpr ⟨p.head_mem,mem_insert_of_mem (List.mem_toFinset.mpr
          (List.mem_cons_self ..))⟩
      · exact mem_inter.mpr ⟨p.reverse.head_mem,mem_insert_of_mem (List.mem_toFinset.mpr
          (List.mem_cons_of_mem _ hb))⟩
    have full : S = G.verts := by
      apply tube_full h hs ⟨x,hx⟩
      rw [cross,sum_eq_single_of_mem x hx]
      · have hc := card_le_card hin
        rw [card_pair hab] at hc
        have := card_sdiff_add_card_inter (G.nb x) S
        have := G.bound x
        omega
      · intro t ht ht'
        have hm := List.mem_toFinset.mp ((mem_insert.mp ht).resolve_left ht')
        have hn : G.nb t ⊆ S := by simpa only [insert_idem] using p.nb_subset hm
        rw [sdiff_eq_empty_iff_subset.mpr hn,card_empty]
    have he : G.nb x = {a,b} := by
      refine Subset.antisymm (fun t ht => ?_) (hin.trans inter_subset_left)
      have hm := List.mem_toFinset.mp ((mem_insert.mp
        (full.symm ▸ G.sub ht : t ∈ S)).resolve_left (G.ne ht).symm)
      rw [mem_insert, mem_singleton]
      exact (tube_end_nb p (List.nodup_cons.mp nd).1 hm (G.symm ht)).imp_left And.right
    refine ⟨by rw [he,card_pair hab],⟨x,a,r,rfl,hr,nd,p,?_⟩,?_⟩
    · have hl : b = (a :: r).getLast (by simp) := by
        dsimp only [b]
        rw [tube_lastD,List.getLastD]
      rw [he,hl]
    · simpa only [S,List.toFinset_cons] using full

private theorem tube_choice (h : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (ha : a ∈ G.nb x) :
    (∃ y l, (G.nb y).card = 3 ∧ (x :: (l ++ [y])).Nodup ∧ G.Line y x l ∧
      l.headD y = a) ∨
    ((G.nb x).card = 2 ∧ ∃ l, G.Circle l ∧ l.toFinset = G.verts) := by
  have p : G.Line a x [] := by rw [Line]; exact ha
  have nd : (x :: ([] ++ [a])).Nodup := by simp [G.ne ha]
  rcases tube_finish h hn p nd (G.verts.card + 1) (by simp) with e | ⟨m,hm,q⟩
  · exact Or.inl e
  · obtain ⟨dx,hc,hf⟩ := tube_loop h hm q
    exact Or.inr ⟨dx,_,hc,hf⟩

theorem arm_of_exit (h : G.Linked 2) (hn : 3 ≤ G.verts.card) {x a : V}
    (dx : (G.nb x).card = 3) (ha : a ∈ G.nb x) :
    ∃ y l, G.Arm x y l ∧ l.headD y = a := by
  rcases tube_choice h hn ha with ⟨y,l,dy,nd,p,e⟩ | ⟨dx',_⟩
  · exact ⟨y,l,⟨dx,dy,nd,p⟩,e⟩
  · omega

theorem circle_of_no_joints (h : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints = ∅) :
    ∃ l, G.Circle l ∧ l.toFinset = G.verts := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < G.verts.card)
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (tube_min_degree h hn hx))
  rcases tube_choice h hn ha with ⟨y,l,dy,_,p,_⟩ | ⟨_,hc⟩
  · have hy : y ∈ G.joints := mem_filter.mpr ⟨G.src p.reverse.head_mem,dy⟩
    rw [hj] at hy
    exact (notMem_empty _ hy).elim
  · exact hc

/-- The union of the joints and the arms is closed under taking neighbours. -/
theorem joint_or_arm (h : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    {a : V} (ha : a ∈ G.verts) :
    a ∈ G.joints ∨ ∃ x y l, G.Arm x y l ∧ a ∈ l := by
  classical
  let S := G.verts.filter fun b => b ∈ G.joints ∨ ∃ x y l, G.Arm x y l ∧ b ∈ l
  have hsub : G.joints ⊆ S := fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,.inl e⟩
  have hmid {x y b : V} {l : List V} (p : G.Arm x y l) (hb : b ∈ l) : b ∈ S :=
    mem_filter.mpr ⟨p.in_verts hb,.inr ⟨_,_,_,p,hb⟩⟩
  have hnb (t : V) (ht : t ∈ S) : G.nb t ⊆ S := by
    intro b hb
    rcases (mem_filter.mp ht).2 with ht | ⟨u,v,l,p,ht⟩
    · obtain ⟨v,l,p,rfl⟩ := arm_of_exit h hn (mem_filter.mp ht).2 hb
      rcases tube_head_cases l v with e | e
      · exact e.symm ▸ hsub p.right_joint
      · exact hmid p e
    · have he := p.nb_subset ht hb
      rw [mem_insert,mem_insert,List.mem_toFinset] at he
      rcases he with rfl | rfl | e
      · exact hsub p.left_joint
      · exact hsub p.right_joint
      · exact hmid p e
  have he : S = G.verts := by
    apply tube_full h (filter_subset _ _) (hj.mono hsub)
    have hz : G.cross S = 0 := sum_eq_zero fun t ht => by
      rw [sdiff_eq_empty_iff_subset.mpr (hnb t ht),card_empty]
    exact hz.le.trans (Nat.zero_le _)
  exact (mem_filter.mp (he.symm ▸ ha : a ∈ S)).2

theorem arm_of_degree_two (h : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hj : G.joints.Nonempty) {a : V} (da : (G.nb a).card = 2) :
    ∃ x y l, G.Arm x y l ∧ a ∈ l := by
  obtain ⟨b,hb⟩ := card_pos.mp (da.symm ▸ (by decide : 0 < 2))
  exact (joint_or_arm h hn hj (G.src hb)).resolve_left fun e => by
    have := (mem_filter.mp e).2
    omega

theorem Circle.nodup (p : G.Circle l) : l.Nodup := by
  obtain ⟨_,_,_,_,_,nd,_,_⟩ := p
  exact nd

theorem Circle.cover (p : G.Circle l) (h : G.Linked 2) : l.toFinset = G.verts := by
  obtain ⟨_,_,_,rfl,_,nd,q,_⟩ := p
  exact (tube_loop h nd q).2.2

omit [DecidableEq V] in
private theorem tube_tail_mem (a : V) (r : List V) (hr : r ≠ []) :
    (a :: r).getLast (by simp) ∈ r := by
  have hm := tube_head_reverse a a r hr
  rw [tube_lastD,List.getLastD] at hm
  exact hm

theorem Circle.degree (p : G.Circle l) (ha : a ∈ l) : (G.nb a).card = 2 := by
  obtain ⟨x,v,t,rfl,ht,nd,q,he⟩ := p
  rcases List.mem_cons.mp ha with rfl | e
  · rw [he,card_pair]
    exact fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
      (e.symm ▸ tube_tail_mem v t ht)
  · exact q.degree e

theorem Circle.in_verts (p : G.Circle l) (ha : a ∈ l) : a ∈ G.verts := by
  obtain ⟨b,hb⟩ := card_pos.mp ((p.degree ha).symm ▸ (by decide : 0 < 2))
  exact G.src hb

theorem Circle.nb_subset (p : G.Circle l) (ha : a ∈ l) : G.nb a ⊆ l.toFinset := by
  obtain ⟨x,v,t,rfl,ht,_,q,he⟩ := p
  rcases List.mem_cons.mp ha with rfl | e
  · rw [he]
    intro b hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl | rfl
    · simp
    · simp [tube_tail_mem v t ht]
  · simpa only [insert_idem,List.toFinset_cons] using q.nb_subset e

theorem degree_two_of_no_joints (h : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hj : G.joints = ∅) : ∀ a ∈ G.verts, (G.nb a).card = 2 := by
  intro a ha
  have hu := G.bound a
  have hl := tube_min_degree h hn ha
  have hne : (G.nb a).card ≠ 3 := fun da =>
    notMem_empty a (hj ▸ (mem_filter.mpr ⟨ha,da⟩ : a ∈ G.joints))
  omega

theorem arm_or_circle (h : G.Linked 2) (hn : 3 ≤ G.verts.card)
    {a : V} (da : (G.nb a).card = 2) :
    (∃ x y l, G.Arm x y l ∧ a ∈ l) ∨
      ((∀ u ∈ G.verts, (G.nb u).card = 2) ∧ ∃ l, G.Circle l ∧ l.toFinset = G.verts) := by
  rcases G.joints.eq_empty_or_nonempty with hj | hj
  · exact Or.inr ⟨degree_two_of_no_joints h hn hj,circle_of_no_joints h hn hj⟩
  · exact Or.inl (arm_of_degree_two h hn hj da)

end Chroma.Frame
end

/- FrameRoutes -/
section
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V}

structure Routes (G : Frame V) where
  dst : V → V → V
  path : V → V → List V
  arm : ∀ ⦃x a⦄, x ∈ G.joints → a ∈ G.nb x → G.Arm x (dst x a) (path x a)
  head : ∀ ⦃x a⦄, x ∈ G.joints → a ∈ G.nb x → (path x a).headD (dst x a) = a

omit [DecidableEq V] in
theorem mem_joints {x : V} : x ∈ G.joints ↔ (G.nb x).card = 3 := by
  rw [joints,mem_filter]
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (G.nb x).card by omega)
  exact G.src ha

theorem has_routes (hl : G.Linked 2) (hs : 3 ≤ G.verts.card) : Nonempty G.Routes := by
  classical
  have each : ∀ x a : V, ∃ y l, x ∈ G.joints → a ∈ G.nb x →
      G.Arm x y l ∧ l.headD y = a := by
    intro x a
    by_cases h : x ∈ G.joints ∧ a ∈ G.nb x
    · obtain ⟨y,l,p⟩ := arm_of_exit hl hs (mem_joints.mp h.1) h.2
      exact ⟨y,l,fun _ _ => p⟩
    · exact ⟨x,[],fun hx ha => (h ⟨hx,ha⟩).elim⟩
  choose y l e using each
  exact ⟨⟨y,l,fun x a hx ha => (e x a hx ha).1,fun x a hx ha => (e x a hx ha).2⟩⟩

namespace Routes

variable (R : G.Routes) {x a y b : V}

def back (x a : V) : V := (R.path x a).reverse.headD x

def width (x a : V) : ℕ := (R.path x a).length

def crossing (S : Finset V) : ℕ :=
  ∑ x ∈ S, ((G.nb x).filter fun a => R.dst x a ∉ S).card

def Stable (k : ℕ) : Prop := ∀ S ⊂ G.joints, S.Nonempty → k ≤ R.crossing S

def Simple : Prop :=
  ∀ x ∈ G.joints, Set.InjOn (R.dst x) (↑(G.nb x) : Set V)

def zone (S : Finset V) : Finset V :=
  S ∪ S.biUnion fun x => (G.nb x).biUnion fun a =>
    if R.dst x a ∈ S then (R.path x a).toFinset else ∅

theorem dst_joint (hx : x ∈ G.joints) (ha : a ∈ G.nb x) :
    R.dst x a ∈ G.joints := (R.arm hx ha).right_joint

theorem back_mem (hx : x ∈ G.joints) (ha : a ∈ G.nb x) :
    R.back x a ∈ G.nb (R.dst x a) := (R.arm hx ha).reverse.head_mem

theorem of_arm {l : List V} (h : G.Arm x y l) :
    R.dst x (l.headD y) = y ∧ R.path x (l.headD y) = l :=
  (R.arm h.left_joint h.head_mem).unique h (R.head h.left_joint h.head_mem)

theorem undo (hx : x ∈ G.joints) (ha : a ∈ G.nb x) :
    R.dst (R.dst x a) (R.back x a) = x ∧
    R.path (R.dst x a) (R.back x a) = (R.path x a).reverse :=
  R.of_arm (R.arm hx ha).reverse

theorem back_back (hx : x ∈ G.joints) (ha : a ∈ G.nb x) :
    R.back (R.dst x a) (R.back x a) = a := by
  rw [back,(R.undo hx ha).2,List.reverse_reverse]
  exact R.head hx ha

theorem width_back (hx : x ∈ G.joints) (ha : a ∈ G.nb x) :
    R.width (R.dst x a) (R.back x a) = R.width x a := by
  rw [width,(R.undo hx ha).2,List.length_reverse]
  rfl

theorem zone_mem {v : V} {S : Finset V} :
    v ∈ R.zone S ↔ v ∈ S ∨ ∃ x ∈ S, ∃ a ∈ G.nb x, R.dst x a ∈ S ∧ v ∈ R.path x a := by
  have aux (x a : V) : (v ∈ if R.dst x a ∈ S then (R.path x a).toFinset else ∅) ↔
      R.dst x a ∈ S ∧ v ∈ R.path x a := by split <;> simp_all
  simp only [zone,mem_union,mem_biUnion,aux]

end Routes
end Chroma.Frame
end

/- ArmColor -/
section
/-! Exact colour constraints for a chain of marked vertices.
The endpoint convention is (endpoint, colour seen) at both ends. -/
namespace Chroma
open Finset

/-- Port relation for an arm with `m` internal vertices. -/
def ArmFit (m : ℕ) (a b c d : Hue) : Prop :=
  a ≠ b ∧ c ≠ d ∧
  if m = 0 then a = d ∧ b = c
  else b ≠ topHue ∧ d ≠ topHue ∧
    if m = 1 then b = d ∧ ({topHue,a,c} : Finset Hue).card = 2
    else if m % 2 = 0 then b ≠ d ∧ (a = d ∨ a = topHue) ∧ (c = b ∨ c = topHue)
    else b = d ∧ (a = c ∨ a = topHue ∨ c = topHue)

instance instDecidableArmFit (m : ℕ) (a b c d : Hue) : Decidable (ArmFit m a b c d) := by
  unfold ArmFit
  infer_instance

def armFitB (m : ℕ) (a b c d : Hue) : Bool := decide (ArmFit m a b c d)

variable {m : ℕ} {a b c d : Hue}

@[simp] theorem armFitB_iff : armFitB m a b c d = true ↔ ArmFit m a b c d :=
  decide_eq_true_iff

theorem armFit_zero : ArmFit 0 a b c d ↔ a ≠ b ∧ a = d ∧ b = c := by
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · rintro ⟨h,rfl,rfl⟩
    exact ⟨h,Ne.symm h,rfl,rfl⟩

theorem armFit_one : ArmFit 1 a b c d ↔ a ≠ b ∧ c ≠ d ∧ b ≠ topHue ∧ d ≠ topHue ∧
    b = d ∧ ({topHue,a,c} : Finset Hue).card = 2 := by rfl

theorem armFit_even (hm : 0 < m) (he : m % 2 = 0) :
    ArmFit m a b c d ↔ a ≠ b ∧ c ≠ d ∧ b ≠ topHue ∧ d ≠ topHue ∧
      b ≠ d ∧ (a = d ∨ a = topHue) ∧ (c = b ∨ c = topHue) := by
  unfold ArmFit
  rw [ite_eq_right (by omega : m ≠ 0),ite_eq_right (by omega : m ≠ 1),ite_eq_left he]

theorem armFit_odd (hm : 3 ≤ m) (ho : m % 2 = 1) :
    ArmFit m a b c d ↔ a ≠ b ∧ c ≠ d ∧ b ≠ topHue ∧ d ≠ topHue ∧
      b = d ∧ (a = c ∨ a = topHue ∨ c = topHue) := by
  unfold ArmFit
  rw [ite_eq_right (by omega : m ≠ 0),ite_eq_right (by omega : m ≠ 1),ite_eq_right (by omega : m % 2 ≠ 0)]

theorem ArmFit.symm (h : ArmFit m a b c d) : ArmFit m c d a b := by
  by_cases hz : m = 0
  · subst m
    exact ⟨h.2.1,h.1,h.2.2.2.symm,h.2.2.1.symm⟩
  by_cases hu : m = 1
  · subst m
    obtain ⟨hab,hcd,hb,hd,hbd,hac⟩ := armFit_one.mp h
    rw [armFit_one,pair_comm c a]
    exact ⟨hcd,hab,hd,hb,hbd.symm,hac⟩
  by_cases he : m % 2 = 0
  · rw [armFit_even (by omega) he] at h ⊢
    obtain ⟨hab,hcd,hb,hd,hbd,had,hcb⟩ := h
    exact ⟨hcd,hab,hd,hb,Ne.symm hbd,hcb,had⟩
  rw [armFit_odd (by omega) (by omega : m % 2 = 1)] at h ⊢
  obtain ⟨hab,hcd,hb,hd,hbd,hac⟩ := h
  exact ⟨hcd,hab,hd,hb,hbd.symm,hac.imp Eq.symm Or.symm⟩

/-- The two exceptional lengths are kept separate, then only parity matters. -/
def armRep (m : ℕ) : ℕ := if m < 2 then m else 2 + m % 2

theorem armRep_lt (m : ℕ) : armRep m < 4 := by unfold armRep; split <;> omega

theorem armFit_rep : ArmFit (armRep m) a b c d ↔ ArmFit m a b c d := by
  unfold armRep
  split
  · rfl
  · by_cases he : m % 2 = 0
    · rw [armFit_even (by omega) he,armFit_even (by omega) (by omega)]
    · have ho : m % 2 = 1 := by omega
      rw [armFit_odd (by omega) ho,armFit_odd (by omega) (by omega)]

theorem armFitB_rep : armFitB (armRep m) a b c d = armFitB m a b c d := by
  rw [Bool.eq_iff_iff,armFitB_iff,armFitB_iff,armFit_rep]

theorem armCardTwo (h : b ≠ topHue) :
    ({topHue,a,b} : Finset Hue).card = 2 ↔ a = b ∨ a = topHue := by
  rw [insert_comm]
  by_cases ha : a ∈ ({topHue,b} : Finset Hue)
  · rw [insert_eq_of_mem ha,card_pair (Ne.symm h)]
    simp only [mem_insert,mem_singleton] at ha
    exact iff_of_true rfl ha.symm
  · rw [card_insert_of_notMem ha,card_pair (Ne.symm h)]
    simp only [mem_insert,mem_singleton] at ha
    exact iff_of_false (by decide) (fun he => ha he.symm)

private theorem armFit_odd_finite (ha : a ≠ topHue) (ho : m % 2 = 1) :
    ArmFit m a b c d ↔ a ≠ b ∧ c ≠ d ∧ b ≠ topHue ∧ d ≠ topHue ∧ b = d ∧
      (c = a ∨ c = topHue) := by
  by_cases hm : m = 1
  · subst m
    rw [armFit_one,pair_comm a c,armCardTwo ha]
  rw [armFit_odd (by omega) ho]
  simp only [ha,false_or,eq_comm (a := a) (b := c)]

private theorem alternate_hue (hab : a ≠ b) (hcb : c ≠ b)
    (hac : a = c ∨ a = topHue ∨ c = topHue) :
    ∃ e : Hue, b ≠ e ∧ e ≠ topHue ∧ (a = e ∨ a = topHue) ∧ (c = e ∨ c = topHue) := by
  by_cases ha : a = topHue
  · by_cases hc : c = topHue
    · by_cases h : b = 0
      · exact ⟨1,by rw [h]; decide,by decide,.inr ha,.inr hc⟩
      · exact ⟨0,h,by decide,.inr ha,.inr hc⟩
    exact ⟨c,Ne.symm hcb,hc,.inr ha,.inl rfl⟩
  refine ⟨a,Ne.symm hab,ha,.inl rfl,?_⟩
  exact hac.imp Eq.symm (fun e => e.resolve_left ha)

/-- Removing one vertex composes the relation with its marked condition. -/
theorem armFit_succ : ArmFit (m+1) a b c d ↔ a ≠ b ∧ b ≠ topHue ∧
    ∃ e : Hue, ({topHue,a,e} : Finset Hue).card = 2 ∧ ArmFit m b e c d := by
  by_cases hz : m = 0
  · subst m
    rw [armFit_one]
    constructor
    · rintro ⟨hab,hcd,hb,_,rfl,hac⟩
      exact ⟨hab,hb,c,hac,armFit_zero.mpr ⟨Ne.symm hcd,rfl,rfl⟩⟩
    · rintro ⟨hab,hb,e,ha,h⟩
      obtain ⟨hbe,rfl,rfl⟩ := armFit_zero.mp h
      exact ⟨hab,Ne.symm hbe,hb,hb,rfl,ha⟩
  by_cases ho : m % 2 = 1
  · rw [armFit_even (by omega) (by omega : (m+1) % 2 = 0)]
    constructor
    · rintro ⟨hab,hcd,hb,hd,hbd,had,hcb⟩
      exact ⟨hab,hb,d,(armCardTwo hd).mpr had,
        (armFit_odd_finite hb ho).mpr ⟨hbd,hcd,hd,hd,rfl,hcb⟩⟩
    · rintro ⟨hab,hb,e,ha,h⟩
      obtain ⟨hbe,hcd,he,hd,rfl,hcb⟩ := (armFit_odd_finite hb ho).mp h
      exact ⟨hab,hcd,hb,hd,hbe,(armCardTwo he).mp ha,hcb⟩
  have he : m % 2 = 0 := by omega
  rw [armFit_odd (by omega) (by omega : (m+1) % 2 = 1)]
  constructor
  · rintro ⟨hab,hcd,hb,hd,rfl,hac⟩
    obtain ⟨e,hbe,ht,ha,hc⟩ := alternate_hue hab hcd hac
    exact ⟨hab,hb,e,(armCardTwo ht).mpr ha,
      (armFit_even (by omega) he).mpr ⟨hbe,hcd,ht,hd,Ne.symm hbe,.inl rfl,hc⟩⟩
  · rintro ⟨hab,hb,e,ha,h⟩
    obtain ⟨_,hcd,ht,hd,_,hbd,hce⟩ := (armFit_even (by omega) he).mp h
    refine ⟨hab,hcd,hb,hd,hbd.resolve_right hb,?_⟩
    rcases (armCardTwo ht).mp ha with rfl | htop
    · exact hce.imp Eq.symm Or.inr
    · exact .inr (.inl htop)

end Chroma

namespace Chroma.Frame
open Finset

variable {V : Type} {G : Frame V} {x y : V} {l : List V} {f : V → Hue} {b d : Hue}

/-- Local marked conditions at the inner vertices of a line. -/
def InteriorFit (G : Frame V) (l : List V) (g : V → Hue) : Prop :=
  ∀ v ∈ l, (∀ w ∈ G.nb v, g v ≠ g w) ∧ g v ≠ topHue ∧
    (insert topHue ((G.nb v).image g)).card = 2

private theorem armLast_cons (t x : V) (l : List V) :
    (t :: l).reverse.headD x = l.reverse.headD t := by
  rw [List.reverse_cons]
  cases l.reverse <;> rfl

variable [DecidableEq V]

theorem Line.fit (p : G.Line y x l) (hc : G.Marked f) :
    ArmFit l.length (f x) (f (l.headD y)) (f y) (f (l.reverse.headD x)) := by
  induction l generalizing x with
  | nil => exact armFit_zero.mpr ⟨hc.1 p,rfl,rfl⟩
  | cons t l ih =>
    obtain ⟨ht,hn,hx,hp⟩ := p
    have h := hc.2 t (G.sub ht)
    rw [hn,card_pair hx,ite_eq_right (by decide : 2 ≠ 3),image_insert,image_singleton] at h
    rw [List.length_cons,armFit_succ,armLast_cons]
    exact ⟨hc.1 ht,h.1,f (l.headD y),h.2,ih hp⟩

theorem Arm.fit (p : G.Arm x y l) (hc : G.Marked f) :
    ArmFit l.length (f x) (f (l.headD y)) (f y) (f (l.reverse.headD x)) :=
  p.2.2.2.fit hc

/-- Realize a compatible pair of ports without changing any colour outside the line. -/
theorem Line.realize (p : G.Line y x l) (hn : (x :: (l ++ [y])).Nodup)
    (h : ArmFit l.length (f x) b (f y) d) :
    ∃ g : V → Hue, (∀ v, v ∉ l → g v = f v) ∧
      g (l.headD y) = b ∧ g (l.reverse.headD x) = d ∧ G.InteriorFit l g := by
  induction l generalizing x f b with
  | nil =>
    obtain ⟨_,hd,hb⟩ := armFit_zero.mp h
    exact ⟨f,fun _ _ => rfl,hb.symm,hd,fun _ hv => (List.not_mem_nil hv).elim⟩
  | cons t l ih =>
    obtain ⟨_,hnt,_,hp⟩ := p
    rw [List.length_cons,armFit_succ] at h
    obtain ⟨hxb,hb,e,hxe,hs⟩ := h
    obtain ⟨hxm,htn⟩ := List.nodup_cons.mp hn
    have hxt : x ≠ t := fun he => hxm (List.mem_cons.mpr (.inl he))
    have hxl : x ∉ l := fun hx => hxm (List.mem_cons.mpr (.inr (List.mem_append_left _ hx)))
    have ht := (List.nodup_cons.mp htn).1
    have htl : t ∉ l := fun h' => ht (List.mem_append_left _ h')
    have hyt : y ≠ t := fun he => ht (List.mem_append_right _ (List.mem_singleton.mpr he.symm))
    let k : V → Hue := Function.update f t b
    have kt : k t = b := Function.update_self _ _ _
    have ko (z : V) (hz : z ≠ t) : k z = f z := Function.update_of_ne hz _ _
    have hk : ArmFit l.length (k t) e (k y) d := by rw [kt,ko y hyt]; exact hs
    obtain ⟨g,hg,hge,hgd,hgl⟩ := ih hp htn hk
    have gt := (hg t htl).trans kt
    have gx := (hg x hxl).trans (ko x hxt)
    refine ⟨g,?_,gt,?_,?_⟩
    · intro v hv
      rw [List.mem_cons,not_or] at hv
      exact (hg v hv.2).trans (ko v hv.1)
    · rw [armLast_cons,hgd]
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · rw [hnt,gt,image_insert,image_singleton,gx,hge]
        refine ⟨?_,hb,hxe⟩
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · rw [gx]
          exact Ne.symm hxb
        · rw [mem_singleton.mp hw,hge]
          exact hs.1
      · exact hgl v hv

theorem Arm.realize (p : G.Arm x y l) (h : ArmFit l.length (f x) b (f y) d) :
    ∃ g : V → Hue, (∀ v, v ∉ l → g v = f v) ∧
      g (l.headD y) = b ∧ g (l.reverse.headD x) = d ∧ G.InteriorFit l g :=
  p.2.2.2.realize p.2.2.1 h

end Chroma.Frame
end

/- ArmFast -/
section
/-! Boolean tests on colour numbers for finite skeleton calculations. -/
namespace Chroma
open Finset

def mixB (a b c : ℕ) : Bool :=
  bif a == b then !(a == c) else c == a || c == b

def fastFit (m a b c d : ℕ) : Bool :=
  !(a == b) && !(c == d) &&
  (bif m == 0 then a == d && b == c
   else !(b == 3) && !(d == 3) &&
    (bif m == 1 then b == d && mixB 3 a c
     else bif m % 2 == 0 then !(b == d) && (a == d || a == 3) && (c == b || c == 3)
     else b == d && (a == c || a == 3 || c == 3)))

private theorem arm_cond_true (t x y : Bool) :
    (bif t then x else y) = true ↔ if t = true then x = true else y = true := by
  cases t <;> simp

private theorem arm_not_beq (a b : ℕ) : (!(a == b)) = true ↔ a ≠ b := by simp

private theorem arm_val_eq (a b : Hue) : a.val = b.val ↔ a = b :=
  ⟨Fin.ext,congrArg Fin.val⟩

theorem mixB_iff (a b c : Hue) :
    mixB a.val b.val c.val = true ↔ ({a,b,c} : Finset Hue).card = 2 := by
  simp only [mixB,arm_cond_true,arm_not_beq,Bool.or_eq_true,beq_iff_eq,ne_eq,arm_val_eq]
  split
  next h =>
    subst b
    rw [insert_idem]
    by_cases he : a = c
    · subst c
      simp
    · exact iff_of_true he (card_pair he)
  next h =>
    have hm : (c = a ∨ c = b) ↔ c ∈ ({a,b} : Finset Hue) := by simp
    rw [pair_comm b c,insert_comm,hm]
    by_cases hc : c ∈ ({a,b} : Finset Hue)
    · rw [insert_eq_of_mem hc,card_pair h]
      exact iff_of_true hc rfl
    · rw [card_insert_of_notMem hc,card_pair h]
      exact iff_of_false hc (by decide)

private theorem arm_val_top (a : Hue) : a.val = 3 ↔ a = topHue :=
  arm_val_eq a topHue

private theorem mixB_top (a c : Hue) :
    mixB 3 a.val c.val = true ↔ ({topHue,a,c} : Finset Hue).card = 2 :=
  mixB_iff topHue a c

theorem fastFit_iff (m : ℕ) (a b c d : Hue) :
    fastFit m a.val b.val c.val d.val = true ↔ ArmFit m a b c d := by
  simp only [fastFit,ArmFit,arm_cond_true,Bool.and_eq_true,Bool.or_eq_true,
    arm_not_beq,beq_iff_eq,ne_eq,arm_val_eq,arm_val_top,mixB_top,and_assoc,or_assoc]

theorem fastFit_eq (m : ℕ) (a b c d : Hue) :
    fastFit m a.val b.val c.val d.val = armFitB m a b c d := by
  rw [Bool.eq_iff_iff,fastFit_iff,armFitB_iff]

end Chroma
end

/- BoardDef -/
section
namespace Chroma
open Finset

/-- Port j of vertex i has number 3*i+j. The two ports of a link
record its number of internal marked vertices. -/
structure Board where
  size : ℕ
  mate : ℕ → ℕ
  span : ℕ → ℕ

namespace Board

variable {V : Type} [DecidableEq V] {G : Frame V}

structure Chart (P : Board) (R : G.Routes) (v p : ℕ → V) : Prop where
  verts : (range P.size).image v = G.joints
  inj : Set.InjOn v (↑(range P.size) : Set ℕ)
  row : ∀ i < P.size, G.nb (v i) = {p (3*i),p (3*i+1),p (3*i+2)}
  bound : ∀ k < 3*P.size, P.mate k < 3*P.size
  dst : ∀ k < 3*P.size, R.dst (v (k/3)) (p k) = v (P.mate k / 3)
  back : ∀ k < 3*P.size, R.back (v (k/3)) (p k) = p (P.mate k)
  width : ∀ k < 3*P.size, R.width (v (k/3)) (p k) = P.span k

def Occurs (P : Board) (R : G.Routes) : Prop := ∃ v p, P.Chart R v p

def Fits (P : Board) (f r : ℕ → Hue) : Prop :=
  (∀ i < P.size, ({r (3*i),r (3*i+1),r (3*i+2)} : Finset Hue).card = 2) ∧
    (∀ k < 3*P.size, ArmFit (P.span k) (f (k/3)) (r k) (f (P.mate k / 3)) (r (P.mate k)))

def Solved (P : Board) : Prop := ∃ f r, P.Fits f r

end Board
end Chroma
end

/- BoardCheck -/
section
namespace Chroma
open Finset

def bitPair (n i : ℕ) : ℕ := (n >>> (2*i)) % 4

def pickHue (n i : ℕ) : Hue := ⟨bitPair n i, Nat.mod_lt _ (by decide)⟩

def everyIndex (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && everyIndex f i

theorem everyIndex_iff (f : ℕ → Bool) (m : ℕ) :
    everyIndex f m = true ↔ ∀ i < m, f i = true := by
  induction m with
  | zero => simp [everyIndex]
  | succ m ih =>
    rw [everyIndex,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,k⟩ i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hm
      · exact h
      exact k i hm
    · exact fun h => ⟨h _ (Nat.lt_succ_self _),fun i hi => h _ (Nat.lt_succ_of_lt hi)⟩

namespace Board

def verify (P : Board) (c r : ℕ) : Bool :=
  everyIndex (fun i => mixB (bitPair r (3*i)) (bitPair r (3*i+1))
    (bitPair r (3*i+2))) P.size &&
  everyIndex (fun k => fastFit (P.span k) (bitPair c (k/3)) (bitPair r k)
    (bitPair c (P.mate k / 3)) (bitPair r (P.mate k))) (3*P.size)

theorem verify_sound (P : Board) (c r : ℕ) (h : P.verify c r = true) :
    P.Fits (pickHue c) (pickHue r) := by
  rw [verify,Bool.and_eq_true,everyIndex_iff,everyIndex_iff] at h
  exact ⟨fun i hi => (mixB_iff _ _ _).mp (h.1 i hi),
    fun k hk => (fastFit_iff _ _ _ _ _).mp (h.2 k hk)⟩

theorem of_verify (P : Board) (c r : ℕ) (h : P.verify c r = true) : P.Solved :=
  ⟨_,_,P.verify_sound c r h⟩

def packed (n edges marks : ℕ) : Board where
  size := n
  mate k := (edges >>> (8*k)) % 256
  span k := bitPair marks k

def Similar (P Q : Board) : Prop :=
  P.size = Q.size ∧ ∀ k < 3*P.size, P.mate k = Q.mate k ∧
    ∀ a b c d, ArmFit (Q.span k) a b c d → ArmFit (P.span k) a b c d

theorem Similar.solved {P Q : Board} (h : P.Similar Q) (hq : Q.Solved) : P.Solved := by
  obtain ⟨f,r,hf,hr⟩ := hq
  refine ⟨f,r,?_,?_⟩
  · rwa [h.1]
  · intro k hk
    rw [(h.2 k hk).1]
    exact (h.2 k hk).2 _ _ _ _ (hr k (h.1 ▸ hk))

def reduced (P : Board) : Board where
  size := P.size
  mate := P.mate
  span i := armRep (P.span i)

theorem sim_reduced (P : Board) : P.Similar P.reduced :=
  ⟨rfl,fun _ _ => ⟨rfl,fun _ _ _ _ => armFit_rep.mp⟩⟩

end Board
end Chroma
end

/- FrameRoot -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} (G : Frame V)

def Local (c : V → Hue) (x : V) : Prop :=
  if (G.nb x).card = 3 then ((G.nb x).image c).card = 2
  else c x ≠ topHue ∧ (insert topHue ((G.nb x).image c)).card = 2

def Front (c : V → Hue) (x : V) (t : Hue) : Prop :=
  c x ≠ t ∧
  if (G.nb x).card = 2 then (insert t ((G.nb x).image c)).card = 2
  else c x ≠ topHue ∧ (insert t (insert topHue ((G.nb x).image c))).card = 2

def Rooted (c : V → Hue) (x : V) (t : Hue) : Prop :=
  G.Proper c ∧ G.Front c x t ∧ ∀ v ∈ G.verts, v ≠ x → G.Local c v

def Live (x : V) : Prop := ∃ (c : V → Hue) (t : Hue), t ≠ topHue ∧ G.Rooted c x t

def Soft (x : V) : Prop := ∃ (c : V → Hue) (t : Hue),
  t ≠ topHue ∧ c x ≠ topHue ∧ G.Rooted c x t

def LiveAll : Prop := ∀ x ∈ G.verts, (G.nb x).card ≤ 2 → G.Live x

def SoftAll : Prop := ∀ x ∈ G.verts, (G.nb x).card ≤ 2 → G.Soft x

/-- A connected nonempty subset with no internal bridge. -/
def Block [DecidableEq V] (S : Finset V) : Prop :=
  S.Nonempty ∧ S ⊆ G.verts ∧ (G.restrict S).Linked 2 ∧
    ∀ T ⊆ G.verts, S ⊆ T → (G.restrict T).Linked 2 → T = S

end Chroma.Frame
end

/- BoardSmall -/
section
namespace Chroma.Board

def tetra : Board := packed 4 2481934355604507122077337091 0
def tetraIndex : ℕ := 92518716998160

def crossSix : Board := packed 6 698602394171966972180119215902139951811593 0
def crossSixIndex : ℕ := 2456245612732331864592

def prism : Board := packed 6 1223325831377011854904887174282765926991363 0
def prismIndex : ℕ := 2496679795625910534672

end Chroma.Board
end

/- BoardMask -/
section
namespace Chroma
namespace Board

def allowAt (flags i u : ℕ) : Bool := flags.testBit (4*i+u)

def selectBit (flag : Bool) (value : ℕ) : ℕ := bif flag then value else 0

def spread (s a b : ℕ) : ℕ := (a <<< s) ||| b

def volume (n : ℕ) : ℕ := 4^n

def shapeBits (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 =>
    let b := shapeBits m i
    let s := volume i
    let piece := fun t => selectBit (allowAt m i t) b
    spread s (spread s (spread s (piece 3) (piece 2)) (piece 1)) (piece 0)

def dataIx (index k : ℕ) : ℕ := (index >>> (4*k)) % 16

def edgeBox (P : Board) (index c r flags k : ℕ) : Bool :=
  let e := P.mate k
  let i := dataIx index k
  let a := bitPair c (k/3)
  let b := bitPair r k
  let x := bitPair c (e/3)
  let y := bitPair r e
  everyIndex (fun m => !(allowAt flags i m) || fastFit m a b x y) 4

def approved (P : Board) (index c r flags : ℕ) : Bool :=
  everyIndex (fun i => mixB (bitPair r (3*i)) (bitPair r (3*i+1)) (bitPair r (3*i+2))) P.size &&
  everyIndex (edgeBox P index c r flags) (3*P.size)

structure Ticket where
  flags : ℕ
  c : ℕ
  r : ℕ

def cover (P : Board) (index n : ℕ) : List Ticket → ℕ
  | [] => 0
  | t :: xs => selectBit (approved P index t.c t.r t.flags)
      (shapeBits t.flags n) ||| cover P index n xs

def omitBits : List ℕ → ℕ
  | [] => 0
  | u :: us => (1 <<< u) ||| omitBits us

def covers (P : Board) (index n : ℕ) (bad : List ℕ) (ts : List Ticket) : Bool :=
  (cover P index n ts ||| omitBits bad) == (1 <<< volume n) - 1

end Board
end Chroma
end

/- BoardProof -/
section
namespace Chroma.Board

theorem volume_pos (n : ℕ) : 0 < volume n := by unfold volume; positivity

theorem pair_eq (x i : ℕ) : bitPair x i = (x / volume i) % 4 := by
  rw [bitPair,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem pair_last {x n r : ℕ} (hx : x < volume n) (hr : r < 4) :
    bitPair (x + volume n * r) n = r := by
  rw [pair_eq,Nat.add_mul_div_left _ _ (volume_pos n),Nat.div_eq_of_lt hx,zero_add,
    Nat.mod_eq_of_lt hr]

theorem pair_low (x n r : ℕ) {j : ℕ} (hj : j < n) :
    bitPair (x + volume n * r) j = bitPair x j := by
  obtain ⟨q,he⟩ : volume j * 4 ∣ volume n := by
    unfold volume
    rw [← pow_succ]
    exact pow_dvd_pow 4 hj
  rw [pair_eq,pair_eq,he,mul_assoc,mul_assoc,
    Nat.add_mul_div_left _ _ (volume_pos j),Nat.add_mul_mod_self_left]

private theorem sp {s a b i : ℕ} (h : (spread s a b).testBit i = true) :
    b.testBit i = true ∨ (s ≤ i ∧ a.testBit (i-s) = true) := by
  rw [spread,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.symm

private theorem sel {f : Bool} {b i : ℕ} (h : (selectBit f b).testBit i = true) :
    f = true ∧ b.testBit i = true := by
  cases f <;> simp_all [selectBit]

theorem bit_piece {f n x : ℕ} (h : (shapeBits f (n+1)).testBit x = true) :
    ∃ y r, r < 4 ∧ x = y + volume n * r ∧
      (shapeBits f n).testBit y = true ∧ allowAt f n r = true := by
  rw [shapeBits] at h
  rcases sp h with ha|⟨hb,hb'⟩
  · exact ⟨x,0,by decide,by simp,(sel ha).2,(sel ha).1⟩
  rcases sp hb' with ha|⟨hc,hc'⟩
  · exact ⟨_,1,by decide,by rw [mul_one]; exact (Nat.sub_add_cancel hb).symm,(sel ha).2,(sel ha).1⟩
  rcases sp hc' with ha|⟨hd,hd'⟩
  · exact ⟨x-volume n-volume n,2,by decide,by omega,(sel ha).2,(sel ha).1⟩
  exact ⟨x-volume n-volume n-volume n,3,by decide,by omega,(sel hd').2,(sel hd').1⟩

theorem bit_sound (f n x : ℕ) (h : (shapeBits f n).testBit x = true) :
    x < volume n ∧ ∀ j < n, allowAt f j (bitPair x j) = true := by
  induction n generalizing x with
  | zero =>
    have h0 : x = 0 := by
      rw [shapeBits, show (1:ℕ) = 2^0 by decide,Nat.testBit_two_pow,decide_eq_true_eq] at h
      exact h.symm
    subst x
    simp [volume]
  | succ i ih =>
    obtain ⟨y,r,hr,rfl,hb,ha⟩ := bit_piece h
    obtain ⟨hy,hu⟩ := ih y hb
    refine ⟨?_,?_⟩
    · have e : volume (i+1) = volume i * 4 := pow_succ _ _
      have := Nat.mul_le_mul_left (volume i) (show r ≤ 3 by omega)
      omega
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hr'
      · rwa [pair_last hy hr]
      rw [pair_low _ _ _ hr']
      exact hu j hr'

end Chroma.Board
end

/- BoardApply -/
section
namespace Chroma.Board
variable {P : Board} {i m x : ℕ}

def withCode (P : Board) (i x : ℕ) : Board :=
  { P with span := fun k => bitPair x (dataIx i k) }

theorem cover_sound (m i x : ℕ) (P : Board) (hi : ∀ k < 3 * P.size, dataIx i k < m)
    (l : List Ticket) (h : (cover P i m l).testBit x = true) : (P.withCode i x).Solved := by
  induction l with
  | nil => simp [cover] at h
  | cons t ts ih =>
    rw [cover,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · have ht : approved P i t.c t.r t.flags = true ∧ (shapeBits t.flags m).testBit x = true := by
        cases e : approved P i t.c t.r t.flags <;> simp_all [selectBit]
      have ha := ht.1
      rw [approved,Bool.and_eq_true,everyIndex_iff,everyIndex_iff] at ha
      refine ⟨pickHue t.c,pickHue t.r,fun j hj => (mixB_iff _ _ _).mp (ha.1 j hj),?_⟩
      intro k hk
      have lim : bitPair x (dataIx i k) < 4 := Nat.mod_lt _ (by decide)
      have ee := ha.2 k hk
      unfold edgeBox at ee
      dsimp only at ee
      have hw := (everyIndex_iff _ _).mp ee _ lim
      have ho := (bit_sound t.flags m x ht.2).2 _ (hi k hk)
      rw [ho,Bool.not_true,Bool.false_or] at hw
      exact (fastFit_iff _ _ _ _ _).mp hw
    · exact ih h

theorem omitBits_sound (bad : List ℕ) (h : (omitBits bad).testBit x = true) :
    x ∈ bad := by
  induction bad with
  | nil => simp [omitBits] at h
  | cons a l ih =>
    rw [omitBits,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq] at h
    exact h.elim (fun e => List.mem_cons.mpr (.inl e.symm))
      (fun q => List.mem_cons.mpr (.inr (ih q)))

theorem covers_sound {bad : List ℕ} (ht : ∃ ts, covers P i m bad ts = true)
    (hi : ∀ k < 3 * P.size, dataIx i k < m) {x : ℕ} (hx : x < volume m) :
    (P.withCode i x).Solved ∨ x ∈ bad := by
  obtain ⟨ts,ht⟩ := ht
  rw [covers,beq_iff_eq] at ht
  have h : (cover P i m ts ||| omitBits bad).testBit x = true := by
    rw [ht,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hx
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.imp (cover_sound m i x P hi ts) (omitBits_sound bad)

def fromPairs (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => fromPairs p i + volume i * (p i % 4)

theorem fromPairs_lt (p : ℕ → ℕ) (i : ℕ) : fromPairs p i < volume i := by
  induction i with
  | zero => simp [fromPairs,volume]
  | succ i ih =>
    have he : volume (i+1) = volume i * 4 := pow_succ _ _
    have hh := Nat.mul_le_mul_left (volume i) (show p i % 4 ≤ 3 by omega)
    rw [fromPairs,he]
    omega

theorem fromPairs_apply (p : ℕ → ℕ) (m : ℕ) :
    ∀ j < m, bitPair (fromPairs p m) j = p j % 4 := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro j hj
    rw [fromPairs]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
    · exact pair_last (fromPairs_lt p _) (Nat.mod_lt _ (by decide))
    rw [pair_low _ _ _ hl]
    exact ih j hl

end Chroma.Board
end

/- FrameDelete -/
section
namespace Chroma
open Finset

def stripped (s : Table) (i j x : ℕ) : Finset ℕ :=
  if x = i then (typed s x).erase j else
    if x = j then (typed s x).erase i else typed s x

def AfterCut (s : Table) (i j : ℕ) (c : ℕ → Hue) : Prop :=
  ∀ x < s.length, c x ∉ (stripped s i j x).image c ∧
    ((stripped s i j x).card = 3 → ((stripped s i j x).image c).card = 2)

def Offers (s : Table) (i j : ℕ) (c : ℕ → Hue) : Prop :=
  ((typed s i).erase j).card = 2 →
    (insert (c j) (((typed s i).erase j).image c)).card = 2

def Bare (s : Table) (i j : ℕ) : Prop :=
  (s = kFour) ∨
  (s = tenC ∧ i < 4 ∧ j < 4 ∧ ¬ (2 ≤ i ∧ 2 ≤ j)) ∨
  (s = chainSixteen ∧ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

def DeletedOK (s : Table) (i j : ℕ) : Prop :=
  (∃ c, AfterCut s i j c ∧ (c i = c j ∨ Offers s i j c ∨ Offers s j i c)) ∧
  (Bare s i j ∨ ∃ c, AfterCut s i j c ∧ c i ≠ c j)

end Chroma
end

/- CutRows -/
section
/-! Reflection of homogeneous colouring tests on adjacency lists. -/

namespace Chroma
namespace PaintTest
open Finset

/-- The low pair of bits encodes vertex zero. -/
def unpack (w i : ℕ) : Hue :=
  ⟨(w >>> (2*i)) % 4, Nat.mod_lt _ (by decide)⟩

def two (a b d : Hue) : Bool :=
  if a == b then a != d else a == d || b == d

theorem two_sound {a b d : Hue} (h : two a b d = true) :
    ({a,b,d} : Finset Hue).card = 2 := by
  by_cases e : a = b
  · subst b
    have hd : a ≠ d := by simpa [two] using h
    simp [hd]
  · have hd : a = d ∨ b = d := by simpa [two,e] using h
    rcases hd with rfl | rfl
    · rw [insert_eq_of_mem (show a ∈ ({b,a} : Finset Hue) by simp)]
      simp [Ne.symm e]
    · simp [e]

def row (c : ℕ → Hue) (x : ℕ) : List ℕ → Bool
  | [] => true
  | [a] => c x != c a
  | [a,b] => c x != c a && c x != c b
  | [a,b,d] => c x != c a && c x != c b && c x != c d && two (c a) (c b) (c d)
  | _ => false

theorem row_sound {c : ℕ → Hue} {x : ℕ} {r : List ℕ} :
    row c x r = true → c x ∉ r.toFinset.image c ∧
      (r.toFinset.card = 3 → (r.toFinset.image c).card = 2) := by
  match r with
  | [] => simp
  | [a] => simp [row]
  | [a,b] =>
    intro h
    have hn : c x ≠ c a ∧ c x ≠ c b := by simpa [row] using h
    refine ⟨by simp [hn.1, hn.2],fun he => ?_⟩
    have hle := List.toFinset_card_le [a,b]
    simp only [List.length_cons, List.length_nil] at hle
    omega
  | [a,b,d] =>
    intro h
    simp only [row,Bool.and_eq_true,bne_iff_ne] at h
    obtain ⟨⟨⟨ha,hb⟩,hd⟩,ht⟩ := h
    refine ⟨by simp [ha,hb,hd],fun _ => ?_⟩
    simpa using two_sound ht
  | _ :: _ :: _ :: _ :: _ => simp [row]

def rows (p : ℕ → List ℕ → Bool) (k : ℕ) : Table → Bool
  | [] => true
  | r :: s => p k r && rows p (k+1) s

theorem rows_sound {s : Table} {p : ℕ → List ℕ → Bool} {k : ℕ} (h : rows p k s = true) :
    ∀ i < s.length, p (k+i) (s[i]?.getD []) = true := by
  induction s generalizing k with
  | nil => simp
  | cons r s ih =>
    simp only [rows,Bool.and_eq_true] at h
    obtain ⟨hr,hs⟩ := h
    intro i hi
    cases i with
    | zero => simpa using hr
    | succ i =>
      have he : i < s.length := by simpa using hi
      simpa [Nat.add_assoc,Nat.add_comm 1] using ih hs i he

def trim (i j x : ℕ) (r : List ℕ) : List ℕ :=
  if x = i then r.filter (fun t => t != j) else
  if x = j then r.filter (fun t => t != i) else r

theorem trim_eq (s : Table) (i j x : ℕ) :
    (trim i j x (s[x]?.getD [])).toFinset = stripped s i j x := by
  unfold trim stripped typed
  split_ifs <;> ext v <;> simp [and_comm]

def after (s : Table) (i j w : ℕ) : Bool :=
  rows (fun x r => row (unpack w) x (trim i j x r)) 0 s

theorem after_sound {s : Table} {i j w : ℕ} (h : after s i j w = true) :
    AfterCut s i j (unpack w) := by
  intro x hx
  unfold after at h
  have hr := rows_sound h x hx
  rw [Nat.zero_add] at hr
  rw [← trim_eq]
  exact row_sound hr

def offer (s : Table) (i j w : ℕ) : Bool :=
  let r := s[i]?.getD []
  r.contains j && row (unpack w) i r

theorem offer_sound {s : Table} {i j w : ℕ} (h : offer s i j w = true) :
    Offers s i j (unpack w) := by
  simp only [offer,Bool.and_eq_true] at h
  obtain ⟨ha,hc⟩ := h
  have hj : j ∈ typed s i := by simpa [typed] using ha
  intro htwo
  have hcard : (typed s i).card = 3 := by
    rw [← card_erase_add_one hj, htwo]
  rw [← image_insert, insert_erase hj]
  exact (row_sound hc).2 hcard

end PaintTest
end Chroma
end

/- BorderDef -/
section
/-! Exact boundary patterns for a cut between two shores.
Each port specifies its own colour and the unique other forbidden colour. -/
namespace Chroma
open Finset
abbrev Border (n : ℕ) := Fin n → Hue × Hue

namespace Border
variable {n : ℕ}
def Accepts (p : Border n) (i : Fin n) (t : Hue) : Prop :=
  t ≠ (p i).1 ∧ t ≠ (p i).2

def Good (p : Border n) : Prop := ∀ i, (p i).1 ≠ (p i).2

def Fits (p q : Border n) : Prop :=
  ∀ i, Accepts p i (q i).1 ∧ Accepts q i (p i).1

def Point (p : Border 3) : Prop :=
  ({(p 0).1,(p 1).1,(p 2).1} : Finset Hue).card = 2 ∧ ∃ a, ∀ i, Accepts p i a

def Face (p : Border 3) : Prop :=
  ∃ u : Fin 3 → Hue, Function.Injective u ∧
    ∀ i, Accepts p i (u i) ∧ (p i).1 ∈ Set.range u
end Border

namespace Frame
variable {V : Type} {n : ℕ}

structure Realizes (G : Frame V) (a : Fin n → V) (c : V → Hue) (p : Border n) : Prop where
  proper : G.Proper c
  localize : ∀ x ∈ G.verts, (∀ i, x ≠ a i) → G.Local c x
  good : p.Good
  hue : ∀ i, c (a i) = (p i).1
  test : ∀ i t, G.Front c (a i) t ↔ p.Accepts i t

def Offers (G : Frame V) (a : Fin n → V) (p : Border n) := ∃ c, G.Realizes a c p

def Covers (G : Frame V) (a : Fin n → V) (Q : Border n → Prop) : Prop :=
  ∀ p, p.Good → Q p → ∃ q, G.Offers a q ∧ p.Fits q

structure PortCut [DecidableEq V] (G : Frame V) (S : Finset V) (a b : Fin n → V) : Prop where
  sub : S ⊆ G.verts
  injA : Function.Injective a
  injB : Function.Injective b
  left : ∀ i, a i ∈ S
  right : ∀ i, b i ∈ G.verts \ S
  left3 : ∀ i, (G.nb (a i)).card = 3
  right3 : ∀ i, (G.nb (b i)).card = 3
  adj : ∀ i, b i ∈ G.nb (a i)
  only : ∀ ⦃x y⦄, x ∈ S → y ∈ G.nb x → y ∉ S → ∃ i, x = a i ∧ y = b i

end Frame
end Chroma
end

/- QuadTable -/
section
/-! Four-port shores. Each row contains three hexadecimal digits, the
least significant one first. The digit 15 ends a row of length two. -/
namespace Chroma.QuadSheet

def digit (t j : ℕ) : ℕ := (t >>> (4*j)) % 16

def row (t i : ℕ) : List ℕ :=
  let a := digit t (3*i)
  let b := digit t (3*i+1)
  let d := digit t (3*i+2)
  bif d == 15 then [a,b] else [a,b,d]

def table (n t : ℕ) : Table := (List.range n).map (row t)

theorem length (n t : ℕ) : (table n t).length = n := by simp [table]

theorem at_row {n t i : ℕ} (hi : i < n) :
    typed (table n t) i = (row t i).toFinset := by simp [typed,table,hi]

def f6 : Table := [[1,5],[0,3],[3,4],[1,2,4],[2,3,5],[0,4]]

end Chroma.QuadSheet
end

/- BorderSymm -/
section
/-! Changing the names of the ports and the colours of a border. -/
namespace Chroma.Border
variable {n : ℕ} {p q : Border n}

def reindex (p : Border n) (σ : Equiv.Perm (Fin n)) : Border n := p ∘ σ

def permute (p : Border n) (e : Equiv.Perm Hue) : Border n :=
  fun i => (e (p i).1, e (p i).2)

theorem reindex_symm (p : Border n) (σ : Equiv.Perm (Fin n)) :
    (p.reindex σ).reindex σ.symm = p := by
  funext i
  simp [reindex]

theorem permute_symm (p : Border n) (e : Equiv.Perm Hue) :
    (p.permute e).permute e.symm = p := by
  funext i
  simp [permute]

theorem reindex_permute (p : Border n) (σ : Equiv.Perm (Fin n)) (e : Equiv.Perm Hue) :
    (p.reindex σ).permute e = (p.permute e).reindex σ := rfl

theorem accepts_permute_iff (p : Border n) (e : Equiv.Perm Hue) (i : Fin n) (t : Hue) :
    (p.permute e).Accepts i (e t) ↔ p.Accepts i t :=
  and_congr (not_congr e.injective.eq_iff) (not_congr e.injective.eq_iff)

theorem accepts_reindex_iff (p : Border n) (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : Hue) :
    (p.reindex σ).Accepts i t ↔ p.Accepts (σ i) t := Iff.rfl

theorem Good.permute (h : p.Good) (e : Equiv.Perm Hue) : (p.permute e).Good :=
  fun i => e.injective.ne (h i)

theorem Good.reindex (h : p.Good) (σ : Equiv.Perm (Fin n)) : (p.reindex σ).Good :=
  fun i => h (σ i)

theorem good_permute_iff (p : Border n) (e : Equiv.Perm Hue) :
    (p.permute e).Good ↔ p.Good :=
  ⟨fun h => by simpa only [permute_symm] using h.permute e.symm, fun h => h.permute e⟩

theorem good_reindex_iff (p : Border n) (σ : Equiv.Perm (Fin n)) :
    (p.reindex σ).Good ↔ p.Good :=
  ⟨fun h => by simpa only [reindex_symm] using h.reindex σ.symm, fun h => h.reindex σ⟩

theorem Fits.symm (h : p.Fits q) : q.Fits p := fun i => (h i).symm

theorem Fits.permute (h : p.Fits q) (e : Equiv.Perm Hue) :
    (p.permute e).Fits (q.permute e) := fun i =>
  ⟨(accepts_permute_iff p e i _).mpr (h i).1, (accepts_permute_iff q e i _).mpr (h i).2⟩

theorem Fits.reindex (h : p.Fits q) (σ : Equiv.Perm (Fin n)) :
    (p.reindex σ).Fits (q.reindex σ) := fun i => h (σ i)

theorem fits_permute_iff (p q : Border n) (e : Equiv.Perm Hue) :
    (p.permute e).Fits (q.permute e) ↔ p.Fits q :=
  ⟨fun h => by simpa only [permute_symm] using h.permute e.symm, fun h => h.permute e⟩

theorem fits_reindex_iff (p q : Border n) (σ : Equiv.Perm (Fin n)) :
    (p.reindex σ).Fits (q.reindex σ) ↔ p.Fits q :=
  ⟨fun h => by simpa only [reindex_symm] using h.reindex σ.symm, fun h => h.reindex σ⟩

theorem fits_permute_left_iff (p q : Border n) (e : Equiv.Perm Hue) :
    (p.permute e).Fits q ↔ p.Fits (q.permute e.symm) := by
  rw [← fits_permute_iff (p.permute e) q e.symm, permute_symm]

theorem fits_reindex_left_iff (p q : Border n) (σ : Equiv.Perm (Fin n)) :
    (p.reindex σ).Fits q ↔ p.Fits (q.reindex σ.symm) := by
  rw [← fits_reindex_iff (p.reindex σ) q σ.symm, reindex_symm]

end Chroma.Border
end

/- BorderWord -/
section
namespace Chroma.Border

/-- Two bits per colour, starting with the own and extra forbidden colours
of port zero, then the two colours of port one, then those of port two. -/
def read (w : ℕ) : Border 3 :=
  fun i => (pickHue w (2 * i.val), pickHue w (2 * i.val + 1))

end Chroma.Border
end

/- BorderCut -/
section
/-! Neighbourhoods on the two sides of a matching cut. -/
namespace Chroma.Frame.PortCut
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {n : ℕ} {a b : Fin n → V}

theorem swap (h : G.PortCut S a b) : G.PortCut (G.verts \ S) b a := by
  refine ⟨sdiff_subset, h.injB, h.injA, h.right, ?_, h.right3, h.left3,
    fun i => G.symm (h.adj i), ?_⟩
  · rw [Finset.sdiff_sdiff_eq_self h.sub]
    exact h.left
  · intro x y hx hy hy'
    have hyS : y ∈ S := by
      by_contra hn
      exact hy' (mem_sdiff.mpr ⟨G.sub hy, hn⟩)
    obtain ⟨i, hi⟩ := h.only hyS (G.symm hy) (mem_sdiff.mp hx).2
    exact ⟨i, hi.symm⟩

theorem port_nb (h : G.PortCut S a b) (i : Fin n) :
    G.nb (a i) = insert (b i) ((G.restrict S).nb (a i)) := by
  ext y
  rw [mem_insert, G.restrict_mem]
  constructor
  · intro hy
    by_cases hs : y ∈ S
    · exact .inr ⟨h.left i, hy, hs⟩
    obtain ⟨j, hij, hj⟩ := h.only (h.left i) hy hs
    exact .inl (hj.trans (congrArg b (h.injA hij).symm))
  · rintro (rfl | hn)
    · exact h.adj i
    · exact hn.2.1

theorem port_card (h : G.PortCut S a b) (i : Fin n) :
    ((G.restrict S).nb (a i)).card = 2 := by
  have hn : b i ∉ (G.restrict S).nb (a i) :=
    fun he => (mem_sdiff.mp (h.right i)).2 (G.restrict_mem.mp he).2.2
  have hi := h.left3 i
  rw [h.port_nb i, card_insert_of_notMem hn] at hi
  exact Nat.succ.inj hi

theorem nb_else (h : G.PortCut S a b) {x : V} (hx : x ∈ S) (hne : ∀ i, x ≠ a i) :
    G.nb x = (G.restrict S).nb x := by
  rw [G.restrict_nb hx]
  refine (inter_eq_left.mpr fun y hy => ?_).symm
  by_contra hn
  obtain ⟨i, he, _⟩ := h.only hx hy hn
  exact hne i he

end Chroma.Frame.PortCut
end

/- BorderPlane -/
section
/-! A bit at position w represents the six base-four digits of w.
The planes compare one such digit with the given colour. -/
namespace Chroma.Border

private def ink (p : Border 3) (j : ℕ) : Hue :=
  let z := p ⟨j / 2 % 3, Nat.mod_lt _ (by decide)⟩
  if j % 2 = 0 then z.1 else z.2

def write (p : Border 3) : ℕ := Board.fromPairs (fun j => (ink p j).val) 6

theorem write_lt (p : Border 3) : write p < 4096 :=
  Board.fromPairs_lt (fun j => (ink p j).val) 6

theorem read_write (p : Border 3) : read (write p) = p := by
  have get (j : ℕ) (hj : j < 6) : pickHue (write p) j = ink p j := by
    apply Fin.ext
    exact (Board.fromPairs_apply (fun k => (ink p k).val) 6 j hj).trans
      (Nat.mod_eq_of_lt (ink p j).isLt)
  funext i
  rw [read, get _ (by omega), get _ (by omega)]
  fin_cases i <;> rfl

theorem read_surjective (p : Border 3) : ∃ w < 4096, read w = p :=
  ⟨write p, write_lt p, read_write p⟩

private def layer (s v : ℕ) : ℕ → ℕ
  | 0 => ((1 <<< s) - 1) <<< (s * v)
  | n + 1 =>
    let m := layer s v n
    m ||| (m <<< (s * (4 * 2^n)))

private theorem layer_bit {s v : ℕ} (hs : 0 < s) (hv : v < 4) (n w : ℕ) :
    (layer s v n).testBit w = true ↔ w < s * (4 * 2^n) ∧ w / s % 4 = v := by
  induction n generalizing w with
  | zero =>
    rw [layer, Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, pow_zero, mul_one]
    have hl : s * v ≤ w ↔ v ≤ w / s := by rw [mul_comm, Nat.le_div_iff_mul_le hs]
    have hu : w < s * v + s ↔ w / s < v + 1 := by
      rw [Nat.div_lt_iff_lt_mul hs, add_mul, one_mul, mul_comm]
    have he : w < s * 4 ↔ w / s < 4 := by rw [mul_comm, Nat.div_lt_iff_lt_mul hs]
    constructor
    · intro h
      have hq : w / s = v := by omega
      exact ⟨he.mpr (hq.symm ▸ hv), by rw [hq, Nat.mod_eq_of_lt hv]⟩
    · intro h
      have hq := h.2
      rw [Nat.mod_eq_of_lt (he.mp h.1)] at hq
      omega
  | succ n ih =>
    rw [layer, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ih, ih]
    have he : s * (4 * 2^(n + 1)) = 2 * (s * (4 * 2^n)) := by rw [pow_succ]; ring
    by_cases ht : s * (4 * 2^n) ≤ w
    · have hr : w / s % 4 = (w - s * (4 * 2^n)) / s % 4 := by
        calc
          _ = (w - s * (4 * 2^n) + s * (4 * 2^n)) / s % 4 := by rw [Nat.sub_add_cancel ht]
          _ = _ := by rw [Nat.add_mul_div_left _ _ hs, Nat.add_mul_mod_self_left]
      omega
    · omega

def plane (j v : ℕ) : ℕ :=
  let s := 4^j
  ((((1 <<< 4096) - 1) / ((1 <<< (4*s)) - 1)) * ((1 <<< s) - 1)) <<< (s*v)

private theorem plane_eq : ∀ j : Fin 6, ∀ v : Fin 4,
    plane j.val v.val = layer (4^j.val) v.val (10 - 2*j.val) ∧
    4^j.val * (4 * 2^(10 - 2*j.val)) = 4096 := by decide +kernel

theorem plane_iff {j v w : ℕ} (hj : j < 6) (hv : v < 4) (hw : w < 4096) :
    (plane j v).testBit w = true ↔ bitPair w j = v := by
  obtain ⟨hp, ht⟩ := plane_eq ⟨j, hj⟩ ⟨v, hv⟩
  dsimp only at hp ht
  rw [hp, layer_bit (by positivity) hv, ht, and_iff_right hw, Board.pair_eq]
  rfl

end Chroma.Border
end

/- BorderRealize -/
section
/-! A vertex of degree two forbids its own colour and one further colour. -/
namespace Chroma.Frame
open Finset

private theorem extra_forbidden {x : Hue} {T : Finset Hue} (hx : x ∉ T)
    (hn : T.Nonempty) (hle : T.card ≤ 2) :
    ∃ y, x ≠ y ∧ ∀ t, (x ≠ t ∧ (insert t T).card = 2) ↔ t ≠ x ∧ t ≠ y := by
  by_cases h : T.card = 1
  · obtain ⟨y, rfl⟩ := card_eq_one.mp h
    refine ⟨y, fun e => hx (mem_singleton.mpr e), fun t => ?_⟩
    by_cases ht : t = y
    · subst t
      simp
    · rw [card_insert_of_notMem (show t ∉ ({y} : Finset Hue) from mt mem_singleton.mp ht)]
      simp [ht, ne_comm (a := x)]
  have hpos := card_pos.mpr hn
  have htwo : T.card = 2 := by omega
  have hu : (univ \ insert x T).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hx, htwo]
  obtain ⟨y, hy⟩ := card_eq_one.mp hu
  have mem : ∀ t, t = y ↔ t ≠ x ∧ t ∉ T := by
    intro t
    rw [← mem_singleton, ← hy]
    simp
  refine ⟨y, (mem y |>.mp rfl).1.symm, fun t => ?_⟩
  by_cases ht : t ∈ T
  · have hty : t ≠ y := fun e => ((mem t).mp e).2 ht
    rw [insert_eq_of_mem ht, htwo]
    simp [hty, ne_comm (a := x)]
  · rw [card_insert_of_notMem ht, htwo]
    simp [Ne, mem t, ht]

variable {V : Type} {G : Frame V} {c : V → Hue} {n : ℕ} {a : Fin n → V}

theorem exists_realizes (hp : G.Proper c)
    (hl : ∀ x ∈ G.verts, (∀ i, x ≠ a i) → G.Local c x)
    (hd : ∀ i, (G.nb (a i)).card = 2) : ∃ p, G.Realizes a c p := by
  have each : ∀ i, ∃ y, c (a i) ≠ y ∧ ∀ t,
      G.Front c (a i) t ↔ t ≠ c (a i) ∧ t ≠ y := by
    intro i
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (G.nb (a i)).card by rw [hd]; decide)
    simp only [Front, hd, ite_true]
    exact extra_forbidden (hp.notMem_image _) ⟨c v, mem_image_of_mem c hv⟩
      (card_image_le.trans (hd i).le)
  choose f hf htest using each
  exact ⟨fun i => (c (a i), f i), hp, hl, hf, fun _ => rfl, htest⟩

end Chroma.Frame
end

/- BorderMasks -/
section
/-! Boolean operations on the words representing three-port borders. -/
namespace Chroma.Border

def reject (m : ℕ) : ℕ := ((1 <<< 4096) - 1) ^^^ m

private theorem bit_ones {w n : ℕ} (hw : w < n) :
    (((1 : ℕ) <<< n) - 1).testBit w = true := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact hw

theorem reject_iff {w : ℕ} (hw : w < 4096) (m : ℕ) :
    (reject m).testBit w = true ↔ ¬ m.testBit w = true := by
  rw [reject, Nat.testBit_xor, bit_ones hw]
  cases m.testBit w <;> decide

def anyHue (f : Hue → ℕ) : ℕ := f 0 ||| f 1 ||| f 2 ||| f 3

theorem anyHue_iff (f : Hue → ℕ) (w : ℕ) :
    (anyHue f).testBit w = true ↔ ∃ t, (f t).testBit w = true := by
  simp only [anyHue, Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · rintro ⟨t, ht⟩
    fin_cases t
    · exact .inl (.inl (.inl ht))
    · exact .inl (.inl (.inr ht))
    · exact .inl (.inr ht)
    · exact .inr ht

def allPorts (f : Fin 3 → ℕ) : ℕ := f 0 &&& f 1 &&& f 2

theorem allPorts_iff (f : Fin 3 → ℕ) (w : ℕ) :
    (allPorts f).testBit w = true ↔ ∀ i, (f i).testBit w = true := by
  simp only [allPorts, Nat.testBit_and, Bool.and_eq_true]
  refine ⟨fun h i => ?_, fun h => ⟨⟨h 0, h 1⟩, h 2⟩⟩
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2

theorem plane_hue_iff {j w : ℕ} (hj : j < 6) (hw : w < 4096) (v : Hue) :
    (plane j v.val).testBit w = true ↔ pickHue w j = v :=
  (plane_iff hj v.isLt hw).trans ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

def same (j k : ℕ) : ℕ := anyHue (fun v => plane j v.val &&& plane k v.val)

theorem same_iff {j k w : ℕ} (hj : j < 6) (hk : k < 6) (hw : w < 4096) :
    (same j k).testBit w = true ↔ pickHue w j = pickHue w k := by
  simp only [same, anyHue_iff, Nat.testBit_and, Bool.and_eq_true, plane_hue_iff hj hw,
    plane_hue_iff hk hw]
  exact ⟨fun ⟨_, h, h'⟩ => h.trans h'.symm, fun h => ⟨_, h, rfl⟩⟩

def goodMask : ℕ := allPorts (fun i => reject (same (2*i.val) (2*i.val+1)))

theorem goodMask_iff {w : ℕ} (hw : w < 4096) :
    goodMask.testBit w = true ↔ (read w).Good := by
  rw [goodMask, allPorts_iff]
  refine forall_congr' fun i => ?_
  rw [reject_iff hw, same_iff (by omega) (by omega) hw]
  rfl

def box (i x f : ℕ) : ℕ :=
  reject (plane (2*i) x ||| plane (2*i) f ||| plane (2*i+1) x)

def fitMask (q : Border 3) : ℕ := allPorts (fun i => box i.val (q i).1.val (q i).2.val)

theorem fitMask_iff (q : Border 3) {w : ℕ} (hw : w < 4096) :
    (fitMask q).testBit w = true ↔ (read w).Fits q := by
  rw [fitMask, allPorts_iff]
  refine forall_congr' fun i => ?_
  have hj : 2 * i.val < 6 := by omega
  have hk : 2 * i.val + 1 < 6 := by omega
  simp only [box, reject_iff hw, Nat.testBit_or, Bool.or_eq_true, plane_hue_iff hj hw,
    plane_hue_iff hk hw, not_or, Accepts, read]
  exact ⟨fun ⟨⟨h, f⟩, g⟩ => ⟨⟨Ne.symm h, Ne.symm g⟩, h, f⟩,
    fun ⟨h, g⟩ => ⟨g, h.2.symm⟩⟩

theorem fitMask_sound (q : Border 3) {w : ℕ} (hw : w < 4096)
    (h : (fitMask q).testBit w = true) : (read w).Fits q :=
  (fitMask_iff q hw).mp h

end Chroma.Border
end

/- BorderMove -/
section
/-! Arbitrary colour permutations are available when no mark remains
after inserting the missing neighbours. In all cases one can use the
subgroup fixing the marked colour. -/
namespace Chroma.Frame
open Finset
variable {V : Type} {G : Frame V} {n : ℕ} {a b : Fin n → V}
  {c : V → Hue} {p : Border n} {x : V}

theorem Local.permute_iff (e : Equiv.Perm Hue)
    (hd : (G.nb x).card = 3 ∨ e topHue = topHue) :
    G.Local (e ∘ c) x ↔ G.Local c x := by
  unfold Local
  rw [← image_image]
  split
  · rw [card_image_of_injective _ e.injective]
  · rename_i h
    conv_lhs =>
      rw [Function.comp_apply, ← hd.resolve_left h, ← image_insert, card_image_of_injective _ e.injective]
    exact and_congr (not_congr e.injective.eq_iff) Iff.rfl

theorem Front.permute_iff (e : Equiv.Perm Hue)
    (hd : (G.nb x).card = 2 ∨ e topHue = topHue) (t : Hue) :
    G.Front (e ∘ c) x (e t) ↔ G.Front c x t := by
  unfold Front
  rw [Function.comp_apply, ← image_image]
  refine and_congr (not_congr e.injective.eq_iff) ?_
  split
  · rw [← image_insert, card_image_of_injective _ e.injective]
  · rename_i h
    conv_lhs =>
      rw [← hd.resolve_left h, ← image_insert, ← image_insert, card_image_of_injective _ e.injective]
    exact and_congr (not_congr e.injective.eq_iff) Iff.rfl

theorem Realizes.permute_when (hp : G.Realizes a c p) (e : Equiv.Perm Hue)
    (hd : ∀ i, (G.nb (a i)).card = 2 ∨ e topHue = topHue)
    (hl : ∀ x ∈ G.verts, (∀ i, x ≠ a i) → (G.nb x).card = 3 ∨ e topHue = topHue) :
    G.Realizes a (e ∘ c) (p.permute e) := by
  refine ⟨fun _ _ hy => e.injective.ne (hp.proper hy), fun x hx hn =>
    (Local.permute_iff e (hl x hx hn)).mpr (hp.localize x hx hn), hp.good.permute e,
    fun i => congrArg e (hp.hue i), ?_⟩
  intro i t
  obtain ⟨u, rfl⟩ := e.surjective t
  exact (Front.permute_iff e (hd i) u).trans
    ((hp.test i u).trans (p.accepts_permute_iff e i u).symm)

theorem Realizes.permute (hp : G.Realizes a c p) (e : Equiv.Perm Hue) (he : e topHue = topHue) :
    G.Realizes a (e ∘ c) (p.permute e) :=
  hp.permute_when e (fun _ => .inr he) (fun _ _ _ => .inr he)

theorem Realizes.permute_of_full (hp : G.Realizes a c p) (e : Equiv.Perm Hue)
    (hd : ∀ i, (G.nb (a i)).card = 2)
    (hn : ∀ x ∈ G.verts, (∀ i, x ≠ a i) → (G.nb x).card = 3) :
    G.Realizes a (e ∘ c) (p.permute e) :=
  hp.permute_when e (fun i => .inl (hd i)) (fun x hx he => .inl (hn x hx he))

theorem Offers.permute (hp : G.Offers a p) (e : Equiv.Perm Hue) (he : e topHue = topHue) :
    G.Offers a (p.permute e) := by
  obtain ⟨c, hc⟩ := hp
  exact ⟨_, hc.permute e he⟩

theorem Offers.permute_of_full (hp : G.Offers a p) (e : Equiv.Perm Hue)
    (hd : ∀ i, (G.nb (a i)).card = 2)
    (hn : ∀ x ∈ G.verts, (∀ i, x ≠ a i) → (G.nb x).card = 3) :
    G.Offers a (p.permute e) := by
  obtain ⟨c, hc⟩ := hp
  exact ⟨_, hc.permute_of_full e hd hn⟩

namespace PortCut
variable [DecidableEq V] {S : Finset V}

theorem full_else (h : G.PortCut S a b) (hc : G.Cubic) (x : V)
    (hx : x ∈ (G.restrict S).verts) (hn : ∀ i, x ≠ a i) :
    ((G.restrict S).nb x).card = 3 := by
  rw [← h.nb_else (mem_inter.mp hx).2 hn]
  exact hc x (mem_inter.mp hx).1

theorem realizes_permute (h : G.PortCut S a b) (hc : G.Cubic)
    (hp : (G.restrict S).Realizes a c p) (e : Equiv.Perm Hue) :
    (G.restrict S).Realizes a (e ∘ c) (p.permute e) :=
  hp.permute_of_full e h.port_card (h.full_else hc)

theorem offers_permute (h : G.PortCut S a b) (hc : G.Cubic)
    (hp : (G.restrict S).Offers a p) (e : Equiv.Perm Hue) :
    (G.restrict S).Offers a (p.permute e) :=
  hp.permute_of_full e h.port_card (h.full_else hc)

end PortCut
end Chroma.Frame
end

/- BorderOrbit -/
section
/-! Four-colour permutations on three ordered pairs. Each word denotes
a single border. Bit sets can encode arbitrary families of borders. -/
namespace Chroma.Border.ThreeCut

def colors : List ℕ := [228,180,216,120,156,108,225,177,201,57,141,45,
    210,114,198,54,78,30,147,99,135,39,75,27]

def recolor (k : ℕ) (p : Border 3) : Border 3 :=
  fun i => (pickHue k (p i).1.val, pickHue k (p i).2.val)

private theorem distinct :
    ∀ k ∈ colors, ∀ x y : Hue, pickHue k x.val = pickHue k y.val → x = y := by
  decide +kernel

theorem recolor_perm (k : ℕ) (hk : k ∈ colors) (p : Border 3) :
    ∃ e : Equiv.Perm Hue, recolor k p = p.permute e := by
  let f : Hue → Hue := fun x => pickHue k x.val
  have hi : Function.Injective f := fun x y => distinct k hk x y
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), rfl⟩

def unionBits {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => f x ||| unionBits f xs

theorem unionBits_iff {α : Type} (f : α → ℕ) (xs : List α) (w : ℕ) :
    (unionBits f xs).testBit w = true ↔ ∃ x ∈ xs, (f x).testBit w = true := by
  induction xs with
  | nil => simp [unionBits]
  | cons x xs ih =>
    rw [unionBits, Nat.testBit_or, Bool.or_eq_true, ih]
    simp

def orbit (q : ℕ) : ℕ :=
  unionBits (fun k => 1 <<< write (recolor k (read q))) colors

def contains (s : ℕ) (qs : List ℕ) : Bool :=
  s &&& unionBits orbit qs == s

theorem recover {s w : ℕ} {qs : List ℕ} (hc : contains s qs = true)
    (hw : s.testBit w = true) :
    ∃ q ∈ qs, ∃ e : Equiv.Perm Hue, (read w).permute e = read q := by
  rw [contains, beq_iff_eq] at hc
  have ht : (s &&& unionBits orbit qs).testBit w = true := by rw [hc, hw]
  rw [Nat.testBit_and, Bool.and_eq_true, unionBits_iff] at ht
  obtain ⟨q, hq, h⟩ := ht.2
  rw [orbit, unionBits_iff] at h
  obtain ⟨k, hk, he⟩ := h
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at he
  obtain ⟨e, hp⟩ := recolor_perm k hk (read q)
  refine ⟨q, hq, e.symm, ?_⟩
  rw [← he, read_write, hp, permute_symm]

end Chroma.Border.ThreeCut
end

/- BorderTypes -/
section
/-! Three properties of the colours exposed along a three-edge cut. -/
namespace Chroma.Border

def Middle (p : Border 3) (i : Fin 3) : Prop :=
  ∀ j, j ≠ i → p.Accepts j (p i).1

def Mutual (p : Border 3) (i j : Fin 3) : Prop :=
  p.Accepts i (p j).1 ∧ p.Accepts j (p i).1

def Mono (p : Border 3) : Prop :=
  ∀ i, (p i).1 = (p 0).1

end Chroma.Border
end

/- BorderCases -/
section
/-! A border offered by a shore can satisfy several requirements.
Only inclusion in the relevant masks will be used. -/
namespace Chroma.Border.ThreeCut
variable {w : ℕ}

def permit (i j : Fin 3) : ℕ :=
  reject (same (2*i.val) (2*j.val) ||| same (2*i.val) (2*j.val + 1))

theorem permit_iff (hw : w < 4096) {i j : Fin 3} :
    (permit i j).testBit w = true ↔ (read w).Accepts j (read w i).1 := by
  rw [permit, reject_iff hw, Nat.testBit_or, Bool.or_eq_true, not_or,
    same_iff (by omega) (by omega) hw, same_iff (by omega) (by omega) hw]
  rfl

def middleMask (i : Fin 3) : ℕ :=
  goodMask &&& permit i (i + 1) &&& permit i (i + 2)

def mutualMask (i j : Fin 3) : ℕ :=
  goodMask &&& permit i j &&& permit j i

theorem middle_bit (hw : w < 4096) {i : Fin 3} (hg : (read w).Good)
    (h : (read w).Middle i) : (middleMask i).testBit w = true := by
  have hi : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k := by decide
  rw [middleMask, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
    goodMask_iff hw, permit_iff hw, permit_iff hw]
  exact ⟨⟨hg, h _ (hi i).1⟩, h _ (hi i).2⟩

theorem mutual_bit (hw : w < 4096) {i j : Fin 3} (hg : (read w).Good)
    (h : (read w).Mutual i j) : (mutualMask i j).testBit w = true := by
  rw [mutualMask, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
    goodMask_iff hw, permit_iff hw, permit_iff hw]
  exact ⟨⟨hg, h.2⟩, h.1⟩

/-- Eighteen representatives for each possible middle port. -/
def middles (i : Fin 3) : List ℕ :=
  if i = 0 then [2452,3476,1684,3732,1940,2964,2404,3428,1636,
      3684,1892,2916,2532,3556,1764,3812,2020,3044]
  else if i = 1 then [1060,3108,292,3364,804,1828,1124,3172,356,
      3428,868,1892,1252,3300,484,3556,996,2020]
  else [580,1604,3652,900,1924,2948,532,1556,3604,
      916,1940,2964,804,1828,2852,868,1892,2916]

/-- The order in which to try the middle ports is just for speed. -/
def plans : List (List ℕ × List (Fin 3)) :=
  [([1604,3652,2436,3460,1668,3716,1924,2196,3220,660,2340,1572,3620,
      1828,2852,1124,2148,612,1636,868,1892,1252,2276,740,3812,996],[0,1,2]),
   ([2948,916,2964,2916,2532],[1,0,2]),
   ([3732,3364,3300,3556,2020],[2,0,1]),
   ([3172],[0,2,1]), ([3684],[1,2,0]), ([1764],[2,1,0])]

theorem all_middles : ∀ i, contains (middleMask i) (middles i) = true := by
  decide +kernel

end Chroma.Border.ThreeCut
end

/- QuadGoal -/
section
/-! Outer completion conditions for a four-port shore. -/
namespace Chroma.Border

def PairEdge (p : Border 4) (i j : Fin 4) : Prop :=
  p.Accepts i (p j).1 ∧ p.Accepts j (p i).1

def PairPath (p : Border 4) (i j : Fin 4) : Prop :=
  ∃ t, p.Accepts i t ∧ p.Accepts j t

def end68 (p : Border 4) : Prop := p.PairEdge 0 1 ∧ p.PairEdge 2 3

def end10 (p : Border 4) : Prop := p.PairEdge 0 1 ∧ p.PairPath 2 3

def end12 (p : Border 4) : Prop := p.end10 ∨ (p.PairEdge 0 2 ∧ p.PairPath 1 3)

end Chroma.Border
end

/- TwoPorts -/
section
namespace Chroma

def sixBrace : Table :=
  [[2,3],[2,4],[0,1,5],[0,4,5],[1,3,5],[2,3,4]]

def TwoMark (V : Type) [DecidableEq V] : Prop :=
  ∀ G : Frame V, 3 ≤ G.verts.card → G.Linked 2 → G.P3 → G.holes = 2 →
    G.Filled ∨ G.Has sixBrace

end Chroma
end
