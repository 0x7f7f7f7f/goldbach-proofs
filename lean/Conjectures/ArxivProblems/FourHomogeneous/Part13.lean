import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part03
import Conjectures.ArxivProblems.FourHomogeneous.Part05
import Conjectures.ArxivProblems.FourHomogeneous.Part06

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- FrameLift -/
section
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {s : Table} {f : ℕ → V} {A B : Frame V} {i j : ℕ}

theorem Models.neighbor_iff (m : B.Models s f) (hs : s ∈ badEight)
    (hi : i < s.length) (hj : j < s.length) : f j ∈ B.nb (f i) ↔ j ∈ typed s i := by
  rw [m.nb i hi]
  constructor
  · intro h
    obtain ⟨k,hk,e⟩ := mem_image.mp h
    exact m.inj (eight_well_formed s hs i hi hk) (mem_range.mpr hj) e ▸ hk
  · exact mem_image_of_mem f

theorem Models.chop (m : B.Models s f) (hs : s ∈ badEight)
    (hi : i < s.length) (hj : j < s.length) (a : Adds A B (f i) (f j)) :
    A.nb (f i) = ((typed s i).erase j).image f := by
  rw [a.remove,m.nb i hi]
  ext v
  constructor
  · intro h
    obtain ⟨hne,hv⟩ := mem_erase.mp h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem f (mem_erase.mpr ⟨fun e => hne (congrArg f e),hk⟩)
  · intro h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨hne,hm⟩ := mem_erase.mp hk
    exact mem_erase.mpr ⟨fun e => hne (m.inj (eight_well_formed s hs i hi hm)
      (mem_range.mpr hj) e),mem_image_of_mem f hm⟩

theorem Models.stripped_nb (m : B.Models s f) (hs : s ∈ badEight)
    (hi : i < s.length) (hj : j < s.length) (a : Adds A B (f i) (f j))
    {k : ℕ} (hk : k < s.length) :
    A.nb (f k) = (stripped s i j k).image f := by
  unfold stripped
  split
  · subst k
    exact m.chop hs hi hj a
  split
  · subst k
    exact m.chop hs hj hi a.symm
  · rename_i hn hn'
    have hf : f k ≠ f i := fun e => hn (m.inj (mem_range.mpr hk) (mem_range.mpr hi) e)
    have hg : f k ≠ f j := fun e => hn' (m.inj (mem_range.mpr hk) (mem_range.mpr hj) e)
    rw [← a.other hf hg,m.nb k hk]

theorem Models.after_cut (m : B.Models s f) (hs : s ∈ badEight)
    (hi : i < s.length) (hj : j < s.length) (a : Adds A B (f i) (f j))
    {c : ℕ → Hue} (hc : AfterCut s i j c) :
    ∃ d, A.Valid d ∧ d (f i) = c i ∧ d (f j) = c j ∧
      (Chroma.Offers s i j c → c i ≠ c j → A.Allow d (f i) (d (f j))) ∧
      (Chroma.Offers s j i c → c j ≠ c i → A.Allow d (f j) (d (f i))) := by
  classical
  let d := c ∘ Function.invFunOn f (↑(range s.length) : Set ℕ)
  have dx (k : ℕ) (hk : k < s.length) : d (f k) = c k :=
    congrArg c (m.inj.leftInvOn_invFunOn (mem_range.mpr hk))
  have local_eq (k : ℕ) (hk : k < s.length) (P : Finset ℕ) (sub : P ⊆ typed s k)
      (hn : A.nb (f k) = P.image f) :
      (A.nb (f k)).image d = P.image c ∧ (A.nb (f k)).card = P.card := by
    rw [hn,image_image]
    have sp : P ⊆ range s.length := sub.trans (eight_well_formed s hs k hk)
    exact ⟨image_congr fun r hr => dx r (mem_range.mp (sp hr)),card_image_of_injOn
      (m.inj.mono (show ↑P ⊆ (↑(range s.length) : Set ℕ) from sp))⟩
  have valid (x : V) (hx : x ∈ A.verts) :
      d x ∉ (A.nb x).image d ∧ ((A.nb x).card = 3 → ((A.nb x).image d).card = 2) := by
    rw [← a.verts, m.verts] at hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    have hkn := mem_range.mp hk
    have e := local_eq k hkn (stripped s i j k)
      (by unfold stripped; split_ifs <;> first | exact erase_subset _ _ | exact Subset.rfl)
      (m.stripped_nb hs hi hj a hkn)
    rw [dx k hkn,e.1,e.2]
    exact hc k hkn
  refine ⟨d,⟨?_,fun x hx => (valid x hx).2⟩,dx i hi,dx j hj,?_,?_⟩
  · intro u v hv he
    exact (valid u (A.src hv)).1 (mem_image.mpr ⟨v,hv,he.symm⟩)
  · intro ho he
    have e := local_eq i hi _ (erase_subset j _) (m.chop hs hi hj a)
    unfold Allow
    rw [dx i hi,dx j hj,e.1,e.2]
    exact ⟨he,ho⟩
  · intro ho he
    have e := local_eq j hj _ (erase_subset i _) (m.chop hs hj hi a.symm)
    unfold Allow
    rw [dx i hi,dx j hj,e.1,e.2]
    exact ⟨he,ho⟩

end Chroma.Frame
end

/- FrameDiag -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {x y : V} {A B : Frame V}

def BareEdge (G : Frame V) (x y : V) : Prop :=
  ∃ s ∈ badEight, ∃ (f : ℕ → V) (i j : ℕ), G.Models s f ∧
    i < s.length ∧ j < s.length ∧ j ∈ typed s i ∧ Bare s i j ∧ f i = x ∧ f j = y

theorem Adds.detect (a : Adds A B x y) (h : B.Exceptional) :
    A.Paint ∧ ¬ A.PureBan x y ∧ (A.PureEq x y → B.BareEdge x y) := by
  obtain ⟨s,hs,f,hf⟩ := h
  have hx := a.hx
  have hy := a.hy
  rw [← a.verts, hf.verts] at hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  replace hi := mem_range.mp hi
  replace hj := mem_range.mp hj
  have ha := (hf.neighbor_iff hs hi hj).mp a.edge
  obtain ⟨⟨c,hc,hco⟩,ho⟩ := eight_deleted _ hs _ _ hi hj ha
  obtain ⟨d,hd,di,dj,h₁,h₂⟩ := hf.after_cut hs hi hj a hc
  refine ⟨⟨d,hd⟩,?_,?_⟩
  · intro ht
    obtain ⟨hne,hu,hv⟩ := ht d hd
    rw [di,dj] at hne
    rcases hco with he|he|he
    · exact hne he
    · exact hu (h₁ he hne)
    · exact hv (h₂ he hne.symm)
  · intro he
    rcases ho with hb|⟨c',hc',hn⟩
    · exact ⟨s,hs,f,i,j,hf,hi,hj,ha,hb,rfl,rfl⟩
    obtain ⟨d',hd',i',j',_⟩ := hf.after_cut hs hi hj a hc'
    exact (hn (i'.symm.trans ((he d' hd').trans j'))).elim

theorem Adds.linked (a : Adds A B x y) (h : A.Linked 2) : B.Linked 2 := by
  intro S hs hn
  rw [a.verts] at hs
  exact (h S hs hn).trans (sum_le_sum fun i _ => card_le_card
    (sdiff_subset_sdiff (a.sub i) Subset.rfl))

theorem Least.free_adj (h : A.Least) (hl : A.Linked 2) (hx : x ∈ A.verts)
    (hy : y ∈ A.verts) (hne : x ≠ y) (dx : (A.nb x).card ≤ 2) (dy : (A.nb y).card ≤ 2) :
    y ∈ A.nb x := by
  by_contra hn
  obtain ⟨B,a⟩ := Adds.exists_of_free hx hy hne hn dx dy
  have he := h.reduced (a.linked hl) (.inr ⟨congrArg card a.verts,a.up⟩)
    (fun ⟨c,hc⟩ => h.bad ⟨c,a.restriction hc⟩)
  exact h.bad (a.detect he).1

end Chroma.Frame
end

/- FrameFree -/
section
/-! Degree bounds for a least obstruction with no nontrivial cut of
size at most two. -/

namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {x y : V}

theorem paint_small (G : Frame V) (hs : G.verts.card ≤ 3) : G.Paint := by
  have hn : Fintype.card (↥G.verts) ≤ 4 := by
    rw [Fintype.card_coe]
    omega
  let e : (↥G.verts) ↪ Hue :=
    (Fintype.equivFin (↥G.verts)).toEmbedding.trans (Fin.castLEEmb hn)
  let c := fun x => if hx : x ∈ G.verts then e ⟨x, hx⟩ else 0
  refine ⟨c, ?_, ?_⟩
  · intro x y hxy
    have hne : (⟨x, G.src hxy⟩ : ↥G.verts) ≠ ⟨y, G.sub hxy⟩ :=
      fun he => G.ne hxy (congrArg Subtype.val he)
    simpa only [c, G.src hxy, G.sub hxy, dite_true] using e.injective.ne hne
  · intro x hx he
    have hss : G.nb x ⊂ G.verts :=
      ⟨G.nb_sub x, fun h => G.loop x (h hx)⟩
    have := card_lt_card hss
    omega

theorem Least.size_four (h : G.Least) : 4 ≤ G.verts.card := by
  by_contra hs
  exact h.bad (G.paint_small (by omega))

theorem Linked.degree {k : ℕ} (h : G.Linked k) (hs : 2 ≤ G.verts.card)
    (hx : x ∈ G.verts) : k ≤ (G.nb x).card := by
  have hh : ({x} : Finset V) ⊂ G.verts := by
    refine ⟨singleton_subset_iff.mpr hx, ?_⟩
    intro he
    have hle := card_le_card he
    rw [card_singleton] at hle
    omega
  have hk := h {x} hh (singleton_nonempty _)
  rw [cross, sum_singleton, sdiff_singleton_eq_erase, erase_eq_of_notMem (G.loop x)] at hk
  exact hk

theorem Least.min_two (h : G.Least) (hx : x ∈ G.verts) : 2 ≤ (G.nb x).card :=
  h.linked.degree (le_trans (by decide : 2 ≤ 4) h.size_four) hx

theorem cross_small_pair (G : Frame V) (hxy : y ∈ G.nb x)
    (dx : (G.nb x).card ≤ 2) (dy : (G.nb y).card ≤ 2) :
    G.cross {x, y} ≤ 2 := by
  have hleft : G.nb x \ {x, y} ⊆ (G.nb x).erase y := by
    intro t ht
    obtain ⟨ht, ht'⟩ := mem_sdiff.mp ht
    exact mem_erase.mpr ⟨fun e => ht' (mem_insert_of_mem (mem_singleton.mpr e)), ht⟩
  have hright : G.nb y \ {x, y} ⊆ (G.nb y).erase x := by
    intro t ht
    obtain ⟨ht, ht'⟩ := mem_sdiff.mp ht
    exact mem_erase.mpr ⟨fun e => ht' (mem_insert.mpr (.inl e)), ht⟩
  have hl := card_le_card hleft
  have hr := card_le_card hright
  rw [card_erase_of_mem hxy] at hl
  rw [card_erase_of_mem (G.symm hxy)] at hr
  rw [cross, sum_pair (G.ne hxy)]
  omega

theorem Least.free_unique (h : G.Least) (hdeep : G.Deep)
    (hx : x ∈ G.verts) (hy : y ∈ G.verts)
    (dx : (G.nb x).card ≤ 2) (dy : (G.nb y).card ≤ 2) : x = y := by
  by_contra hne
  have hxy := h.free_adj h.linked hx hy hne dx dy
  have hp : ({x, y} : Finset V) ⊆ G.verts := by
    intro t ht
    rcases mem_insert.mp ht with e | e
    · exact e.symm ▸ hx
    · exact (mem_singleton.mp e).symm ▸ hy
  have hr : 2 ≤ (G.verts \ {x, y}).card := by
    rw [card_sdiff_of_subset hp, card_pair hne]
    have := h.size_four
    omega
  have hk := hdeep _ hp (card_pair hne).ge hr
  exact (by decide : ¬ (3 : ℕ) ≤ 2) (hk.trans (G.cross_small_pair hxy dx dy))

theorem Least.few_holes (h : G.Least) (hdeep : G.Deep) : G.holes ≤ 1 := by
  unfold holes
  by_cases hf : ∃ x ∈ G.verts, (G.nb x).card ≤ 2
  · obtain ⟨x, hx, dx⟩ := hf
    rw [sum_eq_single_of_mem x hx]
    · have := h.min_two hx
      omega
    · intro y hy hne
      have hbig : ¬ (G.nb y).card ≤ 2 := fun dy => hne (h.free_unique hdeep hy hx dy dx)
      omega
  · have he : ∀ x ∈ G.verts, 3 - (G.nb x).card = 0 := by
      intro x hx
      have hbig : ¬ (G.nb x).card ≤ 2 := fun dx => hf ⟨x, hx, dx⟩
      omega
    rw [sum_eq_zero he]
    decide

end Chroma.Frame
end

/- FramePatch -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V]
  {G A B H K : Frame V} {x y z w : V}

/-- A six-vertex piece attached at the endpoints of the original edge. -/
structure Patch (G A : Frame V) (x y : V) (g : ℕ → V) : Prop where
  into : ∀ i < 6, g i ∈ G.verts
  away : ∀ i < 6, g i ∉ A.verts
  inj : Set.InjOn g (↑(range 6) : Set ℕ)
  left : g 0 ∈ G.nb x
  right : g 1 ∈ G.nb y
  links : ∀ i < 6, ∀ j < 6, j ∈ typed capSeven i → g j ∈ G.nb (g i)

theorem BareEdge.swap (h : B.BareEdge x y) : B.BareEdge y x := by
  obtain ⟨s,hs,f,i,j,hf,hi,hj,ha,hb,rfl,rfl⟩ := h
  refine ⟨s,hs,f,j,i,hf,hj,hi,?_,?_,rfl,rfl⟩
  · exact (hf.neighbor_iff hs hj hi).mp (B.symm ((hf.neighbor_iff hs hi hj).mpr ha))
  · unfold Bare at *
    grind only

theorem BareEdge.obstruct {g : ℕ → V} (h : B.BareEdge x y) (a : Adds A B x y)
    (hv : A.verts ⊆ G.verts) (he : ∀ u, A.nb u ⊆ G.nb u) (p : G.Patch A x y g) :
    ¬ G.Clear := by
  obtain ⟨s,hs,f,i,j,hf,hi,hj,ha,hb,rfl,rfl⟩ := h
  obtain ⟨t,ht,q,hq,hbq,hadj⟩ := bare_expand s hs i j hi hj ha hb
  let r := fun u : ℕ => if u < s.length then f u else g (u - s.length)
  have rL (u) (hu : u < s.length) : r u = f u := ite_eq_left hu
  have rR (u) : r (s.length + u) = g u := by
    simp [r]
  have hin (u) (hu : u < s.length) : f u ∈ A.verts := by
    rw [← a.verts,hf.verts]
    exact mem_image_of_mem f (mem_range.mpr hu)
  have hmap : ∀ u < s.length + 6, r u ∈ G.verts := by
    intro u hu
    by_cases hl : u < s.length
    · exact (rL u hl).symm ▸ hv (hin _ hl)
    · have eq : s.length + (u - s.length) = u := by omega
      rw [← eq,rR]
      exact p.into _ (by omega)
  have ir (u v) (hu : u < s.length + 6) (hv : v < s.length + 6)
      (eq : r u = r v) : u = v := by
    unfold r at eq
    split_ifs at eq with e d d
    · exact hf.inj (mem_range.mpr e) (mem_range.mpr d) eq
    · exact (p.away (v - s.length) (by omega) (eq ▸ hin _ e)).elim
    · exact (p.away (u - s.length) (by omega) (eq.symm ▸ hin _ d)).elim
    · have e := p.inj (mem_range.mpr (show u - s.length < 6 by omega))
        (mem_range.mpr (show v - s.length < 6 by omega)) eq
      omega
  have link (u v) (e : ExpandedAdj s i j u v) : r v ∈ G.nb (r u) := by
    rcases e with ⟨hu,hv⟩|⟨k,hk,l,hl,rfl,rfl,he'⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have sub : stripped s i j u ⊆ typed s u := by
        unfold stripped
        split_ifs <;> first | exact erase_subset _ _ | exact Subset.rfl
      have hv' := mem_range.mp (eight_well_formed s hs u hu (sub hv))
      rw [rL _ hu,rL _ hv']
      apply he
      rw [hf.stripped_nb hs hi hj a hu]
      exact mem_image_of_mem _ hv
    · rw [rR,rR]
      exact p.links _ hk _ hl he'
    · rw [rL _ hi,show r s.length = g 0 from rR 0]
      exact p.left
    · rw [rL _ hi,show r s.length = g 0 from rR 0]
      exact G.symm p.left
    · rw [rL _ hj,rR]
      exact p.right
    · rw [rL _ hj,rR]
      exact G.symm p.right
  intro hclear
  apply hclear t ht (r ∘ q)
  refine ⟨?_,?_,?_⟩
  · intro v h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact hmap _ (hbq k (mem_range.mp hk))
  · intro u hu v hv h
    exact hq hu hv (ir _ _ (hbq u (mem_range.mp hu)) (hbq v (mem_range.mp hv)) h)
  · intro u hu v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    exact link _ _ (hadj u hu k hk)

end Chroma.Frame
end

/- FrameJoin -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G A B : Frame V} {x y z w : V}
  {S : Finset V}

theorem Seam.shrinks (h : G.Seam S x y z w) : S.card + 1 < G.verts.card := by
  have hh := card_sdiff_add_card_eq_card h.sub
  have hm : 1 < (G.verts \ S).card := one_lt_card_iff.mpr ⟨z,w,h.zT,h.wT,h.zw⟩
  omega

theorem Seam.safe (h : G.Seam S x y z w) (hg : G.Least) : (G.restrict S).Paint := by
  have hn := h.shrinks
  exact hg.smaller ⟨h.sub,fun e => (Nat.not_le_of_lt (show S.card < G.verts.card by omega))
    (card_le_card e)⟩

theorem Seam.edge_ex (h : G.Seam S x y z w) (hg : G.Least)
    (hn : y ∉ (G.restrict S).nb x)
    (fail : ∀ c : V → Hue, (G.restrict S).Valid c →
      (G.restrict S).Allow c x (c y) → False) :
    ∃ B, Adds (G.restrict S) B x y ∧ B.Exceptional := by
  obtain ⟨B,a,hl⟩ := h.finish_edge hg.linked (fun e =>
    hn (G.restrict_mem.mpr ⟨h.xS,e,h.yS⟩))
  refine ⟨B,a,hg.reduced hl (.inl ?_) ?_⟩
  · rw [a.verts, G.restrict_verts h.sub]
    have := h.shrinks
    omega
  · rintro ⟨c,hc⟩
    exact fail c (a.restriction hc) (a.permit hc)

theorem Seam.not_ban (h : G.Seam S x y z w) (hg : G.Least) :
    ¬ (G.restrict S).PureBan x y := by
  intro ht
  have hn := ht.not_adj (h.safe hg) h.cap_x h.cap_y
  obtain ⟨B,a,he⟩ := h.edge_ex hg hn (fun c hc => (ht c hc).2.1)
  exact (a.detect he).2.1 ht

theorem Seam.eq_bare (h : G.Seam S x y z w) (hg : G.Least)
    (he : (G.restrict S).PureEq x y) :
    ∃ B, Adds (G.restrict S) B x y ∧ B.BareEdge x y := by
  obtain ⟨c,hc⟩ := h.safe hg
  have hn : y ∉ (G.restrict S).nb x := fun e => hc.1 e (he c hc)
  obtain ⟨B,a,hb⟩ := h.edge_ex hg hn (fun d hd hk => hk.1 (he d hd))
  exact ⟨B,a,(a.detect hb).2.2 he⟩

theorem Cone.site {g : ℕ → V} (a : Cone A B z w x)
    (hf : B.Models capSeven g) (e : g 6 = x) :
    (∀ i < 6, g i ∈ A.verts) ∧ Set.InjOn g (↑(range 6) : Set ℕ) ∧
      ∀ i < 6, ∀ j < 6, j ∈ typed capSeven i → g j ∈ A.nb (g i) := by
  have hi (i : ℕ) (h : i < 6) : i < capSeven.length := by
    change i < 7
    omega
  have ne (i : ℕ) (h : i < 6) : g i ≠ x := by
    intro hh
    have hk := hf.inj (mem_range.mpr (hi i h))
      (mem_range.mpr (show 6 < capSeven.length by decide)) (hh.trans e.symm)
    omega
  refine ⟨?_,?_,?_⟩
  · intro i h
    have hmem := hf.copy.verts (mem_image_of_mem g (mem_range.mpr (hi i h)))
    rw [a.verts] at hmem
    exact (mem_insert.mp hmem).resolve_left (ne i h)
  · exact hf.inj.mono (fun i h => mem_range.mpr (hi i (mem_range.mp h)))
  · intro i h j k hm
    have ha := hf.copy.nb i (hi i h) (mem_image_of_mem g hm)
    rw [a.nb] at ha
    exact ha.resolve_right (by
      rintro (⟨eq,_⟩|⟨eq,_⟩)
      · exact ne i h eq
      · exact ne j k eq)

theorem Seam.reject (h : G.Seam S x y z w) (hg : G.Least)
    (he : (G.restrict S).PureEq x y) (ha : (G.restrict (G.verts \ S)).PureApart z w)
    (detect : ∀ {X Y : Frame V} {r s t : V}, Cone X Y r s t →
      X.PureApart r s → ¬ Y.Paint)
    (piece : ∀ {X Y : Frame V} {r s t : V}, Cone X Y r s t → Y.Exceptional →
      ∃ g : ℕ → V, Y.Models capSeven g ∧ g 6 = t ∧
        ((g 0 = r ∧ g 1 = s) ∨ (g 0 = s ∧ g 1 = r))) : False := by
  let T := G.verts \ S
  obtain ⟨F,a,hh⟩ := h.eq_bare hg he
  obtain ⟨H,b,hl⟩ := h.swap.finish_cone hg.linked
  have hn : H.verts.card < G.verts.card := by
    rw [b.verts,card_insert_of_notMem b.fresh,G.restrict_verts h.swap.sub]
    exact h.swap.shrinks
  have exc := hg.reduced hl (.inl hn) (detect b ha)
  obtain ⟨g,hg',e,ho⟩ := piece b exc
  obtain ⟨hu,hj,hk⟩ := b.site hg' e
  have ht (i : ℕ) (hi : i < 6) : g i ∈ T := by
    have hi' := hu i hi
    rw [G.restrict_verts h.swap.sub] at hi'
    exact hi'
  have hi (i : ℕ) (hh : i < 6) := (mem_sdiff.mp (ht i hh)).1
  have hn' (i : ℕ) (hh : i < 6) : g i ∉ (G.restrict S).verts := by
    rw [G.restrict_verts h.sub]
    exact (mem_sdiff.mp (ht i hh)).2
  have he' (i : ℕ) (hi : i < 6) (j : ℕ) (hj : j < 6) (hadj : j ∈ typed capSeven i) :=
    G.restrict_sub T (g i) (hk i hi j hj hadj)
  rcases ho with ⟨l,r⟩|⟨l,r⟩
  · exact hh.obstruct a inter_subset_left (G.restrict_sub S)
      ⟨hi,hn',hj,by rw [l]; exact h.xz,by rw [r]; exact h.yw,he'⟩ hg.clear
  · exact hh.swap.obstruct a.symm inter_subset_left (G.restrict_sub S)
      ⟨hi,hn',hj,by rw [l]; exact h.yw,by rw [r]; exact h.xz,he'⟩ hg.clear

end Chroma.Frame
end

/- FrameDeep -/
section
namespace Chroma
open Finset

namespace Frame
variable {V : Type} [DecidableEq V] {G : Frame V}

theorem Least.deep (h : G.Least) : G.Deep := by
  intro S hs hl hr
  by_contra! h3
  obtain ⟨x,y,z,w,hc⟩ := h.linked.get_seam hs hl hr (by omega)
  have hm := pair_failure (hc.safe h) (hc.swap.safe h) (fun q => h.bad (hc.paint q))
  rcases hm with he | he | ht | ht
  · exact hc.reject h he.1 he.2 Cone.detect Cone.piece
  · have hp := he.2
    have hv : G.verts \ (G.verts \ S) = S := by
      ext a
      simp only [mem_sdiff]
      exact ⟨fun ha => by_contra fun hn => ha.2 ⟨ha.1,hn⟩,
        fun ha => ⟨hs ha,fun hh => hh.2 ha⟩⟩
    rw [← hv] at hp
    exact hc.swap.reject h he.1 hp Cone.detect Cone.piece
  · exact hc.not_ban h ht
  · exact hc.swap.not_ban h ht

theorem Least.structure_step (h : G.Least) :
    4 ≤ G.verts.card ∧ G.Linked 2 ∧ G.Deep ∧ G.holes ≤ 1 := by
  exact ⟨h.size_four,h.linked,h.deep,h.few_holes h.deep⟩

theorem Possible.clear_eight (h : G.Possible) : G.Clear := h.clear eight_impossible

theorem first_obstruction (hc : G.Possible) (hn : ¬ G.Paint) :
    ∃ H : Frame V, H.Least ∧ 4 ≤ H.verts.card ∧ H.Linked 2 ∧ H.Deep ∧ H.holes ≤ 1 := by
  obtain ⟨H,hH⟩ := Least.exists_of_bad hc.clear_eight hn
  exact ⟨H,hH,hH.structure_step⟩

end Frame

theorem four_of_last_case {V : Type} [Fintype V] [DecidableEq V]
    (endgame : ∀ H : Frame V, H.Least → 4 ≤ H.verts.card →
      H.Linked 2 → H.Deep → H.holes ≤ 1 → False)
    (A : SimpleGraph V) [DecidableRel A.Adj] (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2 :=
  Frame.cubic_reduction A h3 eight_impossible
    (fun _ hl => endgame _ hl hl.size_four hl.linked hl.deep (hl.few_holes hl.deep)) h

end Chroma
end

/- FrameHoles -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {z : V}

def minus (G : Frame V) (z : V) : Frame V := G.restrict (G.verts.erase z)

theorem minus_verts (G : Frame V) (z : V) : (G.minus z).verts = G.verts.erase z :=
  G.restrict_verts (erase_subset _ _)

theorem minus_mem {x y : V} : y ∈ (G.minus z).nb x ↔ x ≠ z ∧ y ∈ G.nb x ∧ y ≠ z := by
  rw [minus,restrict_mem]
  simp only [mem_erase]
  exact ⟨fun h => ⟨h.1.1,h.2.1,h.2.2.1⟩,
    fun h => ⟨⟨h.1,G.src h.2.1⟩,h.2.1,h.2.2,G.sub h.2.1⟩⟩

theorem minus_nb (G : Frame V) {x z : V} (h : x ≠ z) :
    (G.minus z).nb x = (G.nb x).erase z := by
  ext y
  rw [minus_mem,mem_erase]
  exact ⟨fun hh => ⟨hh.2.2,hh.2.1⟩, fun hh => ⟨h,hh.2,hh.1⟩⟩

theorem Least.nonfree (h : G.Least) (hz : z ∈ G.verts) (hd : (G.nb z).card = 2)
    {x : V} (hx : x ∈ G.verts) (hne : x ≠ z) : (G.nb x).card = 3 := by
  have he : ¬ (G.nb x).card ≤ 2 := fun e => hne (h.free_unique h.deep hx hz e hd.le)
  have := G.bound x
  omega

theorem Least.minus_holes (h : G.Least) (hz : z ∈ G.verts) (hd : (G.nb z).card = 2) :
    (G.minus z).holes = 2 := by
  have hs : G.verts.erase z ⊆ G.verts := erase_subset _ _
  rw [minus,G.holes_restrict hs,G.boundary_eq]
  have he : G.cross (G.verts.erase z) = 2 := by
    rw [← sdiff_singleton_eq_erase,G.cross_compl (singleton_subset_iff.mpr hz),G.cross_single,hd]
  rw [he,sum_eq_zero]
  · rfl
  · intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    rw [h.nonfree hz hd hx hne]
    decide

theorem Least.minus_basic (h : G.Least) (hz : z ∈ G.verts) (hd : (G.nb z).card = 2) :
    3 ≤ (G.minus z).verts.card ∧ (G.minus z).Linked 2 ∧
      (G.minus z).P3 ∧ (G.minus z).holes = 2 := by
  have hp := h.deep.restrict_p3 (erase_ssubset hz)
  have hn := h.minus_holes hz hd
  refine ⟨?_,hp.linked_two (by change (G.minus z).holes ≤ 3; omega),hp,hn⟩
  rw [G.minus_verts,card_erase_of_mem hz]
  have := h.size_four
  omega

theorem Least.minus_bad (h : G.Least) (hz : z ∈ G.verts) (hd : (G.nb z).card = 2) :
    ¬ (G.minus z).Filled := by
  rintro ⟨c,hc⟩
  let d := fun x => if x = z then topHue else c x
  have eq (x : V) (hx : x ≠ z) : d x = c x := ite_eq_right hx
  have ez : d z = topHue := ite_eq_left rfl
  have tip (x : V) (hx : x ∈ G.verts) (hn : x ≠ z) (he : z ∈ G.nb x) :
      c x ≠ topHue ∧ (insert topHue (((G.minus z).nb x).image c)).card = 2 := by
    have he' : ((G.minus z).nb x).card = 2 := by
      rw [G.minus_nb hn,card_erase_of_mem he,h.nonfree hz hd hx hn]
    have hm := hc.2 x (by rw [G.minus_verts];exact mem_erase.mpr ⟨hn,hx⟩)
    rw [he',ite_eq_right (by decide : (2:ℕ) ≠ 3)] at hm
    exact hm
  apply h.bad
  refine ⟨d,⟨?_,?_⟩⟩
  · intro x y ha
    by_cases nx : x = z
    · subst x
      have ny := (G.ne ha).symm
      rw [ez,eq y ny]
      exact (tip y (G.sub ha) ny (G.symm ha)).1.symm
    by_cases ny : y = z
    · subst y
      rw [ez,eq x nx]
      exact (tip x (G.src ha) nx ha).1
    rw [eq x nx,eq y ny]
    exact hc.1 (minus_mem.mpr ⟨nx,ha,ny⟩)
  · intro x hx hc3
    have hn : x ≠ z := by rintro rfl; omega
    have same : ((G.minus z).nb x).image d = ((G.minus z).nb x).image c :=
      image_congr fun y hy => eq y (minus_mem.mp hy).2.2
    by_cases e : z ∈ G.nb x
    · have split : G.nb x = insert z ((G.minus z).nb x) := by
        rw [G.minus_nb hn, insert_erase e]
      rw [split,image_insert,ez,same]
      exact (tip x hx hn e).2
    · have split : (G.minus z).nb x = G.nb x := by
        rw [G.minus_nb hn,erase_eq_of_notMem e]
      rw [← split,same]
      exact hc.valid.2 x (by rw [G.minus_verts];exact mem_erase.mpr ⟨hn,hx⟩)
        (by rw [split,hc3])

end Chroma.Frame
end

/- FrameCore -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {z : V}

theorem Least.minus_not_brace (h : G.Least) (hz : z ∈ G.verts) (hd : (G.nb z).card = 2) :
    ¬ (G.minus z).Has sixBrace := by
  rintro ⟨f,hf⟩
  have inV (i : ℕ) (hi : i < 6) : f i ∈ G.verts.erase z := by
    rw [← G.minus_verts]
    exact hf.copy.verts (mem_image_of_mem f (mem_range.mpr hi))
  have ends (i : ℕ) (hi : i < 2) : z ∈ G.nb (f i) := by
    obtain ⟨hne,hm⟩ := mem_erase.mp (inV i (by omega))
    by_contra hn
    have he := hf.nb i (show i < 6 by omega)
    rw [G.minus_nb hne,erase_eq_of_notMem hn] at he
    have hac : ∀ i < 2, (typed sixBrace i).card = 2 := by decide
    have bound := card_image_le (f := f) (s := typed sixBrace i)
    rw [← he, h.nonfree hz hd hm hne,hac i hi] at bound
    omega
  let g : ℕ → V := fun i => if i = 6 then z else f i
  have eq6 : g 6 = z := ite_eq_left rfl
  have eq (i : ℕ) (hi : i < 6) : g i = f i := ite_eq_right (by omega)
  have ht : ∀ i < 7, ∀ j ∈ typed capSeven i,
      (i < 6 ∧ j < 6 ∧ j ∈ typed sixBrace i) ∨
      (i < 2 ∧ j = 6) ∨ (i = 6 ∧ j < 2) := by decide +kernel
  apply h.clear capSeven (by simp [badEight]) g
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have h7 : i < 7 := mem_range.mp hi
    by_cases e : i = 6
    · rw [e,eq6]; exact hz
    · have hn : i < 6 := by omega
      rw [eq i hn]
      exact (mem_erase.mp (inV _ hn)).2
  · intro i hi j hj he
    have h7 : i < 7 := mem_range.mp hi
    have h7' : j < 7 := mem_range.mp hj
    unfold g at he
    split_ifs at he with e d d
    · exact e.trans d.symm
    · exact ((mem_erase.mp (inV j (by omega))).1 he.symm).elim
    · exact ((mem_erase.mp (inV i (by omega))).1 he).elim
    · exact hf.inj (mem_range.mpr (show i < 6 by omega)) (mem_range.mpr (show j < 6 by omega)) he
  · intro i hi x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    rcases ht i hi j hj with ⟨a,b,c⟩|⟨a,rfl⟩|⟨rfl,b⟩
    · rw [eq i a,eq j b]
      exact (minus_mem.mp (hf.copy.nb i a (mem_image_of_mem f c))).2.1
    · rw [eq6,eq i (by omega)]
      exact ends i a
    · rw [eq6,eq j (by omega)]
      exact G.symm (ends j b)

theorem Least.cubic (h : G.Least) (kc : TwoMark V) : G.Cubic := by
  intro z hz
  by_contra hn
  have hd : (G.nb z).card = 2 := by
    have := h.min_two hz
    have := G.bound z
    omega
  obtain ⟨a,b,c,d⟩ := h.minus_basic hz hd
  exact (kc _ a b c d).elim (h.minus_bad hz hd) (h.minus_not_brace hz hd)

theorem Least.triple (h : G.Least) (kc : TwoMark V) : G.Linked 3 :=
  h.deep.linked_three (h.cubic kc)

end Chroma.Frame
end

/- FrameEnd -/
section
/-! The only remaining inputs are a marked result for two holes and exclusion
of minimal cubic obstructions. The latter need only be three-edge-connected. -/
namespace Chroma

theorem four_reduce {V : Type} [Fintype V] [DecidableEq V] (two : TwoMark V)
    (lastCase : ∀ H : Frame V, H.Least → H.Cubic → H.Linked 3 → False)
    (A : SimpleGraph V) [DecidableRel A.Adj] (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2 :=
  Frame.cubic_reduction A h3 eight_impossible
    (fun H hH => lastCase H hH (hH.cubic two) (hH.triple two)) h

end Chroma
end

/- BorderSeven -/
section
/-! When a degree-two vertex survives adding a chord, the only possible
exception is the seven-vertex frame. Deleting a chord away from that
vertex and both its neighbours permits three equal port colours. -/
namespace Chroma.Frame
open Finset PaintTest
variable {V : Type} [DecidableEq V] {A B : Frame V} {s : Table} {f : ℕ → V}
    {i j : ℕ} {x y z : V}

theorem Models.lift_after_cut (m : B.Models s f) (hs : s ∈ badEight)
    (hi : i < s.length) (hj : j < s.length) (a : A.Adds B (f i) (f j))
    {c : ℕ → Hue} (hc : AfterCut s i j c) :
    ∃ d, A.Valid d ∧ ∀ k < s.length, d (f k) = c k := by
  let d := c ∘ Function.invFunOn f (↑(range s.length) : Set ℕ)
  have hd (k : ℕ) (hk : k < s.length) : d (f k) = c k :=
    congrArg c (m.inj.leftInvOn_invFunOn (mem_range.mpr hk))
  have row_ok (v : V) (hv : v ∈ A.verts) :
      d v ∉ (A.nb v).image d ∧ ((A.nb v).card = 3 → ((A.nb v).image d).card = 2) := by
    rw [← a.verts, m.verts] at hv
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    replace hk := mem_range.mp hk
    have sub : stripped s i j k ⊆ typed s k := by
      unfold stripped
      split_ifs <;> first | exact erase_subset _ _ | exact Subset.rfl
    have hr := sub.trans (eight_well_formed _ hs k hk)
    have hi' := m.inj.mono (show ↑(stripped s i j k) ⊆ (↑(range s.length) : Set ℕ) from hr)
    have he : (stripped s i j k).image (d ∘ f) = (stripped s i j k).image c :=
      image_congr fun u hu => hd u (mem_range.mp (hr hu))
    rw [hd k hk, m.stripped_nb hs hi hj a hk, image_image, he, card_image_of_injOn hi']
    exact hc k hk
  refine ⟨d, ⟨?_, fun v hv => (row_ok v hv).2⟩, hd⟩
  exact fun _ _ hv he => (row_ok _ (A.src hv)).1 (mem_image.mpr ⟨_, hv, he.symm⟩)

/-- Low bits first. Chords 25, 34, 35 and 45 respectively. -/
private def point_code (i j : ℕ) : ℕ :=
  if min i j = 2 then 10340 else if max i j = 4 then 15312
    else if min i j = 3 then 10640 else 10832

private def point_test (i j : ℕ) : Bool :=
  if j ∈ typed capSeven i ∧ i ≠ 6 ∧ j ≠ 6 ∧ i ∉ typed capSeven 6 ∧ j ∉ typed capSeven 6 then
    let w := point_code i j
    PaintTest.after capSeven i j w && unpack w i == unpack w 6 && unpack w j == unpack w 6
  else true

private theorem point_code_ok : ∀ i < 7, ∀ j < 7, point_test i j = true := by decide +kernel

theorem Adds.mono_of_exceptional (a : A.Adds B x y) (hb : B.Exceptional)
    (hz : z ∈ A.verts) (hx : z ≠ x) (hy : z ≠ y)
    (hd : (A.nb z).card = 2) (hnx : x ∉ A.nb z) (hny : y ∉ A.nb z) :
    ∃ d : V → Hue, A.Valid d ∧ d x = d z ∧ d y = d z := by
  obtain ⟨s, hs, f, hf⟩ := hb
  have vx := a.hx
  have vy := a.hy
  rw [← a.verts, hf.verts] at vx vy hz
  rw [← a.other hx hy] at hd hnx hny
  obtain ⟨i, hi, rfl⟩ := mem_image.mp vx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp vy
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
  replace hi := mem_range.mp hi
  replace hj := mem_range.mp hj
  replace hk := mem_range.mp hk
  rw [hf.nb k hk, hf.copy.card hk (eight_well_formed _ hs)] at hd
  obtain ⟨rfl, rfl, _⟩ := ((eight_sizes s hs).2 k hk).resolve_left (by omega)
  have he := (hf.neighbor_iff hs hi hj).mp a.edge
  have ht := point_code_ok i hi j hj
  unfold point_test at ht
  rw [ite_eq_left ⟨he, fun e => hx (congrArg f e.symm), fun e => hy (congrArg f e.symm),
    mt (hf.neighbor_iff hs hk hi).mpr hnx, mt (hf.neighbor_iff hs hk hj).mpr hny⟩] at ht
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨hc, hi'⟩, hj'⟩ := ht
  obtain ⟨d, hd', hd''⟩ := hf.lift_after_cut hs hi hj a (after_sound hc)
  refine ⟨d, hd', ?_, ?_⟩
  · rw [hd'' i hi, hd'' 6 hk, hi']
  · rw [hd'' j hj, hd'' 6 hk, hj']

end Chroma.Frame
end

/- TriCap -/
section
/-! Keeping the three far endpoints of a cut and making them a triangle.
Every vertex on the retained shore has exactly its original neighbours. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S U : Finset V} {x y : V}

def farTips (G : Frame V) (S : Finset V) := G.cutTips (G.verts \ S)

theorem mem_farTips (G : Frame V) :
    x ∈ G.farTips S ↔ x ∉ S ∧ (G.nb x ∩ S).Nonempty := by
  rw [farTips,G.mem_cutTips,mem_sdiff]
  constructor
  · rintro ⟨⟨_,hx⟩,y,hy⟩
    obtain ⟨hy,he⟩ := mem_sdiff.mp hy
    exact ⟨hx,y,mem_inter.mpr ⟨hy,by_contra fun e => he (mem_sdiff.mpr ⟨G.sub hy,e⟩)⟩⟩
  · rintro ⟨hx,y,hy⟩
    obtain ⟨hy,he⟩ := mem_inter.mp hy
    exact ⟨⟨G.src hy,hx⟩,y,mem_sdiff.mpr ⟨hy,fun e => (mem_sdiff.mp e).2 he⟩⟩

theorem farTips_sub (G : Frame V) (S : Finset V) : G.farTips S ⊆ G.verts \ S :=
  filter_subset _ _

theorem farTips_disjoint (G : Frame V) (S : Finset V) : Disjoint S (G.farTips S) :=
  disjoint_left.mpr fun _ hx he => (G.mem_farTips.mp he).1 hx

theorem farTips_hit (G : Frame V) (hx : x ∈ S) (hy : y ∈ G.nb x) (he : y ∉ S) :
    y ∈ G.farTips S :=
  G.mem_farTips.mpr ⟨he,x,mem_inter.mpr ⟨G.symm hy,hx⟩⟩

theorem farTips_one (G : Frame V) (hs : S ⊆ G.verts) (hc : G.cross S = 3)
    (hp : (G.farTips S).card = 3) (hx : x ∈ G.farTips S) : (G.nb x ∩ S).card = 1 := by
  have hl : ∀ y ∈ G.farTips S, 1 ≤ (G.nb y ∩ S).card :=
    fun _ hy => card_pos.mpr (G.mem_farTips.mp hy).2
  refine le_antisymm ?_ (hl x hx)
  by_contra! hn
  have hlt : (∑ _ ∈ G.farTips S, 1) < ∑ y ∈ G.farTips S, (G.nb y ∩ S).card :=
    sum_lt_sum hl ⟨x,hx,hn⟩
  have he := G.cross_at_receivers hs (G.farTips_sub S) (fun _ _ => G.farTips_hit)
  rw [sum_const,smul_eq_mul,mul_one,hp,← he,hc] at hlt
  exact lt_irrefl _ hlt

theorem Linked.farTips_three (hl : G.Linked 3) (hc : G.Cubic)
    (hs : S ⊆ G.verts) (ht : 2 ≤ (G.verts \ S).card) (hcut : G.cross S = 3) :
    (G.farTips S).card = 3 := by
  have he := (G.cross_compl hs).trans hcut
  exact (G.cutTips_card (hl.three_port_limit hc sdiff_subset ht he)).trans he

structure TriCap (G : Frame V) (S : Finset V) (H : Frame V) : Prop where
  sub : S ⊆ G.verts
  cut : G.cross S = 3
  ports : (G.farTips S).card = 3
  verts : H.verts = S ∪ G.farTips S
  keep : ∀ ⦃x : V⦄, x ∈ S → H.nb x = G.nb x
  tip : ∀ ⦃x : V⦄, x ∈ G.farTips S → H.nb x = (G.nb x ∩ S) ∪ (G.farTips S).erase x

private theorem tri_degree (hs : S ⊆ G.verts) (hc : G.cross S = 3)
    (hp : (G.farTips S).card = 3) (hx : x ∈ G.farTips S) :
    ((G.nb x ∩ S) ∪ (G.farTips S).erase x).card = 3 := by
  have hd : Disjoint (G.nb x ∩ S) ((G.farTips S).erase x) :=
    (G.farTips_disjoint S).mono inter_subset_right (erase_subset x (G.farTips S))
  rw [card_union_of_disjoint hd,G.farTips_one hs hc hp hx,card_erase_of_mem hx,hp]

theorem tri_cap (G : Frame V) (hs : S ⊆ G.verts) (hc : G.cross S = 3)
    (hp : (G.farTips S).card = 3) : ∃ H : Frame V, G.TriCap S H := by
  let T := G.farTips S
  let N := fun x => if x ∈ S then G.nb x else
    if x ∈ T then (G.nb x ∩ S) ∪ T.erase x else ∅
  have keep {x} (hx : x ∈ S) : N x = G.nb x := ite_eq_left hx
  have tip {x} (hx : x ∈ T) : N x = (G.nb x ∩ S) ∪ T.erase x := by
    rw [show N x = _ from ite_eq_right (G.mem_farTips.mp hx).1,ite_eq_left hx]
  have sub : ∀ {x y}, y ∈ N x → y ∈ S ∪ T := by
    intro a b he
    by_cases ha : a ∈ S
    · rw [keep ha] at he
      by_cases hb : b ∈ S
      · exact mem_union.mpr (.inl hb)
      · exact mem_union.mpr (.inr (G.farTips_hit ha he hb))
    by_cases ht : a ∈ T
    · rw [tip ht,mem_union] at he
      exact mem_union.mpr (he.imp (fun h => (mem_inter.mp h).2) (mem_of_mem_erase))
    simp only [N,ha,ht,ite_false,notMem_empty] at he
  have sym : ∀ {x y}, y ∈ N x → x ∈ N y := by
    intro a b he
    by_cases ha : a ∈ S
    · rw [keep ha] at he
      by_cases hb : b ∈ S
      · rw [keep hb]
        exact G.symm he
      rw [tip (G.farTips_hit ha he hb)]
      exact mem_union.mpr (.inl (mem_inter.mpr ⟨G.symm he,ha⟩))
    by_cases ht : a ∈ T
    · rw [tip ht,mem_union] at he
      rcases he with h | h
      · obtain ⟨h,hb⟩ := mem_inter.mp h
        rw [keep hb]
        exact G.symm h
      · obtain ⟨hne,hb⟩ := mem_erase.mp h
        rw [tip hb]
        exact mem_union.mpr (.inr (mem_erase.mpr ⟨hne.symm,ht⟩))
    simp only [N,ha,ht,ite_false,notMem_empty] at he
  have loop (x : V) : x ∉ N x := by
    by_cases ha : x ∈ S
    · rw [keep ha]; exact G.loop x
    by_cases ht : x ∈ T
    · rw [tip ht,mem_union]
      exact fun e => e.elim (fun h => ha (mem_inter.mp h).2) (notMem_erase _ _)
    simp [N,ha,ht]
  have bound (x : V) : (N x).card ≤ 3 := by
    by_cases ha : x ∈ S
    · rw [keep ha]; exact G.bound x
    by_cases ht : x ∈ T
    · rw [tip ht]
      exact (tri_degree hs hc hp ht).le
    simp [N,ha,ht]
  exact ⟨⟨S ∪ T,N,sub,sym,loop,bound⟩,hs,hc,hp,rfl,fun _ => keep,fun _ => tip⟩

namespace TriCap

theorem tip_degree (h : G.TriCap S H) (hx : x ∈ G.farTips S) : (H.nb x).card = 3 := by
  rw [h.tip hx]
  exact tri_degree h.sub h.cut h.ports hx

theorem cubic (h : G.TriCap S H) (hc : G.Cubic) : H.Cubic := by
  intro x hx
  rw [h.verts,mem_union] at hx
  rcases hx with hx | hx
  · rw [h.keep hx,hc x (h.sub hx)]
  · exact h.tip_degree hx

theorem tip_adj (h : G.TriCap S H) (hx : x ∈ G.farTips S) (hy : y ∈ G.farTips S) :
    y ∈ H.nb x ↔ y ≠ x := by
  rw [h.tip hx,mem_union,mem_inter,mem_erase]
  simp only [(G.mem_farTips.mp hy).1,hy,and_false,and_true,false_or]

theorem cross (h : G.TriCap S H) (hu : U ⊆ S) : H.cross U = G.cross U :=
  sum_congr rfl fun _ hx => by rw [h.keep (hu hx)]

theorem card (h : G.TriCap S H) : H.verts.card = S.card + 3 := by
  rw [h.verts,card_union_of_disjoint (G.farTips_disjoint S),h.ports]

theorem smaller (h : G.TriCap S H) (ht : 4 ≤ (G.verts \ S).card) :
    H.verts.card < G.verts.card := by
  rw [h.card]
  have := card_sdiff_add_card_eq_card h.sub
  omega

end TriCap
end Chroma.Frame
end

/- PortCutExists -/
section
/-! Numbering a cut by its outgoing directed edges enumerates both shores
in the same order. The one-edge bounds give injectivity at both ends. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {n : ℕ}
  {a b : Fin n → V}

theorem portCut_of_cross (G : Frame V) (hs : S ⊆ G.verts) (hc : G.cross S = n)
    (h₁ : ∀ x ∈ S, (G.nb x \ S).card ≤ 1)
    (h₂ : ∀ x ∈ G.verts \ S, (G.nb x \ (G.verts \ S)).card ≤ 1)
    (h₃ : ∀ ⦃x y⦄, x ∈ S → y ∈ G.nb x → y ∉ S →
      (G.nb x).card = 3 ∧ (G.nb y).card = 3) :
    ∃ a b : Fin n → V, G.PortCut S a b := by
  let E := S.sigma fun x => G.nb x \ S
  have he : E.card = n := by rw [show E = _ from rfl,card_sigma]; exact hc
  let e : Fin n ≃ ↥E := (Fintype.equivFinOfCardEq ((Fintype.card_coe E).trans he)).symm
  let a := fun i => (e i).val.1
  let b := fun i => (e i).val.2
  have hm (i : Fin n) : a i ∈ S ∧ b i ∈ G.nb (a i) \ S := mem_sigma.mp (e i).property
  have ha (i) : a i ∈ S := (hm i).1
  have adj (i) : b i ∈ G.nb (a i) := (mem_sdiff.mp (hm i).2).1
  have out (i) : b i ∉ S := (mem_sdiff.mp (hm i).2).2
  have hb (i) : b i ∈ G.verts \ S := mem_sdiff.mpr ⟨G.sub (adj i),out i⟩
  have hm' (i) : a i ∈ G.nb (b i) \ (G.verts \ S) :=
    mem_sdiff.mpr ⟨G.symm (adj i),fun h => (mem_sdiff.mp h).2 (ha i)⟩
  have inj {i j} (h : a i = a j) (h' : b i = b j) : i = j := by
    apply e.injective
    apply Subtype.ext
    change (⟨a i,b i⟩ : Σ _ : V, V) = ⟨a j,b j⟩
    rw [h,h']
  refine ⟨a,b,hs,?_,?_,ha,hb,fun i => (h₃ (ha i) (adj i) (out i)).1,
    fun i => (h₃ (ha i) (adj i) (out i)).2,adj,?_⟩
  · intro i j h
    exact inj h (card_le_one.mp (h₁ _ (ha i)) _ (hm i).2 _ (h.symm ▸ (hm j).2))
  · intro i j h
    exact inj (card_le_one.mp (h₂ _ (hb i)) _ (hm' i) _ (h.symm ▸ hm' j)) h
  · intro x y hx hy hy'
    obtain ⟨i,hi⟩ := e.surjective ⟨⟨x,y⟩,mem_sigma.mpr ⟨hx,mem_sdiff.mpr ⟨hy,hy'⟩⟩⟩
    exact ⟨i,by dsimp only [a]; rw [hi],by dsimp only [b]; rw [hi]⟩

theorem Linked.portCut_three (hl : G.Linked 3) (hc : G.Cubic) (hs : S ⊆ G.verts)
    (ha : 2 ≤ S.card) (hb : 2 ≤ (G.verts \ S).card) (he : G.cross S = 3) :
    ∃ a b : Fin 3 → V, G.PortCut S a b :=
  G.portCut_of_cross hs he (hl.three_port_limit hc hs ha he)
    (hl.three_port_limit hc sdiff_subset hb ((G.cross_compl hs).trans he))
    (fun _ _ hx hy _ => ⟨hc _ (hs hx),hc _ (G.sub hy)⟩)

namespace PortCut

theorem cutTips (h : G.PortCut S a b) : G.cutTips S = univ.image a := by
  ext x
  rw [G.mem_cutTips,mem_image]
  constructor
  · rintro ⟨hx,y,hy⟩
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    obtain ⟨i,hi,_⟩ := h.only hx hy hn
    exact ⟨i,mem_univ _,hi.symm⟩
  · rintro ⟨i,_,rfl⟩
    exact ⟨h.left i,b i,mem_sdiff.mpr ⟨h.adj i,(mem_sdiff.mp (h.right i)).2⟩⟩

theorem farTips (h : G.PortCut S a b) : G.farTips S = univ.image b := by
  ext x
  rw [G.mem_farTips,mem_image]
  constructor
  · rintro ⟨hx,y,hy⟩
    obtain ⟨hy,hn⟩ := mem_inter.mp hy
    obtain ⟨i,_,hi⟩ := h.only hn (G.symm hy) hx
    exact ⟨i,mem_univ _,hi.symm⟩
  · rintro ⟨i,_,rfl⟩
    exact ⟨(mem_sdiff.mp (h.right i)).2,a i,mem_inter.mpr ⟨G.symm (h.adj i),h.left i⟩⟩

theorem left_one (h : G.PortCut S a b) : ∀ x ∈ S, (G.nb x \ S).card ≤ 1 := by
  intro x hx
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  obtain ⟨i,hi,rfl⟩ := h.only hx hy hy'
  obtain ⟨j,hj,rfl⟩ := h.only hx hz hz'
  exact congrArg b (h.injA (hi.symm.trans hj))

theorem count (h : G.PortCut S a b) : G.cross S = n := by
  rw [← G.cutTips_card h.left_one,h.cutTips,card_image_of_injective _ h.injA,card_univ,
    Fintype.card_fin]

end PortCut
end Chroma.Frame
end

/- RouteCap -/
section
/-! Contraction of a three-edge cut in a marked frame and its skeleton. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H A : Frame V} {S : Finset V}
  {x y z : V} {l : List V}

namespace Routes
variable {R : G.Routes} {r : H.Routes}

/-- Every edge of a proposed cubic skeleton is realized by an arm, so the
degree bound leaves no further edges. -/
theorem core_of_arms (r : H.Routes) (hc : A.Cubic) (hv : A.verts = H.joints)
    (he : ∀ ⦃a b⦄, b ∈ A.nb a → ∃ m, H.Arm a b m) : r.core = A := by
  have hv' : r.core.verts = A.verts := hv.symm
  have hn : r.core.nb = A.nb := by
    funext a
    by_cases ha : a ∈ A.verts
    · symm
      apply eq_of_subset_of_card_le
      · exact fun _ e => r.core_mem_iff_arm.mpr (he e)
      · rw [hc a ha]
        exact r.core.bound a
    rw [A.nb_eq_empty ha,r.core.nb_eq_empty (fun e => ha (hv' ▸ e))]
  exact (show ∀ B C : Frame V, B.verts = C.verts → B.nb = C.nb → B = C from by
    rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ h₁ h₂
    cases h₁
    cases h₂
    rfl) _ _ hv' hn

structure Capped (R : G.Routes) (S : Finset V) (z : V) {H : Frame V} (r : H.Routes) : Prop where
  kept : G.EdgeCap (R.zone S) z H
  core : R.core.ThreeCap S z r.core
  linked : H.Linked 2
  size : 3 ≤ H.verts.card
  smaller : H.verts.card < G.verts.card
  joints : H.joints = insert z S
  degree : ∀ a ∈ R.zone S, (H.nb a).card = (G.nb a).card

namespace Capped

theorem simple (h : R.Capped S z r) : r.Simple :=
  r.core_cubic_iff.mp h.core.cubic

theorem stable (h : R.Capped S z r) : r.Stable 3 :=
  (r.stable_iff h.simple).mpr h.core.linked

theorem arm (h : R.Capped S z r) (hx : x ∈ S) (hy : y ∈ S) (p : G.Arm x y l) :
    H.Arm x y l :=
  R.copy_arm h.core.sub h.kept.internal h.degree hx hy p

theorem arm_iff (h : R.Capped S z r) (hx : x ∈ S) (hy : y ∈ S) :
    H.Arm x y l ↔ G.Arm x y l := by
  refine ⟨fun p => ?_,h.arm hx hy⟩
  have he := (h.core.internal hx hy).mp (r.core_mem_iff_arm.mpr ⟨l,p⟩)
  obtain ⟨m,q⟩ := R.core_mem_iff_arm.mp he
  rwa [r.arm_unique h.simple p (h.arm hx hy q)]

theorem new_tip (h : R.Capped S z r) : H.nb z = r.core.nb z := by
  rw [h.kept.tip,h.core.tip,R.cutTips_zone h.core.sub]

theorem tip_arm (h : R.Capped S z r) (hx : x ∈ r.core.nb z) : H.Arm z x [] :=
  direct_arm (r.core.src hx) (r.core.sub hx) (h.new_tip.symm ▸ hx)

theorem marked (h : R.Capped S z r) (hx : x ∈ S) (hy : y ∈ S) (p : G.Arm x y l)
    (he : 0 < l.length) : 0 < H.holes := (h.arm hx hy p).has_mark he

theorem count (h : R.Capped S z r) : H.joints.card = S.card + 1 := by
  rw [h.joints,card_insert_of_notMem h.core.fresh]

end Capped

variable (R)

private theorem capped_core (r : H.Routes) (ha : R.core.ThreeCap S z A)
    (h : G.EdgeCap (R.zone S) z H) (hj : H.joints = insert z S)
    (he : ∀ a ∈ R.zone S, (H.nb a).card = (G.nb a).card) : r.core = A := by
  have hv := ha.verts.trans hj.symm
  have hz : z ∈ H.joints := by rw [hj]; exact mem_insert_self _ _
  have direct {u : V} (hu : u ∈ A.nb z) : H.Arm z u [] := by
    have ht : H.nb z = A.nb z := by rw [h.tip,ha.tip,R.cutTips_zone ha.sub]
    exact direct_arm hz (hv ▸ A.sub hu) (ht.symm ▸ hu)
  apply r.core_of_arms ha.cubic hv
  intro x y hxy
  have hx := A.src hxy
  have hy := A.sub hxy
  rw [ha.verts,mem_insert] at hx hy
  rcases hx with rfl | hx
  · exact ⟨[],direct hxy⟩
  rcases hy with rfl | hy
  · exact ⟨_,(direct (A.symm hxy)).reverse⟩
  obtain ⟨m,p⟩ := R.core_mem_iff_arm.mp ((ha.internal hx hy).mp hxy)
  exact ⟨m,R.copy_arm ha.sub h.internal he hx hy p⟩

/-- Replace the far shore and all crossing arms by a single joint joined by
three direct edges. Only the arms entirely inside S are retained. -/
theorem contract_three (hl : G.Linked 2) (ht : R.Stable 3) (hs : S ⊆ G.joints)
    (ha : 2 ≤ S.card) (hb : 2 ≤ (G.joints \ S).card) (hc : R.crossing S = 3)
    (hz : z ∈ G.joints \ S) : ∃ H : Frame V, ∃ r : H.Routes, R.Capped S z r := by
  have hR := R.simple_of_stable ht (by have := card_sdiff_add_card_eq_card hs; omega)
  have hlc := (R.stable_iff hR).mp ht
  have he := (R.core_cross hR hs).trans hc
  obtain ⟨A,hA⟩ := hlc.three_cap (R.core_cubic hR) hs ha he (mem_sdiff.mp hz).2
  have hp : (G.cutTips (R.zone S)).card = 3 := by rw [R.cutTips_zone hs,hA.ports]
  have ht' : G.joints \ S ⊆ G.verts \ R.zone S := fun _ e => R.residue_joint hs e
  have hzt := (mem_sdiff.mp (ht' hz)).2
  obtain ⟨H,h⟩ := G.edge_cap (R.zone_sub hs) hzt hp.le
  have h1 := R.zone_one hR hA
  have hs' : R.zone S ⊂ G.verts := ⟨h.sub,fun e => hzt (e (mem_sdiff.mp (ht' hz)).1)⟩
  have hl' := h.linked_of_single hl hs' h1
  have hn : 3 ≤ H.verts.card := by
    rw [h.card]
    have := card_le_card (show S ⊆ R.zone S from R.zone_in)
    omega
  have hd := fun a ha => h.degree ha (h1 a ha)
  have hj : H.joints = insert z S := by
    ext a
    rw [mem_insert]
    constructor
    · intro ha
      have hm := (mem_filter.mp ha).1
      rw [h.verts,mem_insert] at hm
      rcases hm with rfl | hm
      · exact .inl rfl
      have hj' := mem_joints.mpr ((hd a hm).symm.trans (mem_joints.mp ha))
      exact .inr ((R.zone_joint hs hj').mp hm)
    · rintro (rfl | ha)
      · rw [mem_joints,h.tip,hp]
      rw [mem_joints,hd a (R.zone_in ha),mem_joints.mp (hs ha)]
  obtain ⟨r⟩ := has_routes hl' hn
  have hcore := R.capped_core r hA h hj hd
  exact ⟨H,r,h,hcore.symm ▸ hA,hl',hn,h.smaller (hb.trans (card_le_card ht')),hj,hd⟩

end Routes
end Chroma.Frame
end

/- TriCapLinked -/
section
/-! A cut splitting the replacement triangle can be counted on the side
containing only one of its vertices. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S U : Finset V} {k : ℕ}

namespace TriCap

private theorem linked_side (h : G.TriCap S H) (hl : G.Linked k) (hk : k ≤ 3)
    (hu : U ⊆ H.verts) (hn : U.Nonempty) (hh : (U ∩ G.farTips S).card ≤ 1) :
    k ≤ H.cross U := by
  have left {A : Finset V} (ha : A ⊆ S) (he : A.Nonempty) : k ≤ H.cross A := by
    rw [h.cross ha]
    apply hl A _ he
    refine ⟨ha.trans h.sub,fun e => ?_⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.farTips S).card by rw [h.ports]; decide)
    obtain ⟨hx',hm⟩ := mem_sdiff.mp (G.farTips_sub S hx)
    exact hm (ha (e hx'))
  rw [h.verts] at hu
  rcases (U ∩ G.farTips S).eq_empty_or_nonempty with emp | ⟨x,hx⟩
  · refine left (fun a ha => (mem_union.mp (hu ha)).resolve_right ?_) hn
    exact fun e => notMem_empty a (emp ▸ mem_inter.mpr ⟨ha,e⟩)
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  have he : U.erase x ⊆ S := by
    intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    exact (mem_union.mp (hu ha)).resolve_right fun e =>
      hne (card_le_one.mp hh a (mem_inter.mpr ⟨ha,e⟩) x (mem_inter.mpr ⟨hx,hx'⟩))
  rcases (U.erase x).eq_empty_or_nonempty with hem | he'
  · have eq := insert_erase hx
    rw [hem] at eq
    rw [← eq]
    change k ≤ H.cross {x}
    rw [H.cross_single,h.tip_degree hx']
    exact hk
  have h1 := left he he'
  have h2 : (H.nb x ∩ U.erase x).card ≤ 1 := by
    rw [← G.farTips_one h.sub h.cut h.ports hx']
    apply card_le_card
    intro a ha
    obtain ⟨ha,ha'⟩ := mem_inter.mp ha
    have hm := he ha'
    rw [h.tip hx',mem_union] at ha
    exact ha.resolve_right fun e => (G.mem_farTips.mp (mem_of_mem_erase e)).1 hm
  rw [← h.verts] at hu
  have h3 := H.cross_insert_balance ((erase_subset x U).trans hu) (hu hx) (notMem_erase x U)
  rw [insert_erase hx,h.tip_degree hx'] at h3
  omega

theorem linked (h : G.TriCap S H) (hl : G.Linked k) (hk : k ≤ 3) : H.Linked k := by
  intro U hu hn
  by_cases he : (U ∩ G.farTips S).card ≤ 1
  · exact h.linked_side hl hk hu.1 hn he
  obtain ⟨x,hx,he'⟩ := not_subset.mp hu.2
  rw [← H.cross_compl hu.1]
  refine h.linked_side hl hk sdiff_subset ⟨x,mem_sdiff.mpr ⟨hx,he'⟩⟩ ?_
  have hsub : (H.verts \ U) ∩ G.farTips S ⊆ G.farTips S \ U :=
    fun _ e => mem_sdiff.mpr ⟨(mem_inter.mp e).2,(mem_sdiff.mp (mem_inter.mp e).1).2⟩
  have h1 := card_sdiff_add_card_inter (G.farTips S) U
  rw [h.ports,inter_comm] at h1
  exact (card_le_card hsub).trans (by omega)

end TriCap

theorem Linked.tri_cap (hl : G.Linked 3) (hc : G.Cubic) (hs : S ⊆ G.verts)
    (ht : 2 ≤ (G.verts \ S).card) (hcut : G.cross S = 3) :
    ∃ H : Frame V, G.TriCap S H ∧ H.Cubic ∧ H.Linked 3 := by
  obtain ⟨H,h⟩ := G.tri_cap hs hcut (hl.farTips_three hc hs ht hcut)
  exact ⟨H,h,h.cubic hc,h.linked hl le_rfl⟩

end Chroma.Frame
end

/- RouteTriCap -/
section
/-! Triangle replacement for a marked frame when every arm between the
two shores is direct. The retained shore keeps all original neighbours. -/
namespace Chroma.Frame.Routes
open Finset
variable {V : Type} [DecidableEq V] {G H A : Frame V} {S : Finset V}
  {x y : V} {l : List V} {R : G.Routes} {r : H.Routes}

structure TriCapped (R : G.Routes) (S : Finset V) {H : Frame V} (r : H.Routes) : Prop where
  kept : G.TriCap (R.zone S) H
  core : R.core.TriCap S r.core
  linked : H.Linked 2
  size : 3 ≤ H.verts.card
  smaller : H.verts.card < G.verts.card
  cubic : r.core.Cubic
  triple : r.core.Linked 3
  tips : G.farTips (R.zone S) = R.core.farTips S
  direct : ∀ ⦃x⦄, x ∈ R.core.farTips S → H.nb x = r.core.nb x

namespace TriCapped

theorem joints (h : R.TriCapped S r) : H.joints = S ∪ R.core.farTips S := h.core.verts

theorem count (h : R.TriCapped S r) : H.joints.card = S.card + 3 := h.core.card

theorem simple (h : R.TriCapped S r) : r.Simple := r.core_cubic_iff.mp h.cubic

theorem stable (h : R.TriCapped S r) : r.Stable 3 := (r.stable_iff h.simple).mpr h.triple

theorem arm (h : R.TriCapped S r) (hx : x ∈ S) (hy : y ∈ S) (p : G.Arm x y l) :
    H.Arm x y l :=
  R.copy_arm h.core.sub (fun _ _ ha _ => by rw [h.kept.keep ha])
    (fun _ ha => by rw [h.kept.keep ha]) hx hy p

theorem arm_iff (h : R.TriCapped S r) (hx : x ∈ S) (hy : y ∈ S) :
    H.Arm x y l ↔ G.Arm x y l := by
  refine ⟨fun p => ?_,h.arm hx hy⟩
  have he := r.core_mem_iff_arm.mpr ⟨l,p⟩
  rw [h.core.keep hx] at he
  obtain ⟨m,q⟩ := R.core_mem_iff_arm.mp he
  rwa [r.arm_unique h.simple p (h.arm hx hy q)]

theorem tip_arm (h : R.TriCapped S r) (hx : x ∈ R.core.farTips S) (hy : y ∈ r.core.nb x) :
    H.Arm x y [] :=
  direct_arm (r.core.src hy) (r.core.sub hy) ((h.direct hx).symm ▸ hy)

theorem marked (h : R.TriCapped S r) (hx : x ∈ S) (hy : y ∈ S) (p : G.Arm x y l)
    (he : 0 < l.length) : 0 < H.holes := (h.arm hx hy p).has_mark he

end TriCapped

variable (R)

theorem zone_farTips_direct (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hs : S ⊆ G.joints) (hne : S.Nonempty)
    (hd : ∀ ⦃a b : V⦄ ⦃m : List V⦄, G.Arm a b m → a ∈ S → b ∉ S → m = []) :
    G.farTips (R.zone S) = R.core.farTips S := by
  have he := R.cutTips_zone (S := G.joints \ S) sdiff_subset
  rw [R.zone_compl_direct hl hn hs hne hd] at he
  exact he

private theorem direct_inter (hs : S ⊆ G.joints)
    (hd : ∀ ⦃a b : V⦄ ⦃m : List V⦄, G.Arm a b m → a ∈ S → b ∉ S → m = [])
    (hx : x ∈ R.core.farTips S) : G.nb x ∩ R.zone S = R.core.nb x ∩ S := by
  obtain ⟨hj,hn⟩ := mem_sdiff.mp (R.core.farTips_sub S hx)
  have hx' : x ∉ R.zone S := mt (R.zone_joint hs hj).mp hn
  ext y
  rw [mem_inter,mem_inter]
  constructor
  · rintro ⟨he,hy⟩
    have hy' : y ∈ S := by_contra fun e => hx' (R.zone_inside hs hy e (G.symm he))
    exact ⟨R.core_mem_iff_arm.mpr ⟨[],direct_arm hj (hs hy') he⟩,hy'⟩
  · rintro ⟨he,hy⟩
    obtain ⟨m,p⟩ := R.core_mem_iff_arm.mp (R.core.symm he)
    obtain rfl := hd p hy hn
    exact ⟨G.symm p.head_mem,R.zone_in hy⟩

private theorem triangle_core (r : H.Routes) (ha : R.core.TriCap S A)
    (hc : A.Cubic) (h : G.TriCap (R.zone S) H) (hj : H.joints = S ∪ R.core.farTips S)
    (he : ∀ ⦃u⦄, u ∈ R.core.farTips S → H.nb u = A.nb u) : r.core = A := by
  have hv := ha.verts.trans hj.symm
  have direct {u v : V} (hu : u ∈ R.core.farTips S) (he' : v ∈ A.nb u) : H.Arm u v [] :=
    direct_arm (hv ▸ A.src he') (hv ▸ A.sub he') ((he hu).symm ▸ he')
  apply r.core_of_arms hc hv
  intro u v he'
  have hu := A.src he'
  have hv' := A.sub he'
  rw [ha.verts,mem_union] at hu hv'
  rcases hu with hu | hu
  · rcases hv' with hv' | hv'
    · rw [ha.keep hu] at he'
      obtain ⟨m,p⟩ := R.core_mem_iff_arm.mp he'
      exact ⟨m,R.copy_arm ha.sub (fun _ _ a _ => by rw [h.keep a])
        (fun _ a => by rw [h.keep a]) hu hv' p⟩
    · exact ⟨_,(direct hv' (A.symm he')).reverse⟩
  · exact ⟨[],direct hu he'⟩

theorem contract_triangle_of_size (hl : G.Linked 2) (ht : R.Stable 3) (hs : S ⊆ G.joints)
    (hb : 2 ≤ (G.joints \ S).card) (hn : 4 ≤ (G.verts \ R.zone S).card)
    (hc : R.crossing S = 3)
    (hd : ∀ ⦃a b : V⦄ ⦃m : List V⦄, G.Arm a b m → a ∈ S → b ∉ S → m = []) :
    ∃ H : Frame V, ∃ r : H.Routes, R.TriCapped S r := by
  have hne : S.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,crossing,sum_empty] at hc
    contradiction
  have hR := R.simple_of_stable ht (by
    have := card_pos.mpr hne
    have := card_sdiff_add_card_eq_card hs
    omega)
  have hn' : 3 ≤ G.verts.card :=
    (show 3 ≤ 4 by decide).trans (hn.trans (card_le_card sdiff_subset))
  have hv := R.zone_farTips_direct hl hn' hs hne hd
  obtain ⟨A,ha,hcA,hlA⟩ := ((R.stable_iff hR).mp ht).tri_cap (R.core_cubic hR)
    hs hb ((R.core_cross hR hs).trans hc)
  obtain ⟨H,h⟩ := G.tri_cap (R.zone_sub hs) ((R.zone_cross hs).trans hc)
    (by rw [hv,ha.ports])
  have htip : ∀ ⦃x⦄, x ∈ R.core.farTips S → H.nb x = A.nb x := by
    intro x hx
    rw [h.tip (hv.symm ▸ hx),hv,ha.tip hx,R.direct_inter hs hd hx]
  have hj : H.joints = S ∪ R.core.farTips S := by
    ext x
    rw [mem_union]
    constructor
    · intro hx
      have hp := (mem_filter.mp hx).1
      rw [h.verts,hv,mem_union] at hp
      exact hp.imp_left fun e => (R.zone_joint hs (mem_joints.mpr
        ((congrArg Finset.card (h.keep e)).symm.trans (mem_joints.mp hx)))).mp e
    · rintro (hx | hx)
      · rw [mem_joints,h.keep (R.zone_in hx),mem_joints.mp (hs hx)]
      · exact mem_joints.mpr (h.tip_degree (hv.symm ▸ hx))
  have hl' := h.linked hl (by decide)
  have hsize : 3 ≤ H.verts.card := by rw [h.card]; omega
  obtain ⟨r⟩ := has_routes hl' hsize
  have hcore := R.triangle_core r ha hcA h hj htip
  subst A
  exact ⟨H,r,h,ha,hl',hsize,h.smaller hn,hcA,hlA,hv,htip⟩

theorem contract_triangle (hl : G.Linked 2) (ht : R.Stable 3) (hs : S ⊆ G.joints)
    (hb : 4 ≤ (G.joints \ S).card) (hc : R.crossing S = 3)
    (hd : ∀ ⦃a b : V⦄ ⦃m : List V⦄, G.Arm a b m → a ∈ S → b ∉ S → m = []) :
    ∃ H : Frame V, ∃ r : H.Routes, R.TriCapped S r :=
  R.contract_triangle_of_size hl ht hs (by omega) (hb.trans
    (card_le_card (show G.joints \ S ⊆ G.verts \ R.zone S from
      fun _ hx => R.residue_joint hs hx))) hc hd

end Chroma.Frame.Routes
end

/- RoutePorts -/
section
/-! A direct cut of the skeleton is the same labelled cut of the expanded
zone. In particular the same port indices work for both replacements. -/
namespace Chroma.Frame.Routes
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} (R : G.Routes)
  {S : Finset V} {n : ℕ} {a b : Fin n → V}

theorem portCut_of_direct (h : R.core.PortCut S a b)
    (hd : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → x ∈ S → y ∉ S → l = []) :
    G.PortCut (R.zone S) a b := by
  refine ⟨R.zone_sub h.sub,h.injA,h.injB,fun i => R.zone_in (h.left i),
    fun i => R.residue_joint h.sub (h.right i),fun i => mem_joints.mp (h.sub (h.left i)),
    fun i => mem_joints.mp (mem_sdiff.mp (h.right i)).1,?_,?_⟩
  · intro i
    obtain ⟨l,p⟩ := R.core_mem_iff_arm.mp (h.adj i)
    obtain rfl := hd p (h.left i) (mem_sdiff.mp (h.right i)).2
    exact p.head_mem
  · intro x y hx hy hn
    have hx' : x ∈ S := by_contra fun e => hn (R.zone_inside h.sub hx e hy)
    have hdst := mt (R.zone_touch h.sub hx' hy).mpr hn
    have hj := h.sub hx'
    obtain ⟨i,hi,hi'⟩ := h.only hx' (R.core_mem.mpr ⟨hj,y,hy,rfl⟩) hdst
    have he := R.head hj hy
    rw [hd (R.arm hj hy) hx' hdst,List.headD_nil] at he
    exact ⟨i,hi,he.symm.trans hi'⟩

theorem direct_of_portCut (hs : S ⊆ G.joints) (h : G.PortCut (R.zone S) a b) :
    ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → x ∈ S → y ∉ S → l = [] := by
  intro x y l p hx hy
  have he : l.headD y ∉ R.zone S := by
    intro hm
    have ht := (R.zone_touch hs hx p.head_mem).mp hm
    rw [(R.of_arm p).1] at ht
    exact hy ht
  obtain ⟨i,_,hi⟩ := h.only (R.zone_in hx) p.head_mem he
  cases l with
  | nil => rfl
  | cons v l =>
    have hm := p.degree (List.mem_cons_self ..)
    rw [List.headD_cons] at hi
    rw [hi,h.right3] at hm
    contradiction

theorem core_portCut (hR : R.Simple) (hs : S ⊆ G.joints) (h : G.PortCut (R.zone S) a b) :
    R.core.PortCut S a b := by
  have ha (i) : a i ∈ S :=
    (R.zone_joint hs (mem_joints.mpr (h.left3 i))).mp (h.left i)
  have hb (i) : b i ∈ G.joints \ S :=
    mem_sdiff.mpr ⟨mem_joints.mpr (h.right3 i),
      fun e => (mem_sdiff.mp (h.right i)).2 (R.zone_in e)⟩
  have hc := R.core_cubic hR
  refine ⟨hs,h.injA,h.injB,ha,hb,fun i => hc _ (hs (ha i)),
    fun i => hc _ (mem_sdiff.mp (hb i)).1,?_,?_⟩
  · intro i
    exact R.core_mem_iff_arm.mpr
      ⟨[],direct_arm (hs (ha i)) (mem_sdiff.mp (hb i)).1 (h.adj i)⟩
  · intro x y hx hy hn
    obtain ⟨l,p⟩ := R.core_mem_iff_arm.mp hy
    obtain rfl := R.direct_of_portCut hs h p hx hn
    exact h.only (R.zone_in hx) p.head_mem (mt (R.zone_joint hs p.right_joint).mp hn)

theorem three_ports (ht : R.Stable 3) (hs : S ⊆ G.joints)
    (ha : 2 ≤ S.card) (hb : 2 ≤ (G.joints \ S).card) (hc : R.crossing S = 3)
    (hd : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → x ∈ S → y ∉ S → l = []) :
    ∃ a b : Fin 3 → V, R.core.PortCut S a b ∧ G.PortCut (R.zone S) a b := by
  have hR := R.simple_of_stable ht (by have := card_sdiff_add_card_eq_card hs; omega)
  obtain ⟨a,b,h⟩ := ((R.stable_iff hR).mp ht).portCut_three
    (R.core_cubic hR) hs ha hb ((R.core_cross hR hs).trans hc)
  exact ⟨a,b,h,R.portCut_of_direct h hd⟩

end Chroma.Frame.Routes
end

/- BorderThree -/
section
/-! Exact tests for completing a shore by a point or a triangle. -/
namespace Chroma.Frame.PortCut
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S : Finset V}
    {a b : Fin 3 → V} {z : V} {c : V → Hue} {p : Border 3}

private theorem marked_of_parts
    (hs : ∀ x ∈ S, H.Local c x ∧ ∀ y ∈ H.nb x, c x ≠ c y)
    (hr : ∀ x ∈ H.verts, x ∉ S → H.Local c x ∧ ∀ y ∈ H.nb x, c x ≠ c y) :
    H.Marked c := by
  have hall (x : V) (hx : x ∈ H.verts) : H.Local c x ∧ ∀ y ∈ H.nb x, c x ≠ c y :=
    if h : x ∈ S then hs x h else hr x hx h
  exact ⟨fun x y hy => (hall x (H.src hy)).2 y hy, fun x hx => (hall x hx).1⟩

theorem edge_shore (h : G.PortCut S a b) (e : G.EdgeCap S z H) :
    H.Shore (G.restrict S) a (fun _ => z) := by
  refine ⟨?_, h.shore.left, fun _ hz => e.fresh (mem_inter.mp hz).2, h.port_card, ?_, ?_⟩
  · rw [G.restrict_verts h.sub, e.verts]
    exact subset_insert _ _
  · intro i
    have hi : a i ∈ G.cutTips S := h.cutTips.symm ▸ mem_image_of_mem a (mem_univ i)
    rw [e.nb (h.left i), ite_eq_left hi, G.restrict_nb (h.left i)]
  · intro x hx hn
    have ht : x ∉ G.cutTips S := by
      rw [h.cutTips]
      rintro hm
      obtain ⟨i, _, hi⟩ := mem_image.mp hm
      exact hn i hi.symm
    rw [e.nb (mem_inter.mp hx).2, ite_eq_right ht, G.restrict_nb (mem_inter.mp hx).2]

private theorem edge_local_iff (h : G.PortCut S a b) (e : G.EdgeCap S z H)
    (ha : ∀ i, c (a i) = (p i).1) :
    H.Local c z ↔ ({(p 0).1, (p 1).1, (p 2).1} : Finset Hue).card = 2 := by
  have ht : (H.nb z).card = 3 := by
    rw [e.tip, h.cutTips, card_image_of_injective _ h.injA, card_univ, Fintype.card_fin]
  unfold Local
  rw [ite_eq_left ht, e.tip, h.cutTips, image_image,
    show (univ : Finset (Fin 3)) = {0,1,2} by decide, image_insert, image_insert, image_singleton]
  simp only [Function.comp_apply, ha]

theorem edge_filled_iff (h : G.PortCut S a b) (e : G.EdgeCap S z H) :
    H.Filled ↔ ∃ p, (G.restrict S).Offers a p ∧ p.Point := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨p, hp, ha⟩ := (h.edge_shore e).extract hc
    have hv : z ∈ H.verts := e.verts.symm ▸ mem_insert_self _ _
    exact ⟨p, ⟨c, hp⟩, (h.edge_local_iff e hp.hue).mp (hc.2 z hv), c z, ha⟩
  · rintro ⟨p, ⟨c, hp⟩, hx, t, ha⟩
    let d := fun x => if x ∈ S then c x else t
    have he : ∀ x ∈ (G.restrict S).verts, d x = c x :=
      fun _ h' => ite_eq_left (mem_inter.mp h').2
    have hz : d z = t := ite_eq_right e.fresh
    have hd (i) : d (a i) = (p i).1 := (he _ (h.shore.left i)).trans (hp.hue i)
    have hh : ∀ i, p.Accepts i (d z) := by rw [hz]; exact ha
    refine ⟨d, marked_of_parts ((h.edge_shore e).install hp he hh) ?_⟩
    intro x hv hr
    rw [G.restrict_verts h.sub] at hr
    rw [e.verts, mem_insert] at hv
    obtain rfl := hv.resolve_right hr
    refine ⟨(h.edge_local_iff e hd).mpr hx, fun y hy => ?_⟩
    rw [e.tip, h.cutTips, mem_image] at hy
    obtain ⟨i, _, rfl⟩ := hy
    rw [hd]
    exact (hh i).1

theorem tri_shore (h : G.PortCut S a b) (e : G.TriCap S H) :
    H.Shore (G.restrict S) a b := by
  refine ⟨?_, h.shore.left, h.shore.right, h.port_card, ?_, ?_⟩
  · rw [G.restrict_verts h.sub, e.verts]
    exact subset_union_left
  · intro i
    rw [e.keep (h.left i), h.port_nb i]
  · intro x hx hn
    rw [e.keep (mem_inter.mp hx).2, h.nb_else (mem_inter.mp hx).2 hn]

private theorem far_mem (h : G.PortCut S a b) (i : Fin 3) : b i ∈ G.farTips S :=
  h.farTips.symm ▸ mem_image_of_mem b (mem_univ i)

theorem tri_nb (h : G.PortCut S a b) (e : G.TriCap S H) (i : Fin 3) :
    H.nb (b i) = insert (a i) ((univ.erase i).image b) := by
  have hi : G.nb (b i) ∩ S = {a i} := by
    obtain ⟨v, hv⟩ := card_eq_one.mp (G.farTips_one h.sub e.cut e.ports (h.far_mem i))
    have hm : a i ∈ G.nb (b i) ∩ S := mem_inter.mpr ⟨G.symm (h.adj i), h.left i⟩
    rw [hv, mem_singleton] at hm
    rw [hm, hv]
  have he : (univ.image b).erase (b i) = (univ.erase i).image b := by
    ext x
    rw [mem_erase, mem_image, mem_image]
    constructor
    · rintro ⟨hn, j, hj, rfl⟩
      exact ⟨j, mem_erase.mpr ⟨fun e' => hn (congrArg b e'), hj⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨fun e' => (mem_erase.mp hj).1 (h.injB e'), j, mem_univ _, rfl⟩
  rw [e.tip (h.far_mem i), hi, h.farTips, he, singleton_union]

private theorem tri_local_iff (h : G.PortCut S a b) (e : G.TriCap S H)
    (hi : Function.Injective (c ∘ b)) (i : Fin 3) (hn : c (a i) ≠ c (b i)) :
    H.Local c (b i) ↔ c (a i) ∈ Set.range (c ∘ b) := by
  let T := (univ.erase i).image (c ∘ b)
  have ht : T.card = 2 := by
    rw [show T = _ from rfl, card_image_of_injective _ hi, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
  have hm : c (a i) ∈ T ↔ c (a i) ∈ Set.range (c ∘ b) := by
    constructor
    · intro hx
      obtain ⟨j, _, hj⟩ := mem_image.mp hx
      exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      have he : j ≠ i := by rintro rfl; exact hn hj.symm
      exact mem_image.mpr ⟨j, mem_erase.mpr ⟨he, mem_univ j⟩, hj⟩
  unfold Local
  rw [ite_eq_left (e.tip_degree (h.far_mem i)), h.tri_nb e i, image_insert, image_image, ← hm]
  by_cases hx : c (a i) ∈ T
  · rw [insert_eq_of_mem hx, ht]
    exact iff_of_true rfl hx
  · rw [card_insert_of_notMem hx, ht]
    exact iff_of_false (by decide) hx

theorem tri_filled_iff (h : G.PortCut S a b) (e : G.TriCap S H) :
    H.Filled ↔ ∃ p, (G.restrict S).Offers a p ∧ p.Face := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨p, hp, ha⟩ := (h.tri_shore e).extract hc
    have hi : Function.Injective (c ∘ b) := by
      intro i j hij
      by_contra hn
      exact hc.1 ((e.tip_adj (h.far_mem i) (h.far_mem j)).mpr
        (fun e' => hn (h.injB e'.symm))) hij
    refine ⟨p, ⟨c, hp⟩, c ∘ b, hi, fun i => ⟨ha i, ?_⟩⟩
    have hn : c (a i) ≠ c (b i) := by rw [hp.hue]; exact (ha i).1.symm
    have hv : b i ∈ H.verts := e.verts.symm ▸ mem_union_right _ (h.far_mem i)
    rw [← hp.hue]
    exact (h.tri_local_iff e hi i hn).mp (hc.2 _ hv)
  · rintro ⟨p, ⟨c, hp⟩, u, hu, ha⟩
    let d := fun x => if x ∈ S then c x else u (Function.invFun b x)
    have he : ∀ x ∈ (G.restrict S).verts, d x = c x :=
      fun _ h' => ite_eq_left (mem_inter.mp h').2
    have hd (i) : d (a i) = (p i).1 := (he _ (h.shore.left i)).trans (hp.hue i)
    have hb (i) : d (b i) = u i := by
      unfold d
      rw [ite_eq_right (mem_sdiff.mp (h.right i)).2, Function.leftInverse_invFun h.injB i]
    have hu' : d ∘ b = u := funext hb
    have hi : Function.Injective (d ∘ b) := hu'.symm ▸ hu
    have ht (i) : p.Accepts i (d (b i)) := by rw [hb]; exact (ha i).1
    refine ⟨d, marked_of_parts ((h.tri_shore e).install hp he ht) ?_⟩
    intro x hv hr
    rw [G.restrict_verts h.sub] at hr
    rw [e.verts, mem_union, h.farTips] at hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hv.resolve_left hr)
    have hn : d (a i) ≠ d (b i) := by rw [hd]; exact (ht i).1.symm
    refine ⟨(h.tri_local_iff e hi i hn).mpr ?_, fun y hy => ?_⟩
    · rw [hd, hu']
      exact (ha i).2
    · rw [h.tri_nb e i, mem_insert, mem_image] at hy
      rcases hy with rfl | ⟨j, hj, rfl⟩
      · exact hn.symm
      · exact fun he' => (mem_erase.mp hj).1 (hi he'.symm)

end Chroma.Frame.PortCut
end

/- BorderPoint -/
section
/-! Deleting a point coloured like a virtual neighbour gives a marked shore.
A cubic completion allows the colour of that point to be chosen freely. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S : Finset V}
    {a b : Fin 3 → V} {z : V} {c : V → Hue}

theorem EdgeCap.marked_restrict (e : G.EdgeCap S z H) (h : H.Marked c)
    (hz : c z = topHue) : (G.restrict S).Marked c := by
  refine ⟨?_, fun x hx => ?_⟩
  · intro x y hy
    obtain ⟨hx, hm, hs⟩ := G.restrict_mem.mp hy
    exact h.1 ((e.internal hx hs).mpr hm)
  · have hs := (mem_inter.mp hx).2
    have hm := h.2 x (e.verts.symm ▸ mem_insert_of_mem hs)
    rw [G.restrict_nb hs]
    by_cases ht : x ∈ G.cutTips S
    · have hd := H.bound x
      have hf : z ∉ G.nb x ∩ S := fun he => e.fresh (mem_inter.mp he).2
      rw [e.nb hs, ite_eq_left ht, card_insert_of_notMem hf] at hd hm
      rw [image_insert, hz] at hm
      rw [ite_eq_right (show (G.nb x ∩ S).card ≠ 3 by omega)]
      split at hm
      · have hn := h.1 ((e.rim hs).mpr (G.mem_cutTips.mp ht).2)
        exact ⟨hz ▸ hn, hm⟩
      · rw [insert_idem] at hm
        exact hm
    · rw [e.nb hs, ite_eq_right ht] at hm
      exact hm

theorem EdgeCap.filled_restrict (e : G.EdgeCap S z H) (hc : H.Cubic) (h : H.Paint) :
    (G.restrict S).Filled := by
  obtain ⟨c, hp⟩ := h
  let d := Equiv.swap (c z) topHue ∘ c
  have hd : H.Valid d := hp.permute _
  refine ⟨d, e.marked_restrict ⟨hd.1, fun x hx => ?_⟩ (Equiv.swap_apply_left _ _)⟩
  rw [ite_eq_left (hc x hx)]
  exact hd.2 _ hx (hc x hx)

theorem ThreeCap.filled_restrict (e : G.ThreeCap S z H) (h : H.Paint) :
    (G.restrict S).Filled := e.toEdgeCap.filled_restrict e.cubic h

theorem PortCut.edge_cubic (h : G.PortCut S a b) (e : G.EdgeCap S z H)
    (hc : G.Cubic) : H.Cubic := by
  intro x hx
  rw [e.verts, mem_insert] at hx
  rcases hx with rfl | hx
  · rw [e.tip, h.cutTips, card_image_of_injective _ h.injA, card_univ, Fintype.card_fin]
  · rw [e.degree hx (h.left_one _ hx), hc x (h.sub hx)]

end Chroma.Frame
end
