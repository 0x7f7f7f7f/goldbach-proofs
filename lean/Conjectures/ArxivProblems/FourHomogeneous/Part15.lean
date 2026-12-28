import Conjectures.ArxivProblems.FourHomogeneous.Part02
import Conjectures.ArxivProblems.FourHomogeneous.Part03
import Conjectures.ArxivProblems.FourHomogeneous.Part04
import Conjectures.ArxivProblems.FourHomogeneous.Part05
import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part09
import Conjectures.ArxivProblems.FourHomogeneous.Part10
import Conjectures.ArxivProblems.FourHomogeneous.Part11
import Conjectures.ArxivProblems.FourHomogeneous.Part12
import Conjectures.ArxivProblems.FourHomogeneous.Part13

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- PlanPalette -/
section
namespace Chroma.PortAtlas.Survey

/-- The selected words depend only on the set of table vertices receiving
zero, so several port lists can share them. -/
def offers (mask : ℕ) : List Ink → List ℕ
  | [] => []
  | w :: ws => bif w.fits mask then w.word :: offers mask ws else offers mask ws

def readWords (p : List ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => (1 <<< project (bitPair w) p) |||
      (1 <<< project (fun i => 2 * bitPair w i) p) ||| readWords p ws

theorem readWords_offers (p : List ℕ) (mask : ℕ) (ws : List Ink) :
    readWords p (offers mask ws) = palette p mask ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => cases he : w.fits mask <;> simp [offers,he,readWords,palette,ih]

def lookup (p : List ℕ) (ws : List Ink) : ℕ → ℕ
  | 0 => readWords p (offers 0 ws)
  | n+1 => readWords p (offers (n+1) ws)

theorem lookup_eq (p : List ℕ) (ws : List Ink) (mask : ℕ) :
    lookup p ws mask = palette p mask ws := by
  cases mask <;> exact readWords_offers _ _ _

def loss (ws : List Ink) (p : List ℕ) (l : Plan) : ℕ :=
  missing l.block l.states (marks l.b).length
    (fun a => lookup p ws (activeMask p a)) (l.cells l.matrix)

end Chroma.PortAtlas.Survey
end

/- PlanSweep -/
section
namespace Chroma.PortAtlas
namespace Survey

def flag (l : Plan) (m : ℕ) := l.block * l.states - 1 + l.block * l.states * m

def passes (r d : ℕ) (a : Atlas) (ws : List Ink) (p : List ℕ) (l : Plan) : Bool :=
  let y := loss ws p l
  (p.length == l.r) && ((y == 0) ||
    ((r == 4) && (d == 1) && (a.s == aT2x2.s) && (a.slots == aT2x2.slots) &&
      (a.required == aT2x2.required) && (p == [2,3,4,5]) &&
      (List.range (marks l.b).length).all fun m =>
        !(y.testBit (flag l m)) || decide ((l,m) ∈ barePlans)))

def sweep (r d : ℕ) (ls : List Plan) : Bool :=
  charts.all fun ⟨a,ws⟩ =>
    (a.choices r d).all fun p => ls.all (passes r d a ws p)

theorem sweep_join {r d : ℕ} {ls : List Plan} (n : ℕ)
    (h : sweep r d (ls.take n) = true) (h' : sweep r d (ls.drop n) = true) :
    sweep r d ls = true := by
  simp only [sweep,List.all_eq_true] at *
  intro x hx p hp l hl
  have hs : l ∈ ls.take n ++ ls.drop n := by rw [List.take_append_drop]; exact hl
  rcases List.mem_append.mp hs with ht|ht
  · exact h x hx p hp l ht
  · exact h' x hx p hp l ht

theorem sweep_sound {r d m : ℕ} {a : Atlas} {ws : List Ink} {p : List ℕ} {l : Plan}
    {ls : List Plan} (hc : sweep r d ls = true)
    (ha : (a,ws) ∈ charts) (hp : p ∈ a.choices r d)
    (hl : l ∈ ls) (hm : m < (marks l.b).length) :
    p.length = l.r ∧
      ((loss ws p l).testBit (flag l m) = false ∨
       r = 4 ∧ d = 1 ∧ a = aT2x2 ∧ p = [2,3,4,5] ∧ (l,m) ∈ barePlans) := by
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hc (a,ws) ha) p hp) l hl
  change passes r d a ws p l = true at h
  simp only [passes,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  refine ⟨h.1,?_⟩
  rcases h.2 with he|⟨⟨⟨⟨⟨⟨hr,hd⟩,hs⟩,hu⟩,ht⟩,he⟩,hj⟩
  · simp [he]
  have hj' := List.all_eq_true.mp hj m (List.mem_range.mpr hm)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hj'
  have heq : a = aT2x2 := by
    cases a
    dsimp only at hs hu ht
    rw [hs,hu,ht]
  exact hj'.imp_right fun hbare => ⟨hr,hd,heq,he,hbare⟩

end Survey
end Chroma.PortAtlas
end

/- PlanFive -/
section
namespace Chroma.PortAtlas.Survey

private theorem first5 : sweep 5 1 (plans51.take 30) = true := by decide +kernel

private theorem last5 : sweep 5 1 (plans51.drop 30) = true := by decide +kernel

theorem audit51 : sweep 5 1 plans51 = true :=
  sweep_join 30 first5 last5

end Chroma.PortAtlas.Survey
end

/- PlanSix -/
section
namespace Chroma.PortAtlas.Survey

private theorem first6 : sweep 6 1 (plans61.take 7) = true := by decide +kernel

private theorem last6 : sweep 6 1 (plans61.drop 7) = true := by decide +kernel

theorem audit61 : sweep 6 1 plans61 = true :=
  sweep_join 7 first6 last6

end Chroma.PortAtlas.Survey
end

/- PlanFour -/
section
namespace Chroma.PortAtlas.Survey

private theorem first4 : sweep 4 1 (plans41.take 34) = true := by decide +kernel

private theorem last4 : sweep 4 1 (plans41.drop 34) = true := by decide +kernel

theorem audit41 : sweep 4 1 plans41 = true :=
  sweep_join 34 first4 last4

end Chroma.PortAtlas.Survey
end

/- PlanLong -/
section
namespace Chroma.PortAtlas.Survey

theorem audit42 : sweep 4 2 plans42 = true := by decide +kernel

end Chroma.PortAtlas.Survey
end

/- PlanAudit -/
section
namespace Chroma.PortAtlas

namespace Survey

theorem audit (r d : ℕ) : sweep r d (plans r d) = true := by
  unfold plans
  split
  · exact audit42
  · exact audit41
  · exact audit51
  · exact audit61
  · simp [sweep]

end Survey

theorem win_or_bare {r d m : ℕ} {a : Atlas} {ws : List Ink} {p : List ℕ} {l : Plan}
    (ha : (a,ws) ∈ charts) (hp : p ∈ a.choices r d)
    (hl : l ∈ plans r d) (hm : m < (marks l.b).length) :
    l.Win p ws m ∨ r = 4 ∧ d = 1 ∧ a = aT2x2 ∧ p = [2,3,4,5] ∧ (l,m) ∈ barePlans := by
  obtain ⟨hlen,hw|hb⟩ := Survey.sweep_sound (Survey.audit r d) ha hp hl hm
  · left
    apply Plan.win_of_missing hlen hm
    simpa only [Survey.loss,Survey.lookup_eq,Survey.flag,Plan.missing] using hw
  · exact Or.inr hb

end Chroma.PortAtlas
end

/- BorderChord -/
section
/-! In a least cubic obstruction, joining any two nonadjacent ports
either gives a mutually accepting pattern or leaves the seven-vertex
exception. Independent ports in the latter have a monochromatic pattern. -/
namespace Chroma.Frame.PortCut
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S : Finset V}
    {a b : Fin 3 → V} {i j : Fin 3}

theorem shore_linked (h : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3) :
    (G.restrict S).Linked 2 := by
  have hp : G.P3 := fun U hu hn => (hl _ hu hn).trans (G.cross_le_boundary U)
  apply (hp.restrict h.sub).linked_two
  rw [G.holes_restrict h.sub, hc.boundary h.sub, h.count]

theorem smaller_shore (h : G.PortCut S a b) : (G.restrict S).verts.card < G.verts.card := by
  rw [G.restrict_verts h.sub]
  have hb := mem_sdiff.mp (h.right 0)
  exact card_lt_card ⟨h.sub, fun e => hb.2 (e hb.1)⟩

private theorem third_index : ∀ i j : Fin 3, i ≠ j →
    ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k := by decide +kernel

theorem mono_of_adds_exceptional (h : G.PortCut S a b) (hc : G.Cubic)
    (hn : ∀ u v, a v ∉ G.nb (a u)) (e : (G.restrict S).Adds H (a i) (a j))
    (hb : H.Exceptional) : ∃ p, (G.restrict S).Offers a p ∧ p.Mono := by
  obtain ⟨k, hki, hkj, hk⟩ := third_index i j (fun he => e.ne (congrArg a he))
  obtain ⟨c, hd, hi, hj⟩ := e.mono_of_exceptional hb (h.shore.left k)
    (h.injA.ne hki) (h.injA.ne hkj) (h.port_card k)
    (fun he => hn k i (G.restrict_sub S _ he)) (fun he => hn k j (G.restrict_sub S _ he))
  obtain ⟨p, hp⟩ := h.realizes_of_valid hc hd
  have eq (l) : c (a l) = c (a k) := by
    rcases hk l with rfl | rfl | rfl
    · exact hi
    · exact hj
    · rfl
  refine ⟨p, ⟨c, hp⟩, fun l => ?_⟩
  rw [← hp.hue l, ← hp.hue 0, eq l, eq 0]

theorem mutual_of_independent (h : G.PortCut S a b) (hc : G.Cubic)
    (hl : G.Linked 3) (hm : G.Least) (hn : ∀ u v, a v ∉ G.nb (a u))
    (hx : ¬ ∃ p, (G.restrict S).Offers a p ∧ p.Mono) (i j : Fin 3) (hij : i ≠ j) :
    ∃ p, (G.restrict S).Offers a p ∧ p.Mutual i j := by
  obtain ⟨H, he⟩ := Adds.exists_of_free (h.shore.left i) (h.shore.left j) (h.injA.ne hij)
    (fun ha => hn i j (G.restrict_sub S _ ha)) (h.port_card i).le (h.port_card j).le
  apply h.mutual_of_adds hc he
  by_contra hf
  have hs : H.verts.card < G.verts.card := by rw [he.verts]; exact h.smaller_shore
  have hb := hm.reduced (he.linked (h.shore_linked hc hl)) (.inl hs) hf
  exact hx (h.mono_of_adds_exceptional hc hn he hb)

end Chroma.Frame.PortCut
end

/- BranchCover -/
section
/-! A nontrivial block in a connected frame has a disjoint family of
hanging branches, one for each vertex with an outside neighbour. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {H : Frame V} {Z S T : Finset V} {u v x y : V}

theorem Block.exit_le_one (hz : H.Block Z) (hn : 1 < Z.card) (hx : x ∈ Z) :
    (H.nb x \ Z).card ≤ 1 := by
  have h := hz.2.2.1.degree (x := x) (by rwa [H.restrict_verts hz.2.1])
    (by rwa [H.restrict_verts hz.2.1])
  rw [H.restrict_nb hx] at h
  have := H.bound x
  have := card_sdiff_add_card_inter (H.nb x) Z
  omega

theorem Block.tips (hz : H.Block Z) (hn : 1 < Z.card) :
    (H.cutTips Z).card = H.cross Z :=
  H.cutTips_card fun _ => hz.exit_le_one hn

private theorem disjoint_shores (hl : H.Linked 1) (hs : H.Bridge S x u)
    (ht : H.Bridge T y v) (hu : u ∉ T) (hv : v ∉ S) (hne : u ≠ v) : Disjoint S T := by
  have hx : x ∉ T := fun h => hne (ht.only h hu hs.edge).2
  have hy : y ∉ S := fun h => hne (hs.only h hv ht.edge).2.symm
  apply disjoint_left.mpr
  intro w hw hw'
  have hst : S ∩ T ⊂ H.verts := ⟨inter_subset_left.trans hs.sub,
    fun h => hx (mem_inter.mp (h (hs.sub hs.src))).2⟩
  obtain ⟨a,ha,b,hb,hb'⟩ := hl.exists_exit hst ⟨w,mem_inter.mpr ⟨hw,hw'⟩⟩
  obtain ⟨ha,ha'⟩ := mem_inter.mp ha
  by_cases hs' : b ∈ S
  · have hn : b ∉ T := fun e => hb' (mem_inter.mpr ⟨hs',e⟩)
    exact hy ((ht.only ha' hn hb).1 ▸ ha)
  exact hx ((hs.only ha hs' hb).1 ▸ ha')

/-- All bridges out of Z, indexed by their endpoint in Z. -/
theorem Linked.branches (hl : H.Linked 1) (hz : H.Block Z) (hn : 1 < Z.card) :
    Nonempty (H.Branches Z) := by
  have hex : ∀ u : V, ∃ (r : V) (S : Finset V), u ∈ H.cutTips Z →
      H.Bridge S r u ∧ Disjoint Z S := by
    intro u
    by_cases hu : u ∈ H.cutTips Z
    · obtain ⟨hu, r, hr⟩ := H.mem_cutTips.mp hu
      obtain ⟨he,hr⟩ := mem_sdiff.mp hr
      obtain ⟨S,hb⟩ := hl.bridge_of_exit hz hu he hr
      exact ⟨r,H.verts \ S,fun _ => ⟨hb.swap,disjoint_left.mpr fun _ ha ha' =>
        (mem_sdiff.mp ha').2 (hb.block_subset hz hu hb.src ha)⟩⟩
    exact ⟨u,∅,fun h => (hu h).elim⟩
  choose root part hp using hex
  refine ⟨root,part,fun u hu => (hp u hu).1,fun u hu => (hp u hu).2,?_,?_⟩
  · intro u hu v hv hne
    exact disjoint_shores hl (hp u hu).1 (hp v hv).1
      (disjoint_left.mp (hp v hv).2 (H.mem_cutTips.mp hu).1)
      (disjoint_left.mp (hp u hu).2 (H.mem_cutTips.mp hv).1) hne
  have hsub : Z ∪ (H.cutTips Z).biUnion part ⊆ H.verts := by
    refine union_subset hz.2.1 ?_
    intro a ha
    obtain ⟨u,hu,hau⟩ := mem_biUnion.mp ha
    exact (hp u hu).1.sub hau
  apply Subset.antisymm _ hsub
  by_contra hh
  obtain ⟨a,ha,b,hb,hb'⟩ := hl.exists_exit ⟨hsub,hh⟩ (hz.1.mono subset_union_left)
  apply hb'
  rcases mem_union.mp ha with ha | ha
  · by_cases hy : b ∈ Z
    · exact mem_union_left _ hy
    have hu := H.mem_cutTips.mpr ⟨ha,⟨b,mem_sdiff.mpr ⟨hb,hy⟩⟩⟩
    obtain ⟨hs,hd⟩ := hp a hu
    have he : b = root a := card_le_one_iff.mp (hz.exit_le_one hn ha)
      (mem_sdiff.mpr ⟨hb,hy⟩)
      (mem_sdiff.mpr ⟨H.symm hs.edge,disjoint_right.mp hd hs.src⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,hu,he.symm ▸ hs.src⟩)
  obtain ⟨u,hu,hau⟩ := mem_biUnion.mp ha
  by_cases h : b ∈ part u
  · exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,h⟩)
  exact mem_union_left _ (((hp u hu).1.only hau h hb).2.symm ▸ (H.mem_cutTips.mp hu).1)

namespace Branches

theorem root_out (B : H.Branches Z) (hu : u ∈ H.cutTips Z) : B.root u ∉ Z :=
  disjoint_right.mp (B.away u hu) (B.bridge u hu).src

theorem exit_root (B : H.Branches Z) (hz : H.Block Z) (hn : 1 < Z.card)
    (hx : x ∈ Z) (hy : y ∉ Z) (he : y ∈ H.nb x) :
    x ∈ H.cutTips Z ∧ y = B.root x := by
  have hu := H.mem_cutTips.mpr ⟨hx,⟨y,mem_sdiff.mpr ⟨he,hy⟩⟩⟩
  exact ⟨hu,card_le_one_iff.mp (hz.exit_le_one hn hx)
    (mem_sdiff.mpr ⟨he,hy⟩) (mem_sdiff.mpr ⟨H.symm (B.bridge x hu).edge,B.root_out hu⟩)⟩

theorem sum_verts (B : H.Branches Z) (f : V → ℕ) :
    ∑ x ∈ H.verts, f x = (∑ x ∈ Z, f x) + ∑ u ∈ H.cutTips Z, ∑ x ∈ B.part u, f x := by
  have hdis : Disjoint Z ((H.cutTips Z).biUnion B.part) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨u,hu,hxu⟩ := mem_biUnion.mp hx'
    exact disjoint_left.mp (B.away u hu) hx hxu
  have hpair : (↑(H.cutTips Z) : Set V).PairwiseDisjoint B.part :=
    fun u hu v hv hne => B.separate u hu v hv hne
  rw [B.cover,sum_union hdis,sum_biUnion hpair]

end Branches
end Chroma.Frame
end

/- OSMarkBook -/
section
namespace Chroma.OS
namespace Test

def catalog : List (Core × ℕ × List Law) → List (List ℕ) → List (Core × ℕ × List ℕ)
  | (g,t,_) :: xs, ms :: ys => (g,t,ms) :: catalog xs ys
  | _,_ => []

def complete : List (Core × ℕ × List Law) → List (List ℕ) → Bool
  | [],_ => true
  | _ :: _,[] => false
  | (g,_,rs) :: xs, ms :: ys => check g rs ms && complete xs ys

theorem complete_sound {xs : List (Core × ℕ × List Law)} {ys : List (List ℕ)}
    {g : Core} {m t : ℕ} {rs : List Law} (h : complete xs ys = true)
    (hg : (g,t,rs) ∈ xs) (hp : Possible g rs m) :
    ∃ ms, (g,t,ms) ∈ catalog xs ys ∧ m ∈ ms := by
  induction xs generalizing ys with
  | nil => exact (List.not_mem_nil hg).elim
  | cons x xs ih =>
    cases ys with
    | nil => simp [complete] at h
    | cons ms ys =>
      obtain ⟨a,b,s⟩ := x
      rw [complete,Bool.and_eq_true] at h
      rw [catalog]
      rcases List.mem_cons.mp hg with e|ht
      · cases e
        exact ⟨ms,List.mem_cons_self,sound h.1 hp⟩
      · obtain ⟨u,hu,hm⟩ := ih h.2 ht
        exact ⟨u,List.mem_cons_of_mem _ hu,hm⟩

private theorem complete_book : complete ruleBook marks = true := by decide +kernel

end Test

theorem markBook {g : Core} {m t : ℕ} {rs : List Law}
    (hg : (g,t,rs) ∈ ruleBook) (hp : Possible g rs m) :
    ∃ ms, (g,t,ms) ∈ colorBook ∧ m ∈ ms :=
  Test.complete_sound Test.complete_book hg hp

end Chroma.OS
end

/- TriangleMove -/
section
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G H : Frame V} {D : Finset V}
  {i j k I J K x y : V}

private theorem leaf_out_two (hc : H.Cubic) (hy : y ∈ H.nb x) (hd : y ∈ D)
    (hf : ∀ z ∈ H.nb x, z ≠ y → z ∉ D) : (H.nb x \ D).card = 2 := by
  have he : H.nb x ∩ D = {y} := by
    ext z
    rw [mem_inter,mem_singleton]
    exact ⟨fun h => by_contra fun e => hf z h.1 e h.2,by rintro rfl; exact ⟨hy,hd⟩⟩
  have := card_sdiff_add_card_inter (H.nb x) D
  rw [he,card_singleton,hc x (H.src hy)] at this
  omega

theorem Legs.cross_five (h : H.Legs i j k I J K) (hIJ : J ∉ H.nb I) :
    H.cross {i,j,k,I,J} = 5 := by
  let D : Finset V := {i,j,k,I,J}
  have g := Routes.TriangleRows.shape h.hc h.hd h.hij h.hik h.hjk h.hiI h.hjJ h.hkI h.hkJ hIJ
  have hi : H.nb i ⊆ D := by
    rw [g.row_i]
    intro x hx
    rw [mem_insert,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [D]
  have hj : H.nb j ⊆ D := by
    rw [g.row_j]
    intro x hx
    rw [mem_insert,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [D]
  obtain ⟨z,hz,ho,hk⟩ := g.row_k
  have hk' : H.nb k \ D = {z} := by
    ext x
    rw [mem_sdiff,mem_singleton]
    refine ⟨?_,by rintro rfl; exact ⟨hz,ho⟩⟩
    rintro ⟨hx,hn⟩
    rw [hk,mem_insert,mem_insert,mem_singleton] at hx
    exact (hx.resolve_left (fun e => hn (by simp [D,e]))).resolve_left
      (fun e => hn (by simp [D,e]))
  have hI := leaf_out_two h.hc (H.symm h.hiI) (show i ∈ D by simp [D]) g.only_i
  have hJ := leaf_out_two h.hc (H.symm h.hjJ) (show j ∈ D by simp [D]) g.only_j
  obtain ⟨dij,dik,diI,diJ,djk,djI,djJ,dkI,dkJ,dIJ⟩ := Routes.TriangleRows.distinct h.hd
  change (∑ x ∈ ({i,j,k,I,J} : Finset V), (H.nb x \ D).card) = 5
  rw [sum_insert (by simp [dij,dik,diI,diJ]),sum_insert (by simp [djk,djI,djJ]),
    sum_insert (by simp [dkI,dkJ]),sum_insert (by simp [dIJ]),sum_singleton,
    sdiff_eq_empty_iff_subset.mpr hi,sdiff_eq_empty_iff_subset.mpr hj,hk',hI,hJ,
    card_empty,card_singleton]
  decide

namespace Routes
variable {R : G.Routes} {a b c d e u : List V}

/-- A five-joint triangular region, retaining the order of the legs and
the five actual arm lengths used for the local extension. -/
structure TriangleMove (R : G.Routes) (D : Finset V) : Prop where
  center : ∃ i j k I J K, R.core.Legs i j k I J K ∧ D = {i,j,k,I,J} ∧ J ∉ R.core.nb I ∧
    ∃ a b c d e, G.Arm i j a ∧ G.Arm i k b ∧ G.Arm j k c ∧ G.Arm i I d ∧ G.Arm j J e ∧
      TriangleOK a.length b.length c.length d.length e.length
  sub : D ⊆ G.joints
  card : D.card = 5
  cross : R.crossing D = 5
  linked : (R.core.restrict (G.joints \ D)).Linked 1
  fill : R.CanFill D

theorem TriangleMove.mark (h : R.TriangleMove D) :
    ∃ x ∈ D, ∃ y ∈ D, ∃ l, G.Arm x y l ∧ l.length = 1 := by
  obtain ⟨i,j,k,I,J,_,_,rfl,_,a,b,c,d,e,hij,hik,hjk,hiI,hjJ,hp⟩ := h.center
  rcases hp.has_mark with ha|hb|hc|hd|he
  · exact ⟨i,by simp,j,by simp,a,hij,ha⟩
  · exact ⟨i,by simp,k,by simp,b,hik,hb⟩
  · exact ⟨j,by simp,k,by simp,c,hjk,hc⟩
  · exact ⟨i,by simp,I,by simp,d,hiI,hd⟩
  · exact ⟨j,by simp,J,by simp,e,hjJ,he⟩

theorem TriangleMove.residue (h : R.TriangleMove D) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) :
    (G.restrict (G.verts \ R.zone D)).Linked 1 := by
  refine R.residue_linked hl hn h.sub ?_ h.linked
  apply card_pos.mp
  rw [card_sdiff_of_subset h.sub,h.card]
  obtain ⟨_,_,_,_,_,_,g,_⟩ := h.center
  have : 8 ≤ G.joints.card := g.hn
  omega

variable (R)

theorem make_triangle_move (h : R.core.Legs i j k I J K) (hij : G.Arm i j a)
    (hik : G.Arm i k b) (hjk : G.Arm j k c) (hiI : G.Arm i I d) (hjJ : G.Arm j J e)
    (hIJ : J ∉ R.core.nb I) (hp : TriangleOK a.length b.length c.length d.length e.length) :
    R.TriangleMove {i,j,k,I,J} := by
  have hs := R.core_cubic_iff.mp h.hc
  refine ⟨⟨i,j,k,I,J,K,h,rfl,hIJ,a,b,c,d,e,hij,hik,hjk,hiI,hjJ,hp⟩,h.sub,h.hd,?_,h.linked,
    R.canFill_triangle hs h.hd hij hik hjk hiI hjJ h.hkI h.hkJ hIJ hp⟩
  rw [← R.core_cross hs h.sub]
  exact h.cross_five hIJ

private theorem triangle_marked_free
    (hshort : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ 1)
    (hstar : ¬ ∃ D, R.StarMove D) (h : R.core.Legs i j k I J K)
    (hiI : G.Arm i I d) (he : d.length = 1) : J ∉ R.core.nb I := by
  intro hIJ
  have ht := (R.stable_iff (R.core_cubic_iff.mp h.hc)).mpr h.hl
  have hn : 7 ≤ G.joints.card := (Nat.le_succ 7).trans h.hn
  exact hstar (R.star_move ht hn hshort (h.no_triangle hIJ)
    ⟨i,d.reverse,hiI.reverse,by rw [List.length_reverse,he]⟩)

/-- A usable orientation whose three infinite joints are independent.
If only one pair passes, its legs are marked. An edge joining their
outside ends would give a star centred at one of those ends. -/
theorem triangle_choice
    (hshort : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ 1)
    (hstar : ¬ ∃ D, R.StarMove D) (h : R.core.Legs i j k I J K)
    (hij : G.Arm i j a) (hik : G.Arm i k b) (hjk : G.Arm j k c)
    (hiI : G.Arm i I d) (hjJ : G.Arm j J e) (hkK : G.Arm k K u)
    (hm : a.length ≠ 0 ∨ b.length ≠ 0 ∨ c.length ≠ 0 ∨ d.length ≠ e.length ∨ e.length ≠ u.length) :
    (J ∉ R.core.nb I ∧ TriangleOK a.length b.length c.length d.length e.length) ∨
    (K ∉ R.core.nb I ∧ TriangleOK b.length a.length c.length d.length u.length) ∨
    (K ∉ R.core.nb J ∧ TriangleOK c.length a.length b.length e.length u.length) := by
  have hp := triangle_pairs (hshort hij) (hshort hik) (hshort hjk) (hshort hiI)
    (hshort hjJ) (hshort hkK) hm
  rcases hp with ⟨ha,hb⟩|⟨ha,hc⟩|⟨hb,hc⟩|⟨ha,hd,_⟩|⟨hb,hd,_⟩|⟨hc,he,_⟩
  · by_cases e : J ∈ R.core.nb I
    · exact .inr (.inl ⟨(h.sparse e).1,hb⟩)
    exact .inl ⟨e,ha⟩
  · by_cases e : J ∈ R.core.nb I
    · exact .inr (.inr ⟨(h.sparse e).2,hc⟩)
    exact .inl ⟨e,ha⟩
  · by_cases e : K ∈ R.core.nb I
    · exact .inr (.inr ⟨fun t => (h.rot.rot.flip.sparse e).2 (R.core.symm t),hc⟩)
    exact .inr (.inl ⟨e,hb⟩)
  · exact .inl ⟨R.triangle_marked_free hshort hstar h hiI hd,ha⟩
  · exact .inr (.inl ⟨R.triangle_marked_free hshort hstar h.rot.rot.flip hiI hd,hb⟩)
  · exact .inr (.inr ⟨R.triangle_marked_free hshort hstar h.rot hjJ he,hc⟩)

theorem triangle_move
    (hshort : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ 1)
    (hstar : ¬ ∃ D, R.StarMove D) (h : R.core.Legs i j k I J K)
    (hij : G.Arm i j a) (hik : G.Arm i k b) (hjk : G.Arm j k c)
    (hiI : G.Arm i I d) (hjJ : G.Arm j J e) (hkK : G.Arm k K u)
    (hm : a.length ≠ 0 ∨ b.length ≠ 0 ∨ c.length ≠ 0 ∨ d.length ≠ e.length ∨ e.length ≠ u.length) :
    ∃ D, R.TriangleMove D := by
  rcases R.triangle_choice hshort hstar h hij hik hjk hiI hjJ hkK hm with
    ⟨he,hp⟩|⟨he,hp⟩|⟨he,hp⟩
  · exact ⟨_,R.make_triangle_move h hij hik hjk hiI hjJ he hp⟩
  · exact ⟨_,R.make_triangle_move h.rot.rot.flip hik hij hjk.reverse hiI hkK he
      (by rwa [List.length_reverse])⟩
  · exact ⟨_,R.make_triangle_move h.rot hjk hij.reverse hik.reverse hjJ hkK he
      (by rwa [List.length_reverse,List.length_reverse])⟩

theorem triangle_rigid
    (hshort : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ 1)
    (hstar : ¬ ∃ D, R.StarMove D) (htri : ¬ ∃ D, R.TriangleMove D)
    (h : R.core.Legs i j k I J K)
    (hij : G.Arm i j a) (hik : G.Arm i k b) (hjk : G.Arm j k c)
    (hiI : G.Arm i I d) (hjJ : G.Arm j J e) (hkK : G.Arm k K u) :
    a.length = 0 ∧ b.length = 0 ∧ c.length = 0 ∧ d.length = e.length ∧ e.length = u.length := by
  by_contra hn
  exact htri (R.triangle_move hshort hstar h hij hik hjk hiI hjJ hkK (by omega))

end Routes
end Chroma.Frame
end

/- OSColor -/
section
namespace Chroma.OS
namespace Ink

def allChecked : List (Core × ℕ × List ℕ) → List ℕ → Bool
  | [],_ => true
  | (g,t,ms) :: xs,ws =>
    (ms.isEmpty || check g t ms (ws.headD 0)) && allChecked xs ws.tail

theorem all_sound {xs : List (Core × ℕ × List ℕ)} {ws : List ℕ}
    (h : allChecked xs ws = true) {g : Core} {t : ℕ} {ms : List ℕ}
    (hg : (g,t,ms) ∈ xs) : Colorable g t ms := by
  induction xs generalizing ws with
  | nil => exact (List.not_mem_nil hg).elim
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := x
    rw [allChecked,Bool.and_eq_true,Bool.or_eq_true] at h
    rcases List.mem_cons.mp hg with e|ht
    · cases e
      rcases h.1 with he|hc
      · rw [List.isEmpty_iff.mp he]
        exact empty _ _
      exact sound _ hc
    exact ih h.2 ht

/-- Each word contains one joint colour and three exit colours per
vertex. Their consecutive bit planes run over all the listed markings. -/
def swatches : List ℕ :=
  [0x10d4c55c0a608860000bd1d1200913a2208a35d3d0010b682d00a0009194000cfbf2ef6adffdddf9fef3fbf7dfffdff32a23fa7ad059fffbef79fb7398f0df7701003002f5064601a0000a24858408508e24000c0090e48742fe04014862a0c0dffdefeffbf2fd7bfffffffffaf3dff3cdc8ffff2082ea72affcdf7f8c70ff7310802b26220251980000e1562008012a15840000178c00802d048000851c0000022850c9108026230804d054c910222255cc0081250600008554800025240000800044888084240784801e2881843e556a7baeab68738411527b008b7a6784c56c8620124011408493600b2012241d5d2a33e0025a79c48f7a2b11815f5b96c90628040900080489cb74cb74c976c972040c040904081409cf74cb74c976c9720628404914880421cb74db75c976cf73066c0001104c0409af7ccb718d74cd7768836082609360025b60db70db32db766083608260836082df70db60db72db766883208260136082db70db71db72df776983e0826093c082ff79db75df71dff3fd8f348ff79f368f76e8240936ea240dca75ca242c7ee01e52ab56eb660b36afe90f9095e51e228616e8048936e8200c8010d5d40aa432ae108277ec420b27aa36ffbfff3aefbfff2d1fe48b6859e58f11051150b70e3b6ea80029142498691c327b1fb53e6ebbde681be40a6c1be08e10040aa8858419d88000289ae185689c10d4c55c0a608860000bd1d1200913a2208a35d3d0010b682d00a0009194000ce90f9095e51e228616e8048936e8200c8010d5d40aa432ae108277ec420b27aa01003002f5064601a0000a24858408508e24000c0090e48742fe04014862a0c0327b1fb53e6ebbde681be40a6c1be08e10040aa8858419d88000289ae185689ccd0c0081c514000057ec000117a60000200aca21c001c014c05053ea18e212a610d155c82a622222e01fd5502003222255cc008125060000855480002524000032739b703a6b9bf02917e082695dc1828400115400003b6a05842c148104691801002012c58c448504000a2484c81d5d2a33e0025a79c48f7a2b11815f5b96c9d5d0d5d02222222254c1d5d822222226d5d1d5d022222222d5d1d5c022222226d5d1d5c022222222d5d9d5d022222226d5d0d5d022a6222295d0d440662323a200010000cdcdcdcd00120000cdcdcdcd00000000cdcdcdcd00002010cdcdcdcd00000010cdcdcdcd20020000cdcdcdcd00050000cdcdcdcd00020190cdcdeccdeb73eb72ddf9ddfdfaf3fbf6def3dffbfffeffffdffddff1ffffffffdffbdff3fbf2ef6adffdddf9fef3fbf7dfffdff32a23fa7ad059fffbef79fb7398f0df77cffccffdcd70e972dfffdfffdeb3fbf6fffbfffffbf3dff1fffffffffbf3dff7dffdefeffbf2fd7bfffffffffaf3dff3cdc8ffff2082ea72affcdf7f8c70ff7310802b26220251980000e1562008012aca75ca242c7ee01e52ab56eb660b36af022850c9108026230804d054c91022228010d5d40aa432ae108277ec420b27aa800044888084240784801e2881843e5511051150b70e3b6ea80029142498691c6c8620124011408493600b2012241d5d10040aa8858419d88000289ae185689ceb73eb72ddf9ddfdfaf3fbf6def3dffb200aca21c001c014c05053ea18e212a610d155c82a622222e01fd550200322222a23fa7ad059fffbef79fb7398f0df77cffccffdcd70e972dfffdfffdeb3fbf68400115400003b6a05842c148104691801002012c58c448504000a2484c81d5dcdc8ffff2082ea72affcdf7f8c70ff730000fffe0000ffff0000fffe0000ffff0000fffe0000ffff0000fffe0000ffff0000fffe0000ffff0000ffff0000ffff0000fffe0000ffff0000ffff0000ffff8080fafa8080fafa8080fafa8080fafa8080fafa8080fafa8080fafa8080fafa8080fafa8080fafa8080fafb8080fafb8080fafa8080fafa8080fafb8080fafbcd0c0081c514000057ec000117a6000015840000178c00802d048000851c0000ed068000c51d008017e4008117ec000055cc008125060000855480002524000032739b703a6b9bf02917e082695dc1826a7baeab68738411527b008b7a6784c5167d0fa53a63b95a691fe40a6917c0822a33e0025a79c48f7a2b11815f5b96c9062804090008048976e8240936ea240d040c04090408140952ab56eb660b36af062840491488042116e8048936e8200c066c0001104c0409108277ec420b27aa68836082609360022d1fe48b6859e58f6083608260836082a80029142498691c6883208260136082681be40a6c1be08e6983e0826093c0828000289ae185689c2223222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222223222222222222222123a2622223a2cdcccdcdcdcdcdcdcdcdcdcdcdcdcdc9cdc9cdcdcdcdcdcdcdcdcdcdcdcdcdc9cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc9cdc8cdcdcdc9cdcd8dcecc498dcccc4d70817080708170807081708070817080708170807081708070817080708170807081708070817080708170807081708070817080708170807081708070817080045a045b045a045b045a045b045a045b045a045b045a045b045a045b045a045b045a045b045a045b045a045b045a045b045a045b045a045b045a045b045b045bcb74cb74cd74c974cb74cb74c976c972cb70cb74c974c974cf74cb74c976c972cb74cf74c974c97ccb74db75c976cf73cb70df7cdf70eb76af7ccb718d74cd77db70db70df70db705b60db70db32db76db74db70db70db70df70db60db72db76db70df60db70db78db70db71db72df77db74df78df74fb72ff79db75df71dff3d5d0d5d0ddf9ddfd54c1d5d8def3dffbd5d1d5d0dffddff1d5d1d5c0dffbdff3d5d1d5c0dffdddf9d5d9d5d0dfffdff3d5d0d5d0d059fffb95d0d44098f0df7700010000cd70e97200120000deb3fbf600000000fbf3dff100002010fbf3dff700000010fbf2fd7b20020000faf3dff3000500002082ea72000201908c70ff730004000408040804811400040944080000000004080408040004001408040800000400140804080c000400040804080000000004050008040004001009040804101010101230123010001010123212361014101012301230101010001232123610101000123012301010101012321236101410101014323250111004523112b208080809080808080808080908080808080808090808080808080809080808080808080908080808080808090808080808080809080808080808080908080808323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232322223222222222222222222222222222622262222222222222222222222222226222222222222222222222222222222262227222222a62222622323a6662323a2cdcccdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcccdcdcdcdcdcdcdcecccdcdcdeccd0000008100000000000000010000000000000000000000800000800000000000000080000000008000000081000000000000008100000000000080000000000080809b7080809bf08080e0828080c1828080aeab808084118080008b808084c580800fa58080b95a8080e40a8080c0828080e0028080c48f80801181808096c9000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100002b2a2b2b2b2a2b2b2b2a2b2b2b2a2b2b2b2a2b2b2b2a2b2b2b2a2b2b2b2a2b2b2b2a2b2b2b2a2b2b2b2a2b2b2b2a2b2b2b2a2b2b2b2a2b2b2b2a2b2b2b2b2b2b0000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000054545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454fffefffefffefffffffefffefffefffffffefffefffefffffffefffefffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffafbfafafafbfafafafbfafafafbfafafafbfafafafbfafafafbfafafafbfafafafbfafafafbfafafafbfafbfafbfafbfafbfafafafbfafafafbfafbfafbfafb7074707470747074707470747076707270707074707470747074707470767072707470747074707c70747075707670737070707c70707076707c707170747077047004700470047004600470043204760474047004700470047004600472047604700460047004780470047104720477047404780474047204790475047104f30f0e0f0e0f0e0f0f0f0e0f0e0f0e0f0f0f0e0f0e0f0e0f0f0f0e0f0e0f0e0f0f0f0e0f0e0f0e0f0f0f0e0f0f0f0e0f0f0f0e0f0e0f0e0f0f0f0e0f0f0f0e0f0f2a2b2a2a2a2b2a2a2a2b2a2a2a2b2a2a2a2b2a2a2a2b2a2a2a2b2a2a2a2b2a2a2a2b2a2a2a2b2a2a2a2b2a2b2a2b2a2b2a2b2a2a2a2b2a2a2a2b2a2b2a2b2a2b00000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4808180808081808080818080808180808081808080818080808180808081808080818080808180808081808080818080808180808081808080818080808180805b5a5b5b5b5a5b5b5b5a5b5b5b5a5b5b5b5a5b5b5b5a5b5b5b5a5b5b5b5a5b5b5b5a5b5b5b5a5b5b5b5a5b5b5b5a5b5b5b5a5b5b5b5a5b5b5b5a5b5b5b5b5b5b2a2b2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2b2a2a2a2a2a2a2a2b2b2a2a2b2b2a010001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010001010101010101020001010120015554555455545555555455545554555555545554555455555554555455545555555455545554555555545555555455555554555455545555555455555554555550515050505150505051505050515050505150505051505050515050505150505051505050515050505150515051505150515050505150505051505150515051808180808081808080818080808180808081808080818080808180808081808080818080808180808081808080818080808180808081808080818080808180800100010101000101010001010100010101000101010001010100010101000101010001010100010101000101010001010100010101000101010001010101010100000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000fefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefe,
   0xfb4b126c500880ece52b2051bff4216c79012989a9e4042438c0e8632022034100bfd7c4fbf480b1e425e7f9644b374f23ff247441c80ec60285b1e404a50880d00069ffb2000bac8146ffd0bf5f13ffc2c8146ffd09ddfc1fb650880d000607203b180a7fec8002e00001ffc07c8ffc91d1b2051bff43c8ffc91d100001fff627fec8002e922020001800000efd800000e0499b77f77ed9f23ff24744371306ed800000003f800007ff019ffb200021801330001000000000400007fffe,
   0xe233284bf0000fc001f4fcdfe4bdcbe87dc70000f3f3323cf1301487f0000fc002c8ffeff3323cf0000cfffff00000f3f0f89fc0f76ff0000f0ff000f4ecdfc8dfef000ff30fc0000000f00ff000000ff0f0000f0000f3000f030000fcfffff00fc000f0ff0000000c000ff3f000030ff0f0000003000ffc,
   0xdad90adbb5bfad4a25da5b1aaab617eef00f0f00bf0f0dc4b0b7f5e44048ca9fb0b7f5e04048ca1b476cec9ccee4f6b6f0ffffe240400219dad90a5fb5bfad4ab0b7f5c44048cabf620390c5101021ac088585045551281325da5b3aaab617ceb0b7f5e44048ca9ff0ffffe04040021b0ff0f0ffffffffe4f00f0f00bf0f0dc4dad90a1cb5bfad0a62039022101021ce000303043331c00b476cecddcee4f6b4dad90a5fb5bfad48f00f0f00bf0f0dc40f000000f00fffe4f0ffffe04040021b0dd0d13200143dc6032020cd0220f2a4f0000000000ff0e4000f0f04fff1001bf00f0f00bf0f0dc40000000000f0001f0000000000f0f0e00ff0f0ffffffffe4f0ffffe0404002000000001f00f00004000000000ff000000f000000f00ffffff00f0f040001001b00f0f0fb00f0ffe00f00000000000f1b00000000fffff0e4,
   0x7342bd1ee6c60304626e15b749814df1f12c5a9c840289dd8a7a0d69927a100da0229a11ee5d6a8565d1e92c7e6ffb7c00c1389245610c0c1389a0a2f21e92c7e25562891ea5d40103e027a100f4739319e92cde400525e828b680300624001c100000e3ffffff01c8003f81fc1000001fc0c1f80e0a000071e3800300000001fff,
   0x5fcc9a466ffef600c9168b544565ca01082475ffec88682e4a2881f221a0b128a2a600c9022bd4476c232e0831d02117f327d39bffbdb221a5b908a2407f326539bffbd5a4d8f640fbe1200c9020bd44463221a0a920a2048500bd8012887123fc09db02003728042093d7ffd8a038824f5afc08cb036e7407d023fc09f3021089500bd82129c7dfcc98466ffe1085001dc21284525e1009002c90808cb822c740bddca000804f58f485003d8012847000030004ff0f408ff027ec09c2023240820511189600000007c420000301b0840e761363d93fef840273e09b1002e760303d93c6d840000301f4030f4960000003f242023fc080b0270b61003d82e0380258000000009080000c07d3fc3d,
   0xd22e51feef40700a4e2515ae2505a029c88f080c80d23e5c2435a02b08e00103e3ffcf5e7510af8c037007f380300f40d07e53fb4f5f1e06502b88a0c23c5000007007f38f380f808003400b8280c0f00f3c0c733fc34f000000c0f000000ff0300f4f380f80c0007007f38f380c00000f80070380c0f07,
   0x2008103cf420c44ee081b10b40028f420d5a140800815eab10f4203c081f420dd5c80200d508103df42f425ea03e081f4208100303cf4008000003f,
   0xe1e0b4b00f00af5fff00ff0000f0f0fff0fff0f000f0ff00af4e5f8dff00f0f0d2d078700f005faff0fff0f000f0ff00af1bff005f27f0f0af5f5faf00ff0f00ff00ff00000f00f0f0f00f00000000ff,
   0x4a2912452b08ca94b24b5a86aac150aa782554b0088815611e5180116c08007ef1f80a2461395f109fbf6918ca2e711da46008b84180791f780d4282c574aa1bfb94668c5b0e0da5a268b843b94118c5b099cc0e4407f89807c777801110c0222054cb5a92cdc2e94432802008739ac4d36bc21110c022a45534a1457cadb000002002112db9cb2494a86aac1e044002510ca008020000002002100044307f779fcc6b1308a700044306e359c6aac1528a742510ca11c223b6c72c020280044305b63936aac152a86c000000a41c4c8552c0022016510ca114203000002905031aab054aa9f0,
   0x803864bdc078348019e209ff00008627f80003ff9e7587e21f802864bc08781841f37983b770addccfb62d77f3d869766607ff679c61f8877f398697066057e525d476e9b200e192f601e2e0964a578999c7b714c5da57400b0001783ce9b51ff7a07bd7fcd65a59018174800822096ea80850081b16a00fb637ffab5f803864bdc0b983537c66067d700400084998c9fb497d1db96cffe79761f88440fa423ffa2db00b0007f8006f480182209fe481ad84bba0725f949641cb0600008623b20000010003136f3e2d479d001ac5b480002208004000862007800002c001fe1ffbff079d618087c010002000f3e00b0000007fec002189ffe000,
   0xc0223fc000c2c08cb3c0098c7f78f00f01f7fdc24f0f36060ae3bc02888c1b0bbc103e2000fe0f0fe0a000ffff4cfc000c000000c0403c3000080f7fc0000f01fcff00000f300dff3fc3fff37bfc3cffffff3ff800f00030daf300000003dff3fc3fff37bfc3cffffff3ff800f00030daf3000000035ffefc3fff3fbff0c3ff13f3ff840000030caf0cf000803200000000008000000000002000ffff0fc02000f3ff0cfcc0223fc000c2c08cb3c0098c7f78f00f01f7fdc24f0f3602a061155c203291abb550149c285402854a30a05f744cd4c55165cdcd4615c95e0ff45be8183b4880cfac52832a2c90b18004009c3d3c3dfffc7c1809f00f0d003a0f0effeeff5fe9caa2313808ec403aaa2e3de7d50f2ff873b92c11932eff3fc003f36ffc3cfc3fff33f800ff00308af3000f00031f4340009312284ec212a80d17c5552d05f25b1126119902fd1d0003f76bf435dc3f67102b010004a048ef8806a20360ae3bffe88981b0bbfd03e2c00fe022fe0b000fff44cfc45416981010800cc420aa80efd4d194ba5fdf91320119f820ae1000288a81b0b9c103e1000f1000fe04000ff064cfc200000000008000000000001000f00f0fc08000f30f0cfcdfd1c7ffff777f435c3ff67342b0ff444a0f8ef88f2a2030b18004009c008ec403aaa2d809f00f0d00873b92c119322330c003c33c0cdc680190300c83f000000323335f005600f1003c00000280000000803c3cf0000000c5f0f3003000f0e7febc3c03d3c3dfffc7c2bc78fffffff3a0f0effeeffc02effc000c280b0f3c0118c7f44f00f01f4fd0c4f0f8602020c2800000c0d0fc01c4000c40ff0f0cf320304f0446c000003c000008040000008000000f0f0fc0000000fffcfc5ff1fc3fff3f3fcf43ff33f3ffbf0000030faffff000f03ffe3c28000032bc3cc00c40280480f0f03f05000200220300003c3fff3c804003ff33f000000000030000000000f03000c000000c0403c3000080c0000000f01f000000000300001003c00000140000000803fffff0f0fc0fffffffffcfcc0223fc000c2c08cb3c0098c7f78f00f01f7fdc24f0f3601fd1c03fff757f435c3ff67142b000444a0d8ef8802a203000c000000c0403c3000080dffc0000f01fcff00000f300200000000008000000000002000ffff0fc02000f3ff0cfcdff3fc3fff37bfc3cffffff37f800f00030daf300000003000003c00000000000000800003ff0f0fc0300fffff0cfc200000000008000000000000000ffff0fc02000f3ff0cfc000c000000c0403c3000080fffc0000f01fcff00000f300,
   0x30000000000002004000500000000003e3ef3f4dd8b879e1fe00000000040c0000008222220104001800000000003fffffc000003820e018c60190c90fef0f3cf0000000000000080000000000000003ffffff8000000d9fe6f36f00ffffffffffffdfffffe37fffffffffffffffffffffc7ffffffe001000002dbc131fcc48db0e0425dc1960a400257fe03bb8c9465362045d2121c04ef97019c0054812421ff80650890e00d821a9833c8f8b6200001848559d12d0ffe3184e7fb9bd01c7446520910271013aa413d1f896540302141cda6f362909c64b401a698f210da02c68f7993d98003c43707a9eb9cfe626a240ed17009c13140048d8f20422029ee16483d980203837c949eb820462602180567074100f0937c242d800065006040ed822f05d3c1060624853f84948206fd0f2020004210890202420012100809181273efa74b9cba792d3e28cc4303606dbcffafcfe35b0e7ffddc417e9f10257ffeefb8de76537bc85d2b3fc989f90016404558118e1908202888f6013d99a83300808b9e81ce0626544012970d4103af93635b0d807ddc00605f10256f05ef810e765485285d34820989f90200004000198000000000000000001bc25300f0f99d49e206268062912f07df9cf03cbc2433ff80657710c0ed8210d8d3fff60627601f849ff9d6fd0f98d6cb401a2b843105604068f5b33998021445716b1479ede665e142e7361800678dcfc25bce38ff98dfef7fb67c49410c8200e00860b098800006400000000000000000e383b9c0000000000dddd7ddf7777484100001f11f87f87ff2924efffdfd30c7c467601180d9037ea693b1f89ef0010111b8ea67b638ff2924efffdfd30c7c467601180d9037ea693b1f89ef0010111b8ea67b638b02002008088000040045611190d883362ed37cfd8f859a5ba6384160364212f0c32000000218780660000000003bc3cf3fcff0f379e1fe6dfffffffff800678dcfc25bce38ff98dfef7fb67c49410c8200e00860b09880000640000ddbf5dd7776ff7eeeea31eea6f2774ff7ff7f5dddbc7ffbfe9c0000000004b8bf0fe7e25b267dfc88016a8f11252ffeeeb09a727373c0488fbe999bbd800678dcfc25bce38ff98dfef7fb67c49410c8200e00860b0988000064000b02002008088000040045611190d883362ed37cfd8f859a5ba638416036426d090c4303dbc1278000120108049801001100f0690c40020002800001000800678dcfc25bce38ff98dfef7fb67c49410c8200e00860b0988000064000000000000000000000000800000000043c30c0300f0c861e019000000000012f0c32000000218780660000000003bc3cf3fcff0f379e1fe6dfffffffffcffffff822222c10400007ffffffffc3fffffc000000020e01fc00100000237210467ddddd2083806700100001005c84119170164041001099fa6f36b0000000000000000000000800000000000000000000007ffffffd9fe6f36f000000000000001e787f980000000003fffffffffffff8000000260190c90fef0f3cfffffffc00000037ffffffffc0000003fffffc0000000e00100000210f0c3000000021878064000000000000000000000000000000060190c90f00000000000001e787f98000000000000000000000000000000260190c90f0000000000000000000008000000003ffffffffffffffffffffd9fe6f36f0,
   0x1410a8c1080410b30f3ff8f0210f107105f13f50e1054018f0f03f0f107404c00040a5250000000d0fcff8f0200fca819d3e4a00041d115bf0f00f0f40f0053f43c3fc3c0fc7fc3c0380a0300300063104100401301c0dcc07c3fc3c05d2def4030fe8a80ff04a1eaf0f00f0f7030a1067c3cc3c3fc3c03c3fdc0c01e207fc04383c3fc3c03c3fc3c0015e07207d8210c3ffc03f7fc3ff7c3f40349217417616093f3fd7c13d3fd3d0037f94013c00070801230a01070f106f000d27015293492f1f48a0f4c07fc780a50540010f34b0a84003a16083c129b95083d56b23f903d340cc00dc0c00cc00c0cc00c80c00cc00c0cc00cc0c00cc00c0cc00cc0c00cc00c0ff00ff0f00ff00f0ff00ff0f00ff00fc00cc00c0cc00cc0c00cc00c0cc00cc030033003033003303003300303300330300330030330033030033003033003180f00ff00f0ff00ff0f00ff00f0ff00ff0fc03fc03c3fc03fc3c03fc03c3fc03fc3c03fc03c3fc03fc3c03fc03c3fc03fc000000000000000000000000000000000c00cc00c0cc00cc0c00cc00c0cc00cc00ff00ff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00ff087c000000000000000000000000000000000b430d2ec040a50cf703af00901fa0080d0f80401f0d40a04f4780000f0f443000405fd01000500f202e5e8a10af9a0e0d0d60040f5d00600f2f04000f0f00403c00c68083f8d0d3f80090808738d28383c3c42d03d3e12803c1d03c0341f00c008ff9a0f7f0c1efa40705a0c40e81f7285e1e83443c1c03c03c3d6e003c3c03d3cc04d283040e904ec430d3fc81d2d70c3efc1083bc3e03d47f302043bc3c01c3fc0a13c2c03e9641f00713fec3c3c6c20f0f40f03f0fb3041f0c10f00f0f121424f0a003f00c340085b98003d10c30c883c3801c03c3d00003c3c01c03c6d0000e4ecf7dffff7feccd80ce48f8ef0efcefafcc4afeefabfe3ee2cc4ffecf8fff3f00ff02f1ff02ff2f11ff11f1ff03ff33ff11dfff1afeb0cace2bdfef0eefe06ff7f3f7af00b3027177ffffc7ce73c7fcb3e2ffafc03302bfb3eabfefe2f303ff3ff03ff2f00ff11f1ff22ff1f00ff01f7bfd3fffbfffffb3f7ff3bfcfebffc33ebff33fc3fa3fe3bfbfe33fdff07fefffc13fd4a87fc0abdf84cb4dfc6bfde9fcc0c46afe068bec2e8ccaebfa43bff837fcfff8ef0ff0cff8fdfff2ff5ffcfffbf81ff1ef1ff0cff1f80ff8fffff8cf78bcbfde9ffd3cd64eec3caa94fc08fc6cb117f4fa00083b9003733534d4093bf04cf4544fc311003139f4404f03344f40300fdff6400fccf0104cecc0000ecdc0005133264443213005c337ef00035f3080000ec8901ccccdb0000ec090c0cc2d16cd11104ccf3002eddc601d4c7d11037dc0cede0100ccce2040fecc8444ccec547b04c033ffc2003bb30cc0f3bbc7c03700733bc0007b7b048473330400bff3c01090810826030027cc7b4a856613c02fc10c62511137fb001bcc6070c0368f021fd0302ddcccfcedcfd0120ddcccd44ce44ffff40dfcccc5500efec10d1cccc280e0c402bddfbaa0d6402200a40baa3c64e493a0fe3400004c00f30870210f004801ff540010fda8104077000000ff0b00fff004200000008fcace40ea000f00ae04fd094400fdbb0000df4a0000ff0f000080d4088100c3bfc08084089080c53b813fd141003fc004013de200009dc0000380f01af80cc40ead00000acbdd840a2821dc3c8403defc0003fe91c103fefc100006ad40840c0d4c8372ec3fcd13d04c03fd400003ff7c1403f0478003ff7c00000a8901397c00020046043d3c43c02200ff0d00cbffc06400fc4f00acff4904d300ba4300fcbf507309075320ccbf00b03fb78002bfc478003ff7c0003ec4280ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000000000003fffffffc00000003fffffffffffffffc000000000000000000000000ffffffff000000000000000000000000000000003fffffffc00000003fffffffc00000003fffffffc00000003fffffffc00000003fffffffc00000003fffffffc00000003fffffffc00000003ffffffff000000000000000000000000000000000000000000000000ffffffff0000000000000000000000003fffffffc00000000ec64ff5fffffffffc80ce4829fe0e0bffcbabb50ffffffffaea8fb0fef800bffd20ffb08fffffffff933f71dff503b733222ab0affffffffa302eb0fff000bffffffffffc00000003fffffffd4442e46cac0082ffffffffffa919c3bbfb32fca337003b72ffffffffbf053b7382e3ff29bffffffffff9fff33fffffffe7f83822ffffffffee3fbfe87fffffffe86002ccffffffffc7fcffe2bfffffffc7c40ec8ffffffffcc283fc83fffffffd90002d08ffecfdab34033147efeedfab5313bb7f2b0020bf2003fbaaea4670ee0f33ffd74dc00edcbc00ddc2efc14edcffcfdcf5bdd6c7f6cccb3bbccfb0060818ca0ac8cfc8988dc33dccf33ae88c8c323803833123dfb4433fccf333502c4113360183301222328cc3333cc90026f3ccc04c3ce730cecfb00c00008330cecfb1c040e4268c0000cccf3332ed99510d88fb32313bf3021a3233ccce33733608b746c0ec65fb0cccf3ffcaccfbb30cccf3abcb08260cf33bcccc3b7b084cf3330cc86cc2ccdcf3b30ce6f033238cfb7b8de6c0c22bf30ceef3003b3fc03bccecf3d13203d08fd20319904cffd54fd22139940df774e67333373ec00c86622676022c300ccb14ecc422f9d089901ecc1020ecccb90c6a750299468b6666aa000c97428a6068d8218888238821228f2b0088ae882b23999324601957931942bf00401957931963c820aa8cba8acdb28802aaa8228a8825267b3b2e7200c024267b33a673046660a22aeaa34ce2220ce328aaa30c3322064f7911972b0c4421b779119f79350e413d9a82cdda21ddde20cf22e0cf20cdce28c3b770c3fc4087c58912349fdd1359def0998ea89ac02c8f248d8bfd9ab37188cad5ca6d1c0205be0889983374d5e34e987777893380082b8a7777a976b8b1237364667b6813a926233a25224221da31c1bb3718a30898b70bbe3318aa0898e85000000000000000000000040000000000000000000000000000000000000000033333333333333333333333333333333000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033333333333333333333333333333333ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc00000000000000000000000000000003333333333333333333333333333333183333333333333333333333333333333333333333333333333333333333333399c0000000000000000000000000000000013bb03b1300b313337f31b7d711f3f37037777387503305f537737307f57f4cfcccccceccccccccdcccccccccccdcccc36df7657477e13337fff36c31379b7398c80cc85cdffffdfcc80cc05c0ffd1dd3dd5dd54ffffccddcdc2cd04f4dddcee5cccecccdccfcccecccceccccccccccdc37f7f33b3333333ffffff3ff7b37f33f3373733333737337b777f33733b7ff33039c4d393403cc15cd77067444174cefc17f515d5d57c804573f417c0cd6ad0e3cccfcedcffcfceffdccdecdccecdccecccdfddccdfccccddcccdccdcddffcc6e3e008cebccff66dc5402eceb53b66f355139b01201202203326951f6413062e51031111211103201f4b1111a8194f65898a444488558a8844ae444488558b88455046ee15de1a55b21966aea1021b912d0422aa8c6ba6e67d8422aa0462a640792473fb055de6445dc560ab055495446e5d5888854a8e4448a558888d58a54c49a11ae6a9d221555665df66a5d7215d566953b73153bd5117e113763117b91bd3b8b180968900a4491d451403dc00f554988fd5504d9464002469901252ecf3c2e2885757987789886f9a5575b856a9a865ea4644ea4e8aa844aa5c45ba44b9ca229819154985590095521a75490a10096c50a1100300201411155aaaa7d20bd15200003120a1120021655ffaa5d045554140aea8f80aa0a80a555aaae55500d4d888944e505de1900f455eeaf554155550f6a95556a9d6eaa95481500001422c00050337a11194a10bc956aab9550845535680040d8805a0ac6e55aaaa5d2a9e0b826ed7556a956aaa95436dd7f58d4169547fd55d7fd57ffbd568408d00903943906a95556a956aaa97443b5e80014948f77a97d56a9d6aaf9568620002842842c4250810015d5cb1f458b01029b08351b4e00654201c52812581754430eaec63582356909f729797e511a0220012290556e200000021200220008008aa200000200455555555555555555555555555555555aaaa008aaaa28a20ba030000aaaa00005555555555555555557555555555555aeaaa00222a28a2002eaac2222a2a800015555555555555555555555555d5556ab8aab0000aaaa00008a220002aaa60000155755555557555555555555555555554080000c0400880010222300000000001555555555575555555555555555555540008045400080110000000040000000055555555555d55555555555555555555000004040000000400080005000804201d5555555555555555555555555555577e464ffdfefffffcc884cf5d2cee0f1dea8aaaabaaaa8baa9aa22eea7aaaaabbbf5bdf87f5ff57fdafb10d13fdff77f73aaa8baaaaaa8ebaaaa8abaaeaaaaaaa53fff3f7ff61959223ffd15ffd75dffc6eaaaaaaaeaaabaaaaaa8aebaaa2aaa95677f57f73f455531ffff55f77f5517477fbb9bddfbbbdfffbaaabbfaaabaabebaaa2ae6a82ee22e2dfe8832efec7713ccfeaffea2affc8becbaeebeefffeabfbec5093eff7791387fb10cffdb3314c7b1dfefeffebaaa22aa2eefeffebffbab3bb35fcff3f7055cdbf41a3bc645b019e7de7eabebeaaaafeeeafeeaabeeaaefea8de4e0a7cff8f41ebc083ce8802e00e0c10afccfa0ee0ab0e8e020340fe0f40fc3f000a02f10f00f0201cff8102f003af19f311af0011fe10ba0e00d0ef0e00e36c3433c380c07302417bca3f07f240473c83c07c2fc000c0fc702a83c061332fe13ff03af0f00ff11a10f00f01f000a00f783cc3c3bc3c0383ffc3383e22bffc7383c3303c0383fc38383de3f1ffc422cfffd00176843ff681f440b51d7697dd5c9030456c1050bd01280ffa83a7f803b370c2ffae10f00c0fff0fd220f52f34f2bff18a1ff10ffcf81a80ff0f10f38c0780083dd5c8100d58d6cbfd6a8ffc900509a044559a47abeb440008a0788ae8518aa80202aa00a8aa030077aa0dae0001bea0bfda2affa02af051008415da5d5d22ab00b0af8ab9aaa000ceaf04eb0000a72a95156a9c0c08001d7d00955637d542faa22a3b882abaa88028ab903a000015622555d225400063f55a00a5da0db5e22eed3154a9128aa91022fffe0afc03c3eff404c3d44777b457c082785f83d13d8ea85542285688a86107bfe856bc81dbfd003946a1d002d153908aa93a63c47a57fad455bf80e33f00ceabaacbaa301bee2074572bd000981d43f6e94e0e83345737e81cbfa83bfec40f6aaa946a84542c90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffc0000000000000003fffffffffffffffc0000000000000003fffffffffffffffc0000000000000003ffffffffffffffff00000000000000000000000000000000ffffffffffffffff00000000000000003fffffffffffffffc00000000000000001b1b082100000033ffffffff711f1f755501305f1175471cffffffff117ff4000f4005d5000fd00dffffffff00afc58ccdce4500745d1454ffffffff44fff54f7fffffffffffffffc0000000000042010551d00533df41d43fffffffc1eedd35cc00e858d0ff4a8e4ffffffff7f3c01d67fffffffffffffffc9fcc2df1c43c3c07fffffffffffffffc055cc420459c1003fffffffffffffffc43b4ba0000360633fffffffffffffffc0f751401100405080103020477df1f67010057315d9db91f15474014cf7d075015554704ff44bfaaf003a16343fd2a391003756323fafffb64444557565577544804cff704440715400000010000010010000440500000111ffbf50dffff7df70fb125115ffff5551000010000000410000201004000000003fff15777e39f3003fff97777f7fd544400000004000100000000410008000002dfff5551feff5115df775557fff35455d11315551117555100011500010014100080440804408c055422324544551144540554000556014410441445554015144501945555119055110455511114451095454554100080000445455415510111115545515505545154109144451091428cd401414000054440544001440045402544445dfe4455554c00045f7004005048000000000000001000000000000004000040af200000208f04edaeea0000eaae000040440002000000000400000000000000ea8881c40cffc000688880802abb8000100100000104000000000002000000000eaaf0100aeea2088aaac0228afa28002000840020000000006dc000004010041111400015514c0111103c0000144c0000100000000014000023800003000000055100000154000080d03c000004220000000000003364000000000000020400004043000044500004705302004080800030000000003800002000000100280ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffc00000000000000000000000000000003ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffc0000000000000000000000000000000008880881000800000000000000000004ffffffffffffffffffffffffffffffff00000020000880081003000000000000ffffffffffffffffffffffffffffffffc0000000000220020400c000000002003ffffffffffffffffffffffffffffffff200100000000000000000000000400083fffffffffffffffffffffffffffffffc08000040400800090220102000000003fffffffffffffffffffffffffffffffc08080454000801100080000400000000ffffffffffffffffffffffffffffffff000004040000000400080005028804203ffffffffffffffffffffffffffffffffecccfdcfcffcceccdcccec8fcefccfccfccccccfcefccfececcccccfccfccffc00000020100020020110011010003003cffccdfcfccfeccccceccdfcfccefcc6f37f337b33333333337f33ff3f333f33f33f33fb3f333333f33f33ff3f333339f3000300200000110100220010000001078013c0383fc03b034033800c2bc00302803300003a0023838023001c30402fc0010014804000801c04c00dc0403dc03cc0cceace0ccbccecccccebce4cffccf70cf008e00000c0080df002f0500cf00b081001e01000c001080008f0f008c000bc03dc03c13c024c2c00a800c008006c3133303313003313333331371311333330333333031033013133333303313300300000020000000010000000000010000321332130332133333333203133133398c80cc84cccccccccc80cc04c0ccc0cc0cc4cc44ccccccccccc0cc04c4cccce650002000100300020000200000000001004c4c0080000000cccccc0cc4804c00c00404000004040048444c0040084cc00008c4c080400cc04cc44044444044cccf37f737f7f77fb37773f737f3ff7bf3fb00030210330302331001201002010020001311001300001100010010113300080c008cc8cccc44cc4400ccc840844c04500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000044c072fcf47ae0cf80ca40f9e10af0e0a0c844f1e0a4fa34e4c840f0c084f33004f50df1f005f02212f518f1fa09f030f016d0f015f0b6c0c220d0e000e0e46ff430742c03b10133b43d3c044fb1043c30207eec013202bc30293fec203302df0ff09f02700f11ff4f725f0140ef107f47e12bf783c3c3bfc3c317e0c283c03fffc30fe83383ea07efc20ffdcb1feef3c02fc14abbc022bdc47080c7fa83c29ffc0062bfec40aae6dcc0b2bfac3fffad70c0f48ff3f00bf081d0f12ff0f0c1f1b28ffa10fff003f0188bf880fdf083f488083c29fc100d242c000829cc004d040be464a05f34ff00ff000c088221e000bf01ba545010ffa8ff40a8000f00800bffff0f040800ff00ffca33401d005000730422090a00ffbbff00024a0f00000fffc0bfd43fc100038000bfc43fd0840506c100116fc03fc03fc111a23b80b3000a33800017280ff40ffd0050073bde34029823fc3ffc039eff3003fe93fd0382fe2c03feaffc87f80e8483feefffce03d0cc03fd43fc03cf7e2803fc47fc00437c8c03fe8bfd3a80008203fe07fd3c03c10800ec0dabcb03c04700ee4fabac13497fd300babf0003bfaa734607ee2033bf577000379c8280c442c00177dcc00fc435b444408814455000000040000040000040000ffff0000ffff0000ffff0000ffff004000200000800804ed0000000000000000ffff0002ffff0000ffff0000ffffc000c00001c42002000040000080020000003fffc0003fffc0003fffc0023ffff0000000001000000208800000228000800023fffc0023fffc0003fffc0003fffc041000400014000801101020000000000003fffc0003fffc0003fffc0003fffc000404540000011000800004000000000000ffff0000ffff0000ffff0000ffff0000040400000004000400050200042000003fffc0003fffc0003fffc0013ffff1b935dfe0000554c27f35f70600f5048fdff0000effd0010bf770000ffff040000f0af20e000208f10ceaeeae00feaaefdfd4044fffd0000ffdf0400ffff00000000ea88bfc0ccffc400a888ab00eabbbfffd0013fffc1043ffdc0003f5dc0000c80feaaf0fccaeea4000aaac00d8afa2bdddc0087ffdc0003fffc6dc3fffc40100c051140440d514d4771103c4110144ffffc1003fffc0017bff02383ffff00033c095100017d54017044d03c00400422ffff0000ffff3364effc0000ffff0204d400404300fc44501509705301cc4080bfffb0003fffc0383fffe0003ffec0280ffffffffffffffff000000009fe0e0bfffffffffffffffff00000000ef800bffffffffffffffffff00000000ff503b73ffffffffffffffff00000000ff000bffc0000000000000000000000014442e46ffffffffffffffffc00000003fb32fca3ffffffffffffffff0000000082e3ff29800000003ff9fff30000000027f83822c00000002e3fbfe840000000286002ccc000000007fcffe28000000007c40ec8c00000000c283fc800000000190002d080000000034033147000000005313bb7f000000002003fbaaffffffff0f33ffd7400000003c00ddc2ffffffffffcfdcf5b0000000000000000ffffffff711f1f750000000000000000ffffffff117ff4000000000000000000ffffffff00afc58c0000000000000000ffffffff44fff54f4000000000000000000000000000420100000000000000003fffffffc1eedd35c0000000000000000ffffffff7f3c01d6400000000000000009fcc2df1c43c3c040000000000000000055cc420459c1000000000000000000043b4ba000036063000000000000000000f751401100405080000000000000000010057315d9db91fffffffffffffffff15554704ff44bfaaffffffffffffffffd003756323fafffb6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffc00000000000000000000000000000003ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000008000040400800090220102000000000000000000000000000000000000000000808045400080110008000040000000000000000000000000000000000000000000004040000000400080005028804200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
   0xb1010401f3e03e56184bf9e84b55654255141697a02f62810411c4312d458503e3e7afa0a17bf80c2c5a5efe7a01e8585f80dc4303e0104f9e8104001c0f8f800500020007f,
   0,
   0,
   0xa4161209a18198426406a421,
   0,
   0,
   0,
   0,
   0,
   0,
   0x3ffa0e821284ba0a80ff848ffbdfa084a5905ba0e82a005a593fe5956ea0e8259f8016e83e0076f705af707be0a800e0115bbdd0a0081df80010041e,
   0x1c203ffff8071c103f1dc0e0489807fffe0080381c81c1031dc0e00040f80f80c4838103,
   0,
   0,
   0x8946644689099881464664a1,
   0,
   0,
   0,
   0x6809121221a15298a4640609,
   0xf1435358312112dcf464070d,
   0,
   0,
   0,
   0,
   0,
   0,
   0x8bcee8f29b128b94c1f281a4,
   0,
   0xe00028000000f01e1fc03f8780f0031b414f6e81c0a10f12800d5325a5354d159636dc96c74491b94086b013001e03c2443350514180b47fb85c0a104d9c176c1805c0001fc3ed2c5aa0021ac04dd1246e51458d8ce36dc96c021ac04e36dc96c0a1660f1d1246e556a0222030da92ca000ac3055656f395a00820d12062500009c0d285d8fcfe1e03c002c7fa001e1fc00000000fb4180801281800001e000000007ffffe1e03c0000000f000003fc0787f00,
   0,
   0xf0000000e00ff00fbd83e19a0878003c80ffff800020000000020461e67fc3fc07fc36aae410e48889ddc9311124444951111100ffff800020000000021720bfa3eaeeaeefb810080002fceeecea3f9dfd9c0bfb43ff40000000005ffffffff60221ffffc044044c37abf723f4eeefffef0222000203bfbfffbe7fffffff9ffffffffe00000000800000000a6ea0dcaf8998ddd8e00000000800000000a32280022302220221eafdc8fd3bbbfffbc87007807f00001000e00000000800000000f07787f0211d000d00222000203bfbfffbe800000002000000000000000013fffc00000000000000000ffff1fffffffe7ffffffffc4cc3bb9f01101114e0221ffffc044044c33abb101b422233323204020000bf3bbb3a8f10801eff1f000f20e0221ffffc044044c370080788011ef00efbf9dfd9c0bfb43ff4080887ffff01101130dfffe00003fffc0002000000000000000008000000017fffffffd00007fff80000ffff400000001000000001ffff80002000000000000000007fffffffe8118799ff0ff01ff0e1720bfa3eaeeaeefb000000001ffffffffbfffe0000800000000,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0]

private theorem swatches_ok : allChecked colorBook swatches = true := by decide +kernel

end Ink

theorem colored {g : Core} {t : ℕ} {ms : List ℕ}
    (hg : (g,t,ms) ∈ colorBook) : Colorable g t ms :=
  Ink.all_sound Ink.swatches_ok hg

end Chroma.OS
end

/- IrisCap -/
section
/-! Identify the old indices of the replacement vertex or triangle,
then apply the corresponding deletion certificate to the retained shore. -/
namespace Chroma.Frame.PortCut
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S : Finset V}
    {a b : Fin 3 → V} {z : V}

theorem reply_edge (h : G.PortCut S a b) (hc : G.Cubic) (e : G.EdgeCap S z H)
    (bad : ∃ s ∈ tripleExceptions, H.Has s) :
    (G.restrict S).Covers a Border.Extended := by
  obtain ⟨s, hs, f, m⟩ := bad
  have hz : z ∈ H.verts := e.verts.symm ▸ mem_insert_self _ _
  rw [m.verts] at hz
  obtain ⟨i,hi,he⟩ := mem_image.mp hz
  refine (triple_point_reply hs (mem_range.mp hi)).sound m
    (eight_well_formed _ (tripleExceptions_mem hs)) (singleton_subset_iff.mpr hi)
    ?_ ?_ h.injA h.port_card (fun _ hp d => h.offers_permute hc hp d)
  · rw [G.restrict_verts h.sub,e.verts,image_singleton,he,sdiff_singleton_eq_erase,
      erase_insert e.fresh]
  · intro x hx
    rw [G.restrict_verts h.sub] at hx ⊢
    rw [G.restrict_nb hx,e.nb_inter hx (Subset.refl _)]

theorem reply_triangle (h : G.PortCut S a b) (hc : G.Cubic) (e : G.TriCap S H)
    (bad : ∃ s ∈ tripleExceptions, H.Has s) :
    (G.restrict S).Covers a Border.Point ∧ ∃ p, (G.restrict S).Offers a p ∧ p.Extended := by
  obtain ⟨s, hs, f, m⟩ := bad
  have hs' := tripleExceptions_mem hs
  have far (i) : b i ∈ G.farTips S := h.farTips.symm ▸ mem_image_of_mem b (mem_univ i)
  have index (i) : ∃ j < s.length, f j = b i := by
    have hx : b i ∈ H.verts := e.verts.symm ▸ mem_union_right _ (far i)
    rw [m.verts] at hx
    obtain ⟨j,hj,he⟩ := mem_image.mp hx
    exact ⟨j,mem_range.mp hj,he⟩
  choose u hu eq using index
  have adj {i j : Fin 3} (ne : j ≠ i) : u j ∈ typed s (u i) := by
    apply (m.neighbor_iff hs' (hu i) (hu j)).mp
    rw [eq,eq]
    exact (e.tip_adj (far i) (far j)).mpr (h.injB.ne ne)
  have ok := triple_face_reply hs (hu 0) (adj (by decide : (1 : Fin 3) ≠ 0))
    (adj (by decide : (2 : Fin 3) ≠ 0)) (adj (by decide))
  have tips : G.farTips S = ({u 0,u 1,u 2} : Finset ℕ).image f := by
    rw [h.farTips,show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp only [image_insert,image_singleton,eq]
  refine ok.sound m (eight_well_formed _ hs') ?_ ?_ ?_ h.injA h.port_card
    (fun _ hp d => h.offers_permute hc hp d)
  · simp only [insert_subset_iff,singleton_subset_iff,mem_range]
    exact ⟨hu _,hu _,hu _⟩
  · rw [G.restrict_verts h.sub,e.verts,← tips]
    ext x
    rw [mem_sdiff,mem_union]
    exact ⟨fun hx => ⟨.inl hx,disjoint_left.mp (G.farTips_disjoint S) hx⟩,
      fun hx => hx.1.resolve_right hx.2⟩
  · intro x hx
    rw [G.restrict_verts h.sub] at hx ⊢
    rw [G.restrict_nb hx,e.keep hx]

end Chroma.Frame.PortCut
end

/- IrisShore -/
section
/-! Both completions of either shore of a large three-edge cut can be
coloured. A failed triangle completion still offers a supplementary word.
A failed point completion would accept that word as well as every face. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S : Finset V}
    {a b : Fin 3 → V} {z : V}

structure ShoreReplacements (G : Frame V) (a : Fin 3 → V) : Prop where
  point : ∃ p, G.Offers a p ∧ p.Point
  face : ∃ p, G.Offers a p ∧ p.Face
  filled : G.Filled
  not_point : ¬ G.Covers a Border.Point
  not_face : ¬ G.Covers a Border.Face

namespace PortCut

theorem no_cover_of_offer (h : G.PortCut S a b) (least : G.Least) {Q : Border 3 → Prop}
    (ho : ∃ q, (G.restrict (G.verts \ S)).Offers b q ∧ Q q) :
    ¬ (G.restrict S).Covers a Q := by
  intro cover
  obtain ⟨q,hq,ht⟩ := ho
  obtain ⟨p,hp,hf⟩ := cover q hq.good ht
  exact least.bad (h.filled_iff.mpr ⟨p,q,hp,hq,hf.symm⟩).paint

theorem offer_extended (h : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3)
    (least : G.Least) (hs : 2 ≤ S.card) (ht : 4 ≤ (G.verts \ S).card) :
    ∃ p, (G.restrict S).Offers a p ∧ p.Extended := by
  obtain ⟨H,e,ch,lh⟩ := hl.tri_cap hc h.sub (by omega) h.count
  by_cases hp : H.Paint
  · obtain ⟨p,ho,ht⟩ := (h.tri_filled_iff e).mp (ch.paint_iff_filled.mp hp)
    exact ⟨p,ho,.inl ht⟩
  have he := least.smaller_large ch lh (by rw [e.card]; omega) (e.smaller ht) hp
  exact (h.reply_triangle hc e he).2

theorem paint_edge_cap (h : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3)
    (least : G.Least) (hs : 4 ≤ S.card) (ht : 2 ≤ (G.verts \ S).card)
    (e : G.EdgeCap S z H) : H.Paint := by
  by_contra hp
  have hb := mem_sdiff.mp (h.right 0)
  have lt : S ⊂ G.verts := ⟨h.sub,fun e => hb.2 (e hb.1)⟩
  have he := least.smaller_large (h.edge_cubic e hc) (e.linked_of_single hl lt h.left_one)
    (by rw [e.card]; omega) (e.smaller ht) hp
  have ho := h.swap.offer_extended hc hl least ht (by rwa [Finset.sdiff_sdiff_eq_self h.sub])
  exact h.no_cover_of_offer least ho (h.reply_edge hc e he)

theorem point_filled (h : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3)
    (least : G.Least) (hs : 4 ≤ S.card) (ht : 2 ≤ (G.verts \ S).card) :
    (∃ p, (G.restrict S).Offers a p ∧ p.Point) ∧ (G.restrict S).Filled := by
  obtain ⟨H,e⟩ := hl.three_cap hc h.sub (by omega) h.count (mem_sdiff.mp (h.right 0)).2
  have hp := h.paint_edge_cap hc hl least hs ht e.toEdgeCap
  exact ⟨(h.edge_filled_iff e.toEdgeCap).mp (e.cubic.paint_iff_filled.mp hp),
    e.filled_restrict hp⟩

theorem paint_tri_cap (h : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3)
    (least : G.Least) (hs : 2 ≤ S.card) (ht : 4 ≤ (G.verts \ S).card)
    (e : G.TriCap S H) : H.Paint := by
  by_contra hp
  have he := least.smaller_large (e.cubic hc) (e.linked hl le_rfl)
    (by rw [e.card]; omega) (e.smaller ht) hp
  have ho := h.swap.point_filled hc hl least ht (by rwa [Finset.sdiff_sdiff_eq_self h.sub])
  exact h.no_cover_of_offer least ho.1 (h.reply_triangle hc e he).1

private theorem completion_words (h : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3)
    (least : G.Least) (hs : 5 ≤ S.card) (ht : 5 ≤ (G.verts \ S).card) :
    (∃ p, (G.restrict S).Offers a p ∧ p.Point) ∧
    (∃ p, (G.restrict S).Offers a p ∧ p.Face) ∧ (G.restrict S).Filled := by
  obtain ⟨H,e,ch,_⟩ := hl.tri_cap hc h.sub (by omega) h.count
  have hp := h.paint_tri_cap hc hl least (by omega) (by omega) e
  obtain ⟨p,hf⟩ := h.point_filled hc hl least (by omega) (by omega)
  exact ⟨p,(h.tri_filled_iff e).mp (ch.paint_iff_filled.mp hp),hf⟩

theorem replacements (h : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3)
    (least : G.Least) (hs : 5 ≤ S.card) (ht : 5 ≤ (G.verts \ S).card) :
    (G.restrict S).ShoreReplacements a := by
  obtain ⟨p,f,u⟩ := h.completion_words hc hl least hs ht
  obtain ⟨q,g,_⟩ := h.swap.completion_words hc hl least ht
    (by rwa [Finset.sdiff_sdiff_eq_self h.sub])
  exact ⟨p,f,u,h.no_cover_of_offer least q,h.no_cover_of_offer least g⟩

end PortCut

theorem Least.filled_three (least : G.Least) (hc : G.Cubic) (hl : G.Linked 3) :
    ∀ S ⊆ G.verts, G.cross S = 3 → 5 ≤ S.card → 5 ≤ (G.verts \ S).card →
      (G.restrict S).Filled := by
  intro S hs he ha hb
  obtain ⟨a,b,h⟩ := hl.portCut_three hc hs (by omega) (by omega) he
  exact (h.replacements hc hl least ha hb).filled

end Chroma.Frame
end

/- IrisSeven -/
section
/-! A prism with one edge subdivided and one rung removed.
Its three ports can all receive colour two. -/
namespace Chroma
open Finset

def prismSeven : Table :=
  [[2,3,6],[2,4,6],[0,1],[0,4,5],[1,3,5],[3,4],[0,1]]

namespace Frame
variable {V : Type} [DecidableEq V] {G H : Frame V} {s : Table} {f : ℕ → V}
    {S : Finset V}

theorem Copy.lift_restrict (m : (G.restrict S).Copy s f) : G.Copy s f :=
  ⟨m.verts.trans inter_subset_left,m.inj,fun i h => (m.nb i h).trans (G.restrict_sub S _)⟩

theorem Copy.size (m : G.Copy s f) : ((range s.length).image f).card = s.length := by
  rw [card_image_of_injOn m.inj,card_range]

/-- A proper copy with three missing half-edges is induced, since the cut
already needs at least three edges. -/
theorem Copy.induced_three (m : G.Copy s f) (hl : G.Linked 3) (hw : WellFormed s)
    (hn : 0 < s.length) (hs : s.length < G.verts.card)
    (hh : (∑ i ∈ range s.length, (3 - (typed s i).card)) = 3) :
    G.cross ((range s.length).image f) = 3 ∧
    (G.restrict ((range s.length).image f)).Models s f := by
  let T := (range s.length).image f
  have hlt : T ⊂ G.verts := by
    refine ⟨m.verts,fun e => ?_⟩
    exact not_lt.mpr ((card_le_card e).trans m.size.le) hs
  have low : 3 ≤ G.cross T := hl T hlt ⟨f 0,mem_image_of_mem f (mem_range.mpr hn)⟩
  have sub (i) (hi : i < s.length) : (typed s i).image f ⊆ G.nb (f i) ∩ T :=
    subset_inter (m.nb i hi) (image_mono f (hw i hi))
  have le (i) (hi : i ∈ range s.length) :
      3 - (G.nb (f i) ∩ T).card ≤ 3 - (typed s i).card := by
    apply Nat.sub_le_sub_left
    rw [← m.card (mem_range.mp hi) hw]
    exact card_le_card (sub i (mem_range.mp hi))
  have up : G.cross T ≤ ∑ i ∈ range s.length, (3 - (G.nb (f i) ∩ T).card) := by
    apply (G.cross_le_boundary T).trans
    unfold boundary
    rw [show T = (range s.length).image f from rfl,sum_image m.inj]
  refine ⟨le_antisymm (up.trans ((sum_le_sum le).trans hh.le)) low,
    G.restrict_verts m.verts,m.inj,?_⟩
  intro i hi
  rw [G.restrict_nb (mem_image_of_mem f (mem_range.mpr hi))]
  symm
  refine eq_of_subset_of_card_le (sub i hi) ?_
  rw [m.card hi hw]
  by_contra! hn
  have hb := G.bound (f i)
  have hd : (G.nb (f i) ∩ T).card ≤ (G.nb (f i)).card := card_le_card inter_subset_left
  have lt : 3 - (G.nb (f i) ∩ T).card < 3 - (typed s i).card := by
    change (typed s i).card < (G.nb (f i) ∩ T).card at hn
    omega
  have he := sum_lt_sum le ⟨i,mem_range.mpr hi,lt⟩
  exact (not_lt.mpr (hh.le.trans (low.trans up))) he

private theorem prism_seven_color (m : H.Models prismSeven f) :
    ∃ c : V → Hue, H.Valid c ∧ ∀ x ∈ H.verts, (H.nb x).card = 2 → c x = 2 := by
  let d := pickHue 10340
  have hw : WellFormed prismSeven := by unfold WellFormed; decide +kernel
  have hd : LegalOn prismSeven d ∧
      ∀ i < prismSeven.length, (typed prismSeven i).card = 2 → d i = 2 := by
    unfold d LegalOn
    decide +kernel
  let c := d ∘ Function.invFunOn f (↑(range prismSeven.length) : Set ℕ)
  have he (i) (hi : i ∈ range prismSeven.length) : c (f i) = d i :=
    congrArg d (m.inj.leftInvOn_invFunOn hi)
  refine ⟨c,m.valid hw ?_,?_⟩
  · intro i hi
    have ha : (typed prismSeven i).image (c ∘ f) = (typed prismSeven i).image d :=
      image_congr fun j hj => he j (hw _ hi hj)
    rw [ha, Function.comp_apply,he i (mem_range.mpr hi)]
    exact hd.1 _ hi
  · intro x hx h
    rw [m.verts] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [he i hi]
    rw [m.nb _ (mem_range.mp hi),m.copy.card (mem_range.mp hi) hw] at h
    exact hd.2 _ (mem_range.mp hi) h

theorem Least.no_prism_seven (least : G.Least) (hc : G.Cubic) (hl : G.Linked 3)
    (hn : 11 ≤ G.verts.card) (m : G.Copy prismSeven f) : False := by
  have h7 : prismSeven.length = 7 := rfl
  let T := (range prismSeven.length).image f
  obtain ⟨cut,model⟩ := m.induced_three hl (by unfold WellFormed; decide +kernel)
    (by decide) (by omega) (by decide +kernel)
  have ht : T.card = 7 := m.size.trans h7
  have hs : 4 ≤ (G.verts \ T).card := by
    have he : (G.verts \ T).card + T.card = G.verts.card := card_sdiff_add_card_eq_card m.verts
    omega
  obtain ⟨a,b,h⟩ := hl.portCut_three hc m.verts (by rw [m.size]; decide)
    ((by decide : 2 ≤ 4).trans hs) cut
  have ho := h.swap.point_filled hc hl least hs
    (by rw [Finset.sdiff_sdiff_eq_self h.sub,m.size]; decide)
  obtain ⟨c,hc',he⟩ := prism_seven_color model
  obtain ⟨p,hp⟩ := h.realizes_of_valid hc hc'
  have hm : p.Mono := by
    intro i
    rw [← hp.hue,← hp.hue,he _ (h.shore.left i) (h.port_card i),
      he _ (h.shore.left 0) (h.port_card 0)]
  exact h.no_cover_of_offer least ho.1 (h.covers_point_of_mono hc ⟨c,hp⟩ hm)

end Frame
end Chroma
end

/- IrisRung -/
section
/-! The seven fixed vertices of each prism pattern survive regardless of
the length of the subdivided rung. Only arms of length zero or one are
used to produce a copy. -/
namespace Chroma
open Finset

namespace Board
namespace ShortLift
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
    {P : Board} {v p : ℕ → V} {idx x i k : ℕ}

private def shortRow (P : Board) (i : ℕ) : Finset ℕ :=
  if i % 2 = 0 then
    ((range (3*P.size)).filter (fun k => k/3 = i/2 ∧ P.span k < 2)).image (out P)
  else row P i

private def PartialMap (P : Board) (a : List ℕ) : Prop :=
  let t := fun i : ℕ => a[i]?.getD 0
  (∀ i < prismSeven.length, ∀ j < prismSeven.length, t i = t j → i = j) ∧
    ∀ i < prismSeven.length, Valid P (t i) ∧ (typed prismSeven i).image t ⊆ shortRow P (t i)

private instance (P : Board) (a : List ℕ) : Decidable (PartialMap P a) := by
  unfold PartialMap Valid
  infer_instance

private theorem short_span (hw : P.HasWord idx x) (hk : k < 3*P.size)
    (hs : (P.withCode idx x).span k < 2) : P.span k = (P.withCode idx x).span k := by
  have h : armRep (P.span k) = (P.withCode idx x).span k := hw k hk
  unfold armRep at h
  split at h <;> omega

private theorem short_valid (hw : P.HasWord idx x) (hi : Valid (P.withCode idx x) i) :
    Valid P i := by
  unfold Valid at hi ⊢
  split
  · next he =>
    rw [ite_eq_left he] at hi
    exact hi
  · next he =>
    rw [ite_eq_right he] at hi
    exact ⟨hi.1,hi.2.1,(short_span hw hi.1 (by rw [hi.2.2]; decide)).trans hi.2.2⟩

private theorem short_exit (h : P.Chart R v p) (hw : P.HasWord idx x) (hk : k < 3*P.size)
    (hs : (P.withCode idx x).span k < 2) :
    readAt v p (out (P.withCode idx x) k) = p k := by
  have he := short_span hw hk hs
  unfold out
  split
  · next hz =>
    have hp : R.path (v (k/3)) (p k) = [] :=
      List.length_eq_zero_iff.mp ((h.width k hk).trans (he.trans hz))
    have ha := R.head (h.joint (i := k/3) (by omega)) (h.port_mem hk)
    rw [hp,h.dst k hk] at ha
    rw [read_joint]
    exact ha
  · rw [read_mid]
    change p (min k (P.mate k)) = _
    rcases le_total k (P.mate k) with hn|hn
    · rw [min_eq_left hn]
    rw [min_eq_right hn]
    exact (single h hk (by omega)).1

private theorem short_edges (h : P.Chart R v p) (hw : P.HasWord idx x)
    (hi : Valid (P.withCode idx x) i) :
    (shortRow (P.withCode idx x) i).image (readAt v p) ⊆ G.nb (readAt v p i) := by
  unfold shortRow
  split
  · next he =>
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    obtain ⟨hk,eq,hs⟩ := mem_filter.mp hk
    have him : readAt v p i = v (i/2) := ite_eq_left he
    rw [short_exit h hw (mem_range.mp hk) hs,him,← eq]
    exact h.port_mem (mem_range.mp hk)
  · next he =>
    have va := short_valid hw hi
    rw [Valid,ite_eq_right he] at va
    have him : readAt v p i = p (i/2) := ite_eq_right he
    rw [row,ite_eq_right he,image_insert,image_singleton,read_joint,read_joint,him,
      (single h va.1 va.2.2).2.1]
    exact Subset.refl _

private theorem partial_copy (h : InstanceOf R P idx x)
    (hp : ∃ a, PartialMap (P.withCode idx x) a) : ∃ f, G.Copy prismSeven f := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨w,⟨v,p,ch⟩,hw⟩ := h
  let t := fun i : ℕ => a[i]?.getD 0
  have valid (i) (hi : i < prismSeven.length) :
      Valid ({P with span := w} : Board) (t i) := short_valid hw (ha.2 i hi).1
  refine ⟨readAt v p ∘ t,?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact read_mem ch (valid i (mem_range.mp hi))
  · intro i hi j hj e
    have a' := mem_range.mp hi
    have b' := mem_range.mp hj
    exact ha.1 i a' j b' (read_inj ch (valid i a') (valid j b') e)
  · intro i hi
    rw [← image_image]
    exact (image_mono (readAt v p) (ha.2 i hi).2).trans
      (short_edges (P := {P with span := w}) ch hw (ha.2 i hi).1)

private theorem rung_partial (x : ℕ) (hx : x ∈ rung) :
    ∃ a, PartialMap (prism.withCode prismIndex x) a := by
  simp only [rung,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[2,4,0,8,10,6,9],by decide +kernel⟩
  · exact ⟨[0,4,2,6,10,8,3],by decide +kernel⟩
  · exact ⟨[0,2,4,6,8,10,1],by decide +kernel⟩
  · exact ⟨[6,8,10,0,2,4,21],by decide +kernel⟩
  · exact ⟨[6,10,8,0,4,2,23],by decide +kernel⟩
  · exact ⟨[8,10,6,2,4,0,29],by decide +kernel⟩

end ShortLift

theorem Among.rung_copy {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
    (h : Among R prism prismIndex rung) : ∃ f, G.Copy prismSeven f := by
  obtain ⟨x,hx,hi⟩ := h
  exact ShortLift.partial_copy hi (ShortLift.rung_partial x hx)

end Board

theorem Frame.Least.no_rung {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
    (least : G.Least) (hc : G.Cubic) (hl : G.Linked 3) (ht : 4 ≤ (G.verts \ S).card)
    (R : (G.restrict S).Routes) : ¬ Board.Among R Board.prism Board.prismIndex Board.rung := by
  intro h
  obtain ⟨f,hf⟩ := h.rung_copy
  have hn : 7 ≤ (G.verts ∩ S).card := hf.size.ge.trans (card_le_card hf.verts)
  have he := card_sdiff_add_card_inter G.verts S
  exact least.no_prism_seven hc hl (by omega) hf.lift_restrict

end Chroma
end

/- IrisExtend -/
section
/-! Completing the seven-vertex fragment with one new vertex gives a
colourable table. Completing it with a triangle gives the obstruction
tenB. The labels of the seven retained vertices stay fixed throughout. -/
namespace Chroma.Frame.SevenExtension
open Finset

def eight : Table :=
  [[2,3,6],[2,4,6],[0,1,7],[0,4,5],[1,3,5],[3,4,7],[0,1,7],[2,5,6]]

def complete (tri : Bool) := if tri then tenB else eight

def port : Fin 3 → ℕ := ![2,5,6]

private def tip (tri : Bool) (i : Fin 3) : ℕ := if tri then 7+i.val else 7

private def label (tri : Bool) (i : ℕ) : ℕ :=
  if tri then [2,0,7,1,6,3,9,8,4,5][i]?.getD 0 else i

private def edge (tri : Bool) (i j : ℕ) : Prop :=
  (i < 7 ∧ j ∈ typed prismSeven i) ∨
  (∃ k, i = port k ∧ j = tip tri k) ∨
  (∃ k, j = port k ∧ i = tip tri k) ∨
  (tri = true ∧ ∃ k l, i = tip tri k ∧ j = tip tri l ∧ k ≠ l)

theorem ports :
    (∀ i, port i < 7 ∧ (typed prismSeven (port i)).card = 2) ∧
      ∀ i j, port i = port j → i = j := by decide +kernel

private theorem layout : ∀ tri : Bool,
    (range (complete tri).length).image (label tri) = range 7 ∪ univ.image (tip tri) ∧
    WellFormed (complete tri) ∧ ∀ i < (complete tri).length,
      (typed (complete tri) i).card = 3 ∧
      ∀ j ∈ typed (complete tri) i, edge tri (label tri i) (label tri j) := by
  unfold WellFormed edge
  decide +kernel

variable {V : Type} [DecidableEq V] {G : Frame V} {f : ℕ → V}

theorem extend (m : G.Copy prismSeven f) (tri : Bool) (b : Fin 3 → V)
    (hn : G.verts.card = (complete tri).length)
    (ht : G.verts \ (range 7).image f = univ.image b)
    (he : ∀ i, b i ∈ G.nb (f (port i)))
    (hs : tri = false → ∀ i, b i = b 0)
    (ha : tri = true → ∀ i j, i ≠ j → b j ∈ G.nb (b i)) :
    G.Has (complete tri) := by
  let g := fun k : ℕ => if k < 7 then f k else b ⟨(k-7) % 3,Nat.mod_lt _ (by decide)⟩
  have old (i) (hi : i < 7) : g i = f i := ite_eq_left hi
  have fresh (i : Fin 3) : g (tip tri i) = b i := by
    cases tri
    · exact (hs rfl i).symm
    · fin_cases i <;> rfl
  have adj (i j) (e : edge tri i j) : g j ∈ G.nb (g i) := by
    rcases e with ⟨hi,hj⟩|⟨k,rfl,rfl⟩|⟨k,rfl,rfl⟩|⟨h,k,l,rfl,rfl,hne⟩
    · have hw : WellFormed prismSeven := by unfold WellFormed; decide +kernel
      rw [old i hi,old j (mem_range.mp (hw i hi hj))]
      exact m.nb i hi (mem_image_of_mem f hj)
    · rw [old _ (ports.1 k).1,fresh]
      exact he k
    · rw [old _ (ports.1 k).1,fresh]
      exact G.symm (he k)
    · rw [fresh,fresh]
      exact ha h k l hne
  obtain ⟨hl,hw,hd⟩ := layout tri
  have hv : G.verts = (range (complete tri).length).image (g ∘ label tri) := by
    have h1 : (range 7).image g = (range 7).image f :=
      image_congr fun i h => old i (mem_range.mp h)
    rw [← image_image,hl,image_union,h1,image_image,show g ∘ tip tri = b from funext fresh,
      ← ht]
    exact (union_sdiff_of_subset m.verts).symm
  have copy : G.Copy (complete tri) (g ∘ label tri) := by
    refine ⟨hv.ge,card_image_iff.mp (by rw [← hv,hn,card_range]),?_⟩
    intro i hi y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact adj _ _ ((hd _ hi).2 j hj)
  refine ⟨_,hv,copy.inj,fun i hi => ?_⟩
  symm
  exact eq_of_subset_of_card_le (copy.nb i hi)
    (by rw [copy.card hi hw,(hd i hi).1]; exact G.bound _)

theorem one_color (h : G.Has eight) : G.Paint := by
  obtain ⟨f,m⟩ := h
  exact m.paint (by unfold WellFormed; decide +kernel)
    (c := pickHue 37776) (by unfold LegalOn; decide +kernel)

end Chroma.Frame.SevenExtension
end
