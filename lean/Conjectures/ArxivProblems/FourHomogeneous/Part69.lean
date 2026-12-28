import Conjectures.ArxivProblems.FourHomogeneous.Part48
import Conjectures.ArxivProblems.FourHomogeneous.Part50
import Conjectures.ArxivProblems.FourHomogeneous.Part57
import Conjectures.ArxivProblems.FourHomogeneous.Part58
import Conjectures.ArxivProblems.FourHomogeneous.Part61

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- DivideProject -/
section
namespace Chroma.Divide
open Oct.Fiber

private theorem digit_lt (x i : ℕ) : val x i < 3 := Nat.mod_lt _ (by decide)

private theorem occupied {X x : ℕ} (h : X.testBit x = true) : X ≠ 0 := by
  intro e
  rw [e,Nat.zero_testBit] at h
  contradiction

theorem core_within {n M h : ℕ} {U : ℕ → Prop}
    (flat : Flat n h U) (inT : Within n M U) : Within n (core n M h) U := by
  intro x hx
  obtain ⟨hl,ht⟩ := inT x hx
  have shift (b : ℕ) (hb : b < 3) :
      (BlockOrbit.pull n M h 0 1 b n).testBit x = true := by
    obtain ⟨y,hy,hyx⟩ := flat x hx b hb
    obtain ⟨yl,yt⟩ := inT y hy
    refine BlockOrbit.pull_bit hl yl yt ?_ ?_
    · intro i hi hz
      simp [hyx i hi,hz,Nat.mod_eq_of_lt (digit_lt x i)]
    · intro i hi _
      simp [hyx i hi,BlockOrbit.move,show val 0 i = 0 by simp [val],
        Nat.mod_eq_of_lt (digit_lt x i)]
  refine ⟨hl,?_⟩
  simp only [core]
  split
  · exact ht
  have hs : (M &&& BlockOrbit.pull n M h 0 1 1 n).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨ht,shift 1 (by decide)⟩
  rw [ite_eq_right (occupied hs),Nat.testBit_and,Bool.and_eq_true]
  exact ⟨hs,shift 2 (by decide)⟩

namespace Image

private theorem fill_bit {X w r a : ℕ} (ha : a < 3) (h : X.testBit r = true) :
    (fill w X).testBit (a*w+r) = true := by
  simp only [fill,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl
  · exact Or.inl (Or.inl (by simpa using h))
  · exact Or.inl (Or.inr (by simp [h]))
  · exact Or.inr (by simp [h])

private theorem spread_bit {X n i r a b : ℕ} (ha : a < 3) (hb : b < 3)
    (hz : (zerosAt i n).testBit r = true) (h : X.testBit (a*3^i+r) = true) :
    (spread n i X).testBit (b*3^i+r) = true := by
  apply fill_bit hb
  rw [Nat.testBit_and,Bool.and_eq_true]
  refine ⟨?_,hz⟩
  simp only [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl
  · exact Or.inl (Or.inl (by simpa using h))
  · exact Or.inl (Or.inr (by simpa using h))
  · exact Or.inr h

private def base (x i j : ℕ) : ℕ := if j = i then 0 else val x j

private theorem base_lt (x i j : ℕ) : base x i j < 3 := by
  unfold base
  split
  · decide
  · exact digit_lt x j

private theorem base_zero (x i : ℕ) : base x i i = 0 := by simp [base]

private theorem base_addr {x i n : ℕ} (hi : i < n) (hx : x < 3^n) :
    x = val x i * 3^i + addr (base x i) n := by
  have he := addr_move (u := val x) hi (base_zero x i) (fun j _ hj => by simp [base,hj])
  rwa [addr_val,Nat.mod_eq_of_lt hx] at he

/-- After k steps, y's first k digits agree with x except at i. -/
private theorem reveal {n T u i x y : ℕ} (hi : i < n) (hy : y < 3^n)
    (ht : T.testBit y = true) (hf : Fixed n u x y) :
    (blur n T u i n).testBit (val y i * 3^i + addr (base x i) n) = true := by
  let stage := fun k j => if j < k ∧ j ≠ i then val x j else val y j
  have go (k : ℕ) (hk : k ≤ n) :
      (blur n T u i k).testBit (addr (stage k) n) = true := by
    induction k with
    | zero =>
      rw [blur,show stage 0 = val y by funext j; simp [stage],addr_val,Nat.mod_eq_of_lt hy]
      exact ht
    | succ k ih =>
      have prev := ih (by omega)
      have ho : ∀ j < n, j ≠ k → stage (k+1) j = stage k j := by
        intro j _ hj
        have e : j < k + 1 ↔ j < k := by omega
        simp only [stage,e]
      simp only [blur]
      split
      · rename_i h
        have he : addr (stage (k+1)) n = addr (stage k) n := by
          apply addr_eq
          intro j hj
          by_cases he : j = k
          · subst j
            rcases h with h|h
            · simp [stage,h]
            · simp [stage,hf k hk h]
          · exact ho j hj he
        rwa [he]
      · let z := fun j => if j = k then 0 else stage k j
        have hz : z k = 0 := by simp [z]
        have hu : ∀ j, z j < 3 := by
          intro j
          simp only [z,stage]
          split
          · decide
          · split <;> exact digit_lt ..
        have pre : addr (stage k) n = stage k k * 3^k + addr z n :=
          addr_move hk hz (fun j _ hj => by simp [z,hj])
        have post : addr (stage (k+1)) n = stage (k+1) k * 3^k + addr z n :=
          addr_move hk hz (fun j hj he => by simp [z,he,ho _ hj he])
        have hl (a : ℕ) : stage a k < 3 := by
          unfold stage
          split <;> exact digit_lt ..
        rw [pre] at prev
        rw [post]
        exact spread_bit (hl k) (hl (k+1)) (zeros_bit hk hu hz) prev
  have done := go n (le_refl _)
  have he : addr (stage n) n = val y i * 3^i + addr (base x i) n := by
    rw [addr_move (u := stage n) hi (base_zero x i)
      (fun j hj he => by simp [stage,hj,he,base])]
    simp [stage]
  rwa [he] at done

private theorem pair_bit {A w r a b : ℕ} (ha : a < 3) (hb : b < 3) (hne : b ≠ a)
    (hA : A.testBit (a*w+r) = true) (hB : A.testBit (b*w+r) = true) :
    ((A &&& (A >>> w)) ||| ((A ||| (A >>> w)) &&& (A >>> (2*w)))).testBit r = true := by
  simp only [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_shiftRight]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl|rfl|rfl <;>
    first | contradiction | simp only [zero_mul,zero_add,one_mul] at hA hB
  all_goals simp [hA,hB]

private def Enough (n u i : ℕ) (all : Bool) (U : ℕ → Prop) (x : ℕ) : Prop :=
  if all then ∀ a < 3, ∃ y, U y ∧ Fixed n u x y ∧ val y i = a
  else ∃ y, U y ∧ Fixed n u x y ∧ val y i ≠ val x i

private theorem line_bit {n T u i x : ℕ} {all : Bool} {U : ℕ → Prop} (hi : i < n)
    (inT : Within n T U) (hx : U x) (hs : Enough n u i all U x) :
    (line n T u i all).testBit x = true := by
  have hit (y : ℕ) (hy : U y) := reveal (x := x) (u := u) hi (inT y hy).1 (inT y hy).2
  rw [base_addr hi (inT x hx).1]
  apply fill_bit (digit_lt x i)
  rw [Nat.testBit_and,Bool.and_eq_true]
  refine ⟨?_,zeros_bit hi (base_lt x i) (base_zero x i)⟩
  unfold Enough at hs
  split at hs
  · rename_i hall
    rw [ite_eq_left hall]
    have h (a : ℕ) (ha : a < 3) :
        (blur n T u i n).testBit (a*3^i + addr (base x i) n) = true := by
      obtain ⟨y,hy,hf,he⟩ := hs a ha
      rw [← he]
      exact hit y hy hf
    simp only [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight]
    exact ⟨⟨by simpa using h 0 (by decide),by simpa using h 1 (by decide)⟩,
      h 2 (by decide)⟩
  · rename_i hall
    rw [ite_eq_right hall]
    obtain ⟨y,hy,hf,he⟩ := hs
    exact pair_bit (digit_lt x i) (digit_lt y i) he
      (hit x hx (fun _ _ _ => rfl)) (hit y hy hf)

/-- An input survives the pass when each active slot has the required
support or uses the designated exception. -/
private theorem pass {n T u m same x e : ℕ} {U : ℕ → Prop}
    (inT : Within n T U) (hx : U x)
    (conditions : ∀ i < n, val u i ≠ 0 → ¬ (m = 0 ∧ val u i = 2) →
      (i = e ∧ (m == 1 && val u i == 1 && same.testBit i) = true) ∨
      Enough n u i (m == 1 && val u i == 1) U x) :
    test n T u m same n T 0 = true := by
  have go (k X Y : ℕ) (hk : k ≤ n)
      (keep : X.testBit x = true ∨ Y.testBit x = true ∧ k ≤ e) :
      test n T u m same k X Y = true := by
    induction k generalizing X Y with
    | zero =>
      rw [test,Bool.or_eq_true,bne_iff_ne,bne_iff_ne]
      exact keep.imp occupied (fun h => occupied h.1)
    | succ i ih =>
      rw [test]
      split
      · rename_i dead
        exact (keep.elim (fun h => occupied h dead.1) (fun h => occupied h.1 dead.2)).elim
      dsimp only
      split
      · exact ih X Y (by omega) (keep.imp_right (fun h => ⟨h.1,by omega⟩))
      · rename_i active
        apply ih _ _ (by omega)
        simp only [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true]
        rcases conditions i hk (fun h => active (Or.inl h)) (fun h => active (Or.inr h)) with
          ⟨he,hh⟩ | hs
        · simp only [Bool.and_eq_true] at hh
          rw [ite_eq_left hh]
          refine Or.inr ⟨Or.inr ?_,by omega⟩
          exact keep.resolve_right (fun h => by omega)
        · have hit := line_bit hk inT hx hs
          exact keep.imp (fun h => ⟨h,hit⟩) (fun h => ⟨Or.inl ⟨h.1,hit⟩,by omega⟩)
  exact go n T 0 (le_refl _) (Or.inl (inT x hx).2)

theorem pass_y {n T u same : ℕ} {U : ℕ → Prop}
    (ex : ∃ x, U x) (inT : Within n T U) (loc : YLocal n u U) :
    test n T u 0 same n T 0 = true := by
  obtain ⟨x,hx⟩ := ex
  apply pass (e := n) inT hx
  intro i hi hn hs
  have he : val u i = 1 := by have := digit_lt u i; omega
  exact Or.inr (loc x hx i hi he)

theorem pass_z {n T u same : ℕ} {U : ℕ → Prop}
    (ex : ∃ x, U x) (inT : Within n T U) (loc : ZLocal n u same U) :
    test n T u 1 same n T 0 = true := by
  obtain ⟨x,hx⟩ := ex
  obtain ⟨e,exc,L⟩ := loc
  apply pass (e := e) inT hx
  intro i hi hn _
  rcases (show val u i = 1 ∨ val u i = 2 by have := digit_lt u i; omega) with h|h
  · rw [h]
    by_cases he : i = e
    · subst i
      exact Or.inl ⟨rfl,exc hi⟩
    · exact Or.inr ((L x hx i hi).1 h he)
  · rw [h]
    exact Or.inr ((L x hx i hi).2 h)

end Image

theorem viable_y {n M u h same : ℕ} {U : ℕ → Prop}
    (ex : ∃ x, U x) (inT : Within n M U) (flat : Flat n h U) (loc : YLocal n u U) :
    viable n M u h 0 same = true := by
  have t := core_within flat inT
  obtain ⟨x,hx⟩ := ex
  simp only [viable,ite_eq_right (occupied (t x hx).2),ite_eq_left (by decide : 0 < 2)]
  exact Image.pass_y ⟨x,hx⟩ t loc

theorem viable_z {n M u h same : ℕ} {U : ℕ → Prop}
    (ex : ∃ x, U x) (inT : Within n M U) (flat : Flat n h U) (loc : ZLocal n u same U) :
    viable n M u h 1 same = true := by
  have t := core_within flat inT
  obtain ⟨x,hx⟩ := ex
  simp only [viable,ite_eq_right (occupied (t x hx).2),ite_eq_left (by decide : 1 < 2)]
  exact Image.pass_z ⟨x,hx⟩ t loc

theorem viable_t {n M u h same : ℕ} {U : ℕ → Prop}
    (ex : ∃ x, U x) (inT : Within n M U) (flat : Flat n h U) :
    viable n M u h 2 same = true := by
  obtain ⟨x,hx⟩ := ex
  simp [viable,occupied (core_within flat inT x hx).2]

theorem viable_h {n M u h same : ℕ} {U : ℕ → Prop}
    (ex : ∃ x, U x) (inT : Within n M U) (flat : Flat n h U) (hn : h ≠ 0) :
    viable n M u h 3 same = true := by
  obtain ⟨x,hx⟩ := ex
  simp [viable,occupied (core_within flat inT x hx).2,hn]

theorem viable_cross {n M u same : ℕ} {U : ℕ → Prop}
    (ex : ∃ x, U x) (inT : Within n M U) (loc : Local n u U) :
    viable n M u 0 3 same = true := by
  obtain ⟨x,hx⟩ := ex
  have ha : core n M 0 = M := by simp [core]
  simp [viable,ha,occupied (inT x hx).2,occupied (project loc inT x hx).2]

end Chroma.Divide
end

/- OctTieBasics -/
section
/-! Real links from the exposed chart vertices to a modelled stem. -/
namespace Chroma.Oct.Coarse
open Finset
variable {V : Type} [DecidableEq V] {G W : Frame V} {S : Finset V}
    {R : Table} {i j k y q : ℕ} {f v r x : ℕ → V} {a b : V}
    {h : Bool} {U : ℕ → Finset V} {N : List ℕ} {B : ℕ × V → Finset V}

theorem ties_mem {d : ℕ × ℕ} :
    d ∈ ties G R y f q h N x ↔ d.1 < (slots R y).length ∧
      d.2 < ground q h N ∧ x d.2 ∈ G.nb (face R y f d.1) := by
  simp only [ties,joins,mem_toList,mem_filter,mem_product,mem_range,and_assoc]

theorem ties_shape (G : Frame V) (R : Table) (y : ℕ) (f : ℕ → V) (q : ℕ) (h : Bool)
    (N : List ℕ) (x : ℕ → V) :
    (ties G R y f q h N x).Nodup ∧
    ∀ d ∈ ties G R y f q h N x, d.1 < (slots R y).length :=
  ⟨Finset.nodup_toList _,fun _ hd => (ties_mem.mp hd).1⟩

theorem ties_direct_mem :
    j ∈ direct (ties G R y f q h N x) i ↔ i < (slots R y).length ∧
      j < ground q h N ∧ x j ∈ G.nb (face R y f i) := by
  rw [direct_mem,ties_mem]

theorem ties_inj (w : Wood W a b q h N x B) (ok : TableOK q h N) :
    Set.InjOn x (↑(range (ground q h N)) : Set ℕ) := by
  rw [← ok.1]
  exact w.model.inj

theorem ties_direct (_p : Central G k S f y a b q h v r U)
    (w : Wood (G.restrict (G.verts \ S)) a b q h N x B) (ok : TableOK q h N)
    (hi : i < (slots (sheet k).rows y).length) :
    let R := (sheet k).rows
    let D := ties G R y f q h N x
    (direct D i).Nodup ∧ ((direct D i).map x).toFinset = bumps G R y f (space q h N x) i ∧
      ((direct D i).map x).Nodup := by
  dsimp only
  have hd := direct_nodup i (ties_shape G (sheet k).rows y f q h N x).1
  refine ⟨hd,?_,List.Nodup.map_on ?_ hd⟩
  · ext t
    rw [List.mem_toFinset,List.mem_map,bumps,mem_inter,space,mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨_,hj,ha⟩ := ties_direct_mem.mp hj
      exact ⟨ha,j,mem_range.mpr hj,rfl⟩
    rintro ⟨ha,j,hj,rfl⟩
    exact ⟨j,ties_direct_mem.mpr ⟨hi,mem_range.mp hj,ha⟩,rfl⟩
  intro j hj l hl he
  exact ties_inj w ok (mem_range.mpr (ties_direct_mem.mp hj).2.1)
    (mem_range.mpr (ties_direct_mem.mp hl).2.1) he

theorem tie_slot (hi : i < (slots R y).length) :
    (slots R y).getD i 0 < R.length ∧ (slots R y).getD i 0 ≠ y := by
  rw [List.getD_eq_getElem _ _ hi]
  have hm := List.getElem_mem hi
  unfold slots at hm
  rw [List.mem_filter,List.mem_range,decide_eq_true_eq] at hm
  exact ⟨hm.1,hm.2.1⟩

theorem ties_copy (p : Central G k S f y a b q h v r U)
    (w : Wood (G.restrict (G.verts \ S)) a b q h N x B) (ok : TableOK q h N) :
    let R := (sheet k).rows
    ∃ g, G.Copy (join R y q h N (ties G R y f q h N x)) g := by
  dsimp only
  refine ⟨_,copy_join (chartWF p.index) p.chart.copy.lift_restrict
    w.model.copy.lift_restrict.lift_restrict ?_ ?_⟩
  · intro i hi j hj eq
    rw [ok.1] at hj
    have hsub := w.sub (mem_image_of_mem x (mem_range.mpr hj))
    exact (mem_sdiff.mp (mem_inter.mp hsub).2).2 (eq ▸ p.chart.on_shore hi)
  intro l hl
  rcases List.mem_append.mp hl with hl|hl
  · have hy := (positive_table k p.index p.root).1
    obtain ⟨ha,hb⟩ := p.hub_links
    rw [p.sides.left] at ha
    rw [p.sides.right] at hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl
    · exact ⟨hy,w.left.symm ▸ ha⟩
    exact ⟨hy,w.right.symm ▸ hb⟩
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hl
  obtain ⟨hi,_,ha⟩ := ties_mem.mp hd
  exact ⟨(tie_slot hi).1,ha⟩

end Chroma.Oct.Coarse
end

/- WoodParts -/
section
namespace Chroma.Oct.Coarse
open Finset Chroma.Oct.Fiber
variable {V : Type} [DecidableEq V] {G W : Frame V} {S : Finset V}
    {k q y i : ℕ} {a b : V} {h : Bool} {f x v r : ℕ → V} {U : ℕ → Finset V}
    {N : List ℕ} {B : ℕ × V → Finset V} {c : V → Hue} {e : ℕ × V}

theorem Wood.separate (w : Wood W a b q h N x B) (he : e ∈ foliage W q h N x) :
    B e ⊆ W.verts := (w.branch e he).sub

theorem Wood.pieces (w : Wood (G.restrict (G.verts \ S)) a b q h N x B)
    (p : V) (g : V → ℕ) :
    (∑ j ∈ G.nb p \ S, g j) =
       (∑ j ∈ G.nb p ∩ space q h N x, g j) +
       ∑ e ∈ foliage (G.restrict (G.verts \ S)) q h N x, ∑ j ∈ G.nb p ∩ B e, g j := by
  let W := G.restrict (G.verts \ S)
  let F := foliage W q h N x
  have eq : G.nb p \ S = G.nb p ∩ W.verts := by
    rw [show W.verts = _ from G.restrict_verts (sdiff_subset : G.verts \ S ⊆ G.verts)]
    ext z
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun hz => ⟨hz.1,G.sub hz.1,hz.2⟩,fun hz => ⟨hz.1,hz.2.2⟩⟩
  have pair : (F : Set (ℕ × V)).PairwiseDisjoint B :=
    fun i hi j hj ne => w.sep i hi j hj ne
  have dis : Disjoint (space q h N x) (F.biUnion B) := by
    apply disjoint_left.mpr
    intro z zs za
    obtain ⟨e,he,hz⟩ := mem_biUnion.mp za
    exact disjoint_left.mp (w.off e he) hz zs
  let t z := if z ∈ G.nb p then g z else 0
  have aux (L : Finset V) : (∑ j ∈ G.nb p ∩ L, g j) = ∑ j ∈ L, t j := by
    unfold t
    rw [← sum_filter,inter_comm]
    congr 1
  rw [eq,aux,aux,show W.verts = _ from w.cover,sum_union dis,sum_biUnion pair]
  exact congrArg (_ + ·) (sum_congr rfl fun e _ => (aux (B e)).symm)

theorem Wood.direct_total (w : Wood (G.restrict (G.verts \ S)) a b q h N x B)
    (p : Central G k S f y a b q h v r U) (ok : TableOK q h N)
    (co : Coloring (G.restrict (G.verts \ S)) q h N x B c)
    (hi : i < (slots (sheet k).rows y).length) :
    (∑ z ∈ bumps G (sheet k).rows y f (space q h N x) i, (c z).val) =
      sums q h (ties G (sheet k).rows y f q h N x) i := by
  obtain ⟨_,eq,no⟩ := ties_direct p w ok hi
  rw [← eq,List.sum_toFinset _ no,List.map_map]
  unfold sums
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' := (ties_direct_mem.mp hj).2.1
  dsimp only [Function.comp_apply]
  rw [co.1 _ hj',val_ink]

end Chroma.Oct.Coarse
end

/- WoodCost -/
section
/-! A stem with its pendants has one boundary slot per vertex on average.
The exterior branches are indexed by actual edges, including two edges
at the same pendant when both are present. -/
namespace Chroma.Oct.Coarse
open Finset

variable {V : Type} [DecidableEq V] {W G : Frame V} {a b : V} {q : ℕ} {h : Bool}
  {N : List ℕ} {x : ℕ → V} {e : ℕ × V} {B : ℕ × V → Finset V}

private theorem wood_counts (n : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, i < n) :
    ∑ i ∈ range n, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hj := mem_range.mpr (hl j List.mem_cons_self)
    simp only [List.count_cons,beq_iff_eq,List.length_cons]
    rw [sum_add_distrib,ih (fun i hi => hl i (List.mem_cons_of_mem j hi)),
      sum_ite_eq,ite_eq_left hj]

private theorem wood_tolls (hq : 3 ≤ q) (h : Bool) (N : List ℕ) :
    ∑ i ∈ range (ground q h N), toll q h i = 2 := by
  have eq (i : ℕ) : toll q h i =
      (if i = knee q h then 1 else 0) + (if i = knee q h + 1 then 1 else 0) := by
    unfold toll socket
    split_ifs <;> omega
  have hk : knee q h + 1 < ground q h N := by
    cases h <;> simp only [knee,ground,room,Bool.false_eq_true,ite_false,ite_true] <;> omega
  simp_rw [eq]
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.lt_of_succ_lt hk)),
    ite_eq_left (mem_range.mpr hk)]

private theorem wood_edge (he : e ∈ foliage W q h N x) :
    e.1 ∈ range (ground q h N) ∧ e.2 ∈ W.nb (x e.1) \ space q h N x := by
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp he
  obtain ⟨u,hm,rfl⟩ := mem_image.mp hu
  exact ⟨hi,hm⟩

namespace Center

private theorem wood_inj (z : Center W a b q h N x) (ok : TableOK q h N) :
    Set.InjOn x (↑(range (ground q h N)) : Set ℕ) := by
  rw [← ok.1]
  exact z.model.inj

private theorem wood_row (z : Center W a b q h N x) (ok : TableOK q h N)
    (i : ℕ) (hi : i ∈ range (ground q h N)) :
    (W.nb (x i) ∩ space q h N x).card + toll q h i + (seats q h N).count i = 3 := by
  have hg := mem_range.mp hi
  have hm := mem_image_of_mem x hi
  have tone := ok.2.2.2 i hg
  have hc := card_image_of_injOn ((z.wood_inj ok).mono (coe_subset.mpr tone.1))
  rw [← W.restrict_nb (show x i ∈ space q h N x from hm),
    z.model.nb i (by rwa [ok.1]),hc]
  exact tone.2.1

private theorem wood_boundary (z : Center W a b q h N x) (ok : TableOK q h N) :
    W.boundary (space q h N x) = ground q h N := by
  have row (i : ℕ) (hi : i ∈ range (ground q h N)) :
      3 - (W.nb (x i) ∩ space q h N x).card = toll q h i + (seats q h N).count i := by
    have := z.wood_row ok i hi
    omega
  unfold space at row
  rw [Frame.boundary,space,sum_image (z.wood_inj ok),sum_congr rfl row,
    sum_add_distrib,wood_tolls z.size,wood_counts _ _ ok.2.2.1,Nat.add_comm]
  exact ok.2.1

private theorem wood_cross (z : Center W a b q h N x) (ok : TableOK q h N) :
    W.cross (space q h N x) = (foliage W q h N x).card := by
  have sep : (↑(range (ground q h N)) : Set ℕ).PairwiseDisjoint
      (fun i => (W.nb (x i) \ space q h N x).image (Prod.mk i)) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro u hu hu'
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    obtain ⟨w,_,hw⟩ := mem_image.mp hu'
    exact ne (congrArg Prod.fst hw.symm)
  rw [foliage,card_biUnion sep,Frame.cross,space,sum_image (z.wood_inj ok)]
  refine sum_congr rfl fun i _ => ?_
  exact (card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)).symm

private theorem wood_parent (z : Center W a b q h N x) (ok : TableOK q h N)
    (t : Two W a b) (he : e ∈ foliage W q h N x) : ink q h e.1 ≠ topHue := by
  obtain ⟨hi,hu⟩ := wood_edge he
  have deg : (W.nb (x e.1)).card + toll q h e.1 ≤ 3 := by
    unfold toll
    split
    · next s =>
      rcases s with eq | eq
      · rw [eq,z.left]
        have := t.2.2.1
        omega
      rw [eq,z.right]
      have := t.2.2.2.1
      omega
    exact W.bound _
  apply (ok.2.2.2 e.1 (mem_range.mp hi)).2.2.1
  have := z.wood_row ok e.1 hi
  have := card_sdiff_add_card_inter (W.nb (x e.1)) (space q h N x)
  have := card_pos.mpr ⟨e.2,hu⟩
  omega

private theorem wood_sep (z : Center W a b q h N x) (ok : TableOK q h N)
    (hl : W.Linked 1)
    (branch : ∀ e ∈ foliage W q h N x, W.Bridge (B e) e.2 (x e.1))
    (off : ∀ e ∈ foliage W q h N x, Disjoint (B e) (space q h N x)) :
    (↑(foliage W q h N x) : Set (ℕ × V)).PairwiseDisjoint B := by
  intro e he d hd ne
  have f := branch e he
  have g := branch d hd
  have hi := (wood_edge he).1
  have hj := (wood_edge hd).1
  apply disjoint_left.mpr
  intro w hw hw'
  have sub : B e ⊆ B d := by
    by_contra hn
    have hs : B e ∩ B d ⊂ (W.restrict (B e)).verts := by
      rw [W.restrict_verts f.sub]
      exact ⟨inter_subset_left,fun s => hn (s.trans inter_subset_right)⟩
    obtain ⟨u,hu,t,ht,hout⟩ := (f.left_linked hl).exists_exit hs ⟨w,mem_inter.mpr ⟨hw,hw'⟩⟩
    obtain ⟨_,adj,ht'⟩ := W.restrict_mem.mp ht
    have hdt : t ∉ B d := fun m => hout (mem_inter.mpr ⟨ht',m⟩)
    have eq := (g.only (mem_inter.mp hu).2 hdt adj).2
    exact disjoint_left.mp (off e he) ht' (eq.symm ▸ mem_image_of_mem x hj)
  have out := disjoint_right.mp (off d hd) (mem_image_of_mem x hi)
  obtain ⟨hr,hp⟩ := g.only (sub f.src) out f.edge
  exact ne (Prod.ext (z.wood_inj ok hi hj hp) hr)

private theorem wood_cover (z : Center W a b q h N x) (hl : W.Linked 1)
    (branch : ∀ e ∈ foliage W q h N x, W.Bridge (B e) e.2 (x e.1)) :
    W.verts = space q h N x ∪ (foliage W q h N x).biUnion B := by
  have sub : space q h N x ∪ (foliage W q h N x).biUnion B ⊆ W.verts := by
    refine union_subset z.sub ?_
    intro u hu
    obtain ⟨e,he,hu⟩ := mem_biUnion.mp hu
    exact (branch _ he).sub hu
  apply Subset.antisymm _ sub
  by_contra hn
  have h0 : 0 < ground q h N := by
    have := z.size
    unfold ground room
    omega
  have hx : x 0 ∈ space q h N x := mem_image_of_mem x (mem_range.mpr h0)
  obtain ⟨u,hu,w,hw,hout⟩ := hl.exists_exit ⟨sub,hn⟩ ⟨x 0,mem_union_left _ hx⟩
  apply hout
  rcases mem_union.mp hu with hu | hu
  · by_cases hh : w ∈ space q h N x
    · exact mem_union_left _ hh
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have he : (i,w) ∈ foliage W q h N x :=
      mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (mem_sdiff.mpr ⟨hw,hh⟩)⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,he,(branch _ he).src⟩)
  obtain ⟨e,he,hu⟩ := mem_biUnion.mp hu
  by_cases hh : w ∈ B e
  · exact mem_union_right _ (mem_biUnion.mpr ⟨e,he,hh⟩)
  rw [((branch e he).only hu hh hw).2]
  exact mem_union_left _ (mem_image_of_mem x (wood_edge he).1)

private theorem wood_cost (z : Center W a b q h N x) (ok : TableOK q h N)
    (s : W.Shade)
    (branch : ∀ e ∈ foliage W q h N x, W.Bridge (B e) e.2 (x e.1))
    (off : ∀ e ∈ foliage W q h N x, Disjoint (B e) (space q h N x))
    (sep : (↑(foliage W q h N x) : Set (ℕ × V)).PairwiseDisjoint B)
    (cover : W.verts = space q h N x ∪ (foliage W q h N x).biUnion B) :
    W.holes = ground q h N + ∑ e ∈ foliage W q h N x, ((W.restrict (B e)).holes - 2) := by
  have dis : Disjoint (space q h N x) ((foliage W q h N x).biUnion B) := by
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
    exact disjoint_left.mp (off e he) hv hu
  have each (e : ℕ × V) (he : e ∈ foliage W q h N x) :
      ∑ u ∈ B e, (3 - (W.nb u).card) = ((W.restrict (B e)).holes - 2) + 1 := by
    have d := branch e he
    rw [W.holes_restrict d.sub]
    have eq := W.boundary_eq (B e)
    rw [d.cross_eq_one] at eq
    have := s.boundary _ d.sub ⟨_,d.src⟩
    omega
  have total := z.wood_boundary ok
  rw [W.boundary_eq,z.wood_cross ok] at total
  rw [Frame.holes,cover,sum_union dis,sum_biUnion sep,sum_congr rfl each,
    sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  omega

end Center

variable {S : Finset V} {f : ℕ → V} {k y : ℕ} {v r : ℕ → V} {U : ℕ → Finset V}

private theorem wood_shade (p : Central G k S f y a b q h v r U) :
    (G.restrict (G.verts \ S)).Shade := by
  have hy := p.chart.on_shore (positive_table k p.index p.root).1
  exact p.stage.shade ⟨sdiff_subset,fun hs => (mem_sdiff.mp (hs (p.sub hy))).2 hy⟩

theorem Center.grow (p : Central G k S f y a b q h v r U)
    (z : Center (G.restrict (G.verts \ S)) a b q h N x) (ok : TableOK q h N) :
    ∃ B, Wood (G.restrict (G.verts \ S)) a b q h N x B := by
  choose! B branch off _ using z.exit
  have sep := z.wood_sep ok p.linked branch off
  have cover := z.wood_cover p.linked branch
  exact ⟨B,z,branch,off,fun _ he _ hd ne => sep he hd ne,cover,
    z.wood_cost ok (wood_shade p) branch off sep cover,fun _ he => z.wood_parent ok p.ports he⟩

theorem Wood.tuned (wood : Wood (G.restrict (G.verts \ S)) a b q h N x B)
    (p : Central G k S f y a b q h v r U)
    (he : e ∈ foliage (G.restrict (G.verts \ S)) q h N x) :
    Tunable ((G.restrict (G.verts \ S)).restrict (B e)) e.2 ∧
      3 ≤ ((G.restrict (G.verts \ S)).restrict (B e)).holes ∧
      ((G.restrict (G.verts \ S)).restrict (B e)).holes ≤ 7 := by
  let W := G.restrict (G.verts \ S)
  have d := wood.branch e he
  have s := wood_shade p
  have lo := (s.restrict d.sub).holes d.left_nonempty
  have hi : (W.restrict (B e)).holes ≤ 7 := by
    have budget : W.holes ≤ room q h + 5 := p.costs.2.2.2
    have single := single_le_sum (f := fun u => (W.restrict (B u)).holes - 2)
      (fun _ _ => Nat.zero_le _) he
    rw [wood.cost,ground] at budget
    dsimp only [W] at single ⊢
    omega
  refine ⟨?_,lo,hi⟩
  have hs : B e ⊆ G.verts \ S := d.sub.trans inter_subset_right
  have ss : B e ⊂ G.verts := ⟨hs.trans sdiff_subset,fun t =>
    (mem_sdiff.mp d.dst).2 (t (mem_inter.mp (mem_sdiff.mp d.dst).1).1)⟩
  have tune' := tune (r := e.2) p.stage ss
  rw [← G.restrict_restrict hs] at tune'
  apply tune' (d.left_linked p.linked) (d.not_filled p.linked s.live p.bad) hi d.src d.port
  obtain ⟨_,_,_,no⟩ := wood.exit e he
  exact fun hsing => no (d.block_of_left hsing)

end Chroma.Oct.Coarse
end

/- DivideSwap -/
section
namespace Chroma.Divide
variable {V : Type} [DecidableEq V] {G : Frame V} {k : ℕ} {S A B : Finset V} {f : ℕ → V}

theorem Sides.swap (s : Sides G k S f A B) (hb : Bad G B) : Sides G k S f B A where
  toRegion := s.toRegion
  left := s.right
  right := s.left
  apart := s.apart.symm
  cover := (Finset.union_comm _ _).trans s.cover
  sizeA := s.sizeB
  sizeB := s.sizeA
  badA := hb
  status := Or.inr s.badA

end Chroma.Divide
end

/- WoodSum -/
section
/-! Chart ports and the edges incident to each hanging branch. -/
namespace Chroma.Oct.Coarse
open Finset

private theorem sheet_rows_checked : (List.range 84).all (fun k =>
    (sheet k).rows.all fun l => decide (0 < l.length ∧ l.Nodup)) = true := by
  decide +kernel

variable {R : Table} {i k y q : ℕ}

private theorem sheet_degree (hk : k < 84) (hi : i < (sheet k).rows.length) :
    0 < (typed (sheet k).rows i).card ∧
    (typed (sheet k).rows i).card = ((sheet k).rows[i]?.getD []).length := by
  have ha := List.all_eq_true.mp sheet_rows_checked k (List.mem_range.mpr hk)
  obtain ⟨hp,hn⟩ := of_decide_eq_true (List.all_eq_true.mp ha _ (List.getElem_mem hi))
  rw [typed,List.getElem?_eq_getElem hi,Option.getD_some,List.toFinset_card_of_nodup hn]
  exact ⟨hp,rfl⟩

private theorem slot_index (hi : i < (slots R y).length) :
    (slots R y).getD i 0 < R.length := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hi)).1

variable {V : Type} [DecidableEq V] {G W : Frame V} {S : Finset V}
    {f v r x : ℕ → V} {a b : V} {h : Bool} {U : ℕ → Finset V}
    {N : List ℕ} {B : ℕ × V → Finset V} {e : ℕ × V}

theorem port_count (p : Central G k S f y a b q h v r U)
    (hi : i < (slots (sheet k).rows y).length) :
    (G.nb (face (sheet k).rows y f i) \ S).card = width (sheet k).rows y i ∧
    width (sheet k).rows y i ≤ 2 := by
  have hj := slot_index hi
  have hd := (sheet_degree p.index hj).1
  have h3 := p.chart.far_count p.stage.cubic (chartWF p.index) hj
  unfold width face
  omega

private theorem inj_faces (m : (G.restrict S).Models R f) (y : ℕ) :
    Set.InjOn (face R y f) (↑(range (slots R y).length) : Set ℕ) := by
  intro i hi j hj e
  replace hi := mem_range.mp hi
  replace hj := mem_range.mp hj
  have eq := m.inj (mem_range.mpr (slot_index hi)) (mem_range.mpr (slot_index hj)) e
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at eq
  have nd : (slots R y).Nodup := List.nodup_range.filter _
  exact nd.getElem_inj_iff.mp eq

private theorem faces_cover (p : Central G k S f y a b q h v r U)
    {t u : V} (ht : t ∈ S) (hu : u ∈ G.nb t) (hout : u ∉ S)
    (free : u ∉ G.nb (f y) \ S) :
    t ∈ (range (slots (sheet k).rows y).length).image (face (sheet k).rows y f) := by
  obtain ⟨j,hj,rfl,hne⟩ := p.chart.exit_index (chartWF p.index) ht hu hout
  have hy : j ≠ y := by
    rintro rfl
    exact free (mem_sdiff.mpr ⟨hu,hout⟩)
  have hd := (sheet_degree p.index hj).2
  have h3 := p.chart.far_count p.stage.cubic (chartWF p.index) hj
  have hm : j ∈ slots (sheet k).rows y :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hj,decide_eq_true ⟨hy,by omega⟩⟩
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hm
  exact mem_image.mpr ⟨i,mem_range.mpr hi,by rw [face,List.getD_eq_getElem _ _ hi,eq]⟩

/-- Besides the unique bridge, all edges leaving the branch end at the
specified vertices of the chart. Count them from that end. -/
private theorem bridge_ports {T D : Finset V} {m z : V} (hc : G.Cubic)
    (d : (G.restrict (G.verts \ S)).Bridge T m z) (hs : S ⊆ G.verts)
    (hd : D ⊆ S) (cover : ∀ u ∈ T, ∀ t ∈ G.nb u, t ∈ S → t ∈ D) :
    (∑ t ∈ D, (G.nb t ∩ T).card) + 1 = ((G.restrict (G.verts \ S)).restrict T).holes := by
  have ht : T ⊆ G.verts \ S := fun _ h => (mem_inter.mp (d.sub h)).2
  have ht' : T ⊆ G.verts := ht.trans sdiff_subset
  have hz := (G.restrict_mem.mp d.edge).2.2
  have hzo := (mem_sdiff.mp d.dst).2
  have edge : (G.nb z ∩ T).card = 1 := by
    refine card_eq_one.mpr ⟨m,?_⟩
    ext u
    rw [mem_inter,mem_singleton]
    refine ⟨fun h => (d.only h.2 hzo (G.restrict_mem.mpr ⟨ht h.2,G.symm h.1,hz⟩)).1,?_⟩
    rintro rfl
    exact ⟨G.symm (G.restrict_sub _ _ d.edge),d.src⟩
  have recv : insert z D ⊆ G.verts \ T :=
    insert_subset (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,hzo⟩)
      (fun _ h => mem_sdiff.mpr ⟨hs (hd h),fun he => (mem_sdiff.mp (ht he)).2 (hd h)⟩)
  have cut := G.cross_at_receivers ht' recv (by
    intro u t hu he hn
    by_cases h : t ∈ S
    · exact mem_insert_of_mem (cover u hu t he h)
    exact mem_insert.mpr (.inl (d.only hu hn
      (G.restrict_mem.mpr ⟨ht hu,he,mem_sdiff.mpr ⟨G.sub he,h⟩⟩)).2))
  rw [G.restrict_restrict ht,G.holes_restrict ht',hc.boundary ht',cut,
    sum_insert (fun h => (mem_sdiff.mp hz).2 (hd h)),edge,add_comm]

theorem Wood.census (w : Wood (G.restrict (G.verts \ S)) a b q h N x B)
    (p : Central G k S f y a b q h v r U) (he : e ∈ foliage (G.restrict (G.verts \ S)) q h N x) :
    (∑ i ∈ range (slots (sheet k).rows y).length, (bumps G (sheet k).rows y f (B e) i).card) + 1 =
      ((G.restrict (G.verts \ S)).restrict (B e)).holes := by
  have hk : knee q h + 1 < ground q h N := by
    have := w.size
    cases h <;> simp only [knee,ground,room,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have hub : G.nb (f y) \ S ⊆ space q h N x := by
    rw [p.attached,← w.left,← w.right]
    exact insert_subset (mem_image_of_mem x (mem_range.mpr (by omega)))
      (singleton_subset_iff.mpr (mem_image_of_mem x (mem_range.mpr hk)))
  have sub : (range (slots (sheet k).rows y).length).image (face (sheet k).rows y f) ⊆ S := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact p.chart.on_shore (slot_index (mem_range.mp hi))
  have d := w.branch e he
  have count := bridge_ports p.stage.cubic d p.sub sub (by
    intro u hu t ht hs
    exact faces_cover p hs (G.symm ht) (mem_sdiff.mp (mem_inter.mp (d.sub hu)).2).2
      (fun h => disjoint_left.mp (w.off e he) hu (hub h)))
  rw [sum_image (inj_faces p.chart y)] at count
  exact count

end Chroma.Oct.Coarse
end

/- WoodPaint -/
section
/-! The branches of a wood can be painted independently. A single deficient
vertex can be prescribed, or a whole branch can be acted on by any affine
permutation that keeps its forbidden parent colour away from the parent. -/
namespace Chroma.Oct.Coarse
open Finset

variable {V : Type} [DecidableEq V] {W : Frame V} {a b : V} {q : ℕ} {h : Bool}
  {N : List ℕ} {x : ℕ → V} {B : ℕ × V → Finset V} {c : V → Hue} {e : ℕ × V} {z : V}

private theorem branch_agree {S : Finset V} {r : V} {p : Hue} {f : V → Hue}
    (hr : r ∈ S) (hf : (W.restrict S).Rooted f r p ∧ f r = topHue)
    (eq : ∀ v ∈ S, c v = f v) : (W.restrict S).Rooted c r p ∧ c r = topHue := by
  have im (v : V) : ((W.restrict S).nb v).image c = ((W.restrict S).nb v).image f :=
    image_congr fun y hy => eq y (W.restrict_mem.mp hy).2.2
  refine ⟨⟨?_,?_,?_⟩,(eq r hr).trans hf.2⟩
  · intro u v hy
    obtain ⟨hu,_,hv⟩ := W.restrict_mem.mp hy
    rw [eq u hu,eq v hv]
    exact hf.1.1 hy
  · rw [Frame.Front,eq r hr,im r]
    exact hf.1.2.1
  · intro v hv hn
    rw [Frame.Local,eq v (mem_inter.mp hv).2,im v]
    exact hf.1.2.2 v hv hn

namespace Wood

/-- Realize all branch colourings at once and keep the stem template. -/
theorem coloring (w : Wood W a b q h N x B)
    (tu : ∀ e ∈ foliage W q h N x, Tunable (W.restrict (B e)) e.2) :
    ∃ c, Coloring W q h N x B c := by
  have len : (stem q h N).length = ground q h N := by simp [stem,hubRows,ground]
  have inj := w.model.inj
  rw [len] at inj
  choose! f hf ht using fun e he => (tu e he).1.retarget (w.parent e he)
  have choice (v : V) : ∃ d : Hue,
      (∀ i < ground q h N, x i = v → d = ink q h i) ∧
      ∀ e ∈ foliage W q h N x, v ∈ B e → d = f e v := by
    by_cases hs : v ∈ space q h N x
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      refine ⟨ink q h i,fun j hj eq => ?_,fun e he hv => ?_⟩
      · exact congrArg (ink q h) (inj hi (mem_range.mpr hj) eq.symm)
      · exact (disjoint_left.mp (w.off e he) hv (mem_image_of_mem x hi)).elim
    have out (i : ℕ) (hi : i < ground q h N) (eq : x i = v) : False :=
      hs (mem_image.mpr ⟨i,mem_range.mpr hi,eq⟩)
    by_cases hb : ∃ e ∈ foliage W q h N x, v ∈ B e
    · obtain ⟨e,he,hv⟩ := hb
      refine ⟨f e v,fun i hi eq => (out i hi eq).elim,fun j hj hv' => ?_⟩
      have eq : e = j := by
        by_contra ne
        exact disjoint_left.mp (w.sep e he j hj ne) hv hv'
      rw [eq]
    exact ⟨0,fun i hi eq => (out i hi eq).elim,fun e he hv => (hb ⟨e,he,hv⟩).elim⟩
  choose g hg hg' using choice
  exact ⟨g,fun i hi => hg (x i) i hi rfl,fun e he =>
    branch_agree (w.branch e he).src ⟨hf e he,ht e he⟩ (fun v hv => hg' v e he hv)⟩

private theorem replace_branch (w : Wood W a b q h N x B) (co : Coloring W q h N x B c)
    (he : e ∈ foliage W q h N x) {f : V → Hue}
    (hf : (W.restrict (B e)).Rooted f e.2 (ink q h e.1) ∧ f e.2 = topHue) :
    ∃ g, Coloring W q h N x B g ∧ (∀ v ∈ B e, g v = f v) ∧ ∀ v ∉ B e, g v = c v := by
  let g := fun v => if v ∈ B e then f v else c v
  have hi : ∀ v ∈ B e, g v = f v := fun _ hv => ite_eq_left hv
  have ho : ∀ v ∉ B e, g v = c v := fun _ hv => ite_eq_right hv
  refine ⟨g,⟨?_,?_⟩,hi,ho⟩
  · intro i hm
    have hx : x i ∈ space q h N x := mem_image_of_mem x (mem_range.mpr hm)
    exact (ho _ (disjoint_left.mp (w.off e he).symm hx)).trans (co.1 i hm)
  · intro j hj
    by_cases hje : j = e
    · subst j
      exact branch_agree (w.branch e he).src hf hi
    exact branch_agree (w.branch j hj).src (co.2 j hj)
      fun v hv => ho v (disjoint_left.mp (w.sep j hj e he hje) hv)

/-- Prescribe one non-root marked contact while keeping the exterior fixed. -/
theorem repaint (w : Wood W a b q h N x B)
    (tu : ∀ e ∈ foliage W q h N x, Tunable (W.restrict (B e)) e.2)
    (co : Coloring W q h N x B c) (he : e ∈ foliage W q h N x)
    (hz : z ∈ B e) (hne : z ≠ e.2) (hdeg : ((W.restrict (B e)).nb z).card ≤ 2)
    (d : Hue) (hd : d ≠ topHue) :
    ∃ g, Coloring W q h N x B g ∧ g z = d ∧ ∀ v ∉ B e, g v = c v := by
  have hv : z ∈ (W.restrict (B e)).verts := mem_inter.mpr ⟨(w.branch e he).sub hz,hz⟩
  obtain ⟨f,hf,ht,eq⟩ := (tu e he).2 _ (w.parent e he) z hv hne hdeg d hd
  obtain ⟨g,hg,hi,ho⟩ := w.replace_branch co he ⟨hf,ht⟩
  exact ⟨g,hg,(hi z hz).trans eq,ho⟩

private theorem finite_ban : ∀ i j : Hue, i ≠ topHue → j ≠ topHue →
    ∃ d : Hue, d ≠ topHue ∧ ∀ u : Hue, u ≠ topHue →
      (({u,i,j} : Finset Hue).card = 2 ↔ u ≠ d) := by decide

private theorem root_ban {r : V} {p : Hue} (hp : p ≠ topHue)
    (hc : W.Rooted c r p ∧ c r = topHue) :
    ∃ d : Hue, d ≠ topHue ∧ d ≠ p ∧
      ∀ E : Equiv.Perm Hue, E topHue = topHue → E d ≠ p →
        W.Rooted (E ∘ c) r p ∧ (E ∘ c) r = topHue := by
  have hd : (W.nb r).card = 2 := (show W.TopRoot r from ⟨c,p,hp,hc.2,hc.1⟩).degree
  obtain ⟨i,j,_,eq⟩ := card_eq_two.mp hd
  have fin (v : V) (hv : v ∈ W.nb r) : c v ≠ topHue :=
    fun ev => hc.1.1 hv (hc.2.trans ev.symm)
  obtain ⟨d,ht,ban⟩ := finite_ban (c i) (c j) (fin i (by rw [eq]; simp))
    (fin j (by rw [eq]; simp))
  have test (u : Hue) (hu : u ≠ topHue) : W.Front c r u ↔ u ≠ d := by
    rw [Frame.Front,ite_eq_left hd,and_iff_right (show c r ≠ u by rw [hc.2]; exact hu.symm),eq,
      image_insert,image_singleton]
    exact ban u hu
  refine ⟨d,ht,((test p hp).mp hc.1.2.1).symm,fun E hE ne => ?_⟩
  have hf : E.symm p ≠ topHue := fun e => hp ((E.symm_apply_eq.mp e).trans hE)
  have hn : E.symm p ≠ d := fun e => ne (E.symm_apply_eq.mp e).symm
  have hr : W.Rooted c r (E.symm p) :=
    ⟨hc.1.1,(test _ hf).mpr hn,hc.1.2.2⟩
  exact ⟨by simpa only [E.apply_symm_apply] using hr.permute E hE,(congrArg E hc.2).trans hE⟩

private theorem affine_perm {s t : ℕ} (hs : s = 1 ∨ s = 2) (ht : t < 3) :
    ∃ E : Equiv.Perm Hue, E topHue = topHue ∧ ∀ u, E u = adjusts s t u := by
  have inj : Function.Injective (adjusts s t) := by
    intro i j
    rcases hs with rfl | rfl <;> interval_cases t <;> revert i j <;> decide
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj),
    show adjusts s t topHue = topHue from ite_eq_left rfl,fun _ => rfl⟩

private theorem parent_column (q i : ℕ) (h : Bool) : (ink q h i).val = column q h i := by
  unfold ink column
  split
  · rfl
  split
  · rfl
  split
  · split <;> rfl
  split
  · change 0 = i % 2
    omega
  · change 1 = i % 2
    omega

/-- All affine permutations avoiding one forbidden image can be applied to
this branch, keeping its parent and the rest of the wood unchanged. -/
theorem permute (w : Wood W a b q h N x B)
    (co : Coloring W q h N x B c) (he : e ∈ foliage W q h N x) :
    ∃ d < 3, d ≠ column q h e.1 ∧ ∀ s : ℕ, (s = 1 ∨ s = 2) →
      ∀ t < 3, (s*d+t) % 3 ≠ column q h e.1 →
        ∃ g, Coloring W q h N x B g ∧ (∀ v ∈ B e, g v = adjusts s t (c v)) ∧
          ∀ v ∉ B e, g v = c v := by
  obtain ⟨d,hd,ne,changeColor⟩ := root_ban (w.parent e he) (co.2 e he)
  have lt : d.val < 3 := (show ∀ t : Hue, t ≠ topHue → t.val < 3 by decide) d hd
  refine ⟨d.val,lt,?_,fun s hs t ht hn => ?_⟩
  · rw [← parent_column]
    exact fun eq => ne (Fin.ext eq)
  obtain ⟨E,hE,act⟩ := affine_perm hs ht
  have hn' : E d ≠ ink q h e.1 := by
    intro eq
    apply hn
    rw [act,adjusts,ite_eq_right hd] at eq
    exact (congrArg Fin.val eq).trans (parent_column _ _ _)
  obtain ⟨g,hg,hi,ho⟩ := w.replace_branch co he (changeColor E hE hn')
  exact ⟨g,hg,fun v hv => (hi v hv).trans (act (c v)),ho⟩

end Wood
end Chroma.Oct.Coarse
end

/- HighInkTable -/
section
namespace Chroma.HighMark
open Oct

/-- The exceptional 269 singleton. Its three labels in the original
sheet are 15, 13 and 10, corresponding to the tips of 9, 6 and 2. -/
def rare269 : Entry := ⟨1,3,⟨1,16,[(16,15),(16,13),(16,10)]⟩⟩

namespace SmallInk

private def colors79 : List OrbitData :=
  [⟨14,9,52,100583278295516538665714048253642843408779180558764679804436627194568674228926132795711839140744646958109244519113476043154437503975336894157626359143372641460291633370183059843820467548469297452789741390800027516561618432469596768544484779052484125274157129679306787,8188567558035155290825057441373008043994545191066958710131429134810711965594525626838226518809665481916896421121679639887845678501556215599458467042094015462500175545731440865090341309110423386575533404419068353737369844535863784499863605514558779932824165122875088⟩,
   ⟨0,0,0,0,0⟩,
   ⟨14,9,53,681660880568040075918526365436234399580111375733724308239684952827446965958933254647131806847985185337401733662137795580728030818659385665752119640140724003657871362479152893296493428419350231227970572745049204362042088777113499808388168227729161390154076973935641956623884138219695805284739973066083981155039461813804,10871559930187277440357245443239856419554380412343197766057355003848977308788525290151577560862824402659638268602249979549131951538660514875741772477722523864519542800509699174252239095847952462013437713125593302544199815536855720732780620155230560366607442202950438025290896560486278724487910817659169713854674011050320⟩,
   ⟨14,9,56,901993310085125889328505527544102129763948339096092571417942681837052882169822907552462130502101820463290721814928690253798957211022857291576308115063602340141134716434671406451109620787488132505898626552270508972545087429720520030242237686982617890877975929111894154492950962445249612978065433448103228163972117108472438559758628349126825875552648432776,52126060717845505470694978626819372190520448643024334537364385603589073785499433039376981403830566319610967074185983046265170041519289067338939814170946134356144765623436644427530247220813084863894601907563497447686491898403669257683169667252732586345156211068510203394854938777999784704448719920298242803371610207697860812903786010457607013194541151011⟩,
   ⟨14,9,53,194579131337942735792188027924496250905499919387295735531548959193554512918043912716497130343636171608132237970977980679398107349896653502631034188552010702604917947419280898882293019021349129673876408866986419377196501032426000903794384455509500647676683724648108358956156631841994887733877539143677120862959416946220,4656842603126770309883673765732336301608977846512951992151427497407171792641026679190100599203049114165788692260114672955093792822294460327286880629975804845486178776155083225759903836948748763069954785730718281637102220358188700352313207232173504562242214475572092424921040582591327763595233955975716694438339218133328⟩,
   ⟨14,9,49,1647067920623359899631143844907041796159094814191088643639554165487889312688612487687332577702200860093255155668733053612788677298240075307317995308175405749833896929219024055447527434465342665342302660297084745035606589657862529098519229129677565373000220823639936833734012950766434589929518501942289461981248,3293509775565751230135003864058909353427418656635342317346307240977813279841688725630402639164299246108064482346264632322089724741730160587821694232881716764526689391563271469703931844001292311983167137110032780989286100000668622868451485773107593939347399386000424757815274226798170121453992301499353454300823⟩,
   ⟨14,9,51,6427279398850623034876033768349381314757977400423922426565226339788861448870478216060339683262841226827187450925420370434202221115658085763234389256002284385105350192781985390822697911874938429526667144968591154089182752993530256678465808533632197661018616054727978859417759982427549976806671342135366194881866064882144348,16048638485333880257885587210217451857841348659493424582312752023061360148934257791256160580073109087152829476814061031232891009438406880908008906586532573466303740487445682608766107953531691567041111297080615346789341099384163637249325076250409234356132626493956920794634805167284231256375757404534518827555922295310674818⟩,
   ⟨14,9,45,5421508765025947118255243186110909777096914020542904450768000119644675078651803264180940951582942253371619846612929086109716608488792223956100582273045327924446078407304952854827419272007329050072679733447195195573337095400136769668558895374726715496548511940476818485760045588667534916041098920952,3680778925064597227167977599880500669732498626650977509951880802411639242864197383242173293059700522713133512653600549008321023065437970133602022552916739068253381719661918068667600380425031166284589399505656989843388996569435863774558636153681222377836692284736613997106185435388036858217146711042⟩]

private def colors82 : List OrbitData :=
  [⟨14,9,80,33716591775609058603798872625544694166912732427851596434809351103521402058224710223576657614796260766885350724696111886428694493889334170362691918201676451966823294628279628296225516405141589901788619394772342870914301292599969889154615441822052789327067117828171425966469160728746730579510772693952033442618386017541604613858443630060989707901353051843519386701285188081797702391768449960632239010364508027487019300113074565073628965223645938669174405382158486623009846582743927844,2275977063427393234664156860374725920593932992514267344092517656465784945589488716918105055102238568660985375686740171915973071757196161173894192148752222541724176620753330570529312115223181536028443469055776972700302218518421328460661073132756256461283775566836783724687614933125946269177363870475285499158054428156272732574882219948560081692741858059171068105625739707633867383837030567318045303039706017028651361981830892705809744316732512189876951230831188558005685730832110336⟩,
   ⟨14,10,144,2897400721380212465014788703272134807356885094933158238804154624672173375882725305879145570819313036936589528204995104735114204031050799013992560666422291519042137035982523229345012640285934256867270767371512321201607620305104267240443964267302697603493210791461003329559126584422325236387217962834576284343179014218481585782091989373539298144131145496596305791227612999176113072303830891038202835221588234818289765668598569830059382219879383522005242008825073899131835539939084305714530493832627750731487932925004192008665552543218654299981843073060596639407539311574614658562345970548779751379838376638087711653655630786461139807099380854981925971411756532240891969443368780700463259156713683812062277684525165635164420136830212369396493683085577600468576510541950321427916266796691530526744598390774481661908927624290186990448225496095383825406988105099654650716964870519284957908403190347699808167784937944024445953653695025346464554427691289125863913411551678834859519992938569742892157718757,6563284060514775305011127941266253105303212600207614658951909182566351947661184042553127228184023989900445594060188879705225154429945631353724861497363943130142327191224500676028873936496831019883660672320270859259395466467170214820706832589447793229239273723444984411271348951777797227828781480873598177424846546902084187050087586484836938077971049754086008512513648834938304996201413617357231700706630610807512119728713812149640268214657999361027663887405995277112465189692483492863543944736042190307493585473487225606994637437234642352786687176101387348256377665923738152509084582638151210957092413795297155519164697124402459485674627316556837881891367214517135475694161648926080835302781409864063071160745220442313342153778642754625172759566078058653764365978480406515158855368628828266253979179737654564187108889929219518812622946099203746922592191085167664994949463121043049060786996882393826458279913709280202163869091363191042659185857877811770708106476116274333887074953796536361396383514⟩,
   ⟨4,4,2,261431785956194902988,56550439107047772928⟩,
   ⟨14,9,80,39943906287207585472742956544171804541067063938348393000738281916677254621850206535898817693043908580151414336115608985840776183459270376396879088100849290074625246278013987895251852791093666163166859183542109236001319920343070599025967606499174268063794477667963113933233206841326091612906877804004685438726354084183177357399564780197066881442278042742561856943717508844177603663909218809839342661617251096607280915834970500223500801444465290524442346615939010295266846747720158244,1882644101482512256862064830700918801589390105140320922350290135526617236085031732786281310312464741474120645551251141178703795822861272954887471539820724628946370691721715074543449591052043346344972711017333091660519901135791540730024653690225066225598492716629338279388335482537438328757263520531191196628219888045616588787572981333243064466637484426961604073431830971196059209701680530992310862181069660712673332354892682696476977347288268681775102907136⟩,
   ⟨14,9,62,7854881166540423270931524666202249968850579103097028358858615517786613870696129319305146678149353563385845473117943655506564801165357901154853699503469127248839996554368131596850221279549969706821686203847457033793186257609021680746861555141707798341185603866010100027764197370644419321218732163461492723740921025500252666941259807075887689972195418323782605740488878050772637218011700037780,11172811173070961133981146780329151721397353692952730720197344603139856382985154912466589478232375026870621129704303463780137899155310003157887865663137838361415064180851453357774045498864259780050148013313134707893091128360691364194499223898248767649949564080094447125190540935389724962978598966703121881093387787544050044504963827999727015586947945301962073963774336259696185254923972129536⟩,
   ⟨4,4,2,84326437378017453004,154603019582370272000⟩]

private def entry (k i : ℕ) := (mainBook k).getD i blank

private theorem index {e : Entry} {k : ℕ} (h : e ∈ mainBook k) :
    ∃ i < (mainBook k).length, entry k i = e := by
  obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp h
  exact ⟨i,hi,(List.getD_eq_getElem _ _ hi).trans hi'⟩

/-- Use all ordered pairs of distinct forbidden hues at vertex 14. -/
private def test79 (i : ℕ) : Bool :=
  let e := entry 79 i
  let R := grid 79 e.form
  decide (6 < e.weight ∨ e = rare269) ||
    (decide (14 < R.length) &&
      (colors79.getD i ⟨0,0,0,0,0⟩).fits (rootPacket R 14 2))

private theorem tests79 : everyIndex test79 (mainBook 79).length = true := by
  decide +kernel

theorem wins79 {e : Entry} (he : e ∈ mainBook 79) (hw : e.weight ≤ 6)
    (hne : e ≠ rare269) :
    let R := grid 79 e.form
    let H := rootPacket R 14 2
    14 < R.length ∧ H.Sound ∧ H.Wins := by
  obtain ⟨i,hi,rfl⟩ := index he
  have ht := (everyIndex_iff _ _).mp tests79 i hi
  simp only [test79,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨hr,hc⟩ := ht.resolve_left (not_or.mpr ⟨not_lt_of_ge hw,hne⟩)
  exact ⟨hr,OrbitData.valid hc⟩

/-- For ten marks vertex 14 is interior. Otherwise it receives a
finite pair of distinct forbidden hues from a filled exterior. -/
def mode82 (e : Entry) : ℕ := if e.weight = 10 then 3 else 1

private def test82 (i : ℕ) : Bool :=
  let e := entry 82 i
  (colors82.getD i ⟨0,0,0,0,0⟩).fits (rootPacket (grid 82 e.form) 14 (mode82 e))

private theorem tests82 : everyIndex test82 (mainBook 82).length = true := by
  decide +kernel

theorem wins82 {e : Entry} (he : e ∈ mainBook 82) :
    let H := rootPacket (grid 82 e.form) 14 (mode82 e)
    H.Sound ∧ H.Wins := by
  obtain ⟨i,hi,rfl⟩ := index he
  exact OrbitData.valid ((everyIndex_iff _ _).mp tests82 i hi)

end SmallInk
end Chroma.HighMark
end

/- DivideTrack -/
section
namespace Chroma.Divide
open Oct Finset

/-- The labels of a simple path in a displayed piece. -/
def track (W : Table) (i j n : ℕ) (q : List ℕ) : Bool :=
  q.length == n+1 && q.getD 0 0 == i && q.getD n 0 == j &&
    Reject.clean W.length 0 q &&
    everyIndex (fun t => (W.getD (q.getD t 0) []).contains (q.getD (t+1) 0)) n

theorem track_sound {V : Type} [DecidableEq V] {G : Frame V} {S A : Finset V}
    {g : ℕ → V} {W : Table} {i j n : ℕ} {q : List ℕ}
    (d : Part G S A) (m : (G.restrict A).Copy W g) (h : track W i j n q = true) :
    G.TrailIn (G.verts \ S) (g i) (g j) n := by
  simp only [track,Bool.and_eq_true,beq_iff_eq,everyIndex_iff] at h
  obtain ⟨⟨⟨⟨len,h0⟩,hn⟩,clean⟩,next⟩ := h
  obtain ⟨nd,lt⟩ := Reject.clean_sound clean
  have bound (x : ℕ) (hx : x ≤ n) : q.getD x 0 < W.length := by
    have l : x < q.length := by omega
    rw [List.getD_eq_getElem _ _ l]
    exact (lt _ (List.getElem_mem l)).1
  refine ⟨fun x => g (q.getD x 0),congrArg g h0,congrArg g hn,?_,?_,?_⟩
  · intro x hx
    exact d.sub (mem_inter.mp (m.verts (mem_image_of_mem _ (mem_range.mpr (bound x hx))))).2
  · intro x hx y hy eq
    have e := m.inj (mem_range.mpr (bound x hx)) (mem_range.mpr (bound y hy)) eq
    rw [List.getD_eq_getElem _ _ (show x < q.length by omega),
        List.getD_eq_getElem _ _ (show y < q.length by omega)] at e
    exact nd.getElem_inj_iff.mp e
  intro x hx
  have e : q.getD (x+1) 0 ∈ typed W (q.getD x 0) :=
    List.mem_toFinset.mpr (List.contains_iff_mem.mp (next x hx))
  exact m.lift_restrict.nb _ (bound x hx.le) (mem_image_of_mem g e)

end Chroma.Divide
end

/- ChoiceBlocked -/
section
namespace Chroma.Divide
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S A : Finset V}
    {f : ℕ → V} {k r m : ℕ} {c p g : V → Hue}

/-- It suffices to agree on the vertices of the piece and along every edge leaving it. -/
theorem use_piece (h : G.OnPiece A c p) (hi : ∀ v ∈ A, g v = c v)
    (ho : ∀ x ∈ A, ∀ y ∈ G.nb x, y ∉ A → g y = p y) {x : V} (hx : x ∈ A) :
    (∀ y ∈ G.nb x, g x ≠ g y) ∧ G.Local g x := by
  let j (v : V) := if v ∈ A then c v else p v
  have ex : g x = j x := (hi x hx).trans (ite_eq_left hx).symm
  have ey (y : V) (hy : y ∈ G.nb x) : g y = j y := by
    by_cases hya : y ∈ A
    · exact (hi y hya).trans (ite_eq_left hya).symm
    exact (ho x hx y hy hya).trans (ite_eq_right hya).symm
  constructor
  · intro y hy
    rw [ex,ey y hy]
    exact (h x hx).1 y hy
  rw [Frame.Local,ex,image_congr ey]
  exact (h x hx).2

private theorem root_fit {R : Table} {d : ℕ → Hue} {e : Finset Hue}
    (hs : RootSpec R r m d) (he : Hues m e) :
    parent m (d r) ∧ ((typed R r).image d ∪ e).card = 2 := by
  match m with
  | 0 =>
    change e = {topHue} at he
    rw [he,union_singleton]
    exact ⟨hs.2.1,hs.2.2⟩
  | 1 =>
    change e = {0} at he
    rw [he,union_singleton]
    exact ⟨hs.2.1,hs.2.2⟩
  | 2 =>
    refine ⟨hs.2.1,?_⟩
    obtain ⟨j,hj⟩ := card_eq_one.mp hs.1
    have hjd := hs.2.2 j (by rw [hj]; exact mem_singleton_self _)
    rw [hj,image_singleton]
    rcases hjd with u|u <;> rcases he with v|v <;> rw [u,v] <;> decide
  | 3 =>
    refine ⟨hs.2.1,?_⟩
    obtain ⟨j,hj⟩ := card_eq_one.mp hs.1
    have hjd := hs.2.2 j (by rw [hj]; exact mem_singleton_self _)
    rw [hj,image_singleton]
    rcases hjd with u|u <;> rcases he with v|v <;> rw [u,v] <;> decide
  | _+4 => exact False.elim he

/-- A valid choice on the exterior forbids every profile responding to its actual sums. -/
theorem Choice.blocked (s : Oct.Region G k S f) (hr : r < (Oct.sheet k).rows.length)
    (hc : Choice G S f r m c) :
    ¬ Profile (Oct.sheet k).rows r m (G.farSum S f c) := by
  rintro ⟨d,legal,spec,rest⟩
  have wf := Oct.chartWF s.index
  obtain ⟨ht,fit⟩ := root_fit spec hc.hues
  obtain ⟨p,hp,draw⟩ := s.chart.draw_piece s.stage.cubic s.sub wf d
  have exterior : G.OnPiece (G.verts \ S) c p := by
    intro x hx
    apply use_piece (hc.piece (d r) ht) (fun _ h => ite_eq_left h) _ hx
    intro u hu y hy hn
    have ys : y ∈ S := by_contra fun h => hn (mem_sdiff.mpr ⟨G.sub hy,h⟩)
    obtain ⟨i,hi,rfl,h3⟩ := s.chart.exit_index wf ys (G.symm hy) (mem_sdiff.mp hu).2
    rw [ite_eq_right hn,hp i hi,paint]
    split
    · rename_i he
      rw [s.chart.inj (mem_range.mpr hi) (mem_range.mpr hr) he]
    rename_i ne
    exact (rest i hi (fun e => ne (congrArg f e)) h3).1
  apply s.stage.least.bad
  refine (Frame.OnPiece.combine (draw c ⟨legal,?_⟩) exterior).paint
  intro i hi h3
  constructor
  · rintro hm
    obtain ⟨x,hx,eq⟩ := mem_image.mp hm
    obtain ⟨he,hn⟩ := mem_sdiff.mp hx
    have hxo : x ∈ G.verts \ S := mem_sdiff.mpr ⟨G.sub he,hn⟩
    have hio : f i ∉ G.verts \ S := fun h => (mem_sdiff.mp h).2 (s.chart.on_shore hi)
    apply (exterior x hxo).1 _ (G.symm he)
    simp only [ite_eq_left hxo,ite_eq_right hio,hp i hi,eq]
  by_cases ir : i = r
  · subst i
    exact .inl fit
  exact .inr (rest i hi ir h3)

end Chroma.Divide
end

/- ChoiceJoin -/
section
namespace Chroma.Divide
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S A B : Finset V}
    {f : ℕ → V} {k r m : ℕ} {c d p : V → Hue}

def join (A : Finset V) (c d : V → Hue) (x : V) := if x ∈ A then c x else d x

namespace Sides

theorem join_left {x : V} (hx : x ∈ A) : join A c d x = c x := ite_eq_left hx

theorem join_right (s : Sides G k S f A B) {x : V} (hx : x ∈ B) :
    join A c d x = d x := ite_eq_right (disjoint_right.mp s.apart hx)

/-- No edge crosses between the two exterior parts. Thus local conditions
proved on each of them see the same colours in the combined piece. -/
theorem join_piece (s : Sides G k S f A B) (ha : G.OnPiece A c p) (hb : G.OnPiece B d p) :
    G.OnPiece (G.verts \ S) (join A c d) p := by
  intro x hx
  rw [← s.cover] at hx
  rcases mem_union.mp hx with ax|bx
  · apply use_piece ha _ _ ax
    · intro y hy
      rw [ite_eq_left (s.left.sub hy),join_left hy]
    intro u hu y hy h
    exact ite_eq_right (fun he => (mem_sdiff.mp he).2 (s.left.closed u hu y hy h))
  apply use_piece hb _ _ bx
  · intro y hy
    rw [ite_eq_left (s.right.sub hy),s.join_right hy]
  intro u hu y hy h
  exact ite_eq_right (fun he => (mem_sdiff.mp he).2 (s.right.closed u hu y hy h))

theorem exits (s : Sides G k S f A B) (v : V) :
    G.nb v \ S = (G.nb v ∩ A) ∪ (G.nb v ∩ B) := by
  rw [← inter_union_distrib_left,s.cover]
  ext x
  simp only [mem_sdiff,mem_inter]
  exact ⟨fun h => ⟨h.1,G.sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem join_hues (s : Sides G k S f A B) (c d : V → Hue) (i : ℕ) :
    G.farHues S f (join A c d) i =
      (G.nb (f i) ∩ A).image c ∪ (G.nb (f i) ∩ B).image d := by
  rw [Frame.farHues,s.exits,image_union]
  apply congrArg₂ (fun x y : Finset Hue => x ∪ y)
  · exact image_congr fun _ hx => join_left (mem_inter.mp hx).2
  exact image_congr fun _ hx => s.join_right (mem_inter.mp hx).2

theorem join_sum (s : Sides G k S f A B) (c d : V → Hue) (i : ℕ) :
    G.farSum S f (join A c d) i =
      (∑ x ∈ G.nb (f i) ∩ A, (c x).val) + ∑ x ∈ G.nb (f i) ∩ B, (d x).val := by
  rw [Frame.farSum,s.exits,sum_union (s.apart.mono inter_subset_right inter_subset_right)]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun _ hx => congrArg Fin.val (join_left (mem_inter.mp hx).2)
  exact sum_congr rfl fun _ hx => congrArg Fin.val (s.join_right (mem_inter.mp hx).2)

theorem choice (s : Sides G k S f A B)
    (ha : ∀ t, parent m t → G.OnPiece A c (paint (f r) t))
    (hb : ∀ t, parent m t → G.OnPiece B d (paint (f r) t))
    (hue : Hues m ((G.nb (f r) ∩ A).image c ∪ (G.nb (f r) ∩ B).image d)) :
    Choice G S f r m (join A c d) := by
  refine ⟨?_,fun t ht => s.join_piece (ha t ht) (hb t ht)⟩
  rwa [s.join_hues]

end Sides
end Chroma.Divide
end

/- ChoicePart -/
section
namespace Chroma.Divide.Part
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S A : Finset V}
    {a x y : V} {c : V → Hue} {t : Hue}

/-- With the parent set aside, every lost neighbour has the common mark. -/
private theorem painted_rest (ha : a ∉ A) (hx : x ∈ A) :
    ((G.nb x).erase a).image (join A c (paint a t)) =
      if ((G.restrict A).nb x).card = ((G.nb x).erase a).card then
        ((G.restrict A).nb x).image c
      else insert topHue (((G.restrict A).nb x).image c) := by
  have sub : (G.restrict A).nb x ⊆ (G.nb x).erase a := by
    intro v hv
    obtain ⟨_,e,h⟩ := G.restrict_mem.mp hv
    exact mem_erase.mpr ⟨fun he => ha (he ▸ h),e⟩
  have val (v : V) (hv : v ∈ (G.restrict A).nb x) :
      join A c (paint a t) v = c v := ite_eq_left (G.restrict_mem.mp hv).2.2
  have out (v : V) (hv : v ∈ (G.nb x).erase a) (hn : v ∉ (G.restrict A).nb x) :
      join A c (paint a t) v = topHue := by
    obtain ⟨ne,he⟩ := mem_erase.mp hv
    have nv : v ∉ A := fun h => hn (G.restrict_mem.mpr ⟨hx,he,h⟩)
    exact (ite_eq_right nv).trans (ite_eq_right ne)
  split
  · rename_i eq
    rw [← eq_of_subset_of_card_le sub eq.ge,image_congr val]
  rename_i ne
  obtain ⟨w,hw⟩ := not_subset.mp
    (show ¬ (G.nb x).erase a ⊆ (G.restrict A).nb x from
      fun h => ne (congrArg Finset.card (Subset.antisymm sub h)))
  ext u
  rw [mem_insert,mem_image,mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    by_cases hi : v ∈ (G.restrict A).nb x
    · exact .inr ⟨v,hi,(val v hi).symm⟩
    exact .inl (out v hv hi)
  rintro (rfl | ⟨v,hv,rfl⟩)
  · exact ⟨w,hw.1,out w hw.1 hw.2⟩
  exact ⟨v,sub hv,val v hv⟩

/-- All neighbours of the parent in the part use a front condition,
and every other vertex uses the ordinary marked condition. -/
theorem of_front (h : Part G S A) (hc : G.Cubic) (ha : a ∈ S)
    (hp : (G.restrict A).Proper c)
    (front : ∀ z ∈ G.nb a ∩ A, (G.restrict A).Front c z t)
    (loc : ∀ z ∈ (G.restrict A).verts, z ∉ G.nb a ∩ A → (G.restrict A).Local c z) :
    G.OnPiece A c (paint a t) := by
  have an : a ∉ A := fun he => (mem_sdiff.mp (h.sub he)).2 ha
  intro z hz
  have zv := (mem_sdiff.mp (h.sub hz)).1
  let g := join A c (paint a t)
  suffices hg : g z ∉ (G.nb z).image g ∧ ((G.nb z).image g).card = 2 from
    ⟨fun w hw e => hg.1 (mem_image.mpr ⟨w,hw,e.symm⟩),by
      change G.Local g z
      rw [Frame.Local,ite_eq_left (hc z zv)]
      exact hg.2⟩
  have rest := painted_rest (G := G) (c := c) (t := t) an hz
  change ((G.nb z).erase a).image g = _ at rest
  rw [show g z = c z from ite_eq_left hz]
  by_cases e : a ∈ G.nb z
  · have fr := front z (mem_inter.mpr ⟨G.symm e,hz⟩)
    have ga : g a = t := (ite_eq_right an).trans (ite_eq_left rfl)
    rw [← insert_erase e,image_insert,ga,rest,card_erase_of_mem e,hc z zv]
    by_cases d : ((G.restrict A).nb z).card = 2 <;>
      simpa [Frame.Front,d,hp.notMem_image z,and_assoc] using fr
  have lo := loc z (mem_inter.mpr ⟨zv,hz⟩) (fun he => e (G.symm (mem_inter.mp he).1))
  rw [erase_eq_of_notMem e,hc z zv] at rest
  rw [rest]
  by_cases d : ((G.restrict A).nb z).card = 3 <;>
    simpa [Frame.Local,d,hp.notMem_image z] using lo

theorem of_both (h : Part G S A) (hc : G.Cubic) (ha : a ∈ S)
    (ne : x ≠ y) (e : G.nb a ∩ A = {x,y})
    (b : Oct.Both (G.restrict A) x y c t t) :
    G.OnPiece A c (paint a t) := by
  obtain ⟨proper,loc,front⟩ := b
  rw [ite_eq_right ne] at front
  apply h.of_front hc ha proper
  · rw [e]
    intro z hz
    rcases mem_insert.mp hz with rfl|hy
    · exact front.1
    rw [mem_singleton.mp hy]
    exact front.2
  rw [e]
  intro z hz hn
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact loc z hz hn.1 hn.2

theorem of_rooted (h : Part G S A) (hc : G.Cubic) (ha : a ∈ S)
    (e : G.nb a ∩ A = {x}) (b : (G.restrict A).Rooted c x t) :
    G.OnPiece A c (paint a t) := by
  apply h.of_front hc ha b.1
  · rw [e]
    intro z hz
    rw [mem_singleton.mp hz]
    exact b.2.1
  rw [e]
  exact fun z hz hn => b.2.2 z hz (mt mem_singleton.mpr hn)

theorem of_marked (h : Part G S A) (hc : G.Cubic) (ha : a ∈ S)
    (e : G.nb a ∩ A = ∅) (b : (G.restrict A).Marked c) :
    G.OnPiece A c (paint a t) := by
  apply h.of_front hc ha b.1
  · rw [e]
    exact fun z hz => (notMem_empty z hz).elim
  exact fun z hz _ => b.2 z hz

end Chroma.Divide.Part
end

/- ChoiceShift -/
section
namespace Chroma.Divide
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S A B : Finset V}
    {f : ℕ → V} {k r m : ℕ} {c p : V → Hue}

/-- Translate finite colours modulo three and keep the common mark. -/
def slideHue (t : ℕ) (u : Hue) : Hue :=
  if u = topHue then topHue else ⟨(u.val + t) % 3,by omega⟩

def slide (B : Finset V) (t : ℕ) (c : V → Hue) (x : V) : Hue :=
  if x ∈ B then slideHue t (c x) else c x

theorem slide_in {x : V} (hx : x ∈ B) (t : ℕ) (c : V → Hue) :
    slide B t c x = slideHue t (c x) := ite_eq_left hx

theorem slide_out {x : V} (hx : x ∉ B) (t : ℕ) (c : V → Hue) :
    slide B t c x = c x := ite_eq_right hx

private theorem cancel_slide : ∀ (t : Fin 3) (u : Hue),
    slideHue (3 - t.val) (slideHue t.val u) = u ∧
    slideHue t.val (slideHue (3 - t.val) u) = u := by decide

def slidePerm (t : ℕ) (ht : t < 3) : Equiv.Perm Hue where
  toFun := slideHue t
  invFun := slideHue (3 - t)
  left_inv u := (cancel_slide ⟨t,ht⟩ u).1
  right_inv u := (cancel_slide ⟨t,ht⟩ u).2

theorem slide_top (t : ℕ) (ht : t < 3) : slidePerm t ht topHue = topHue :=
  by change slideHue t topHue = topHue; simp [slideHue]

theorem Part.restrict_piece (h : Part G S B) (hc : G.OnPiece (G.verts \ S) c p) :
    G.OnPiece B c p := by
  intro x hx
  let g := join B c p
  let j := join (G.verts \ S) c p
  have vx : g x = j x := (ite_eq_left hx).trans (ite_eq_left (h.sub hx)).symm
  have vy (y : V) (hy : y ∈ G.nb x) : g y = j y := by
    by_cases hb : y ∈ B
    · exact (ite_eq_left hb).trans (ite_eq_left (h.sub hb)).symm
    have nh : y ∉ G.verts \ S := fun he => (mem_sdiff.mp he).2 (h.closed x hx y hy hb)
    exact (ite_eq_right hb).trans (ite_eq_right nh).symm
  change (∀ y ∈ G.nb x, g x ≠ g y) ∧ G.Local g x
  constructor
  · intro y hy
    rw [vx,vy y hy]
    exact (hc x (h.sub hx)).1 y hy
  rw [Frame.Local,vx,image_congr vy]
  exact (hc x (h.sub hx)).2

theorem avoid_off (off : take G f B r = 0) {x : V} (hx : x ∈ G.nb (f r)) :
    x ∉ B := by
  have he : G.nb (f r) ∩ B = ∅ := card_eq_zero.mp off
  exact fun h => notMem_empty x (he ▸ mem_inter.mpr ⟨hx,h⟩)

/-- Every contact on a part untouched by the root has a finite colour,
even if the original choice was not assembled from marked pieces. -/
theorem Part.off_finite (h : Part G S B) (off : take G f B r = 0)
    (hc : Choice G S f r m c) {u x : V} (hu : u ∈ S) (hx : x ∈ G.nb u ∩ B) :
    c x ≠ topHue := by
  obtain ⟨he,xb⟩ := mem_inter.mp hx
  have ne : u ≠ f r := fun e => avoid_off off (e ▸ he) xb
  have un : u ∉ G.verts \ S := fun hv => (mem_sdiff.mp hv).2 hu
  have hp : parent m (if m < 2 then 1 else 0) := by
    by_cases h2 : m < 2 <;> simp [parent,h2]
  have hv := (hc.piece _ hp x (h.sub xb)).1 u (G.symm he)
  simpa only [ite_eq_left (h.sub xb),ite_eq_right un,paint,ite_eq_right ne] using hv

/-- Change the right part alone. Its outgoing edges all see the common
mark because the distinguished parent does not touch this part. -/
theorem Sides.slide_valid (s : Sides G k S f A B) (off : take G f B r = 0)
    (hc : Choice G S f r m c) (t : ℕ) (ht : t < 3) :
    Choice G S f r m (slide B t c) := by
  refine ⟨?_,?_⟩
  · have eq : G.farHues S f (slide B t c) r = G.farHues S f c r :=
      image_congr fun _ hx => slide_out (avoid_off off (mem_sdiff.mp hx).1) t c
    rw [eq]
    exact hc.hues
  intro u hu
  have full := hc.piece u hu
  let e := slidePerm t ht
  have top : e topHue = topHue := slide_top t ht
  have hb : G.OnPiece B (e ∘ c) (paint (f r) u) := by
    intro x hx
    apply use_piece ((s.right.restrict_piece full).permute e top) (fun _ h => ite_eq_left h) _ hx
    intro z hz y hy hn
    have ne : y ≠ f r := by
      rintro rfl
      exact avoid_off off (G.symm hy) hz
    rw [ite_eq_right hn,Function.comp_apply,paint,ite_eq_right ne,top]
  intro x hx
  apply use_piece (s.join_piece (s.left.restrict_piece full) hb) _ (fun _ _ _ _ hn => ite_eq_right hn) hx
  intro z hz
  rw [ite_eq_left hz]
  rw [← s.cover] at hz
  rcases mem_union.mp hz with ha|hb'
  · rw [slide_out (disjoint_left.mp s.apart ha),Sides.join_left ha]
  rw [slide_in hb',s.join_right hb']
  rfl

end Chroma.Divide
end

/- ChoiceFlat -/
section
namespace Chroma.Divide
open Finset Oct Oct.Coarse Oct.Fiber
variable {V : Type} [DecidableEq V] {G : Frame V} {S A B : Finset V}
    {f : ℕ → V} {k r m : ℕ} {c : V → Hue}

private theorem finite_slide_sum {D : Finset V}
    (hf : ∀ x ∈ D, c x ≠ topHue) (t : ℕ) :
    (∑ x ∈ D, (slideHue t (c x)).val) % 3 =
      ((∑ x ∈ D, (c x).val) + t * D.card) % 3 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    have hv : (slideHue t (c x)).val = ((c x).val + t) % 3 := by
      rw [slideHue,ite_eq_right (hf x (mem_insert_self _ _))]
    have he := ih (fun y hy => hf y (mem_insert_of_mem hy))
    rw [sum_insert hx,sum_insert hx,hv,card_insert_of_notMem hx,mul_add,mul_one]
    omega

namespace Sides

theorem slide_sum (s : Sides G k S f A B) (off : take G f B r = 0)
    (hc : Choice G S f r m c) (t : ℕ) {u : V} (hu : u ∈ S) :
    (∑ x ∈ G.nb u \ S, (slide B t c x).val) % 3 =
      ((∑ x ∈ G.nb u \ S, (c x).val) + t * (G.nb u ∩ B).card) % 3 := by
  have hd : Disjoint (G.nb u ∩ A) (G.nb u ∩ B) :=
    s.apart.mono inter_subset_right inter_subset_right
  have eqA : (∑ x ∈ G.nb u ∩ A, (slide B t c x).val) =
      ∑ x ∈ G.nb u ∩ A, (c x).val :=
    sum_congr rfl fun _ hx =>
      congrArg Fin.val (slide_out (disjoint_left.mp s.apart (mem_inter.mp hx).2) t c)
  have eqB : (∑ x ∈ G.nb u ∩ B, (slide B t c x).val) =
      ∑ x ∈ G.nb u ∩ B, (slideHue t (c x)).val :=
    sum_congr rfl fun _ hx => congrArg Fin.val (slide_in (mem_inter.mp hx).2 t c)
  have he := finite_slide_sum (D := G.nb u ∩ B)
    (fun _ hx => s.right.off_finite off hc hu hx) t
  rw [s.exits,sum_union hd,sum_union hd,eqA,eqB]
  omega

/-- One and the same recolouring translates every coordinate by its
number of contacts with the right part, reduced modulo three. -/
theorem slide_choice (s : Sides G k S f A B) (off : take G f B r = 0)
    (hc : Choice G S f r m c) (t : ℕ) (ht : t < 3) :
    Choice G S f r m (slide B t c) ∧
    ∀ i < (slots (sheet k).rows r).length,
      val (tones G S (sheet k).rows r f (slide B t c)) i =
        (val (tones G S (sheet k).rows r f c) i + t * val (slice G (sheet k).rows f B r) i) % 3 := by
  refine ⟨s.slide_valid off hc t ht,?_⟩
  intro i hi
  have hu : face (sheet k).rows r f i ∈ S := by
    apply s.chart.on_shore
    rw [List.getD_eq_getElem _ _ hi]
    exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hi)).1
  rw [digit_tones hi,digit_tones hi,s.slide_sum off hc t hu,slice,digit_map _ _ hi,take]
  rw [Nat.mod_add_mod,← Nat.add_mod_mod _ (t * (_ % 3)),Nat.mul_mod_mod,Nat.add_mod_mod]
  rfl

theorem flat (s : Sides G k S f A B) (off : take G f B r = 0) :
    Flat (slots (sheet k).rows r).length (slice G (sheet k).rows f B r)
      (Fail G S (sheet k).rows f r m) := by
  rintro _ ⟨c,hc,rfl⟩ t ht
  obtain ⟨hd,eq⟩ := s.slide_choice off hc t ht
  exact ⟨_,⟨_,hd,rfl⟩,eq⟩

/-- Also applies when the left part is fixed by a branch predicate. -/
theorem flat_of (s : Sides G k S f A B) (off : take G f B r = 0)
    {P : (V → Hue) → Prop} (stable : ∀ c t, t < 3 → P c → P (slide B t c)) :
    Flat (slots (sheet k).rows r).length (slice G (sheet k).rows f B r)
      (fun z => ∃ c, Choice G S f r m c ∧ P c ∧ tones G S (sheet k).rows r f c = z) := by
  rintro _ ⟨c,hc,hp,rfl⟩ t ht
  obtain ⟨hd,eq⟩ := s.slide_choice off hc t ht
  exact ⟨_,⟨_,hd,stable c t ht hp,rfl⟩,eq⟩

end Sides
end Chroma.Divide
end

/- OctDPacketDef -/
section
/-! The same pin numbering from the initial sheet is used for both joins.
The key records exactly which attachments a certificate can discharge. -/
namespace Chroma.Divide
open Oct

def dpacketRows₂ (k s : ℕ) (I : List ℕ) (s' : ℕ) (I' : List ℕ) : Table :=
  joinRows (Draw.rows k s I) (Draw.shape s') (Draw.links k s' I')

namespace DPacket

structure Key where
  k : ℕ
  parts : List (ℕ × List ℕ)
  root : ℕ
  mode : ℕ

private def keyBlocks : ℕ → List Key
  | 0 => [⟨1,[(0,[2,3,4])],8,2⟩,
      ⟨1,[(0,[2,3,4]),(1,[0,5,6])],9,2⟩,
      ⟨1,[(0,[2,3,4]),(1,[1,5,6])],8,2⟩,
      ⟨1,[(0,[2,3,6])],8,2⟩,
      ⟨1,[(0,[2,3,6]),(1,[0,5,6])],14,2⟩,
      ⟨1,[(0,[2,3,6]),(1,[1,5,6])],14,2⟩,
      ⟨1,[(0,[2,4,5])],12,2⟩,
      ⟨1,[(0,[2,4,5]),(1,[0,5,6])],9,2⟩,
      ⟨1,[(0,[2,4,5]),(1,[1,5,6])],16,2⟩,
      ⟨1,[(0,[2,5,6])],9,2⟩,
      ⟨1,[(1,[0,5,6])],15,2⟩,
      ⟨1,[(1,[1,5,6])],8,2⟩,
      ⟨1,[(2,[0,5,2,6])],9,4⟩,
      ⟨1,[(2,[2,6,0,5])],9,4⟩]
  | 1 => [⟨1,[(2,[2,5,0,6])],9,4⟩,
      ⟨2,[(0,[0,2,6])],9,2⟩,
      ⟨2,[(0,[0,4,6])],11,2⟩,
      ⟨2,[(0,[0,5,6])],11,2⟩,
      ⟨2,[(0,[1,2,6])],11,2⟩,
      ⟨2,[(4,[2,3,4,6,0])],99,0⟩,
      ⟨2,[(4,[2,6,3,4,0])],99,0⟩,
      ⟨3,[(0,[0,3,6])],7,2⟩,
      ⟨3,[(0,[0,3,6]),(1,[2,4,5])],7,2⟩,
      ⟨3,[(0,[0,3,6]),(1,[4,5,6])],7,2⟩,
      ⟨3,[(0,[0,4,6])],7,2⟩,
      ⟨3,[(0,[0,4,6]),(1,[2,4,5])],7,2⟩,
      ⟨3,[(0,[0,5,6])],15,2⟩,
      ⟨3,[(0,[0,5,6]),(1,[2,4,5])],7,2⟩]
  | 2 => [⟨3,[(0,[1,3,6])],6,2⟩,
      ⟨3,[(0,[1,3,6]),(1,[2,4,5])],6,2⟩,
      ⟨3,[(0,[1,3,6]),(1,[4,5,6])],13,2⟩,
      ⟨3,[(0,[1,4,6])],6,2⟩,
      ⟨3,[(0,[1,4,6]),(1,[2,4,5])],6,2⟩,
      ⟨3,[(0,[1,5,6])],6,2⟩,
      ⟨3,[(0,[1,5,6]),(1,[2,4,5])],6,2⟩,
      ⟨3,[(1,[2,4,5])],6,2⟩,
      ⟨3,[(1,[4,5,6])],13,2⟩,
      ⟨3,[(2,[0,4,2,5])],7,4⟩,
      ⟨3,[(2,[0,5,2,4])],7,4⟩,
      ⟨3,[(2,[2,4,0,5])],14,4⟩,
      ⟨3,[(2,[1,4,2,5])],6,4⟩,
      ⟨3,[(2,[1,5,2,4])],6,4⟩]
  | 3 => [⟨3,[(2,[2,5,1,4])],13,4⟩,
      ⟨5,[(1,[1,4,5])],9,2⟩,
      ⟨5,[(2,[0,5,2,4])],99,0⟩,
      ⟨6,[(0,[1,5,6])],15,2⟩,
      ⟨6,[(0,[2,3,5])],8,2⟩,
      ⟨6,[(0,[2,3,5]),(1,[0,5,6])],9,2⟩,
      ⟨6,[(0,[2,4,5])],15,2⟩,
      ⟨6,[(0,[2,4,5]),(1,[0,5,6])],9,2⟩,
      ⟨6,[(0,[2,5,6])],8,2⟩,
      ⟨6,[(1,[0,5,6])],10,2⟩,
      ⟨7,[(0,[2,3,5])],7,2⟩,
      ⟨7,[(0,[2,5,6])],7,2⟩,
      ⟨7,[(0,[4,5,6])],13,2⟩,
      ⟨7,[(2,[1,5,3,4])],9,4⟩]
  | 4 => [⟨8,[(0,[2,4,6])],8,2⟩,
      ⟨8,[(0,[2,5,6])],8,2⟩,
      ⟨10,[(1,[4,5,6])],15,2⟩,
      ⟨11,[(0,[2,4,6])],12,2⟩,
      ⟨11,[(0,[2,4,6]),(1,[3,5,6])],8,2⟩,
      ⟨11,[(0,[2,5,6])],13,2⟩,
      ⟨11,[(0,[2,5,6]),(1,[3,4,6])],8,2⟩,
      ⟨11,[(1,[3,4,6])],14,2⟩,
      ⟨11,[(1,[3,5,6])],14,2⟩,
      ⟨14,[(0,[2,4,5])],8,2⟩,
      ⟨14,[(0,[2,5,6])],13,2⟩,
      ⟨14,[(1,[1,5,6])],16,2⟩,
      ⟨14,[(2,[2,6,1,5])],11,4⟩,
      ⟨14,[(2,[2,5,1,6])],11,4⟩]
  | 5 => [⟨15,[(0,[1,5,6])],9,2⟩,
      ⟨15,[(0,[2,4,6])],13,2⟩,
      ⟨15,[(0,[3,4,5])],6,2⟩,
      ⟨15,[(0,[4,5,6])],13,2⟩,
      ⟨15,[(1,[1,5,6])],6,2⟩,
      ⟨15,[(1,[4,5,6])],13,2⟩,
      ⟨15,[(5,[1,6,3,4,5])],6,4⟩,
      ⟨15,[(4,[1,6,3,4,5])],6,4⟩,
      ⟨15,[(3,[1,3,4,6,5])],13,4⟩,
      ⟨15,[(3,[1,4,5,3,6])],6,4⟩,
      ⟨15,[(3,[2,5,6,4,3])],7,4⟩,
      ⟨16,[(0,[3,4,5])],11,2⟩,
      ⟨16,[(0,[3,5,6])],16,2⟩,
      ⟨16,[(0,[4,5,6])],15,2⟩]
  | 6 => [⟨17,[(0,[2,5,6])],11,2⟩,
      ⟨17,[(0,[3,5,6])],14,2⟩,
      ⟨17,[(0,[4,5,6])],15,2⟩,
      ⟨17,[(1,[2,5,6])],11,2⟩,
      ⟨18,[(0,[1,5,6])],13,2⟩,
      ⟨18,[(0,[1,5,6]),(1,[3,4,6])],9,2⟩,
      ⟨18,[(1,[3,4,5])],12,2⟩,
      ⟨18,[(1,[3,4,6])],12,2⟩,
      ⟨18,[(2,[0,5,4,6])],12,4⟩,
      ⟨18,[(2,[0,6,4,5])],12,4⟩,
      ⟨18,[(2,[1,5,3,6])],14,4⟩,
      ⟨18,[(2,[1,6,3,5])],4,4⟩,
      ⟨18,[(2,[3,6,1,5])],14,4⟩,
      ⟨18,[(2,[3,6,4,5])],13,4⟩]
  | 7 => [⟨18,[(2,[5,6,3,4])],11,4⟩,
      ⟨18,[(2,[4,6,3,5])],11,4⟩,
      ⟨18,[(2,[4,5,3,6])],11,4⟩,
      ⟨18,[(5,[0,5,3,6,4])],13,4⟩,
      ⟨18,[(5,[0,5,3,4,6])],13,4⟩,
      ⟨18,[(5,[0,6,3,4,5])],14,4⟩,
      ⟨18,[(3,[1,4,6,3,2])],11,4⟩,
      ⟨18,[(3,[1,5,6,3,2])],11,4⟩,
      ⟨21,[(0,[4,5,6])],13,2⟩,
      ⟨21,[(1,[4,5,6])],13,2⟩,
      ⟨23,[(0,[2,5,6])],8,2⟩,
      ⟨24,[(2,[2,5,0,6])],13,4⟩,
      ⟨25,[(1,[3,4,6])],11,2⟩,
      ⟨30,[(2,[1,4,3,6])],9,4⟩]
  | 8 => [⟨30,[(3,[1,2,4,6,3])],4,4⟩,
      ⟨31,[(1,[4,5,6])],14,2⟩,
      ⟨32,[(0,[4,5,6])],17,2⟩,
      ⟨32,[(1,[4,5,6])],15,2⟩,
      ⟨33,[(1,[4,5,6])],16,2⟩,
      ⟨36,[(0,[0,3,5])],12,2⟩,
      ⟨36,[(0,[1,4,5])],11,2⟩,
      ⟨36,[(0,[2,3,4])],10,2⟩,
      ⟨36,[(0,[3,4,5])],10,2⟩,
      ⟨36,[(1,[3,4,5])],10,2⟩,
      ⟨36,[(3,[0,4,5,1,3])],99,0⟩,
      ⟨40,[(0,[3,5,6])],8,2⟩,
      ⟨41,[(0,[0,5,6])],10,2⟩,
      ⟨41,[(0,[2,5,6])],8,2⟩]
  | 9 => [⟨41,[(0,[3,5,6])],15,2⟩,
      ⟨42,[(0,[3,5,6])],11,2⟩,
      ⟨43,[(0,[2,5,6])],16,2⟩,
      ⟨45,[(1,[4,5,6])],12,2⟩,
      ⟨45,[(2,[3,6,4,5])],12,4⟩,
      ⟨45,[(3,[0,3,6,5,2])],13,4⟩,
      ⟨46,[(0,[2,4,5])],6,2⟩,
      ⟨46,[(0,[4,5,6])],14,2⟩,
      ⟨46,[(1,[2,4,5])],8,2⟩,
      ⟨46,[(1,[4,5,6])],13,2⟩,
      ⟨46,[(3,[1,4,6,3,5])],15,4⟩,
      ⟨46,[(3,[2,4,6,3,5])],14,4⟩,
      ⟨46,[(3,[2,5,6,3,4])],13,4⟩,
      ⟨48,[(0,[3,4,5])],13,2⟩]
  | 10 => [⟨48,[(0,[4,5,6])],14,2⟩,
      ⟨48,[(1,[3,4,5])],14,2⟩,
      ⟨48,[(1,[4,5,6])],14,2⟩,
      ⟨48,[(4,[1,5,2,6,4])],7,4⟩,
      ⟨48,[(3,[1,4,5,6,2])],7,4⟩,
      ⟨50,[(0,[1,4,5])],12,2⟩,
      ⟨50,[(0,[2,5,6])],6,2⟩,
      ⟨50,[(0,[3,4,6])],7,2⟩,
      ⟨50,[(0,[4,5,6])],14,2⟩,
      ⟨50,[(1,[4,5,6])],14,2⟩,
      ⟨50,[(3,[1,2,6,4,5])],6,2⟩,
      ⟨50,[(3,[1,5,6,4,2])],13,2⟩,
      ⟨50,[(3,[1,5,6,3,4])],9,2⟩,
      ⟨51,[(0,[3,4,5])],12,2⟩]
  | 11 => [⟨51,[(1,[3,4,5])],13,2⟩,
      ⟨51,[(2,[3,5,4,6])],12,4⟩,
      ⟨51,[(2,[4,6,3,5])],13,4⟩,
      ⟨51,[(4,[1,6,2,4,3])],5,2⟩,
      ⟨51,[(3,[1,3,4,2,6])],5,2⟩,
      ⟨51,[(4,[1,6,4,5,3])],5,4⟩,
      ⟨51,[(3,[1,3,4,5,6])],5,4⟩,
      ⟨51,[(3,[1,4,6,3,5])],5,4⟩,
      ⟨51,[(9,[1,5,2,4,6,3])],99,0⟩,
      ⟨51,[(9,[1,6,2,4,5,3])],99,0⟩,
      ⟨51,[(7,[1,6,2,4,3,5])],99,0⟩,
      ⟨52,[(0,[3,4,5])],7,2⟩,
      ⟨52,[(0,[4,5,6])],13,2⟩,
      ⟨52,[(1,[4,5,6])],14,2⟩]
  | 12 => [⟨54,[(0,[4,5,6])],15,2⟩,
      ⟨54,[(1,[4,5,6])],17,2⟩,
      ⟨54,[(4,[0,6,3,5,4])],99,0⟩,
      ⟨54,[(6,[2,6,4,0,3,5])],99,0⟩,
      ⟨56,[(4,[2,4,3,5,6])],8,4⟩,
      ⟨56,[(4,[2,5,3,4,6])],8,4⟩,
      ⟨56,[(3,[2,4,6,5,3])],8,4⟩,
      ⟨56,[(3,[2,5,6,4,3])],8,4⟩,
      ⟨56,[(9,[1,4,5,6,3,2])],8,4⟩,
      ⟨56,[(9,[1,4,5,6,2,3])],11,4⟩,
      ⟨56,[(9,[1,5,4,6,3,2])],8,4⟩,
      ⟨56,[(9,[1,5,4,6,2,3])],12,4⟩,
      ⟨56,[(7,[1,2,3,4,5,6])],1,4⟩,
      ⟨56,[(7,[1,2,3,5,4,6])],1,4⟩]
  | 13 => [⟨65,[(0,[2,3,5])],13,2⟩,
      ⟨65,[(0,[3,4,6])],11,2⟩,
      ⟨65,[(0,[3,5,6])],11,2⟩,
      ⟨71,[(0,[4,5,7])],13,2⟩,
      ⟨71,[(0,[4,6,7])],13,2⟩,
      ⟨73,[(0,[5,6,7])],14,2⟩,
      ⟨78,[(0,[5,6,7])],12,2⟩]
  | _ => []

def key (id : ℕ) : Key :=
  (keyBlocks (id / 14)).getD (id % 14) ⟨0,[],0,3⟩

def rows (k : ℕ) (parts : List (ℕ × List ℕ)) : Table :=
  parts.foldl (fun R x => joinRows R (Draw.shape x.1) (Draw.links k x.1 x.2)) (sheet k).rows

def hit (id k : ℕ) (parts : List (ℕ × List ℕ)) (bad : Bool) : Bool :=
  let t := key id
  decide (id < 189) && t.k == k && t.parts == parts &&
    (t.mode == 2 || t.mode == (if bad then 4 else 0))

end DPacket

/-- A bad remainder must be connected. A good remainder may be disconnected. -/
def dpacketHit (id k s : ℕ) (I : List ℕ) (bad : Bool) : Bool :=
  DPacket.hit id k [(s,I)] bad

def dpacketHit₂ (id k s : ℕ) (I : List ℕ) (s' : ℕ) (I' : List ℕ) (bad : Bool) : Bool :=
  DPacket.hit id k [(s,I),(s',I')] bad

end Chroma.Divide
end

/- OctDPacketCheck -/
section
namespace Chroma.Divide.DPacket
open Oct

private def colorBlocks : ℕ → List OrbitData
  | 0 => [⟨8,5,5,193426969173607443473635871,193390387966168130370158080⟩,
      ⟨9,5,3,8198803103389323200,141859489371783224⟩,
      ⟨8,5,3,8214543180454702826,128326684328882247⟩,
      ⟨8,6,9,3516738314753491026409976238133651196241695081919,742168800122173160527909206015231207511813433482⟩,
      ⟨14,5,3,2432769464241221639,848914175859098048⟩,
      ⟨14,5,3,7552235377223237695,8392734433843871800⟩,
      ⟨12,6,9,2923003231148364001077710807128738498690778380966,2934421212689776025147245262553682498523256585762⟩,
      ⟨9,5,3,4426796522928344632,889215140340171200⟩,
      ⟨16,5,3,5381539870524538943,2025513660256092216⟩,
      ⟨9,7,15,1601057217884371034121716008381683067110002677055293465679872897713067259410235666,282590593783670173285770647272687338497069300841949919053209333634274835513724208⟩,
      ⟨15,7,16,1687567071139341117691596376937209785897366015580012351125877222874546602428848201191494163210242,434545564961770245386761167841593783737084926020852486786365999665729337959776033324714171637760⟩,
      ⟨8,7,16,77334102436169054329651889546320458988912448621391136281616050128078696363196754407336609530402,717920761652306853407478853339222024625677005674971217538620588486792886915474473697289238612100⟩,
      ⟨9,5,4,18167534155128411668872960,18892712490612127822774512⟩,
      ⟨9,6,6,73293133957248584225722942972858651776,84409877025569414694739157504070069056⟩]
  | 1 => [⟨9,5,5,36874984177707201362346062642688,40255991851983022958664367473632⟩,
      ⟨9,6,8,1132459606877986939227843998557823601791343,8711227352237357599825123145682828366876911⟩,
      ⟨11,6,8,12805505543876896055096973274454483177523356,9233901041850504021280165855839168522111203⟩,
      ⟨11,7,15,498890216478957558301337078706437972597855903811888138649428872759114271075872156,1308161128158527740422639036203459178037912794758743999645679618902566417306505827⟩,
      ⟨11,6,9,559481052077805399214716798639213087496037775747,1484337585271798966020830384984204477849855743744⟩,
      ⟨9,3,1,4835092,9278026⟩,
      ⟨9,3,1,12969748,4822602⟩,
      ⟨7,6,8,26542024619120161506292216956280563231223,55466025807400033465765297124213873298742⟩,
      ⟨7,5,5,1229249071568138055459445668864,1200463333135308059932885984⟩,
      ⟨7,5,5,1266450174637129196412391791547,1228036556717768544063155339667⟩,
      ⟨7,7,14,94251973548358636721832366241909941610528537602339103495575008796721189,112396017655351017303793232873836754506016902408529181459930394165427567⟩,
      ⟨7,5,5,679596440421817442608727719967,402160054079573896289681701888⟩,
      ⟨15,7,15,800263689698099315798782593862131217252139263292289307555413902567698071295,9955435125426075601248739270138562562534473571850853930103695314430464129791⟩,
      ⟨7,5,5,951975878403532427493427360608,106425354871383050796617703455⟩]
  | 2 => [⟨6,6,8,26542024619120225329065471386620286662633,55466025807399945558900657685535732086477⟩,
      ⟨6,5,5,1229256325121918900306105334816,1204090114032721206150464232⟩,
      ⟨13,5,4,757830268455573520941295,1022375036221856214943805⟩,
      ⟨6,7,13,113951190594493518373900045595577985336967695528738813747620930124,67465686850169447668056724635986915482350918632701613663074022220⟩,
      ⟨6,5,5,30948500612190827902846382107,835572049447424999541919097824⟩,
      ⟨6,7,13,821518150242612116524886197751434749044013713891352971898974073444,1693224189483521017292815583713500919168053343631832885979942190796⟩,
      ⟨6,5,5,180706600015021025438385275872,171903202197730083299192241152⟩,
      ⟨6,7,14,67297100824266274252687350491660162229993539927360075490082034342657374276239362,49153742322952491151901965531750532080813463477373483032094817891755039752456256⟩,
      ⟨13,8,41,200033058399838820906586412027733225433446841442388918833913250511656749445113142393115935977058344669208461039938625476506126576320464898922426741522900428187924527396877391176808312947416966352937182612257265042850453577063106194383,956568275885192588587158938574755402239148309173346867417651735711517402786505525817409409879981769957614704322680175860412419438814376945239627823494186248421857574198311000034230755426449349637894533486611741525431585432066326375373⟩,
      ⟨7,5,5,922086408245584781334737320976,1249566278892109789081278349746⟩,
      ⟨7,5,5,922086408245584781334737320976,1249566278892109789081278349746⟩,
      ⟨14,5,5,82847686417109694290587549376,652410080140612220409111118816⟩,
      ⟨6,5,5,922086408245584781334737321472,1250804218931359141025162462176⟩,
      ⟨6,5,5,922086408245584781334737321472,1250804218931359141025162462176⟩]
  | 3 => [⟨13,5,5,82847686417109693325293648918,652410115595244513639056539679⟩,
      ⟨9,6,9,801302526611292467941894512940635877914693488345023,1777973831720666733951561649358107740072916983775743⟩,
      ⟨10,4,2,871663657203,1039179714755⟩,
      ⟨15,7,15,311712304039699248316893348818224885528989908613834045981750099900399619942645247,1454406535535861180921776666781298084209191923777000722049825663947426367310691839⟩,
      ⟨8,6,8,1829357999394905237558804347093621898084589,20558499474723324532717863342368129797914504⟩,
      ⟨9,5,3,785663103279558663,3145724842930799040⟩,
      ⟨15,6,8,12805482007596529436948672609488805065106910,22126300349983524436066161496396323614666074⟩,
      ⟨9,5,3,9090250831843561016,1017563369240031680⟩,
      ⟨8,7,15,628229980157059017891849167325874803843495652818533539680104536585807084515631136,1260338995303568127805069874150961492528604043927330605416668180783664878850777120⟩,
      ⟨10,7,14,1487975249732659801584295896349496109199298032226402790756141212490746934022008422400,22054231721501769177417144745162448190468090148090868201092579051680222463314132992⟩,
      ⟨7,6,8,13951577043685748747887594179422779827592,66355061529307090619278640593255741723336⟩,
      ⟨7,7,17,497968263190408466260960975732874677432122938686268469700771582629039927682363173896320,15609648091048143351635239964668635554058771988711763409166594434387655718594047787280⟩,
      ⟨13,8,29,9701228935524717349794806099368773205642378090891236976304581773025484081115670805285461910597122822426008997115007440068489108385340222215624961981,2409996978325238682723676722367726222152533417701352906309955801189028219523228610817780984001534276137550406676231762283505352063578458771784805779⟩,
      ⟨9,6,6,940608391909231091536661392088104014,685702712505715043600038530405044670⟩]
  | 4 => [⟨8,6,8,87112285913220856617658909428684831225322,87110958592642775954457647301596610631166⟩,
      ⟨8,7,15,296485644492139693398717999645688304134599986697811063109404864223704278327095720,140918972601759891582605929515755572776854366173041070707081117111294790734706030⟩,
      ⟨15,8,37,42081087212081256375469976413876461358675461439086417529946940213453405072070691536109960780957543948330243772509488929660812602290730042427986807095200452039648507394492043858604079420538052994360892616142225407,42081087212304004171718429971161817745127865933171895432280693848872168830753030294215169263914098878087707393607175558187768967333465616054744659547741738699391290954041344702659708273430475125723716920214028287⟩,
      ⟨12,7,13,109522871078827433458453443338704144129825478800626770793014324,50216813389711146067800828062227488293971443769542228875779⟩,
      ⟨8,6,9,2989507920269684819674306044590077082302070648925887,2987367151023163411731220910312918933678770828111360⟩,
      ⟨13,7,13,109522869446260500544356999453708735495579232866139006501463092,50212772375043561725503200720246721307732079806015675865603⟩,
      ⟨8,6,9,2989507920269684819674306044590077082302070648925887,2987367151023163411731220910312918933678770828111360⟩,
      ⟨14,8,36,1167984798094418507058504565461499707667918732919169611310954638008975255445359287320024750867370956634507101737344767876796596637999118918748857604325290006133952455490562656547779042209719209106,1167984798098383208584297862953955316088249575172012415619925597112988993052156149863823156622993743322679211656687964008366815619087659561853465487133928765151825999296051760124082406786798752033⟩,
      ⟨14,8,36,1167984798094418507058504565461499707667918732919169611310954638008975255445359287320024750867370956634507101737344767876796596637999118918748857604325290006133952455490562656547779042209719209106,1167984798098383208584297862953955316088249575172012415619925597112988993052156149863823156622993743322679211656687964008366815619087659561853465487133928765151825999296051760124082406786798752033⟩,
      ⟨8,6,9,1118962155931035443600528503794264036056673288704,239777603885320835956505448123840274404389944320⟩,
      ⟨13,7,14,7237005577330621578761067296234218851449651008288730894356280564987050901374,441711764967858473560103031596183000707022677687571358596304160133562367⟩,
      ⟨16,7,15,1157601126036141935866309672872178857218511667929674287647728659667837655178501693731733439,1411220737720787488670831632548924925624075215989050194050404125297905998233150288464396456⟩,
      ⟨11,5,5,40132275183837771732800792140986,39693348068651946500289814600872⟩,
      ⟨11,5,5,20148557300271767856453187005463,39445760060804958402922485410828⟩]
  | 5 => [⟨9,7,16,4338150623276051261412242708455746485112642418094081269554596881084980008870447281,2168322663057983075090420402972306439752955795751082507663361912418925318094669996⟩,
      ⟨13,7,15,4978975028545448198060193766035194269143096076780113003971009272252068823039,52487725753370374829491635271176649090502414857528707686721982330268123428526⟩,
      ⟨6,7,16,7422736088468917391067788101468691156079286575361539882026540818801347542544089087,165930063877074107995401126640882062165411256492399907029899891365891262741348608⟩,
      ⟨13,8,27,6679472199924807829318606387840624504611774490099570116559330021835163660611673099043870498532745207505107938413417298751919697380245503,291116310355390861899062460048546108493110645520792380342240247829804499292144721757268041535541640022141914218222472132592727896400723966⟩,
      ⟨6,7,16,1174628485130239870909251436449191478872293545180870070969207083155944893870071272575336447,2037035983923036446525199871285643013802736281454408642313072430990982791741188147155595103⟩,
      ⟨13,8,42,4089339093508973983437073995712998390751027452149171460390654045104897747084350890699675598374115543152842005133303992279145028215253846386577937156945015696051708931099742051091082224672667836977492541942211951121158819896245868265343,1203119351592571958897640876854773082157431825063422808684911120116055804603504402513220699882924643359144231419089653594999615088600960822112179598281409782835385077215981964717177398582549768503812277581611734327997529431434552379774566270⟩,
      ⟨6,6,6,73947364945986924546381320725432632512,73285378867016989976463045828234259219⟩,
      ⟨6,6,6,234056218395476592417581511009700690735104,10803985756747181385417043557900366372990⟩,
      ⟨13,5,5,14763480688853264784561392306176,20343802482812408377660990817248⟩,
      ⟨6,5,5,1265640156589058443486485359616,1230010694798284057799762654797⟩,
      ⟨7,6,6,84413900786278067184712812351157432363,81126094301212628878825050419306692669⟩,
      ⟨11,6,8,522673522724804836250403866756890373390080,14896199585973437203582051998121346541290496⟩,
      ⟨16,7,18,28462835550018859608402482196113825016482162877622515637394991432195031662296236351497010069512517,130370302483509979168121912844642629261356649162561832528260578084323519943533784622811661832⟩,
      ⟨15,7,15,32537576605186351279516000008709520091769071751852739629141324201655232865087686,322538864387095367405264515508531611363263652720867525159937766767646106134479376⟩]
  | 6 => [⟨11,7,14,355136260020455250245557644831804863369931928578067307027903900288421797743,2776158450533036377852010384487252707982601848625886141640411591966346976109⟩,
      ⟨14,7,15,439141498432492593437530701304558915467356529367059060930576315477961983954878463,504969301163932384712557046617638315208263091603719044963971481112239156567048280⟩,
      ⟨15,7,14,113961635439254102076810834801992530476752866803551542057392217807826092031,5006802848677254379743073569247205374161966399606278746963080371511993221120⟩,
      ⟨11,7,15,45973306762961630068022711519630092113248626631465764413506833450953452393017855793790383,891949712065312989202134337736537082933814695901018043343517930307066279702352694973332651⟩,
      ⟨13,7,17,1899106055552722887521476043290247795959943980361197739064708908823937810377605638,4154678057797707051747303127329428090949032855458480969287734825411123959976987920⟩,
      ⟨9,6,9,2990484287772852440666842952771476773861753432571392,2989958332795640075679726320912822995621748253655040⟩,
      ⟨12,8,38,5352030097776093881571322263777749003105385330890697337626634961130547131152827955194931455489180739034773661288968204365103206423272490124768788866927139527003628192896808774043179529774062623857036078866,52256569970001020360279952732987514318621733981714372213125625070987043668288915284388278129853912365075261837826189608670713388633551931794955026064729245965953385330378659240801365193244865716342133096456⟩,
      ⟨12,9,43,873486865685655416095558392382866295754654498465867086786855509090208268513509415510202672799361376704418600889620979069377928270949661707857324748910893290387842380626140484969948091566172856182203710940353133816936112954215911768,84506263392814964733928291333170710328371544846935532639482358774988209045418359658970015709702382168278475505328937402000783720321941690634721635849301913562165157103203572601305205395397976544899493291035605357048431512957824868868⟩,
      ⟨12,6,10,699642568658909304968847629953048674240189808213832827647,951812819625580455315891900809475008109712443988259655752⟩,
      ⟨12,6,9,2573049793355291925503992143605586181756720047202815,1481147863893408348279971591477507572996728871786680⟩,
      ⟨14,6,9,677196708230838886110756987153767045369987237412352,2729343784323416527861737093142546150197071766355968⟩,
      ⟨4,6,10,1568704290851529875865274408670769604066486416264821578713,1567762393822736689543764638824748876188879452625529051665⟩,
      ⟨14,6,10,1568413428513108245227425028585828341040347992977698716672,1568519721373704529938232739270841819574530286204988948480⟩,
      ⟨13,7,16,25243132826372673524392119012780288251445158874401719286638619937318101471781401805369311232,77085097434873436291151533247437710776958387595548344073803065866445617118441390942978048⟩]
  | 7 => [⟨11,7,15,31098374155928183647524650278547327665202827551403292517636712215067516594998736814080,24137489347289233903810236255973237204597607923995345299103844992617403546559745884160⟩,
      ⟨11,7,15,31098374155928183647524650278547327665202827551403292517636712215067516594998736814080,24137489347289233903810236255973237204597607923995345299103844992617403546559745884160⟩,
      ⟨11,7,15,31098374155928183647524650278547327665202827551403292517636712215067516594998736814080,24137489347289233903810236255973237204597607923995345299103844992617403546559745884160⟩,
      ⟨13,6,9,1367866573734986904909441780710945622804405914691176959,2990443984094517569223630823750299330247104879820991⟩,
      ⟨13,6,9,1367866573734986904909441780710945622804405914691176959,2990443984094517569223630823750299330247104879820991⟩,
      ⟨14,6,8,490965072935534939250521900198947144110578794615,782111184090431540869965836704740538343821423048⟩,
      ⟨11,5,5,177125690901970345494494483424,720994745221549360247517407232⟩,
      ⟨11,5,5,177125690901970345494494483424,720994745221549360247517407232⟩,
      ⟨13,8,35,105613133723023695935584818343175589515478035021977131385967254308895015755993527736928104360839276698428076922395357260959249405165469948482009030739058231293085034515590516083756,27701076670273779424061974943649432217336849102387740273620403072794653184283574839070404542745621200057621153126321316592240691971225286769937629843109975122870061999327359872⟩,
      ⟨13,8,29,57614239040309148592762228170133142049460903064789557634633435342765482672580595330912652149255762432256310210328111076806819122739496592288972656769180348495209652,6159638891666790596612766935733007238714697603717876193664728079013616223902276170488158544948359121378768914467284477750145176032151203034772631261088905505313669120⟩,
      ⟨8,7,14,72882441422108353595310923117268722393766942777319715906491088594826869597,1809693106097614745451998652757604376420742456847557582983730831973285802311⟩,
      ⟨13,5,5,33951684058804511251037116205184703,485985511349198662475322590494751⟩,
      ⟨11,8,29,13853021575396854410354025621505781951297861464599926382532515448249770341843473041639892123199639812904317452401330100270286829202044248023142297175836475,13577246913778662193316855503131926195783656678084410024049909492032519123921572793854185364430862212653436416183882725873679098270885122889273807364741613551⟩,
      ⟨9,6,10,1569037698488728073427745912101289283004795235227869764744,1567778856171470594063411769535149735020546731731328172032⟩]
  | 8 => [⟨4,5,5,39612910110229941102839852900,37514479317402863639967600⟩,
      ⟨14,8,39,722948262927917654179733132911812460404111337490039359161815991838056594441892628062148958111710300128180013412019203020209415550006213953678064014564845194301768504780263027781288243833146569799149029451714355624968322981,10540894753540109790195175511576523873468976617948614140980572111810460932951384970818350343859176043170696500591989602420000716942961070250320611542770287933519445220146306583157541553145719862071307324646912967750768263077⟩,
      ⟨17,8,31,463685273032659536660762028920209082378485726041007692780099010418451078747537628987111296538690595124762383872324785577422489671935405227927272967625680811629187374556672688127,1044723616042019261538222480008995476265580750317548683836794483468037292795130095460199999427205025528980505880266169939936312458917253520605922369846534941245033583548475375615⟩,
      ⟨15,8,40,17004649641914053341850439517550571217336182875973265830796786863448301038654274366186140805624436925481895915659033915888265570954474118813969744073996617454343627028732187737512921781998082659465243482021227037931154642496598691824391157193841311743,4335465377279118337435498602533442980463965822297895537365443632921284651772886965150487606110663509731383378477924756641142635470495902053955733664624987809839719147962236104452244256311211259466865922147333634846861759414473381929144959947774401445887⟩,
      ⟨16,9,44,1218255459523162679800824534649178237308483449240968161278909066190925770710301906886721839819184752126054462395543866538356743796563570538553408239348050338907725393947891789919629655327924045356213663734963426234272224535349288658131124976631485597912037972007655072333823,133495377662962655806231924279404982589862939559433943630870245693757133303198749269432621876984611387148287771786909287354251678456518289608469297240863545451685873777070525989376952480810213726511748709896177343160261650706351778837434328487934362077163208332985225589894938623⟩,
      ⟨12,6,10,788048768036404206880559647211820657147796,539830061331064287996190346026857238889372⟩,
      ⟨11,6,10,788093917653103770444756198742089305949076,540367872949126940053426449192486516658076⟩,
      ⟨10,6,10,788093961744867872646733076219744015054740,540368398156586930730067318915401345174428⟩,
      ⟨10,7,17,224448295990695748367072047849139179318266967969068658113056892319301631,179448775009887971726485890042187528773261235200840028270959271383923454⟩,
      ⟨10,8,22,286723282637992076887027821701652276108851957203004209903429467600133797354458684948173727398546682937343,1741636727574643661903512227804454097062505272890593480040687646465165140887230955692911975022935588994814⟩,
      ⟨8,4,2,15098646512,14830256140⟩,
      ⟨8,7,16,36561635635717033459214949385052433940529627863188525542038502333959552332722619154480,264468568605306373652715653442674713334907922798720611705070290815621624131829675786544⟩,
      ⟨10,7,14,7108025741602572110068822543965224827751488302233718363610293827866650984752,129421547494206956234925316920401034723660060527341703400337782221523927039⟩,
      ⟨8,7,12,77133025193934362776743987022274438100208512119568733105549440,36252522276950699219757882421102412743595589574329944327655309483⟩]
  | 9 => [⟨15,7,14,736333498847760021941787827747654950943397404841990918234933179791239135231,42846030654715379867438335827087926554808322230823404352319903152938971070⟩,
      ⟨11,7,15,7468589755793098694611508231676937987630343578067911033555573607557004190056319,909778445137552909168450888075772813091463179948245667123738470934488580412678748⟩,
      ⟨16,7,16,311823446684747759079479803449372253858871184954937474317764491994552114448879308566493,4378289256256403012900713240671255494525069635579520819493850881375828100668058505250⟩,
      ⟨12,9,43,873486865678795846220887386178387121804349037362763037675431751811446122934737209090856581594332461116313658557536628577936806687546509835384944114319248441513646090402858231944045459238888828875921127072105253996918912996485475971,84506263392803669499856631932276968998814742373049195939012050498064351258708459132430586335471897916761702871828578001720643991687558083993185284798713019645792323370989905599883977876635257422604113812380006530103634179523294007392⟩,
      ⟨12,7,19,1547844253287010678611744643746035267651849588582036007094307183546900029005650920116377611417202656992824815,2367072072022498580094564942754668304675263181072577806037430643936091467357364241964090877471738030799716352⟩,
      ⟨13,5,5,627655547193692371901473127904,672445227635557076300146901504⟩,
      ⟨6,7,16,93675800192988802097664606180416344265431052637944812647800402525154660143062931,6070168694087826912689855470391858259399807742769397847555320853205318440452255649⟩,
      ⟨14,8,29,3327861455321835490660975620530458626268916110616639636587037373591268307963624990296086302282558776154130011696563076570993784761315037665739145732,599784279358974645749642577056953804713442672002929170301791073994681088461054270138385598852303173438694470659931837939242267288787583516109079642⟩,
      ⟨8,7,15,18979207267013272864442952560250986921634826157292463273655994882911847791800476507274,43178851723549065158832645673737236385271618283712855699332925899724427511315326460193⟩,
      ⟨13,8,33,1223741963847893288764636843470679607096167320454648154951189651404369520802894225621434303706923828429306306161530901758487333838174935159595949339663452780526859405715448400867991279628,256831919425089140021152962725583654710928137503497165071989808833251878123034076193811019045335770091377379042783320312649083530717808074201423047906144036500980439469045363903211688296480⟩,
      ⟨15,5,5,26503771907270835753491968917472,3694501181024074703440467427328⟩,
      ⟨14,5,5,3700636755790539696848101212128,1010786493901978813367830380544⟩,
      ⟨13,5,5,4976630178424678321494215917536,6508236433365097916743196606464⟩,
      ⟨13,7,15,28981592403558962641209894629580512654406424497759924821591281055730206015487,341001483502192551614862428024407712138430901610877920561076687798873521314⟩]
  | 10 => [⟨14,8,28,99092381451785652720605932208633395427401093916616092219694105625865240248982144987005044782893547266332303094114192014859065080406295328063483,3100037662477019764863231580963517731444640328449172647598698531940877267002662720857650562283842223314015103980345802945609403545072955285498⟩,
      ⟨14,7,14,58004907561399946541918541413461631649230058311037179742239862006212382847216890,115410819788801475263886055443526304859941855991312129007706635697464823578127610⟩,
      ⟨14,8,38,2632716639811526305120996152154945507140567168465509821071760511598810366092957309218302943692872150603711716183386873418118151211952000847197700854727442449100086297670432622043683082281246220873815258987757567,7095877680952934006917336388498557463923516345150452837179152932193846617120057879058623585292176541213888497938141443829069260671030723816187411180526576916988819936331991478649321829273923371547721324857039395487230⟩,
      ⟨7,6,6,173969379884199246799680277366811426282050,190311033639227583005772815339286517956450⟩,
      ⟨7,6,6,84160536886917083406693639668399052870,84405980346871223352412460199348150246⟩,
      ⟨12,7,16,3809675527996940145304088658159851501005883753617516116393849716746907712227180539,566223316370476195589031187119553170826312515005881628489917449872507243857304906⟩,
      ⟨6,7,14,115038092428731780003844133955478110417714778242181081056215855473376767,223066598724004393660700739856222688565723873216679039051693643466836224⟩,
      ⟨7,7,14,214682055310520538567033169036945696886907367491650287727226714261684223,222743079363998580868242431559215194127399143573259840831472555352350818⟩,
      ⟨14,8,27,6679472199924784137429925004940397464544690679803203337960302043704587619431153005186668627115517486869338908271372079528671983456747519,291116310355390802958956273963065104576627962441573460127820696774399943736860231020601491410039534633980190277686088884477568192192839678⟩,
      ⟨14,8,42,4089339098676602762928282285918759556047070789951330962092693134676992662737643177159817816716925058389500062549413545046152690691792133977913620917812935507662755822005436424120044214174454509870022908035212401242416755288052783349631,1203119351592946200959162538904994476167127425754916633046038630967687709270808588529526570299167013364248738333943587444793940962948749643243396016337215157679834293688763158730948481833329150068610435876094124057639899207864196104802238334⟩,
      ⟨6,6,8,211092422285841984801934203595616023057554346862592,1996096364358147347039003034267243238639894⟩,
      ⟨13,6,8,301422242416855729338199701004061017159923861987806,295344000345677814176907475210363743247411991027934⟩,
      ⟨9,6,9,537891904447454155722020780539297598168963957454459334216,50557818284124093318422047174329428374155462706016063488⟩,
      ⟨12,8,26,107762711650347715895927376285640316743827385762561482462562100036717444677506535056925678540932575410342098190472723637988343,42687498037617843328422226415781370270928467360560662502719995312979599088197006430264444735857237591659478237225523741715447⟩]
  | 11 => [⟨13,8,36,1167984798094285852479341460135871754569785462916353806393348681407489350272834843135305498941452114006803772833290906683511698337255899696209108611427545323158636215251758471317251640090278394846,1167984798100654757064908863594749876078905656319065253633296144829013482218944841138054718895353693565051986988281064119676837030969014531916757531542694760541354166842034160272545121458498468830⟩,
      ⟨12,7,18,260294654447468698294396236684778016281304993914100018800337425575326149840155183355280990387233300472,5057133691043781121120501244254396732227326791859684878108014350206685009197203988727658124126717943800⟩,
      ⟨13,7,15,50924864275426863570682021419512280200929842251098158841426192633043359060240384449514,8265828469184580517178053290071725294763465287814713628616902147865628061826699385834⟩,
      ⟨5,6,9,399876031808731055502879547795780048900463193513624556280831,348494191515999756093705557680919867602818850578538270824960⟩,
      ⟨5,6,9,1532489694881640279945204221778934675793337938042988927,2987309346747921707773579050594151730656974686379794⟩,
      ⟨5,6,9,401576863139959220931636600645239258600089690468000410267136,400956100052166791829191161025922965138989832222148296601595⟩,
      ⟨5,7,11,1278660337369833457581798083889378620832324914653435994235222734848,138256948868830773834042067394895616235235800064005529086154096605⟩,
      ⟨5,6,10,430081178763605846109441406188498063593674546867121612872704,314720258617953846151762833125405697753192057149645505912255⟩,
      ⟨5,5,4,18486368832901328253419760,18138905961527891729583872⟩,
      ⟨5,5,4,18219499786386963580256496,18194107843168467562794752⟩,
      ⟨5,5,4,552727113511905524675671691248,74578638240397955390352920320⟩,
      ⟨7,7,13,2634041420131919882619046372412458365533521631273238439197843473982,82686604005390350802053531467943231200321391563957176079673077374⟩,
      ⟨13,8,29,15309862765130322912403669177943919747705013487162193684557079266475030754614635061540733706945909070258764696680413742234592342587152716003496951807,203011258046839505233927672215098616598284856884663806668413201860317915942053293315734106716971604028763415144329051204998570775592542344287613871⟩,
      ⟨14,8,38,1388840658572214801506329105713023023636831787346173945990475214645774413573223948778942323238579382332115168475760040921947450483800328166347828523098586292905783232242115955126290336062719384520553904506102873599,15799374929278283956536874924279394535832407766145888895049663094734359762299359882535550668268030711919211960052957508195156605123255484870433233631295450891162261086085139119167398493807197951278617619731690370891262⟩]
  | 12 => [⟨15,8,32,838802704185583919963557942616692521023735954224286966466729665451853567099130814297413837326186023871661082736497805306107807517457585583917929621133601800354104198482141740227622911,2208483149256967273209366132366294508481899020865383359855994948478169462962597547576430751194073370430241538478231303851582520303264031596002796117389209147392866833742177147281311⟩,
      ⟨17,8,42,32244539253878543977438128761907517479651975078843395378897974843604237990455110066778079356786782354851385046980014643825445728929631786337888472048607411344257065748587025440463544982457872806868107220755507216703948282524101449541829153757795550367421829386076159,32244539253885043755724117516350646969110870218599829845569871080875695054612575783372287263457477530079249028430442922518400809520029249270520748769161951765304177091735824900768916656653003130780871924793236324975679160192237887501460548825553561885693191195193082⟩,
      ⟨10,5,4,1189235062537188854477848903664,1244226831335546557239399542784⟩,
      ⟨10,4,2,3993700844945603,3384020854378240⟩,
      ⟨8,7,20,2707684602765318621636166515204175865676067476872654094180203844546262196396075504501742218062030482957942702782205502501684352,2707683287927384949686570591975535820185173948571428772005765335518847221454117147100069359546900444012039265081201475846144000⟩,
      ⟨8,7,20,2707684602765318621636166515204175865676067476872654094180203844546262196396075504501742218062030482957942702782205502501684352,2707683287927384949686570591975535820185173948571428772005765335518847221454117147100069359546900444012039265081201475846144000⟩,
      ⟨8,7,20,2260615682114525192930017900917790874699705285341065960378070078050220428719220315622942355008590120309025353531778,42594448710880283124579899617994155230294856529805282868737938876698497547692818187121766468206273914812788375552⟩,
      ⟨8,7,20,2260615682114525192930017900917790874699705285341065960378070078050220428719220315622942355008590120309025353531778,42594448710880283124579899617994155230294856529805282868737938876698497547692818187121766468206273914812788375552⟩,
      ⟨8,7,11,784587015947664393834010611569318664830485930118466321658431928392,1658307917831059279248939851838638150567038207020965028484471586183⟩,
      ⟨11,6,9,1531028216113963221976879248130274468654416862963302171,1530672135964760973798115759978018490354230607244164768⟩,
      ⟨8,7,11,784587015947664393834010611569318664830485930118466321658431928392,1658307917831059279248939851838638150567038207020965028484471586183⟩,
      ⟨12,6,9,1531028216113963221885219870004871999435095492643782427,1530672135964760973724270041912323214799441658718191264⟩,
      ⟨1,6,10,1130160962642895624121128460742037380475573335575074696584499070671781799,1725436585194275494289019098887383855315837791037599047928366449558527⟩,
      ⟨1,6,10,1130160962642895624121128460742037380475573335575074696584499070671781799,1725436585194275494289019098887383855315837791037599047928366449558527⟩]
  | 13 => [⟨13,7,14,82275133593064610201683518482887028173914876879887079486599136228,14809535842185908415974504062274082094330528832109005280159224830⟩,
      ⟨11,8,30,2327082067772619899980493312579489409778100451158118367639896363255124180342298989564087646535809924607726204391173464279818181075659625605365759,125042426772919027022543470613820747691302064455526150476631400673283752270072571824792157112868499012433187474273677314327801291482799798775⟩,
      ⟨11,8,28,717240058613734664793879910906777938981965721383590526048683319990308309021953590779392426056119229996401949633579092242835836061614079,6389641679268651327622807250763650481904670037768124800127574694930176829013175473725856961930181380475386812282415968798864689700603⟩,
      ⟨13,9,54,3841738706267436147981530279992228878667504912576016318724058956944315129263907270481788884878023786185710313264043873051423934033764816059209073037657529522029455087355785325985054628543270213656454412925235123338227815584336899882737479995496,884163505350359786264643497324842752486478339869070774146858965025266248087835178935783959394133017328525347081130695932318580039043030666176284260993832143378682825154108456542362956529004239699573007290701273933147162187677795457346723360663⟩,
      ⟨13,9,54,3841738706267436147981530279992228878667504912576016318724058956944315129263907270481788884878023786185710313264043873051423934033764816059209073037657529522029455087355785325985054628543270213656454412925235123338227815584336899882737479995496,884163505350359786264643497324842752486478339869070774146858965025266248087835178935783959394133017328525347081130695932318580039043030666176284260993832143378682825154108456542362956529004239699573007290701273933147162187677795457346723360663⟩,
      ⟨14,9,51,70012510703597412860918467157259543934227563305017116262061085498903261720288989162408159039051811842529273111884803933834699732582986794856887425937298632565940230168730111410531511391753254017339253889122520131877557626519211883590852957831168,27472479990818298592766430285114293607344415091533554976237716944301178484082775883910091390055983668974144489209944281229418148820789127556883605724209285349679013418422815485540170900898830110552763780170984183205507277355720963629985219217940⟩,
      ⟨12,9,50,6193545684592172869881459335940200183171844529426297567246330029831977122898796248320507330728529528255804793121726770949684061406914468075839516023189196584670026128248310296256913909741688114495183336750868722086339033268902939188825653520,52120889577293996616565435455121775039289651661548809911993544330932173010809245322288982919505320968496259073107573945206392798061469428647390663091139563784195372307295139150106382891858883029857847563014650782129664261342261581189503139⟩]
  | _ => []

def color (id : ℕ) : OrbitData :=
  (colorBlocks (id / 14)).getD (id % 14) ⟨0,0,0,0,0⟩

def verify (id : ℕ) : Bool :=
  let t := key id
  let R := rows t.k t.parts
  (t.mode == 0 || decide (t.root < R.length)) &&
    (color id).fits (rootPacket R t.root t.mode)

theorem verify9 : everyIndex verify 9 = true :=
  by decide +kernel
theorem verify18 : everyIndex verify 18 = true :=
  moreInkChecks (b := 9) verify9 (by decide +kernel)
theorem verify27 : everyIndex verify 27 = true :=
  moreInkChecks (b := 9) verify18 (by decide +kernel)
theorem verify36 : everyIndex verify 36 = true :=
  moreInkChecks (b := 9) verify27 (by decide +kernel)
theorem verify45 : everyIndex verify 45 = true :=
  moreInkChecks (b := 9) verify36 (by decide +kernel)
theorem verify54 : everyIndex verify 54 = true :=
  moreInkChecks (b := 9) verify45 (by decide +kernel)
theorem verify63 : everyIndex verify 63 = true :=
  moreInkChecks (b := 9) verify54 (by decide +kernel)
theorem verify72 : everyIndex verify 72 = true :=
  moreInkChecks (b := 9) verify63 (by decide +kernel)
theorem verify81 : everyIndex verify 81 = true :=
  moreInkChecks (b := 9) verify72 (by decide +kernel)
theorem verify90 : everyIndex verify 90 = true :=
  moreInkChecks (b := 9) verify81 (by decide +kernel)
theorem verify99 : everyIndex verify 99 = true :=
  moreInkChecks (b := 9) verify90 (by decide +kernel)
theorem verify108 : everyIndex verify 108 = true :=
  moreInkChecks (b := 9) verify99 (by decide +kernel)
theorem verify117 : everyIndex verify 117 = true :=
  moreInkChecks (b := 9) verify108 (by decide +kernel)
theorem verify126 : everyIndex verify 126 = true :=
  moreInkChecks (b := 9) verify117 (by decide +kernel)
theorem verify135 : everyIndex verify 135 = true :=
  moreInkChecks (b := 9) verify126 (by decide +kernel)
theorem verify144 : everyIndex verify 144 = true :=
  moreInkChecks (b := 9) verify135 (by decide +kernel)
theorem verify153 : everyIndex verify 153 = true :=
  moreInkChecks (b := 9) verify144 (by decide +kernel)
theorem verify162 : everyIndex verify 162 = true :=
  moreInkChecks (b := 9) verify153 (by decide +kernel)
theorem verify171 : everyIndex verify 171 = true :=
  moreInkChecks (b := 9) verify162 (by decide +kernel)
theorem verify180 : everyIndex verify 180 = true :=
  moreInkChecks (b := 9) verify171 (by decide +kernel)
theorem verify189 : everyIndex verify 189 = true :=
  moreInkChecks (b := 9) verify180 (by decide +kernel)

end Chroma.Divide.DPacket
end
