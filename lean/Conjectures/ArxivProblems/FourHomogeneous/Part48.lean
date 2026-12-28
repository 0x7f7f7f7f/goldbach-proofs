import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part04
import Conjectures.ArxivProblems.FourHomogeneous.Part21
import Conjectures.ArxivProblems.FourHomogeneous.Part33
import Conjectures.ArxivProblems.FourHomogeneous.Part43

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- OctReject -/
section
namespace Chroma.Oct
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {v : ℕ → V}
  {R S : Table} {w : List ℕ} {k : ℕ}

namespace Reject

theorem clean_sound {n m : ℕ} (h : clean n m w = true) :
    w.Nodup ∧ ∀ x ∈ w, x < n ∧ m.testBit x = false := by
  induction w generalizing m with
  | nil => simp
  | cons x xs ih =>
    simp only [clean, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨hn,hs⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨?_,hn⟩,?_⟩
    · intro hx
      have := (hs x hx).2
      simp [Nat.testBit_or,Nat.one_shiftLeft] at this
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact h.1
    have e := (hs y hy).2
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at e
    exact ⟨(hs y hy).1,e.1⟩

theorem fitsRows_sound {xs : List ℕ} (h : fitsRows R w S xs = true) :
    S.length = xs.length ∧
    ∀ i < S.length, ∀ j ∈ typed S i, w.getD j 0 ∈ typed R (xs.getD i 0) := by
  induction S generalizing xs with
  | nil =>
    cases xs
    · simp
    · contradiction
  | cons row rest ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [fitsRows,Bool.and_eq_true,List.all_eq_true] at h
      obtain ⟨he,ht⟩ := ih h.2
      refine ⟨congrArg Nat.succ he,?_⟩
      intro i hi j hj
      cases i with
      | zero =>
        exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (h.1 j (List.mem_toFinset.mp hj)))
      | succ i => exact ht i (Nat.lt_of_succ_lt_succ hi) j hj

theorem fits_sound (C : G.Copy R v) (h : fits R S w = true) :
    G.Copy S (fun i => v (w.getD i 0)) := by
  rw [fits,Bool.and_eq_true] at h
  obtain ⟨hn,hw⟩ := clean_sound h.1
  obtain ⟨he,ht⟩ := fitsRows_sound h.2
  have lt {i : ℕ} (hi : i < S.length) : w.getD i 0 < R.length := by
    rw [he] at hi
    rw [List.getD_eq_getElem _ _ hi]
    exact (hw _ (List.getElem_mem hi)).1
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact C.verts (mem_image_of_mem v (mem_range.mpr (lt (mem_range.mp hi))))
  · intro i hi j hj eq
    replace hi := mem_range.mp hi
    replace hj := mem_range.mp hj
    have e := C.inj (mem_range.mpr (lt hi)) (mem_range.mpr (lt hj)) eq
    rw [he] at hi hj
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at e
    exact hn.getElem_inj_iff.mp e
  intro i hi x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact C.nb _ (lt hi) (mem_image_of_mem v (ht i hi j hj))

theorem circle {n : ℕ} (C : G.Copy S v) (len : S.length = n) (sz : 3 ≤ n)
    (edges : ∀ i < n, OS.roll n i ∈ typed S i) : G.HasCircuit n := by
  subst n
  exact ⟨v,sz,C.inj,fun i hi => C.nb i hi (mem_image_of_mem v (edges i hi))⟩

theorem excess (C : G.Copy [[1,2,3,4],[],[],[],[]] v) : False := by
  let S : Table := [[1,2,3,4],[],[],[],[]]
  have hs : typed S 0 ⊆ range S.length := by decide
  have hn : (typed S 0).card = 4 := by decide
  have le := (card_le_card (C.nb 0 (by decide))).trans (G.bound _)
  rw [card_image_of_injOn (C.inj.mono hs), hn] at le
  exact Nat.not_succ_le_self _ le

theorem mark_spec {i : ℕ} : (mark w).testBit i = true ↔ i ∈ w := by
  induction w with
  | nil => simp [mark]
  | cons x xs ih =>
    rw [mark,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem inside_card (R : Table) (w : List ℕ) (i : ℕ) :
    inside R (mark w) i = (typed R i ∩ w.toFinset).card := by
  rw [inside,← List.toFinset_card_of_nodup (List.nodup_dedup _),List.toFinset_dedup]
  congr 1
  ext j
  simp only [List.mem_toFinset,List.mem_filter,mark_spec,mem_inter,typed]
  rfl

/-- Inner neighbours count at least once in the true induced region,
even when the input table omits edges or repeats entries. -/
theorem cross_le (C : G.Copy R v) (hn : w.Nodup) (hs : w.toFinset ⊆ range R.length) :
    G.cross (w.toFinset.image v) ≤ 3 * w.length - (w.map (inside R (mark w))).sum := by
  have inj := C.inj.mono (show (↑w.toFinset : Set ℕ) ⊆ ↑(range R.length) from hs)
  apply Nat.le_sub_of_add_le
  rw [Frame.cross,sum_image inj,← List.sum_toFinset _ hn,← sum_add_distrib]
  calc
    _ ≤ ∑ _i ∈ w.toFinset, 3 := by
      refine sum_le_sum fun i hi => ?_
      have sub : (typed R i ∩ w.toFinset).image v ⊆ G.nb (v i) ∩ w.toFinset.image v := by
        intro x hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        obtain ⟨hj,hj'⟩ := mem_inter.mp hj
        exact mem_inter.mpr ⟨C.nb i (mem_range.mp (hs hi)) (mem_image_of_mem _ hj),
          mem_image_of_mem _ hj'⟩
      have le := card_le_card sub
      have hsub : (↑(typed R i ∩ w.toFinset) : Set ℕ) ⊆ ↑w.toFinset := inter_subset_right
      rw [card_image_of_injOn (inj.mono hsub)] at le
      rw [inside_card]
      exact (Nat.add_le_add_left le _).trans
        ((card_sdiff_add_card_inter _ _).le.trans (G.bound _))
    _ = _ := by rw [sum_const,smul_eq_mul,List.toFinset_card_of_nodup hn,mul_comm]

theorem small_false (H : G.LongStage) {U : Finset V} {b : ℕ}
    (hu : U ⊆ G.verts) (h : small U.card b = true) (hc : G.cross U ≤ b) : False := by
  simp only [small,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have hm := H.many
  rcases h with ((⟨⟨h0,h1⟩,h2⟩|⟨⟨h0,h1⟩,h2⟩)|⟨⟨h0,h1⟩,h2⟩)
  · have hlt : U ⊂ G.verts := ⟨hu,fun e => by have := card_le_card e; omega⟩
    have := H.linked U hlt (card_pos.mp h0)
    omega
  · have := card_sdiff_add_card_eq_card hu
    have := H.three U hu h0 (by omega)
    omega
  have := H.tight U hu h0 h1
  omega

theorem shore_false (H : G.LongStage) (C : G.Copy R v) (h : shore R w = true) : False := by
  rw [shore,Bool.and_eq_true] at h
  obtain ⟨hn,hw⟩ := clean_sound h.1
  have hs : w.toFinset ⊆ range R.length := fun _ hi =>
    mem_range.mpr (hw _ (List.mem_toFinset.mp hi)).1
  refine small_false H ((image_mono v hs).trans C.verts) ?_ (cross_le C hn hs)
  have inj := C.inj.mono (show (↑w.toFinset : Set ℕ) ⊆ ↑(range R.length) from hs)
  rw [card_image_of_injOn inj,List.toFinset_card_of_nodup hn]
  exact h.2

end Reject

theorem reject_sound (H : G.LongStage) (pr : Prior G k) (ok : reject R k w = true) :
    ∀ v, ¬ G.Copy R v := by
  intro v C
  unfold reject at ok
  split at ok
  · exact H.four_free (Reject.circle (Reject.fits_sound C ok) rfl (by decide) (by decide))
  · exact H.six_free (Reject.circle (Reject.fits_sound C ok) rfl (by decide) (by decide))
  · exact Reject.shore_false H C ok
  · rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact pr _ ok.1 _ (Reject.fits_sound C ok.2)
  · exact Reject.shore_false H C ok
  · exact Reject.excess (Reject.fits_sound C ok)
  contradiction

end Chroma.Oct
end

/- OctPocket -/
section
namespace Chroma.Oct.Pocket
open Ten

abbrev Event := ℕ × ℕ × ℕ

/-- Ear endpoints in increasing order. The sole zero-length event
at a depth-two port denotes the attached triangle. -/
def events (P : Core) : List Event :=
  let port := (List.range P.rows.length).filter (fun i => P.depth i < 3)
  (port.flatMap fun i =>
    (port.filter (fun j => i < j)).flatMap fun j =>
    ((List.range (P.depth i + P.depth j + 2)).filter fun t =>
       0 < t && !(t == 1 && (P.rows.getD i []).contains j)).map (fun t => (i,j,t))) ++
  (port.filter (fun i => P.depth i == 2)).map (fun i => (i,i,0))

def splice (R : Table) (i j x y : ℕ) : Table :=
  (R.set j (R.getD j [] ++ [y])).set i (R.getD i [] ++ [x])

theorem splice_eq (R : Table) (i j x y : ℕ) :
    splice R i j x y =
      R.mapIdx (fun a r => if a = i then r ++ [x] else if a = j then r ++ [y] else r) := by
  apply List.ext_getElem (by simp [splice])
  intro a ha hb
  have hR : a < R.length := by simpa using hb
  simp only [splice,List.getElem_set,List.getElem_mapIdx]
  by_cases u : i = a
  · subst i
    simp [List.getElem?_eq_getElem hR]
  by_cases v : j = a
  · subst j
    simp [u,Ne.symm u,List.getElem?_eq_getElem hR]
  simp [u,v,Ne.symm u,Ne.symm v]

def earTable (R : Table) (i j t : ℕ) : Table :=
  if t = 0 then R else
    let e := earIndex R.length i j t
    splice R i j (e 1) (e (t-1)) ++
    (List.range (t-1)).map (fun k => [e k, e (k+2)])

theorem earTable_eq (R : Table) (i j t : ℕ) :
    earTable R i j t = addEar R i j t := by
  simp only [earTable,splice_eq,addEar]

def graph (P : Core) (e : Event) : Table :=
  if e.2.2 = 0 then addTri P.rows e.1 else earTable P.rows e.1 e.2.1 e.2.2

def digits (n z : ℕ) : List ℕ :=
  (List.range n).map fun i => (z >>> (5*i)) &&& 31

def path (R : Table) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | m+1, i, z => i :: path R m ((R.getD i []).getD (z &&& 3) 0) (z >>> 2)

def circle (R : Table) (e : Event) (n z : ℕ) : List ℕ :=
  path R (n-e.2.2) e.1 z ++ e.2.1 ::
    ((List.range (e.2.2-1)).reverse.map (fun a => R.length+a))

/-- Tags 0 and 1 use two-bit neighbour choices on the old core,
then return by the new path. Other vertices use five bits. -/
def decode (R : Table) (e : Event) (z : ℕ) : List ℕ :=
  match z &&& 7 with
  | 0 => 0 :: circle R e 4 (z >>> 3)
  | 1 => 1 :: circle R e 6 (z >>> 3)
  | 2 => 2 :: digits 6 (z >>> 3)
  | 3 =>
    let j := (z >>> 3) &&& 127
    3 :: j :: digits (sheet j).core.rows.length (z >>> 10)
  | _ => [6,z >>> 3]

def keep (R : Table) (k x : ℕ) : Bool :=
  decide (x < keepN) && (keepK x == k) && (R.map keepRow == keepR x)

def check (k : ℕ) (e : Event) (z : ℕ) : Bool :=
  let R := graph (sheet k).core e
  (k == 83 && e.2.2 == 0) || reject R k (decode (sheet k).core.rows e z) || (z &&& 7 == 6 && keep R k (z >>> 3))

def walk (k : ℕ) : List Event → List ℕ → Bool
  | [], [] => true
  | e :: E, z :: Z => check k e z && walk k E Z
  | _, _ => false

def valid (k : ℕ) (Z : List ℕ) : Bool :=
  walk k (events (sheet k).core) Z

end Chroma.Oct.Pocket

namespace Chroma.Oct
open Ten
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core} {k : ℕ}

theorem NoExtra.peace (out : NoExtra G P) {v : ℕ → V} (h : P.Sound) (c : G.Copy P.rows v) :
    Peace G P v := by
  intro i j t w e
  by_contra! short
  rcases lt_or_gt_of_ne e.ne with lt | gt
  · obtain ⟨u,cu⟩ := Growth.copyEar h c e
    exact out i j t e.left e.right lt e.pos short e.fresh u cu
  have r := Growth.reverse h e
  obtain ⟨u,cu⟩ := Growth.copyEar h c r
  exact out j i t r.left r.right gt r.pos (by omega) r.fresh u cu

namespace Pocket

theorem ear {i j t : ℕ} (hi : P.Port i) (hj : P.Port j) (lt : i < j) (pos : 0 < t)
    (short : t < P.depth i + P.depth j + 2) (fresh : t = 1 → j ∉ typed P.rows i) :
    (i,j,t) ∈ events P := by
  simp only [events,List.mem_append,List.mem_flatMap,List.mem_filter,List.mem_map,
    List.mem_range,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true']
  refine .inl ⟨i,hi,j,⟨hj,lt⟩,t,⟨short,pos,?_⟩,rfl⟩
  by_cases h : t = 1
  · have hn : j ∉ P.rows[i]?.getD [] := fun m => fresh h (List.mem_toFinset.mpr m)
    simp [h,hn]
  simp [h]

theorem tri {i : ℕ} (hi : i < P.rows.length) (d : P.depth i = 2) :
    (i,i,0) ∈ events P := by
  simp only [events,List.mem_append,List.mem_filter,List.mem_map,List.mem_range,
    decide_eq_true_eq,beq_iff_eq]
  exact .inr ⟨i,⟨⟨hi,by omega⟩,d⟩,rfl⟩

theorem at_event {E : List Event} {Z : List ℕ} {e : Event}
    (ok : walk k E Z = true) (he : e ∈ E) : ∃ z, check k e z = true := by
  induction E generalizing Z with
  | nil => contradiction
  | cons f F ih =>
    cases Z with
    | nil => contradiction
    | cons z Z =>
      rw [walk,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp he with rfl|he
      · exact ⟨z,ok.1⟩
      exact ih ok.2 he

theorem exclude (H : G.LongStage) (pr : Prior G k) (left : KeptOut G k) {Z : List ℕ}
    (ok : valid k Z = true) {e : Event} (he : e ∈ events (sheet k).core)
    (other : k = 83 → e.2.2 ≠ 0) : ∀ u, ¬ G.Copy (graph (sheet k).core e) u := by
  obtain ⟨z,hz⟩ := at_event ok he
  simp only [check,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hz
  rcases hz with ((⟨r,t⟩|h)|⟨_,h⟩)
  · exact (other r t).elim
  · exact reject_sound H pr h
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  intro u c
  apply left _ h.1.1 h.1.2 u
  rw [← h.2]
  exact sortedCopy c

theorem result (H : G.LongStage) (pr : Prior G k) (left : KeptOut G k)
    {Z : List ℕ} (ok : valid k Z = true) :
    NoExtra G (sheet k).core ∧ (k ≠ 83 → NoTri G (sheet k).core) := by
  constructor
  · intro i j t hi hj lt pos short fresh
    have hn := exclude H pr left ok (ear hi hj lt pos short fresh) (fun _ => pos.ne')
    simpa only [graph,earTable_eq,ite_eq_right pos.ne'] using hn
  intro h i hi d
  exact exclude H pr left ok (tri hi d) (fun e => (h e).elim)

def batch : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | a, Z :: Zs => valid a Z && batch (a+1) Zs

def Full (a b : ℕ) : Prop :=
  ∀ k, a ≤ k → k < b → ∃ Z, valid k Z = true

theorem batch_full {a b : ℕ} (Zs : List (List ℕ))
    (pass : (a+Zs.length == b && batch a Zs) = true) : Full a b := by
  simp only [Bool.and_eq_true,beq_iff_eq] at pass
  induction Zs generalizing a with
  | nil =>
    intro i h h'
    simp only [List.length_nil] at pass
    omega
  | cons z zs ih =>
    rw [List.length_cons,batch,Bool.and_eq_true] at pass
    intro i h h'
    rcases h.eq_or_lt with rfl|lt
    · exact ⟨z,pass.2.1⟩
    exact ih (a := a+1) ⟨by omega,pass.2.2⟩ i lt h'

theorem Full.chain {a b c : ℕ} (u : Full a b) (v : Full b c) : Full a c := by
  intro i hi hj
  rcases lt_or_ge i b with h | h
  · exact u i hi h
  exact v i h hj

end Pocket
end Chroma.Oct

namespace Chroma.Oct.Pocket

private theorem part0 : Full 0 6 := batch_full
  [[0,8,0,1217,257,649,0,161,257,33,0,8,2484903954],
   [1057,1025,1025,289,769,769,6,3818922002,1025,1025,161,32,32,265,8,3037741066,0,553,553,265,8,5751618742354947,8,14,9,161,265,12540002459353091,0,64,22],
   [1025,32,513,32,673,289,1153,8,521,513,521,32,30,1153,8,513,72,64,8,769,38,769,801,46,4146864146,161,769,18599272431120252764454923,769,18637013352602388238697483,54],
   [1025,513,2467053826,0,1025,193,1153,8,64,513,1025,9,2744139786,0,1153,8,1033,1057,257,1025,289,3584040978,1281,1025,8,13842745995019091353567251,1153,161,17430631919176687577759755,11414102552641539,1153,161,17430593908795865890292747,10253019346437123,1025,62],
   [545,641,3005243402,32,257,1281,32,801,513,257,1281,32,1025,16190345565044739,769,553,265,8,3870302234],
   [8,137,1057,257,1057,257,32,129,1153,289,41,32,521,1153,521,129,521,513,1153,193,513,1153,8,3870302226]]
  (by decide +kernel)

private theorem part6 : Full 6 12 := batch_full
  [[1057,1025,1057,257,3265273874,1025,289,1313,1025,777,0,8,1025,73,1097,1025,41,193,3574611978,0,64,161,8,1025,17908735416974499151899,73,14785205270577155,8,257,70,382856922271587895410731,78],
   [1057,32,129,1153,1057,257,2987933706,1281,14514498265277454647323,513,129,1153,777,0,8,64,265,3567263762,1057,257,16691211990099374964763,801,9,1281,14330028748664552357915,17429453667210993452777523,1033,33,0,1057,257,161,8,349876195219256850284579,0,349725378683416180981803],
   [0,769,513,72,289,32,769,10003113220448357253179,1025,513,1025,41,801,1153,8,513,3306438666,0,64,1153,8,1025,289,1313,4146864146,4130669618,1153,161,18313333180242115757115,649,15915256450659874047035],
   [545,641,32,257,72,1281,3818938378,8,32,513,257,801,1281,1185,86,1025,17281061099798531,32,769,72,289,1033,14701229082621864086587,4138475546,801,9,19423595565491509300283,6350553185127062667323,4147201066,0,94],
   [641,513,129,32,32,161,1025,8,1153,32,129,769,769,14892957275652099,3583787018,1153,769,14929206767124483,769,14928107289051139,13842709068879812275273795,1025,289,9,3592429586,0,769,11109993190141586341947,769,769,12290584810858997645371,17393962096675296623231051,769,12290547657262656192571,1161,0],
   [0,161,32,129,33,2744140034,1185,1153,32,129,33,13258962420113688560667,1057,257,9,2752790538,1153,289,1057,257,9,13441053081750501066811,1025,289,9,2761433106,0,1033,0,1161,0,1161,9717224537840361146451]]
  (by decide +kernel)

private theorem part12 : Full 12 18 := batch_full
  [[32,0,32,137,673,257,1161,769,72,0,1025,8,64,545,129,2753069066,1153,1025,161,9,161,1025,0],
   [8,0,8,777,777,193,769,0,161,769,1193,8,769,769,8,769,41,73,1065,8,72,0,64,161],
   [0,1025,513,1025,443621297738615899,769,40,161,1033,1281,1153,257,641,673,475665266279320683,64,1153,0,641,3843883810,8,257,32,649,289,641,137,1161,161,102,110],
   [0,513,257,513,1025,372687576347347035,1025,32,8,129,769,1153,257,1033,1281,161,521,0,1033,257,65,1033,257,1281,122736531215648867,17428238487948433118232691,257,8,1281,265,1033,0,64,360746851084866659,65,3585131050],
   [0,161,32,8,8,769,801,129,801,129,32,324795885214144611,769,328779652065858651,641,8,32,201,33,513,769,32,513,8,8,769,3264857178,0,360543166489866339,129,41,545,8],
   [9,1,0,9,513,32,769,769,0,201,1,32,8,641,161,769,161,769,8,769,129,641,161,641,8,769,8,32,32,769,3534815778,777,769]]
  (by decide +kernel)

private theorem part18 : Full 18 24 := batch_full
  [[8,0,0,193,257,777,193,193,1217,327930615706026091,0,161,1185,257,9,777,8,7352554625110923970683,8,201,72,265,73,3013115914,769,9,8,1033,265,0,193,1,769,0,64,257,65,0,8,257,0,257],
   [521,32,641,0,1033,257,513,32,0,1033,257,2460008730,33,1025,8,33,1025,8,5924375181460483],
   [521,0,9,32,641,769,289,769,445026541242516571,0,9,513,32,769,410123678491215963,769,289,769,129,801,161,1153,8,519225681339581547,1185,8,519226781958539371,11583561294480387,3584344346,8,441810544896281699,8,405781783311880291,3593003554,9020609385565187,0,16588165118348528787],
   [521,129,32,0,9,641,1033,801,201,513,14922778208699395,0,9,1,32,8,1033,257,72,289,73,33,1,72,1025,3265315098,8,801,161,5925474693055491,1185,447378093822280811,9,1025,3593003554,10146508419795971,0],
   [1,513,32,801,201,0,9,1033,32,3005497354,801,8,1057,257,1281,801,801,8,1057,257,1281,3274507306,8,33,1,1025,72,449737743557263467,73,14755491611904003,8,8249673796452355],
   [1,201,0,32,769,1025,769,270338878243178809499,545,129,3005505546,8,3273941002,8,32,257,1281,289,118,801,7079861001977859,513,1281,8,3274507306,521,443818358424605795,201,513,11342610505862147,8,4147388442]]
  (by decide +kernel)

private theorem part24 : Full 24 30 := batch_full
  [[8,641,545,40,137,32,1281,289,8,73,32,129,12925895475167235,801,20415266768803719022763,0,769,19640725866288131,1025,769,347659034071823026331,3568870450,8,513,1281,8,72,519640741550492771,4374176818,8,20124795047554059411,4701560858],
   [0,9,521,129,641,129,13904494077247491,32,8,1033,257,443792856042242139,769,289,73,32,32,161,769,11552707489988611,1153,8,0,513,1033,257,769,338211575855030731931,513,12673109771517955,1033,257,14549010542330591052963,769,338211540671732384923,14512012345526195324075,1025,8,3038806034,5676924865415171,0],
   [161,0,32,32,1161,289,32,0,1161,32,137,545,545,1153,8,1153,545,129,5924379475378179],
   [521,129,32,521,129,1033,1033,257,1281,513,8,769,0,16619593249537000595,64,257,193,257,73,1281,8,513,9,1025,1025,435899639305113699,3265315106,257,1185,257,9,1281,161,1033,0,649,332497827826904163],
   [32,521,0,9,521,129,1033,1153,513,33,1,513,265,1025,8,0,265,72,0,8,64,32,6210111873237931525339,33,4764391486816259,673,289,161,257,161,1161],
   [0,32,201,769,8,801,801,521,129,32,641,641,769,513,15245224608859784339,32,41,32,8,769,8,3274514714,777,8,769,769,769]]
  (by decide +kernel)

private theorem part30 : Full 30 36 := batch_full
  [[0,32,137,32,137,649,161,769,1161,289,545,129,545,129,641,8,2442428426,1153,332248607250973795,777,0,11008496758230335097051,3565856064995331,0,8,193,64,265,65,32,41,33,161,8,3753022623405113547,0,777,0,64,265,65,302323656817363943635],
   [32,129,801,1057,1057,257,769,8,1281,801,8,1057,257,1057,257,73,769,41,16546688131654519027,1281,8,201,193,303297088318406763,10247523902030851,0,11373390556465155,2760655106,0,4729071822209027,64,32,473236713421963363,33,5890121776037891,437207916402999395,265],
   [32,801,169,769,137,1057,1057,257,1281,2745442322,8,769,126,1057,1057,257,1281,32,129,33,1153,289,72,377679153086922859,73,3819479842,8,4130112298,8,134,9,801,265,3591913730,0,64,8214492645588995],
   [8,169,1057,32,1281,1057,257,1153,289,2745475874,8,72,336053017246697571,32,129,1153,289,11763665425954672883,3819217698,8,17636454960853944467,513,521,3575136514,0,1153,8,1281,1057,257,4146864146,4138763050,801,14383840081374937331,1153,161,17878633392214442227],
   [32,801,1057,1065,1057,257,1281,265,3291234338,1057,8,1057,257,1281,20006694203616822515,8,1057,1281,20042686681317507315,1057,257,193,1097,0,64,73,64,41,1065,0,9560632284844064971,0],
   [32,8,193,289,73,801,193,154462974568857691,64,265,8,0,9,1,2181832722,769,8,1057,0,33,1,7010523887568899,0,1025,8,129,1,41,10670511962232783091,4617990882656259,1,8,293054141070114915,9,2199666946,0,4795569650071208139]]
  (by decide +kernel)

private theorem part36 : Full 36 42 := batch_full
  [[769,0,129,1033,1281,1153,257,521,129,33,257,1281,129,1153,257,9,1033,257,521,0,1033,257,65,521,1033,0,257],
   [521,1033,641,32,1033,257,1281,32,32,513,161,257,1281,641,513,1033,0,64,8,1025,33,1057,1025,3761724720411,3820028194,142],
   [521,641,0,9,1033,32,72,289,32,0,289,32,513,673,8,9,1,1025,72,769,8,161,769,129,1153,10355538593051,17429381033156198055051563,521,769,161,3593257242],
   [8,521,641,777,40,70483107550491,297,769,641,769,8,1185,265,32,769,1185,801,161,769,72,32,8,8,83818981004571,265,4693534026],
   [1033,801,32,641,8,769,769,105596584368411,521,513,641,201,32,32,161,513,32,8,769,769,105633091590427,769,8,545,545,115598489458971,105627621202203,14725446809146290801971,105627622218011,14725446808046812728627,20401125336106364334821671227,0],
   [32,1033,641,8,801,1281,1153,257,1025,769,201,32,513,1025,35337356381467,641,8,2746295090,41,1153,0,3014730546,8,0,553318370516142371,1025,257,150,41,35337252670747,9,257]]
  (by decide +kernel)

private theorem part42 : Full 42 48 := batch_full
  [[513,201,1025,801,32,0,1025,257,32,257,32,8,801,8,1281,1,1025,257,158,641,777,9,1025,0,769,1,1025,33,33,1025,49975574924571,257],
   [32,161,0,769,801,641,769,201,9,1,513,1214914890011,32,8,769,201,801,201,430407775490331,32,641,769,801,8,801,32,769,8,3551601186,3820036642,8,769,8],
   [1033,257,641,801,32,1281,1153,257,649,161,32,129,521,406210932247835,72,137,1161,8,9908836794222767090995,32,553,8,1033,265,8,395290977897755,769,395293125381403,513,1025,35442655533339,257],
   [0,9,129,32,32,161,769,1153,257,32,257,33,1153,129,641,129,1283532753179,32,8,289,0,513,137,513,137,4616427374875,521,0,1033,257,65,0,513,1025,1282424441115,513,1212632238363,1025,1282425456923,14579999779510954295603,257],
   [0,8,32,32,673,129,8,289,1153,553,129,553,129,32,265,33,1153,166,9,8,289,521,513,8,64,174,193,513,161,70579377317147,1185,1057,182,9,106897621821723,147337019528475,0],
   [32,641,641,1281,1153,257,649,649,513,1025,8,32,8,1033,265,0,1025,257,257]]
  (by decide +kernel)

theorem closed0 : Full 0 48 := part0.chain part6 |>.chain part12 |>.chain part18 |>.chain part24 |>.chain part30 |>.chain part36 |>.chain part42

end Chroma.Oct.Pocket
end

/- OctSmall84 -/
section
namespace Chroma.Oct.Pocket

private theorem part48 : Full 48 54 := batch_full
  [[32,8,8,129,0,289,32,257,33,137,129,1153,388829962221549929038203,9,513,41,1025,0,513,8,190,0,513,257,72,64,8,129,32,673,289,513,137,1161,14477353805902500659571,198,161],
   [8,1033,1281,1033,257,32,555185242309134627,777,641,1281,1185,257,641,11995106181414514632067,673,64,1033,0,641,8,72,144070563835163,649,289,32,641,161,206,1185,137,3512180173838555499],
   [0,513,8,1025,1025,265,1033,257,1289,769,129,1153,1185,257,161,1281,257,8,257,9,1025,13444588298669756875123,17428346862534681789759883,1281,265,1033,0,1025,214,64,1025,13475684528196909400451,9,140774176368923,649,0],
   [0,8,0,161,1,32,257,32,201,33,641,8,12258120786795643928979,72,289,641,0,521,521,129,769,8,1153,129,8,129,9,769,161,14549012758941870883187,1153,265,521,0,769,193,64,769,8,14580108988469023408515,70509717201179,109953589552411],
   [1033,513,8,1281,1033,257,521,0,64,513,8,41,1025,0,72,129,1153,0,477740106824811811,1025,257,15501603335747667355,513,33,73,1057,8,257,521,129,1153,521,129,16621876141793247643,1153,161,70479520378139],
   [0,161,769,769,521,32,129,1153,73,8,41,8,769,287401260941595,32,129,33,1153,289,0,32,521,324716072011035,801,553,521,289,32,545,287401396175131,513,4147388434]]
  (by decide +kernel)

private theorem part54 : Full 54 60 := batch_full
  [[521,161,521,72,1289,1033,8,1153,265,1033,8,8,551033625017058595,32,129,521,265,17880775045411767707,1033,289,333717218331931,1153,553,521,129,1033,0,1281,129,1033,257,521,287435724523803,4147143202,1033,257,19003298551760454043],
   [1057,257,8,624080746268628259,1057,257,1033,8,32,129,1153,289,371171580184859,32,32,641,521,1161,257,513,1033,1281,1033,257,1033,513,1153,226001685643547,553,1033,0,4701569050],
   [161,32,8,32,193,33,64,801,0,129,0,769,129,41,10676001757149008283,1153,257,0,41,1,513,8,333479919444037923,9,1025,265,8,1,9,257,0,0,8,1,9,1,2353455270761469291],
   [641,577,129,0,65,0,0,40,2736071458,1654456578,8,41,41,0,2736587010,0,8,9,9,0,1,0,0,1,641,9,641,169],
   [2710110218,577,0,65,0,40,513,201,257,1,258732119556379,0,1,40,8,2736587010,8,0,0,0,8,9,161],
   [2978545674,641,0,0,40,641,297,201,8,257,1,0,1,1193,8,72,169,73,193,41,72,64,8,0,72,1033,8,1185,649,161,161]]
  (by decide +kernel)

private theorem part60 : Full 60 66 := batch_full
  [[1099497482,641,253073500143899,0,2441674762,8,641,577,129,115871982194971,1,809,0,40,809,193,41,41,0,201,1,769,8,769,201,41,641,169,649,32,137,673,8,553,8,507197325028803,32,8],
   [2441674762,1099497482,8,641,577,129,0,65,0,0,333519436296257995,0,253062762725659,8,513,253200201679131,41,257,1,257598248190235,0,1,1,333519436296258003,253028402987291,8,11862734482364727771,1,256326937870619,41,1,1,73814725625115,333340182720808395,1654456578,8,41,41,2468151554,0,8,9,9,0,0,1],
   [161,32,40,32,193,801,470971190347203,577,1,577,0,72,257,8,64,521,64,201,32,8,1153,265,513,1057,8,73810401733915],
   [193,161,32,40,161,289,32,769,8,585,129,0,8,1153,169,14584790552712910504435,585,129,577,1,1193,8,577,8,72,0,64,161,289,32,161],
   [193,161,32,297,0,40,182759492789531,182759493805339,11441758563313131,769,8,585,129,0,73,1,0,8,1193,180425547162907,1193,180425548178715,11439424618735083,577,1,65,1,72,72,201,180431583844635,8,64,64,193,641,0,1289,265,777,265,182772781360411,1193,1193,180431990629659,0],
   [769,585,129,0,73,0,8,73,0,64,577,8,1,65,1,0,65,1,1025,187227295815963,0,8,1,9,64,9,65,1033,0,641,0,258806242116035,0,265,1,8,257,0,9,1,161,257,37490948154651]]
  (by decide +kernel)

private theorem part66 : Full 66 72 := batch_full
  [[161,32,40,72,32,801,577,1,72,577,1281,8,64,833,64,1153,32,801,649,64,1057],
   [161,32,40,72,161,201,32,72,289,577,1,72,769,8,577,1193,257,8,64,144311142683931,0,180431583844635,193,7423318026968367611,1153,161,169,32,1153,289,318965926013211,649,73810466743579,0,362199128387011,161,1185,17430672379375964458615315,9,246327427936539],
   [161,32,40,72,713,32,284843823038915,289,577,1,72,1281,577,1281,18998508838532294155,8,64,64,180431583910171,833,16408284912091967995,1153,1289,32,1289,289,64,649,64,201,641,1057,8,18260725936404971],
   [161,32,297,0,40,72,72,506086842959299,713,577,1,65,1,72,201,257,1281,180431583910171,8,64,193,321,64,641,0,1153,265,1153,470293156149633673626139,597715065794397968317579811,362165842390467,265,1153,1153,265,1289,72,0,64,161],
   [161,32,297,0,40,193,8,72,161,201,577,1,65,1,0,201,72,769,8,180431583844635,8,521,193,64,144311142683931,0,641,0,193,129,505710904771156012728859,1153,265,8,14240635085616349691,9,8,129,1153,161,169,73810466710811,673,8,505710904771156012728875,318965925947675],
   [193,161,705,161,11862734482364727819,32,297,0,40,769,8,641,322297835588035,41,417691104103974863411,585,129,0,73,1,0,8,114356932350235,0,577,1,65,1,144311142618395,0,257,8,11862734482364727803,9,0,41,1,180431583746331,8,641,0,417691104103974863363]]
  (by decide +kernel)

private theorem part72 : Full 72 78 := batch_full
  [[193,161,426716048655811,32,72,64,8,161,32,291440788996547,13582274860813803,513,64,1025,0,40,513,297,201,8,1,257,0,110373411785155,1,1193,8,72,169,73,8,521,265,72,64,8,129,161,32,258806443442627,1161,9265941273674299,513,137,9266044352889403,161],
   [193,161,426716048655811,32,201,0,72,161,72,193,80653215730971,513,193,1,64,40,64,297,108073529315611,8,1,1385525387985467,41,1,257,1281,8,72,257,73,13691224049555947,8,144114786178331,777,9260511361270331,1153,0,1217,9267039711560251,1153,193,9267142790775355,161,1153,8,180425447581979],
   [193,161,356347304478147,291440548872643,161,32,201,0,72,64,8,11330475047128555,71475978702107,8,513,193,1,64,1025,0,11366785809027563,0,107786740601115,8,1,1383326364729915,41,1,257,0,110304692308419,1,11403104892425707,144105823999259,8,417691104103974863427,1025,41,1065,1,417691104103974863435,11439424235870699,8,521,265,1153,0,64,129,65,129],
   [193,1193,72,1217,1217,40,289,64,1025,1025,769,0,297,1153,1153,72,641,289,73810300021019,366566272347587,1,137,321162971689243,9,129,1,8],
   [193,193,1193,72,1217,32,8173098838819387,1217,193,72,64,64,513,20404755694360482366703567451,833,64,1025,1025,1345,6906307662059067,219300368618947,1153,1153,32,329,72,73810300021019,32,6756578795920955,366566272347587,545,17213962047631931,321162971689243,246575565125915],
   [193,193,201,0,1193,72,1193,193,1217,193,201,1,72,64,72,321,64,193,8,64,1025,64,10241209274634811,1025,1033,0,1153,8,1033,193,597715065794397968317579875,1153,201,1153,1171596386587,8,1153,1025,14710513588349499,73810300021019,321162971656475]]
  (by decide +kernel)

private theorem part78 : Full 78 84 := batch_full
  [[193,193,201,0,1193,64,169,1185,8,72,193,201,1,72,1025,8,1193,0,64,193,8,64,1065,0,72,1,1025,1033,0,64,9,65,72,129,73,1153,8,1171596386587,1185,129,1153,521,1,505710904771156012728939,649,161,73810299988251],
   [9109728724251,193,8,193,161,32,8172812948767291,291511309926683,1193,0,64,169,35469051365659,0,641,3413168773990971,41,110129638836675,129,417691104103974863475,0,1417411226206779,0,297,1,40,257,41,71477152091419,8,407647242255732307,513,11330475047128635,41,201,1,72,1,73,1025,8,4575076786966075,150908212417819,0,193,8,64,41,65,1065,0,4722411345090107,180637742209307,8,257,9,0,265,1,1033,0,64,9,1171596321051,0],
   [9116171273499,161,32,8176352004964923,291717468356891,64,297,40,161,64,9260270955299387,35469252495643,8,110129638836675,129,519149986693286523,0,1417617387782715,72,257,73,769,8,1281,169,1193,257,1599111126157947,107786740601115,8,1,64,11330476229922363,71477158350107,116866474479899,193,14753565263434299,188437402917147,1025,265,8354407589780091,777,1,1289,0,64,265,65,64,9044696782570043,641,8,64,265,281511595517211,649,13518707373679163,1171797713179,0,519395142499837523,325879741917635,1185,10134270963491387,182759729835291],
   [9116171273499,161,32,14710509084345915,291717468356891,809,0,40,161,469792056037048955,809,35469252495643,8,110129638836675,129,519149986693286523,0,1417617387782715,0,201,1,769,8,1225,169,185009748659211899,769,201,116870729634075,8,1,1,193,201,1217,8,72,14817123956398571,8,14825137526512187,9,777,1,144389698688283,0,519286432615012947,777,12529288676054587,37497522585883,0,641,1217,14645817379069499,216994943081923,641,8,161,14644607279473211,73,1171797713179,8,72,161,1185,180434038598939],
   [9116171207963,161,73810295391683,161,32,12458709270660667,291717468356891,809,0,64,297,40,35469252495643,8,641,12420330480044603,41,110129638836675,129,444840592841673339,0,1417617385685563,0,201,1,72,257,73,769,8,12492685715870187,107786740601115,8,1,1,193,64,11330476227825211,71477158350107,12529004799268331,0,144105823999259,8,769,41,14584790552712910504579,1065,257,14584790552712910504587,0,407647242255732307,12565324142713323,8,405361457407165011,9,1025,265,14582486854888361889419,777,1,37497522585883,0,64,9044696780472891,641,1171797680411,0,641,8,281511595451675],
   [9260263125582315,253063870841115,0,32,253063870841283,161,673,9044690198561339,37490943820059,9044690198561259,0,9015107500705259,0,7908245964059,8,161,9015107500705339,41,73810295391683,161,333340182720808571,32,9081009550132795,73810295391515,0,333340182720808531,1,9042630759516651,35431504775451,8,333301803930192467,641,9042630759516731,41,110129638836675,129,0,9117328893577787,1,11862591548132723347,9078675233443307,71475978702107,8,513,146448722234819,1,333412821147651707,9114985995342315,0,107786740601115,8,1,9114985995342395,41,11862589205234487955,9151305078740459,144105823999259,8,333410478249416275,9,9187624422185451,0,222]]
  (by decide +kernel)

theorem closed48 : Full 48 84 := part48.chain part54 |>.chain part60 |>.chain part66 |>.chain part72 |>.chain part78

end Chroma.Oct.Pocket

namespace Chroma.Oct
variable {V : Type} [DecidableEq V] {G : Frame V}

theorem extra84 (H : G.LongStage) {k : ℕ} (hk : k < 84)
    (pr : Prior G k) (left : KeptOut G k) :
    NoExtra G (sheet k).core ∧ (k ≠ 83 → NoTri G (sheet k).core) := by
  obtain ⟨Z,ok⟩ := (Pocket.closed0.chain Pocket.closed48) k (Nat.zero_le k) hk
  exact Pocket.result H pr left ok

end Chroma.Oct
end

/- OctLink -/
section
namespace Chroma.Oct
open Finset
abbrev State := Hue × Hue
abbrev Rel := State → State → Prop

def Dot : Rel := fun x y =>
  x.1 = y.1 ∧ x.1 ≠ topHue ∧ x.1 ≠ x.2 ∧ y.1 ≠ y.2 ∧
    ({topHue,x.2,y.2} : Finset Hue).card = 2

def Bend (i j : ℕ) : Rel := fun x y =>
  x.1 ≠ x.2 ∧ y.1 ≠ y.2 ∧
    ∃ a b c d : Hue, ArmFit i x.1 a y.1 b ∧ ArmFit j x.1 c y.1 d ∧
      ({x.2,a,c} : Finset Hue).card = 2 ∧ ({y.2,b,d} : Finset Hue).card = 2

def Link (R T : Rel) : Rel := fun x y => ∃ u : State, R x u ∧ T u.swap y

def Ends (i j : Bool) (R : Rel) : Rel :=
  let S := if i then Link Dot R else R
  if j then Link S Dot else S

def Good (R : Rel) : Prop :=
  ∃ x y : State, R x y ∧ x.2 = y.2 ∧ x.2 ≠ topHue ∧
    ((x.1 = topHue ∧ y.1 = topHue) ∨
      (x.1 ≠ topHue ∧ y.1 ≠ topHue ∧ x.1 ≠ y.1))

def Includes (R T : Rel) : Prop := ∀ ⦃x y⦄, T x y → R x y

variable {V : Type} [DecidableEq V]

def Two (G : Frame V) (a b : V) : Prop :=
  a ∈ G.verts ∧ b ∈ G.verts ∧ (G.nb a).card ≤ 2 ∧ (G.nb b).card ≤ 2 ∧
    (a = b → (G.nb a).card ≤ 1)

def Both (G : Frame V) (a b : V) (c : V → Hue) (p q : Hue) : Prop :=
  G.Proper c ∧
    (∀ z ∈ G.verts, z ≠ a → z ≠ b → G.Local c z) ∧
    (if a = b then
      c a ≠ p ∧ c a ≠ q ∧
      (if (G.nb a).card = 1 then (insert p (insert q ((G.nb a).image c))).card = 2
       else c a ≠ topHue ∧ ({topHue,p,q} : Finset Hue).card = 2)
    else G.Front c a p ∧ G.Front c b q)

def Panel (G : Frame V) (a b : V) : Rel := fun x y =>
  ∃ c : V → Hue, c a = x.1 ∧ c b = y.1 ∧ Both G a b c x.2 y.2

end Chroma.Oct
end

/- OctPairCalc -/
section
/-! Two contacts on a path of odd cycles. Each endpoint state records the
vertex colour first and the incoming colour second. A bridge swaps them.
The singleton between cycles has a single vertex with two incoming colours. -/
namespace Chroma.Oct
open Finset

abbrev O : Rel := Bend 0 1

variable {R S T U : Rel} {x y : State} {i j : ℕ} {u v : Bool}

theorem Includes.refl (R : Rel) : Includes R R := fun _ _ h => h

theorem Includes.trans (h : Includes R S) (k : Includes S T) : Includes R T :=
  fun _ _ t => h (k t)

theorem Includes.link (h : Includes R S) (k : Includes T U) :
    Includes (Link R T) (Link S U) := by
  rintro x y ⟨z,hz,hw⟩
  exact ⟨z,h hz,k hw⟩

theorem Includes.ends (h : Includes R S) (u v : Bool) :
    Includes (Ends u v R) (Ends u v S) := by
  have hd := Includes.refl Dot
  cases u <;> cases v
  · exact h
  · exact h.link hd
  · exact hd.link h
  · exact (hd.link h).link hd

theorem Includes.good (h : Includes R S) (hg : Good S) : Good R := by
  obtain ⟨x,y,p,q⟩ := hg
  exact ⟨x,y,h p,q⟩

theorem link_assoc (R S T : Rel) : Link (Link R S) T = Link R (Link S T) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨b,⟨a,ha,hb⟩,hc⟩
    exact ⟨a,ha,b,hb,hc⟩
  · rintro ⟨a,ha,b,hb,hc⟩
    exact ⟨b,⟨a,ha,hb⟩,hc⟩

theorem Dot.symm (h : Dot x y) : Dot y x := by
  refine ⟨h.1.symm,h.1 ▸ h.2.1,h.2.2.2.1,h.2.2.1,?_⟩
  rw [pair_comm y.2 x.2]
  exact h.2.2.2.2

theorem Bend.symm (h : Bend i j x y) : Bend i j y x := by
  obtain ⟨hx,hy,a,b,c,d,ha,hc,hs,ht⟩ := h
  exact ⟨hy,hx,b,a,d,c,ha.symm,hc.symm,ht,hs⟩

theorem bend_comm (i j : ℕ) : Bend i j = Bend j i := by
  have rev (i j : ℕ) : Includes (Bend j i) (Bend i j) := by
    rintro x y ⟨hx,hy,a,b,c,d,ha,hc,hs,ht⟩
    rw [pair_comm a c] at hs
    rw [pair_comm b d] at ht
    exact ⟨hx,hy,c,d,a,b,hc,ha,hs,ht⟩
  funext x y
  exact propext ⟨fun h => rev i j h,fun h => rev j i h⟩

/-- All proper pairs with at least one top endpoint. -/
def SomeTop : Rel := fun x y =>
  x.1 ≠ x.2 ∧ y.1 ≠ y.2 ∧ (x.1 = topHue ∨ y.1 = topHue)

theorem someTop_includes_O : Includes SomeTop O := by
  rintro x y ⟨hx,hy,a,b,c,d,ha,hc,_⟩
  refine ⟨hx,hy,?_⟩
  by_cases ht : y.1 = topHue
  · exact .inr ht
  obtain ⟨hxa,_,rfl⟩ := armFit_zero.mp ha
  exact .inl (((armCardTwo ht).mp (armFit_one.mp hc).2.2.2.2.2).resolve_left hxa)

private theorem pair_third : ∀ a b : Hue, ∃ e : Hue, e ≠ topHue ∧ a ≠ e ∧ b ≠ e :=
  by decide +kernel

/-- Choose a second finite hue alongside c, including p in the pair. -/
private theorem pair_cover {p c : Hue} (hp : p ≠ topHue) :
    ∃ e : Hue, e ≠ topHue ∧ c ≠ e ∧ (p = c ∨ p = e) := by
  by_cases he : p = c
  · obtain ⟨e,hf,hn,_⟩ := pair_third c c
    exact ⟨e,hf,hn,.inl he⟩
  exact ⟨p,hp,Ne.symm he,.inr rfl⟩

private theorem pair_two {p c e : Hue} (hne : c ≠ e) (h : p = c ∨ p = e) :
    ({p,c,e} : Finset Hue).card = 2 := by
  have hm : p ∈ ({c,e} : Finset Hue) := by rwa [mem_insert,mem_singleton]
  rw [insert_eq_of_mem hm,card_pair hne]

/-- A positive even arm allows any incoming colour at the finite endpoint.
When q repeats the odd arm's colour, give the even arm a third colour. -/
private theorem bend_left {p c q : Hue} (hp : p ≠ topHue) (hc : c ≠ topHue)
    (hq : c ≠ q) (hi : 0 < i) (he : i % 2 = 0) (ho : j % 2 = 1) :
    Bend i j (topHue,p) (c,q) := by
  obtain ⟨e,hf,hn,hs⟩ := pair_cover (c := c) hp
  have odd : ArmFit j topHue e c e := by
    apply ArmFit.extend_odd _ ho
    exact armFit_one.mpr ⟨hf.symm,hn,hf,hf,rfl,by rw [insert_idem,card_pair hc.symm]⟩
  have even {d : Hue} (hd : d ≠ topHue) (hne : c ≠ d) : ArmFit i topHue c c d :=
    (armFit_even hi he).mpr ⟨hc.symm,hne,hc,hd,hne,.inr rfl,.inl rfl⟩
  by_cases ht : q = e
  · obtain ⟨d,hd,hcd,hed⟩ := pair_third c e
    exact ⟨hp.symm,hq,c,d,e,e,even hd hcd,odd,pair_two hn hs,pair_two hed.symm (.inr ht)⟩
  refine ⟨hp.symm,hq,c,e,e,e,even hf hn,odd,pair_two hn hs,?_⟩
  change ({q,e,e} : Finset Hue).card = 2
  rw [insert_eq_of_mem (mem_singleton_self e),card_pair ht]

private theorem bend_even_odd (he : i % 2 = 0) (ho : j % 2 = 1) :
    Includes (Bend i j) O := by
  intro x y h
  by_cases hi : i = 0
  · subst i
    obtain ⟨hx,hy,a,b,c,d,ha,hc,hs,ht⟩ := h
    exact ⟨hx,hy,a,b,c,d,ha,hc.extend_odd ho,hs,ht⟩
  obtain ⟨hx,hy,ht⟩ := someTop_includes_O h
  obtain ⟨_,_,a,b,c,d,ha,_⟩ := h
  have hxy : x.1 ≠ y.1 := (armFit_zero.mp ha).2.2 ▸ ha.1
  rcases ht with ht | ht
  · have hf : y.1 ≠ topHue := ht ▸ hxy.symm
    have hp : x.2 ≠ topHue := ht ▸ hx.symm
    exact (show (topHue,x.2) = x from Prod.ext ht.symm rfl) ▸
      bend_left hp hf hy (Nat.pos_of_ne_zero hi) he ho
  · have hf : x.1 ≠ topHue := ht ▸ hxy
    have hp : y.2 ≠ topHue := ht ▸ hy.symm
    exact (show (topHue,y.2) = y from Prod.ext ht.symm rfl) ▸
      (bend_left hp hf hx (Nat.pos_of_ne_zero hi) he ho).symm

theorem bend_includes_O (h : (i+j) % 2 = 1) : Includes (Bend i j) O := by
  by_cases he : i % 2 = 0
  · exact bend_even_odd he (by omega)
  rw [bend_comm]
  exact bend_even_odd (by omega) (by omega)


private theorem O_left {p c q : Hue} (hp : p ≠ topHue) (hc : c ≠ topHue) (hq : c ≠ q)
    (h : q = topHue ∨ p = c ∨ p = q) : O (topHue,p) (c,q) := by
  obtain ⟨e,hf,hn,hs,ht⟩ : ∃ e : Hue, e ≠ topHue ∧ c ≠ e ∧
      (p = c ∨ p = e) ∧ (q = topHue ∨ q = e) := by
    by_cases ht : q = topHue
    · obtain ⟨e,hf,hn,hs⟩ := pair_cover (c := c) hp
      exact ⟨e,hf,hn,hs,.inl ht⟩
    exact ⟨q,ht,hq,h.resolve_left ht,.inr rfl⟩
  exact ⟨hp.symm,hq,c,topHue,e,e,armFit_zero.mpr ⟨hc.symm,rfl,rfl⟩,
    armFit_one.mpr ⟨hf.symm,hn,hf,hf,rfl,by rw [insert_idem,card_pair hc.symm]⟩,
    pair_two hn hs,pair_two hf.symm ht⟩

private theorem dot_left {a b : Hue} (ha : a ≠ topHue) (hb : b ≠ topHue)
    (hn : a ≠ b) : Dot (a,b) (a,b) ∧ Dot (a,b) (a,topHue) := by
  refine ⟨⟨rfl,ha,hn,hn,?_⟩,⟨rfl,ha,hn,ha,?_⟩⟩
  · change ({topHue,b,b} : Finset Hue).card = 2
    rw [insert_eq_of_mem (mem_singleton_self b),card_pair hb.symm]
  · change ({topHue,b,topHue} : Finset Hue).card = 2
    rw [pair_comm b topHue,insert_idem,card_pair hb.symm]

/-- Construct both bridge choices with the left endpoint on top. -/
private theorem link_left {p c q : Hue} (hp : p ≠ topHue) (hq : c ≠ q) :
    Link O O (topHue,p) (c,q) ∧ Link (Link O Dot) O (topHue,p) (c,q) := by
  by_cases hc : c = topHue
  · subst c
    obtain ⟨e,hf,hn,hs⟩ := pair_cover (c := p) hq.symm
    have a := O_left hp hp hn (.inr (.inl rfl))
    have b := O_left hq.symm hf hn.symm (.inr hs.symm)
    have d := O_left hq.symm hp hn (.inr hs)
    exact ⟨⟨(p,e),a,b.symm⟩,⟨(e,p),⟨(p,e),a,(dot_left hf hp hn.symm).1⟩,d.symm⟩⟩
  obtain ⟨e,hf,hn,hs⟩ := pair_cover (c := c) hp
  have a := O_left hp hc hc (.inl rfl)
  have b := O_left hp hf hn.symm (.inr hs.symm)
  have d := O_left hc hc hq (.inr (.inl rfl))
  exact ⟨⟨(c,topHue),a,d⟩,⟨(c,topHue),⟨(e,c),b,(dot_left hc hf hn).2⟩,d⟩⟩

private theorem link_top (h : SomeTop x y) :
    Link O O x y ∧ Link (Link O Dot) O x y := by
  rcases x with ⟨a,p⟩
  rcases y with ⟨c,q⟩
  obtain ⟨hx,hy,ht⟩ := h
  change a = topHue ∨ c = topHue at ht
  rcases ht with rfl | rfl
  · exact link_left hx.symm hy
  obtain ⟨⟨s,hs,ht⟩,t,⟨u,hu,hv⟩,hw⟩ := link_left hy.symm hx
  exact ⟨⟨s.swap,ht.symm,hs.symm⟩,⟨u.swap,⟨t.swap,hw.symm,hv.symm⟩,hu.symm⟩⟩

theorem link_O_includes_someTop : Includes (Link O O) SomeTop :=
  fun _ _ h => (link_top h).1

theorem link_dot_O_includes_someTop : Includes (Link (Link O Dot) O) SomeTop :=
  fun _ _ h => (link_top h).2

theorem link_O_includes_O : Includes (Link O O) O :=
  link_O_includes_someTop.trans someTop_includes_O

theorem link_dot_O_includes_O : Includes (Link (Link O Dot) O) O :=
  link_dot_O_includes_someTop.trans someTop_includes_O


/-- The two incoming colours are 0. With an end singleton we can take
the two terminal colours to be 1 and 2. Without one we use two tops. -/
private theorem good_of_four (u v : Bool)
    (hr : R (1,0) (topHue,2)) (hl : R (topHue,1) (2,0)) (hb : R (0,1) (topHue,2))
    (ht : u = false → v = false → R (topHue,0) (topHue,0)) : Good (Ends u v R) := by
  have h1 := dot_left (a := 1) (b := 0) (by decide) (by decide) (by decide)
  have h2 := dot_left (a := 2) (b := 0) (by decide) (by decide) (by decide)
  have finite (h : Ends u v R (1,0) (2,0)) : Good (Ends u v R) :=
    ⟨(1,0),(2,0),h,rfl,by decide,.inr (by decide)⟩
  cases u <;> cases v
  · exact ⟨(topHue,0),(topHue,0),ht rfl rfl,rfl,by decide,.inl ⟨rfl,rfl⟩⟩
  · exact finite ⟨(topHue,2),hr,h2.2.symm⟩
  · exact finite ⟨(1,topHue),h1.2,hl⟩
  · exact finite ⟨(topHue,2),⟨(1,0),h1.1,hb⟩,h2.2.symm⟩

theorem good_someTop (u v : Bool) : Good (Ends u v SomeTop) := by
  apply good_of_four
  · unfold SomeTop; decide
  · unfold SomeTop; decide
  · unfold SomeTop; decide
  · intro _ _; unfold SomeTop; decide

theorem good_link_O (u v : Bool) : Good (Ends u v (Link O O)) :=
  (link_O_includes_someTop.ends u v).good (good_someTop u v)

theorem good_link_dot_O (u v : Bool) : Good (Ends u v (Link (Link O Dot) O)) :=
  (link_dot_O_includes_someTop.ends u v).good (good_someTop u v)

private theorem good_bend_even_odd (hi : 0 < i) (he : i % 2 = 0) (ho : j % 2 = 1)
    (hj : u = false → v = false → 3 ≤ j) : Good (Ends u v (Bend i j)) := by
  apply good_of_four
  · exact Bend.symm (bend_left (by decide) (by decide) (by decide) hi he ho)
  · exact bend_left (by decide) (by decide) (by decide) hi he ho
  · exact Bend.symm (bend_left (by decide) (by decide) (by decide) hi he ho)
  · intro hu hv
    exact ⟨by decide,by decide,0,1,1,1,(armFit_even hi he).mpr (by decide),
      (armFit_odd (hj hu hv) ho).mpr (by decide),by decide,by decide⟩

/-- A failed single cycle has adjacent contacts, or contacts at distance two
with no singleton at either end. -/
theorem bend_bad (h : (i+j) % 2 = 1) (hb : ¬ Good (Ends u v (Bend i j))) :
    min i j = 0 ∨ (u = false ∧ v = false ∧ min i j = 1) := by
  by_contra hn
  have hp : min i j ≠ 0 := fun e => hn (.inl e)
  have hd (hu : u = false) (hv : v = false) : min i j ≠ 1 :=
    fun e => hn (.inr ⟨hu,hv,e⟩)
  apply hb
  by_cases he : i % 2 = 0
  · apply good_bend_even_odd (by omega) he (by omega)
    intro hu hv
    have := hd hu hv
    omega
  rw [bend_comm]
  apply good_bend_even_odd (by omega) (by omega) (by omega)
  intro hu hv
  have := hd hu hv
  omega

end Chroma.Oct
end

/- ThetaLines -/
section
/-! Colouring a marked arm after replacing two prescribed marks.
A vertex of a line has one outer colour and may be required to take
a specified colour. Ordinary vertices have outer colour top. -/
namespace Chroma.Oct.Theta
open Finset

variable {V : Type} {ext : V → Hue} {want : V → Hue → Prop}
    {l r : List V} {a b c d p q t : Hue}

def Run (ext : V → Hue) (want : V → Hue → Prop) :
    List V → Hue → Hue → Hue → Hue → Prop
  | [], a, b, c, d => ArmFit 0 a b c d
  | v :: s, a, b, c, d => a ≠ b ∧ b ≠ ext v ∧ want v b ∧
      ∃ e : Hue, ({ext v,a,e} : Finset Hue).card = 2 ∧ Run ext want s b e c d

theorem Run.clear (h : ArmFit l.length a b c d)
    (hw : ∀ v ∈ l, ext v = topHue ∧ ∀ z, want v z) : Run ext want l a b c d := by
  induction l generalizing a b with
  | nil => exact h
  | cons v l ih =>
    obtain ⟨he,hv⟩ := hw v (List.mem_cons_self ..)
    rw [List.length_cons,armFit_succ] at h
    rw [Run,he]
    obtain ⟨ha,hb,e,hc,h⟩ := h
    exact ⟨ha,hb,hv _,e,hc,ih h (fun z hz => hw _ (List.mem_cons_of_mem _ hz))⟩

theorem Run.join {v : V} (hl : Run ext want l a b p q) (hr : Run ext want r p t c d)
    (hp : p ≠ ext v) (hw : want v p) (hs : ({ext v,q,t} : Finset Hue).card = 2) :
    Run ext want (l ++ v :: r) a b c d := by
  induction l generalizing a b with
  | nil =>
    obtain ⟨hn,rfl,rfl⟩ := armFit_zero.mp hl
    exact ⟨hn,hp,hw,t,hs,hr⟩
  | cons u l ih =>
    obtain ⟨hn,he,hu,f,hf,h⟩ := hl
    exact ⟨hn,he,hu,f,hf,ih h⟩

theorem Run.ends (h : Run ext want l a b c d) : a ≠ b ∧ c ≠ d := by
  induction l generalizing a b with
  | nil => exact ⟨h.1,h.2.1⟩
  | cons v l ih =>
    obtain ⟨hn,_,_,_,_,ht⟩ := h
    exact ⟨hn,(ih ht).2⟩

variable [DecidableEq V] {G : Frame V} {x y : V} {f g : V → Hue}

/-- All the conditions to check at the interior vertices. -/
def OnLine (G : Frame V) (ext : V → Hue) (want : V → Hue → Prop)
    (l : List V) (f : V → Hue) : Prop :=
  ∀ z ∈ l, (∀ t ∈ G.nb z, f z ≠ f t) ∧ want z (f z) ∧ G.Front f z (ext z)

theorem OnLine.congr (h : OnLine G ext want l f) (p : G.Line y x l)
    (hx : g x = f x) (hy : g y = f y) (hl : ∀ z ∈ l, g z = f z) :
    OnLine G ext want l g := by
  intro z hz
  have nb (w : V) (hw : w ∈ G.nb z) : g w = f w := by
    have hh := p.nb_subset hz hw
    simp only [mem_insert,List.mem_toFinset] at hh
    rcases hh with rfl | rfl | hh
    · exact hx
    · exact hy
    · exact hl w hh
  rw [Frame.Front,hl z hz,image_congr nb]
  refine ⟨?_,(h z hz).2⟩
  intro w hw
  rw [nb w hw]
  exact (h z hz).1 w hw

omit [DecidableEq V] in
private theorem last_cons (v x : V) (l : List V) :
    (v :: l).reverse.headD x = l.reverse.headD v := by
  rw [List.reverse_cons]
  cases l.reverse <;> rfl

theorem Run.realize (h : Run ext want l (f x) b (f y) d)
    (p : G.Line y x l) (hn : (x :: (l ++ [y])).Nodup) :
    ∃ g : V → Hue, (∀ v, v ∉ l → g v = f v) ∧
      g (l.headD y) = b ∧ g (l.reverse.headD x) = d ∧ OnLine G ext want l g := by
  induction l generalizing x f b with
  | nil =>
    obtain ⟨_,hd,hb⟩ := armFit_zero.mp h
    exact ⟨f,fun _ _ => rfl,hb.symm,hd,fun _ hv => (List.not_mem_nil hv).elim⟩
  | cons t l ih =>
    obtain ⟨_,hnt,hx,hp⟩ := p
    obtain ⟨hxb,hb,htb,e,hxe,hs⟩ := h
    obtain ⟨hxm,htn⟩ := List.nodup_cons.mp hn
    have hxt : x ≠ t := fun he => hxm (List.mem_cons.mpr (.inl he))
    have hxl : x ∉ l := fun hu => hxm (List.mem_cons.mpr (.inr (List.mem_append_left _ hu)))
    have ht := (List.nodup_cons.mp htn).1
    have htl : t ∉ l := fun h' => ht (List.mem_append_left _ h')
    have hyt : y ≠ t := fun he => ht (List.mem_append_right _ (List.mem_singleton.mpr he.symm))
    let k : V → Hue := Function.update f t b
    have kt : k t = b := Function.update_self _ _ _
    have ko (z : V) (hz : z ≠ t) : k z = f z := Function.update_of_ne hz _ _
    have hk : Run ext want l (k t) e (k y) d := by rw [kt,ko y hyt]; exact hs
    obtain ⟨g,hg,hge,hgd,hgl⟩ := ih hk hp htn
    have gt := (hg t htl).trans kt
    have gx := (hg x hxl).trans (ko x hxt)
    refine ⟨g,?_,gt,?_,?_⟩
    · intro z hz
      rw [List.mem_cons,not_or] at hz
      exact (hg z hz.2).trans (ko z hz.1)
    · rw [last_cons,hgd]
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · rw [Frame.Front,hnt,card_pair hx,ite_eq_left rfl,gt,image_insert,image_singleton,gx,hge]
        refine ⟨?_,htb,hb,hxe⟩
        intro w hw
        rw [mem_insert,mem_singleton] at hw
        rcases hw with rfl | rfl
        · rw [gx]; exact hxb.symm
        · rw [hge]; exact hs.ends.1
      exact hgl v hv

end Chroma.Oct.Theta
end

/- ThetaShape -/
section
/-! Open the theta starting at an arbitrary nontrivial arm. -/
namespace Chroma.Oct.Theta
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
    {x y : V} {l r : List V}

structure Shape (G : Frame V) (x y : V) (l r : List V) : Prop where
  first : G.Arm x y l
  second : G.Arm x y r
  disj : List.Disjoint l r
  src : G.nb x = {y,l.headD y,r.headD y}
  dst : G.nb y = {x,l.reverse.headD x,r.reverse.headD x}
  cover : ∀ z ∈ G.verts, z ≠ x → z ≠ y → z ∈ l ∨ z ∈ r

omit [DecidableEq V] in
private theorem hd_mem (h : l ≠ []) (x : V) : l.headD x ∈ l := by
  cases l with
  | nil => exact (h rfl).elim
  | cons _ _ => exact List.mem_cons_self ..

private theorem joint_row (p : G.Arm x y l) (q : G.Arm x y r) (hy : y ∈ G.nb x)
    (hp : l ≠ []) (hq : r ≠ []) (hd : List.Disjoint l r) :
    G.nb x = {y,l.headD y,r.headD y} := by
  have hl := hd_mem hp y
  have hr := hd_mem hq y
  have h : y ∉ ({l.headD y,r.headD y} : Finset V) := by
    rw [mem_insert,mem_singleton,not_or]
    exact ⟨fun e => p.right_notMem (e.symm ▸ hl),fun e => q.right_notMem (e.symm ▸ hr)⟩
  have ne : l.headD y ≠ r.headD y := fun e => hd hl (e.symm ▸ hr)
  exact (eq_of_subset_of_card_le (insert_subset hy
    (insert_subset p.head_mem (singleton_subset_iff.mpr q.head_mem)))
    (by rw [p.1,card_insert_of_notMem h,card_pair ne])).symm

theorem three (ht : R.Theta) : 3 ≤ G.verts.card := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < G.joints.card by rw [ht.1]; decide)
  exact (Frame.mem_joints.mp hv).symm.le.trans (card_le_card (G.nb_sub _))

private theorem covering (hl : G.Linked 2) (ht : R.Theta)
    (p : G.Arm x y l) (q : G.Arm x y r) (h : G.nb x = {y,l.headD y,r.headD y}) :
    ∀ z ∈ G.verts, z ≠ x → z ≠ y → z ∈ l ∨ z ∈ r := by
  intro z hz hx hy
  have inside {s : List V} (u : G.Arm x y s) (hu : z ∈ s) : z ∈ l ∨ z ∈ r := by
    have he := u.head_mem
    rw [h,mem_insert,mem_insert,mem_singleton] at he
    rcases he with e|e|e
    · exact (u.right_notMem (e ▸ hd_mem (List.ne_nil_of_mem hu) y)).elim
    · exact .inl ((u.unique p e).2 ▸ hu)
    · exact .inr ((u.unique q e).2 ▸ hu)
  have hj := R.theta_pair ht p
  have hn : z ∉ G.joints := by rw [hj,mem_insert,mem_singleton,not_or]; exact ⟨hx,hy⟩
  obtain ⟨a,b,s,u,hu⟩ := (Frame.joint_or_arm hl (three ht) ⟨x,p.left_joint⟩ hz).resolve_left hn
  rcases Frame.Routes.pair_sides hj u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact inside u hu
  · exact inside u.reverse (List.mem_reverse.mpr hu)

theorem other (ht : R.Theta) (hl : G.Linked 2) (p : G.Arm x y l) (hp : l ≠ []) :
    ∃ r, Shape G x y l r ∧ r ≠ [] := by
  have hj := R.theta_pair ht p
  have hy := (R.theta_out ht hj).1
  have hn : y ≠ l.headD y := fun e => p.right_notMem (e.symm ▸ hd_mem hp y)
  obtain ⟨v,hv,he⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y,l.headD y} : Finset V).card < (G.nb x).card by rw [card_pair hn,p.1]; decide)
  rw [mem_insert,mem_singleton,not_or] at he
  have q := R.arm p.left_joint hv
  have hv' := R.head p.left_joint hv
  rw [R.pair_dst hj hv] at q hv'
  have hq : R.path x v ≠ [] := fun e => he.1 (by rw [← hv',e,List.headD_nil])
  have hd : List.Disjoint l (R.path x v) := by
    intro z hz hw
    rcases p.overlap q hz hw with ⟨_,_,e⟩|⟨e,_⟩
    · exact he.2 (by rw [e,hv'])
    · exact p.ne e
  have hd' : List.Disjoint l.reverse (R.path x v).reverse :=
    fun _ h k => hd (List.mem_reverse.mp h) (List.mem_reverse.mp k)
  have left := joint_row p q hy hp hq hd
  have right := joint_row p.reverse q.reverse (G.symm hy)
    (fun e => hp (List.reverse_eq_nil_iff.mp e)) (fun e => hq (List.reverse_eq_nil_iff.mp e)) hd'
  exact ⟨_,⟨p,q,hd,left,right,covering hl ht p q left⟩,hq⟩

end Chroma.Oct.Theta
end

/- ThetaDye -/
section
namespace Chroma.Oct.Theta
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {x y a b : V}
    {l r : List V} {A B : State} {X Y u v s t : Hue}

def mark (a b : V) (A B : State) (z : V) : Hue :=
  if z = a then A.2 else if z = b then B.2 else topHue

def target (a b : V) (A B : State) (z : V) (c : Hue) : Prop :=
  (z = a → c = A.1) ∧ (z = b → c = B.1)

abbrev Dye (a b : V) (A B : State) :=
  Run (mark a b A B) (target a b A B)

omit [DecidableEq V] in
private theorem head_out (h : List.Disjoint l r) (hy : y ∉ r) : l.headD y ∉ r := by
  cases l with
  | nil => exact hy
  | cons _ _ => exact h (List.mem_cons_self ..)

/-- The direct edge contributes the opposite joint colour to each triple. -/
theorem Shape.paint (q : Shape G x y l r) (h : Two G a b) (ne : a ≠ b)
    (hl : Dye a b A B l X u Y v) (hr : Dye a b A B r X s Y t)
    (xy : X ≠ Y) (cx : ({Y,u,s} : Finset Hue).card = 2)
    (cy : ({X,v,t} : Finset Hue).card = 2) : Panel G a b A B := by
  let f : V → Hue := fun z => if z = x then X else Y
  have fx : f x = X := ite_eq_left rfl
  have fy : f y = Y := ite_eq_right q.first.ne.symm
  have dl : Dye a b A B l (f x) u (f y) v := by rw [fx,fy]; exact hl
  obtain ⟨g,hg,gu,gv,gi⟩ := dl.realize q.first.line q.first.2.2.1
  have gx := (hg x q.first.left_notMem).trans fx
  have gy := (hg y q.first.right_notMem).trans fy
  have dr : Dye a b A B r (g x) s (g y) t := by rw [gx,gy]; exact hr
  obtain ⟨k,hk,ks,kt,ki⟩ := dr.realize q.second.line q.second.2.2.1
  have kx := (hk x q.second.left_notMem).trans gx
  have ky := (hk y q.second.right_notMem).trans gy
  have ku := (hk _ (head_out q.disj q.second.right_notMem)).trans gu
  have hd : List.Disjoint l.reverse r := fun _ hw => q.disj (List.mem_reverse.mp hw)
  have kv := (hk _ (head_out hd q.second.left_notMem)).trans gv
  have kj := gi.congr q.first.line (hk x q.second.left_notMem) (hk y q.second.right_notMem)
    (fun z hz => hk z (q.disj hz))
  have rest (z : V) (hz : z ∈ G.verts) (hzx : z ≠ x) (hzy : z ≠ y) :
      (∀ w ∈ G.nb z, k z ≠ k w) ∧ target a b A B z (k z) ∧
        G.Front k z (mark a b A B z) ∧ (G.nb z).card = 2 := by
    rcases q.cover z hz hzx hzy with he|he
    · exact ⟨(kj z he).1,(kj z he).2.1,(kj z he).2.2,q.first.degree he⟩
    · exact ⟨(ki z he).1,(ki z he).2.1,(ki z he).2.2,q.second.degree he⟩
  have ax : a ≠ x := by rintro rfl; have := q.first.1; have := h.2.2.1; omega
  have ay : a ≠ y := by rintro rfl; have := q.first.2.1; have := h.2.2.1; omega
  have bx : b ≠ x := by rintro rfl; have := q.first.1; have := h.2.2.2.1; omega
  have by' : b ≠ y := by rintro rfl; have := q.first.2.1; have := h.2.2.2.1; omega
  have atA := rest a h.1 ax ay
  have atB := rest b h.2.1 bx by'
  refine ⟨k,atA.2.1.1 rfl,atB.2.1.2 rfl,?_,?_,?_⟩
  · intro z w hw
    by_cases hzx : z = x
    · subst z
      rw [q.src,mem_insert,mem_insert,mem_singleton] at hw
      rw [kx]
      rcases hw with rfl|rfl|rfl
      · rw [ky]; exact xy
      · rw [ku]; exact hl.ends.1
      · rw [ks]; exact hr.ends.1
    by_cases hzy : z = y
    · subst z
      rw [q.dst,mem_insert,mem_insert,mem_singleton] at hw
      rw [ky]
      rcases hw with rfl|rfl|rfl
      · rw [kx]; exact xy.symm
      · rw [kv]; exact hl.ends.2
      · rw [kt]; exact hr.ends.2
    exact (rest z (G.src hw) hzx hzy).1 w hw
  · intro z hz ha hb
    by_cases hzx : z = x
    · subst z
      rwa [Frame.Local,ite_eq_left q.first.1,q.src,image_insert,image_insert,image_singleton,
        ky,ku,ks]
    by_cases hzy : z = y
    · subst z
      rwa [Frame.Local,ite_eq_left q.first.2.1,q.dst,image_insert,image_insert,image_singleton,
        kx,kv,kt]
    obtain ⟨hz',he⟩ := (rest z hz hzx hzy).2.2
    rw [mark,ite_eq_right ha,ite_eq_right hb] at hz'
    exact hz'.local_top he.le
  · rw [ite_eq_right ne]
    have ah := atA.2.2.1
    have bh := atB.2.2.1
    rw [mark,ite_eq_left rfl] at ah
    rw [mark,ite_eq_right ne.symm,ite_eq_left rfl] at bh
    exact ⟨ah,bh⟩

end Chroma.Oct.Theta
end

/- ThetaTest -/
section
/-! The state on each of four line segments records the two endpoint colours
and their first sightings. Ten colours remain after fixing the panel states.
Digits 0 and 1 are the two joint colours and digits 2 through 9 are the
sightings on successive segments, two per segment. -/
namespace Chroma.Oct.Theta
open Finset

abbrev Test := State → State → ℕ → Bool

def admitted (t : Test) : Rel := fun A B => ∃ w, t A B w = true

private def fit (m : ℕ) (a b c d : Hue) : Bool := fastFit m a.val b.val c.val d.val

private def mix (a b c : Hue) : Bool := mixB a.val b.val c.val

private theorem fit_eq (m : ℕ) (a b c d : Hue) :
    fit m a b c d = true ↔ ArmFit m a b c d := fastFit_iff m a b c d

private theorem mix_eq (a b c : Hue) :
    mix a b c = true ↔ ({a,b,c} : Finset Hue).card = 2 := mixB_iff a b c

/-- First arm splits as X–A–B–Y. The unbroken second arm has even positive width. -/
def same (i j k : ℕ) : Test := fun A B w =>
  let c := pickHue w
  A.1 != A.2 && B.1 != B.2 && c 0 != c 1 &&
    fit i (c 0) (c 2) A.1 (c 3) && fit j A.1 (c 4) B.1 (c 5) &&
    fit k B.1 (c 6) (c 1) (c 7) && fit 2 (c 0) (c 8) (c 1) (c 9) &&
    mix (c 1) (c 2) (c 8) && mix (c 0) (c 7) (c 9) &&
    mix A.2 (c 3) (c 4) && mix B.2 (c 5) (c 6)

/-- First arm X–A–Y, second arm X–B–Y. -/
def apart (i j k l : ℕ) : Test := fun A B w =>
  let c := pickHue w
  A.1 != A.2 && B.1 != B.2 && c 0 != c 1 &&
    fit i (c 0) (c 2) A.1 (c 3) && fit j A.1 (c 4) (c 1) (c 5) &&
    fit k (c 0) (c 6) B.1 (c 7) && fit l B.1 (c 8) (c 1) (c 9) &&
    mix (c 1) (c 2) (c 6) && mix (c 0) (c 5) (c 9) &&
    mix A.2 (c 3) (c 4) && mix B.2 (c 7) (c 8)

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
    {x y a b : V} {l r m n : List V} {A B : State} {u v s t p q : Hue}

private theorem plain (h : ArmFit l.length u v s t) (ha : a ∉ l) (hb : b ∉ l) :
    Dye a b A B l u v s t := by
  apply Run.clear h
  intro z hz
  have na : z ≠ a := fun e => ha (e ▸ hz)
  have nb : z ≠ b := fun e => hb (e ▸ hz)
  simp [mark,target,na,nb]

private theorem putA (ne : a ≠ b) (na : A.1 ≠ A.2)
    (hl : Dye a b A B l u v A.1 p) (hr : Dye a b A B r A.1 q s t)
    (hc : ({A.2,p,q} : Finset Hue).card = 2) :
    Dye a b A B (l ++ a :: r) u v s t := by
  apply hl.join hr
  · rwa [mark,ite_eq_left rfl]
  · exact ⟨fun _ => rfl,fun e => (ne e).elim⟩
  · rwa [mark,ite_eq_left rfl]

private theorem putB (ne : a ≠ b) (nb : B.1 ≠ B.2)
    (hl : Dye a b A B l u v B.1 p) (hr : Dye a b A B r B.1 q s t)
    (hc : ({B.2,p,q} : Finset Hue).card = 2) :
    Dye a b A B (l ++ b :: r) u v s t := by
  apply hl.join hr
  · rwa [mark,ite_eq_right ne.symm,ite_eq_left rfl]
  · exact ⟨fun e => (ne.symm e).elim,fun _ => rfl⟩
  · rwa [mark,ite_eq_right ne.symm,ite_eq_left rfl]

omit [DecidableEq V] in
private theorem cut (h : (l ++ a :: r).Nodup) :
    a ∉ l ∧ a ∉ r ∧ r.Nodup ∧ List.Disjoint l r := by
  obtain ⟨_,hc,hd⟩ := List.nodup_append.mp h
  exact ⟨fun e => hd _ e _ (List.mem_cons_self ..) rfl,(List.nodup_cons.mp hc).1,
    (List.nodup_cons.mp hc).2,fun _ e f => hd _ e _ (List.mem_cons_of_mem _ f) rfl⟩

theorem same_sound (h : Two G a b) (ne : a ≠ b)
    (sh : Shape G x y (l ++ a :: (m ++ b :: n)) r)
    (nr : r ≠ []) (er : r.length % 2 = 0) :
    Includes (Panel G a b) (admitted (same (armRep l.length) (armRep m.length)
      (armRep n.length))) := by
  rintro A B ⟨w,hw⟩
  simp only [same,Bool.and_eq_true,bne_iff_ne,fit_eq,mix_eq,and_assoc,armFit_rep] at hw
  obtain ⟨na,nb,xy,hl,hm,hn,hr,hx,hy,ha,hb⟩ := hw
  obtain ⟨al,an,nd,ld⟩ := cut sh.first.nodup
  obtain ⟨bm,bn,_⟩ := cut nd
  have bl : b ∉ l := fun e => ld e (List.mem_append_right _ (List.mem_cons_self ..))
  have ar : a ∉ r := sh.disj (List.mem_append_right _ (List.mem_cons_self ..))
  have br : b ∉ r := sh.disj (List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_cons_self ..))))
  rw [List.mem_append,List.mem_cons,not_or,not_or] at an
  exact sh.paint h ne (putA ne na (plain hl al bl)
    (putB ne nb (plain hm an.1 bm) (plain hn an.2.2 bn) hb) ha)
    (plain (hr.extend_even (List.length_pos_iff.mpr nr) er) ar br) xy hx hy

theorem apart_sound (h : Two G a b) (ne : a ≠ b)
    (sh : Shape G x y (l ++ a :: m) (r ++ b :: n)) :
    Includes (Panel G a b) (admitted (apart (armRep l.length) (armRep m.length)
      (armRep r.length) (armRep n.length))) := by
  rintro A B ⟨w,hw⟩
  simp only [apart,Bool.and_eq_true,bne_iff_ne,fit_eq,mix_eq,and_assoc,armFit_rep] at hw
  obtain ⟨na,nb,xy,hl,hm,hr,hn,hx,hy,ha,hb⟩ := hw
  obtain ⟨al,am,_⟩ := cut sh.first.nodup
  obtain ⟨br,bn,_⟩ := cut sh.second.nodup
  have ar : a ∉ r ++ b :: n := sh.disj (List.mem_append_right _ (List.mem_cons_self ..))
  have bl : b ∉ l ++ a :: m := sh.disj.symm (List.mem_append_right _ (List.mem_cons_self ..))
  rw [List.mem_append,List.mem_cons,not_or,not_or] at ar bl
  exact sh.paint h ne (putA ne na (plain hl al bl.1) (plain hm am bl.2.2) ha)
    (putB ne nb (plain hr ar.1 br) (plain hn ar.2.2 bn) hb) xy hx hy

end Chroma.Oct.Theta
end

/- ThetaCheck -/
section
/-! With a finite colour at one port and top at the other, all proper
incoming colours can be prescribed. Up to a permutation fixing top,
twelve checks suffice. A thirteenth check handles the two direct contacts
when their distance along an arm is not two. -/
namespace Chroma.Oct.Theta
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {a b : V}
    {A B : State} {t : Test} {m z : ℕ}

def word (z k : ℕ) : ℕ := z >>> (20*k)

def basis (t : Test) (z : ℕ) : Bool :=
  everyIndex (fun k =>
    let u : State := (topHue,pickHue k 0)
    t u (0,1) (word z k) && t u (0,topHue) (word z (k+3)) &&
    t (0,1) u (word z (k+6)) && t (0,topHue) u (word z (k+9))) 3

def check (t : Test) (m z : ℕ) : Bool :=
  basis t z &&
    if m = 1 then true
    else if m = 0 then t (1,0) (2,0) (word z 12)
    else t (topHue,0) (topHue,0) (word z 12)

private theorem small (h : basis t z = true) {p q : Hue}
    (hp : p ≠ topHue) (hq : q = 1 ∨ q = topHue) :
    admitted t (topHue,p) (0,q) ∧ admitted t (0,q) (topHue,p) := by
  have bound : ∀ c : Hue, c ≠ topHue → c.val < 3 := by decide
  have pick : ∀ c : Hue, pickHue c.val 0 = c := by decide
  have hh := (everyIndex_iff _ _).mp h p.val (bound p hp)
  simp only [pick,Bool.and_eq_true,and_assoc] at hh
  rcases hq with rfl|rfl
  · exact ⟨⟨_,hh.1⟩,⟨_,hh.2.2.1⟩⟩
  · exact ⟨⟨_,hh.2.1⟩,⟨_,hh.2.2.2⟩⟩

private theorem move {x y p q : Hue} (h : Panel G a b (x,p) (y,q)) (ne : a ≠ b)
    (e : Equiv.Perm Hue) (he : e topHue = topHue) :
    Panel G a b (e x,e p) (e y,e q) := by
  obtain ⟨f,ha,hb,hp,hr,hf⟩ := h
  rw [ite_eq_right ne] at hf
  refine ⟨e ∘ f,congrArg e ha,congrArg e hb,fun _ _ h => e.injective.ne (hp h),
    fun u hu hn hm => (hr u hu hn hm).permute e he,?_⟩
  rw [ite_eq_right ne]
  exact ⟨hf.1.permute e he,hf.2.permute e he⟩

private theorem normalize {c q : Hue} (hc : c ≠ topHue) (hq : c ≠ q) :
    ∃ (e : Equiv.Perm Hue) (u : Hue),
      e topHue = topHue ∧ e 0 = c ∧ e u = q ∧ (u = 1 ∨ u = topHue) := by
  by_cases h : q = topHue
  · subst q
    have ht : Equiv.swap 0 c topHue = topHue := Equiv.swap_apply_of_ne_of_ne (by decide) hc.symm
    exact ⟨Equiv.swap 0 c,topHue,ht,Equiv.swap_apply_left _ _,ht,.inr rfl⟩
  obtain ⟨e,ht,ha,hb⟩ := move_finite_pair (a := 0) (b := 1) (by decide) (by decide)
    hc h (by decide) hq
  exact ⟨e,1,ht,ha,hb,.inl rfl⟩

private theorem full (inc : Includes (Panel G a b) (admitted t))
    (ne : a ≠ b) (h : basis t z = true) {p c q : Hue}
    (hp : p ≠ topHue) (hc : c ≠ topHue) (hq : c ≠ q) :
    Panel G a b (topHue,p) (c,q) ∧ Panel G a b (c,q) (topHue,p) := by
  obtain ⟨e,u,ht,ha,hb,hu⟩ := normalize hc hq
  have hn : e.symm p ≠ topHue := by
    intro eq
    exact hp (by rw [← e.apply_symm_apply p,eq,ht])
  obtain ⟨h₁,h₂⟩ := small h hn hu
  have x := move (inc h₁) ne e ht
  have y := move (inc h₂) ne e ht
  rw [ht,e.apply_symm_apply,ha,hb] at x y
  exact ⟨x,y⟩

theorem result (inc : Includes (Panel G a b) (admitted t))
    (ne : a ≠ b) (h : check t m z = true) :
    Includes (Panel G a b) O ∧
    ∀ i j, ¬ Good (Ends i j (Panel G a b)) → i = false ∧ j = false ∧ m = 1 := by
  rw [check,Bool.and_eq_true] at h
  have need := @full V _ G a b t z inc ne h.1
  constructor
  · intro u v hv
    obtain ⟨hu,hw,ht⟩ := someTop_includes_O hv
    obtain ⟨_,_,l,r,_,_,h₀,_⟩ := hv
    have hne : u.1 ≠ v.1 := (armFit_zero.mp h₀).2.2 ▸ h₀.1
    rcases ht with ht|ht
    · have hp : u.2 ≠ topHue := ht ▸ hu.symm
      have hc : v.1 ≠ topHue := ht ▸ hne.symm
      exact (show (topHue,u.2) = u from Prod.ext ht.symm rfl) ▸ (need hp hc hw).1
    · have hp : v.2 ≠ topHue := ht ▸ hw.symm
      have hc : u.1 ≠ topHue := ht ▸ hne
      exact (show (topHue,v.2) = v from Prod.ext ht.symm rfl) ▸ (need hp hc hu).2
  · have finite {S : Rel} (e : S (1,0) (2,0)) : Good S :=
      ⟨(1,0),(2,0),e,rfl,by decide,.inr (by decide)⟩
    have right := (need (p := 2) (c := 1) (q := 0) (by decide) (by decide) (by decide)).2
    have left := (need (p := 1) (c := 2) (q := 0) (by decide) (by decide) (by decide)).1
    have both := (need (p := 2) (c := 0) (q := 1) (by decide) (by decide) (by decide)).2
    have d : Dot (1,0) (1,topHue) := by unfold Dot; decide
    have d' : Dot (2,topHue) (2,0) := by unfold Dot; decide
    have d'' : Dot (1,0) (1,0) := by unfold Dot; decide
    intro i j bad
    cases i <;> cases j
    · refine ⟨rfl,rfl,?_⟩
      by_contra hm
      have hh := h.2
      rw [ite_eq_right hm] at hh
      apply bad
      split at hh
      · exact finite (inc ⟨_,hh⟩)
      · exact ⟨(topHue,0),(topHue,0),inc ⟨_,hh⟩,rfl,by decide,.inl ⟨rfl,rfl⟩⟩
    · exact (bad (finite ⟨(topHue,2),right,d'⟩)).elim
    · exact (bad (finite ⟨(1,topHue),d,left⟩)).elim
    · exact (bad (finite ⟨(topHue,2),⟨(1,0),d'',both⟩,d'⟩)).elim

end Chroma.Oct.Theta
end

/- ThetaBook -/
section
/-! For the same arm, the parity constraint determines the low bit of
the third width. For different arms, the first two and last two widths
each have odd sum. The tables omit just these redundant bits. Each entry
contains thirteen little-endian words of twenty bits, or twelve when no
direct-contact certificate is needed. -/
namespace Chroma.Oct.Theta

private def sameWords : List ℕ := [
  0,
  176452160453987132185782720510124001813608565300179891230461172563113374129277,
  998391489006464535403164631752389121588246209828811862755353376264922428,
  513016404187751294944889461020047515472420587957141276912945405611844924,
  210418110386083812518996064537185111678617947389650491187736234645046924027001,
  181470005255238627579915513288800219064885077144580390461324721153843813295225,
  192778147935328963896709826875690105814026701266514862094594964764011423442236,
  192777662560244145183469368600519373472420585440892990424009122356040770364732,
  697482495155046596624898528542664629220203529672794171195192580495665971420252,
  697482495155046596624897858089019015129806124159802956429371294474203408981084,
  204740770233315776781065556032508039782972841218707204728579194636084489,
  177133758517729100563362806112103563294293721442751666590530584616248585,
  192070591302635454567525641289788881199172063634454356315572672263294218773596,
  192070591302635454567525641289788881199172063634454356315572672263294218773596,
  210163129402029492551050852183924704128687337538402342537853543010549173200137,
  181215079485688728108481888229002806760893352692872425572451008959960870954249,
  986980966313133219398861840587404565612049251101318188487415704508954051886157,
  176452160453987132185782720510124001813608565239332604391011479504073497254989,
  998391489006464535403164631752389121588205644970918896293314016347006236,
  513016404187751294944889461020047515472380023099248310450906045693928732,
  210389840833047358369722731777173224982364707586453194444956595886786365236297,
  181441735702202173430642180528788332368631837341383093718545082395583254504521,
  192749878382292509747436494115678219117773461483599994298298557025430823609628,
  192749393007207691034196035840507486776167345657978122627712714617460170532124,
  697482495155046596624898528542664629220203529672794171195192580495665971420252,
  697482495155046596624897858089019015129806124159802956429371294474203408981084,
  204740770233315776781065556032508039782972841218707204728579194636084489,
  177133758517729100563362806112103563294293721442751666590530584616248585,
  192070591302635454567525641289788881199172063634454356315572672263294218773596,
  192070591302635454567525641289788881199172063634454356315572672263294218773596,
  210163129402029492551050852183924704128687337538402342537853543010549173200137,
  181215079485688728108481888229002806760893352692872425572451008959960870954249]

private def apartWords : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1184248068497421669899984069412545745102409232356742046317324552657028903486833,
  0,
  156593076365339699984038024384365283587620668463442072388760280863563959149880,
  1169774050441004217127930980933655410372535810014426800608597539070664844658033,
  1169774050441004216644413312835058816671893739478232750085049158630516522108273,
  1695936054253887424441252710597721126433975617739876070967890255479248217351480,
  156593076365339699984038024384365283587620668463442072388760280863563959149880,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1180233762665284186343126522951313404443778069924533907184871894043846657066145,
  0,
  501326249603069219699638325193441736316335709465645457684801946631699232303444,
  1172996750186192413295853865328241384064043306636773662936394804195641305744545,
  1172996750186192413295853865328241384064043306636773662936394804195641305744545,
  1463970345547917247312079872042172978523477589121995439072640845358477583952212,
  501326249603069219699638325193441736316335709465645457684801946631699232303444,
  0,
  1184191529391348761601437403892521971709902752851759597603332338692346890306913,
  0,
  156564806812303245834764691624353396891367428700809614196133940744590851156500,
  1176954516912263571043161342547443797446988836131571647533789293635880739292513,
  1176954516912263570559839833878078037520216634014852836585744111803371917821281,
  1464252932343627444071654077603953593495749471060732387227181849682437396867604,
  156564806812303245834764691624353396891367428700809614196133940744590851156500,
  0,
  1184191529391348761601437403892521971709902752851759597564144536750760161592673,
  0,
  156564806812303245834764691624353396891367428700809614196133940744590851156500,
  1176954516912263571043161342547443797446988836131571647532380423557251172287841,
  1176954516912263570559839833878078037520216634014852836584335241724742350816609,
  1464252932343627444071654077603953593495749471060732387227181849682437396867604,
  156564806812303245834764691624353396891367428700809614196133940744590851156500,
  0,
  636251587820120883798032138904225842191975993661412516520893768313430352759890,
  0,
  541251692725866370396016736534652801113968838059320230159793202850389121150292,
  613621803712679826471429793080537096545641043603928562733893116466818137623634,
  613621803712679826471429793080537096545641043603928562733893116466818137623634,
  1467588848336583378419066465323694475643892277440872159124062693864418777869652,
  541251692725866370396016736534652801113968838059320230159793202850389121150292,
  0,
  1180233762665284186343126522951313404443778069924533907184871894043846657066145,
  0,
  501326249603069219699638325193441736316335709465645457684801946631699232303444,
  1172996750186192413295853865328241384064043306636773662936394804195641305744545,
  1172996750186192413295853865328241384064043306636773662936394804195641305744545,
  1463970345547917247312079872042172978523477589121995439072640845358477583952212,
  501326249603069219699638325193441736316335709465645457684801946631699232303444]

private theorem same_check :
    ∀ i < 4, ∀ j < 4, ∀ k < 4, (0 < i+j+k ∧ (i+j+k) % 2 = 0) →
      check (same i j k) j (sameWords.getD ((4*i+j)*2 + k/2) 0) = true := by
  decide +kernel

private theorem apart_check (i : ℕ) (hi : i < 4) (j : ℕ) (hj : j < 4)
    (k : ℕ) (hk : k < 4) (l : ℕ) (hl : l < 4)
    (h : 3 ≤ i+j ∧ (i+j) % 2 = 1 ∧ 3 ≤ k+l ∧ (k+l) % 2 = 1) :
    check (apart i j k l) 2 (apartWords.getD ((2*i + j/2)*8 + 2*k + l/2) 0) = true := by
  have e : everyIndex (fun i => everyIndex (fun j => everyIndex (fun k => everyIndex (fun l =>
      if 3 ≤ i+j ∧ (i+j) % 2 = 1 ∧ 3 ≤ k+l ∧ (k+l) % 2 = 1
      then check (apart i j k l) 2 (apartWords.getD ((2*i + j/2)*8 + 2*k + l/2) 0)
      else true) 4) 4) 4) 4 = true := by decide +kernel
  simp only [everyIndex_iff] at e
  simpa only [ite_eq_left h] using e i hi j hj k hk l hl

private theorem rep_rules (m : ℕ) :
    armRep m % 2 = m % 2 ∧ (armRep m = 0 ↔ m = 0) ∧ (armRep m = 1 ↔ m = 1) := by
  unfold armRep
  split <;> omega

theorem same_book {i j k : ℕ} (hp : 0 < i+j+k) (he : (i+j+k) % 2 = 0) :
    ∃ z, check (same (armRep i) (armRep j) (armRep k)) (armRep j) z = true := by
  have := rep_rules i
  have := rep_rules j
  have := rep_rules k
  exact ⟨_,same_check _ (armRep_lt i) _ (armRep_lt j) _ (armRep_lt k) (by omega)⟩

theorem apart_book {i j k l : ℕ} (hp : 3 ≤ i+j) (he : (i+j) % 2 = 1)
    (hp' : 3 ≤ k+l) (he' : (k+l) % 2 = 1) :
    ∃ z, check (apart (armRep i) (armRep j) (armRep k) (armRep l)) 2 z = true := by
  have := rep_rules i
  have := rep_rules j
  have := rep_rules k
  have := rep_rules l
  exact ⟨_,apart_check _ (armRep_lt i) _ (armRep_lt j) _ (armRep_lt k)
    _ (armRep_lt l) (by omega)⟩

theorem width_one {n : ℕ} (hn : armRep n = 1) : n = 1 := (rep_rules n).2.2.mp hn

end Chroma.Oct.Theta
end

/- PairGlue -/
section
/-! Splitting and rejoining two marked ports across a bridge.
At a repeated port one mark becomes the restored edge. -/
namespace Chroma.Oct
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {x y a b : V}

private theorem two_near (h : G.Bridge S x y) (ha : a ∈ S) (hd : (G.nb a).card ≤ 2) :
    Two (G.restrict S) a x := by
  refine ⟨mem_inter.mpr ⟨h.sub ha, ha⟩, mem_inter.mpr ⟨h.sub h.src, h.src⟩,
    (card_le_card (G.restrict_sub S a)).trans hd, h.port, ?_⟩
  rintro rfl
  rw [h.nb_card] at hd
  omega

theorem bridge_two (h : G.Bridge S x y) (hp : Two G a b) (ha : a ∈ S)
    (hb : b ∈ G.verts \ S) :
    Two (G.restrict S) a x ∧ Two (G.restrict (G.verts \ S)) y b := by
  obtain ⟨hv, hw, dv, dw, he⟩ := two_near h.swap hb hp.2.2.2.1
  refine ⟨two_near h ha hp.2.2.1, hw, hv, dw, dv, fun e => ?_⟩
  rw [e]
  exact he e.symm

private theorem across_reverse {c : V → Hue} {p q : Hue} (h : Both G a b c p q) :
    Both G b a c q p := by
  refine ⟨h.1, fun z hz hzb hza => h.2.1 z hz hza hzb, ?_⟩
  have ht := h.2.2
  by_cases e : a = b
  · subst b
    rw [ite_eq_left rfl] at ht ⊢
    refine ⟨ht.2.1, ht.1, ?_⟩
    have hqp : ({q,p} : Finset Hue) = {p,q} := by
      ext t
      simp only [mem_insert, mem_singleton, or_comm]
    rw [insert_comm q p, hqp]
    exact ht.2.2
  · rw [ite_eq_right e] at ht
    rw [ite_eq_right (Ne.symm e)]
    exact ht.symm

private theorem across_shore {c f : V → Hue} {p : Hue}
    (h : G.Bridge S x y) (ha : a ∈ S) (hd : (G.nb a).card ≤ 2)
    (hc : ∀ z ∈ S, c z = f z) (hf : Both (G.restrict S) a x f p (c y)) :
    (∀ u ∈ S, ∀ z ∈ G.nb u, c u ≠ c z) ∧ G.Front c a p ∧
      ∀ u ∈ S, u ≠ a → G.Local c u := by
  have hi (u : V) : ((G.restrict S).nb u).image c = ((G.restrict S).nb u).image f :=
    image_congr fun z hz => hc z (G.restrict_mem.mp hz).2.2
  have hx : (G.nb x).image c = insert (c y) (((G.restrict S).nb x).image f) := by
    rw [h.nb_eq, image_insert, hi]
  have ht := hf.2.2
  have hp : G.Front c a p ∧ f x ≠ c y ∧ (x ≠ a → G.Local c x) := by
    by_cases e : a = x
    · subst a
      rw [ite_eq_left rfl] at ht
      refine ⟨?_, ht.2.1, fun hn => (hn rfl).elim⟩
      unfold Frame.Front
      rw [hc x h.src, hx, h.nb_card]
      rw [h.nb_card] at hd
      refine ⟨ht.1, ?_⟩
      have hd' := ht.2.2
      by_cases h1 : ((G.restrict S).nb x).card = 1
      · rw [ite_eq_left h1] at hd'
        rw [ite_eq_left (show ((G.restrict S).nb x).card + 1 = 2 by omega)]
        exact hd'
      · have h0 : (G.restrict S).nb x = ∅ := card_eq_zero.mp (by omega)
        rw [ite_eq_right h1] at hd'
        rw [ite_eq_right (show ((G.restrict S).nb x).card + 1 ≠ 2 by omega),
          h0, image_empty, insert_comm p topHue]
        exact hd'
    · rw [ite_eq_right e] at ht
      refine ⟨?_, ht.2.1, fun _ => ?_⟩
      · unfold Frame.Front
        rw [h.nb_else ha e, hi, hc a ha]
        exact ht.1
      · have he : (G.nb x).card = 3 ↔ ((G.restrict S).nb x).card = 2 := by
          rw [h.nb_card]
          omega
        unfold Frame.Local
        simp only [he]
        rw [hx, hc x h.src, insert_comm topHue]
        exact ht.2.2
  refine ⟨?_, hp.1, ?_⟩
  · intro u hu z hz
    by_cases hs : z ∈ S
    · rw [hc u hu, hc z hs]
      exact hf.1 (G.restrict_mem.mpr ⟨hu, hz, hs⟩)
    · obtain ⟨hu', hz'⟩ := h.only hu hs hz
      rw [hu', hz', hc x h.src]
      exact hp.2.1
  · intro u hu hn
    by_cases he : u = x
    · subst u
      exact hp.2.2 hn
    · unfold Frame.Local
      rw [h.nb_else hu he, hi, hc u hu]
      exact hf.2.1 u (mem_inter.mpr ⟨h.sub hu, hu⟩) hn he

/-- The shared state is reversed at the far end of the restored edge. -/
theorem bridge_link (h : G.Bridge S x y) (hp : Two G a b) (ha : a ∈ S)
    (hb : b ∈ G.verts \ S) :
    Includes (Panel G a b)
      (Link (Panel (G.restrict S) a x) (Panel (G.restrict (G.verts \ S)) y b)) := by
  rintro l r ⟨u, ⟨f, hf, hx, hf'⟩, ⟨g, hy, hg, hg'⟩⟩
  let c := fun z => if z ∈ S then f z else g z
  have hl : ∀ z ∈ S, c z = f z := fun z hz => ite_eq_left hz
  have hr : ∀ z ∈ G.verts \ S, c z = g z := fun z hz => ite_eq_right (mem_sdiff.mp hz).2
  have left := across_shore (p := l.2) h ha hp.2.2.1 hl (by rw [hr y h.dst, hy]; exact hf')
  have right := across_shore (p := r.2) h.swap hb hp.2.2.2.1 hr (by
    rw [hl x h.src, hx]
    exact across_reverse hg')
  refine ⟨c, (hl a ha).trans hf, (hr b hb).trans hg, ?_, ?_, ?_⟩
  · intro v w hw
    by_cases hv : v ∈ S
    · exact left.1 v hv w hw
    · exact right.1 v (mem_sdiff.mpr ⟨G.src hw, hv⟩) w hw
  · intro v hv hn hm
    by_cases hs : v ∈ S
    · exact left.2.2 v hs hn
    · exact right.2.2 v (mem_sdiff.mpr ⟨hv, hs⟩) hm
  · have hab : a ≠ b := fun e => (mem_sdiff.mp hb).2 (e ▸ ha)
    rw [ite_eq_right hab]
    exact ⟨left.2.1, right.2.1⟩

end Chroma.Oct
end

/- PairKeep -/
section
/-! A side branch of the path between two specified ports can be attached
without changing either ordered pair of colours. The two ports can coincide. -/
namespace Chroma.Oct
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {x y a b z : V} {c : V → Hue} {p q : Hue}

theorem keep_two (h : G.Bridge S x y) (hp : Two G a b) (ha : a ∈ S) (hb : b ∈ S) :
    Two (G.restrict S) a b := by
  have hd (u : V) := card_le_card (G.restrict_sub S u)
  rw [Two, G.restrict_verts h.sub]
  exact ⟨ha, hb, (hd a).trans hp.2.2.1, (hd b).trans hp.2.2.2.1,
    fun e => (hd a).trans (hp.2.2.2.2 e)⟩

namespace Keep

/- The number of ordinary neighbour slots counts ports with multiplicity,
whereas the set of prescribed colours forgets multiplicity. -/
private def slots (a b z : V) : ℕ :=
  if z = a then (if z = b then 1 else 2) else (if z = b then 2 else 3)

private def fixed (a b z : V) (p q : Hue) : Finset Hue :=
  if z = a then (if z = b then {p,q} else {p}) else (if z = b then {q} else ∅)

private def marks (G : Frame V) (z : V) (k : ℕ) (T : Finset Hue) : Finset Hue :=
  if (G.nb z).card = k then T else insert topHue T

private def ready (G : Frame V) (c : V → Hue) (z : V) (k : ℕ) (T : Finset Hue) : Prop :=
  c z ∉ marks G z k T ∧ (marks G z k T ∪ (G.nb z).image c).card = 2

omit [DecidableEq V] in
private theorem ordinary :
    ready G c z 3 ∅ ↔ G.Local c z := by
  by_cases h : (G.nb z).card = 3 <;> simp [ready, marks, Frame.Local, h]

omit [DecidableEq V] in
private theorem single :
    ready G c z 2 {p} ↔ G.Front c z p := by
  by_cases h : (G.nb z).card = 2
  · simp [ready, marks, Frame.Front, h]
  · simp only [ready, marks, Frame.Front, ite_eq_right h, mem_insert, mem_singleton,
      not_or, insert_union, singleton_union, insert_comm topHue p, and_assoc]
    exact and_left_comm

omit [DecidableEq V] in
private theorem double (h : (G.nb z).card ≤ 1) :
    ready G c z 1 {p,q} ↔
      c z ≠ p ∧ c z ≠ q ∧
      (if (G.nb z).card = 1 then (insert p (insert q ((G.nb z).image c))).card = 2
       else c z ≠ topHue ∧ ({topHue,p,q} : Finset Hue).card = 2) := by
  by_cases hd : (G.nb z).card = 1
  · simp [ready, marks, hd, insert_union, singleton_union, and_assoc]
  · have he : G.nb z = ∅ := card_eq_zero.mp (by omega)
    simp [ready, marks, he, and_assoc, and_comm]

private theorem criteria (hp : Two G a b) :
    Both G a b c p q ↔ G.Proper c ∧ ∀ z ∈ G.verts,
      ready G c z (slots a b z) (fixed a b z p q) := by
  constructor
  · rintro ⟨hc, hl, hr⟩
    refine ⟨hc, fun z hz => ?_⟩
    by_cases hza : z = a
    · subst z
      by_cases e : a = b
      · rw [ite_eq_left e] at hr
        simpa only [slots, fixed, ite_true, ite_eq_left e] using
          (double (hp.2.2.2.2 e)).mpr hr
      · rw [ite_eq_right e] at hr
        simpa only [slots, fixed, ite_true, ite_eq_right e] using single.mpr hr.1
    · by_cases hzb : z = b
      · subst z
        rw [ite_eq_right (Ne.symm hza)] at hr
        simpa only [slots, fixed, ite_eq_right hza, ite_true] using single.mpr hr.2
      · simpa only [slots, fixed, ite_eq_right hza, ite_eq_right hzb] using
          ordinary.mpr (hl z hz hza hzb)
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_, ?_⟩
    · intro z hz hza hzb
      apply ordinary.mp
      simpa only [slots, fixed, ite_eq_right hza, ite_eq_right hzb] using h z hz
    · by_cases e : a = b
      · rw [ite_eq_left e]
        apply (double (hp.2.2.2.2 e)).mp
        simpa only [slots, fixed, ite_true, ite_eq_left e] using h a hp.1
      · rw [ite_eq_right e]
        constructor
        · apply single.mp
          simpa only [slots, fixed, ite_true, ite_eq_right e] using h a hp.1
        · apply single.mp
          simpa only [slots, fixed, ite_eq_right (Ne.symm e), ite_true] using h b hp.2.1

private theorem degree (hp : Two G a b) (z : V) : (G.nb z).card ≤ slots a b z := by
  by_cases hza : z = a
  · subst z
    by_cases e : a = b
    · simpa only [slots, ite_true, ite_eq_left e] using hp.2.2.2.2 e
    · simpa only [slots, ite_true, ite_eq_right e] using hp.2.2.1
  · by_cases hzb : z = b
    · subst z
      simpa only [slots, ite_eq_right hza, ite_true] using hp.2.2.2.1
    · simpa only [slots, ite_eq_right hza, ite_eq_right hzb] using G.bound z

/- If infinity is already present, use the other colour. Otherwise the
remaining colours form a singleton, and at most three colours are forbidden. -/
private theorem replace_mark {T : Finset Hue} {r : Hue} (hr : r ∉ T)
    (ht : (insert topHue T).card = 2) :
    ∃ s, s ≠ topHue ∧ r ≠ s ∧ (insert s T).card = 2 := by
  by_cases h : topHue ∈ T
  · rw [insert_eq_of_mem h] at ht
    obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (T.erase topHue).card by
      rw [card_erase_of_mem h, ht]; decide)
    obtain ⟨hs',hsT⟩ := mem_erase.mp hs
    exact ⟨s, hs', fun e => hr (e.symm ▸ hsT), by rw [insert_eq_of_mem hsT, ht]⟩
  · let A := insert r (insert topHue T)
    have ha : A.card ≤ 3 := (card_insert_le _ _).trans (by rw [ht])
    obtain ⟨s,hs⟩ := card_pos.mp (show 0 < ((univ : Finset Hue) \ A).card by
      rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
      omega)
    have hsA := (mem_sdiff.mp hs).2
    simp only [A, mem_insert, not_or] at hsA
    rw [card_insert_of_notMem h] at ht
    exact ⟨s, hsA.2.1, Ne.symm hsA.1, by rw [card_insert_of_notMem hsA.2.2, ht]⟩

private theorem image_eq {d : V → Hue} (hd : ∀ u ∈ S, d u = c u) (G : Frame V) (v : V) :
    ((G.restrict S).nb v).image d = ((G.restrict S).nb v).image c :=
  image_congr fun u hu => hd u (G.restrict_mem.mp hu).2.2

private theorem restore {k : ℕ} {T : Finset Hue} (h : G.Bridge S x y)
    (live : (G.restrict (G.verts \ S)).Live y) (hc : (G.restrict S).Proper c)
    (hx : ready (G.restrict S) c x k T) (hk : (G.nb x).card ≤ k) :
    ∃ d, (∀ u ∈ S, d u = c u) ∧ G.Proper d ∧ ready G d x k T ∧
      ∀ u ∈ G.verts \ S, G.Local d u := by
  have hmark : marks (G.restrict S) x k T = insert topHue (marks G x k T) := by
    have hn : ((G.restrict S).nb x).card ≠ k := by have := h.nb_card; omega
    unfold marks
    rw [ite_eq_right hn]
    split <;> simp only [insert_idem]
  rw [ready, hmark, insert_union] at hx
  have hn := not_or.mp (mt mem_insert.mpr hx.1)
  obtain ⟨s,hs,hsx,hcard⟩ := replace_mark
    (fun he => (mem_union.mp he).elim hn.2 (hc.notMem_image x)) hx.2
  obtain ⟨f,hf,hy⟩ := live.retarget hn.1 hs hsx
  obtain ⟨d,hd,he,hp,hl⟩ := h.attach hc hf
  refine ⟨d,hd,hp,⟨by rw [hd x h.src]; exact hn.2, ?_⟩,hl⟩
  rw [h.nb_eq, image_insert, image_eq hd, he, union_insert]
  rcases hy with e|e
  · rw [e, hx.2]
  · rw [e, hcard]

private theorem away {k : ℕ} {T : Finset Hue} {d : V → Hue} (h : G.Bridge S x y)
    (hd : ∀ u ∈ S, d u = c u) (hz : z ∈ S) (hne : z ≠ x)
    (hr : ready (G.restrict S) c z k T) : ready G d z k T := by
  unfold ready marks
  rw [h.nb_else hz hne, image_eq hd, hd z hz]
  exact hr

end Keep

/-- Restoring a live branch while leaving both port states unchanged. -/
theorem bridge_keep (h : G.Bridge S x y) (hp : Two G a b) (ha : a ∈ S) (hb : b ∈ S)
    (live : (G.restrict (G.verts \ S)).Live y) :
    Includes (Panel G a b) (Panel (G.restrict S) a b) := by
  rintro u v ⟨c,hca,hcb,hh⟩
  obtain ⟨hc,hr⟩ := (Keep.criteria (keep_two h hp ha hb)).mp hh
  rw [G.restrict_verts h.sub] at hr
  obtain ⟨d,hd,hdp,hx,hl⟩ := Keep.restore h live hc (hr x h.src) (Keep.degree hp x)
  refine ⟨d,(hd a ha).trans hca,(hd b hb).trans hcb,(Keep.criteria hp).mpr ⟨hdp,?_⟩⟩
  intro z hz
  by_cases hs : z ∈ S
  · by_cases he : z = x
    · subst z; exact hx
    · exact Keep.away h hd hs he (hr z hs)
  · have hza : z ≠ a := fun e => hs (e.symm ▸ ha)
    have hzb : z ≠ b := fun e => hs (e.symm ▸ hb)
    simpa only [Keep.slots, Keep.fixed, ite_eq_right hza, ite_eq_right hzb] using
      Keep.ordinary.mpr (hl z (mem_sdiff.mpr ⟨hz, hs⟩))

end Chroma.Oct
end

/- PairRing -/
section
namespace Chroma.Oct

variable {V : Type} [DecidableEq V] {G : Frame V} {a b : V}

/-- The two arcs account for all vertices except the ports. Their shorter
interior list detects adjacency or gives a common neighbour. -/
theorem ring_pair_size (p : G.OddRing) (h : Two G a b) :
    ∃ i j, G.verts.card = i + j + 2 ∧ (i + j) % 2 = 1 ∧
      Includes (Panel G a b) (Bend i j) ∧
      (min i j = 0 → b ∈ G.nb a) ∧
      (min i j = 1 → ∃ x ∈ G.nb a, b ∈ G.nb x) := by
  have hab : a ≠ b := by
    intro e
    have ha := h.2.2.2.2 e
    rw [p.degree h.1] at ha
    omega
  obtain ⟨t,pt,ct,ot⟩ := p
  obtain ⟨l,r,q,n⟩ := pt.arcs ct h.1 h.2.1 hab
  obtain ⟨u,pu,hu⟩ : ∃ u, G.Line b a u ∧ min l.length r.length = u.length := by
    rcases le_total l.length r.length with e | e
    · exact ⟨l,q.left,min_eq_left e⟩
    · exact ⟨r,q.right,min_eq_right e⟩
  refine ⟨l.length,r.length,?_,?_,?_,?_,?_⟩
  · rw [← ct,List.toFinset_card_of_nodup pt.nodup,n]
  · rw [Nat.odd_iff] at ot
    omega
  · rintro x y ⟨hx,hy,A,B,C,D,hl,hr,hs,ht⟩
    obtain ⟨f,hf,fa,fb⟩ := q.paint hl hr hx hy hs ht
    refine ⟨f,fa,fb,hf.proper,hf.rest,?_⟩
    rw [ite_eq_right hab]
    exact ⟨hf.left,hf.right⟩
  · rw [hu]
    intro hz
    rw [List.length_eq_zero_iff.mp hz] at pu
    exact pu
  · rw [hu]
    intro ho
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp ho
    exact ⟨x,pu.head_mem,pu.2.2.2⟩

theorem ring_pair (p : G.OddRing) (h : Two G a b) :
    ∃ i j, (i + j) % 2 = 1 ∧ Includes (Panel G a b) (Bend i j) ∧
      (min i j = 0 → b ∈ G.nb a) ∧
      (min i j = 1 → ∃ x ∈ G.nb a, b ∈ G.nb x) := by
  obtain ⟨i,j,_,q⟩ := ring_pair_size p h
  exact ⟨i,j,q⟩

end Chroma.Oct
end

/- OctSpine -/
section
namespace Chroma.Oct
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S T : Finset V}
    {a b x y z w : V} {i j : Bool} {R : Rel}

def Pending (G : Frame V) (a x : V) (i : Bool) : Prop :=
  if i then G.Block {a} ∧ x ∈ G.nb a else a = x

def Rich (R : Rel) : Prop :=
  Includes R (Bend 0 1) ∧ ∀ i j, Good (Ends i j R)

def Track (G : Frame V) (x y : V) (R : Rel) : Prop :=
  Rich R ∨
  ∃ m n : ℕ, R = Bend m n ∧ (m+n) % 2 = 1 ∧
    ∃ T, G.Block T ∧ (G.restrict T).OddRing ∧ x ∈ T ∧ y ∈ T ∧ x ≠ y ∧
      T.card = m+n+2 ∧ (min m n = 0 → y ∈ G.nb x) ∧
      (min m n = 1 → ∃ u ∈ G.nb x, y ∈ G.nb u)

def Spine (G : Frame V) (a b : V) : Prop :=
  (a = b ∧ G.Block {a} ∧ Includes (Panel G a b) Dot) ∨
  ∃ i j x y R, Pending G a x i ∧ Pending G b y j ∧ Track G x y R ∧
    Includes (Panel G a b) (Ends i j R)

def Plain (G : Frame V) : Prop :=
  ∀ T, G.Block T → T.card = 1 ∨ (G.restrict T).OddRing

theorem Plain.left (h : Plain G) (d : G.Bridge S x y) : Plain (G.restrict S) := by
  intro T t
  have sub := t.2.1
  rw [G.restrict_verts d.sub] at sub
  rw [G.restrict_restrict sub]
  exact h _ (d.block_of_left t)

theorem Pending.left (p : Pending (G.restrict S) a x i) (d : G.Bridge S z w) :
    Pending G a x i := by
  cases i
  · exact p
  change (G.restrict S).Block {a} ∧ x ∈ (G.restrict S).nb a at p
  exact ⟨d.block_of_left p.1,G.restrict_sub S a p.2⟩

theorem Track.left (p : Track (G.restrict S) x y R) (d : G.Bridge S z w) :
    Track G x y R := by
  rcases p with r|⟨m,n,rfl,odd,T,t,ht,v,u,ne,k,adj,two⟩
  · exact .inl r
  have sub := t.2.1
  rw [G.restrict_verts d.sub] at sub
  rw [G.restrict_restrict sub] at ht
  refine .inr ⟨m,n,rfl,odd,T,d.block_of_left t,ht,v,u,ne,k,fun e =>
    G.restrict_sub S x (adj e),?_⟩
  intro e
  obtain ⟨q,h,g⟩ := two e
  exact ⟨q,G.restrict_sub S x h,G.restrict_sub S q g⟩

theorem dot_of_one (n : G.verts = {a}) : Includes (Panel G a a) Dot := by
  have e : ∀ x, G.nb x = ∅ := by
    intro x
    apply eq_empty_iff_forall_notMem.mpr
    intro y h
    have hx := G.src h
    have hy := G.sub h
    rw [n,mem_singleton] at hx hy
    exact G.ne h (hx.trans hy.symm)
  rintro x y ⟨eq,hx,hp,hq,hc⟩
  refine ⟨fun _ => x.1,rfl,eq,?_,?_,?_⟩
  · intro u v ed
    rw [e] at ed
    contradiction
  · intro v hv hn
    exact (hn (by simpa [n] using hv)).elim
  rw [ite_eq_left rfl,e,card_empty,ite_eq_right (by decide : (0:ℕ) ≠ 1)]
  exact ⟨hp,eq.symm ▸ hq,hx,hc⟩

theorem Spine.whole (p : Plain G) (hl : G.Linked 2) (h : Two G a b) : Spine G a b := by
  have t := hl.whole_block ⟨_,h.1⟩
  rcases p _ t with q|ring
  · have eq := card_le_one_iff.mp q.le h.1 h.2.1
    subst b
    have hv := eq_of_subset_of_card_le (singleton_subset_iff.mpr h.1)
      (show G.verts.card ≤ ({a} : Finset V).card by rw [q,card_singleton])
    exact .inl ⟨rfl,hv.symm ▸ t,dot_of_one hv.symm⟩
  rw [G.restrict_self] at ring
  obtain ⟨m,n,k,odd,cp,adj,two⟩ := ring_pair_size ring h
  have ne : a ≠ b := by
    intro e
    have h' := h.2.2.2.2 e
    rw [ring.degree h.1] at h'
    omega
  exact .inr ⟨false,false,a,b,Bend m n,rfl,rfl,
    .inr ⟨m,n,rfl,odd,G.verts,t,by rwa [G.restrict_self],h.1,h.2.1,ne,k,adj,two⟩,cp⟩

theorem no_dot_bridge (d : G.Bridge S x y) (hl : G.Linked 1) (hs : G.Shade)
    (hb : ¬ G.Filled) (tx : G.Block {x}) (ty : G.Block {y}) : False := by
  have ne : ({x} : Finset V) ≠ {y} := fun e => G.ne d.edge (singleton_inj.mp e)
  exact Frame.no_single_ring G y (hs.odd_neighbor hl hb tx ty ne (mem_singleton_self x)
    (mem_singleton_self y) d.edge (Frame.no_single_ring G x))

end Chroma.Oct
end

/- OctConnect -/
section
namespace Chroma.Oct
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
    {a b x y z w : V} {i j : Bool} {R : Rel}

theorem Track.o (t : Track G x y R) : Includes R O := by
  rcases t with r|⟨m,n,rfl,odd,_⟩
  · exact r.1
  exact bend_includes_O odd

theorem Pending.dot (p : Pending G a x true) : G.Block {a} :=
  (show G.Block {a} ∧ x ∈ G.nb a from p).1

theorem Pending.stop (p : Pending G a x false) : a = x := p

theorem Spine.keep (d : G.Bridge S x y) (hl : G.Linked 1) (hs : G.Shade)
    (hp : Two G a b) (ha : a ∈ S) (hb : b ∈ S) (q : Spine (G.restrict S) a b) :
    Spine G a b := by
  have h := bridge_keep d hp ha hb (d.swap.live_of_blocks hl hs.live)
  rcases q with ⟨e,t,c⟩|⟨l,r,u,v,L,i,j,g,c⟩
  · exact .inl ⟨e,d.block_of_left t,h.trans c⟩
  exact .inr ⟨l,r,u,v,L,i.left d,j.left d,g.left d,h.trans c⟩

theorem Spine.across (d : G.Bridge S x y) (hl : G.Linked 1) (hs : G.Shade)
    (nb : ¬ G.Filled) (hp : Two G a b) (ha : a ∈ S) (hb : b ∈ G.verts \ S)
    (q : Spine (G.restrict S) a x) (t : Spine (G.restrict (G.verts \ S)) y b) :
    Spine G a b := by
  have inc := bridge_link d hp ha hb
  have ban := no_dot_bridge d hl hs nb
  right
  rcases q with ⟨rfl,xa,lp⟩|⟨i,j,u,v,L,h₁,h₂,o,lp⟩
  · have ax := d.block_of_left xa
    rcases t with ⟨_,yb,_⟩|⟨k,l,w,z,R,h₃,h₄,d₂,rp⟩
    · exact (ban ax (d.swap.block_of_left yb)).elim
    have by' := h₃.left d.swap
    cases k
    · have ex := by'.stop
      subst w
      refine ⟨true,l,y,z,R,⟨ax,d.edge⟩,h₄.left d.swap,d₂.left d.swap,?_⟩
      have he := inc.trans (lp.link rp)
      cases l <;> simpa only [Ends,Bool.false_eq_true,↓reduceIte,link_assoc] using he
    exact (ban ax by'.dot).elim
  have tx := h₂.left d
  rcases t with ⟨rfl,yb,rp⟩|⟨k,l,w,z,R,h₃,h₄,d₂,rp⟩
  · have by' := d.swap.block_of_left yb
    cases j
    · have e := tx.stop
      subst v
      exact ⟨i,true,u,x,L,h₁.left d,⟨by',G.symm d.edge⟩,o.left d,inc.trans (lp.link rp)⟩
    exact (ban tx.dot by').elim
  have by' := h₃.left d.swap
  have he := inc.trans ((lp.trans (o.o.ends i j)).link (rp.trans (d₂.o.ends k l)))
  cases j <;> cases k
  · refine ⟨i,l,u,z,Link O O,h₁.left d,h₄.left d.swap,
      .inl ⟨link_O_includes_O,good_link_O⟩,?_⟩
    cases i <;> cases l <;> simpa only [Ends,Bool.false_eq_true,↓reduceIte,link_assoc] using he
  · refine ⟨i,l,u,z,Link (Link O Dot) O,h₁.left d,h₄.left d.swap,
      .inl ⟨link_dot_O_includes_O,good_link_dot_O⟩,?_⟩
    cases i <;> cases l <;> simpa only [Ends,Bool.false_eq_true,↓reduceIte,link_assoc] using he
  · refine ⟨i,l,u,z,Link (Link O Dot) O,h₁.left d,h₄.left d.swap,
      .inl ⟨link_dot_O_includes_O,good_link_dot_O⟩,?_⟩
    cases i <;> cases l <;> simpa only [Ends,Bool.false_eq_true,↓reduceIte,link_assoc] using he
  exact (ban tx.dot by'.dot).elim

end Chroma.Oct
end

/- OctRoute -/
section
namespace Chroma.Oct
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {a b x y : V}

private def Stable (G : Frame V) : Prop :=
  G.Shade → ¬ G.Filled → Plain G → ∀ a b : V, Two G a b → Spine G a b

private theorem merge_stable (hl : G.Linked 1) (d : G.Bridge S x y)
    (l : Stable (G.restrict S)) (r : Stable (G.restrict (G.verts \ S))) : Stable G := by
  intro s h p a b t
  have one := l (s.restrict d.sub) (d.not_filled hl s.live h) (p.left d)
  have two := r (s.restrict sdiff_subset) (d.swap.not_filled hl s.live h) (p.left d.swap)
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · exact Spine.keep d hl s t ha hb (one a b (keep_two d t ha hb))
    have hb' := mem_sdiff.mpr ⟨t.2.1,hb⟩
    obtain ⟨u,v⟩ := bridge_two d t ha hb'
    exact Spine.across d hl s h t ha hb' (one a x u) (two y b v)
  have ha' := mem_sdiff.mpr ⟨t.1,ha⟩
  by_cases hb : b ∈ S
  · have hb' : b ∈ G.verts \ (G.verts \ S) := by rwa [d.compl_compl]
    obtain ⟨u,v⟩ := bridge_two d.swap t ha' hb'
    refine Spine.across d.swap hl s h t ha' hb' (two a y u) ?_
    rw [d.compl_compl] at v ⊢
    exact one x b v
  have hb' := mem_sdiff.mpr ⟨t.2.1,hb⟩
  exact Spine.keep d.swap hl s t ha' hb' (two a b (keep_two d.swap t ha' hb'))

theorem spine (hl : G.Linked 1) (s : G.Shade) (h : ¬ G.Filled) (p : Plain G)
    (t : Two G a b) : Spine G a b := by
  have all_good : Stable G := hl.bridge_induction
    (fun _ hd _ _ plain _ _ pair => Spine.whole plain hd pair)
    (fun _ _ _ _ hc d => merge_stable hc d)
  exact all_good s h p _ _ t

def Rare (G : Frame V) (a b : V) : Prop :=
  (∃ T, G.Block T ∧ (G.restrict T).OddRing ∧ a ∈ T ∧ b ∈ T ∧ b ∈ G.nb a) ∨
    (G.Block {a} ∧ G.Block {b} ∧ ∃ x ∈ G.nb a, ∃ y ∈ G.nb b, y ∈ G.nb x ∧
      ∃ T, G.Block T ∧ (G.restrict T).OddRing ∧ x ∈ T ∧ y ∈ T)

/-- Two marked contacts on a connected graph of singleton and odd-ring
blocks have an equal incoming colour and two compatible outgoing colours,
unless they occupy adjacent positions on the very same ring, either
directly or both one edge away. -/
theorem two_contacts (hl : G.Linked 1) (s : G.Shade) (h : ¬ G.Filled)
    (p : Plain G) (t : Two G a b) (ne : a ≠ b)
    (sep : Disjoint (G.nb a) (G.nb b)) : Good (Panel G a b) ∨ Rare G a b := by
  rcases spine hl s h p t with ⟨eq,_⟩|⟨i,j,x,y,R,l,r,q,inc⟩
  · exact (ne eq).elim
  by_cases hg : Good (Ends i j R)
  · exact .inl (inc.good hg)
  right
  rcases q with rich|⟨m,n,rfl,odd,T,bk,c,xt,yt,_,_,adj,two⟩
  · exact (hg (rich.2 i j)).elim
  rcases bend_bad odd hg with zero|⟨rfl,rfl,one⟩
  · have xy := adj zero
    cases i <;> cases j
    · rw [l.stop,r.stop]
      exact .inl ⟨T,bk,c,xt,yt,xy⟩
    · have e := (show G.Block {b} ∧ y ∈ G.nb b from r).2
      exact (disjoint_left.mp sep (by rw [l.stop]; exact xy) e).elim
    · have e := (show G.Block {a} ∧ x ∈ G.nb a from l).2
      exact (disjoint_left.mp sep e (by rw [r.stop]; exact G.symm xy)).elim
    exact .inr ⟨l.dot,r.dot,x,(show G.Block {a} ∧ x ∈ G.nb a from l).2,
      y,(show G.Block {b} ∧ y ∈ G.nb b from r).2,xy,T,bk,c,xt,yt⟩
  obtain ⟨z,hz,hz'⟩ := two one
  rw [l.stop,r.stop] at sep
  exact (disjoint_left.mp sep hz (G.symm hz')).elim

end Chroma.Oct
end

/- OctFan -/
section
namespace Chroma.Oct
open Finset
variable {V : Type} [DecidableEq V]

def room (q : ℕ) (h : Bool) := q + if h then 2 else 0

def knee (q : ℕ) (h : Bool) := if h then q else 0

def hubRows (q : ℕ) (h : Bool) : Table :=
  (List.range (room q h)).map fun i =>
    if i < q then [behind q i, OS.roll q i] ++ (if h && i < 2 then [q+i] else [])
    else [i-q]

def hubSet (q : ℕ) (h : Bool) (v : ℕ → V) := (range (room q h)).image v

structure Hub (W : Frame V) (a b : V) (q : ℕ) (h : Bool) (v : ℕ → V) : Prop where
  size : 3 ≤ q
  odd : q % 2 = 1
  left : v (knee q h) = a
  right : v (knee q h + 1) = b
  sub : hubSet q h v ⊆ W.verts
  model : (W.restrict (hubSet q h v)).Models (hubRows q h) v
  exit : ∀ i < room q h, ∀ x ∈ W.nb (v i), x ∉ hubSet q h v →
      ∃ T, W.Bridge T x (v i) ∧ Disjoint T (hubSet q h v)

structure Spread (W : Frame V) (a b : V) (q : ℕ) (h : Bool) (v r : ℕ → V)
    (U : ℕ → Finset V) : Prop extends Hub W a b q h v where
  off : ∀ i < room q h, Disjoint (U i) (hubSet q h v)
  sep : ∀ i < room q h, ∀ j < room q h, i ≠ j → Disjoint (U i) (U j)
  cover : W.verts = hubSet q h v ∪ (range (room q h)).biUnion U
  side : ∀ i < room q h,
    (U i = ∅ ∧ W.nb (v i) ⊆ hubSet q h v) ∨ W.Bridge (U i) (r i) (v i)
  cost : W.holes = room q h + ∑ i ∈ range (room q h), ((W.restrict (U i)).holes - 2)

end Chroma.Oct
end

/- OctPlain -/
section
/-! A theta block consumes twelve exits. If precisely twelve are
available, both nontrivial arms have width six and there is no bridge. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T : Finset V}

private theorem Arm.six_of_width_four {x y : V} {l : List V} (q : G.Arm x y l)
    (hy : y ∈ G.nb x) (he : l.length = 4) : G.HasCircuit 6 := by
  obtain _|⟨a,l⟩ := l
  · simp at he
  obtain _|⟨b,l⟩ := l
  · simp at he
  obtain _|⟨c,l⟩ := l
  · simp at he
  obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp
    (show l.length = 1 by simpa only [List.length_cons, Nat.succ.injEq] using he)
  let s := [x,a,b,c,d,y]
  have hp := q.line
  rw [Line,Line,Line,Line,Line] at hp
  refine ⟨fun i => s.getD i x,by decide,?_,?_⟩
  · intro i hi j hj e
    change s.getD i x = s.getD j x at e
    rw [List.getD_eq_getElem _ _ (show i < s.length from mem_range.mp hi),
      List.getD_eq_getElem _ _ (show j < s.length from mem_range.mp hj)] at e
    exact q.2.2.1.getElem_inj_iff.mp e
  · intro i hi
    interval_cases i
    · exact hp.1
    · exact hp.2.2.2.1
    · exact hp.2.2.2.2.2.2.1
    · exact hp.2.2.2.2.2.2.2.2.2.1
    · exact hp.2.2.2.2.2.2.2.2.2.2.2.2
    · exact G.symm hy

/-- The shorter nontrivial theta arm closes with the direct edge. -/
theorem Routes.theta_sides {R : G.Routes} (ht : R.Theta) (hl : G.Linked 2)
    (h4 : ¬ G.HasCircuit 4) (h6 : ¬ G.HasCircuit 6) :
    ∃ m n, G.holes = m + n ∧ G.verts.card = G.holes + 2 ∧ 6 ≤ m ∧ m ≤ n ∧
      m % 2 = 0 ∧ n % 2 = 0 ∧ (Short.thetaChart m n).Occurs R := by
  obtain ⟨m,n,he,hv,_,hle,hm,hn,hb,ho⟩ := Short.theta_data ht hl
  refine ⟨m,n,he,hv,?_,hle,hm,hn,ho⟩
  obtain ⟨v,p,ch⟩ := ho
  have hk : 1 < 3 * (Short.thetaChart m n).size := by change 1 < 6; decide
  have q := R.arm (ch.joint (i := 1/3) (by change 0 < 2; decide)) (ch.port_mem hk)
  have hw : R.width (v (1/3)) (p 1) = m := ch.width 1 hk
  have hs : m ≠ 4 := fun e =>
    h6 (q.six_of_width_four (R.theta_out ht (R.theta_pair ht q)).1 (hw.trans e))
  have := hb h4
  omega

/-- The cost includes one extra exit for each additional block. -/
theorem LongStage.theta_block (h : G.LongStage) (hs : S ⊂ G.verts)
    (hl : (G.restrict S).Linked 1) (hb : ¬ (G.restrict S).Filled)
    (ht : (G.restrict S).Block T)
    (hn : ¬ (T.card = 1 ∨ ((G.restrict S).restrict T).OddRing)) :
    12 ≤ (G.restrict S).boundary T ∧
    (G.restrict S).boundary T + (G.restrict S).blocks.card ≤ G.cross S + 1 ∧
      ∃ R : ((G.restrict S).restrict T).Routes, R.Theta := by
  rcases h.blocksThin hs hl hb T ht with he|he|⟨_,R,hr⟩
  · rw [(G.restrict S).restrict_verts ht.2.1] at he
    exact (hn (.inl he)).elim
  · exact (hn (.inr he)).elim
  obtain ⟨m,n,he,_,hm,hle,_⟩ := Routes.theta_sides hr ht.2.2.1
    (fun e => h.four_free e.lift_restrict.lift_restrict)
    (fun e => h.six_free e.lift_restrict.lift_restrict)
  rw [(G.restrict S).holes_restrict ht.2.1] at he
  have hk := (h.shade hs).p3.block_boundary_le hl ht
  rw [G.holes_restrict hs.1,h.cubic.boundary hs.1] at hk
  exact ⟨by omega,hk,R,hr⟩

theorem LongStage.plain_blocks (h : G.LongStage) (hs : S ⊂ G.verts)
    (hl : (G.restrict S).Linked 1) (hb : ¬ (G.restrict S).Filled) (hc : G.cross S < 12) :
    ∀ T, (G.restrict S).Block T → T.card = 1 ∨ ((G.restrict S).restrict T).OddRing := by
  intro T ht
  by_contra hn
  obtain ⟨hm,hu,_⟩ := h.theta_block hs hl hb ht hn
  have := card_pos.mpr (show (G.restrict S).blocks.Nonempty from ⟨T,mem_blocks.mpr ht⟩)
  omega

theorem LongStage.theta_only (h : G.LongStage) (hs : S ⊂ G.verts)
    (hl : (G.restrict S).Linked 1) (hb : ¬ (G.restrict S).Filled) (hc : G.cross S = 12)
    (hn : ¬ ∀ T, (G.restrict S).Block T → T.card = 1 ∨ ((G.restrict S).restrict T).OddRing) :
    (G.restrict S).Linked 2 ∧ ∃ R : (G.restrict S).Routes, R.Theta := by
  obtain ⟨T,hn⟩ := not_forall.mp hn
  obtain ⟨ht,hn⟩ := not_imp.mp hn
  obtain ⟨hm,hu,hr⟩ := h.theta_block hs hl hb ht hn
  have hv : T = (G.restrict S).verts := by
    have hv := (G.restrict S).blocks_cover
    have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_blocks.mpr ht))
      (by rw [card_singleton]; omega)
    rwa [← eq,singleton_biUnion,id_eq] at hv
  have hh := ht.2.2.1
  rw [hv,(G.restrict S).restrict_self] at hh hr
  exact ⟨hh,hr⟩

end Chroma.Frame
end

/- OctHubRows -/
section
namespace Chroma.Oct
open Finset

theorem hubRows_length (q : ℕ) (h : Bool) : (hubRows q h).length = room q h := by
  simp [hubRows]

theorem hubRows_core {q i : ℕ} {h : Bool} (hi : i < q) :
    typed (hubRows q h) i =
      insert (behind q i) (insert (OS.roll q i) (if h && i < 2 then {q+i} else ∅)) := by
  have hr : i < (hubRows q h).length := by rw [hubRows_length,room]; omega
  unfold typed
  rw [List.getElem?_eq_getElem hr]
  simp only [hubRows,List.getElem_map,List.getElem_range,Option.getD_some,ite_eq_left hi]
  split <;> simp

theorem hubRows_tip {q i : ℕ} (hi : i < 2) :
    typed (hubRows q true) (q+i) = {i} := by
  have hr : q+i < (hubRows q true).length := by
    rw [hubRows_length]
    change q+i < q+2
    omega
  unfold typed
  rw [List.getElem?_eq_getElem hr]
  simp [hubRows]

end Chroma.Oct
end

/- ThetaPair -/
section
/-! Two distinct contacts in a theta. With a direct edge between the
two joints, either the contacts split the same arm into three pieces,
or each of them splits one arm into two. -/
namespace Chroma.Oct
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {a b : V}

namespace Theta
variable {x y : V} {l r m n : List V}

private def Accept (G : Frame V) (a b : V) : Prop :=
  Includes (Panel G a b) (Bend 0 1) ∧
    ∀ i j, ¬ Good (Ends i j (Panel G a b)) →
      i = false ∧ j = false ∧ ∃ z ∈ G.nb a, b ∈ G.nb z

private theorem same_pair (ht : R.Theta) (hl : G.Linked 2) (h4 : ¬ G.HasCircuit 4)
    (h : Two G a b) (ne : a ≠ b) (p : G.Arm x y (l ++ a :: (m ++ b :: n))) :
    Accept G a b := by
  obtain ⟨r,sh,nr⟩ := other ht hl p (by simp)
  have he := R.theta_even ht p
  have hp := R.theta_arm ht h4 p
  simp only [List.length_append,List.length_cons] at he hp
  obtain ⟨z,hz⟩ := same_book (i := l.length) (j := m.length) (k := n.length)
    (by omega) (by omega)
  obtain ⟨inc,bad⟩ := result (same_sound h ne sh nr (R.theta_even ht sh.second)) ne hz
  refine ⟨inc,fun i j hg => ?_⟩
  obtain ⟨hi,hj,hm⟩ := bad i j hg
  have line : G.Line b a m := p.line.split_at.2.2.2.split_at.1
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (width_one hm)
  exact ⟨hi,hj,u,line.head_mem,line.2.2.2⟩

private theorem apart_pair (ht : R.Theta) (h4 : ¬ G.HasCircuit 4) (h : Two G a b)
    (ne : a ≠ b) (sh : Shape G x y (l ++ a :: m) (r ++ b :: n)) : Accept G a b := by
  have he := R.theta_even ht sh.first
  have hp := R.theta_arm ht h4 sh.first
  have he' := R.theta_even ht sh.second
  have hp' := R.theta_arm ht h4 sh.second
  simp only [List.length_append,List.length_cons] at he hp he' hp'
  obtain ⟨z,hz⟩ := apart_book (i := l.length) (j := m.length) (k := r.length)
    (l := n.length) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨inc,bad⟩ := result (apart_sound h ne sh) ne hz
  exact ⟨inc,fun i j hg => (absurd (bad i j hg).2.2 (by decide))⟩

private theorem solve (ht : R.Theta) (hl : G.Linked 2) (h4 : ¬ G.HasCircuit 4)
    (h : Two G a b) : Accept G a b := by
  have hn := three ht
  have ne : a ≠ b := by
    intro e
    have := h.2.2.2.2 e
    have := hl.degree (by omega) h.1
    omega
  have ha : a ∉ G.joints := fun e => by
    have := Frame.mem_joints.mp e
    have := h.2.2.1
    omega
  have hj := card_pos.mp (show 0 < G.joints.card by rw [ht.1]; decide)
  obtain ⟨x,y,s,p,ha⟩ := (Frame.joint_or_arm hl hn hj h.1).resolve_left ha
  obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
  by_cases hb : b ∈ u ++ a :: v
  · rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨l,m,rfl⟩ := List.append_of_mem hb
      have q := p.reverse
      simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append] at q
      exact same_pair ht hl h4 h ne q
    · obtain ⟨m,n,rfl⟩ := List.append_of_mem ((List.mem_cons.mp hb).resolve_left ne.symm)
      exact same_pair ht hl h4 h ne p
  obtain ⟨r,sh,_⟩ := other ht hl p (List.ne_nil_of_mem ha)
  have bx : b ≠ x := by rintro rfl; have := h.2.2.2.1; have := p.1; omega
  have by' : b ≠ y := by rintro rfl; have := h.2.2.2.1; have := p.2.1; omega
  obtain ⟨l,n,rfl⟩ := List.append_of_mem ((sh.cover b h.2.1 bx by').resolve_left hb)
  exact apart_pair ht h4 h ne sh

end Theta

/-- Every marked two-port theta contains the triangle relation. The only
possible failure, even after adding singleton ends, requires two direct
contacts with a common neighbour. -/
theorem theta_pair (ht : R.Theta) (hl : G.Linked 2) (h4 : ¬ G.HasCircuit 4)
    (h : Two G a b) :
    Includes (Panel G a b) (Bend 0 1) ∧
    ∀ i j, ¬ Good (Ends i j (Panel G a b)) →
      i = false ∧ j = false ∧ ∃ x ∈ G.nb a, b ∈ G.nb x :=
  Theta.solve ht hl h4 h

end Chroma.Oct
end

/- OctWhole -/
section
namespace Chroma.Oct.Whole
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S T : Finset V}
    {a b x y z w : V} {i j : Bool} {R : Rel}

def Holds (G : Frame V) (x y : V) (R : Rel) : Prop :=
  Includes R (Bend 0 1) ∧ ∀ i j, ¬ Good (Ends i j R) →
    i = false ∧ j = false ∧ ∃ u ∈ G.nb x, y ∈ G.nb u

def Track (G : Frame V) (x y : V) (R : Rel) : Prop :=
  Holds G x y R ∨
  ∃ m n : ℕ, R = Bend m n ∧ (m+n) % 2 = 1 ∧
    ∃ T, G.Block T ∧ (G.restrict T).OddRing ∧ x ∈ T ∧ y ∈ T ∧ x ≠ y ∧
      T.card = m+n+2 ∧ (min m n = 0 → y ∈ G.nb x) ∧
      (min m n = 1 → ∃ u ∈ G.nb x, y ∈ G.nb u)

def Spine (G : Frame V) (a b : V) : Prop :=
  (a = b ∧ G.Block {a} ∧ Includes (Panel G a b) Dot) ∨
  ∃ i j x y R, Pending G a x i ∧ Pending G b y j ∧ Track G x y R ∧
    Includes (Panel G a b) (Ends i j R)


def Light (G : Frame V) : Prop := G.BlocksThin ∧ ¬ G.HasCircuit 4

theorem Light.left (h : Light G) (d : G.Bridge S x y) : Light (G.restrict S) := by
  refine ⟨?_,fun c => h.2 c.lift_restrict⟩
  intro T t
  have sub := t.2.1
  rw [G.restrict_verts d.sub] at sub
  rw [G.restrict_restrict sub]
  exact h.1 _ (d.block_of_left t)

theorem Track.left (p : Track (G.restrict S) x y R) (d : G.Bridge S z w) :
    Track G x y R := by
  rcases p with r|⟨m,n,rfl,odd,T,t,ht,v,u,ne,k,adj,two⟩
  · refine .inl ⟨r.1,?_⟩
    intro i j h
    obtain ⟨ei,ej,u,hu,hv⟩ := r.2 i j h
    exact ⟨ei,ej,u,G.restrict_sub S _ hu,G.restrict_sub S _ hv⟩
  have sub := t.2.1
  rw [G.restrict_verts d.sub] at sub
  rw [G.restrict_restrict sub] at ht
  refine .inr ⟨m,n,rfl,odd,T,d.block_of_left t,ht,v,u,ne,k,fun e =>
    G.restrict_sub S x (adj e),?_⟩
  intro e
  obtain ⟨q,h,g⟩ := two e
  exact ⟨q,G.restrict_sub S x h,G.restrict_sub S q g⟩

theorem Spine.whole (p : Light G) (hl : G.Linked 2) (h : Two G a b) : Spine G a b := by
  have t := hl.whole_block ⟨_,h.1⟩
  have tip := p.1 _ t
  rw [G.restrict_self] at tip
  rcases tip with q|ring|⟨_,r,θ⟩
  · have eq := card_le_one_iff.mp q.le h.1 h.2.1
    subst b
    have hv := eq_of_subset_of_card_le (singleton_subset_iff.mpr h.1)
      (show G.verts.card ≤ ({a} : Finset V).card by rw [q,card_singleton])
    exact .inl ⟨rfl,hv.symm ▸ t,dot_of_one hv.symm⟩
  case inr.inr =>
    exact .inr ⟨false,false,a,b,Panel G a b,rfl,rfl,.inl (theta_pair θ hl p.2 h),Includes.refl _⟩
  obtain ⟨m,n,k,odd,cp,adj,two⟩ := ring_pair_size ring h
  have ne : a ≠ b := by
    intro e
    have h' := h.2.2.2.2 e
    rw [ring.degree h.1] at h'
    omega
  exact .inr ⟨false,false,a,b,Bend m n,rfl,rfl,
    .inr ⟨m,n,rfl,odd,G.verts,t,by rwa [G.restrict_self],h.1,h.2.1,ne,k,adj,two⟩,cp⟩

theorem Track.o (t : Track G x y R) : Includes R O := by
  rcases t with r|⟨m,n,rfl,odd,_⟩
  · exact r.1
  exact bend_includes_O odd

theorem Spine.keep (d : G.Bridge S x y) (hl : G.Linked 1) (hs : G.Shade)
    (hp : Two G a b) (ha : a ∈ S) (hb : b ∈ S) (q : Spine (G.restrict S) a b) :
    Spine G a b := by
  have h := bridge_keep d hp ha hb (d.swap.live_of_blocks hl hs.live)
  rcases q with ⟨e,t,c⟩|⟨l,r,u,v,L,i,j,g,c⟩
  · exact .inl ⟨e,d.block_of_left t,h.trans c⟩
  exact .inr ⟨l,r,u,v,L,i.left d,j.left d,g.left d,h.trans c⟩

theorem Spine.across (d : G.Bridge S x y) (hl : G.Linked 1) (hs : G.Shade)
    (nb : ¬ G.Filled) (hp : Two G a b) (ha : a ∈ S) (hb : b ∈ G.verts \ S)
    (q : Spine (G.restrict S) a x) (t : Spine (G.restrict (G.verts \ S)) y b) :
    Spine G a b := by
  have inc := bridge_link d hp ha hb
  have ban := no_dot_bridge d hl hs nb
  right
  rcases q with ⟨rfl,xa,lp⟩|⟨i,j,u,v,L,h₁,h₂,o,lp⟩
  · have ax := d.block_of_left xa
    rcases t with ⟨_,yb,_⟩|⟨k,l,w,z,R,h₃,h₄,d₂,rp⟩
    · exact (ban ax (d.swap.block_of_left yb)).elim
    have by' := h₃.left d.swap
    cases k
    · have ex := by'.stop
      subst w
      refine ⟨true,l,y,z,R,⟨ax,d.edge⟩,h₄.left d.swap,d₂.left d.swap,?_⟩
      have he := inc.trans (lp.link rp)
      cases l <;> simpa only [Ends,Bool.false_eq_true,↓reduceIte,link_assoc] using he
    exact (ban ax by'.dot).elim
  have tx := h₂.left d
  rcases t with ⟨rfl,yb,rp⟩|⟨k,l,w,z,R,h₃,h₄,d₂,rp⟩
  · have by' := d.swap.block_of_left yb
    cases j
    · have e := tx.stop
      subst v
      exact ⟨i,true,u,x,L,h₁.left d,⟨by',G.symm d.edge⟩,o.left d,inc.trans (lp.link rp)⟩
    exact (ban tx.dot by').elim
  have by' := h₃.left d.swap
  have he := inc.trans ((lp.trans (o.o.ends i j)).link (rp.trans (d₂.o.ends k l)))
  cases j <;> cases k
  · refine ⟨i,l,u,z,Link O O,h₁.left d,h₄.left d.swap,
      .inl ⟨link_O_includes_O,fun l r no => (no (good_link_O l r)).elim⟩,?_⟩
    cases i <;> cases l <;> simpa only [Ends,Bool.false_eq_true,↓reduceIte,link_assoc] using he
  · refine ⟨i,l,u,z,Link (Link O Dot) O,h₁.left d,h₄.left d.swap,
      .inl ⟨link_dot_O_includes_O,fun l r no => (no (good_link_dot_O l r)).elim⟩,?_⟩
    cases i <;> cases l <;> simpa only [Ends,Bool.false_eq_true,↓reduceIte,link_assoc] using he
  · refine ⟨i,l,u,z,Link (Link O Dot) O,h₁.left d,h₄.left d.swap,
      .inl ⟨link_dot_O_includes_O,fun l r no => (no (good_link_dot_O l r)).elim⟩,?_⟩
    cases i <;> cases l <;> simpa only [Ends,Bool.false_eq_true,↓reduceIte,link_assoc] using he
  exact (ban tx.dot by'.dot).elim

private def Stable (G : Frame V) : Prop :=
  G.Shade → ¬ G.Filled → Light G → ∀ a b : V, Two G a b → Spine G a b

private theorem merge_stable (hl : G.Linked 1) (d : G.Bridge S x y)
    (l : Stable (G.restrict S)) (r : Stable (G.restrict (G.verts \ S))) : Stable G := by
  intro s h p a b t
  have one := l (s.restrict d.sub) (d.not_filled hl s.live h) (p.left d)
  have two := r (s.restrict sdiff_subset) (d.swap.not_filled hl s.live h) (p.left d.swap)
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · exact Spine.keep d hl s t ha hb (one a b (keep_two d t ha hb))
    have hb' := mem_sdiff.mpr ⟨t.2.1,hb⟩
    obtain ⟨u,v⟩ := bridge_two d t ha hb'
    exact Spine.across d hl s h t ha hb' (one a x u) (two y b v)
  have ha' := mem_sdiff.mpr ⟨t.1,ha⟩
  by_cases hb : b ∈ S
  · have hb' : b ∈ G.verts \ (G.verts \ S) := by rwa [d.compl_compl]
    obtain ⟨u,v⟩ := bridge_two d.swap t ha' hb'
    refine Spine.across d.swap hl s h t ha' hb' (two a y u) ?_
    rw [d.compl_compl] at v ⊢
    exact one x b v
  have hb' := mem_sdiff.mpr ⟨t.2.1,hb⟩
  exact Spine.keep d.swap hl s t ha' hb' (two a b (keep_two d.swap t ha' hb'))

theorem spine (hl : G.Linked 1) (s : G.Shade) (h : ¬ G.Filled) (p : Light G)
    (t : Two G a b) : Spine G a b := by
  have all_good : Stable G := hl.bridge_induction
    (fun _ hd _ _ plain _ _ pair => Spine.whole plain hd pair)
    (fun _ _ _ _ hc d => merge_stable hc d)
  exact all_good s h p _ _ t

theorem two_contacts (hl : G.Linked 1) (s : G.Shade) (h : ¬ G.Filled)
    (p : Light G) (t : Two G a b) (ne : a ≠ b)
    (sep : Disjoint (G.nb a) (G.nb b)) : Good (Panel G a b) ∨ Rare G a b := by
  rcases spine hl s h p t with ⟨eq,_⟩|⟨i,j,x,y,R,l,r,q,inc⟩
  · exact (ne eq).elim
  by_cases hg : Good (Ends i j R)
  · exact .inl (inc.good hg)
  right
  rcases q with rich|⟨m,n,rfl,odd,T,bk,c,xt,yt,_,_,adj,two⟩
  · obtain ⟨rfl,rfl,z,hz,hz'⟩ := rich.2 i j hg
    rw [l.stop,r.stop] at sep
    exact (disjoint_left.mp sep hz (G.symm hz')).elim
  rcases bend_bad odd hg with zero|⟨rfl,rfl,one⟩
  · have xy := adj zero
    cases i <;> cases j
    · rw [l.stop,r.stop]
      exact .inl ⟨T,bk,c,xt,yt,xy⟩
    · have e := (show G.Block {b} ∧ y ∈ G.nb b from r).2
      exact (disjoint_left.mp sep (by rw [l.stop]; exact xy) e).elim
    · have e := (show G.Block {a} ∧ x ∈ G.nb a from l).2
      exact (disjoint_left.mp sep e (by rw [r.stop]; exact G.symm xy)).elim
    exact .inr ⟨l.dot,r.dot,x,(show G.Block {a} ∧ x ∈ G.nb a from l).2,
      y,(show G.Block {b} ∧ y ∈ G.nb b from r).2,xy,T,bk,c,xt,yt⟩
  obtain ⟨z,hz,hz'⟩ := two one
  rw [l.stop,r.stop] at sep
  exact (disjoint_left.mp sep hz (G.symm hz')).elim

end Chroma.Oct.Whole
end
