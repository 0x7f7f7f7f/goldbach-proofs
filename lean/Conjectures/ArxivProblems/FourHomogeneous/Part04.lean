import Conjectures.ArxivProblems.FourHomogeneous.Part01

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- AtlasInk -/
section
/-! For a table colouring, the admissible sets of ports receiving zero
form an interval in the Boolean lattice. All other ports receive the top
colour. The masks use table vertex numbers. -/
namespace Chroma.PortAtlas
open Finset

structure Ink where
  word : ℕ
  must : ℕ
  may : ℕ

def incoming (mask i : ℕ) : Hue := if mask.testBit i then 0 else topHue

def Ink.fits (w : Ink) (mask : ℕ) : Bool :=
  (mask &&& w.must == w.must) && (mask &&& w.may == mask)

def Ink.row (v : ℕ → ℕ) (must may i : ℕ) : List ℕ → Bool
  | [a,b] => v i != v a && v i != v b &&
      (must.testBit i || (v i != topHue.val && mixB topHue.val (v a) (v b))) &&
      (!may.testBit i || (v i != (0 : Hue).val && mixB (0 : Hue).val (v a) (v b)))
  | [a,b,d] => a != b && a != d && b != d && v i != v a && v i != v b &&
      v i != v d && mixB (v a) (v b) (v d)
  | _ => false

def Ink.check (s : Table) (w : Ink) : Bool :=
  PaintTest.rows (row (bitPair w.word) w.must w.may) 0 s

def Reads (s : Table) (mask : ℕ) (v : ℕ → Hue) : Prop :=
  ∀ i < s.length, v i ∉ (typed s i).image v ∧
    if (typed s i).card = 3 then ((typed s i).image v).card = 2
    else v i ≠ incoming mask i ∧ (insert (incoming mask i) ((typed s i).image v)).card = 2

private theorem hue_eq (a b : Hue) : a.val = b.val ↔ a = b :=
  ⟨Fin.ext,congrArg Fin.val⟩

private theorem row_ok {v : ℕ → Hue} {i mask : ℕ} {w : Ink} {r : List ℕ}
    (hf : w.fits mask = true)
    (hr : Ink.row (fun j => (v j).val) w.must w.may i r = true) :
    v i ∉ r.toFinset.image v ∧
    if r.toFinset.card = 3 then (r.toFinset.image v).card = 2
    else v i ≠ incoming mask i ∧ (insert (incoming mask i) (r.toFinset.image v)).card = 2 := by
  match r with
  | [a,b] =>
    simp only [Ink.row,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,ne_eq,
      hue_eq,mixB_iff] at hr
    obtain ⟨⟨⟨ha,hb⟩,ht⟩,hz⟩ := hr
    have hn : [a,b].toFinset.card ≠ 3 :=
      ne_of_lt (lt_of_le_of_lt (List.toFinset_card_le _) (Nat.lt_succ_self 2))
    rw [ite_eq_right hn]
    refine ⟨by simp [ha,hb],?_⟩
    simp only [Ink.fits,Bool.and_eq_true,beq_iff_eq] at hf
    cases he : mask.testBit i with
    | false =>
      have hm := congrArg (fun x : ℕ => x.testBit i) hf.1
      simp only [Nat.testBit_and,he,Bool.false_and] at hm
      simpa [incoming,he,← hm] using ht
    | true =>
      have hm := congrArg (fun x : ℕ => x.testBit i) hf.2
      simp only [Nat.testBit_and,he,Bool.true_and] at hm
      simpa [incoming,he,hm] using hz
  | [a,b,d] =>
    simp only [Ink.row,Bool.and_eq_true,bne_iff_ne,ne_eq,hue_eq,mixB_iff] at hr
    obtain ⟨⟨⟨⟨⟨⟨hab,had⟩,hbd⟩,ha⟩,hb⟩,hd⟩,ht⟩ := hr
    have he : [a,b,d].toFinset.card = 3 := by simp [hab,had,hbd]
    rw [ite_eq_left he]
    exact ⟨by simp [ha,hb,hd],by simpa using ht⟩
  | [] | [_] | _ :: _ :: _ :: _ :: _ => simp [Ink.row] at hr

theorem Ink.reads {w : Ink} {s : Table} {mask : ℕ} (hw : check s w = true)
    (hf : w.fits mask = true) : Reads s mask (pickHue w.word) := by
  intro i hi
  unfold check at hw
  have hr := PaintTest.rows_sound hw i hi
  rw [Nat.zero_add] at hr
  exact row_ok (r := s[i]?.getD []) (v := pickHue w.word) hf hr

theorem Reads.swap {v : ℕ → Hue} {s : Table} {mask : ℕ} (h : Reads s mask v) :
    Reads s mask (Equiv.swap 1 2 ∘ v) := by
  let e : Equiv.Perm Hue := Equiv.swap 1 2
  intro i hi
  obtain ⟨hv,hc⟩ := h i hi
  rw [← image_image]
  refine ⟨?_,?_⟩
  · intro hx
    obtain ⟨a,ha,he⟩ := mem_image.mp hx
    exact hv ((e.injective he) ▸ ha)
  split at hc
  · rename_i hd
    rw [ite_eq_left hd,card_image_of_injective _ e.injective,hc]
  · rename_i hd
    have he : e (incoming mask i) = incoming mask i := by
      unfold incoming
      split <;> decide
    rw [ite_eq_right hd,← he,← image_insert,card_image_of_injective _ e.injective]
    exact ⟨e.injective.ne hc.1,hc.2⟩

/-- Translate a list of positions to a set of table vertices. -/
def activeMask (p : List ℕ) : List ℕ → ℕ
  | [] => 0
  | j :: a => (1 <<< p[j]?.getD 0) ||| activeMask p a

theorem activeMask_iff {p a : List ℕ} (ha : ∀ j ∈ a, j < p.length) (i : ℕ) :
    (activeMask p a).testBit i = true ↔ ∃ j ∈ a, p[j]?.getD 0 = i := by
  induction a with
  | nil => simp [activeMask]
  | cons j a ih =>
    rw [activeMask,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
      Nat.testBit_two_pow,decide_eq_true_eq,ih (fun k hk => ha k (List.mem_cons_of_mem j hk))]
    simp

theorem activeMask_mem {p a : List ℕ} (ha : ∀ j ∈ a, j < p.length) {i : ℕ}
    (hi : (activeMask p a).testBit i = true) : i ∈ p := by
  obtain ⟨j,hj,rfl⟩ := (activeMask_iff ha i).mp hi
  rw [List.getElem?_eq_getElem (ha j hj),Option.getD_some]
  exact List.getElem_mem _

/-- The low digit is the first port. The factor two exchanges 1 and 2
modulo three and fixes the codes for zero and the top colour. -/
def project (v : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: p => v i % 3 + 3 * project v p

theorem project_lt (v : ℕ → ℕ) (p : List ℕ) : project v p < 3 ^ p.length := by
  induction p with
  | nil => simp [project]
  | cons i p ih =>
    rw [project,List.length_cons,pow_succ]
    omega

theorem project_digit (v : ℕ → ℕ) (p : List ℕ) (j : ℕ) (hj : j < p.length) :
    v p[j] % 3 = project v p / 3^j % 3 := by
  induction p generalizing j with
  | nil => simp at hj
  | cons i p ih =>
    cases j with
    | zero =>
      rw [project,List.getElem_cons_zero,pow_zero,Nat.div_one]
      omega
    | succ j =>
      rw [project,List.getElem_cons_succ,pow_succ',← Nat.div_div_eq_div_mul,
        show (v i % 3 + 3 * project v p) / 3 = project v p by omega]
      exact ih j (Nat.lt_of_succ_lt_succ hj)

def palette (p : List ℕ) (mask : ℕ) : List Ink → ℕ
  | [] => 0
  | w :: ws => bif w.fits mask then
      (1 <<< project (bitPair w.word) p) |||
      (1 <<< project (fun i => 2 * bitPair w.word i) p) ||| palette p mask ws
    else palette p mask ws

theorem palette_iff {p : List ℕ} {ws : List Ink} {mask z : ℕ} :
    (palette p mask ws).testBit z = true ↔
    ∃ w ∈ ws, w.fits mask = true ∧ (project (bitPair w.word) p = z ∨
      project (fun i => 2 * bitPair w.word i) p = z) := by
  induction ws with
  | nil => simp [palette]
  | cons w ws ih =>
    cases he : w.fits mask <;>
      simp [palette,he,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,ih]

theorem palette_lt (p : List ℕ) (mask : ℕ) (ws : List Ink) :
    palette p mask ws < 2 ^ (3 ^ p.length) := by
  have he : palette p mask ws % 2^(3^p.length) = palette p mask ws := by
    apply Nat.eq_of_testBit_eq
    intro z
    rw [Nat.testBit_mod_two_pow]
    cases h : (palette p mask ws).testBit z with
    | false => simp
    | true =>
      have hz : z < 3^p.length := by
        obtain ⟨w,_,_,ha|ha⟩ := palette_iff.mp h <;> rw [← ha] <;> exact project_lt _ p
      simp [hz]
  exact he ▸ Nat.mod_lt (palette p mask ws) (Nat.two_pow_pos (3^p.length))

theorem palette_reads {p : List ℕ} {ws : List Ink} {mask z : ℕ} {s : Table}
    (hw : ws.all (Ink.check s) = true)
    (hb : (palette p mask ws).testBit z = true) :
    ∃ v : ℕ → Hue, Reads s mask v ∧
      ∀ j, ∀ hj : j < p.length, (v p[j]).val % 3 = z / 3^j % 3 := by
  obtain ⟨w,hm,hf,hz⟩ := palette_iff.mp hb
  have hr := Ink.reads (List.all_eq_true.mp hw w hm) hf
  rcases hz with rfl|rfl
  · exact ⟨_,hr,project_digit (bitPair w.word) p⟩
  refine ⟨_,hr.swap,fun j hj => ?_⟩
  have h : ∀ x : Hue, (Equiv.swap (1 : Hue) 2 x).val % 3 = 2 * x.val % 3 := by decide
  exact (h (pickHue w.word p[j])).trans (project_digit (fun i => 2 * bitPair w.word i) p j hj)

end Chroma.PortAtlas
end

/- BoardSplit -/
section
/-! A single marked point is left open. Its colour is a, and it sees b
towards exit k and d towards the reverse exit. All other constraints,
including the two exit colours at the joints, are retained. -/
namespace Chroma.Board
open Finset

def SplitFits (P : Board) (k l m : ℕ) (f r : ℕ → Hue) (a b d : Hue) : Prop :=
  (∀ i < P.size, ({r (3*i),r (3*i+1),r (3*i+2)} : Finset Hue).card = 2) ∧
  (∀ j < 3*P.size, j ≠ k → j ≠ P.mate k →
    ArmFit (P.span j) (f (j/3)) (r j) (f (P.mate j/3)) (r (P.mate j))) ∧
  a ≠ topHue ∧ ArmFit l (f (k/3)) (r k) a b ∧
  ArmFit m a d (f (P.mate k/3)) (r (P.mate k))

def SplitSolved (P : Board) (k l m : ℕ) : Prop :=
  ∃ f r a b d, P.SplitFits k l m f r a b d

/-- Only the lower numbered end is used. The reverse orientation swaps l and m. -/
def SplitAll (P : Board) : Prop :=
  ∀ k < 3*P.size, k < P.mate k → ∀ l < 4, ∀ m < 4,
    armRep (l+1+m) = P.span k → P.SplitSolved k l m

/-- The low three pairs of bits of t encode a, b, d in this order. -/
def verifySplit (P : Board) (k l m c r t : ℕ) : Bool :=
  everyIndex (fun i => mixB (bitPair r (3*i)) (bitPair r (3*i+1))
    (bitPair r (3*i+2))) P.size &&
  everyIndex (fun j => (j == k || j == P.mate k) ||
    fastFit (P.span j) (bitPair c (j/3)) (bitPair r j)
      (bitPair c (P.mate j/3)) (bitPair r (P.mate j))) (3*P.size) &&
  !(bitPair t 0 == 3) &&
  fastFit l (bitPair c (k/3)) (bitPair r k) (bitPair t 0) (bitPair t 1) &&
  fastFit m (bitPair t 0) (bitPair t 2) (bitPair c (P.mate k/3)) (bitPair r (P.mate k))

theorem verifySplit_sound (P : Board) (k l m c r t : ℕ) (h : P.verifySplit k l m c r t = true) :
    P.SplitFits k l m (pickHue c) (pickHue r) (pickHue t 0) (pickHue t 1) (pickHue t 2) := by
  simp only [verifySplit,Bool.and_eq_true,everyIndex_iff,and_assoc] at h
  obtain ⟨hr,he,ha,hL,hR⟩ := h
  refine ⟨fun i hi => (mixB_iff _ _ _).mp (hr i hi),?_,?_,
    (fastFit_iff _ _ _ _ _).mp hL,(fastFit_iff _ _ _ _ _).mp hR⟩
  · intro j hj hk hm
    have e := he j hj
    rw [Bool.or_eq_true,Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at e
    exact (fastFit_iff _ _ _ _ _).mp (e.resolve_left (fun h => h.elim hk hm))
  · intro he
    have e : bitPair t 0 = 3 := congrArg Fin.val he
    simp [e] at ha

theorem split_of_verify (P : Board) (k l m c r t : ℕ) (h : P.verifySplit k l m c r t = true) :
    P.SplitSolved k l m :=
  ⟨_,_,_,_,_,P.verifySplit_sound k l m c r t h⟩

theorem split_rep (l m : ℕ) :
    armRep (armRep l+1+armRep m) = armRep (l+1+m) := by
  unfold armRep
  split_ifs <;> omega

end Chroma.Board
end

/- BorderGoals -/
section
/-! The two outer completion tests as masks of three-port words. -/
namespace Chroma.Border
open Finset

def acceptsMask (i : Fin 3) (t : Hue) : ℕ :=
  reject (plane (2*i.val) t.val ||| plane (2*i.val+1) t.val)

theorem acceptsMask_iff {w : ℕ} (hw : w < 4096) (i : Fin 3) (t : Hue) :
    (acceptsMask i t).testBit w = true ↔ (read w).Accepts i t := by
  rw [acceptsMask, reject_iff hw, Nat.testBit_or, Bool.or_eq_true, not_or,
    plane_hue_iff (by omega) hw, plane_hue_iff (by omega) hw]
  exact and_congr ne_comm ne_comm

def pointMask : ℕ :=
  ((same 0 2 &&& reject (same 0 4)) |||
    (reject (same 0 2) &&& (same 0 4 ||| same 2 4))) &&&
  anyHue (fun t => allPorts (fun i => acceptsMask i t))

private theorem two_hues : ∀ a b c : Hue,
    ((a = b ∧ a ≠ c) ∨ (a ≠ b ∧ (a = c ∨ b = c))) ↔
      ({a,b,c} : Finset Hue).card = 2 := by decide +kernel

theorem pointMask_iff {w : ℕ} (hw : w < 4096) :
    pointMask.testBit w = true ↔ (read w).Point := by
  rw [pointMask, Nat.testBit_and, Bool.and_eq_true]
  refine and_congr ?_ ?_
  · simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
      reject_iff hw, same_iff (by decide : 0 < 6) (by decide : 2 < 6) hw,
      same_iff (by decide : 0 < 6) (by decide : 4 < 6) hw,
      same_iff (by decide : 2 < 6) (by decide : 4 < 6) hw]
    exact two_hues (pickHue w 0) (pickHue w 2) (pickHue w 4)
  · simp only [anyHue_iff, allPorts_iff, acceptsMask_iff hw]

private def distinct (u : Fin 3 → Hue) : Prop := u 0 ≠ u 1 ∧ u 0 ≠ u 2 ∧ u 1 ≠ u 2

private theorem distinct_iff (u : Fin 3 → Hue) : distinct u ↔ Function.Injective u := by
  constructor
  · rintro ⟨a, b, c⟩ i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (a e).elim
      | exact (a e.symm).elim
      | exact (b e).elim
      | exact (b e.symm).elim
      | exact (c e).elim
      | exact (c e.symm).elim
  · intro h
    exact ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide)⟩

private def hits (u : Fin 3 → Hue) (i : Fin 3) : ℕ :=
  plane (2*i.val) (u 0).val ||| plane (2*i.val) (u 1).val ||| plane (2*i.val) (u 2).val

private theorem hits_iff {w : ℕ} (hw : w < 4096) (u : Fin 3 → Hue) (i : Fin 3) :
    (hits u i).testBit w = true ↔ (read w i).1 ∈ Set.range u := by
  have hi : 2 * i.val < 6 := by omega
  simp only [hits, Nat.testBit_or, Bool.or_eq_true, plane_hue_iff hi hw]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact .inl (.inl hj.symm)
    · exact .inl (.inr hj.symm)
    · exact .inr hj.symm

private def tri (u : Fin 3 → Hue) : ℕ :=
  if u 0 ≠ u 1 ∧ u 0 ≠ u 2 ∧ u 1 ≠ u 2 then
    allPorts (fun i => acceptsMask i (u i) &&& hits u i) else 0

private theorem tri_iff {w : ℕ} (hw : w < 4096) (u : Fin 3 → Hue) :
    (tri u).testBit w = true ↔ Function.Injective u ∧
      ∀ i, (read w).Accepts i (u i) ∧ (read w i).1 ∈ Set.range u := by
  rw [← distinct_iff]
  unfold tri
  split
  · rename_i h
    rw [and_iff_right (show distinct u from h)]
    simp only [allPorts_iff, Nat.testBit_and, Bool.and_eq_true, acceptsMask_iff hw, hits_iff hw]
  · rename_i h
    simp [distinct, h]

private def trio (a b c : Hue) (i : Fin 3) : Hue :=
  match i.val with
  | 0 => a
  | 1 => b
  | _ => c

def faceMask : ℕ := anyHue fun a => anyHue fun b => anyHue fun c => tri (trio a b c)

theorem faceMask_iff {w : ℕ} (hw : w < 4096) :
    faceMask.testBit w = true ↔ (read w).Face := by
  simp only [faceMask, anyHue_iff, tri_iff hw]
  constructor
  · rintro ⟨a, b, c, h⟩
    exact ⟨trio a b c, h⟩
  · rintro ⟨u, hu⟩
    have he : trio (u 0) (u 1) (u 2) = u := by funext i; fin_cases i <;> rfl
    exact ⟨u 0, u 1, u 2, by rw [he]; exact hu⟩

end Chroma.Border
end

/- RootPalette -/
section
/-! Replacing a mark and permuting the three finite colours.
The three possible kinds of ordered boundary colours follow the marked
problem of August Norman, Hexagon 2612.08707v1, section 3.2. -/
namespace Chroma.Frame
open Finset

variable {V : Type} {G : Frame V} {c : V → Hue} {x : V} {t p q : Hue}

private theorem pick_front_color {a : Hue} {T : Finset Hue}
    (ha : a ∉ T) (hc : T.card ≤ 2) (hn : T.Nonempty) :
    ∃ s, s ≠ topHue ∧ a ≠ s ∧ (insert s T).card = 2 := by
  by_cases hk : T.card = 1
  · let U := insert topHue (insert a T)
    have h : U.card ≤ 3 := by
      apply (card_insert_le _ _).trans
      rw [card_insert_of_notMem ha, hk]
    have hpos : 0 < ((univ : Finset Hue) \ U).card := by
      rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]
      omega
    obtain ⟨s, hs⟩ := card_pos.mp hpos
    have hsU := (mem_sdiff.mp hs).2
    have hsT : s ∉ T := fun he => hsU (mem_insert.mpr (.inr (mem_insert.mpr (.inr he))))
    exact ⟨s, fun e => hsU (mem_insert.mpr (.inl e)),
      fun e => hsU (mem_insert.mpr (.inr (mem_insert.mpr (.inl e.symm)))),
      by rw [card_insert_of_notMem hsT, hk]⟩
  · have hpos := card_pos.mpr hn
    have htwo : T.card = 2 := by omega
    obtain ⟨u, v, hu, hv, huv⟩ := one_lt_card_iff.mp (show 1 < T.card by omega)
    have good : ∀ s ∈ T, s ≠ topHue → ∃ t, t ≠ topHue ∧ a ≠ t ∧ (insert t T).card = 2 :=
      fun s hs hs' => ⟨s, hs', fun e => ha (e.symm ▸ hs), by rw [insert_eq_of_mem hs, htwo]⟩
    by_cases he : u = topHue
    · exact good v hv (fun e => huv (he.trans e.symm))
    · exact good u hu he

/-- At a finite vertex with a vacant port, one may choose the finite colour
of that port after all other neighbours have been fixed. -/
theorem Proper.front_finite (hp : G.Proper c) (hx : c x ≠ topHue)
    (hd : (G.nb x).card ≤ 2) : ∃ t, t ≠ topHue ∧ G.Front c x t := by
  have him : ((G.nb x).image c).card ≤ (G.nb x).card := card_image_le
  by_cases h : (G.nb x).card = 2
  · obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (G.nb x).card by omega)
    obtain ⟨s, hs, hcs, hcard⟩ := pick_front_color (hp.notMem_image x)
      (him.trans hd) ⟨c u, mem_image_of_mem c hu⟩
    exact ⟨s, hs, hcs, by rw [ite_eq_left h]; exact hcard⟩
  · have hnot : c x ∉ insert topHue ((G.nb x).image c) :=
      fun he => (mem_insert.mp he).elim hx (hp.notMem_image x)
    have hle : (insert topHue ((G.nb x).image c)).card ≤ 2 :=
      (card_insert_le _ _).trans (by omega)
    obtain ⟨s, hs, hcs, hcard⟩ := pick_front_color hnot hle (insert_nonempty _ _)
    exact ⟨s, hs, hcs, by rw [ite_eq_right h]; exact ⟨hx, hcard⟩⟩

theorem Local.front_top (h : G.Local c x) (hd : (G.nb x).card ≤ 2) :
    G.Front c x topHue := by
  unfold Local at h
  rw [ite_eq_right (show (G.nb x).card ≠ 3 by omega)] at h
  refine ⟨h.1, ?_⟩
  split
  · exact h.2
  · exact ⟨h.1, by rw [insert_idem]; exact h.2⟩

theorem soft_of_proper (hp : G.Proper c) (hx : c x ≠ topHue)
    (ha : ∀ u ∈ G.verts, u ≠ x → G.Local c u) (hd : (G.nb x).card ≤ 2) :
    G.Soft x := by
  obtain ⟨s, hs, hf⟩ := hp.front_finite hx hd
  exact ⟨c, s, hs, hx, hp, hf, ha⟩

theorem Filled.softAll (h : G.Filled) : G.SoftAll := by
  obtain ⟨f, hf⟩ := h
  intro v hv hd
  have hl : G.Local f v := hf.2 v hv
  exact soft_of_proper hf.1 (hl.front_top hd).1 (fun u hu _ => hf.2 u hu) hd

theorem Soft.live (h : G.Soft x) : G.Live x := by
  obtain ⟨f, s, hs, _, hf⟩ := h
  exact ⟨f, s, hs, hf⟩

theorem Local.permute (h : G.Local c x) (e : Equiv.Perm Hue) (he : e topHue = topHue) :
    G.Local (e ∘ c) x := by
  unfold Local at h ⊢
  split at h
  · rename_i hd
    rw [ite_eq_left hd, ← image_image, card_image_of_injective _ e.injective, h]
  · rename_i hd
    rw [ite_eq_right hd, ← image_image, ← he, ← image_insert, card_image_of_injective _ e.injective]
    exact ⟨e.injective.ne h.1, h.2⟩

theorem Front.permute (h : G.Front c x t) (e : Equiv.Perm Hue) (he : e topHue = topHue) :
    G.Front (e ∘ c) x (e t) := by
  obtain ⟨ht, hf⟩ := h
  refine ⟨e.injective.ne ht, ?_⟩
  split at hf
  · rename_i hd
    rw [ite_eq_left hd, ← image_image, ← image_insert, card_image_of_injective _ e.injective, hf]
  · rename_i hd
    rw [ite_eq_right hd, ← image_image, ← he, ← image_insert, ← image_insert,
      card_image_of_injective _ e.injective]
    exact ⟨e.injective.ne hf.1, hf.2⟩

theorem Rooted.permute (h : G.Rooted c x t) (e : Equiv.Perm Hue) (he : e topHue = topHue) :
    G.Rooted (e ∘ c) x (e t) :=
  ⟨fun _ _ hh => e.injective.ne (h.1 hh), h.2.1.permute e he,
    fun u hu hn => (h.2.2 u hu hn).permute e he⟩

private theorem move_front_pair {a b : Hue} (ha : a ≠ topHue) (hp : p ≠ topHue)
    (hab : a ≠ b) (hpq : p ≠ q) (hbq : b = topHue ↔ q = topHue) :
    ∃ e : Equiv.Perm Hue, e topHue = topHue ∧ e a = p ∧ e b = q := by
  let u := Equiv.swap a p
  have hua : u a = p := Equiv.swap_apply_left _ _
  have hut : u topHue = topHue := Equiv.swap_apply_of_ne_of_ne ha.symm hp.symm
  have hpb : p ≠ u b := hua ▸ (u.injective.ne hab)
  refine ⟨u.trans (Equiv.swap (u b) q), ?_, ?_, Equiv.swap_apply_left _ _⟩
  · change Equiv.swap (u b) q (u topHue) = topHue
    rw [hut]
    by_cases hb : b = topHue
    · rw [hb, hut, hbq.mp hb, Equiv.swap_apply_left]
    · have hbt : u b ≠ topHue := hut ▸ (u.injective.ne hb)
      have hqt : q ≠ topHue := mt hbq.mpr hb
      exact Equiv.swap_apply_of_ne_of_ne hbt.symm hqt.symm
  · change Equiv.swap (u b) q (u a) = p
    rw [hua, Equiv.swap_apply_of_ne_of_ne hpb hpq]

theorem Rooted.retarget (h : G.Rooted c x t) (ht : t ≠ topHue) (hp : p ≠ topHue)
    (hpq : p ≠ q) (he : c x = topHue ↔ q = topHue) :
    ∃ d, G.Rooted d x p ∧ d x = q := by
  obtain ⟨e, he', het, hec⟩ := move_front_pair ht hp h.2.1.1.symm hpq he
  exact ⟨e ∘ c, het ▸ h.permute e he', hec⟩

theorem Soft.retarget (h : G.Soft x) (hp : p ≠ topHue) (hq : q ≠ topHue) (hpq : p ≠ q) :
    ∃ d, G.Rooted d x p ∧ d x = q := by
  obtain ⟨f, s, hs, hf, hr⟩ := h
  exact hr.retarget hs hp hpq (iff_of_false hf hq)

theorem Live.retarget (h : G.Live x) (hp : p ≠ topHue) (hq : q ≠ topHue) (hpq : p ≠ q) :
    ∃ d, G.Rooted d x p ∧ (d x = topHue ∨ d x = q) := by
  obtain ⟨f, s, hs, hr⟩ := h
  by_cases hf : f x = topHue
  · obtain ⟨d, hd, he⟩ := hr.retarget hs hp hp (iff_of_true hf rfl)
    exact ⟨d, hd, .inl he⟩
  · obtain ⟨d, hd, he⟩ := hr.retarget hs hp hpq (iff_of_false hf hq)
    exact ⟨d, hd, .inr he⟩

end Chroma.Frame
end

/- RootBridge -/
section
/-! A cut crossed by precisely one edge, with a specified orientation. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V]

structure Bridge (G : Frame V) (S : Finset V) (x y : V) : Prop where
  sub : S ⊆ G.verts
  src : x ∈ S
  dst : y ∈ G.verts \ S
  edge : y ∈ G.nb x
  only : ∀ ⦃u w : V⦄, u ∈ S → w ∉ S → w ∈ G.nb u → u = x ∧ w = y

variable {G : Frame V} {S : Finset V} {x y v : V}

theorem get_bridge (hs : S ⊆ G.verts) (hc : G.cross S = 1) :
    ∃ x y, G.Bridge S x y := by
  let E : Finset (Σ _ : V, V) := S.sigma fun u => G.nb u \ S
  have he : E.card = 1 := by
    unfold E
    rw [card_sigma]
    exact hc
  obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨hx, hy⟩ := mem_sigma.mp hxy
  obtain ⟨hyx, hyS⟩ := mem_sdiff.mp hy
  exact ⟨x, y, hs, hx, mem_sdiff.mpr ⟨G.sub hyx, hyS⟩, hyx,
    fun _ _ hu hw hadj => cross_unique_of_le_one hc.le hu hadj hw hx hyx hyS⟩

namespace Bridge

theorem compl_compl (h : G.Bridge S x y) : G.verts \ (G.verts \ S) = S := by
  ext u
  exact ⟨fun hu => by
    obtain ⟨hu, hn⟩ := mem_sdiff.mp hu
    by_contra hs
    exact hn (mem_sdiff.mpr ⟨hu, hs⟩),
    fun hu => mem_sdiff.mpr ⟨h.sub hu, fun hu' => (mem_sdiff.mp hu').2 hu⟩⟩

theorem swap (h : G.Bridge S x y) : G.Bridge (G.verts \ S) y x := by
  refine ⟨sdiff_subset, h.dst, h.compl_compl.symm ▸ h.src, G.symm h.edge, ?_⟩
  intro u w hu hw hadj
  have hwS : w ∈ S := by
    by_contra hn
    exact hw (mem_sdiff.mpr ⟨G.sub hadj, hn⟩)
  exact (h.only hwS (mem_sdiff.mp hu).2 (G.symm hadj)).symm

theorem ssub (h : G.Bridge S x y) : S ⊂ G.verts :=
  ⟨h.sub, fun e => (mem_sdiff.mp h.dst).2 (e (G.sub h.edge))⟩

theorem left_lt (h : G.Bridge S x y) : (G.restrict S).verts.card < G.verts.card := by
  rw [G.restrict_verts h.sub]
  exact card_lt_card h.ssub

theorem nb_eq (h : G.Bridge S x y) : G.nb x = insert y ((G.restrict S).nb x) := by
  ext u
  rw [mem_insert, G.restrict_mem]
  constructor
  · intro hu
    by_cases huS : u ∈ S
    · exact .inr ⟨h.src, hu, huS⟩
    · exact .inl (h.only h.src huS hu).2
  · rintro (rfl | hu)
    · exact h.edge
    · exact hu.2.1

theorem nb_card (h : G.Bridge S x y) :
    (G.nb x).card = ((G.restrict S).nb x).card + 1 := by
  have hn : y ∉ (G.restrict S).nb x :=
    fun hm => (mem_sdiff.mp h.dst).2 (G.restrict_mem.mp hm).2.2
  rw [h.nb_eq, card_insert_of_notMem hn]

theorem port (h : G.Bridge S x y) : ((G.restrict S).nb x).card ≤ 2 := by
  have := G.bound x
  have := h.nb_card
  omega

theorem nb_else (h : G.Bridge S x y) (hv : v ∈ S) (hx : v ≠ x) :
    G.nb v = (G.restrict S).nb v := by
  rw [G.restrict_nb hv]
  apply Eq.symm
  refine inter_eq_left.mpr fun u hu => ?_
  by_contra hn
  exact hx (h.only hv hn hu).1

end Bridge
end Chroma.Frame
end

/- ThetaHue -/
section
/-! Four explicit assignments suffice on a skeleton with two joints.
The lengths count internal marked vertices, so zero is an ordinary edge. -/
namespace Chroma
open Finset

variable {n : ℕ} {a b c d : Hue}

/-- A one-mark pattern works on every odd arm. -/
theorem ArmFit.extend_odd (h : ArmFit 1 a b c d) (ho : n % 2 = 1) : ArmFit n a b c d := by
  by_cases e : n = 1
  · exact e.symm ▸ h
  obtain ⟨hab,hcd,hb,hd,hbd,hac⟩ := armFit_one.mp h
  refine (armFit_odd (by omega) ho).mpr ⟨hab,hcd,hb,hd,hbd,?_⟩
  by_cases hc : c = topHue
  · exact .inr (.inr hc)
  exact ((armCardTwo hc).mp hac).imp_right Or.inl

theorem ArmFit.extend_even (h : ArmFit 2 a b c d) (hp : 0 < n) (he : n % 2 = 0) :
    ArmFit n a b c d :=
  (armFit_even hp he).mpr ((armFit_even (by decide : 0 < 2) rfl).mp h)

namespace Frame.Routes
variable {V : Type} {S : Finset V}

/-- A binary choice used at a joint sees two colours when both cases occur. -/
theorem pair_sight (P : V → Prop) [DecidablePred P] (hp : ∃ z ∈ S, P z)
    (hn : ∃ z ∈ S, ¬P z) (hab : a ≠ b) :
    (S.image (fun z => if P z then a else b)).card = 2 := by
  have e : S.image (fun z => if P z then a else b) = {a,b} := by
    ext c
    rw [mem_image,mem_insert,mem_singleton]
    constructor
    · rintro ⟨z,_,rfl⟩
      split
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · obtain ⟨z,hz,h⟩ := hp
        exact ⟨z,hz,ite_eq_left h⟩
      · obtain ⟨z,hz,h⟩ := hn
        exact ⟨z,hz,ite_eq_right h⟩
  rw [e,card_pair hab]

variable [DecidableEq V]

theorem pair_hues (m : V → ℕ) (hs : 1 < S.card)
    (h : (∃ z ∈ S, m z = 0) → ∃ z ∈ S, m z % 2 = 1) :
    ∃ c d : Hue, ∃ u w : V → Hue,
      (S.image u).card = 2 ∧ (S.image w).card = 2 ∧
      ∀ z ∈ S, ArmFit (m z) c (u z) d (w z) := by
  by_cases hz : ∃ z ∈ S, m z = 0
  · obtain ⟨i,hi,ho⟩ := h hz
    obtain ⟨j,hj,hj0⟩ := hz
    refine ⟨topHue,0,(fun z => if m z % 2 = 1 then 1 else 0),
      (fun z => if m z = 0 then topHue else 1),
      pair_sight _ ⟨i,hi,ho⟩ ⟨j,hj,by omega⟩ (by decide),
      pair_sight _ ⟨j,hj,hj0⟩ ⟨i,hi,by omega⟩ (by decide),?_⟩
    intro z _
    dsimp only
    by_cases he : m z = 0
    · rw [he]; decide
    rw [ite_eq_right he]
    split
    · exact ArmFit.extend_odd (by decide) (by assumption)
    · exact ArmFit.extend_even (by decide) (by omega) (by omega)
  have pos (z : V) (hz' : z ∈ S) : 0 < m z :=
    Nat.pos_of_ne_zero (fun e => hz ⟨z,hz',e⟩)
  obtain ⟨i,j,hi,hj,hn⟩ := one_lt_card_iff.mp hs
  by_cases ho : ∃ z ∈ S, m z % 2 = 1
  · by_cases he : ∃ z ∈ S, ¬m z % 2 = 1
    · refine ⟨topHue,0,(fun z => if m z % 2 = 1 then 1 else 0),
        (fun z => if m z % 2 = 1 then 1 else 2),
        pair_sight _ ho he (by decide),pair_sight _ ho he (by decide),?_⟩
      intro z hzs
      dsimp only
      split
      · exact ArmFit.extend_odd (by decide) (by assumption)
      · exact ArmFit.extend_even (by decide) (pos z hzs) (by omega)
    refine ⟨0,0,(fun z => if z = i then 1 else 2),(fun z => if z = i then 1 else 2),
      pair_sight _ ⟨i,hi,rfl⟩ ⟨j,hj,hn.symm⟩ (by decide),
      pair_sight _ ⟨i,hi,rfl⟩ ⟨j,hj,hn.symm⟩ (by decide),?_⟩
    intro z hzs
    dsimp only
    have hm : m z % 2 = 1 := by_contra (fun e => he ⟨z,hzs,e⟩)
    split <;> exact ArmFit.extend_odd (by decide) hm
  refine ⟨topHue,topHue,(fun z => if z = i then 1 else 2),(fun z => if z = i then 2 else 1),
    pair_sight _ ⟨i,hi,rfl⟩ ⟨j,hj,hn.symm⟩ (by decide),
    pair_sight _ ⟨i,hi,rfl⟩ ⟨j,hj,hn.symm⟩ (by decide),?_⟩
  intro z hzs
  dsimp only
  have hm : m z % 2 ≠ 1 := fun e => ho ⟨z,hzs,e⟩
  split <;> exact ArmFit.extend_even (by decide) (pos z hzs) (by omega)

end Frame.Routes
end Chroma
end

/- BlockTree -/
section
/-! Restrictions, maximal bridgeless blocks and induction along a bridge. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T U : Finset V} {x y v : V}

omit [DecidableEq V] in
private theorem eq_of_data {H : Frame V} (hv : G.verts = H.verts)
    (hn : ∀ x, G.nb x = H.nb x) : G = H := by
  cases G
  cases H
  cases hv
  cases funext hn
  rfl

theorem restrict_self (G : Frame V) : G.restrict G.verts = G := by
  refine eq_of_data (G.restrict_verts (Subset.refl _)) fun u => ?_
  ext w
  rw [G.restrict_mem]
  exact ⟨fun h => h.2.1, fun h => ⟨G.src h, h, G.sub h⟩⟩

theorem restrict_inter (G : Frame V) (S T : Finset V) :
    (G.restrict S).restrict T = G.restrict (S ∩ T) := by
  refine eq_of_data (inter_assoc _ _ _) fun u => ?_
  ext w
  simp only [restrict_mem, mem_inter]
  exact ⟨fun ⟨hu, ⟨hu', he, hw⟩, hw'⟩ => ⟨⟨hu', hu⟩, he, hw, hw'⟩,
    fun ⟨⟨hu, hu'⟩, he, hw, hw'⟩ => ⟨hu', ⟨hu, he, hw⟩, hw'⟩⟩

theorem restrict_restrict (G : Frame V) (ht : T ⊆ S) :
    (G.restrict S).restrict T = G.restrict T := by
  rw [G.restrict_inter, inter_eq_right.mpr ht]

theorem cross_eq_card (G : Frame V) (S : Finset V) :
    G.cross S = (S.sigma fun u => G.nb u \ S).card := by
  rw [card_sigma]
  rfl

theorem cross_restrict_inter_le (G : Frame V) (T S : Finset V) :
    (G.restrict T).cross (T ∩ S) ≤ G.cross S := by
  rw [cross_eq_card, cross_eq_card]
  apply card_le_card
  rintro ⟨u, w⟩ he
  obtain ⟨hu, hw⟩ := mem_sigma.mp he
  obtain ⟨hw, hn⟩ := mem_sdiff.mp hw
  obtain ⟨_, he, hwT⟩ := G.restrict_mem.mp hw
  exact mem_sigma.mpr ⟨(mem_inter.mp hu).2,
    mem_sdiff.mpr ⟨he, fun hwS => hn (mem_inter.mpr ⟨hwT, hwS⟩)⟩⟩

/-- A bridgeless set meeting one shore of a cut of size at most one
is contained in that shore. -/
theorem linked_side (ht : T ⊆ G.verts) (hl : (G.restrict T).Linked 2)
    (hc : G.cross S ≤ 1) (hv : v ∈ T) (hs : v ∈ S) : T ⊆ S := by
  by_contra hn
  have hss : T ∩ S ⊂ (G.restrict T).verts := by
    rw [G.restrict_verts ht]
    exact ⟨inter_subset_left, fun he => hn (he.trans inter_subset_right)⟩
  have ha := hl _ hss ⟨v, mem_inter.mpr ⟨hv, hs⟩⟩
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (ha.trans ((G.cross_restrict_inter_le T S).trans hc))

namespace Bridge

theorem cross_eq_one (h : G.Bridge S x y) : G.cross S = 1 := by
  rw [G.cross_eq_card]
  refine card_eq_one.mpr ⟨⟨x, y⟩, ?_⟩
  apply Finset.ext
  rintro ⟨u, w⟩
  rw [mem_sigma, mem_singleton]
  constructor
  · rintro ⟨hu, hw⟩
    obtain ⟨rfl, rfl⟩ := h.only hu (mem_sdiff.mp hw).2 (mem_sdiff.mp hw).1
    rfl
  · intro he
    cases he
    exact ⟨h.src, mem_sdiff.mpr ⟨h.edge, (mem_sdiff.mp h.dst).2⟩⟩

theorem left_linked (h : G.Bridge S x y) (hl : G.Linked 1) :
    (G.restrict S).Linked 1 := by
  have one : ∀ U ⊆ (G.restrict S).verts, U.Nonempty → x ∉ U →
      1 ≤ (G.restrict S).cross U := by
    intro U hu hn hx
    rw [G.restrict_verts h.sub] at hu
    have hss : U ⊂ G.verts := ⟨hu.trans h.sub, fun he => hx (he (h.sub h.src))⟩
    have he : G.cross U = (G.restrict S).cross U := by
      unfold cross
      refine sum_congr rfl fun u hu' => ?_
      rw [h.nb_else (hu hu') (fun e => hx (e ▸ hu'))]
    exact he ▸ hl U hss hn
  intro U hu hn
  by_cases hx : x ∈ U
  · obtain ⟨u, hv, hne⟩ := not_subset.mp hu.2
    rw [← cross_compl _ hu.1]
    exact one _ sdiff_subset ⟨u, mem_sdiff.mpr ⟨hv, hne⟩⟩
      (fun hv => (mem_sdiff.mp hv).2 hx)
  exact one U hu.1 hn hx

end Bridge

theorem Block.restrict (hb : G.Block T) (ht : T ⊆ S) : (G.restrict S).Block T := by
  obtain ⟨hn, hg, hl, hm⟩ := hb
  refine ⟨hn, subset_inter hg ht, ?_, ?_⟩
  · rwa [G.restrict_restrict ht]
  · intro U hu htu hu'
    rw [G.restrict_restrict (hu.trans inter_subset_right)] at hu'
    exact hm U (hu.trans inter_subset_left) htu hu'

theorem Bridge.block_of_left (h : G.Bridge S x y) (hb : (G.restrict S).Block T) :
    G.Block T := by
  obtain ⟨hn, ht, hl, hm⟩ := hb
  rw [G.restrict_verts h.sub] at ht
  rw [G.restrict_restrict ht] at hl
  refine ⟨hn, ht.trans h.sub, hl, ?_⟩
  intro U hu htu hu'
  obtain ⟨v, hv⟩ := hn
  have hus := linked_side hu hu' h.cross_eq_one.le (htu hv) (ht hv)
  exact hm U (by rwa [G.restrict_verts h.sub]) htu (by rwa [G.restrict_restrict hus])

theorem Bridge.block_iff (h : G.Bridge S x y) :
    G.Block T ↔ (G.restrict S).Block T ∨ (G.restrict (G.verts \ S)).Block T := by
  refine ⟨fun hb => ?_, fun hb => hb.elim h.block_of_left h.swap.block_of_left⟩
  obtain ⟨v, hv⟩ := hb.1
  by_cases hs : v ∈ S
  · exact .inl (hb.restrict (linked_side hb.2.1 hb.2.2.1 h.cross_eq_one.le hv hs))
  · exact .inr (hb.restrict (linked_side hb.2.1 hb.2.2.1 h.swap.cross_eq_one.le hv
      (mem_sdiff.mpr ⟨hb.2.1 hv, hs⟩)))

/-- Overlapping bridgeless sets have bridgeless union. -/
theorem linked_union (ht : T ⊆ G.verts) (hu : U ⊆ G.verts)
    (hl : (G.restrict T).Linked 2) (hr : (G.restrict U).Linked 2)
    (hvt : v ∈ T) (hvu : v ∈ U) : (G.restrict (T ∪ U)).Linked 2 := by
  intro A ha hn
  by_contra! hc
  have hverts := G.restrict_verts (union_subset ht hu)
  have ht' : T ⊆ (G.restrict (T ∪ U)).verts := by rw [hverts]; exact subset_union_left
  have hu' : U ⊆ (G.restrict (T ∪ U)).verts := by rw [hverts]; exact subset_union_right
  have hl' : ((G.restrict (T ∪ U)).restrict T).Linked 2 := by
    rwa [G.restrict_restrict subset_union_left]
  have hr' : ((G.restrict (T ∪ U)).restrict U).Linked 2 := by
    rwa [G.restrict_restrict subset_union_right]
  have hc' : (G.restrict (T ∪ U)).cross A ≤ 1 := by omega
  have left {u : V} := linked_side (v := u) ht' hl' hc'
  have right {u : V} := linked_side (v := u) hu' hr' hc'
  have hv : v ∈ A := by
    obtain ⟨u, hm⟩ := hn
    have he := ha.1 hm
    rw [hverts] at he
    rcases mem_union.mp he with ht | hu
    · exact left ht hm hvt
    · exact right hu hm hvu
  apply ha.2
  rw [hverts]
  exact union_subset (left hvt hv) (right hvu hv)

theorem Block.eq_of_mem (ht : G.Block T) (hu : G.Block U) (hvt : v ∈ T) (hvu : v ∈ U) :
    T = U := by
  have hl := linked_union ht.2.1 hu.2.1 ht.2.2.1 hu.2.2.1 hvt hvu
  have hs := union_subset ht.2.1 hu.2.1
  exact (ht.2.2.2 _ hs subset_union_left hl).symm.trans (hu.2.2.2 _ hs subset_union_right hl)

theorem restrict_single_linked (G : Frame V) (hv : v ∈ G.verts) :
    (G.restrict {v}).Linked 2 := by
  rintro U hu ⟨u, hm⟩
  rw [G.restrict_verts (singleton_subset_iff.mpr hv)] at hu
  obtain rfl := mem_singleton.mp (hu.1 hm)
  exact (hu.2 (singleton_subset_iff.mpr hm)).elim

/-- No connectivity assumption on the ambient frame is necessary. -/
theorem unique_block (G : Frame V) (hv : v ∈ G.verts) : ∃! T, G.Block T ∧ v ∈ T := by
  classical
  let F := G.verts.powerset.filter fun T => v ∈ T ∧ (G.restrict T).Linked 2
  have hn : F.Nonempty := ⟨{v}, mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr hv), mem_singleton_self v,
      G.restrict_single_linked hv⟩⟩
  obtain ⟨T, hT, hmax⟩ := F.exists_max_image Finset.card hn
  obtain ⟨ht, hvt, hl⟩ := mem_filter.mp hT
  have hb : G.Block T := by
    refine ⟨⟨v, hvt⟩, mem_powerset.mp ht, hl, fun U hu htu hu' => ?_⟩
    exact (eq_of_subset_of_card_le htu
      (hmax U (mem_filter.mpr ⟨mem_powerset.mpr hu, htu hvt, hu'⟩))).symm
  exact ⟨T, ⟨hb, hvt⟩, fun U hu => hu.1.eq_of_mem hb hu.2 hvt⟩

theorem Linked.whole_block (hl : G.Linked 2) (hn : G.verts.Nonempty) : G.Block G.verts := by
  refine ⟨hn, Subset.refl _, ?_, fun _ h h' _ => Subset.antisymm h h'⟩
  rwa [G.restrict_self]

theorem Linked.block_eq (hl : G.Linked 2) (hb : G.Block T) : T = G.verts :=
  (hb.2.2.2 _ (Subset.refl _) hb.2.1 (by rwa [G.restrict_self])).symm

/-- Strong induction on the number of vertices, with one arbitrary bridge
removed at each internal node. The leaf case includes the empty frame. -/
theorem Linked.bridge_induction (hl : G.Linked 1) {P : Frame V → Prop}
    (leaf : ∀ H : Frame V, H.Linked 2 → P H)
    (step : ∀ (H : Frame V) (A : Finset V) (a b : V), H.Linked 1 → H.Bridge A a b →
      P (H.restrict A) → P (H.restrict (H.verts \ A)) → P H) : P G := by
  induction n : G.verts.card using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases hb : G.Linked 2
    · exact leaf _ hb
    unfold Linked at hb
    push Not at hb
    obtain ⟨A, ha, hn, hc⟩ := hb
    have := hl A ha hn
    obtain ⟨a, b, he⟩ := get_bridge ha.1 (by omega)
    subst n
    exact step G A a b hl he
      (ih _ he.left_lt (he.left_linked hl) rfl)
      (ih _ he.swap.left_lt (he.swap.left_linked hl) rfl)

end Chroma.Frame
end

/- BlockEdge -/
section
/-! Every edge leaving a block is a bridge of the whole connected frame. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T U : Finset V} {a b x y v : V}

namespace Bridge

theorem block_subset (h : G.Bridge S a b) (ht : G.Block T) (hv : v ∈ T) (hs : v ∈ S) :
    T ⊆ S := linked_side ht.2.1 ht.2.2.1 h.cross_eq_one.le hv hs

theorem lift_left (h : G.Bridge S a b) (he : (G.restrict S).Bridge U x y)
    (ha : a ∉ U) : G.Bridge U x y := by
  have hs : U ⊆ S := he.sub.trans inter_subset_right
  have hy := mem_sdiff.mp he.dst
  refine ⟨hs.trans h.sub, he.src, mem_sdiff.mpr ⟨(mem_inter.mp hy.1).1, hy.2⟩,
    G.restrict_sub _ _ he.edge, ?_⟩
  intro u w hu hw hadj
  rw [h.nb_else (hs hu) (fun e => ha (e ▸ hu))] at hadj
  exact he.only hu hw hadj

theorem lift (h : G.Bridge S a b) (he : (G.restrict S).Bridge U x y) :
    ∃ A, G.Bridge A x y := by
  by_cases ha : a ∈ U
  · exact ⟨_, (h.lift_left he.swap (fun hm => (mem_sdiff.mp hm).2 ha)).swap⟩
  exact ⟨_, h.lift_left he ha⟩

private theorem of_left (h : G.Bridge S a b)
    (ih : ∀ (T : Finset V) (x y : V), (G.restrict S).Block T → x ∈ T →
      y ∈ (G.restrict S).nb x → y ∉ T → ∃ A, (G.restrict S).Bridge A x y)
    (ht : (G.restrict S).Block T) (hx : x ∈ T) (he : y ∈ G.nb x) (hy : y ∉ T) :
    ∃ A, G.Bridge A x y := by
  have hs : x ∈ S := (mem_inter.mp (ht.2.1 hx)).2
  by_cases hys : y ∈ S
  · obtain ⟨_, hu⟩ := ih T x y ht hx (G.restrict_mem.mpr ⟨hs, he, hys⟩) hy
    exact h.lift hu
  · obtain ⟨rfl, rfl⟩ := h.only hs hys he
    exact ⟨S, h⟩

end Bridge

theorem Linked.bridge_of_exit (hl : G.Linked 1) (ht : G.Block T)
    (hx : x ∈ T) (he : y ∈ G.nb x) (hy : y ∉ T) : ∃ S, G.Bridge S x y := by
  let P := fun H : Frame V => ∀ (T : Finset V) (x y : V), H.Block T → x ∈ T →
    y ∈ H.nb x → y ∉ T → ∃ A, H.Bridge A x y
  suffices P G from this T x y ht hx he hy
  refine hl.bridge_induction (P := P) ?_ ?_
  · intro H hh U u v hb _ hv hn
    rw [hh.block_eq hb] at hn
    exact (hn (H.sub hv)).elim
  · intro H A a b _ h ih jh U u v hb hu hv hn
    rcases h.block_iff.mp hb with hb | hb
    · exact h.of_left ih hb hu hv hn
    · exact h.swap.of_left jh hb hu hv hn

theorem Linked.bridge_of_adj (hl : G.Linked 1) (ht : G.Block T) (hu : G.Block U)
    (h : T ≠ U) (hx : x ∈ T) (hy : y ∈ U) (he : y ∈ G.nb x) :
    ∃ S, G.Bridge S x y ∧ T ⊆ S ∧ U ⊆ G.verts \ S := by
  obtain ⟨S, hb⟩ := hl.bridge_of_exit ht hx he (fun hm => h (ht.eq_of_mem hu hm hy))
  exact ⟨S, hb, hb.block_subset ht hx hb.src, hb.swap.block_subset hu hy hb.dst⟩


theorem Linked.bridge_at_block (hl : G.Linked 1) (ht : G.Block T) (hne : T ≠ G.verts) :
    ∃ S x y, G.Bridge S x y ∧ x ∈ T ∧ T ⊆ S := by
  have hc := hl T ⟨ht.2.1, fun he => hne (Subset.antisymm ht.2.1 he)⟩ ht.1
  rw [cross_eq_card] at hc
  obtain ⟨⟨x, y⟩, he⟩ := card_pos.mp (show 0 < (T.sigma fun u => G.nb u \ T).card by omega)
  obtain ⟨hx, hy⟩ := mem_sigma.mp he
  obtain ⟨he, hn⟩ := mem_sdiff.mp hy
  obtain ⟨S, hb⟩ := hl.bridge_of_exit ht hx he hn
  exact ⟨S, x, y, hb, hx, hb.block_subset ht hx hb.src⟩

/-- Induct from a fixed block. The far shore is attached by a bridge
incident to that block at every step. -/
theorem Linked.block_induction (hl : G.Linked 1) (ht : G.Block T) {P : Frame V → Prop}
    (leaf : P (G.restrict T))
    (step : ∀ H : Frame V, H.Linked 1 → H.Block T → ∀ (A : Finset V) (x y : V),
      H.Bridge A x y → x ∈ T → T ⊆ A → P (H.restrict A) → P H) : P G := by
  induction n : G.verts.card using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases he : T = G.verts
    · rwa [he, G.restrict_self] at leaf
    obtain ⟨A, u, w, h, hu, hs⟩ := hl.bridge_at_block ht he
    subst n
    apply step G hl ht A u w h hu hs
    exact ih _ h.left_lt (h.left_linked hl) (ht.restrict hs)
      (by rwa [G.restrict_restrict hs]) rfl

end Chroma.Frame
end

/- BlockCount -/
section
/-! Counting vertices and boundary slots in the bridge decomposition. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T U : Finset V} {x y : V}

noncomputable def blocks (G : Frame V) : Finset (Finset V) := by
  classical
  exact G.verts.powerset.filter G.Block

theorem mem_blocks : T ∈ G.blocks ↔ G.Block T := by
  classical
  rw [blocks, mem_filter, mem_powerset]
  exact ⟨And.right, fun ht => ⟨ht.2.1, ht⟩⟩

theorem blocks_nonempty (G : Frame V) (hn : G.verts.Nonempty) : G.blocks.Nonempty := by
  obtain ⟨v, hv⟩ := hn
  obtain ⟨T, ⟨ht, _⟩, _⟩ := G.unique_block hv
  exact ⟨T, mem_blocks.mpr ht⟩

theorem Block.disjoint (ht : G.Block T) (hu : G.Block U) (hne : T ≠ U) :
    Disjoint T U :=
  disjoint_left.mpr fun _ hv hw => hne (ht.eq_of_mem hu hv hw)

theorem blocks_disjoint (G : Frame V) :
    (↑G.blocks : Set (Finset V)).PairwiseDisjoint id :=
  fun _ ht _ hu hne => (mem_blocks.mp ht).disjoint (mem_blocks.mp hu) hne

theorem blocks_cover (G : Frame V) : G.blocks.biUnion id = G.verts := by
  ext v
  rw [mem_biUnion]
  constructor
  · rintro ⟨T, ht, hv⟩
    exact (mem_blocks.mp ht).2.1 hv
  · intro hv
    obtain ⟨T, ⟨ht, hm⟩, _⟩ := G.unique_block hv
    exact ⟨T, mem_blocks.mpr ht, hm⟩

theorem sum_card_blocks (G : Frame V) : ∑ T ∈ G.blocks, T.card = G.verts.card := by
  have h := card_biUnion G.blocks_disjoint
  rw [G.blocks_cover] at h
  exact h.symm

theorem Linked.blocks_eq (hl : G.Linked 2) (hn : G.verts.Nonempty) :
    G.blocks = {G.verts} := by
  ext T
  rw [mem_blocks, mem_singleton]
  exact ⟨hl.block_eq, fun e => e.symm ▸ hl.whole_block hn⟩

theorem boundary_verts (G : Frame V) : G.boundary G.verts = G.holes := by
  have h := G.holes_restrict (Subset.refl _)
  rw [G.restrict_self] at h
  exact h.symm

namespace Bridge

theorem blocks_union (h : G.Bridge S x y) :
    G.blocks = (G.restrict S).blocks ∪ (G.restrict (G.verts \ S)).blocks := by
  ext U
  rw [mem_blocks, mem_union, mem_blocks, mem_blocks, h.block_iff]

theorem blocks_disjoint (_h : G.Bridge S x y) :
    Disjoint (G.restrict S).blocks (G.restrict (G.verts \ S)).blocks := by
  apply disjoint_left.mpr
  intro U hu hu'
  obtain ⟨v, hv⟩ := (mem_blocks.mp hu).1
  have ha := (mem_inter.mp ((mem_blocks.mp hu).2.1 hv)).2
  have hb := (mem_inter.mp ((mem_blocks.mp hu').2.1 hv)).2
  exact (mem_sdiff.mp hb).2 ha

theorem blocks_card (h : G.Bridge S x y) :
    G.blocks.card = (G.restrict S).blocks.card + (G.restrict (G.verts \ S)).blocks.card := by
  rw [h.blocks_union, card_union_of_disjoint h.blocks_disjoint]

theorem sum_boundary_split (h : G.Bridge S x y) :
    ∑ T ∈ G.blocks, G.boundary T =
      (∑ T ∈ (G.restrict S).blocks, (G.restrict S).boundary T) +
      ∑ T ∈ (G.restrict (G.verts \ S)).blocks, (G.restrict (G.verts \ S)).boundary T := by
  rw [h.blocks_union, sum_union h.blocks_disjoint]
  congr 1
  · exact sum_congr rfl fun _ ht =>
      (G.boundary_restrict ((mem_blocks.mp ht).2.1.trans inter_subset_right)).symm
  · exact sum_congr rfl fun _ ht =>
      (G.boundary_restrict ((mem_blocks.mp ht).2.1.trans inter_subset_right)).symm

theorem left_nonempty (h : G.Bridge S x y) : (G.restrict S).verts.Nonempty :=
  ⟨x, mem_inter.mpr ⟨h.sub h.src, h.src⟩⟩

end Bridge

theorem Linked.sum_boundary_blocks (hl : G.Linked 1) (hn : G.verts.Nonempty) :
    ∑ T ∈ G.blocks, G.boundary T = G.holes + 2 * (G.blocks.card - 1) := by
  revert hn
  refine hl.bridge_induction (P := fun H => H.verts.Nonempty →
    ∑ T ∈ H.blocks, H.boundary T = H.holes + 2 * (H.blocks.card - 1)) ?_ ?_
  · intro H hh hn
    rw [hh.blocks_eq hn, sum_singleton, card_singleton, H.boundary_verts]
    omega
  · intro H A a b _ h ih jh _
    have hc := H.boundary_compl h.sub
    rw [h.cross_eq_one] at hc
    have ha := card_pos.mpr ((H.restrict A).blocks_nonempty h.left_nonempty)
    have hb := card_pos.mpr ((H.restrict (H.verts \ A)).blocks_nonempty h.swap.left_nonempty)
    rw [h.sum_boundary_split, ih h.left_nonempty, jh h.swap.left_nonempty,
      H.holes_restrict h.sub, H.holes_restrict h.swap.sub, h.blocks_card]
    omega

theorem Linked.blocks_card_le (hl : G.Linked 1) (hn : G.verts.Nonempty)
    (h : ∀ U ∈ G.blocks, 3 ≤ G.boundary U) : G.blocks.card + 2 ≤ G.holes := by
  have hc : ∑ _ ∈ G.blocks, 3 ≤ ∑ T ∈ G.blocks, G.boundary T := sum_le_sum h
  rw [sum_const, smul_eq_mul, hl.sum_boundary_blocks hn] at hc
  have := card_pos.mpr (G.blocks_nonempty hn)
  omega

theorem Block.ssub (ht : G.Block T) (h : ¬ G.Linked 2) : T ⊂ G.verts := by
  refine ⟨ht.2.1, fun hs => h ?_⟩
  have hl := ht.2.2.1
  rwa [Subset.antisymm ht.2.1 hs, G.restrict_self] at hl

theorem P3.blocks_card_le (hp : G.P3) (hl : G.Linked 1) (h : ¬ G.Linked 2) :
    G.blocks.card + 2 ≤ G.holes := by
  have hn : G.verts.Nonempty := by
    by_contra he
    exact h fun _ hs hu => (he (hu.mono hs.1)).elim
  apply hl.blocks_card_le hn
  intro U hu
  have hb := mem_blocks.mp hu
  exact hp U (hb.ssub h) hb.1


theorem sum_blocks (G : Frame V) (f : V → ℕ) :
    ∑ T ∈ G.blocks, ∑ v ∈ T, f v = ∑ v ∈ G.verts, f v := by
  have he : ∑ v ∈ G.blocks.biUnion id, f v = ∑ T ∈ G.blocks, ∑ v ∈ T, f v :=
    sum_biUnion G.blocks_disjoint
  rw [G.blocks_cover] at he
  exact he.symm

theorem Linked.sum_cross_blocks (hl : G.Linked 1) (hn : G.verts.Nonempty) :
    ∑ T ∈ G.blocks, G.cross T = 2 * (G.blocks.card - 1) := by
  have hd := hl.sum_boundary_blocks hn
  simp_rw [boundary_eq] at hd
  rw [sum_add_distrib, G.sum_blocks] at hd
  unfold holes at hd
  omega

end Chroma.Frame
end

/- RootGlue -/
section
/-! Joining the two shores of a bridge in the marked problem.
The colour on an already chosen shore is retained. If its designated
root is the bridge endpoint itself, the virtual parent colour may change. -/
namespace Chroma.Frame.Bridge
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {x y v : V}
  {a b c : V → Hue} {t : Hue}

private theorem img_eq (G : Frame V) (hc : ∀ u ∈ S, c u = a u) (u : V) :
    ((G.restrict S).nb u).image c = ((G.restrict S).nb u).image a :=
  image_congr fun w hw => hc w (G.restrict_mem.mp hw).2.2

private theorem off_local (h : G.Bridge S x y) (hc : ∀ u ∈ S, c u = a u)
    (hv : v ∈ S) (hne : v ≠ x) (ha : (G.restrict S).Local a v) : G.Local c v := by
  unfold Local
  rw [h.nb_else hv hne, img_eq G hc, hc v hv]
  exact ha

private theorem off_front (h : G.Bridge S x y) (hc : ∀ u ∈ S, c u = a u)
    (hv : v ∈ S) (hne : v ≠ x) (ha : (G.restrict S).Front a v t) : G.Front c v t := by
  unfold Front
  rw [h.nb_else hv hne, img_eq G hc, hc v hv]
  exact ha

private theorem at_port (h : G.Bridge S x y) (hc : ∀ u ∈ S, c u = a u)
    (ha : (G.restrict S).Front a x (c y)) : G.Local c x := by
  have he : (G.nb x).card = 3 ↔ ((G.restrict S).nb x).card = 2 := by
    rw [h.nb_card]
    omega
  have hi : (G.nb x).image c = insert (c y) (((G.restrict S).nb x).image a) := by
    rw [h.nb_eq, image_insert, img_eq G hc]
  unfold Local
  simp only [he]
  rw [hi, hc x h.src, insert_comm topHue]
  exact ha.2

private theorem side_local (h : G.Bridge S x y) (hc : ∀ u ∈ S, c u = a u)
    (ha : (G.restrict S).Rooted a x (c y)) : ∀ u ∈ S, G.Local c u := by
  intro u hu
  by_cases hx : u = x
  · subst u
    exact h.at_port hc ha.2.1
  · exact h.off_local hc hu hx (ha.2.2 u (mem_inter.mpr ⟨h.sub hu, hu⟩) hx)

private theorem side_proper (h : G.Bridge S x y) (hc : ∀ u ∈ S, c u = a u)
    (ha : (G.restrict S).Proper a) (hne : c x ≠ c y) :
    ∀ u ∈ S, ∀ w ∈ G.nb u, c u ≠ c w := by
  intro u hu w hw
  by_cases hwS : w ∈ S
  · rw [hc u hu, hc w hwS]
    exact ha (G.restrict_mem.mpr ⟨hu, hw, hwS⟩)
  · obtain ⟨hux, hwy⟩ := h.only hu hwS hw
    rw [hux, hwy]
    exact hne

/-- Install the far shore, leaving the local tests on the near shore open. -/
theorem attach (h : G.Bridge S x y) (ha : (G.restrict S).Proper a)
    (hb : (G.restrict (G.verts \ S)).Rooted b y (a x)) :
    ∃ c, (∀ u ∈ S, c u = a u) ∧ c y = b y ∧ G.Proper c ∧
      ∀ u ∈ G.verts \ S, G.Local c u := by
  let f := fun u => if u ∈ S then a u else b u
  have hl : ∀ u ∈ S, f u = a u := fun u hu => ite_eq_left hu
  have hr : ∀ u ∈ G.verts \ S, f u = b u := fun u hu => ite_eq_right (mem_sdiff.mp hu).2
  have hne : f x ≠ f y := by
    rw [hl x h.src, hr y h.dst]
    exact hb.2.1.1.symm
  refine ⟨f, hl, hr y h.dst, ?_, h.swap.side_local hr ?_⟩
  · intro u w hw
    by_cases hu : u ∈ S
    · exact h.side_proper hl ha hne u hu w hw
    · exact h.swap.side_proper hr hb.1 hne.symm u (mem_sdiff.mpr ⟨G.src hw, hu⟩) w hw
  · rw [hl x h.src]
    exact hb

theorem paired (h : G.Bridge S x y) (ha : (G.restrict S).Rooted a x (b y))
    (hb : (G.restrict (G.verts \ S)).Rooted b y (a x)) : G.Filled := by
  obtain ⟨f, hl, hy, hp, hr⟩ := h.attach ha.1 hb
  refine ⟨f, hp, fun u hu => ?_⟩
  by_cases hs : u ∈ S
  · exact h.side_local hl (by rw [hy]; exact ha) u hs
  · exact hr u (mem_sdiff.mpr ⟨hu, hs⟩)

theorem soft_soft (h : G.Bridge S x y) (ha : (G.restrict S).Soft x)
    (hb : (G.restrict (G.verts \ S)).Soft y) : G.Filled := by
  obtain ⟨f, s, hs, hf, hr⟩ := ha
  obtain ⟨g, hg, he⟩ := hb.retarget hf hs hr.2.1.1
  exact h.paired (by rw [he]; exact hr) hg

private theorem extend_local (h : G.Bridge S x y) (ha : (G.restrict S).Proper a)
    (hx : (G.restrict S).Local a x) (hb : (G.restrict (G.verts \ S)).Live y) :
    ∃ c, (∀ u ∈ S, c u = a u) ∧ G.Proper c ∧ G.Local c x ∧
      ∀ u ∈ G.verts \ S, G.Local c u := by
  have ht := hx.front_top h.port
  obtain ⟨s, hs, hf⟩ := ha.front_finite ht.1 h.port
  obtain ⟨g, hg, he⟩ := hb.retarget ht.1 hs hf.1
  obtain ⟨f, hl, hy, hp, hr⟩ := h.attach ha hg
  refine ⟨f, hl, hp, h.at_port hl ?_, hr⟩
  rw [hy]
  exact he.elim (fun e => e.symm ▸ ht) (fun e => e.symm ▸ hf)

theorem filled_live (h : G.Bridge S x y) (ha : (G.restrict S).Filled)
    (hb : (G.restrict (G.verts \ S)).Live y) : G.Filled := by
  obtain ⟨f, hf⟩ := ha
  have hm : ∀ u ∈ S, (G.restrict S).Local f u :=
    fun u hu => hf.2 u (mem_inter.mpr ⟨h.sub hu, hu⟩)
  obtain ⟨g, hl, hp, hx, hr⟩ := h.extend_local hf.1 (hm x h.src) hb
  refine ⟨g, hp, fun u hu => ?_⟩
  by_cases hs : u ∈ S
  · by_cases he : u = x
    · exact he.symm ▸ hx
    · exact h.off_local hl hs he (hm u hs)
  · exact hr u (mem_sdiff.mpr ⟨hu, hs⟩)

/-- Even when the root and the bridge endpoint coincide, its vertex colour
is unchanged. The new parent colour is chosen last in that case. -/
theorem grow (h : G.Bridge S x y) (hv : v ∈ S) (hd : (G.nb v).card ≤ 2)
    (ht : t ≠ topHue) (ha : (G.restrict S).Rooted a v t)
    (hb : (G.restrict (G.verts \ S)).Live y) :
    ∃ c s, s ≠ topHue ∧ (∀ u ∈ S, c u = a u) ∧ G.Rooted c v s := by
  have hm : ∀ u ∈ S, u ≠ v → (G.restrict S).Local a u :=
    fun u hu => ha.2.2 u (mem_inter.mpr ⟨h.sub hu, hu⟩)
  by_cases he : v = x
  · subst v
    have hdeg : ((G.restrict S).nb x).card ≠ 2 := by
      have := h.nb_card
      omega
    have hx := ha.2.1.2
    rw [ite_eq_right hdeg] at hx
    obtain ⟨b, hb', _⟩ := hb.retarget hx.1 ht ha.2.1.1
    obtain ⟨f, hl, _, hp, hr⟩ := h.attach ha.1 hb'
    have hfin : f x ≠ topHue := by rw [hl x h.src]; exact hx.1
    obtain ⟨s, hs, hf⟩ := hp.front_finite hfin hd
    refine ⟨f, s, hs, hl, hp, hf, ?_⟩
    intro u hu hn
    by_cases hs' : u ∈ S
    · exact h.off_local hl hs' hn (hm u hs' hn)
    · exact hr u (mem_sdiff.mpr ⟨hu, hs'⟩)
  · obtain ⟨f, hl, hp, hx, hr⟩ := h.extend_local ha.1 (hm x h.src (Ne.symm he)) hb
    refine ⟨f, t, ht, hl, hp, h.off_front hl hv he ha.2.1, ?_⟩
    intro u hu hn
    by_cases hs : u ∈ S
    · by_cases he' : u = x
      · exact he'.symm ▸ hx
      · exact h.off_local hl hs he' (hm u hs hn)
    · exact hr u (mem_sdiff.mpr ⟨hu, hs⟩)

theorem live_live (h : G.Bridge S x y) (hv : v ∈ S) (hd : (G.nb v).card ≤ 2)
    (ha : (G.restrict S).Live v) (hb : (G.restrict (G.verts \ S)).Live y) :
    G.Live v := by
  obtain ⟨f, t, ht, hf⟩ := ha
  obtain ⟨g, s, hs, _, hg⟩ := h.grow hv hd ht hf hb
  exact ⟨g, s, hs, hg⟩

theorem soft_live (h : G.Bridge S x y) (hv : v ∈ S) (hd : (G.nb v).card ≤ 2)
    (ha : (G.restrict S).Soft v) (hb : (G.restrict (G.verts \ S)).Live y) :
    G.Soft v := by
  obtain ⟨f, t, ht, hv', hf⟩ := ha
  obtain ⟨g, s, hs, hl, hg⟩ := h.grow hv hd ht hf hb
  exact ⟨g, s, hs, by rw [hl v hv]; exact hv', hg⟩

end Chroma.Frame.Bridge
end

/- BlockGrow -/
section
/-! The positive bridge-tree rules for marked colourings. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T U : Finset V} {x y v : V}

omit [DecidableEq V] in
theorem SoftAll.liveAll (h : G.SoftAll) : G.LiveAll := fun v hv hd => (h v hv hd).live

omit [DecidableEq V] in
theorem Filled.liveAll (h : G.Filled) : G.LiveAll := h.softAll.liveAll

def BlocksLive (G : Frame V) : Prop := ∀ T, G.Block T → (G.restrict T).LiveAll

theorem BlocksLive.restrict (hp : G.BlocksLive) (h : G.Bridge S x y) :
    (G.restrict S).BlocksLive := by
  intro U hu
  rw [G.restrict_restrict (show U ⊆ S from hu.2.1.trans inter_subset_right)]
  exact hp U (h.block_of_left hu)

namespace Bridge

theorem src_mem (h : G.Bridge S x y) : x ∈ (G.restrict S).verts :=
  mem_inter.mpr ⟨h.sub h.src, h.src⟩

private theorem live_near (h : G.Bridge S x y) (ha : (G.restrict S).LiveAll)
    (hb : (G.restrict (G.verts \ S)).LiveAll) (hv : v ∈ S) (hd : (G.nb v).card ≤ 2) :
    G.Live v :=
  h.live_live hv hd
    (ha v (mem_inter.mpr ⟨h.sub hv, hv⟩) ((card_le_card (G.restrict_sub S v)).trans hd))
    (hb y h.swap.src_mem h.swap.port)

theorem liveAll (h : G.Bridge S x y) (ha : (G.restrict S).LiveAll)
    (hb : (G.restrict (G.verts \ S)).LiveAll) : G.LiveAll := by
  intro v hv hd
  by_cases hs : v ∈ S
  · exact h.live_near ha hb hs hd
  · exact h.swap.live_near hb (by rwa [h.compl_compl]) (mem_sdiff.mpr ⟨hv, hs⟩) hd

end Bridge

theorem Linked.liveAll_of_blocks (hl : G.Linked 1) (hp : G.BlocksLive) : G.LiveAll := by
  revert hp
  refine hl.bridge_induction (P := fun H => H.BlocksLive → H.LiveAll) ?_ ?_
  · intro H hh hp v hv hd
    have ha := hp H.verts (hh.whole_block ⟨v, hv⟩)
    rw [H.restrict_self] at ha
    exact ha v hv hd
  · intro H A a b _ h ih jh hp
    exact h.liveAll (ih (hp.restrict h)) (jh (hp.restrict h.swap))

theorem Bridge.live_of_blocks (h : G.Bridge S x y) (hl : G.Linked 1) (hp : G.BlocksLive) :
    (G.restrict S).Live x :=
  (h.left_linked hl).liveAll_of_blocks (hp.restrict h) x h.src_mem h.port

/-- Lift any block property that survives attachment of a live branch. -/
theorem Linked.lift_of_block (hl : G.Linked 1) (hp : G.BlocksLive) (ht : G.Block T)
    {P : Frame V → Prop} (leaf : P (G.restrict T))
    (step : ∀ (H : Frame V) (A : Finset V) (x y : V), H.Bridge A x y → x ∈ T → T ⊆ A →
      P (H.restrict A) → (H.restrict (H.verts \ A)).Live y → P H) : P G := by
  revert hp
  refine hl.block_induction ht (P := fun H => H.BlocksLive → P H) (fun _ => leaf) ?_
  intro H hh _ A x y h hx hs ih hp
  exact step H A x y h hx hs (ih (hp.restrict h)) (h.swap.live_of_blocks hh hp)

theorem Linked.filled_of_block (hl : G.Linked 1) (hp : G.BlocksLive) (ht : G.Block T)
    (hf : (G.restrict T).Filled) : G.Filled :=
  hl.lift_of_block hp ht (P := Filled) hf fun _ _ _ _ h _ _ => h.filled_live

/-- A prescribed rooted block colouring extends without changing any
vertex colour of the block. The virtual parent colour may change. -/
theorem Linked.extend_rooted (hl : G.Linked 1) (hp : G.BlocksLive) (ht : G.Block T)
    (hv : v ∈ T) (hd : (G.nb v).card ≤ 2) {a : V → Hue} {t : Hue}
    (hf : t ≠ topHue) (hr : (G.restrict T).Rooted a v t) :
    ∃ c s, s ≠ topHue ∧ (∀ u ∈ T, c u = a u) ∧ G.Rooted c v s := by
  let P := fun H : Frame V => (H.nb v).card ≤ 2 →
    ∃ c s, s ≠ topHue ∧ (∀ u ∈ T, c u = a u) ∧ H.Rooted c v s
  suffices P G from this hd
  refine hl.lift_of_block hp ht (P := P) (fun _ => ⟨a, t, hf, fun _ _ => rfl, hr⟩) ?_
  intro H A x y h _ hs ih hb hd'
  obtain ⟨b, s, hs', he, hr'⟩ := ih ((card_le_card (H.restrict_sub A v)).trans hd')
  obtain ⟨c, r, hf', he', hr''⟩ := h.grow (hs hv) hd' hs' hr' hb
  exact ⟨c, r, hf', fun u hu => (he' u (hs hu)).trans (he u hu), hr''⟩

theorem Linked.soft_of_block (hl : G.Linked 1) (hp : G.BlocksLive) (ht : G.Block T)
    (hv : v ∈ T) (hd : (G.nb v).card ≤ 2) (hs : (G.restrict T).Soft v) : G.Soft v := by
  obtain ⟨a, t, hf, hv', hr⟩ := hs
  obtain ⟨c, s, hf', he, hr'⟩ := hl.extend_rooted hp ht hv hd hf hr
  exact ⟨c, s, hf', by rw [he v hv]; exact hv', hr'⟩

theorem Bridge.soft_of_block (h : G.Bridge S x y) (hl : G.Linked 1) (hp : G.BlocksLive)
    (ht : G.Block T) (hx : x ∈ T) (hs : (G.restrict T).Soft x) : (G.restrict S).Soft x := by
  have hsub := h.block_subset ht hx h.src
  exact (h.left_linked hl).soft_of_block (hp.restrict h) (ht.restrict hsub)
    hx h.port (by rwa [G.restrict_restrict hsub])

theorem Linked.filled_of_adj_ports (hl : G.Linked 1) (hp : G.BlocksLive)
    (ht : G.Block T) (hu : G.Block U) (hne : T ≠ U)
    (hx : x ∈ T) (hy : y ∈ U) (he : y ∈ G.nb x)
    (ha : (G.restrict T).Soft x) (hb : (G.restrict U).Soft y) : G.Filled := by
  obtain ⟨S, h, _⟩ := hl.bridge_of_adj ht hu hne hx hy he
  exact h.soft_soft (h.soft_of_block hl hp ht hx ha) (h.swap.soft_of_block hl hp hu hy hb)

theorem Linked.filled_of_adj_soft (hl : G.Linked 1) (hp : G.BlocksLive)
    (ht : G.Block T) (hu : G.Block U) (hne : T ≠ U)
    (hx : x ∈ T) (hy : y ∈ U) (he : y ∈ G.nb x)
    (ha : (G.restrict T).SoftAll) (hb : (G.restrict U).SoftAll) : G.Filled := by
  obtain ⟨S, h, hs, hs'⟩ := hl.bridge_of_adj ht hu hne hx hy he
  apply hl.filled_of_adj_ports hp ht hu hne hx hy he
  · apply ha x (mem_inter.mpr ⟨ht.2.1 hx, hx⟩)
    rw [← G.restrict_restrict hs]
    exact (card_le_card ((G.restrict S).restrict_sub T x)).trans h.port
  · apply hb y (mem_inter.mpr ⟨hu.2.1 hy, hy⟩)
    rw [← G.restrict_restrict hs']
    exact (card_le_card ((G.restrict (G.verts \ S)).restrict_sub U y)).trans h.swap.port

end Chroma.Frame
end

/- BlockLeaf -/
section
/-! Extremal shores of the bridge tree. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T U : Finset V}
  {x y a b : V}

theorem Block.leaf_iff (ht : G.Block T) :
    G.cross T = 1 ↔ ∃ x y, G.Bridge T x y := by
  refine ⟨get_bridge ht.2.1, ?_⟩
  rintro ⟨x, y, he⟩
  exact he.cross_eq_one

theorem Bridge.leaf_iff (h : G.Bridge S x y) :
    G.Block S ↔ (G.restrict S).Linked 2 := by
  refine ⟨fun hb => hb.2.2.1, fun hl => h.block_of_left ?_⟩
  have hh := hl.whole_block h.left_nonempty
  rwa [G.restrict_verts h.sub] at hh

theorem Linked.exists_bridge (hl : G.Linked 1) (h : ¬ G.Linked 2) : ∃ S x y, G.Bridge S x y := by
  unfold Linked at h
  push Not at h
  obtain ⟨S, hs, hn, hc⟩ := h
  have := hl S hs hn
  exact ⟨S, get_bridge hs.1 (by omega)⟩

/-- Choose a smallest bridge shore meeting a specified condition. -/
theorem min_bridge (G : Frame V) (P : Finset V → Prop)
    (hex : ∃ S, (∃ x y, G.Bridge S x y) ∧ P S) :
    ∃ S, (∃ x y, G.Bridge S x y) ∧ P S ∧
      ∀ U ⊂ S, (∃ a b, G.Bridge U a b) → ¬ P U := by
  classical
  let F := G.verts.powerset.filter fun S => (∃ x y, G.Bridge S x y) ∧ P S
  have hn : F.Nonempty := by
    obtain ⟨S, ⟨x, y, h⟩, hp⟩ := hex
    exact ⟨S, mem_filter.mpr ⟨mem_powerset.mpr h.sub, ⟨x, y, h⟩, hp⟩⟩
  obtain ⟨S, hs, hmin⟩ := F.exists_min_image Finset.card hn
  obtain ⟨_, he, hp⟩ := mem_filter.mp hs
  refine ⟨S, he, hp, ?_⟩
  rintro U hu ⟨a, b, h⟩ hp'
  exact (card_lt_card hu).not_ge
    (hmin U (mem_filter.mpr ⟨mem_powerset.mpr h.sub, ⟨a, b, h⟩, hp'⟩))

theorem Bridge.ssub_of_inner (h : G.Bridge S x y) (he : (G.restrict S).Bridge U a b) :
    U ⊂ S := by
  have hs := he.ssub
  rwa [G.restrict_verts h.sub] at hs

theorem Bridge.exists_leaf (h : G.Bridge S x y) (hl : G.Linked 1) :
    ∃ U, G.Block U ∧ U ⊆ S ∧ G.cross U = 1 := by
  obtain ⟨T, ⟨a, b, he⟩, hs, hmin⟩ :=
    G.min_bridge (fun T => T ⊆ S) ⟨S, ⟨x, y, h⟩, Subset.refl _⟩
  refine ⟨T, he.leaf_iff.mpr ?_, hs, he.cross_eq_one⟩
  by_contra hn
  obtain ⟨U, u, w, hu⟩ := (he.left_linked hl).exists_bridge hn
  have avoid : ∀ {A : Finset V} {p q : V}, (G.restrict T).Bridge A p q → a ∈ A := by
    intro A p q ha
    by_contra hm
    have hss := he.ssub_of_inner ha
    exact hmin A hss ⟨p, q, he.lift_left ha hm⟩ (hss.1.trans hs)
  exact (mem_sdiff.mp (avoid hu.swap)).2 (avoid hu)

theorem Linked.leaf_away (hl : G.Linked 1) (ht : G.Block T) (hne : T ≠ G.verts) :
    ∃ U, G.Block U ∧ U ≠ T ∧ G.cross U = 1 := by
  obtain ⟨S, x, y, h, hx, _⟩ := hl.bridge_at_block ht hne
  obtain ⟨U, hu, hs, hc⟩ := h.swap.exists_leaf hl
  exact ⟨U, hu, fun e => (mem_sdiff.mp (hs (e.symm ▸ hx))).2 h.src, hc⟩

theorem Linked.two_leaves (hl : G.Linked 1) (h : ¬ G.Linked 2) :
    ∃ T U, G.Block T ∧ G.Block U ∧ T ≠ U ∧ G.cross T = 1 ∧ G.cross U = 1 := by
  obtain ⟨S, x, y, he⟩ := hl.exists_bridge h
  obtain ⟨T, ht, _, hc⟩ := he.exists_leaf hl
  obtain ⟨U, hu, hn, hd⟩ := hl.leaf_away ht (ne_of_ssubset (ht.ssub h))
  exact ⟨T, U, ht, hu, hn.symm, hc, hd⟩

end Chroma.Frame
end

/- BlockEnd -/
section
/-! An end block after ignoring singleton leaves. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T : Finset V} {x y : V}

theorem Linked.exists_exit (hl : G.Linked 1) (hs : S ⊂ G.verts) (hn : S.Nonempty) :
    ∃ u ∈ S, ∃ w ∈ G.nb u, w ∉ S := by
  have hc := hl S hs hn
  rw [cross_eq_card] at hc
  obtain ⟨⟨u, w⟩, he⟩ := card_pos.mp (show 0 < (S.sigma fun v => G.nb v \ S).card by omega)
  obtain ⟨hu, hw⟩ := mem_sigma.mp he
  exact ⟨u, hu, w, mem_sdiff.mp hw⟩

/-- No two singleton blocks have an edge between them. -/
def NoAdjacentSingletons (G : Frame V) : Prop :=
  ∀ ⦃x y : V⦄, G.Block {x} → G.Block {y} → y ∈ G.nb x → False

/-- Some nonsingleton block of the ambient frame is contained in the set. -/
def HasNontrivialBlock (G : Frame V) (S : Finset V) : Prop :=
  ∃ T, G.Block T ∧ 1 < T.card ∧ T ⊆ S

theorem Bridge.nb_of_small (h : G.Bridge S x y) (hi : G.NoAdjacentSingletons)
    (hn : ¬ G.HasNontrivialBlock S) : G.nb x = {y} := by
  have one : ∀ v ∈ S, G.Block {v} := by
    intro v hv
    obtain ⟨T, ⟨ht, hm⟩, _⟩ := G.unique_block (h.sub hv)
    have hu : ¬ 1 < T.card := fun he => hn ⟨T, ht, he, h.block_subset ht hm hv⟩
    have := card_pos.mpr ht.1
    obtain ⟨u, rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
    obtain rfl := mem_singleton.mp hm
    exact ht
  ext z
  rw [mem_singleton]
  constructor
  · intro he
    by_cases hz : z ∈ S
    · exact (hi (one x h.src) (one z hz) he).elim
    exact (h.only h.src hz he).2
  · rintro rfl
    exact h.edge

/-- If every edge leaving the core inside a connected shore leads to a
singleton leaf, all vertices outside the core in this shore are such leaves. -/
theorem leaves_of_exits (hl : (G.restrict S).Linked 1) (hs : S ⊆ G.verts)
    (ht : T.Nonempty) (hsub : T ⊆ S)
    (hout : ∀ u ∈ T, ∀ w ∈ (G.restrict S).nb u, w ∉ T → G.nb w = {u}) :
    ∀ y ∈ S \ T, ∃ x ∈ T, G.nb y = {x} := by
  classical
  let A := S.filter fun w => w ∈ T ∨ ∃ u ∈ T, G.nb w = {u}
  have hin : T ⊆ A := fun _ hv => mem_filter.mpr ⟨hsub hv, .inl hv⟩
  have he : A = S := by
    by_contra hn
    have hss : A ⊂ (G.restrict S).verts := by
      rw [G.restrict_verts hs]
      exact ⟨filter_subset _ _, fun hu => hn (Subset.antisymm (filter_subset _ _) hu)⟩
    obtain ⟨u, hu, w, hw, hw'⟩ := hl.exists_exit hss (ht.mono hin)
    apply hw'
    refine mem_filter.mpr ⟨(G.restrict_mem.mp hw).2.2, ?_⟩
    rcases (mem_filter.mp hu).2 with hut | ⟨v, hv, e⟩
    · by_cases hwt : w ∈ T
      · exact .inl hwt
      · exact .inr ⟨u, hut, hout u hut w hw hwt⟩
    · have hem := G.restrict_sub S u hw
      rw [e, mem_singleton] at hem
      exact .inl (hem.symm ▸ hv)
  intro y hy
  have hm : y ∈ A := he.symm ▸ (mem_sdiff.mp hy).1
  exact (mem_filter.mp hm).2.resolve_left (mem_sdiff.mp hy).2

/-- On a minimal shore containing a nonsingleton block, an interior bridge
cannot point towards the attachment. Its opposite shore has only singletons. -/
theorem Bridge.minimal_leaves (h : G.Bridge S x y) (hl : G.Linked 1)
    (hi : G.NoAdjacentSingletons) (ht : G.Block T) (hn : 1 < T.card) (hs : T ⊆ S)
    (hmin : ∀ U ⊂ S, (∃ a b, G.Bridge U a b) → ¬ G.HasNontrivialBlock U) :
    ∀ z ∈ S \ T, ∃ u ∈ T, G.nb z = {u} := by
  refine leaves_of_exits (h.left_linked hl) h.sub ht.1 hs ?_
  intro u hu w hw hw'
  obtain ⟨A, he⟩ := (h.left_linked hl).bridge_of_exit (ht.restrict hs) hu hw hw'
  have hx : x ∈ A := by
    by_contra hxa
    exact hmin A (h.ssub_of_inner he) ⟨u, w, h.lift_left he hxa⟩
      ⟨T, ht, hn, he.block_subset (ht.restrict hs) hu he.src⟩
  have hb := h.lift_left he.swap (fun hm => (mem_sdiff.mp hm).2 hx)
  exact hb.nb_of_small hi (hmin _ (h.ssub_of_inner he.swap) ⟨w, u, hb⟩)

theorem Bridge.src_of_leaves (h : G.Bridge S x y) (hs : T ⊆ S)
    (ho : ∀ z ∈ S \ T, ∃ u ∈ T, G.nb z = {u}) : x ∈ T := by
  by_contra hn
  obtain ⟨u, hu, he⟩ := ho x (mem_sdiff.mpr ⟨h.src, hn⟩)
  have hm := h.edge
  rw [he, mem_singleton] at hm
  exact (mem_sdiff.mp h.dst).2 (hm.symm ▸ hs hu)

/-- There is a nonsingleton block with at most one edge leading anywhere
other than a singleton leaf. The possible exceptional edge is a bridge
incident directly to the selected block. -/
theorem Linked.end_nontrivial (hl : G.Linked 1) (hn : ∃ T, G.Block T ∧ 1 < T.card)
    (hi : G.NoAdjacentSingletons) :
    ∃ T S, G.Block T ∧ 1 < T.card ∧ T ⊆ S ∧
      (S = G.verts ∨ ∃ a b, G.Bridge S a b ∧ a ∈ T) ∧
      ∀ y ∈ S \ T, ∃ x ∈ T, G.nb y = {x} := by
  obtain ⟨A, ha, hn'⟩ := hn
  by_cases he : A = G.verts
  · subst A
    refine ⟨G.verts, G.verts, ha, hn', Subset.refl _, .inl rfl, ?_⟩
    intro y hy
    exact ((mem_sdiff.mp hy).2 (mem_sdiff.mp hy).1).elim
  obtain ⟨B, u, w, hb, _, hs⟩ := hl.bridge_at_block ha he
  obtain ⟨S, ⟨x, y, h⟩, ⟨T, ht, hc, hsub⟩, hmin⟩ :=
    G.min_bridge G.HasNontrivialBlock ⟨B, ⟨u, w, hb⟩, A, ha, hn', hs⟩
  have ho := h.minimal_leaves hl hi ht hc hsub hmin
  exact ⟨T, S, ht, hc, hsub, .inr ⟨x, y, h, h.src_of_leaves hsub ho⟩, ho⟩

end Chroma.Frame
end

/- SplicePalette -/
section
/-! Port choices on a shore of a cut. After putting the deleted joint at
infinity, the other joint is finite. Complete its arm to infinity. There are
two choices at the deleted joint, so one choice differs from the far end of
that completed arm. Distinct ordered pairs of finite colours can be matched. -/
namespace Chroma
open Finset

theorem ArmFit.permute {m : ℕ} {a b c d : Hue} (h : ArmFit m a b c d)
    (e : Equiv.Perm Hue) (he : e topHue = topHue) : ArmFit m (e a) (e b) (e c) (e d) := by
  have hc : ({topHue,e a,e c} : Finset Hue).card = ({topHue,a,c} : Finset Hue).card := by
    rw [← card_image_of_injective ({topHue,a,c} : Finset Hue) e.injective,
      image_insert,image_insert,image_singleton,he]
  have ht (t : Hue) : e t = topHue ↔ t = topHue :=
    ⟨fun h' => e.injective (h'.trans he.symm),fun h' => (congrArg e h').trans he⟩
  simpa only [ArmFit,hc,Ne,ht,e.injective.eq_iff] using h

theorem move_finite_pair {a b c d : Hue} (ha : a ≠ topHue) (hb : b ≠ topHue)
    (hc : c ≠ topHue) (hd : d ≠ topHue) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ e : Equiv.Perm Hue, e topHue = topHue ∧ e a = c ∧ e b = d := by
  let u := Equiv.swap a c
  have hu : u topHue = topHue := Equiv.swap_apply_of_ne_of_ne ha.symm hc.symm
  have hua : u a = c := Equiv.swap_apply_left _ _
  have hcb : c ≠ u b := hua ▸ u.injective.ne hab
  have hub : u b ≠ topHue := hu ▸ u.injective.ne hb
  refine ⟨u.trans (Equiv.swap (u b) d),?_,?_,Equiv.swap_apply_left _ _⟩
  · change Equiv.swap (u b) d (u topHue) = topHue
    rw [hu,Equiv.swap_apply_of_ne_of_ne hub.symm hd.symm]
  · change Equiv.swap (u b) d (u a) = c
    rw [hua,Equiv.swap_apply_of_ne_of_ne hcb hcd]

namespace Frame
variable {V : Type} {G : Frame V} {x y : V} {c : V → Hue} {s t : Hue}

structure BiRooted (G : Frame V) (c : V → Hue) (x y : V) (s t : Hue) : Prop where
  proper : G.Proper c
  left : G.Front c x s
  right : G.Front c y t
  rest : ∀ v ∈ G.verts, v ≠ x → v ≠ y → G.Local c v

theorem BiRooted.swap (h : G.BiRooted c x y s t) : G.BiRooted c y x t s :=
  ⟨h.proper,h.right,h.left,fun v hv hy hx => h.rest v hv hx hy⟩

theorem BiRooted.permute (h : G.BiRooted c x y s t) (e : Equiv.Perm Hue)
    (he : e topHue = topHue) : G.BiRooted (e ∘ c) x y (e s) (e t) :=
  ⟨fun _ _ ha => e.injective.ne (h.proper ha),h.left.permute e he,h.right.permute e he,
    fun v hv hx hy => (h.rest v hv hx hy).permute e he⟩

/-- Replace all the marks created by deletion of one vertex by an actual
neighbour of colour infinity. Only the restored vertex is left unchecked. -/
theorem filled_erase_top [DecidableEq V] {S : Finset V}
    (h : (G.restrict (S.erase x)).Filled) :
    ∃ f, f x = topHue ∧ (G.restrict S).Proper f ∧
      ∀ u ∈ (G.restrict S).verts, u ≠ x → (G.restrict S).Local f u := by
  obtain ⟨c,hc⟩ := h
  let H := G.restrict S
  let K := G.restrict (S.erase x)
  let f := fun u => if u = x then topHue else c u
  have fx : f x = topHue := ite_eq_left rfl
  have fo (u : V) (hu : u ≠ x) : f u = c u := ite_eq_right hu
  have hnb {u : V} (hu : u ≠ x) : K.nb u = (H.nb u).erase x := by
    ext v
    simp only [K,H,restrict_mem,mem_erase,hu,ne_eq,not_false_eq_true,true_and]
    exact ⟨fun e => ⟨e.2.2.1,e.1,e.2.1,e.2.2.2⟩,fun e => ⟨e.2.1,e.2.2.1,e.1,e.2.2.2⟩⟩
  have hk {u : V} (hv : u ∈ H.verts) (hu : u ≠ x) : K.Local c u :=
    hc.2 u (mem_inter.mpr ⟨(mem_inter.mp hv).1,mem_erase.mpr ⟨hu,(mem_inter.mp hv).2⟩⟩)
  have touch {u : V} (he : x ∈ H.nb u) :
      c u ≠ topHue ∧ (insert topHue ((K.nb u).image c)).card = 2 := by
    have he' : (K.nb u).card ≠ 3 := by
      rw [hnb (H.ne he),card_erase_of_mem he]
      have := H.bound u
      omega
    have hloc := hk (H.src he) (H.ne he)
    rw [Local,ite_eq_right he'] at hloc
    exact hloc
  refine ⟨f,fx,?_,?_⟩
  · intro u v he
    change v ∈ H.nb u at he
    by_cases hu : u = x
    · subst u
      rw [fx,fo v (H.ne he).symm]
      exact (touch (H.symm he)).1.symm
    by_cases hv : v = x
    · subst v
      rw [fx,fo u hu]
      exact (touch he).1
    rw [fo u hu,fo v hv]
    apply hc.1
    change v ∈ K.nb u
    rw [hnb hu]
    exact mem_erase.mpr ⟨hv,he⟩
  · intro u hv hu
    change H.Local f u
    have same : (K.nb u).image f = (K.nb u).image c := by
      refine image_congr fun v e => fo v ?_
      rw [hnb hu] at e
      exact (mem_erase.mp e).1
    by_cases he : x ∈ H.nb u
    · have heq : (H.nb u).image f = insert topHue ((K.nb u).image c) := by
        have hsplit : H.nb u = insert x (K.nb u) := by rw [hnb hu,insert_erase he]
        rw [hsplit,image_insert,fx,same]
      rw [Local,fo u hu,heq,insert_idem]
      split
      · exact (touch he).2
      · exact touch he
    · have heq : K.nb u = H.nb u := by rw [hnb hu,erase_eq_of_notMem he]
      rw [Local,← heq,same,fo u hu]
      exact hk hv hu

private theorem send_finite_arm (hp : G.Proper c) (hl : G.Local c y)
    (hd : (G.nb y).card = 2) (n : ℕ) :
    ∃ t u, G.Front c y t ∧ u ≠ topHue ∧ ArmFit n (c y) t topHue u := by
  have ht := hl.front_top hd.le
  have hy := ht.1
  by_cases hn : n = 0
  · subst n
    exact ⟨topHue,c y,ht,hy,armFit_zero.mpr ⟨hy,rfl,rfl⟩⟩
  obtain ⟨t,ht',hf⟩ := hp.front_finite hy hd.le
  by_cases he : n % 2 = 0
  · exact ⟨t,c y,hf,hy,(armFit_even (by omega) he).mpr
      ⟨hf.1,hy.symm,ht',hy,hf.1.symm,.inl rfl,.inr rfl⟩⟩
  refine ⟨t,t,hf,ht',?_⟩
  by_cases ho : n = 1
  · subst n
    refine armFit_one.mpr ⟨hf.1,ht'.symm,ht',ht',rfl,?_⟩
    rw [pair_comm (c y) topHue,insert_idem,card_pair hy.symm]
  exact (armFit_odd (by omega) (by omega)).mpr
    ⟨hf.1,ht'.symm,ht',ht',rfl,.inr (.inr rfl)⟩

private theorem choose_cross_pair (hp : G.Proper c) (hc : c x = topHue)
    (hl : ∀ u ∈ G.verts, u ≠ x → G.Local c u)
    (hx : (G.nb x).card = 2) (hy : (G.nb y).card = 2)
    (hxy : x ≠ y) (n : ℕ) :
    ∃ s t u, G.BiRooted c x y s t ∧ ArmFit n (c y) t topHue u ∧
      s ≠ topHue ∧ u ≠ topHue ∧ s ≠ u := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (G.nb y).card by omega)
  obtain ⟨t,u,hf,hu,harm⟩ := send_finite_arm hp (hl y (G.src hi) hxy.symm) hy n
  have hv : G.Valid c := by
    refine ⟨hp,fun v h hd => ?_⟩
    have hvx : v ≠ x := by rintro rfl; omega
    have he := hl v h hvx
    rwa [Local,ite_eq_left hd] at he
  obtain ⟨s,r,hsr,hs,hr⟩ := two_allow hv x
  obtain ⟨q,hq,hqu⟩ : ∃ q, G.Allow c x q ∧ q ≠ u := by
    by_cases h : s = u
    · exact ⟨r,hr,fun e => hsr (h.trans e.symm)⟩
    exact ⟨s,hs,h⟩
  have front : G.Front c x q := ⟨hq.1,by rw [ite_eq_left hx]; exact hq.2 hx⟩
  exact ⟨q,t,u,⟨hp,front,hf,fun v h h' _ => hl v h h'⟩,harm,
    fun e => hq.1 (hc.trans e.symm),hu,hqu⟩

/-- Two opposite deletions suffice, independently of the lengths of the
two crossing arms. -/
theorem erase_pair_birooted [DecidableEq V] {S T : Finset V} {z w : V}
    (hx : ((G.restrict S).nb x).card = 2) (hy : ((G.restrict S).nb y).card = 2)
    (hz : ((G.restrict T).nb z).card = 2) (hw : ((G.restrict T).nb w).card = 2)
    (hxy : x ≠ y) (hzw : z ≠ w) (m n : ℕ)
    (hX : (G.restrict (S.erase x)).Filled) (hZ : (G.restrict (T.erase w)).Filled) :
    ∃ c d s t p q, (G.restrict S).BiRooted c x y s t ∧
      (G.restrict T).BiRooted d z w p q ∧ ArmFit m (c x) s (d z) p ∧
      ArmFit n (c y) t (d w) q := by
  obtain ⟨c,hcx,hcp,hcl⟩ := filled_erase_top hX
  obtain ⟨d,hdw,hdp,hdl⟩ := filled_erase_top hZ
  obtain ⟨s,t,u,hXY,h₁,hs,hu,hsu⟩ := choose_cross_pair hcp hcx hcl hx hy hxy n
  obtain ⟨q,p,v,hWZ,h₂,hq,hv,hqv⟩ := choose_cross_pair hdp hdw hdl hw hz hzw.symm m
  obtain ⟨e,he,heq,hev⟩ := move_finite_pair hq hv hu hs hqv hsu.symm
  refine ⟨c,e ∘ d,s,t,e p,e q,hXY,(hWZ.permute e he).swap,?_,?_⟩
  · have h := (h₂.permute e he).symm
    rw [he,hev] at h
    rw [hcx]
    exact h
  · rw [Function.comp_apply,hdw,he,heq]
    exact h₁

end Frame
end Chroma
end

/- BlockBad -/
section
/-! Restrictions on a connected uncolourable marked frame. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T : Finset V} {x y : V}

omit [DecidableEq V] in
theorem softAll_of_card_one (hc : G.verts.card = 1) : G.SoftAll := by
  obtain ⟨x, hx⟩ := card_eq_one.mp hc
  have he : ∀ u ∈ G.verts, u = x := fun u hu => mem_singleton.mp (hx ▸ hu)
  have hp : G.Proper (fun _ => (0 : Hue)) := by
    intro u w h
    exact (G.ne h ((he u (G.src h)).trans (he w (G.sub h)).symm)).elim
  intro v hv hd
  exact soft_of_proper hp (by decide)
    (fun u hu hn => (hn ((he u hu).trans (he v hv).symm)).elim) hd

theorem Block.softAll_of_one (ht : G.Block T) (hc : T.card = 1) :
    (G.restrict T).SoftAll :=
  softAll_of_card_one (by rwa [G.restrict_verts ht.2.1])

theorem block_singleton (hx : x ∈ G.verts) (hd : (G.nb x).card ≤ 1) : G.Block {x} := by
  refine ⟨singleton_nonempty _, singleton_subset_iff.mpr hx, G.restrict_single_linked hx, ?_⟩
  intro T ht hs hl
  have hc : G.cross {x} ≤ 1 := by rwa [G.cross_single]
  exact Subset.antisymm
    (linked_side ht hl hc (hs (mem_singleton_self _)) (mem_singleton_self _)) hs

theorem Linked.noAdjacentSingletons (hl : G.Linked 1) (hp : G.BlocksLive)
    (hb : ¬ G.Filled) : G.NoAdjacentSingletons := by
  intro x y hx hy he
  have hn : ({x} : Finset V) ≠ {y} :=
    fun e => G.ne he (mem_singleton.mp (e ▸ mem_singleton_self x))
  exact hb (hl.filled_of_adj_soft hp hx hy hn (mem_singleton_self _) (mem_singleton_self _)
    he (hx.softAll_of_one (card_singleton _)) (hy.softAll_of_one (card_singleton _)))

theorem Linked.nontrivial_block (hl : G.Linked 1) (hn : 1 < G.verts.card)
    (hi : G.NoAdjacentSingletons) : ∃ T, G.Block T ∧ 1 < T.card := by
  by_contra hp
  have one : ∀ u ∈ G.verts, G.Block {u} := by
    intro u hu
    obtain ⟨T, ⟨ht, hm⟩, _⟩ := G.unique_block hu
    have hc : ¬ 1 < T.card := fun he => hp ⟨T, ht, he⟩
    have := card_pos.mpr ht.1
    obtain ⟨v, rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
    obtain rfl := mem_singleton.mp hm
    exact ht
  obtain ⟨u, v, hu, hv, hne⟩ := one_lt_card_iff.mp hn
  have hs : {u} ⊂ G.verts :=
    ⟨singleton_subset_iff.mpr hu, fun e => hne (mem_singleton.mp (e hv)).symm⟩
  obtain ⟨x, _, y, he, _⟩ := hl.exists_exit hs (singleton_nonempty _)
  exact hi (one x (G.src he)) (one y (G.sub he)) he

theorem Linked.filled_of_tree (hl : G.Linked 1) (hn : 1 < G.verts.card)
    (h : ∀ T, G.Block T → T.card = 1) : G.Filled := by
  have hp : G.BlocksLive := fun T ht => (ht.softAll_of_one (h T ht)).liveAll
  by_contra hb
  obtain ⟨T, ht, hc⟩ := hl.nontrivial_block hn (hl.noAdjacentSingletons hp hb)
  exact hc.ne' (h T ht)

theorem Bridge.not_filled (h : G.Bridge S x y) (hl : G.Linked 1) (hp : G.BlocksLive)
    (hb : ¬ G.Filled) : ¬ (G.restrict S).Filled :=
  fun hf => hb (h.filled_live hf (h.swap.live_of_blocks hl hp))

theorem Linked.not_soft_of_leaf (hl : G.Linked 1) (hp : G.BlocksLive) (hb : ¬ G.Filled)
    (ht : G.Block T) (hx : x ∈ T) (hy : y ∉ T) (he : G.nb y = {x}) :
    ¬ (G.restrict T).Soft x := by
  have hxy : x ∈ G.nb y := he.symm ▸ mem_singleton_self _
  have hd : (G.nb y).card ≤ 1 := by rw [he, card_singleton]
  have hby := block_singleton (G.src hxy) hd
  have hne : T ≠ {y} := fun e => hy (e.symm ▸ mem_singleton_self y)
  have hm := hby.softAll_of_one (card_singleton _) y (by
    rw [G.restrict_verts hby.2.1]
    exact mem_singleton_self _) ((card_le_card (G.restrict_sub {y} y)).trans (by omega))
  exact fun hs => hb (hl.filled_of_adj_ports hp ht hby hne hx (mem_singleton_self _)
    (G.symm hxy) hs hm)

/-- Every leaf attached to the selected block sits at a port where that
block cannot realize a finite pair. -/
theorem Linked.bad_end (hl : G.Linked 1) (hp : G.BlocksLive) (hn : 1 < G.verts.card)
    (hb : ¬ G.Filled) :
    ∃ T S, G.Block T ∧ 1 < T.card ∧ T ⊆ S ∧ ¬ (G.restrict T).Filled ∧
      (S = G.verts ∨ ∃ a b, G.Bridge S a b ∧ a ∈ T) ∧
      ∀ y ∈ S \ T, ∃ x ∈ T, G.nb y = {x} ∧ ¬ (G.restrict T).Soft x := by
  have hi := hl.noAdjacentSingletons hp hb
  obtain ⟨T, S, ht, hc, hs, he, ho⟩ := hl.end_nontrivial (hl.nontrivial_block hn hi) hi
  refine ⟨T, S, ht, hc, hs, fun hf => hb (hl.filled_of_block hp ht hf), he, ?_⟩
  intro y hy
  obtain ⟨x, hx, hn'⟩ := ho y hy
  exact ⟨x, hx, hn', hl.not_soft_of_leaf hp hb ht hx (mem_sdiff.mp hy).2 hn'⟩

end Chroma.Frame
end

/- BlockSmall -/
section
/-! Consequences of the block count for few boundary slots. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T : Finset V} {x y : V}

/-- Each block consumes one slot in addition to the two global slots.
The excess is exactly the number of spare slots. -/
theorem P3.block_excess (hp : G.P3) (hl : G.Linked 1) (h : ¬ G.Linked 2) :
    (∑ T ∈ G.blocks, (G.boundary T - 3)) + G.blocks.card + 2 = G.holes := by
  obtain ⟨S, x, y, he⟩ := hl.exists_bridge h
  have hn : G.verts.Nonempty := ⟨x, he.sub he.src⟩
  have hs : (∑ T ∈ G.blocks, (G.boundary T - 3)) + ∑ _ ∈ G.blocks, 3 =
      ∑ T ∈ G.blocks, G.boundary T := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun T ht => ?_
    have hb := mem_blocks.mp ht
    exact Nat.sub_add_cancel (hp T (hb.ssub h) hb.1)
  rw [sum_const, smul_eq_mul, hl.sum_boundary_blocks hn] at hs
  have := card_pos.mpr (G.blocks_nonempty hn)
  omega

theorem P3.block_boundary_le (hp : G.P3) (hl : G.Linked 1) (ht : G.Block T) :
    G.boundary T + G.blocks.card ≤ G.holes + 1 := by
  by_cases hh : G.Linked 2
  · have hn := ht.1.mono ht.2.1
    rw [hh.block_eq ht, G.boundary_verts, hh.blocks_eq hn, card_singleton]
  have hc := hp.block_excess hl hh
  have hle : G.boundary T - 3 ≤ ∑ U ∈ G.blocks, (G.boundary U - 3) :=
    single_le_sum (f := fun U => G.boundary U - 3) (fun _ _ => Nat.zero_le _)
      (mem_blocks.mpr ht)
  omega

theorem Bridge.boundary_of_four (h : G.Bridge S x y) (hp : G.P3) (hc : G.holes ≤ 4) :
    G.holes = 4 ∧ G.boundary S = 3 ∧ G.boundary (G.verts \ S) = 3 := by
  have he := G.boundary_compl h.sub
  rw [h.cross_eq_one] at he
  have ha := hp S h.ssub ⟨x, h.src⟩
  have hb := hp _ h.swap.ssub ⟨y, h.dst⟩
  omega

theorem Bridge.block_of_four (h : G.Bridge S x y) (hp : G.P3) (hc : G.holes ≤ 4) :
    G.Block S := by
  apply h.leaf_iff.mpr
  apply (hp.restrict h.sub).linked_two
  rw [G.holes_restrict h.sub]
  exact (h.boundary_of_four hp hc).2.1.le

theorem Bridge.blocks_of_four (h : G.Bridge S x y) (hp : G.P3) (hc : G.holes ≤ 4) :
    G.blocks = {S, G.verts \ S} := by
  have ha := h.leaf_iff.mp (h.block_of_four hp hc)
  have hb := h.swap.leaf_iff.mp (h.swap.block_of_four hp hc)
  rw [h.blocks_union, ha.blocks_eq h.left_nonempty, hb.blocks_eq h.swap.left_nonempty,
    G.restrict_verts h.sub, G.restrict_verts h.swap.sub, singleton_union]

theorem P3.split_of_four (hp : G.P3) (hl : G.Linked 1) (hc : G.holes ≤ 4) :
    G.Linked 2 ∨ ∃ S x y, G.Bridge S x y ∧ G.blocks = {S, G.verts \ S} ∧
      G.boundary S = 3 ∧ G.boundary (G.verts \ S) = 3 := by
  by_cases hh : G.Linked 2
  · exact .inl hh
  obtain ⟨S, x, y, h⟩ := hl.exists_bridge hh
  exact .inr ⟨S, x, y, h, h.blocks_of_four hp hc, (h.boundary_of_four hp hc).2⟩

end Chroma.Frame
end

/- BorderTests -/
section
/-! The tests for a point and a triangle are independent of the
chosen port order and of all four colour names. -/
namespace Chroma.Border
open Finset
variable {p : Border 3}

private theorem point_image (p : Border 3) :
    ({(p 0).1, (p 1).1, (p 2).1} : Finset Hue) = univ.image (fun i => (p i).1) := by
  rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide, image_insert, image_insert,
    image_singleton]

theorem Point.reindex (h : p.Point) (σ : Equiv.Perm (Fin 3)) : (p.reindex σ).Point := by
  obtain ⟨hc, t, ht⟩ := h
  refine ⟨?_, t, fun i => ht (σ i)⟩
  have hi : univ.image (fun i => (p.reindex σ i).1) = univ.image (fun i => (p i).1) := by
    ext u
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨σ i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨σ.symm i, by simpa [Border.reindex] using hi⟩
  rw [point_image, hi, ← point_image, hc]

theorem Point.permute (h : p.Point) (e : Equiv.Perm Hue) : (p.permute e).Point := by
  obtain ⟨hc, t, ht⟩ := h
  refine ⟨?_, e t, fun i => (p.accepts_permute_iff e i t).mpr (ht i)⟩
  have hi := card_image_of_injective ({(p 0).1, (p 1).1, (p 2).1} : Finset Hue) e.injective
  rw [image_insert, image_insert, image_singleton] at hi
  exact hi.trans hc

theorem Face.reindex (h : p.Face) (σ : Equiv.Perm (Fin 3)) : (p.reindex σ).Face := by
  obtain ⟨u, hu, hv⟩ := h
  refine ⟨u ∘ σ, hu.comp σ.injective, fun i => ⟨(hv (σ i)).1, ?_⟩⟩
  obtain ⟨j, hj⟩ := (hv (σ i)).2
  exact ⟨σ.symm j, by simpa [Border.reindex] using hj⟩

theorem Face.permute (h : p.Face) (e : Equiv.Perm Hue) : (p.permute e).Face := by
  obtain ⟨u, hu, hv⟩ := h
  refine ⟨e ∘ u, e.injective.comp hu,
    fun i => ⟨(p.accepts_permute_iff e i (u i)).mpr (hv i).1, ?_⟩⟩
  obtain ⟨j, hj⟩ := (hv i).2
  exact ⟨j, congrArg e hj⟩

theorem point_permute_iff (p : Border 3) (e : Equiv.Perm Hue) :
    (p.permute e).Point ↔ p.Point :=
  ⟨fun h => by simpa only [permute_symm] using h.permute e.symm, fun h => h.permute e⟩

theorem point_reindex_iff (p : Border 3) (σ : Equiv.Perm (Fin 3)) :
    (p.reindex σ).Point ↔ p.Point :=
  ⟨fun h => by simpa only [reindex_symm] using h.reindex σ.symm, fun h => h.reindex σ⟩

theorem face_permute_iff (p : Border 3) (e : Equiv.Perm Hue) :
    (p.permute e).Face ↔ p.Face :=
  ⟨fun h => by simpa only [permute_symm] using h.permute e.symm, fun h => h.permute e⟩

theorem face_reindex_iff (p : Border 3) (σ : Equiv.Perm (Fin 3)) :
    (p.reindex σ).Face ↔ p.Face :=
  ⟨fun h => by simpa only [reindex_symm] using h.reindex σ.symm, fun h => h.reindex σ⟩

end Chroma.Border
end

/- BorderOrder -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} {G : Frame V} {n : ℕ} {a b : Fin n → V}
  {c : V → Hue} {p : Border n} {Q : Border n → Prop}

theorem Realizes.reindex (hp : G.Realizes a c p) (σ : Equiv.Perm (Fin n)) :
    G.Realizes (a ∘ σ) c (p.reindex σ) := by
  refine ⟨hp.proper, ?_, hp.good.reindex σ, fun i => hp.hue (σ i), fun i => hp.test (σ i)⟩
  intro x hx hn
  refine hp.localize x hx fun i => ?_
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hn (σ.symm i)

theorem Offers.reindex (hp : G.Offers a p) (σ : Equiv.Perm (Fin n)) :
    G.Offers (a ∘ σ) (p.reindex σ) := by
  obtain ⟨c, hc⟩ := hp
  exact ⟨c, hc.reindex σ⟩

theorem realizes_reindex_iff (σ : Equiv.Perm (Fin n)) :
    G.Realizes (a ∘ σ) c (p.reindex σ) ↔ G.Realizes a c p := by
  refine ⟨fun h => ?_, fun h => h.reindex σ⟩
  have he : (a ∘ σ) ∘ σ.symm = a := by funext i; simp
  simpa only [he, Border.reindex_symm] using h.reindex σ.symm

theorem offers_reindex_iff (σ : Equiv.Perm (Fin n)) :
    G.Offers (a ∘ σ) (p.reindex σ) ↔ G.Offers a p :=
  exists_congr fun _ => realizes_reindex_iff σ

theorem Covers.reindex (h : G.Covers a Q) (σ : Equiv.Perm (Fin n))
    (hq : ∀ p, Q p → Q (p.reindex σ.symm)) : G.Covers (a ∘ σ) Q := by
  intro p hp hQ
  obtain ⟨q, ho, hf⟩ := h _ (hp.reindex σ.symm) (hq p hQ)
  refine ⟨q.reindex σ, ho.reindex σ, ?_⟩
  exact (Border.fits_reindex_left_iff p q σ.symm).mp hf

theorem Covers.point_reindex {u : Fin 3 → V} (h : G.Covers u Border.Point)
    (σ : Equiv.Perm (Fin 3)) : G.Covers (u ∘ σ) Border.Point :=
  h.reindex σ fun _ hp => hp.reindex σ.symm

theorem Covers.face_reindex {u : Fin 3 → V} (h : G.Covers u Border.Face)
    (σ : Equiv.Perm (Fin 3)) : G.Covers (u ∘ σ) Border.Face :=
  h.reindex σ fun _ hp => hp.reindex σ.symm

theorem PortCut.reindex [DecidableEq V] {S : Finset V} (h : G.PortCut S a b)
    (σ : Equiv.Perm (Fin n)) : G.PortCut S (a ∘ σ) (b ∘ σ) := by
  refine ⟨h.sub, h.injA.comp σ.injective, h.injB.comp σ.injective,
    fun i => h.left (σ i), fun i => h.right (σ i), fun i => h.left3 (σ i),
    fun i => h.right3 (σ i), fun i => h.adj (σ i), ?_⟩
  intro x y hx hy hn
  obtain ⟨i, hi⟩ := h.only hx hy hn
  exact ⟨σ.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩

end Chroma.Frame
end

/- BorderMarked -/
section
/-! Kernel tests for coverage by marked colourings on the far shore.
The six changes of colour names all fix the colour of a mark. -/
namespace Chroma
namespace Border
open ThreeCut

def finiteColors : List ℕ := [228,216,225,201,210,198]

private theorem valid_finite : ∀ k ∈ finiteColors,
    pickHue k topHue.val = topHue ∧
    ∀ x y : Hue, pickHue k x.val = pickHue k y.val → x = y := by decide +kernel

theorem finite_perm (k : ℕ) (hk : k ∈ finiteColors) :
    ∃ e : Equiv.Perm Hue, e topHue = topHue ∧ ∀ p, recolor k p = p.permute e := by
  let f : Hue → Hue := fun x => pickHue k x.val
  have hi : Function.Injective f := fun x y => (valid_finite k hk).2 x y
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),
    (valid_finite k hk).1, fun _ => rfl⟩

def demand (face : Bool) : ℕ := goodMask &&& (if face then faceMask else pointMask)

theorem demand_iff (face : Bool) {w : ℕ} (hw : w < 4096) :
    (demand face).testBit w = true ↔ (read w).Good ∧
      (if face then Face else Point) (read w) := by
  rw [demand, Nat.testBit_and, Bool.and_eq_true, goodMask_iff hw]
  cases face
  · exact and_congr Iff.rfl (pointMask_iff hw)
  · exact and_congr Iff.rfl (faceMask_iff hw)

def markFits (q : ℕ) : ℕ :=
  unionBits (fun k => fitMask (recolor k (read q))) finiteColors

def markCheck (face : Bool) (qs : List ℕ) : Bool :=
  demand face &&& unionBits markFits qs == demand face

theorem markCheck_sound {face : Bool} {qs : List ℕ} (h : markCheck face qs = true)
    {p : Border 3} (hp : p.Good) (ht : (if face then Face else Point) p) :
    ∃ q ∈ qs, ∃ e : Equiv.Perm Hue, e topHue = topHue ∧ p.Fits ((read q).permute e) := by
  rw [markCheck, beq_iff_eq] at h
  have hd : (demand face &&& unionBits markFits qs).testBit (write p) = true := by
    rw [h, demand_iff face (write_lt p), read_write]
    exact ⟨hp, ht⟩
  rw [Nat.testBit_and, Bool.and_eq_true, unionBits_iff] at hd
  obtain ⟨q, hq, hf⟩ := hd.2
  rw [markFits, unionBits_iff] at hf
  obtain ⟨k, hk, he⟩ := hf
  obtain ⟨e, ht', hcol⟩ := finite_perm k hk
  rw [fitMask_iff _ (write_lt p), read_write, hcol] at he
  exact ⟨q, hq, e, ht', he⟩

end Border
namespace Frame

theorem covers_markCheck {V : Type} {G : Frame V} {a : Fin 3 → V}
    {face : Bool} {qs : List ℕ}
    (ho : ∀ w ∈ qs, G.Offers a (Border.read w)) (h : Border.markCheck face qs = true) :
    G.Covers a (if face then Border.Face else Border.Point) := by
  intro p hp ht
  obtain ⟨q, hq, e, he, hf⟩ := Border.markCheck_sound h hp ht
  exact ⟨_, (ho q hq).permute e he, hf⟩

end Frame
end Chroma
end

/- AttachOpen -/
section
/-! Attach a rooted shore while preserving all vertex colours on both
sides. Only the near endpoint remains open. -/
namespace Chroma.Frame.Bridge
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {y z : V}
  {a b c : V → Hue}

private theorem open_local (h : G.Bridge S y z) (hc : ∀ q ∈ S, c q = a q)
    {w : V} (hw : w ∈ S) (hw' : w ≠ y) (ha : (G.restrict S).Local a w) :
    G.Local c w := by
  rw [Local,h.nb_else hw hw',hc w hw,
    image_congr (fun q hq => hc q (G.restrict_mem.mp hq).2.2)]
  exact ha

theorem attach_open (h : G.Bridge S y z) (ha : (G.restrict S).Proper a)
    (hr : ∀ w ∈ (G.restrict S).verts, w ≠ y → (G.restrict S).Local a w)
    (hb : (G.restrict (G.verts \ S)).Rooted b z (a y)) :
    ∃ c, (∀ w ∈ S, c w = a w) ∧ (∀ w ∈ G.verts \ S, c w = b w) ∧ G.Proper c ∧
      ∀ w ∈ G.verts, w ≠ y → G.Local c w := by
  let f := fun w => if w ∈ S then a w else b w
  have l : ∀ w ∈ S, f w = a w := fun w hw => ite_eq_left hw
  have r : ∀ w ∈ G.verts \ S, f w = b w := fun w hw => ite_eq_right (mem_sdiff.mp hw).2
  have ne : f y ≠ f z := by rw [l y h.src,r z h.dst]; exact hb.2.1.1.symm
  refine ⟨f,l,r,?_,?_⟩
  · intro q w he
    by_cases hq : q ∈ S
    · by_cases hw : w ∈ S
      · rw [l q hq,l w hw]
        exact ha (G.restrict_mem.mpr ⟨hq,he,hw⟩)
      obtain ⟨rfl,rfl⟩ := h.only hq hw he
      exact ne
    · by_cases hw : w ∈ S
      · obtain ⟨rfl,rfl⟩ := h.only hw hq (G.symm he)
        exact ne.symm
      have hq' := mem_sdiff.mpr ⟨G.src he,hq⟩
      have hw' := mem_sdiff.mpr ⟨G.sub he,hw⟩
      rw [r q hq',r w hw']
      exact hb.1 (G.restrict_mem.mpr ⟨hq',he,hw'⟩)
  · intro w hw hne
    by_cases hs : w ∈ S
    · exact h.open_local l hs hne (hr _ (mem_inter.mpr ⟨hw,hs⟩) hne)
    have hw' := mem_sdiff.mpr ⟨hw,hs⟩
    by_cases hz : w = z
    · subst w
      have hd : (G.nb z).card = 3 ↔ ((G.restrict (G.verts \ S)).nb z).card = 2 := by
        rw [h.swap.nb_card]
        omega
      simp only [Local,hd]
      rw [h.swap.nb_eq,image_insert,
        image_congr (fun q hq => r q (G.restrict_mem.mp hq).2.2),
        r z h.dst,l y h.src,insert_comm topHue]
      exact hb.2.1.2
    exact h.swap.open_local r hw' hz (hb.2.2 _ (mem_inter.mpr ⟨hw,hw'⟩) hz)

end Chroma.Frame.Bridge
end

/- RootSplit -/
section
/-! Exact marked-colourability criterion at a single bridge. -/
namespace Chroma.Frame
open Finset

variable {V : Type} {G : Frame V} {x : V} {c : V → Hue}

theorem Front.local_top (h : G.Front c x topHue) (hd : (G.nb x).card ≤ 2) :
    G.Local c x := by
  unfold Local
  rw [ite_eq_right (show (G.nb x).card ≠ 3 by omega)]
  refine ⟨h.1, ?_⟩
  have hh := h.2
  split at hh
  · exact hh
  · rw [insert_idem] at hh
    exact hh.2

theorem Rooted.marked_top (h : G.Rooted c x topHue) (hd : (G.nb x).card ≤ 2) :
    G.Marked c := by
  refine ⟨h.1, fun u hu => ?_⟩
  by_cases he : u = x
  · subst u
    exact h.2.1.local_top hd
  · exact h.2.2 u hu he

namespace Bridge

variable [DecidableEq V] {S : Finset V} {y : V}

/-- Cutting the edge makes the colour at its opposite endpoint the colour
of the virtual neighbour. -/
theorem rooted_shore (h : G.Bridge S x y) (hc : G.Marked c) :
    (G.restrict S).Rooted c x (c y) := by
  refine ⟨fun _ _ hh => hc.1 (G.restrict_mem.mp hh).2.1, ⟨hc.1 h.edge, ?_⟩, ?_⟩
  · have hf := hc.2 x (h.sub h.src)
    have he : (G.nb x).card = 3 ↔ ((G.restrict S).nb x).card = 2 := by
      rw [h.nb_card]
      omega
    simp only [he] at hf
    rw [h.nb_eq, image_insert, insert_comm topHue] at hf
    exact hf
  · intro u hu hn
    have hm := hc.2 u (mem_inter.mp hu).1
    rw [h.nb_else (mem_inter.mp hu).2 hn] at hm
    exact hm

/-- If an endpoint is infinite, its opposite shore is filled. Otherwise
both ordered boundary pairs can be chosen finite. -/
theorem filled_iff (h : G.Bridge S x y) :
    G.Filled ↔
      ((G.restrict S).Filled ∧ (G.restrict (G.verts \ S)).Live y) ∨
      ((G.restrict S).Live x ∧ (G.restrict (G.verts \ S)).Filled) ∨
      ((G.restrict S).Soft x ∧ (G.restrict (G.verts \ S)).Soft y) := by
  constructor
  · rintro ⟨f, hf⟩
    have ha := h.rooted_shore hf
    have hb := h.swap.rooted_shore hf
    by_cases hy : f y = topHue
    · have hx : f x ≠ topHue := fun e => hf.1 h.edge (e.trans hy.symm)
      rw [hy] at ha
      exact .inl ⟨⟨f, ha.marked_top h.port⟩, f, f x, hx, hb⟩
    by_cases hx : f x = topHue
    · rw [hx] at hb
      exact .inr (.inl ⟨⟨f, f y, hy, ha⟩, f, hb.marked_top h.swap.port⟩)
    exact .inr (.inr ⟨⟨f, f y, hy, hx, ha⟩, f, f x, hx, hy, hb⟩)
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact h.filled_live ha hb
    · exact h.swap.filled_live hb (by rw [h.compl_compl]; exact ha)
    · exact h.soft_soft ha hb

end Bridge
end Chroma.Frame
end

/- BorderLink -/
section
/-! A three-port shore can absorb an arm on two of its ports when the
remaining port accepts the virtual neighbour of colour infinity. -/
namespace Chroma
namespace Border

private def linkCycles : List (Fin 3 × Fin 3 × Fin 3) := [(0,1,2),(1,2,0),(2,0,1)]

private def linkAllows (p : Border 3) (i : Fin 3) (s : Hue) : Bool :=
  s.val != (p i).1.val && s.val != (p i).2.val

private theorem linkAllows_iff (p : Border 3) (i : Fin 3) (s : Hue) :
    linkAllows p i s = true ↔ p.Accepts i s := by
  simp [linkAllows,Accepts,Fin.val_inj]

private def linkTrial (p : Border 3) (i j k : Fin 3) (m : ℕ) : Bool :=
  linkAllows p k topHue &&
    ([0,1,2] : List Hue).any fun s => linkAllows p i s &&
      ([0,1,2] : List Hue).any fun q => linkAllows p j q &&
        fastFit m (p i).1.val s.val (p j).1.val q.val

def linkCheck (qs : List ℕ) : Bool :=
  linkCycles.all fun e => [1,2].all fun m =>
    qs.any fun w => linkTrial (read w) e.1 e.2.1 e.2.2 m

private theorem linkPorts : ∀ i j : Fin 3, i ≠ j →
    ∃ k : Fin 3, (∀ l, l ≠ i → l ≠ j → l = k) ∧
      ((i,j,k) ∈ linkCycles ∨ (j,i,k) ∈ linkCycles) := by
  intro i j hij
  refine ⟨-(i+j), ?_, ?_⟩
  · revert hij j i
    decide
  simp only [linkCycles, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  revert hij j i
  decide

end Border

namespace Frame
variable {V : Type} {G : Frame V} {t : Fin 3 → V} {qs : List ℕ}

def Links (G : Frame V) (t : Fin 3 → V) : Prop :=
  ∀ i j : Fin 3, i ≠ j → ∀ m : ℕ, 0 < m →
    ∃ p, G.Offers t p ∧ (∀ k, k ≠ i → k ≠ j → p.Accepts k topHue) ∧
      ∃ s q, p.Accepts i s ∧ p.Accepts j q ∧ ArmFit m (p i).1 s (p j).1 q

theorem Links.of_lift {U : Type} {H : Frame U} {a : Fin 3 → U} (h : H.Links a)
    (hl : ∀ p, H.Offers a p → G.Offers t p) : G.Links t := by
  intro i j hij m hm
  obtain ⟨p, ho, hp⟩ := h i j hij m hm
  exact ⟨p, hl p ho, hp⟩

theorem Links.reindex (h : G.Links t) (σ : Equiv.Perm (Fin 3)) : G.Links (t ∘ σ) := by
  intro i j hij m hm
  obtain ⟨p, ho, hp, hs⟩ := h (σ i) (σ j) (σ.injective.ne hij) m hm
  exact ⟨p.reindex σ, ho.reindex σ, fun k hi hj =>
    hp (σ k) (σ.injective.ne hi) (σ.injective.ne hj), hs⟩

theorem Links.birooted (h : G.Links t) (hd : ∀ i, (G.nb (t i)).card = 2)
    {i j : Fin 3} {m : ℕ} (hne : i ≠ j) (hm : 0 < m) :
    ∃ c s q, G.BiRooted c (t i) (t j) s q ∧ ArmFit m (c (t i)) s (c (t j)) q := by
  obtain ⟨p, ⟨c,hc⟩, hp, s, q, hs, hq, ha⟩ := h i j hne m hm
  refine ⟨c,s,q,⟨hc.proper,(hc.test i s).mpr hs,(hc.test j q).mpr hq,?_⟩,?_⟩
  · intro x hx hi hj
    by_cases ht : ∀ k, x ≠ t k
    · exact hc.localize x hx ht
    push Not at ht
    obtain ⟨k,rfl⟩ := ht
    exact ((hc.test k topHue).mpr (hp k (fun e => hi (congrArg t e))
      (fun e => hj (congrArg t e)))).local_top (hd k).le
  · rwa [hc.hue i,hc.hue j]

open Border in
theorem linkCheck_sound (ho : ∀ w ∈ qs, G.Offers t (Border.read w))
    (h : Border.linkCheck qs = true) : G.Links t := by
  intro i j hij m hm
  obtain ⟨k,hk,he⟩ := linkPorts i j hij
  let n := if m % 2 = 1 then 1 else 2
  have hn : n ∈ [1,2] := by unfold n; split <;> simp
  have extend {a b c d : Hue} (ha : ArmFit n a b c d) : ArmFit m a b c d := by
    unfold n at ha
    split at ha
    · exact ha.extend_odd (by assumption)
    · exact ha.extend_even hm (by omega)
  have aux (u v : Fin 3) (e : (u,v,k) ∈ linkCycles) :
      ∃ p, G.Offers t p ∧ p.Accepts k topHue ∧
        ∃ s q, p.Accepts u s ∧ p.Accepts v q ∧ ArmFit m (p u).1 s (p v).1 q := by
    have hx := List.all_eq_true.mp (List.all_eq_true.mp h _ e) n hn
    simp only [List.any_eq_true,linkTrial,Bool.and_eq_true,linkAllows_iff,fastFit_iff] at hx
    obtain ⟨w,hw,hk',s,_,hs,q,_,hq,ha⟩ := hx
    exact ⟨read w,ho w hw,hk',s,q,hs,hq,extend ha⟩
  rcases he with he|he
  · obtain ⟨p,hp,ht,hs⟩ := aux i j he
    exact ⟨p,hp,fun l hi hj => (hk l hi hj).symm ▸ ht,hs⟩
  obtain ⟨p,hp,ht,s,q,hs,hq,ha⟩ := aux j i he
  exact ⟨p,hp,fun l hi hj => (hk l hi hj).symm ▸ ht,q,s,hq,hs,ha.symm⟩

end Frame
end Chroma
end

/- BorderSearch -/
section
/-! Start with a face on the right. Given right-hand borders, the
current bit set collects all borders on the left fitting one of them.
Stop when this set includes an entire requirement on the left. -/
namespace Chroma.Border.ThreeCut

def triangle : ℕ := goodMask &&& faceMask

theorem all_faces : contains triangle (plans.flatMap Prod.fst) = true := by
  decide +kernel

def requirements : List ℕ := [middleMask 0, middleMask 1, middleMask 2,
    mutualMask 0 1, mutualMask 0 2, mutualMask 1 2, triangle]

def compatible (q : ℕ) : ℕ :=
  unionBits (fun k => fitMask (recolor k (read q))) colors

def complete (z : ℕ) : Bool := requirements.any fun m => m &&& z == m

def search (z : ℕ) : List (Fin 3) → Bool
  | [] => complete z
  | i :: is => complete z || (middles i).all (fun q => search (z ||| compatible q) is)

theorem exhausted : plans.all (fun t => t.1.all (fun q => search (compatible q) t.2)) = true := by
  decide +kernel

end Chroma.Border.ThreeCut
end

/- BorderSearchProof -/
section
/-! Correctness of the finite search. No one border on either side
needs to satisfy more than one of the hypotheses. -/
namespace Chroma.Border.ThreeCut
variable {A B : Border 3 → Prop} {m z y : ℕ}

def Meets (A : Border 3 → Prop) (m : ℕ) : Prop :=
  ∃ w < 4096, A (read w) ∧ m.testBit w = true

def Stable (B : Border 3 → Prop) : Prop :=
  ∀ ⦃q : Border 3⦄, B q → ∀ e : Equiv.Perm Hue, B (q.permute e)

def Covered (B : Border 3 → Prop) (z : ℕ) : Prop :=
  ∀ w < 4096, z.testBit w = true → ∃ q, B q ∧ (read w).Fits q

theorem Meets.pick (h : Meets B m) (hb : Stable B) {qs : List ℕ}
    (hc : contains m qs = true) : ∃ q ∈ qs, B (read q) := by
  obtain ⟨_, _, ht, hw⟩ := h
  obtain ⟨q, hq, e, he⟩ := recover hc hw
  exact ⟨q, hq, he ▸ hb ht e⟩

theorem Stable.compatible (h : Stable B) {q : ℕ} (hq : B (read q)) :
    Covered B (compatible q) := by
  intro w hw ht
  rw [ThreeCut.compatible, unionBits_iff] at ht
  obtain ⟨k, hk, hf⟩ := ht
  obtain ⟨e, he⟩ := recolor_perm k hk (read q)
  rw [he] at hf
  exact ⟨_, h hq e, fitMask_sound _ hw hf⟩

theorem Covered.join (hz : Covered B z) (hy : Covered B y) :
    Covered B (z ||| y) := by
  intro w hw h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (hz w hw) (hy w hw)

theorem Covered.finish (hz : Covered B z) (ha : ∀ m ∈ requirements, Meets A m)
    (hc : complete z = true) : ∃ p q, A p ∧ B q ∧ p.Fits q := by
  rw [complete, List.any_eq_true] at hc
  obtain ⟨m, hm, he⟩ := hc
  obtain ⟨w, hw, hp, ht⟩ := ha m hm
  have hx : (m &&& z).testBit w = true := by rw [beq_iff_eq.mp he, ht]
  rw [Nat.testBit_and, Bool.and_eq_true] at hx
  obtain ⟨q, hq, hf⟩ := hz w hw hx.2
  exact ⟨_, q, hp, hq, hf⟩

theorem search_sound (ha : ∀ m ∈ requirements, Meets A m)
    (hb : Stable B) (hm : ∀ i, Meets B (middleMask i)) (is : List (Fin 3))
    (hz : Covered B z) (hs : search z is = true) :
    ∃ p q, A p ∧ B q ∧ p.Fits q := by
  induction is generalizing z with
  | nil => exact hz.finish ha hs
  | cons i is ih =>
    rw [search, Bool.or_eq_true, List.all_eq_true] at hs
    rcases hs with hs | hs
    · exact hz.finish ha hs
    · obtain ⟨q, hq, ho⟩ := (hm i).pick hb (all_middles i)
      exact ih (hz.join (hb.compatible ho)) (hs q hq)

theorem pair (ha : ∀ m ∈ requirements, Meets A m)
    (hb : Stable B) (hm : ∀ i, Meets B (middleMask i)) (hf : Meets B triangle) :
    ∃ p q, A p ∧ B q ∧ p.Fits q := by
  obtain ⟨q, hq, ho⟩ := hf.pick hb all_faces
  obtain ⟨t, ht, hqt⟩ := List.mem_flatMap.mp hq
  have hs := List.all_eq_true.mp (List.all_eq_true.mp exhausted t ht) q hqt
  exact search_sound ha hb hm t.2 (hb.compatible ho) hs

end Chroma.Border.ThreeCut
end

/- IrisMask -/
section
/-! The two supplementary words 010112 and 012113, in all port orders,
suffice together with the words admitting a triangular completion. -/
namespace Chroma
namespace Border

def supplements : List ℕ := [1097,1172,2372,1133,1238,1613,1748,3398,3428]

def Extended (p : Border 3) : Prop := p.Face ∨ write p ∈ supplements

private theorem order_supplements : ∀ w ∈ supplements, ∀ i j k : Fin 3,
    i ≠ j → i ≠ k → j ≠ k →
    write (fun x => read w (if x = 0 then i else if x = 1 then j else k)) ∈ supplements := by
  decide +kernel

theorem Extended.reindex {p : Border 3} (h : p.Extended) (σ : Equiv.Perm (Fin 3)) :
    (p.reindex σ).Extended := by
  rcases h with h | h
  · exact .inl (h.reindex σ)
  right
  have he := order_supplements (write p) h (σ 0) (σ 1) (σ 2)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  rw [read_write] at he
  have eq : p.reindex σ = fun x => p (if x = 0 then σ 0 else if x = 1 then σ 1 else σ 2) := by
    funext x
    fin_cases x <;> rfl
  rwa [eq]

end Border

namespace Frame

open Border Border.ThreeCut

variable {V : Type} {G : Frame V} {a : Fin 3 → V} {tri : Bool}

/-- A shore obtained by deleting a triangle covers every point word and
offers an extended word. Deleting a vertex covers all extended words. -/
def DeletedReply (G : Frame V) (a : Fin 3 → V) (tri : Bool) : Prop :=
  if tri then G.Covers a Point ∧ ∃ p, G.Offers a p ∧ p.Extended
  else G.Covers a Extended

theorem DeletedReply.reindex (h : G.DeletedReply a tri) (σ : Equiv.Perm (Fin 3)) :
    G.DeletedReply (a ∘ σ) tri := by
  unfold DeletedReply at h ⊢
  split
  · next ht =>
    rw [ite_eq_left ht] at h
    obtain ⟨hp,p,ho,he⟩ := h
    exact ⟨hp.point_reindex σ,_,ho.reindex σ,he.reindex σ⟩
  · next ht =>
    rw [ite_eq_right ht] at h
    exact h.reindex σ fun _ hp => hp.reindex σ.symm

def replyMask (tri : Bool) : ℕ :=
  if tri then demand false else demand true ||| unionBits (fun w => 1 <<< w) supplements

def replyCheck (tri : Bool) (ws : List ℕ) : Bool :=
  (replyMask tri &&& unionBits compatible ws == replyMask tri) &&
    (!tri || ws.any (fun w => supplements.contains (write (read w))))

private theorem replyMask_bit {p : Border 3} (hg : p.Good)
    (ht : (if tri then Point else Extended) p) :
    (replyMask tri).testBit (write p) = true := by
  cases tri
  · rw [replyMask, ite_eq_right (by decide : ¬ false = true), Nat.testBit_or, Bool.or_eq_true,
      demand_iff true (write_lt p), read_write, unionBits_iff]
    rcases (show p.Extended from ht) with h | h
    · exact .inl ⟨hg,h⟩
    · right
      exact ⟨write p,h,by rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]⟩
  · rw [replyMask, ite_eq_left rfl, demand_iff false (write_lt p), read_write]
    exact ⟨hg,ht⟩

theorem deletedReply_of_check {ws : List ℕ} (hs : Stable (G.Offers a))
    (ho : ∀ w ∈ ws, G.Offers a (read w)) (h : replyCheck tri ws = true) :
    G.DeletedReply a tri := by
  rw [replyCheck, Bool.and_eq_true, beq_iff_eq] at h
  have hc : G.Covers a (if tri then Point else Extended) := by
    intro p hg ht
    have hb : (replyMask tri &&& unionBits compatible ws).testBit (write p) = true := by
      rw [h.1]
      exact replyMask_bit hg ht
    rw [Nat.testBit_and, Bool.and_eq_true, unionBits_iff] at hb
    obtain ⟨q,hq,hf⟩ := hb.2
    have hx := hs.compatible (ho _ hq) _ (write_lt p) hf
    rwa [read_write] at hx
  cases tri
  · exact hc
  · have he : ∃ w ∈ ws, write (read w) ∈ supplements := by simpa using h.2
    obtain ⟨w,hw,he⟩ := he
    exact ⟨hc,_,ho _ hw,.inr he⟩

end Frame
end Chroma
end

/- PlanHall -/
section
/-! A fixed colour at infinity and three finite colours. The source of a repeated
forbidden value can avoid two contacts. A different source avoids the last one. -/

namespace Chroma.PortAtlas

theorem hallFix {x w : Hue} (hx : x ≠ topHue) (hw : w ≠ topHue) (hwx : w ≠ x) :
    ∃ e : Equiv.Perm Hue, e topHue = topHue ∧ e x = 0 ∧ e w = 1 :=
  move_finite_pair hx hw (by decide) (by decide) hwx.symm (by decide)

private theorem hall_other : ∀ a b : Hue, ∃ c : Hue,
    c ≠ topHue ∧ a ≠ c ∧ b ≠ c := by decide +kernel

private theorem hall_repeat (f a b : Hue) {u v : Hue} (hu : u ≠ topHue) (hv : v ≠ topHue)
    (huv : u ≠ v) : ∃ e : Equiv.Perm Hue,
    e topHue = topHue ∧ e f ≠ u ∧ e a ≠ u ∧ e b ≠ v := by
  obtain ⟨p,hp,hf,ha⟩ := hall_other f a
  obtain ⟨q,hq,hpq,hb⟩ := hall_other p b
  obtain ⟨e,he,hep,heq⟩ := move_finite_pair hp hq hu hv hpq huv
  exact ⟨e,he,hep ▸ e.injective.ne hf,hep ▸ e.injective.ne ha,heq ▸ e.injective.ne hb⟩

private theorem hall_patterns : ∀ u x y : Hue,
    u ≠ topHue → x ≠ topHue → y ≠ topHue → (u.val + x.val + y.val) % 3 ≠ 0 →
    (u = x ∧ u ≠ y) ∨ (u = y ∧ u ≠ x) ∨ (x = y ∧ x ≠ u) := by decide +kernel

private theorem hall_bans (f a b : Hue) {u x y : Hue}
    (hu : u ≠ topHue) (hx : x ≠ topHue) (hy : y ≠ topHue)
    (h : (u.val + x.val + y.val) % 3 ≠ 0) :
    ∃ e : Equiv.Perm Hue, e topHue = topHue ∧ e f ≠ u ∧ e a ≠ x ∧ e b ≠ y := by
  rcases hall_patterns u x y hu hx hy h with ⟨rfl,hne⟩ | ⟨rfl,hne⟩ | ⟨rfl,hne⟩
  · exact hall_repeat f a b hu hy hne
  · obtain ⟨e,he,hf,hb,ha⟩ := hall_repeat f b a hu hx hne
    exact ⟨e,he,hf,ha,hb⟩
  · obtain ⟨e,he,ha,hb,hf⟩ := hall_repeat a b f hx hu hne
    exact ⟨e,he,hf,ha,hb⟩

private def hallColor (n : ℕ) : Hue :=
  ⟨n % 3,lt_trans (Nat.mod_lt _ (by decide : 0 < 3)) (by decide)⟩

private theorem hallColor_ne (n : ℕ) : hallColor n ≠ topHue := by
  have h : (hallColor n).val < 3 := Nat.mod_lt _ (by decide)
  intro he
  rw [he] at h
  exact (by decide : ¬topHue.val < 3) h

private theorem hall_mod_ne : ∀ a b : Hue, a ≠ topHue → b ≠ topHue →
    a ≠ b → a.val % 3 ≠ b.val % 3 := by decide +kernel

theorem hallThree {f u a b : Hue} {x y : ℕ} (hf : f ≠ topHue) (hu : u ≠ topHue)
    (ha : a ≠ topHue) (hb : b ≠ topHue) (h : (u.val + x + y) % 3 ≠ 0) :
    ∃ e : Equiv.Perm Hue, e topHue = topHue ∧ e f ≠ u ∧
      (e a).val % 3 ≠ x % 3 ∧ (e b).val % 3 ≠ y % 3 := by
  have hs : (u.val + (hallColor x).val + (hallColor y).val) % 3 ≠ 0 := by
    change (u.val + x % 3 + y % 3) % 3 ≠ 0
    omega
  obtain ⟨e,he,hf',ha',hb'⟩ := hall_bans f a b hu (hallColor_ne x) (hallColor_ne y) hs
  have finite {i : Hue} (hi : i ≠ topHue) : e i ≠ topHue := he ▸ e.injective.ne hi
  have hr := hall_mod_ne _ _ (finite hf) hu hf'
  have hl := hall_mod_ne _ _ (finite ha) (hallColor_ne x) ha'
  have hk := hall_mod_ne _ _ (finite hb) (hallColor_ne y) hb'
  refine ⟨e,he,fun h' => hr (by rw [h']),?_,?_⟩
  · simpa only [hallColor,Nat.mod_mod] using hl
  · simpa only [hallColor,Nat.mod_mod] using hk

theorem hallTwo {f u a : Hue} (x : ℕ) (hf : f ≠ topHue) (hu : u ≠ topHue)
    (ha : a ≠ topHue) :
    ∃ e : Equiv.Perm Hue, e topHue = topHue ∧ e f ≠ u ∧ (e a).val % 3 ≠ x % 3 := by
  obtain ⟨e,he,hf',ha',_⟩ := hallThree (x := x) (y := 2 * u.val + 2 * x + 1)
    hf hu ha ha (by omega)
  exact ⟨e,he,hf',ha'⟩

theorem hallSolo_iff (x y z : ℕ) :
    z % 3 ≠ (2*x + 2*y) % 3 ↔ (z + x + y) % 3 ≠ 0 := by omega

def hallPhi (a b : Hue) : Hue := hallColor (2*a.val + 2*b.val)

theorem hallPhi_ne (a b : Hue) : hallPhi a b ≠ topHue := hallColor_ne _

private theorem hall_phi_character : ∀ a b c : Hue,
    a ≠ topHue → b ≠ topHue → c ≠ topHue →
    (c = hallPhi a b ↔ (a = b ∧ c = a) ∨ (a ≠ b ∧ c ≠ a ∧ c ≠ b)) := by decide +kernel

theorem hallPhi_map {a b : Hue} {e : Equiv.Perm Hue} (he : e topHue = topHue)
    (ha : a ≠ topHue) (hb : b ≠ topHue) : e (hallPhi a b) = hallPhi (e a) (e b) := by
  have finite {i : Hue} (hi : i ≠ topHue) : e i ≠ topHue := he ▸ e.injective.ne hi
  rw [hall_phi_character _ _ _ (finite ha) (finite hb) (finite (hallPhi_ne a b))]
  simp only [Ne,e.injective.eq_iff]
  exact (hall_phi_character _ _ _ ha hb (hallPhi_ne a b)).mp rfl

theorem hallPhi_iff {a b : Hue} {e : Equiv.Perm Hue} (x : ℕ) (he : e topHue = topHue)
    (ha : a ≠ topHue) (hb : b ≠ topHue) :
    (e (hallPhi a b)).val % 3 ≠ x % 3 ↔ ((e a).val + (e b).val + x) % 3 ≠ 0 := by
  rw [hallPhi_map he ha hb]
  change (2*(e a).val + 2*(e b).val) % 3 % 3 ≠ x % 3 ↔ _
  rw [Nat.mod_mod,ne_comm,hallSolo_iff,Nat.add_assoc x,Nat.add_comm x]

private theorem hall_cross_sum (a c t s u : ℕ)
    (h : (a + c + (t + s + 2*u)) % 3 ≠ 0) :
    (u + (2*a + 2*t) + (2*c + 2*s)) % 3 ≠ 0 := by omega

theorem hallCross {f g u₁ u₂ a b c d : Hue} (t s : ℕ)
    (hf : f ≠ topHue) (hg : g ≠ topHue) (hu₁ : u₁ ≠ topHue) (hu₂ : u₂ ≠ topHue)
    (ha : a ≠ topHue) (hb : b ≠ topHue) (hc : c ≠ topHue) (hd : d ≠ topHue) :
    ∃ e g' : Equiv.Perm Hue, e topHue = topHue ∧ g' topHue = topHue ∧
      e f ≠ u₁ ∧ g' g ≠ u₂ ∧ ((e a).val + (g' b).val + t) % 3 ≠ 0 ∧
      ((e c).val + (g' d).val + s) % 3 ≠ 0 := by
  obtain ⟨e,he,hf',hp⟩ := hallTwo (t + s + 2*u₂.val) hf hu₁ (hallPhi_ne a c)
  have h := hall_cross_sum _ _ _ _ _ ((hallPhi_iff _ he ha hc).mp hp)
  obtain ⟨g',hg',hg'',hb',hd'⟩ := hallThree hg hu₂ hb hd h
  refine ⟨e,g',he,hg',hf',hg'',?_,?_⟩
  · rw [Nat.add_comm (e a).val]
    exact (hallSolo_iff _ _ _).mp hb'
  · rw [Nat.add_comm (e c).val]
    exact (hallSolo_iff _ _ _).mp hd'

end Chroma.PortAtlas
end

/- IrisTrim -/
section
/-! Transport a finite frame model to the induced graph remaining after
a specified set of indices is removed. Four bits encode each old index. -/
namespace Chroma
open Finset

def oldIndex (w i : ℕ) : ℕ := (w >>> (4*i)) % 16

def TrimMap (s t : Table) (D : Finset ℕ) (w : ℕ) : Prop :=
  (range t.length).image (oldIndex w) = range s.length \ D ∧
  t.length = (range s.length \ D).card ∧
  ∀ i < t.length, (typed t i).image (oldIndex w) = typed s (oldIndex w i) \ D

namespace Frame.Models
variable {V : Type} [DecidableEq V] {A H : Frame V} {s t : Table} {f : ℕ → V}
    {D R : Finset ℕ} {w : ℕ}

private theorem trim_image (m : H.Models s f) (hd : D ⊆ range s.length)
    (hr : R ⊆ range s.length) :
    R.image f ∩ (H.verts \ D.image f) = (R \ D).image f := by
  ext x
  constructor
  · intro hx
    obtain ⟨hy, hu⟩ := mem_inter.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem f (mem_sdiff.mpr
      ⟨hi, fun e => (mem_sdiff.mp hu).2 (mem_image_of_mem f e)⟩)
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hr', hu⟩ := mem_sdiff.mp hi
    refine mem_inter.mpr ⟨mem_image_of_mem f hr',mem_sdiff.mpr
      ⟨m.copy.verts (mem_image_of_mem f (hr hr')),?_⟩⟩
    intro e
    obtain ⟨j,hj,he⟩ := mem_image.mp e
    exact hu (m.inj (hd hj) (hr hr') he ▸ hj)

theorem trimmed (m : H.Models s f) (hs : WellFormed s) (hd : D ⊆ range s.length)
    (hv : A.verts = H.verts \ D.image f) (hn : ∀ x ∈ A.verts, A.nb x = H.nb x ∩ A.verts)
    (r : TrimMap s t D w) : A.Models t (f ∘ oldIndex w) := by
  obtain ⟨he,hl,ht⟩ := r
  have hu : ∀ i ∈ range t.length, oldIndex w i ∈ range s.length \ D :=
    fun _ hi => he ▸ mem_image_of_mem _ hi
  have hi : Set.InjOn (oldIndex w) (↑(range t.length) : Set ℕ) := by
    apply card_image_iff.mp
    rw [he,card_range,hl]
  have ha : A.verts = (range t.length).image (f ∘ oldIndex w) := by
    rw [hv,← image_image,he,← m.trim_image hd (Subset.refl _),← m.verts,
      inter_eq_right.mpr sdiff_subset]
  refine ⟨ha,?_,?_⟩
  · intro i h j h' eq
    exact hi h h' (m.inj (mem_sdiff.mp (hu i h)).1 (mem_sdiff.mp (hu j h')).1 eq)
  · intro i h
    have h' := mem_range.mp (mem_sdiff.mp (hu i (mem_range.mpr h))).1
    have hm : (f ∘ oldIndex w) i ∈ A.verts := ha.symm ▸ mem_image_of_mem _ (mem_range.mpr h)
    rw [hn _ hm,Function.comp_apply,m.nb _ h',hv,← image_image,ht i h]
    exact m.trim_image hd (hs _ h')

end Frame.Models
end Chroma
end

/- OfferCheck -/
section
/-! Check a marked colouring and the exact prohibitions at three ports. -/
namespace Chroma
open Finset

namespace OfferTest

def inside (v : ℕ → ℕ) (i : ℕ) : List ℕ → Bool
  | [a] => v i != v a && v i != topHue.val && v a != topHue.val
  | [a,b] => v i != v a && v i != v b && v i != topHue.val &&
      mixB topHue.val (v a) (v b)
  | [a,b,d] => a != b && a != d && b != d && v i != v a && v i != v b && v i != v d &&
      mixB (v a) (v b) (v d)
  | _ => false

/-- In addition to properness, check that the second colour blocks completion. -/
def port (v : ℕ → ℕ) (i p q : ℕ) : List ℕ → Bool
  | [a,b] => a != b && v i != v a && v i != v b && v i == p && v i != q &&
      !mixB q (v a) (v b)
  | _ => false

def row (b : Fin 3 → ℕ) (c w i : ℕ) (r : List ℕ) : Bool :=
  bif i == b 0 then port (bitPair c) i (bitPair w 0) (bitPair w 1) r
  else bif i == b 1 then port (bitPair c) i (bitPair w 2) (bitPair w 3) r
  else bif i == b 2 then port (bitPair c) i (bitPair w 4) (bitPair w 5) r
  else inside (bitPair c) i r

private theorem val_eq (a b : Hue) : a.val = b.val ↔ a = b :=
  ⟨Fin.ext,congrArg Fin.val⟩

private theorem not_mix (q a b : Hue) :
    (!mixB q.val a.val b.val) = true ↔ ({q,a,b} : Finset Hue).card ≠ 2 := by
  rw [Ne, ← mixB_iff]
  simp

theorem inside_sound {v : ℕ → Hue} {i : ℕ} {r : List ℕ}
    (h : inside (fun j => (v j).val) i r = true) :
    v i ∉ r.toFinset.image v ∧
    if r.toFinset.card = 3 then (r.toFinset.image v).card = 2
    else v i ≠ topHue ∧ (insert topHue (r.toFinset.image v)).card = 2 := by
  match r with
  | [] => simp [inside] at h
  | [a] =>
    simp only [inside,Bool.and_eq_true,bne_iff_ne,ne_eq,val_eq] at h
    obtain ⟨⟨ha,hi⟩,ht⟩ := h
    simp [ha,hi,Ne.symm ht]
  | [a,b] =>
    simp only [inside,Bool.and_eq_true,bne_iff_ne,ne_eq,val_eq,mixB_iff] at h
    obtain ⟨⟨⟨ha,hb⟩,hi⟩,ht⟩ := h
    have hn : [a,b].toFinset.card ≠ 3 :=
      ne_of_lt (lt_of_le_of_lt (List.toFinset_card_le _) (Nat.lt_succ_self 2))
    rw [ite_eq_right hn]
    exact ⟨by simp [ha,hb],hi,by simpa using ht⟩
  | [a,b,d] =>
    simp only [inside,Bool.and_eq_true,bne_iff_ne,ne_eq,val_eq,mixB_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨hab,had⟩,hbd⟩,ha⟩,hb⟩,hd⟩,ht⟩ := h
    have he : [a,b,d].toFinset.card = 3 := by simp [hab,had,hbd]
    rw [ite_eq_left he]
    exact ⟨by simp [ha,hb,hd],by simpa using ht⟩
  | _ :: _ :: _ :: _ :: _ => simp [inside] at h

theorem port_sound {v : ℕ → Hue} {i : ℕ} {p q : Hue} {r : List ℕ}
    (h : port (fun j => (v j).val) i p.val q.val r = true) :
    v i ∉ r.toFinset.image v ∧ r.toFinset.card = 2 ∧ v i = p ∧ v i ≠ q ∧
      (insert q (r.toFinset.image v)).card ≠ 2 := by
  match r with
  | [] | [_] | _ :: _ :: _ :: _ => simp [port] at h
  | [a,b] =>
    simp only [port,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,ne_eq,val_eq,not_mix] at h
    obtain ⟨⟨⟨⟨⟨hab,ha⟩,hb⟩,hp⟩,hq⟩,ht⟩ := h
    exact ⟨by simp [ha,hb],by simp [hab],hp,hq,by simpa using ht⟩

theorem on_port {b : Fin 3 → ℕ} {c w : ℕ} {r : List ℕ} (hi : Function.Injective b)
    (j : Fin 3) (h : row b c w (b j) r = true) :
    port (bitPair c) (b j) (bitPair w (2*j.val)) (bitPair w (2*j.val+1)) r = true := by
  have h10 : b 1 ≠ b 0 := hi.ne (by decide)
  have h20 : b 2 ≠ b 0 := hi.ne (by decide)
  have h21 : b 2 ≠ b 1 := hi.ne (by decide)
  fin_cases j <;> simp [row,h10,h20,h21] at h <;> exact h

end OfferTest

def checkOffer (s : Table) (b : Fin 3 → ℕ) (c w : ℕ) : Bool :=
  PaintTest.rows (OfferTest.row b c w) 0 s

namespace Frame
variable {V : Type} [DecidableEq V] {G : Frame V} {s : Table} {f : ℕ → V}
    {b : Fin 3 → ℕ} {c w : ℕ}

theorem Models.offer (h : G.Models s f) (hgood : WellFormed s)
    (hb : ∀ i, b i < s.length) (hi : Function.Injective b)
    (hcheck : checkOffer s b c w = true) : G.Offers (f ∘ b) (Border.read w) := by
  classical
  have rows : ∀ i < s.length, OfferTest.row b c w i (s[i]?.getD []) = true := by
    simpa only [Nat.zero_add] using PaintTest.rows_sound (p := OfferTest.row b c w)
      (s := s) (k := 0) hcheck
  let g := Function.invFunOn f (↑(range s.length) : Set ℕ)
  let C := pickHue c ∘ g
  have col (i : ℕ) (h' : i < s.length) : C (f i) = pickHue c i :=
    congrArg (pickHue c) (h.inj.leftInvOn_invFunOn (mem_range.mpr h'))
  have deg (i : ℕ) (h' : i < s.length) : (G.nb (f i)).card = (typed s i).card := by
    rw [h.nb i h',h.copy.card h' hgood]
  have seen (i : ℕ) (h' : i < s.length) :
      (G.nb (f i)).image C = (typed s i).image (pickHue c) := by
    rw [h.nb i h',image_image]
    exact image_congr fun j hj => col j (mem_range.mp (hgood i h' hj))
  have port (j : Fin 3) :
      C (f (b j)) ∉ (G.nb (f (b j))).image C ∧ (G.nb (f (b j))).card = 2 ∧
      C (f (b j)) = (Border.read w j).1 ∧ C (f (b j)) ≠ (Border.read w j).2 ∧
      (insert (Border.read w j).2 ((G.nb (f (b j))).image C)).card ≠ 2 := by
    rw [col _ (hb j),deg _ (hb j),seen _ (hb j)]
    exact OfferTest.port_sound (v := pickHue c) (p := (Border.read w j).1)
      (q := (Border.read w j).2) (OfferTest.on_port hi j (rows _ (hb j)))
  have key (x : V) (hx : x ∈ G.verts) :
      C x ∉ (G.nb x).image C ∧ ((∀ j, x ≠ f (b j)) → G.Local C x) := by
    rw [h.verts] at hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    have hl := mem_range.mp hi'
    by_cases hp : ∃ j, i = b j
    · obtain ⟨j,rfl⟩ := hp
      exact ⟨(port j).1,fun hn => (hn j rfl).elim⟩
    have hn : ∀ j, i ≠ b j := fun j e => hp ⟨j,e⟩
    have hr := rows i hl
    simp [OfferTest.row,hn] at hr
    rw [Local,col _ hl,deg _ hl,seen _ hl]
    have ht := OfferTest.inside_sound (v := pickHue c) hr
    exact ⟨ht.1,fun _ => ht.2⟩
  have proper : G.Proper C := by
    intro x y hy eq
    exact (key x (G.src hy)).1 (mem_image.mpr ⟨y,hy,eq.symm⟩)
  obtain ⟨p,hp⟩ := exists_realizes (a := f ∘ b) proper (fun x hx => (key x hx).2)
    (fun j => (port j).2.1)
  have he : p = Border.read w := by
    funext j
    obtain ⟨_,hd,hu,hn,ht⟩ := port j
    apply Prod.ext
    · exact (hp.hue j).symm.trans hu
    · by_contra hq
      have hf := (hp.test j ((Border.read w j).2)).mpr
        ⟨fun e => hn ((hp.hue j).trans e.symm),Ne.symm hq⟩
      rw [Front,Function.comp_apply,ite_eq_left hd] at hf
      exact ht hf.2
  exact ⟨C,he ▸ hp⟩

theorem Models.offer_all (h : G.Models s f) (hgood : WellFormed s)
    (hb : ∀ i, b i < s.length) (hi : Function.Injective b) {qs : List (ℕ × ℕ)}
    (hcheck : qs.all (fun cw => checkOffer s b cw.1 cw.2) = true) :
    ∀ cw ∈ qs, G.Offers (f ∘ b) (Border.read cw.2) :=
  fun cw hm => h.offer hgood hb hi (List.all_eq_true.mp hcheck cw hm)

end Frame
end Chroma
end
