import Conjectures.ArxivProblems.FourHomogeneous.Part31
import Conjectures.ArxivProblems.FourHomogeneous.Part35
import Conjectures.ArxivProblems.FourHomogeneous.Part36
import Conjectures.ArxivProblems.FourHomogeneous.Part38
import Conjectures.ArxivProblems.FourHomogeneous.Part39
import Conjectures.ArxivProblems.FourHomogeneous.Part40

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- R4FastReply -/
section
namespace Chroma.Short
open PortAtlas Forest

namespace R4
variable {W : Table} {p : List ℕ} {y : ℕ} {r : ℕ → ℕ}

private theorem only4 (hw : W ∈ forests false 4) : W = w4_0 :=
  List.mem_singleton.mp (show W ∈ [w4_0] from hw)

private theorem info : ∀ y ∈ exits, (rest y).length = 4 ∧
    project (fun _ => 1) (rest y) = 40 ∧ ∀ i ∈ exits, i ≠ y → i ∈ rest y := by
  decide +kernel

private theorem small (hy : y ∈ exits) (r : ℕ → ℕ) :
    project r (rest y) ∈ List.range 81 := by
  have h := project_lt r (rest y)
  rw [(info y hy).1] at h
  exact List.mem_range.mpr h

private theorem nonzero_of (hy : y ∈ exits)
    (hr : ∃ i ∈ exits, i ≠ y ∧ r i % 3 ≠ 0) :
    project r (rest y) ∈ nonzero := by
  refine List.mem_filter.mpr ⟨small hy r,bne_iff_ne.mpr ?_⟩
  intro h
  obtain ⟨i,hi,hne,hv⟩ := hr
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ((info y hy).2.2 i hi hne)
  exact hv (by rw [project_digit r _ j hj,h,Nat.zero_div,Nat.zero_mod])

private theorem nonflat_of
    (hr : ∃ i ∈ [4,6,7,8], ∃ j ∈ [4,6,7,8], r i % 3 ≠ r j % 3) :
    project r (rest 0) ∈ nonflat := by
  refine List.mem_filter.mpr ⟨small (by decide) r,bne_iff_ne.mpr ?_⟩
  intro h
  have const : ∀ x ∈ List.range 81, x % 40 = 0 →
      ∀ k ∈ List.range 4, x/3^k % 3 = x % 3 := by decide +kernel
  have eq (k : ℕ) (hk : k ∈ rest 0) : r k % 3 = project r (rest 0) % 3 := by
    obtain ⟨m,hm,rfl⟩ := List.mem_iff_getElem.mp hk
    rw [project_digit r _ m hm]
    exact const _ (small (by decide) r) h _ (List.mem_range.mpr hm)
  obtain ⟨i,hi,j,hj,hne⟩ := hr
  exact hne ((eq i hi).trans (eq j hj).symm)

private theorem solve {B : List (List ℕ)} {z : Finset Hue} {L : List ℕ}
    (hy : y ∈ exits) (hc : trial W B p y z L false = true)
    (hx : project r (rest y) ∈ L) : Reply start4 W p y z r :=
  (sound (front hy) hc hx).resolve_right (fun h => Bool.false_ne_true h.1)

end R4

open R4
variable {W : Table} {p : List ℕ} {y : ℕ} {r : ℕ → ℕ}

/-- Open one of the two slots at the leaf. Some other incoming sum is nonzero. -/
theorem reply4_leaf (hw : W ∈ forests false 4) (hp : p.Perm [4,6,7,8])
    (hy : y ∈ p.take 2) (hr : ∃ i ∈ [0,4,6,7,8], i ≠ y ∧ r i % 3 ≠ 0) :
    Reply start4 W p y {1} r := by
  rw [only4 hw]
  have he : y ∈ exits := List.mem_cons_of_mem 0 (hp.subset (List.mem_of_mem_take hy))
  have h := ok4 hp
  rw [test4,Bool.and_eq_true] at h
  exact solve he (List.all_eq_true.mp h.1 _ hy) (nonzero_of he hr)

/-- A triangle slot receiving the top hue from the opposite side. -/
theorem reply4_top (hw : W ∈ forests false 4) (hp : p.Perm [4,6,7,8])
    (hy : y ∈ p.drop 2) (r : ℕ → ℕ) : Reply start4 W p y {topHue} r := by
  rw [only4 hw]
  have he : y ∈ exits := List.mem_cons_of_mem 0 (hp.subset (List.mem_of_mem_drop hy))
  have h := ok4 hp
  rw [test4,Bool.and_eq_true] at h
  have hc := List.all_eq_true.mp h.2 _ hy
  rw [Bool.and_eq_true] at hc
  exact solve he hc.1 (small he r)

/-- A triangle slot with the constant one signal from the opposite side. -/
theorem reply4_one (hw : W ∈ forests false 4) (hp : p.Perm [4,6,7,8])
    (hy : y ∈ p.drop 2) : Reply start4 W p y {1} (fun _ => 1) := by
  rw [only4 hw]
  have he : y ∈ exits := List.mem_cons_of_mem 0 (hp.subset (List.mem_of_mem_drop hy))
  have h := ok4 hp
  rw [test4,Bool.and_eq_true] at h
  have hc := List.all_eq_true.mp h.2 _ hy
  rw [Bool.and_eq_true] at hc
  exact solve he hc.2 (List.mem_singleton.mpr (info y he).2.1)

/-- Nonconstant incoming colours on the other four wires, up to one translation. -/
theorem reply5_shift (hw : W ∈ forests false 5) (hp : p.Perm [0,4,6,7,8])
    (hr : ∃ i ∈ [4,6,7,8], ∃ j ∈ [4,6,7,8], r i % 3 ≠ r j % 3) :
    Reply start4 W p 0 ∅ r ∨
    Reply start4 W p 0 ∅ (fun i => if i = 0 then 0 else (r i + 1) % 3) := by
  obtain ⟨B,h⟩ := ok5 hw hp
  rw [test5,Bool.and_eq_true] at h
  rcases sound (front (y := 0) (by decide)) h.1 (nonflat_of hr) with h|⟨_,h⟩
  · exact .inl h
  exact .inr h

/-- If the other four wires all give one, choose the opening at 7. -/
theorem reply5_one (hw : W ∈ forests false 5) (hp : p.Perm [0,4,6,7,8]) :
    Reply start4 W p 7 {1} (fun i => if i = 0 then 0 else 1) := by
  obtain ⟨B,h⟩ := ok5 hw hp
  rw [test5,Bool.and_eq_true] at h
  exact solve (by decide) h.2 (by decide)

end Chroma.Short
end

/- ReplyHexMask -/
section
namespace Chroma.Short.HexReply
open Finset PortAtlas

/-- At the chosen open double exit the inner neighbour has colour d.
The five remaining exit sums must avoid zero in two affine forms. -/
def maskD (d : Hue) := if d = 1 then OpenExit.signedMask else formBits 5 [3,631]

private theorem allowed {q : ℕ → ℕ} {z f g s t : ℕ} {d : Hue}
    (hd : d = 1 ∨ d = 2) (hz : q z % 3 ≠ 0)
    (hh : (q f + q s + 2 * (q g + q t + d.val)) % 3 ≠ 0) :
    (maskD d).testBit (project q [z,f,g,s,t]) = true := by
  rcases hd with rfl | rfl
  · apply OpenExit.signed_bit hz
    change (q f + q s + 2 * (q g + q t + 1)) % 3 ≠ 0 at hh
    unfold OpenExit.diff
    omega
  let p := [z,f,g,s,t]
  let a := project q p
  have h0 : digit3 a 0 = q z % 3 := (project_digit q p 0 (by simp [p])).symm
  have h1 : digit3 a 1 = q f % 3 := (project_digit q p 1 (by simp [p])).symm
  have h2 : digit3 a 2 = q g % 3 := (project_digit q p 2 (by simp [p])).symm
  have h3 : digit3 a 3 = q s % 3 := (project_digit q p 3 (by simp [p])).symm
  have h4 : digit3 a 4 = q t % 3 := (project_digit q p 4 (by simp [p])).symm
  change (formBits 5 [3,631]).testBit a = true
  refine (formBits_iff (show a < 3^5 from project_lt q p)).mpr ?_
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · simp only [affineValue,sum_range_succ,sum_range_zero]
    change (0 + (0 + 1 * digit3 a 0 + 0 * digit3 a 1 + 0 * digit3 a 2 +
      0 * digit3 a 3 + 0 * digit3 a 4)) % 3 ≠ 0
    simpa only [h0,one_mul,zero_mul,add_zero,zero_add,Nat.mod_mod] using hz
  simp only [affineValue,sum_range_succ,sum_range_zero]
  change (1 + (0 + 0 * digit3 a 0 + 1 * digit3 a 1 + 2 * digit3 a 2 +
    1 * digit3 a 3 + 2 * digit3 a 4)) % 3 ≠ 0
  rw [h1,h2,h3,h4,zero_mul,one_mul,one_mul]
  change (q f + q s + 2 * (q g + q t + 2)) % 3 ≠ 0 at hh
  omega

def Fit (y : ℕ) (d : Hue) (q : ℕ → ℕ) : Prop :=
  ∃ c : ℕ → Hue, Emits start6 y c ∧ LegalOn start6 c ∧
    (typed start6 y).image c = {d} ∧
    ∀ a < start6.length, (typed start6 a).card ≠ 3 → a ≠ y →
      (innerSum start6 c a + q a) % 3 ≠ 0

def Sheet (y z f s g t : ℕ) : Prop :=
  ∀ (d : Hue), d = 1 ∨ d = 2 → ∀ q : ℕ → ℕ,
    q z % 3 ≠ 0 → (q f + q s + 2 * (q g + q t + d.val)) % 3 ≠ 0 → Fit y d q

def good (y : ℕ) (p : List ℕ) (d : Hue) (ws : List ℕ) : Bool :=
  decide (∀ i ∈ range start6.length, (typed start6 i).card ≠ 3 → i ≠ y → i ∈ p) &&
  ws.all (checksWord start6 p) &&
  ws.all (fun w => decide (pickHue w y = 0 ∧ (typed start6 y).image (pickHue w) = {d})) &&
  (maskD d &&& masks start6 p ws == maskD d)

private theorem choose {y : ℕ} {p ws : List ℕ} {d : Hue} {q : ℕ → ℕ}
    (h : good y p d ws = true) (hq : (maskD d).testBit (project q p) = true) :
    Fit y d q := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hp,hw⟩,hb⟩,hm⟩ := h
  have he := congrArg (fun n : ℕ => n.testBit (project q p)) hm
  simp only [Nat.testBit_and,hq,Bool.true_and] at he
  obtain ⟨w,mem,hl,hg⟩ := masks_sound (s := start6) (by decide) hw he
  obtain ⟨hc,hs⟩ := of_decide_eq_true (List.all_eq_true.mp hb w mem)
  refine ⟨_,?_,hl,hs,fun i hi hd hn => (hg i (hp i (mem_range.mpr hi) hd hn)).2⟩
  intro i hi hd
  split
  · subst i
    exact hc
  · exact (hg i (hp i (mem_range.mpr hi) hd ‹_›)).1

private theorem checked {y z f s g t : ℕ} {u v : List ℕ}
    (h : good y [z,f,g,s,t] 1 u = true) (h' : good y [z,f,g,s,t] 2 v = true) :
    Sheet y z f s g t := by
  intro d hd q hz hh
  have he := allowed hd hz hh
  rcases hd with rfl | rfl
  · exact choose h he
  · exact choose h' he

/-- The six words in each row correspond to the ordered distinct
colours at the two free cycle vertices. -/
theorem sheet6 : Sheet 6 7 2 8 5 9 :=
  checked (u := [1035569,1035825,1035377,1035889,1035441,1035697])
    (v := [1035570,1035826,1035378,1035890,1035442,1035698])
    (by decide +kernel) (by decide +kernel)

theorem sheet7 : Sheet 7 6 5 9 2 8 :=
  checked (u := [998516,998580,998708,998836,998964,999028])
    (v := [998520,998584,998712,998840,998968,999032])
    (by decide +kernel) (by decide +kernel)

theorem sheet8 : Sheet 8 9 5 6 2 7 :=
  checked (u := [851060,851064,851057,851065,851058,851062])
    (v := [851124,851128,851121,851129,851122,851126])
    (by decide +kernel) (by decide +kernel)

theorem sheet9 : Sheet 9 8 2 7 5 6 :=
  checked (u := [261425,261426,261428,261430,261432,261433])
    (v := [261681,261682,261684,261686,261688,261689])
    (by decide +kernel) (by decide +kernel)

end Chroma.Short.HexReply
end

/- ReplyHexPaint -/
section
namespace Chroma.Short.HexReply
open Finset OS

variable {W : Table} {p : List ℕ} {i j y z f s g t : ℕ}

theorem separate (p : List ℕ) {a b : ℕ} (hab : a ≠ b) :
    Disjoint (gateSet p a) (gateSet p b) :=
  disjoint_left.mpr fun _ ha hb => hab
    ((mem_gateSet.mp ha).2.symm.trans (mem_gateSet.mp hb).2)

private theorem hex_total (w : ℕ → Hue) {a b : ℕ} (hab : a ≠ b) :
    hexSum W w (gateSet p a ∪ gateSet p b) =
      gateSum p (slots W) w a + gateSum p (slots W) w b :=
  sum_union (separate p hab)

private theorem hex_signal (A B D E F : ℕ)
    (h : (A + 2*B + 2*D) % 3 ≠ (2*E + F) % 3) :
    ((A+E) + 2 * (B+F+D)) % 3 ≠ 0 := by omega

private theorem hex_ports : ∀ a ∈ [2,5,6,7,8,9],
    a < start6.length ∧ (typed start6 a).card ≠ 3 := by decide

/-- The opposite open exit forbids one residue. The other four exits
forbid a single value of the signed difference, after the rest of the
exterior has contributed its sums. -/
theorem paint (len : p.length = (slots W).length)
    (hp : ∀ a ∈ p, a ∈ [2,5,6,7,8,9])
    (hy : gateSet p y = {i}) (hz : gateSet p z = {j})
    (hfs : f ≠ s) (hgt : g ≠ t) (fit : Sheet y z f s g t)
    (hit : HexHit W i j (gateSet p f ∪ gateSet p s) (gateSet p g ∪ gateSet p t)) :
    ∀ x : Hue, x = 1 ∨ x = topHue → ∀ r : ℕ → ℕ, Reply start6 W p y {x} r := by
  intro x hx r
  obtain ⟨w,d,hd,hm,hj,hi,hr⟩ := hit x hx
    ⟨(2 * r z) % 3,Nat.mod_lt _ (by decide)⟩
    ⟨(2 * (r f + r s) + (r g + r t)) % 3,Nat.mod_lt _ (by decide)⟩
  let q (a : ℕ) := gateSum p (slots W) w a + r a
  have hz' : q z % 3 ≠ 0 := by
    simp only [q,gateSum,hz,sum_singleton]
    change (w ((slots W).getD j 0)).val % 3 ≠ (2 * r z) % 3 at hj
    omega
  have hq : (q f + q s + 2 * (q g + q t + d.val)) % 3 ≠ 0 := by
    have h := hex_signal _ _ _ _ _ hr
    rw [hex_total w hfs,hex_total w hgt] at h
    unfold q
    rw [Nat.add_add_add_comm _ (r f) _ (r s),Nat.add_add_add_comm _ (r g) _ (r t)]
    exact h
  obtain ⟨c,hc,hl,hy',hs⟩ := fit d hd q hz' hq
  obtain ⟨hw,hproper⟩ := hex_ink_meets len (fun a ha => hex_ports a (hp a ha)) hy hc hm
  refine ⟨c,w,hc,hw,hl,fun a ha hn => ⟨hproper a,?_⟩⟩
  split
  · subst a
    rw [hy',gateHues,hy,image_singleton]
    have he : (({d} : Finset Hue) ∪ {w ((slots W).getD i 0)}) ∪ {x} =
        {x,hexHue W w i,d} := by
      ext u
      simp only [mem_union,mem_singleton,mem_insert,hexHue]
      tauto
    rwa [he]
  · rw [Nat.add_assoc]
    exact hs a ha hn ‹_›

end Chroma.Short.HexReply
end

/- ReplyHex -/
section
namespace Chroma.Short
open Finset OS HexReply

/-- Reversing the two neighbouring mixed exits exchanges the positive
and negative groups of the signed difference. -/
private theorem hex_rows {u v : ℕ}
    (h : (u = 6 ∧ v = 7) ∨ (u = 8 ∧ v = 9)) :
    ∃ f s g t : ℕ, Sheet u v f s g t ∧ Sheet v u g t f s ∧
      u ≠ v ∧ f ≠ s ∧ g ≠ t ∧ f ∈ [2,5] ∧ s ∈ [6,7,8,9] ∧
      g ∈ [2,5] ∧ t ∈ [6,7,8,9] ∧
      ∀ a ∈ [2,5,6,7,8,9],
        (((a = f ∨ a = s) ∨ (a = g ∨ a = t)) ↔ ¬ (a = u ∨ a = v)) ∧
        ((a = f ∨ a = s) → ¬ (a = g ∨ a = t)) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨2,8,5,9,sheet6,sheet7,by decide⟩
  · exact ⟨5,6,2,7,sheet8,sheet9,by decide⟩

theorem reply_hex {W : Table} {b u v : ℕ} {p : List ℕ}
    (hw : W ∈ forests true b) (hb : 4 ≤ b) (hu : b ≤ 6)
    (hlen : p.length = (slots W).length) (hpb : p.length = b)
    (hp : ∀ a ∈ p, a ∈ [2,5,6,7,8,9])
    (hpair : (u = 6 ∧ v = 7) ∨ (u = 8 ∧ v = 9))
    (hl : p.count u = 1) (hr : p.count v = 1)
    (hd : b = 6 → ∀ i ∈ gateSet p u, ∀ j ∈ gateSet p v,
      (slots W).getD i 0 ≠ (slots W).getD j 0)
    (ht : ∀ i ∈ gateSet p u, ∀ j ∈ gateSet p v,
      (slots W).getD j 0 ∈ typed W ((slots W).getD i 0) →
        Disjoint (typed W ((slots W).getD i 0)) (typed W ((slots W).getD j 0)))
    (hc : ∀ a ∈ [2,5], ∀ e ∈ [6,7,8,9],
      p.count a + p.count e ≤ if b = 6 then 3 else 2) :
    ∃ y, (y = u ∨ y = v) ∧ ∀ x : Hue, x = 1 ∨ x = topHue →
      ∀ r, Reply start6 W p y {x} r := by
  obtain ⟨f,s,g,t,l,r,huv,hfs,hgt,hf,hs,hg,ht',rows⟩ := hex_rows hpair
  obtain ⟨i,hi⟩ := card_eq_one.mp ((gateSet_card p u).trans hl)
  obtain ⟨j,hj⟩ := card_eq_one.mp ((gateSet_card p v).trans hr)
  have mi : i ∈ gateSet p u := hi.symm ▸ mem_singleton_self _
  have mj : j ∈ gateSet p v := hj.symm ▸ mem_singleton_self _
  have ne : i ≠ j := fun e => disjoint_left.mp (separate p huv) mi (e.symm ▸ mj)
  let S := gateSet p f ∪ gateSet p s
  let T := gateSet p g ∪ gateSet p t
  have cover : S ∪ T = range b \ {i,j} := by
    ext k
    rw [mem_sdiff,mem_range,← hpb,show ({i,j} : Finset ℕ) = {i} ∪ {j} by simp,
      ← hi,← hj]
    by_cases hk : k < p.length
    · simp only [S,T,mem_union,mem_gateSet,and_iff_right hk]
      exact (rows _ (hp _ (gate_getD_mem hk))).1
    simp [S,T,mem_gateSet,hk]
  have apart : Disjoint S T := by
    apply disjoint_left.mpr
    intro k hk hk'
    simp only [S,T,mem_union,mem_gateSet] at hk hk'
    have h := hk.elim And.left And.left
    exact (rows _ (hp _ (gate_getD_mem h))).2
      (hk.imp And.right And.right) (hk'.imp And.right And.right)
  have small : S.card ≤ if b = 6 then 3 else 2 := by
    unfold S
    rw [card_union_of_disjoint (separate p hfs),gateSet_card,gateSet_card]
    exact hc f hf s hs
  have small' : T.card ≤ if b = 6 then 3 else 2 := by
    unfold T
    rw [card_union_of_disjoint (separate p hgt),gateSet_card,gateSet_card]
    exact hc g hg t ht'
  rcases hex_table hw hb hu (hpb ▸ (mem_gateSet.mp mi).1)
    (hpb ▸ (mem_gateSet.mp mj).1) ne (fun h => hd h i mi j mj) (ht i mi j mj)
    cover apart small small' with h | h
  · exact ⟨u,.inl rfl,paint hlen hp hi hj hfs hgt l h⟩
  · exact ⟨v,.inr rfl,paint hlen hp hj hi hgt hfs r h⟩

end Chroma.Short
end

/- SplitCable -/
section
namespace Chroma.Short
open Finset OS

variable {V : Type} {G : Frame V} {R W : Table} {f g : ℕ → V}

private theorem cable_of_zip {p : List ℕ} (len : p.length = (slots W).length)
    (ord : ((slots W).zip p).Pairwise (fun a b => a.1 < b.1 ∨ a.2 < b.2))
    (edge : ∀ i j, (i,j) ∈ (slots W).zip p ↔
      i < W.length ∧ j < R.length ∧ f j ∈ G.nb (g i)) : Cable G R W f g p := by
  have sorted (i j : ℕ) (hij : i < j) (hj : j < p.length)
      (he : (slots W).getD i 0 = (slots W).getD j 0) : p.getD i 0 < p.getD j 0 := by
    have hl : ((slots W).zip p).length = p.length := by simp [len]
    have hi := hij.trans hj
    have ht := List.pairwise_iff_getElem.mp ord i j (hl.symm ▸ hi) (hl.symm ▸ hj) hij
    rw [List.getElem_zip,List.getElem_zip] at ht
    rw [List.getD_eq_getElem _ _ (len ▸ hi),List.getD_eq_getElem _ _ (len ▸ hj)] at he
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj]
    exact ht.resolve_left (not_lt_of_ge he.ge)
  have inj {i j : ℕ} (hi : i < p.length) (hj : j < p.length)
      (he : (slots W).getD i 0 = (slots W).getD j 0)
      (hp : p.getD i 0 = p.getD j 0) : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exact ((sorted i j h hj he).ne hp).elim
    · exact h
    · exact ((sorted j i h hi he.symm).ne hp.symm).elim
  have adj {i j : ℕ} (hi : i < W.length) (hj : j < R.length) :
      f j ∈ G.nb (g i) ↔
        ∃ k < p.length, (slots W).getD k 0 = i ∧ p.getD k 0 = j := by
    rw [← gate_zip len,edge,and_iff_right hi,and_iff_right hj]
  refine ⟨len,⟨fun k hk => slot_lt (gate_getD_mem (len ▸ hk)),?_,?_⟩,⟨?_,?_,?_⟩,sorted⟩
  · intro i k hk j hj he
    obtain ⟨hk,hk'⟩ := mem_gateSet.mp hk
    obtain ⟨hj,hj'⟩ := mem_gateSet.mp hj
    exact inj hk hj he (hk'.trans hj'.symm)
  · intro i hi j hj
    rw [G.mem_swap,adj hj hi]
    exact ⟨fun ⟨k,hk,a,b⟩ => ⟨k,mem_gateSet.mpr ⟨hk,b⟩,a⟩,
      fun ⟨k,hk,a⟩ => ⟨k,(mem_gateSet.mp hk).1,a,(mem_gateSet.mp hk).2⟩⟩
  · intro k hk
    exact ((edge _ _).mp ((gate_zip len).mpr ⟨k,len.symm ▸ hk,rfl,rfl⟩)).2.1
  · intro i k hk j hj he
    obtain ⟨hk,hk'⟩ := mem_gateSet.mp hk
    obtain ⟨hj,hj'⟩ := mem_gateSet.mp hj
    exact inj (len.symm ▸ hk) (len.symm ▸ hj) (hk'.trans hj'.symm) he
  · intro i hi j hj
    rw [adj hi hj]
    exact ⟨fun ⟨k,hk,a,b⟩ => ⟨k,mem_gateSet.mpr ⟨len ▸ hk,a⟩,b⟩,
      fun ⟨k,hk,b⟩ => ⟨k,len.symm ▸ (mem_gateSet.mp hk).1,(mem_gateSet.mp hk).2,b⟩⟩

end Chroma.Short

namespace Chroma.Frame.SplitBad
open Finset OS Short

variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
    {R W : Table} {f g : ℕ → V}

/-- Every exit of B reaches S. List its neighbours there in increasing
index order, allowing other exits of S to be left out. -/
theorem cable (b : G.SplitBad S B R) (hc : G.Cubic) (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models R f) (mw : (G.restrict B).Models W g)
    (hw : WellFormed W) : ∃ p, Cable G R W f g p := by
  let row (i : ℕ) := (List.range R.length).filter fun j => decide (f j ∈ G.nb (g i))
  have row_size (i : ℕ) (hi : i < W.length) :
      (row i).length = 3 - (typed W i).card := by
    have hx := (mem_inter.mp (mw.copy.verts (mem_image_of_mem g (mem_range.mpr hi)))).2
    have eq : G.nb (g i) ∩ S = G.nb (g i) \ B := by
      ext y
      rw [mem_inter,mem_sdiff]
      exact ⟨fun ⟨he,hy⟩ => ⟨he,fun e => (mem_sdiff.mp (b.sub.1 e)).2 hy⟩,
        fun ⟨he,hn⟩ => ⟨he,b.exit hx he hn⟩⟩
    have inj : Set.InjOn f (↑((range R.length).filter (fun j => f j ∈ G.nb (g i))) : Set ℕ) :=
      mr.inj.mono (filter_subset _ _)
    unfold row
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),← List.filter_toFinset,
      List.toFinset_range,← card_image_of_injOn inj,
      ← filter_image (p := fun y => y ∈ G.nb (g i)),← mr.verts,G.restrict_verts hs,
      filter_mem_eq_inter,inter_comm,eq,outside_card hc mw hw hi]
  let e := (List.range W.length).flatMap fun i => (row i).map (Prod.mk i)
  let p := e.map Prod.snd
  have left : e.map Prod.fst = slots W := by
    unfold e
    rw [List.map_flatMap,slots]
    refine List.flatMap_congr fun i hi => ?_
    rw [List.map_map]
    change (row i).map (fun _ => i) = _
    rw [List.map_const',row_size i (List.mem_range.mp hi)]
  have len : p.length = (slots W).length := by rw [← left,List.length_map,List.length_map]
  have zip : (slots W).zip p = e := by
    rw [← left]
    simpa only [List.unzip_eq_map] using List.zip_unzip e
  refine ⟨p,cable_of_zip len ?_ ?_⟩
  · rw [zip]
    refine List.pairwise_flatMap.mpr ⟨?_,List.pairwise_lt_range.imp ?_⟩
    · intro i _
      exact List.pairwise_map.mpr ((List.pairwise_lt_range.filter _).imp fun h => .inr h)
    intro i j hij x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact .inl hij
  intro i j
  rw [zip]
  simp [e,row]

end Chroma.Frame.SplitBad
end

/- ITube2 -/
section
namespace Chroma.Short
open Mix Mix.Tile

theorem tube2_rows : tube2Book.Rows (groups 6) :=
  (Book.join (Ps := groups 6) 0 9 tube2_part0 (Book.join (Ps := groups 6) 9 16 tube2_part9 (Book.join (Ps := groups 6) 25 21 tube2_part25 (Book.join (Ps := groups 6) 46 28 tube2_part46 (Book.join (Ps := groups 6) 74 32 tube2_part74 (Book.join (Ps := groups 6) 106 44 tube2_part106 tube2_last150))))))

theorem tube2_strong : Strong tube2 :=
  Book.strong tube2_ready tube2_good (by decide) tube2_direct (by decide) tube2_rows

end Chroma.Short
end

/- ITube5 -/
section
namespace Chroma.Short
open Mix Mix.Tile

theorem tube5_rows : tube5Book.Rows (groups 6) :=
  (Book.join (Ps := groups 6) 0 9 tube5_part0 (Book.join (Ps := groups 6) 9 16 tube5_part9 (Book.join (Ps := groups 6) 25 21 tube5_part25 (Book.join (Ps := groups 6) 46 23 tube5_part46 (Book.join (Ps := groups 6) 69 35 tube5_part69 (Book.join (Ps := groups 6) 104 37 tube5_part104 tube5_last141))))))

theorem tube5_strong : Strong tube5 :=
  Book.strong tube5_ready tube5_good (by decide) tube5_direct (by decide) tube5_rows

end Chroma.Short
end

/- ITubes -/
section
namespace Chroma.Short
open Mix

theorem tubeList_strong : ∀ s ∈ tubeList, Strong s := by
  simp only [tubeList,List.forall_mem_cons]
  exact ⟨tube0_strong,tube1_strong,tube2_strong,tube3_strong,tube4_strong,tube5_strong,tube6_strong,tube7_strong,by simp⟩

end Chroma.Short
end
