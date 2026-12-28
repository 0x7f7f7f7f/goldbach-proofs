import Conjectures.ArxivProblems.FourHomogeneous.Part14
import Conjectures.ArxivProblems.FourHomogeneous.Part29
import Conjectures.ArxivProblems.FourHomogeneous.Part31
import Conjectures.ArxivProblems.FourHomogeneous.Part33

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- FixedTables -/
section
namespace Chroma.Survey.FixedCheck

open TriWord Contact

def pathBits (n : ℕ) (ks : List ℕ) (i j base out : ℕ) : ℕ :=
  if i = j then allBits
  else arcBits n ks i j base out &&& arcBits n ks j i base out

theorem path_good {s : Script} {i j base out r : ℕ} {tri : Bool} (hr : r ≤ 6)
    (h : TryPath s i j (base+r) (out+tri.toNat)) :
    (pathBits (script s).length (turns s) i j base out).testBit (bitIndex r tri) = true := by
  unfold pathBits
  split
  · exact all_good tri hr
  next ne =>
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨arc_good hr (h ne).1, arc_good hr (h ne).2⟩

def alternate (n : ℕ) (ks : List ℕ) (a b : Name) : ℕ :=
  let i := a.kind.redirect a.root
  if i = a.root then allBits else
    pathBits n ks i b.root (a.height+b.height+a.kind.grow) (a.kind.known+b.kind.known)

theorem alt_good {s : Script} {a b : Name} {r : ℕ} {tri : Bool} (hr : r ≤ 6)
    (h : FixedOne s a b r tri) :
    (alternate (script s).length (turns s) a b).testBit (bitIndex r tri) = true := by
  unfold alternate
  dsimp only
  split
  · exact all_good tri hr
  apply path_good hr
  rw [Nat.add_right_comm _ a.kind.grow, Nat.add_comm _ tri.toNat, ← Nat.add_assoc]
  exact h.2

def pairBits (n : ℕ) (ks : List ℕ) (a b : Name) : ℕ :=
  if a.root = b.root then
    if a.kind = b.kind ∧ a.kind ≠ .low then oddBits else 0
  else
    pathBits n ks a.root b.root (a.height+b.height) (a.kind.known+b.kind.known) &&&
    alternate n ks a b &&& alternate n ks b a

theorem pair_good {s : Script} {a b : Name} {r : ℕ} {tri : Bool} (hr : r ≤ 6)
    (h : FixedFit s a b r tri) :
    (pairBits (script s).length (turns s) a b).testBit (bitIndex r tri) = true := by
  by_cases he : a.root = b.root
  · rw [FixedFit,ite_eq_left he] at h
    obtain ⟨rfl,hk,hn,ho⟩ := h
    rw [pairBits,ite_eq_left he,ite_eq_left (And.intro hk hn)]
    exact odd_good hr ho
  rw [FixedFit,ite_eq_right he] at h
  rw [pairBits,ite_eq_right he,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨⟨path_good hr ?_,alt_good hr h.1⟩,alt_good hr h.2⟩
  rw [Nat.add_comm _ tri.toNat, ← Nat.add_assoc]
  exact h.1.1

/-- The bits for successive candidate endpoints are shifted by one each. -/
def pack (f : Name → ℕ) : List Name → ℕ
  | [] => 0
  | b :: l => f b ||| (pack f l <<< 1)

theorem pack_good {f : Name → ℕ} {l : List Name} {j k : ℕ} (hj : j < l.length)
    (h : (f (findPoint l j)).testBit k = true) :
    (pack f l).testBit (k+j) = true := by
  induction l generalizing j with
  | nil => simp at hj
  | cons b l ih =>
    rw [pack,Nat.testBit_or,Bool.or_eq_true]
    cases j with
    | zero => exact .inl h
    | succ j =>
      right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.add_succ,
        Nat.succ_sub_one]
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
      exact ⟨by omega,ih hj h⟩

/-- Use a single order of computation for both directions of a pair. -/
def orderedPair (n : ℕ) (ks : List ℕ) (a b : Name) : ℕ :=
  if b.root < a.root then pairBits n ks b a else pairBits n ks a b

theorem ordered_good {s : Script} {a b : Name} {r : ℕ} {tri : Bool} (hr : r ≤ 6)
    (h : FixedFit s a b r tri) :
    (orderedPair (script s).length (turns s) a b).testBit (bitIndex r tri) = true := by
  unfold orderedPair
  split
  next hlt =>
    apply pair_good hr
    rw [FixedFit,ite_eq_right (ne_of_gt hlt)] at h
    rw [FixedFit,ite_eq_right (ne_of_lt hlt)]
    exact h.symm
  exact pair_good hr h

/-- One row comprises fourteen 16-bit groups. All rows of the matrix
are packed into a single integer so the scan can reuse the computation. -/
def rawRows (n : ℕ) (ks : List ℕ) (ps : List Name) : List Name → ℕ
  | [] => 0
  | a :: l => pack (orderedPair n ks a) ps ||| (rawRows n ks ps l <<< 224)

theorem raw_good {n : ℕ} {ks : List ℕ} {ps l : List Name} {i k : ℕ}
    (hi : i < l.length) (h : (pack (orderedPair n ks (findPoint l i)) ps).testBit k = true) :
    (rawRows n ks ps l).testBit (224*i+k) = true := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [rawRows,Nat.testBit_or,Bool.or_eq_true]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add]
      exact .inl h
    | succ i =>
      right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        show 224*(i+1)+k-224 = 224*i+k by omega]
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at hi
      exact ⟨by omega,ih hi h⟩

def matrix (s : Script) :=
  rawRows (script s).length (turns s) (points s) (points s)

def table (s : Script) : Contact.Table where
  n := (points s).length
  read := findPoint (points s)
  row i r tri := (matrix s >>> (224*i + bitIndex r tri)) % 65536

theorem covers {s : Script} (hs : (points s).length ≤ 16) :
    Covers (table s) (Fixed s) (FixedFit s) where
  legal _ h := point_exists h
  step i hi j hj r hr tri h := by
    change i < (points s).length at hi
    change j < (points s).length at hj
    change ((matrix s >>> (224*i + bitIndex r tri)) % 2^16).testBit j = true
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight,
      Nat.add_assoc]
    exact ⟨lt_of_lt_of_le hj hs,raw_good hi (pack_good hj (ordered_good hr h))⟩

end Chroma.Survey.FixedCheck
end

/- FixedEdges -/
section
namespace Chroma.Survey.FixedCheck
open Contact

abbrev Edge := Mark × Mark

/-- For these short words the cut between indices four and five gives
a two-colouring of every admissible triangle edge. -/
def leftSide (T : Contact.Table) (m : Mark) :=
  decide ((T.read m.a).root < 5) || decide ((T.read m.b).root < 5)

def separated (T : Contact.Table) : Bool :=
  (edges T).all fun p => leftSide T p.1 != leftSide T p.2

def shade (e : ℕ → ℕ) (f : Columns) (i : ℕ) :=
  decide ((f i 0).root < 5) || decide ((f i (e i)).root < 5)

variable {T : Contact.Table} {K : Name → Prop} {P : Accept}
  {e d : ℕ → ℕ} {f g : Columns} {i j : ℕ} {p q : Edge}

private theorem shade_ne (hc : Covers T K P) (hsep : separated T = true)
    (h : Scan K P 2 3 e f) : shade e f 0 ≠ shade e f 1 := by
  obtain ⟨p,hp,hz,ho⟩ := mem_edges hc h
  have hne := bne_iff_ne.mp (List.all_eq_true.mp hsep p hp)
  simpa only [leftSide,shade,hz.2.1,hz.2.2,ho.2.1,ho.2.2] using hne

private def flank (i j k : ℕ) := if k = 0 then i else j

private theorem two_of_three (h : Scan K P 3 3 e f) (hij : i < j) (hj : j < 3) :
    Scan K P 2 3 (fun x => e (flank i j x)) (fun x => f (flank i j x)) := by
  have hf (x : ℕ) : flank i j x < 3 := by unfold flank; split <;> omega
  refine ⟨fun x _ => h.width _ (hf x),fun x _ => h.legal _ (hf x),
    fun x _ => h.fork _ (hf x),?_⟩
  intro x hx y hy hxy u hu v hv
  have hx' : x = 0 := by omega
  have hy' : y = 1 := by omega
  subst x y
  have hp := h.path i (by omega) j hj hij u hu v hv
  rcases show j-i = 1 ∨ j-i = 2 by omega with hl|hl
  · rw [hl,show 3+i-j = 2 by omega] at hp
    exact hp
  rw [hl,show 3+i-j = 1 by omega] at hp
  exact ⟨hp.2 (by decide),fun _ => hp.1⟩

theorem no_three (hc : Covers T K P) (hsep : separated T = true)
    (h : Scan K P 3 3 e f) : False := by
  have sep (i j : ℕ) (hij : i < j) (hj : j < 3) : shade e f i ≠ shade e f j :=
    shade_ne hc hsep (two_of_three h hij hj)
  have no (a b c : Bool) : a ≠ b → a ≠ c → b ≠ c → False := by
    cases a <;> cases b <;> cases c <;> decide
  exact no _ _ _ (sep 0 1 (by decide) (by decide))
    (sep 0 2 (by decide) (by decide)) (sep 1 2 (by decide) (by decide))

/-- A seat records the column, followed by the chosen endpoint index. -/
private abbrev Seat := ℕ × ℕ

private def seats (p : Edge) : List Seat :=
  [(0,p.1.a),(0,p.1.b),(1,p.2.a),(1,p.2.b)]

private def width (p : Edge) (i : ℕ) : ℕ := if i = 0 then p.1.w else p.2.w

private def cost (p : Edge) (x y : Seat) :=
  if x.1 = y.1 then 2 else 3 + width p x.1 + width p y.1

private def witness (T : Contact.Table) (p q : Edge) : Bool :=
  (seats p).any fun x => (seats q).any fun u =>
    x.2 == u.2 && (seats p).any fun y => (seats q).any fun v =>
      y.2 == v.2 && (T.read x.2).root != (T.read y.2).root &&
        decide (cost p x y + cost q u v + extra (T.read x.2) + extra (T.read y.2) ≤ 8)

def shared (T : Contact.Table) : Bool :=
  (edges T).all fun p => (edges T).all fun q => witness T p q

private theorem occurs {x : Seat}
    (hp : Shows T p.1 e f 0 ∧ Shows T p.2 e f 1) (hx : x ∈ seats p) :
    x.1 < 2 ∧ width p x.1 = e x.1 ∧ ∃ u ≤ e x.1, f x.1 u = T.read x.2 := by
  simp only [seats,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨by simp,hp.1.1,0,Nat.zero_le _,hp.1.2.1.symm⟩
  · exact ⟨by simp,hp.1.1,e 0,le_rfl,hp.1.2.2.symm⟩
  · exact ⟨by simp,hp.2.1,0,Nat.zero_le _,hp.2.2.1.symm⟩
  exact ⟨by simp,hp.2.1,e 1,le_rfl,hp.2.2.2.symm⟩

private theorem distance {x y : Seat}
    (hp : Shows T p.1 e f 0 ∧ Shows T p.2 e f 1) (hx : x ∈ seats p) (hy : y ∈ seats p) :
    PartDistance e f (T.read x.2) (T.read y.2) (cost p x y) := by
  obtain ⟨hi,he,u,hu,hx'⟩ := occurs hp hx
  obtain ⟨hj,hd,v,hv,hy'⟩ := occurs hp hy
  exact ⟨x.1,hi,y.1,hj,u,hu,v,hv,hx',hy',by rw [cost,he,hd]⟩

theorem two_edges (hc : Covers T K P) (hs : shared T = true)
    (h₁ : Scan K P 2 3 e f) (h₂ : Scan K P 2 3 d g) :
    ∃ a b ca cb, a.root ≠ b.root ∧ PartDistance e f a b ca ∧
      PartDistance d g a b cb ∧ ca + cb + extra a + extra b ≤ 8 := by
  obtain ⟨p,hp,hp'⟩ := mem_edges hc h₁
  obtain ⟨q,hq,hq'⟩ := mem_edges hc h₂
  have h := List.all_eq_true.mp (List.all_eq_true.mp hs p hp) q hq
  simp only [witness,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq] at h
  obtain ⟨x,hx,u,hu,ex,y,hy,v,hv,⟨ey,hne⟩,bound⟩ := h
  have hq'' := distance hq' hu hv
  rw [← ex,← ey] at hq''
  exact ⟨_,_,_,_,hne,distance hp' hx hy,hq'',bound⟩

end Chroma.Survey.FixedCheck
end

/- FixedProof11 -/
section
namespace Chroma.Survey.FixedCheck
open TriWord

def SmallFixed (s : Script) : Prop :=
  s ∈ ordinaryTable 11 ∨ s ∈ ordinaryTable 12 ∨
    s ∈ Special.table 11 ∨ s ∈ Special.table 13

def verify (s : Script) : Bool :=
  let T := table s
  decide ((points s).length ≤ 16) && (Contact.noSingle T &&
    (Contact.noFive T && (Contact.checkEcho T && (separated T && shared T))))

theorem ordinary_eleven : (ordinaryTable 11).all verify = true := by decide +kernel
theorem special_eleven : (Special.table 11).all verify = true := by decide +kernel

end Chroma.Survey.FixedCheck
end

/- FixedProof12 -/
section
namespace Chroma.Survey.FixedCheck
open TriWord

theorem ordinary_twelve : (ordinaryTable 12).all verify = true := by decide +kernel
theorem special_thirteen : (Special.table 13).all verify = true := by decide +kernel

end Chroma.Survey.FixedCheck
end

/- FixedScan -/
section
namespace Chroma.Survey.FixedCheck
open TriWord
variable {s : Script} {a b c : Name} {e d : ℕ → ℕ} {f g : Columns}

/-- All the masks and the tests above reduce in the kernel, in the
original coordinates of the 45 ordinary and 12 special scripts. -/
theorem verified (hs : SmallFixed s) :
    Contact.Covers (table s) (Fixed s) (FixedFit s) ∧
      Contact.noSingle (table s) = true ∧ Contact.noFive (table s) = true ∧
      Contact.checkEcho (table s) = true ∧ separated (table s) = true ∧
      shared (table s) = true := by
  have h : verify s = true := by
    rcases hs with h|h|h|h
    · exact List.all_eq_true.mp ordinary_eleven _ h
    · exact List.all_eq_true.mp ordinary_twelve _ h
    · exact List.all_eq_true.mp special_eleven _ h
    exact List.all_eq_true.mp special_thirteen _ h
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨covers h.1,h.2⟩

theorem noSingle (hs : SmallFixed s) : ¬ Single (Fixed s) (FixedFit s) a b c :=
  Contact.single (verified hs).1 (verified hs).2.1

theorem noFive (hs : SmallFixed s) : ¬ Scan (Fixed s) (FixedFit s) 4 5 e f :=
  Contact.five (verified hs).1 (verified hs).2.2.1

theorem echo (hs : SmallFixed s) (h : Scan (Fixed s) (FixedFit s) 5 0 e f) :
    Echo e f :=
  Contact.echo (verified hs).1 (verified hs).2.2.2.1 h

theorem noTriple (hs : SmallFixed s) : ¬ Scan (Fixed s) (FixedFit s) 3 3 e f :=
  no_three (verified hs).1 (verified hs).2.2.2.2.1

theorem common (hs : SmallFixed s) (h₁ : Scan (Fixed s) (FixedFit s) 2 3 e f)
    (h₂ : Scan (Fixed s) (FixedFit s) 2 3 d g) :
    ∃ a b ca cb, a.root ≠ b.root ∧ PartDistance e f a b ca ∧
      PartDistance d g a b cb ∧ ca + cb + extra a + extra b ≤ 8 :=
  two_edges (verified hs).1 (verified hs).2.2.2.2.2 h₁ h₂

end Chroma.Survey.FixedCheck
end

/- ITube2Block2 -/
section
namespace Chroma.Short
open Mix Mix.Tile

theorem tube2_part25 : tube2Book.Rows (((groups 6).drop 25).take 21) :=
  Scale.of_batch (zs := [298007172885737399843728284841907541713321821148651519761897748721442254867731157370339814144644044013194104363243603877933635658982150381468042739931629321651672508831495802626374526405958224455,11624824087102045449684597815423854111034773723640151918730294807,47098219899517240353239245435946702498076067934026242094869,16694758924640027182029105703435380558862985440288303016080918,3630067203,2855310096127996926118219663115,45238463236,61967167537666875432750822922,1503701507,2138928210398777479793659481023601725139045759135054637091942616644508680050618330298248784681243101760553042607376695816889532389604961529962429268466548356764212366609170538607753618194037328591950366574967810894,1601717708419860890372970669617077863331636449603521331856539229247799322,26137192099532676656870903941808624641230563107835806538018838,3400850469622690888519658351104985173721845648863430846964268569331481,4512979971,8768356010712668433539242146562060,275546115,15336927646987322374635792006923,491191299,32413851399606656820024325642,240744155140,267748889873438320207449735487230886616569540874957751030160384562680548294036191961927978785198611862805095297288246012167082175498792988069575846879324252511583905373142386445296839853403718])
    (by decide +kernel)

end Chroma.Short
end

/- ITube2Block1 -/
section
namespace Chroma.Short
open Mix Mix.Tile

theorem tube2_part9 : tube2Book.Rows (((groups 6).drop 9).take 16) :=
  Scale.of_batch (zs := [200930084797283652893735434091437460059374664740265899629539263797746677829140319187651835429596339055077780951832807366445687153556692174579200264865591162257667945978861908910945502571343301703,4509429253113659443832534546936754724259613925494549659728396908134425,161756536490550473711112,27892710233589745090072462134539,425422793158902024467736012836706576293526743641102995491672098936613714264886558177819582600565835680879551895135806845415088113151292306544519358770454798905917414855500624409598996416965335969032183843808870089904976,3562873126652938975103944775454120501860891912676322989497096151124249,12976229531553633739094476097964624337356163200491902893961674775,438979866517350426678030739491333470316795586121646909711340185705293962011,3561376003,14048952958639373915293576314064090533688091687559541424076323783404889393806983344256462893236973124939249640370847777915175419144194458110195158810805382357275430795160909792666649805781571899380654939979,10183613299035845980834558093801754017075924069950133494984875799,1670529768790155445425889007512602592446559722067982529862934,756334915074600821127657588096258013761814570220928215610906473161062882587,2956632835,3375324043301848586745305098,37987456516])
    (by decide +kernel)

end Chroma.Short
end

/- SurveyPort -/
section
namespace Chroma.TriWord
open Finset Survey

def Part.routes : Part → ℕ → List ℕ
  | .yy, 3 => [3,1]
  | .yy, 4 => [4,2]
  | .five, 5 => [5,1]
  | .five, 6 => [6,2]
  | .five, 8 => [8,7,4]
  | .tip, 3 => [3,2,1]
  | .apex, 3 => [3,1]
  | .bend, 4 => [4,1]
  | .bend, 5 => [5,2]
  | .plain, 3 => [3,2,1]
  | .plain, 4 => [4,2,1]
  | .outer, 3 => [3,2,1]
  | .outer, 5 => [5,4,2,1]
  | _, j => [j]

def Part.kind : Part → ℕ → Role
  | .yy, 3 | .yy, 4 | .five, 5 | .five, 6 | .bend, 4 => .mid
  | .five, 8 => .pent
  | .tip, 3 => .tip
  | .apex, 3 => .lead
  | .bend, 5 => .bend
  | .plain, 3 | .plain, 4 => .stem
  | .outer, 3 => .wing
  | .outer, 5 => .tail
  | _, _ => .low

def Part.steps (p : Part) (j : ℕ) (b : Bool) : List ℕ :=
  if b then match p, j with
    | .five, 8 => [8,7,6,2]
    | .tip, 3 => [3,2,0]
    | .apex, 3 => [3,2]
    | .bend, 5 => [5,3]
    | _, _ => p.routes j
  else p.routes j

def tag (s : Script) (k j : ℕ) : Name :=
  ⟨offset s k + ((partAt s k).routes j).getLastD 0,(partAt s k).kind j⟩

structure Port (s : Script) (k j : ℕ) : Prop where
  blk : k < s.length
  bound : j < (partAt s k).rows.length
  hole : 0 < (partAt s k).room j

def Tags {V : Type} (s : Script) (f : ℕ × ℕ → V) (a : V → Name) : Prop :=
  ∀ k j, Port s k j → a (f (k,j)) = tag s k j

end Chroma.TriWord
end

/- RemoteDef -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V]

def InTriangle (G : Frame V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ ∃ y ∈ G.nb x ∩ S, ∃ z ∈ G.nb x ∩ S, z ∈ G.nb y

structure Guests (G : Frame V) (n : ℕ) (v : ℕ → V) (t : ℕ) (w : ℕ → V) (m : ℕ) : Prop where
  points : ∃ U : Finset V, U.card = m ∧
    (∀ x ∈ U, G.InTriangle (G.verts \ (range n).image v) x ∧ ∃ i ≤ t, w i = x) ∧
    (∀ x ∈ U, ∀ y ∈ U, y ∉ G.nb x)

def Guided (G : Frame V) (B : Finset V) (u w : V) (r : ℕ) (tri : Bool) : Prop :=
  ∃ p : ℕ → V, p 0 = u ∧ p r = w ∧ (∀ i ≤ r, p i ∈ B) ∧
    (∀ i ≤ r, ∀ j ≤ r, p i = p j → i = j) ∧ (∀ i < r, p (i+1) ∈ G.nb (p i)) ∧
    (tri = true → ∃ i ≤ r, G.InTriangle B (p i))

def PortsAt (G : Frame V) (S B : Finset V) (a : V → Survey.Name)
    (x y : Survey.Name) (r : ℕ) (tri : Bool) : Prop :=
  ∃ u ∈ B, ∃ i ∈ G.nb u ∩ S, ∃ w ∈ B, ∃ j ∈ G.nb w ∩ S,
    (u ≠ w ∨ i ≠ j) ∧ a i = x ∧ a j = y ∧ G.Guided B u w r tri

end Chroma.Frame
end

/- GuestCount -/
section
namespace Chroma.Frame.GuestCut
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V}
  {v z w : ℕ → V} {n i j r s q t m : ℕ} {x y : V}

/-- A vertex of the circuit in a triangle belongs to an edge of the circuit
lying on a triangle. This only uses the bound of three on the degrees. -/
theorem vertex_turn (d : G.Circuit q z) (hi : i < q) (ht : G.HasTri (z i)) :
    ∃ k ∈ G.turns q z, z i = z k ∨ z i = z (roll q k) := by
  obtain ⟨j,hj,hji⟩ := roll_prev hi
  have hj' := d.edge j hj
  rw [hji] at hj'
  have edge {a b : V} (hb : b ∈ G.nb (z i)) (hab : b ∈ G.nb a)
      (he : a = z (roll q i) ∨ a = z j) :
      ∃ k ∈ G.turns q z, z i = z k ∨ z i = z (roll q k) := by
    rcases he with rfl|rfl
    · exact ⟨i,mem_turns.mpr ⟨hi,b,hb,hab⟩,.inl rfl⟩
    exact ⟨j,mem_turns.mpr ⟨hj,b,hab,by rwa [hji]⟩,.inr (congrArg z hji.symm)⟩
  obtain ⟨a,ha,b,hb,hab⟩ := ht
  by_cases he : a = z (roll q i) ∨ a = z j
  · exact edge hb hab he
  have full := Board.SmallCore.full ha (d.edge i hi) (G.symm hj')
    (fun e => he (.inl e)) (fun e => he (.inr e)) (d.no_reverse hj hi (congrArg z hji))
  rw [full,mem_insert,mem_insert,mem_singleton] at hb
  exact edge ha (G.symm hab) (hb.resolve_left (G.ne hab).symm)

/-- Nonadjacent witnesses have to use different turn edges. -/
theorem independent_count (d : G.Circuit q z) (U : Finset V)
    (hu : ∀ x ∈ U, G.HasTri x ∧ ∃ i < q, z i = x)
    (sep : ∀ x ∈ U, ∀ y ∈ U, y ∉ G.nb x) :
    (0 < U.card → G.Touches q z) ∧ U.card ≤ (G.turns q z).card := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := card_pos.mp h
    obtain ⟨ht,i,hi,rfl⟩ := hu x hx
    exact ⟨i,hi,ht⟩
  have pick : ∀ x ∈ U, ∃ k ∈ G.turns q z, x = z k ∨ x = z (roll q k) := by
    intro x hx
    obtain ⟨ht,i,hi,rfl⟩ := hu x hx
    exact vertex_turn d hi ht
  choose! k hk he using pick
  apply card_le_card_of_injOn k (fun x hx => hk x hx)
  intro x hx y hy eq
  have ey := he y hy
  rw [← eq] at ey
  have ed := d.edge _ (mem_turns.mp (hk x hx)).1
  rcases he x hx with h|h <;> rcases ey with e|e
  · exact h.trans e.symm
  · exact False.elim (sep _ hx _ hy (by rw [h,e]; exact ed))
  · exact False.elim (sep _ hy _ hx (by rw [h,e]; exact ed))
  exact h.trans e.symm

/-- A triangle entirely inside S cannot send an edge to any triangle
vertex outside S. Otherwise there is either a forbidden adjacent pair
of triangles, or two triangles sharing an edge and hence a square. -/
theorem away (h : G.LongStage) {S : Finset V}
    (hx : G.InTriangle S x) (hy : G.HasTri y) (ho : y ∉ S) : y ∉ G.nb x := by
  intro he
  obtain ⟨_,a,ha,b,hb,hab⟩ := hx
  obtain ⟨xa,sa⟩ := mem_inter.mp ha
  obtain ⟨xb,sb⟩ := mem_inter.mp hb
  have ya : y ≠ a := fun e => ho (e.symm ▸ sa)
  have yb : y ≠ b := fun e => ho (e.symm ▸ sb)
  obtain ⟨u,xu,yu⟩ := h.adj_triangle he ⟨a,xa,b,xb,hab⟩ hy
  rw [Board.SmallCore.full he xa xb ya yb (G.ne hab),mem_insert,mem_insert,
    mem_singleton] at xu
  rcases xu.resolve_left (G.ne yu).symm with rfl|rfl
  · exact h.four_free (Moore.four xb (G.symm hab) (G.symm yu) (G.symm he)
      (G.ne xa) yb.symm)
  exact h.four_free (Moore.four xa hab (G.symm yu) (G.symm he) (G.ne xb) ya.symm)

private theorem apart (hi : i < n) (hj : j < n) (hg : 3 ≤ arcGap n i j)
    (hr : r = i ∨ r = roll n i) (hs : s = j ∨ s = roll n j) :
    r ≠ s ∧ s ≠ roll n r ∧ r ≠ roll n s := by
  unfold arcGap Nat.dist at hg
  unfold roll at hr hs ⊢
  split_ifs at hr hs ⊢ <;> omega

/-- Pick one retained endpoint of each old triangle edge, and add the
independent guests of the ear. All representatives are mutually nonadjacent. -/
theorem count (h : G.LongStage) (N : G.Near n v) (d : G.Circuit q z)
    (ga : G.Guests n v t w m) (we : ∀ k ≤ t, ∃ j < q, z j = w k)
    {K : Finset ℕ} (hs : K ⊆ G.turns n v)
    (hit : ∀ k ∈ K, ∃ r, (r = k ∨ r = roll n k) ∧ ∃ a < q, z a = v r) :
    (0 < K.card + m → G.Touches q z) ∧ K.card + m ≤ (G.turns q z).card := by
  obtain ⟨U,hu,ht,sep⟩ := ga.points
  choose! f hf hz using hit
  have old (k : ℕ) (hk : k ∈ K) : f k < n ∧ G.HasTri (v (f k)) := by
    rcases hf k hk with e|e <;> rw [e]
    · exact ⟨(mem_turns.mp (hs hk)).1,N.turn_left (hs hk)⟩
    exact ⟨roll_lt N.pos _,N.turn_right (hs hk)⟩
  have dist (i : ℕ) (hi : i ∈ K) (j : ℕ) (hj : j ∈ K) (hne : i ≠ j) :
      f i ≠ f j ∧ f j ≠ roll n (f i) ∧ f i ≠ roll n (f j) :=
    apart (mem_turns.mp (hs hi)).1 (mem_turns.mp (hs hj)).1
      (N.turn_gap h (hs hi) (hs hj) hne) (hf i hi) (hf j hj)
  have inj : Set.InjOn (fun k => v (f k)) (↑K : Set ℕ) := by
    intro i hi j hj e
    by_contra hne
    exact (dist i hi j hj hne).1 (N.inj (mem_range.mpr (old i hi).1)
      (mem_range.mpr (old j hj).1) e)
  let A := K.image fun k => v (f k)
  have av (x : V) (hx : x ∈ A) : x ∈ (range n).image v ∧ G.HasTri x ∧ ∃ i < q, z i = x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨mem_image_of_mem v (mem_range.mpr (old i hi).1),(old i hi).2,hz i hi⟩
  have dis : Disjoint A U := by
    apply disjoint_left.mpr
    intro x ax ux
    exact (mem_sdiff.mp (ht x ux).1.1).2 (av _ ax).1
  have cross (x : V) (ax : x ∈ A) (y : V) (uy : y ∈ U) : x ∉ G.nb y :=
    away h (ht y uy).1 (av x ax).2.1 (fun he => (mem_sdiff.mp he).2 (av x ax).1)
  have rep : ∀ x ∈ A ∪ U, G.HasTri x ∧ ∃ i < q, z i = x := by
    intro x hx
    rcases mem_union.mp hx with ax|ux
    · exact (av _ ax).2
    obtain ⟨⟨_,a,ha,b,hb,hab⟩,i,hi,rfl⟩ := ht _ ux
    exact ⟨⟨a,(mem_inter.mp ha).1,b,(mem_inter.mp hb).1,hab⟩,we i hi⟩
  have independent : ∀ x ∈ A ∪ U, ∀ y ∈ A ∪ U, y ∉ G.nb x := by
    intro x hx y hy he
    rcases mem_union.mp hx with ax|ux <;> rcases mem_union.mp hy with ay|uy
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ax
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ay
      have hne : i ≠ j := fun e => G.ne he (congrArg (fun k => v (f k)) e)
      obtain ⟨_,a,b⟩ := dist i hi j hj hne
      exact (N.no_chord h (old i hi).1 (old j hj).1 he).elim a b
    · exact cross _ ax _ uy (G.symm he)
    · exact cross _ ay _ ux he
    exact sep _ ux _ uy he
  have out := independent_count d _ rep independent
  rw [card_union_of_disjoint dis,hu,show A.card = K.card from card_image_of_injOn inj] at out
  exact out

end Chroma.Frame.GuestCut
end

/- GuestCut -/
section
namespace Chroma
open Finset OS TriWord

namespace Survey

/-- The chord tests with a variable lower bound on even circuits. -/
def ChordOKLimit (L : ℕ) (s : Script) (i j t outside : ℕ) : Prop :=
  let n := (script s).length
  let l := t + along n i j
  let touched := (met s i j).card + outside
  (l % 2 = 1 ∨ L ≤ l) ∧ (0 < touched → n ≤ l) ∧ (l = n → touched ≤ (corners s).card)

def TryPathLimit (L : ℕ) (s : Script) (i j t outside : ℕ) : Prop :=
  i ≠ j → ChordOKLimit L s i j t outside ∧ ChordOKLimit L s j i t outside

end Survey

open Survey
variable {V : Type} [DecidableEq V] {G : Frame V} {v w : ℕ → V}
  {n i j t m L : ℕ} {s : Script}

theorem TriWord.Plan.corners_turns (p : Plan G n v s) : corners s = G.turns n v := by
  ext k
  simp only [corners,mem_filter,mem_range,p.total,List.mem_cons,List.not_mem_nil,or_false]
  change k < n ∧ (role s k).corner ↔ k ∈ G.turns n v
  exact ⟨fun hk => (p.corner k hk.1).mp hk.2,
    fun hk => ⟨(Frame.mem_turns.mp hk).1,(p.corner k (Frame.mem_turns.mp hk).1).mpr hk⟩⟩

namespace Frame.GuestCut

theorem along_eq (hi : i < n) (hj : j < n) :
    along n i j = if i ≤ j then j-i else n+j-i := by
  unfold along
  split
  · rw [show n+j-i = j-i+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem along_arc (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    arcGap n i j ≤ along n i j ∧ ∃ P f, WheelArc n i j (along n i j) P f ∧
      ∀ k < n, along n i k ≤ along n i j → P k := by
  rw [along_eq hi hj]
  unfold arcGap Nat.dist
  split
  · refine ⟨by omega,_,_,WheelArc.line (by omega : i < j) hj,?_⟩
    intro k hk h
    rw [along_eq hi hk] at h
    split at h <;> omega
  refine ⟨by omega,_,_,WheelArc.wrap (by omega : j < i) hi,?_⟩
  intro k hk h
  rw [along_eq hi hk] at h
  split at h <;> omega

/-- Both the minimality and the tie breaker apply to a cut which keeps
an old turn endpoint or visits one of the new off-circuit triangles. -/
theorem trace_limit (h : G.LongStage) (p : Plan G n v s) (hf : G.NoEvenBelow L)
    (ga : G.Guests n v t w m) (hl : 4 ≤ t + along n i j) {P : ℕ → Prop}
    (tr : G.ArcTrace n v t w (t + along n i j) P)
    (hp : ∀ k < n, along n i k ≤ along n i j → P k) : ChordOKLimit L s i j t m := by
  obtain ⟨z,d,he,hv⟩ := tr
  have hs : met s i j ⊆ G.turns n v := by
    rw [← p.corners_turns]
    exact filter_subset _ _
  have hit : ∀ k ∈ met s i j, ∃ r, (r = k ∨ r = roll n k) ∧
      ∃ a < t + along n i j, z a = v r := by
    intro k hk
    have hmet := (mem_filter.mp hk).2
    rw [p.total] at hmet
    rcases hmet with h₁|h₂
    · have ku := (mem_turns.mp (hs hk)).1
      exact ⟨k,.inl rfl,(hv k ku).mpr (hp k ku h₁)⟩
    have ru := roll_lt p.near.pos k
    exact ⟨_,.inr rfl,(hv _ ru).mpr (hp _ ru h₂)⟩
  obtain ⟨touch,lower⟩ := count h p.near d ga he hs hit
  unfold ChordOKLimit
  dsimp only
  rw [p.total]
  refine ⟨?_,?_,?_⟩
  · by_cases odd : (t + along n i j) % 2 = 1
    · exact .inl odd
    exact .inr (le_of_not_gt fun lt => hf _ lt (by omega) ⟨z,d⟩)
  · intro pos
    exact le_of_not_gt fun lt => p.near.least _ hl lt z d (touch pos)
  intro eq
  by_cases pos : 0 < (met s i j).card + m
  · have ht := touch pos
    rw [eq] at d ht lower
    rw [p.corners_turns]
    exact lower.trans (p.near.best z d ht)
  omega

end Frame.GuestCut

namespace Frame

theorem Ear.try_path_limit (e : G.Ear n v i j t w) (h : G.LongStage)
    (p : Plan G n v s) (hf : G.NoEvenBelow L) (gt : 4 ≤ t + arcGap n i j)
    (ga : G.Guests n v t w m) : TryPathLimit L s i j t m := by
  intro _
  obtain ⟨a,P,f,hp,ap⟩ := GuestCut.along_arc e.left e.right e.ne
  obtain ⟨b,Q,g,hq,aq⟩ := GuestCut.along_arc e.right e.left e.ne.symm
  rw [arcGap,Nat.dist_comm,← arcGap] at b
  exact ⟨GuestCut.trace_limit h p hf ga (by omega) (e.trace p.near.toCircuit hp.rev (by omega)) ap,
    GuestCut.trace_limit h p hf ga (by omega) (e.trace p.near.toCircuit hq (by omega)) aq⟩

theorem Ear.try_path (e : G.Ear n v i j t w) (h : G.LongStage)
    (p : Plan G n v s) (hf : G.NoEvenBelow 12) (gt : 4 ≤ t + arcGap n i j)
    (ga : G.Guests n v t w m) : TryPath s i j t m :=
  e.try_path_limit h p hf gt ga

end Frame
end Chroma
end

/- TriVisit -/
section
namespace Chroma.Survey
open TriWord
def Name.site (a : Name) (b : Bool) := if b then a.kind.redirect a.root else a.root
def Name.size (a : Name) (b : Bool) := a.height + if b then a.kind.grow else 0

def Name.flame (a : Name) : Prop := Notify a.kind = true

end Chroma.Survey

namespace Chroma.Frame
open Survey TriWord Finset
variable {V : Type} [DecidableEq V]

/-- One side may return by a second route. Only use different starting
and ending sites, including after such a change. -/
def Outlines (G : Frame V) (n : ℕ) (v : ℕ → V) (a b : Name) (r : ℕ) (tri : Bool) : Prop :=
  ∀ q : Bool, a.site q ≠ b.root →
    let len := a.size q + b.height + r
    4 ≤ len + arcGap n (a.site q) b.root ∧
    ∃ w, G.Ear n v (a.site q) b.root len w ∧
      G.Guests n v len w (tri.toNat + a.kind.known + b.kind.known) ∧
      ((tri = true ∨ a.flame ∨ b.flame) → ∃ i ≤ len, G.HasTri (w i))

def Tested (G : Frame V) (S B : Finset V) (a : V → Name)
    (K : Name → Prop) (P : Accept) : Prop :=
  (∀ u ∈ B, ∀ x ∈ G.nb u ∩ S, K (a x)) ∧
    ∀ {i j r tri}, G.PortsAt S B a i j r tri → r ≤ 6 → P i j r tri

end Chroma.Frame
end

/- SevenDef -/
section
namespace Chroma.Survey
open TriWord

def Fleck (k : ℕ) (e : ℕ → ℕ) (f : Columns) : Prop :=
  ∃ i : ℕ, i+3 < k ∧ (∀ j, i ≤ j → j ≤ i+3 → e j = 0) ∧
    (f i 0).root = (f (i+3) 0).root ∧ (f (i+1) 0).root = (f (i+2) 0).root

def NearOne (s : Script) (a b : Name) (r : ℕ) (tri : Bool) : Prop :=
  let out := tri.toNat + a.kind.known + b.kind.known
  let h := a.height + b.height + r
  TryPathLimit 10 s a.root b.root h out ∧
    TryPathLimit 10 s (a.kind.redirect a.root) b.root (h + a.kind.grow) out ∧
    (a.kind = .pent → a.root = b.root + 2 → r % 2 = 1 ∨ 6 ≤ r)

def NearFit (s : Script) (a b : Name) (r : ℕ) (tri : Bool) : Prop :=
  if a.root = b.root then tri = false ∧ a.kind = b.kind ∧ a.kind ≠ .low ∧
    (r % 2 = 1 ∨ r = 8) ∧ ¬ (a.kind = .tip ∧ r = 1)
  else NearOne s a b r tri ∧ NearOne s b a r tri

def MiniFixed (s : Script) : Prop :=
  (s ∈ ordinaryTable 9 ∨ s ∈ ordinaryTable 10) ∧
    s ≠ [.five,.yy,.tip] ∧ s ≠ [.yy,.tip,.yy,.tip]

end Chroma.Survey
end

/- SevenMasks -/
section
namespace Chroma.Survey.Seven

open Contact

/-- A seven-position window permits an exterior path of length eight. -/
structure Covers (T : Contact.Table) (K : Name → Prop) (P : Accept) : Prop where
  legal : ∀ a, K a → ∃ i < T.n, T.read i = a
  step : ∀ i < T.n, ∀ j < T.n, ∀ r ≤ 8, ∀ tri, P (T.read i) (T.read j) r tri →
    (T.row i r tri).testBit j = true

variable {T : Contact.Table} {K : Name → Prop} {P : Accept} {e : ℕ → ℕ} {f : Columns}

theorem Covers.sixth (hc : Covers T K P) : Contact.Covers T K P :=
  ⟨hc.legal,fun i hi j hj r hr => hc.step i hi j hj r (by omega)⟩

theorem mem_edges (hc : Covers T K P) (h : Scan K P 2 3 e f) :
    ∃ p ∈ edges T, Shows T p.1 e f 0 ∧ Shows T p.2 e f 1 :=
  Contact.mem_edges hc.sixth h

/-- The two strips for each of the next six positions contain the
admissible direct endpoints and admissible individual fork endpoints. -/
def mask (T : Contact.Table) (q w a : ℕ) : ℕ :=
  joinBits (fun x =>
    let d := x/2 + 1
    let u := w + x % 2
    let m := T.row a (d + u) (q == 3)
    (if q = 0 then m else m &&& T.row a (q-d+u) (q == 3)) <<< (x*T.n)) 12

def shift (T : Contact.Table) (q s : ℕ) (m : Mark) : ℕ :=
  (s >>> (2*T.n)) &&& (force (mask T q m.w) m.a &&& force (mask T q m.w) m.b)

def seed (T : Contact.Table) : ℕ := (1 <<< (14*T.n)) - 1

def stripe (T : Contact.Table) (a b c d : Mark) : Bool :=
  a.w == 0 && b.w == 0 && c.w == 0 && d.w == 0 &&
    (T.read a.a).root == (T.read d.a).root && (T.read b.a).root == (T.read c.a).root

def outcome (T : Contact.Table) (l : List Mark) : Bool :=
  let v := l.reverse
  let m := fun i => v.getD i ⟨0,0,0⟩
  (List.range (v.length-3)).any fun i => stripe T (m i) (m (i+1)) (m (i+2)) (m (i+3))

def search (T : Contact.Table) (q : ℕ) : ℕ → List Mark → ℕ → Bool
  | 0, l, _ => outcome T l
  | k+1, l, s => (choices T s).all fun m => search T q k (m::l) (shift T q s m)

def test (T : Contact.Table) (k q : ℕ) : Bool := search T q k [] (seed T)

def pass (T : Contact.Table) : Bool :=
  noSingle T && (test T 3 3 && (test T 4 5 && (test T 6 7 && test T 7 0)))

end Chroma.Survey.Seven
end

/- SevenScan -/
section
namespace Chroma.Survey.Seven

open Contact

variable {T : Contact.Table} {K : Name → Prop} {P : Accept} {k q : ℕ}
  {e : ℕ → ℕ} {f : Columns} {a b c : Name} {m : ℕ → Mark}

private theorem seed_live (h : Scan K P k q e f) (hw : Written T k e f m) (hk : k ≤ 7) :
    Live T k m 0 (seed T) := by
  intro j _ hj
  have he := h.width j hj
  have hm := (hw.shows j hj).1
  have hb := Nat.mul_le_mul_right T.n (show 2*(j-0)+(m j).w+1 ≤ 14 by omega)
  rw [Nat.succ_mul] at hb
  have ha := hw.first j hj
  have hz := hw.last j hj
  simp only [seed,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  constructor <;> omega

private theorem mask_hit (hc : Covers T K P) (h : Scan K P k q e f) (hk : k ≤ 7) (hq : q ≤ 7)
    {i j u v x y : ℕ} (hi : i < k) (hj : j < k) (hij : i < j)
    (hu : u ≤ e i) (hv : v ≤ e j) (hx : x < T.n) (hy : y < T.n)
    (ha : T.read x = f i u) (hb : T.read y = f j v) :
    (mask T q (e i) x).testBit ((2*(j-(i+1))+e j)*T.n+y) = true := by
  have he := h.width i hi
  have hf := h.width j hj
  have pair := h.path i hi j hj hij u hu v hv
  rw [← ha,← hb] at pair
  let l := 2*(j-(i+1))+e j
  have hl : l < 12 := by unfold l; omega
  have hm : l/2+1 = j-i := by unfold l; omega
  have hn : l % 2 = e j := by unfold l; omega
  apply joinBits_bit hl
  dsimp only
  rw [hm,hn,Nat.testBit_shiftLeft,Bool.and_eq_true]
  refine ⟨decide_eq_true (Nat.le_add_right _ _),?_⟩
  rw [Nat.add_sub_cancel_left,← Nat.add_assoc]
  have hv' := hc.step _ hx _ hy _ (show j-i+e i+e j ≤ 8 by omega) _ pair.1
  split
  · exact hv'
  · next hnq =>
    rw [Nat.testBit_and,Bool.and_eq_true,show q-(j-i) = q+i-j by omega,← Nat.add_assoc]
    exact ⟨hv',hc.step _ hx _ hy _ (by omega) _ (pair.2 hnq)⟩

private theorem shift_live (hc : Covers T K P) (h : Scan K P k q e f) (hw : Written T k e f m)
    (hk : k ≤ 7) (hq : q ≤ 7) {i s : ℕ} (hi : i < k) (hs : Live T k m i s) :
    Live T k m (i+1) (shift T q s (m i)) := by
  intro j hij hj
  obtain ⟨ei,ai,bi⟩ := hw.shows i hi
  obtain ⟨ej,aj,bj⟩ := hw.shows j hj
  have old (x : ℕ) : 2*T.n + ((2*(j-(i+1))+(m j).w)*T.n+x) =
      (2*(j-i)+(m j).w)*T.n+x := by
    rw [← Nat.add_assoc,← Nat.add_mul,show 2 + (2*(j-(i+1))+(m j).w) = 2*(j-i)+(m j).w by omega]
  obtain ⟨hs1,hs2⟩ := hs j (by omega) hj
  have keep (x t : ℕ) (ht : t ≤ e j) (hx : x < T.n) (hr : T.read x = f j t)
      (hl : s.testBit ((2*(j-i)+(m j).w)*T.n+x) = true) :
      (shift T q s (m i)).testBit ((2*(j-(i+1))+(m j).w)*T.n+x) = true := by
    rw [shift,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,old]
    refine ⟨hl,?_⟩
    rw [force_eq,force_eq,ei,ej,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨mask_hit hc h hk hq hi hj hij (Nat.zero_le _) ht (hw.first i hi) hx ai hr,
      mask_hit hc h hk hq hi hj hij le_rfl ht (hw.last i hi) hx bi hr⟩
  exact ⟨keep _ _ (Nat.zero_le _) (hw.first j hj) aj hs1,keep _ _ le_rfl (hw.last j hj) bj hs2⟩

private theorem finish (hw : Written T k e f m)
    (ht : outcome T ((List.range k).map m).reverse = true) : Fleck k e f := by
  simp only [outcome,List.reverse_reverse,List.length_map,List.length_range,
    List.any_eq_true,List.mem_range] at ht
  obtain ⟨i,hi,hs⟩ := ht
  have point (x : ℕ) (hx : x < k) :
      ((List.range k).map m).getD x ⟨0,0,0⟩ = m x := by
    rw [List.getD_eq_getElem _ _ (by simpa),List.getElem_map,List.getElem_range]
  rw [point i (by omega),point (i+1) (by omega),point (i+2) (by omega),
      point (i+3) (by omega)] at hs
  simp only [stripe,Bool.and_eq_true,beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,had⟩,hbc⟩ := hs
  refine ⟨i,by omega,?_,?_⟩
  · intro j hji hj
    rw [← (hw.shows j (by omega)).1]
    rcases show j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 by omega with rfl|rfl|rfl|rfl <;>
      assumption
  · rw [← (hw.shows i (by omega)).2.1,← (hw.shows (i+1) (by omega)).2.1,
        ← (hw.shows (i+2) (by omega)).2.1,← (hw.shows (i+3) (by omega)).2.1]
    exact ⟨had,hbc⟩

private theorem run (hc : Covers T K P) (h : Scan K P k q e f) (hw : Written T k e f m)
    (hk : k ≤ 7) (hq : q ≤ 7) {i n s : ℕ} (hi : i+n = k) (hs : Live T k m i s)
    (ht : search T q n ((List.range i).map m).reverse s = true) :
    Fleck k e f := by
  induction n generalizing i s with
  | zero =>
    rw [Nat.add_zero] at hi
    subst i
    rw [search] at ht
    exact finish hw ht
  | succ n ih =>
    have hi' : i < k := by omega
    apply ih (i := i+1) (by omega) (shift_live hc h hw hk hq hi' hs)
    rw [search] at ht
    rw [List.range_succ,List.map_append,List.map_singleton,List.reverse_append,
      List.reverse_singleton,List.singleton_append]
    exact List.all_eq_true.mp ht _ (next_mark hc.sixth h hw hi' hs)

theorem checked (hc : Covers T K P) (hk : k ≤ 7) (hq : q ≤ 7)
    (ht : test T k q = true) (h : Scan K P k q e f) : Fleck k e f := by
  obtain ⟨m,hw⟩ := write_marks hc.sixth h
  exact run hc h hw hk hq (Nat.zero_add k) (seed_live h hw hk) ht

private theorem parts (ht : pass T = true) :
    noSingle T = true ∧ test T 3 3 = true ∧ test T 4 5 = true ∧
      test T 6 7 = true ∧ test T 7 0 = true := by
  simpa only [pass,Bool.and_eq_true] using ht

theorem single (hc : Covers T K P) (ht : pass T = true) : ¬ Single K P a b c :=
  Contact.single hc.sixth (parts ht).1

theorem triple (hc : Covers T K P) (ht : pass T = true) : ¬ Scan K P 3 3 e f := by
  intro h
  obtain ⟨i,hi,_⟩ := checked hc (by decide) (by decide) (parts ht).2.1 h
  omega

theorem four (hc : Covers T K P) (ht : pass T = true)
    (h : Scan K P 4 5 e f) : Fleck 4 e f :=
  checked hc (by decide) (by decide) (parts ht).2.2.1 h

theorem six (hc : Covers T K P) (ht : pass T = true)
    (h : Scan K P 6 7 e f) : Fleck 6 e f :=
  checked hc (by decide) (by decide) (parts ht).2.2.2.1 h

theorem seven (hc : Covers T K P) (ht : pass T = true)
    (h : Scan K P 7 0 e f) : Fleck 7 e f :=
  checked hc (by decide) (by decide) (parts ht).2.2.2.2 h

end Chroma.Survey.Seven
end

/- FarRules -/
section
namespace Chroma.Survey.Far

/-- Short and Ten refer to a fixed route between the indicated tips,
closed by the two marks and an internal path of length r. Block refers to
a ten-cycle with a further tip at distance h from the fixed route and
a given distance d on the other side, with h + 1 + d < m. -/
structure Rules where
  m : ℕ
  Short : Name → Name → ℕ → Prop
  Ten : Name → Name → ℕ → Prop
  Block : Name → Name → ℕ → Name → ℕ → Prop

/-- Distance from the inner end of a further mark in column l to the
straight part of a route from column i to column j, where i < j. -/
def offset (e : ℕ → ℕ) (i j l : ℕ) : ℕ :=
  if l = i ∨ l = j then 0 else (i-l) + (l-j) + e l

def Twin (e : ℕ → ℕ) (f : Columns) (i j : ℕ) : Prop :=
  e i = 0 ∧ e j = 0 ∧ f i 0 = f j 0

def Match (f : Columns) (i j : ℕ) : Prop :=
  (f i 0 = f j 0 ∧ f i 1 = f j 1) ∨ (f i 0 = f j 1 ∧ f i 1 = f j 0)

/-- Extra restrictions on a scan in the presence of a lower bound m
for ear lengths on any ten-cycle. -/
structure Extra (R : Rules) (k q : ℕ) (e : ℕ → ℕ) (f : Columns) : Prop where
  forks : ∀ i < k, ∀ j < k, i < j → e i = 1 → e j = 1 → ¬ Match f i j
  arc : q ≠ 0 → ∀ i < k, ∀ j < k, i < j → ∀ u ≤ e i, ∀ v ≤ e j,
    (R.Ten (f i u) (f j v) (j-i + e i + e j) → R.m ≤ q+i-j) ∧
    (R.Ten (f i u) (f j v) (q+i-j + e i + e j) → R.m ≤ j-i)
  third : ∀ i < k, ∀ j < k, i < j → ∀ u ≤ e i, ∀ v ≤ e j,
    ∀ l < k, ∀ w ≤ e l, (l = i → w ≠ u) → (l = j → w ≠ v) →
      ¬ R.Block (f i u) (f j v) (j-i + e i + e j) (f l w) (offset e i j l)
  left : q = 0 → ∀ i < k, ∀ j < k, i+1 < j → Twin e f i (i+1) →
    ∀ v ≤ e j, ¬ R.Short (f (i+1) 0) (f j v) (j-(i+1) + e j)
  right : q = 0 → ∀ i < k, ∀ j, j+1 < k → i < j → Twin e f j (j+1) →
    ∀ u ≤ e i, ¬ R.Short (f i u) (f j 0) (j-i + e i)

end Chroma.Survey.Far
end

/- FarBook -/
section
namespace Chroma.Survey.Far

/-- In short and ten the arguments i and r select the row for tip j.
In block the arguments i, j, r and d select a row for the third tip z. -/
structure Book where
  T : Contact.Table
  m : ℕ
  short : ℕ → ℕ → ℕ
  ten : ℕ → ℕ → ℕ
  block : ℕ → ℕ → ℕ → ℕ → ℕ

structure Covers (B : Book) (K : Name → Prop) (P : Accept) (R : Rules) : Prop where
  pair : Seven.Covers B.T K P
  bound : B.m ≤ R.m
  short : ∀ i < B.T.n, ∀ j < B.T.n, ∀ r ≤ 8,
    (B.short i r).testBit j = true → R.Short (B.T.read i) (B.T.read j) r
  ten : ∀ i < B.T.n, ∀ j < B.T.n, ∀ r ≤ 8,
    (B.ten i r).testBit j = true → R.Ten (B.T.read i) (B.T.read j) r
  block : ∀ i < B.T.n, ∀ j < B.T.n, ∀ r ≤ 8, ∀ d ≤ 2, ∀ z < B.T.n,
    (B.block i j r d).testBit z = true →
      R.Block (B.T.read i) (B.T.read j) r (B.T.read z) d

end Chroma.Survey.Far
end

/- FarMasks -/
section
namespace Chroma.Survey.Far
open Contact

def clip (B : Book) (a r h : ℕ) : ℕ :=
  let s := B.T.row a r false
  if h < B.m then s &&& (s ^^^ B.ten a r) else s

def belt (B : Book) (q w a : ℕ) : ℕ :=
  if q = 0 then Seven.mask B.T 0 w a else
  joinBits (fun x =>
    let d := x/2+1
    let u := w + x % 2
    (clip B a (d+u) (q-d) &&& clip B a (q-d+u) d) <<< (x*B.T.n)) 12

def next (B : Book) (q s : ℕ) (x : Mark) : ℕ :=
  (s >>> (2*B.T.n)) &&& (force (belt B q x.w) x.a &&& force (belt B q x.w) x.b)

def equalFork (x y : Mark) : Bool :=
  x.w == 1 && y.w == 1 &&
    ((x.a == y.a && x.b == y.b) || (x.a == y.b && x.b == y.a))

def veto (B : Book) (r w v a b c d : ℕ) : Bool :=
  let row := B.block a b r 0
  (w == 1 && row.testBit c) || (v == 1 && row.testBit d)

def mates (B : Book) (x y : Mark) (d : ℕ) : Bool :=
  let r := d+x.w+y.w
  let f := veto B r x.w y.w
  (x.w + y.w != 0) && (f x.a y.a x.b y.b || f x.a y.b x.b y.a ||
    f x.b y.a x.a y.b || f x.b y.b x.a y.a)

def blocked (B : Book) (x y z : Mark) (t d : ℕ) : Bool :=
  if d < 3 ∧ d+1 < B.m then
    let r := t+x.w+y.w
    let u := B.block x.a y.a r d ||| B.block x.a y.b r d |||
      B.block x.b y.a r d ||| B.block x.b y.b r d
    u.testBit z.a || u.testBit z.b
  else false

def echoPair (x y : Mark) : Bool := x.w == 0 && y.w == 0 && x.a == y.a

def brief (B : Book) (x y : Mark) (d : ℕ) : Bool :=
  let r := d+x.w+y.w
  let u := B.short x.a r ||| B.short x.b r
  u.testBit y.a || u.testBit y.b

def bad (B : Book) (x y z : Mark) (s t : ℕ) : Bool :=
  blocked B x z y (s+t) y.w ||
  blocked B x y z s (t+z.w) ||
  blocked B y z x t (s+x.w) ||
  (s == 1 && echoPair x y && brief B y z t) ||
  (t == 1 && echoPair y z && brief B x y s)

def triples (B : Book) (y z : Mark) (t : ℕ) : ℕ → List Mark → Bool
  | _, [] => false
  | s, x::l => bad B x y z s t || triples B y z t (s+1) l

def reject (B : Book) (q : ℕ) (z : Mark) : ℕ → List Mark → Bool
  | _, [] => false
  | t, y::l => equalFork y z || mates B y z t ||
    (q == 0 && triples B y z t 1 l) || reject B q z (t+1) l

def scan (B : Book) (q : ℕ) : ℕ → List Mark → ℕ → Bool
  | 0, _, _ => false
  | k+1, l, s => (choices B.T s).all fun z =>
      reject B q z 1 l || scan B q k (z::l) (next B q s z)

def test (B : Book) (k q : ℕ) : Bool := scan B q k [] (Seven.seed B.T)

def pass (B : Book) : Bool :=
  noSingle B.T && (Seven.test B.T 3 3 &&
    (test B 4 5 && (test B 6 7 && test B 7 0)))

end Chroma.Survey.Far
end

/- WayBase -/
section
namespace Chroma.TriWord
open Finset Survey
variable {V : Type}

def way (s : Script) (f : ℕ × ℕ → V) (k j : ℕ) (q : Bool) (t : ℕ) : V :=
  f (k, (((partAt s k).steps j q)[t]?).getD 0)

/-- A return to the circuit, starting at the port. Its size counts vertices. -/
structure WaySpec (G : Frame V) (n : ℕ) (v : ℕ → V) (S : Finset V)
    (a : Name) (q : Bool) (x : V) (w : ℕ → V) : Prop where
  pos : 0 < a.size q
  site : a.site q < n
  mem : ∀ i < a.size q, w i ∈ S
  first : w 0 = x
  last : w (a.size q - 1) = v (a.site q)
  inj : ∀ i < a.size q, ∀ j < a.size q, w i = w j → i = j
  edge : ∀ i, i+1 < a.size q → w (i+1) ∈ G.nb (w i)
  away : ∀ i, i+1 < a.size q → ∀ j < n, w i ≠ v j

end Chroma.TriWord
end

/- OutlineEar -/
section
namespace Chroma.TriWord
open Finset Survey
variable {V : Type} [DecidableEq V] {G : Frame V} {n r : ℕ}
  {v l g : ℕ → V} {S B : Finset V} {a b : Name} {q tri : Bool} {x y u d : V}

/-- Reverse the first return, pass through the prescribed path on the other
shore, then take the second return. The two crossing edges are counted even
if the path on the other shore is a single vertex. -/
theorem WaySpec.ear (L : WaySpec G n v S a q x l) (R : WaySpec G n v S b false y g)
    (hne : a.site q ≠ b.root)
    (sep : ∀ i < a.size q, ∀ j < b.height, l i ≠ g j)
    (circ : ∀ i < n, v i ∈ S) (hb : B ⊆ G.verts \ S)
    (hx : x ∈ G.nb u) (hy : y ∈ G.nb d) (h : G.Guided B u d r tri) :
    let t := a.size q + b.height + r
    ∃ w, G.Ear n v (a.site q) b.root t w ∧
      (∀ i < a.size q, ∃ k ≤ t, w k = l i) ∧
      (∀ i < b.height, ∃ k ≤ t, w k = g i) ∧
      (tri = true → ∃ k ≤ t, G.InTriangle B (w k)) := by
  intro t
  obtain ⟨p,p0,pr,pm,pi',pe,pt⟩ := h
  let A := a.size q
  let D := b.height
  have ha : 0 < A := L.pos
  have hd : 0 < D := R.pos
  have hs : b.size false = D := rfl
  have outside (i : ℕ) (hi : i ≤ r) : p i ∉ S := (mem_sdiff.mp (hb (pm i hi))).2
  let w (k : ℕ) := if k < A then l (A-1-k) else if k ≤ A+r then p (k-A) else g (k-(A+r+1))
  have left (k : ℕ) (hk : k < A) : w k = l (A-1-k) := ite_eq_left hk
  have mid (k : ℕ) (hk : A ≤ k) (hk' : k ≤ A+r) : w k = p (k-A) := by
    dsimp only [w]
    rw [ite_eq_right (not_lt.mpr hk),ite_eq_left hk']
  have right (k : ℕ) (hk : A+r < k) : w k = g (k-(A+r+1)) := by
    dsimp only [w]
    rw [ite_eq_right (show ¬ k < A by omega),ite_eq_right (not_le.mpr hk)]
  refine ⟨w,⟨L.site,R.site,hne,by omega,left 0 ha |>.trans L.last,?_,?_,?_,?_,by omega⟩,?_,?_,?_⟩
  · rw [right t (by omega),show t-(A+r+1) = D-1 by omega]
    exact R.last
  · intro i hi j hj e
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    by_cases il : i < A
    · rw [left _ il] at e
      by_cases jl : j < A
      · rw [left _ jl] at e
        have := L.inj _ (by omega) _ (by omega) e
        omega
      by_cases jm : j ≤ A+r
      · rw [mid _ (by omega) jm] at e
        exact (outside (j-A) (by omega) (e ▸ L.mem _ (by omega))).elim
      rw [right _ (by omega)] at e
      exact (sep _ (by omega) _ (by omega) e).elim
    by_cases im : i ≤ A+r
    · rw [mid _ (by omega) im] at e
      by_cases jl : j < A
      · rw [left _ jl] at e
        exact (outside (i-A) (by omega) (e.symm ▸ L.mem _ (by omega))).elim
      by_cases jm : j ≤ A+r
      · rw [mid _ (by omega) jm] at e
        have := pi' _ (by omega) _ (by omega) e
        omega
      rw [right _ (by omega)] at e
      exact (outside (i-A) (by omega) (e.symm ▸ R.mem _ (by omega))).elim
    rw [right _ (by omega)] at e
    by_cases jl : j < A
    · rw [left _ jl] at e
      exact (sep _ (by omega) _ (by omega) e.symm).elim
    by_cases jm : j ≤ A+r
    · rw [mid _ (by omega) jm] at e
      exact (outside (j-A) (by omega) (e ▸ R.mem _ (by omega))).elim
    rw [right _ (by omega)] at e
    have := R.inj _ (by omega) _ (by omega) e
    omega
  · intro k hk
    rcases lt_trichotomy (k+1) A with h|h|h
    · rw [left _ h,left _ (by omega),show A-1-k = A-1-(k+1)+1 by omega]
      exact G.symm (L.edge _ (by omega))
    · rw [left k (by omega),mid _ h.ge (by omega),
        show A-1-k = 0 by omega,show k+1-A = 0 by omega,L.first,p0]
      exact G.symm hx
    rcases lt_trichotomy k (A+r) with e|e|e
    · rw [mid _ (by omega) e,mid _ (by omega) e.le,show k+1-A = k-A+1 by omega]
      exact pe _ (by omega)
    · rw [e,right (A+r+1) (by omega),mid _ (by omega) le_rfl,Nat.sub_self,
        Nat.add_sub_cancel_left,R.first,pr]
      exact hy
    rw [right (k+1) (by omega),right _ e,show k+1-(A+r+1) = k-(A+r+1)+1 by omega]
    exact R.edge _ (by omega)
  · intro k hk hk' i hi
    by_cases h : k < A
    · rw [left _ h]
      exact L.away _ (by omega) _ hi
    by_cases e : k ≤ A+r
    · rw [mid _ (by omega) e]
      exact fun eq => outside (k-A) (by omega) (eq.symm ▸ circ i hi)
    rw [right _ (by omega)]
    exact R.away _ (by omega) _ hi
  · intro i hi
    exact ⟨A-1-i,by omega,by rw [left _ (by omega),show A-1-(A-1-i) = i by omega]⟩
  · intro i hi
    exact ⟨A+r+1+i,by omega,by rw [right _ (by omega),Nat.add_sub_cancel_left]⟩
  intro ht
  obtain ⟨i,hi,it⟩ := pt ht
  exact ⟨A+i,by omega,by rw [mid _ (by omega) (by omega),Nat.add_sub_cancel_left]; exact it⟩

end Chroma.TriWord
end

/- WayCode -/
section
namespace Chroma.TriWord
open Finset Survey

namespace Part

def routeName (p : Part) (j : ℕ) : Name :=
  ⟨(p.routes j).getLastD 0,p.kind j⟩

def wayIndex (p : Part) (j : ℕ) (q : Bool) (i : ℕ) : ℕ :=
  ((p.steps j q)[i]?).getD 0

private theorem route_meta (p : Part) : ∀ j < p.rows.length, 0 < p.room j →
    let a := p.routeName j
    a.kind.shift ≤ a.root ∧ a.kind ∈ namesAt (p.letters.getD a.root .i) := by
  cases p <;> decide +kernel

private def WayData (p : Part) (j : ℕ) (q : Bool) : Prop :=
    let a := p.routeName j
    let w := p.wayIndex j q
    0 < a.size q ∧ a.site q < p.width ∧ (p.steps j q).length = a.size q ∧
    w 0 = j ∧ w (a.size q - 1) = a.site q ∧
    (∀ i < a.size q, w i < p.rows.length) ∧
    (∀ i < a.size q, ∀ t < a.size q, w i = w t → i = t) ∧
    (∀ i < a.size q, i+1 < a.size q → p.width ≤ w i ∧ w (i+1) ∈ p.inner (w i)) ∧
    (a.size q = 1 → a.site q + 2 ≤ p.width ∧ (a.site q = 0 ∨ a.site q = 3))

private instance (p : Part) (j : ℕ) (q : Bool) : Decidable (WayData p j q) := by
  unfold WayData
  dsimp only
  infer_instance

private theorem way_data (p : Part) (q : Bool) :
    ∀ j < p.rows.length, 0 < p.room j → p.WayData j q := by
  cases p <;> cases q <;> decide +kernel

private def RoutePair (p : Part) (j m : ℕ) : Prop :=
    let a := p.routeName j
    let b := p.routeName m
    (a.root = b.root → a.kind = b.kind → a.kind ≠ .stem → j = m) ∧
    (a.root ≠ b.root → ∀ q : Bool, a.site q ≠ b.root →
      ∀ i < a.size q, ∀ t < b.height, p.wayIndex j q i ≠ p.wayIndex m false t)

private instance (p : Part) (j m : ℕ) : Decidable (RoutePair p j m) := by
  unfold RoutePair
  dsimp only
  infer_instance

private theorem route_pair (p : Part) :
    ∀ j < p.rows.length, 0 < p.room j → ∀ m < p.rows.length, 0 < p.room m → p.RoutePair j m := by
  cases p <;> decide +kernel

end Part

variable {s : Script} {k j l m : ℕ}

namespace Port

private theorem translate (a : Name) (b : ℕ) (q : Bool) (h : a.kind.shift ≤ a.root) :
    (Name.mk (b+a.root) a.kind).site q = b + a.site q := by
  rcases a with ⟨r,c⟩
  cases c <;> cases q <;> simp [Name.site,Role.redirect,Role.shift] at * <;> omega

theorem way_site (p : Port s k j) (q : Bool) :
    (tag s k j).site q = offset s k + ((partAt s k).routeName j).site q :=
  translate ((partAt s k).routeName j) _ q ((partAt s k).route_meta _ p.bound p.hole).1

theorem way_length (p : Port s k j) (q : Bool) :
    ((partAt s k).steps j q).length = (tag s k j).size q :=
  ((partAt s k).way_data q _ p.bound p.hole).2.2.1

theorem way_bound (p : Port s k j) {q : Bool} {i : ℕ} (hi : i < (tag s k j).size q) :
    (partAt s k).wayIndex j q i < (partAt s k).rows.length :=
  ((partAt s k).way_data q _ p.bound p.hole).2.2.2.2.2.1 _ hi

theorem way_zone (p : Port s k j) (q : Bool) : Zone s k ((tag s k j).site q) := by
  rw [p.way_site q]
  exact Zone.mkPos ((partAt s k).way_data q _ p.bound p.hole).2.1

theorem root_zone (p : Port s k j) : Zone s k (tag s k j).root :=
  p.way_zone false

theorem fixed (p : Port s k j) : Fixed s (tag s k j) := by
  refine ⟨?_,?_⟩
  · rw [← Zone.total]
    exact p.root_zone.before p.blk p.blk
  have h : ((partAt s k).routeName j).root < (partAt s k).width :=
    ((partAt s k).way_data false _ p.bound p.hole).2.1
  change _ ∈ namesAt (role s (offset s k + ((partAt s k).routeName j).root))
  rw [Zone.letter p.blk h]
  exact ((partAt s k).route_meta _ p.bound p.hole).2

theorem same_block (p : Port s k j) (p' : Port s l m)
    (eq : (tag s k j).root = (tag s l m).root) : k = l := by
  have h := p.root_zone
  rw [eq] at h
  exact h.unique p'.root_zone p.blk p'.blk

theorem same_point (p : Port s k j) (p' : Port s l m)
    (eq : tag s k j = tag s l m) (hne : (tag s k j).kind ≠ .stem) : (k,j) = (l,m) := by
  have hr := congrArg Name.root eq
  obtain rfl := p.same_block p' hr
  have he := ((partAt s k).route_pair _ p.bound p.hole _ p'.bound p'.hole).1
  have hc := congrArg Name.kind eq
  exact congrArg (Prod.mk k) (he (Nat.add_left_cancel hr) hc hne)

private theorem unit_space (p : Port s k j) {q : Bool} (h : (tag s k j).size q = 1) :
    (tag s k j).site q + 2 ≤ offset s (k+1) ∧
      ((tag s k j).site q = offset s k ∨ (tag s k j).site q = offset s k + 3) := by
  obtain ⟨_,_,_,_,_,_,_,_,last⟩ := (partAt s k).way_data q _ p.bound p.hole
  have hs := last h
  rw [p.way_site,Zone.step p.blk]
  omega

end Port

private theorem unit_gap (p : Port s k j) (p' : Port s l m) {q : Bool}
    (ha : (tag s k j).size q = 1) (hb : (tag s l m).height = 1)
    (hd : (tag s k j).site q ≠ (tag s l m).root) :
    2 ≤ arcGap (script s).length ((tag s k j).site q) ((tag s l m).root) := by
  have ua := p.unit_space ha
  have ub := p'.unit_space (q := false) hb
  change (tag s l m).root + 2 ≤ offset s (l+1) ∧
    ((tag s l m).root = offset s l ∨ (tag s l m).root = offset s l + 3) at ub
  have hka := Zone.mono s (show k+1 ≤ s.length from p.blk)
  have hlb := Zone.mono s (show l+1 ≤ s.length from p'.blk)
  rw [← Zone.total]
  unfold arcGap Nat.dist
  rcases lt_trichotomy k l with h|rfl|h
  · have := Zone.mono s (show k+1 ≤ l from h)
    omega
  · omega
  · have := Zone.mono s (show l+1 ≤ k from h)
    omega

variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V}
  {S : Finset V} {f : ℕ × ℕ → V}

namespace Placed
variable (z : Placed G n v s S f)
include z

theorem way_spec (p : Port s k j) (q : Bool) :
    WaySpec G n v S (tag s k j) q (f (k,j)) (way s f k j q) := by
  have h := z.block _ p.blk
  obtain ⟨pos,site,_,first,last,mem,inj,inner,_⟩ := (partAt s k).way_data q _ p.bound p.hole
  refine ⟨pos,z.plan.index_lt p.blk (p.way_zone q),fun _ hi => z.cell p.blk (mem _ hi),
    congrArg (fun t => f (k,t)) first,?_,?_,?_,?_⟩
  · change f (k,(partAt s k).wayIndex j q (((partAt s k).routeName j).size q - 1)) = v _
    rw [last,p.way_site]
    exact h.base _ site
  · intro i hi t ht he
    exact inj _ hi _ ht (h.inj _ (mem _ hi) _ (mem _ ht) he)
  · intro i hi
    have hm := lt_trans (Nat.lt_succ_self i) hi
    exact (h.row _ (mem _ hm) _ (mem _ hi)).mpr (inner _ hm hi).2
  · intro i hi
    have hm := lt_trans (Nat.lt_succ_self i) hi
    exact h.away _ (mem _ hm) (inner _ hm hi).1

theorem way_disjoint (p : Port s k j) (p' : Port s l m) {q : Bool}
    (hr : (tag s k j).root ≠ (tag s l m).root)
    (hd : (tag s k j).site q ≠ (tag s l m).root) :
    ∀ i < (tag s k j).size q, ∀ t < (tag s l m).height,
      way s f k j q i ≠ way s f l m false t := by
  intro i hi t ht he
  have e := z.inj (Area.coordinates.mpr ⟨p.blk,p.way_bound hi⟩)
    (Area.coordinates.mpr ⟨p'.blk,p'.way_bound (q := false) ht⟩) he
  have ekl : k = l := congrArg Prod.fst e
  subst l
  have h := ((partAt s k).route_pair _ p.bound p.hole _ p'.bound p'.hole).2
  rw [p.way_site] at hd
  exact h (fun eq => hr (congrArg (offset s k + ·) eq)) q
    (fun eq => hd (congrArg (offset s k + ·) eq)) i hi t ht (congrArg Prod.snd e)

theorem way_gap (p : Port s k j) (p' : Port s l m) {q : Bool}
    (hd : (tag s k j).site q ≠ (tag s l m).root) (r : ℕ) :
    4 ≤ (tag s k j).size q + (tag s l m).height + r +
      arcGap n ((tag s k j).site q) ((tag s l m).root) := by
  have ha := (z.way_spec p q).pos
  have hb : 0 < (tag s l m).height := (z.way_spec p' false).pos
  have hg : 0 < arcGap n ((tag s k j).site q) ((tag s l m).root) := by
    have := z.plan.index_lt p.blk (p.way_zone q)
    have := z.plan.index_lt p'.blk p'.root_zone
    unfold arcGap Nat.dist
    omega
  by_cases h : (tag s k j).size q = 1 ∧ (tag s l m).height = 1
  · have ht := unit_gap p p' h.1 h.2 hd
    rw [z.plan.total] at ht
    omega
  omega

end Placed
end Chroma.TriWord
end

/- OutlineJoin -/
section
namespace Chroma.TriWord
open Finset Survey
variable {V : Type} [DecidableEq V] {G : Frame V} {n i : ℕ}
  {v : ℕ → V} {s : Script} {S : Finset V} {f : ℕ × ℕ → V}

/-- The main circuit is covered by the initial rows of the pieces. -/
theorem Placed.circle_mem (z : Placed G n v s S f) (hi : i < n) : v i ∈ S := by
  obtain ⟨k,hk,hz⟩ := Zone.cover (s := s) (i := i) (by rwa [z.plan.total])
  unfold Zone at hz
  have hj : i - offset s k < (partAt s k).width := by omega
  have he := (z.block k hk).base _ hj
  rw [Nat.add_sub_of_le hz.1] at he
  rw [← he]
  exact z.toArea.cell hk (lt_of_lt_of_le hj (Part.ends_spec _).2.1)

end Chroma.TriWord
end

/- OutlineGuests -/
section
namespace Chroma.TriWord
open Finset Survey

variable {V : Type} [DecidableEq V] {G : Frame V} {n k j l m t : ℕ}
  {v w : ℕ → V} {s : Script} {S B : Finset V} {f : ℕ × ℕ → V}

private theorem guest_table (a : Part) (q : Bool) : ∀ j < a.rows.length,
    ((a.kind j).known ≠ 0 → (a.kind j).known = 1 ∧ a = .outer ∧
      (a.routes j).getLastD 0 = 1 ∧ 2 ∈ a.steps j q) ∧
    (Notify (a.kind j) = true → (a = .outer ∨ a = .tip) ∧ 2 ∈ a.steps j q) := by
  intro j hj
  cases a <;> simp only [Part.rows, List.length_cons, List.length_nil] at hj <;>
    interval_cases j <;> cases q <;> decide

private theorem Port.guest (p : Port s k j) (q : Bool) (e : (tag s k j).kind.known ≠ 0) :
    (tag s k j).kind.known = 1 ∧ partAt s k = .outer ∧
      (tag s k j).root = offset s k + 1 ∧ 2 ∈ (partAt s k).steps j q := by
  obtain ⟨h,ho,hr,hs⟩ := (guest_table _ q j p.bound).1 e
  exact ⟨h,ho,congrArg (offset s k + ·) hr,hs⟩

private theorem guest_triangle {x : V} (h : G.InTriangle B x) : G.HasTri x := by
  obtain ⟨_,y,hy,z,hz,h⟩ := h
  exact ⟨y,(mem_inter.mp hy).1,z,(mem_inter.mp hz).1,h⟩

private theorem Placed.outer_guest (z : Placed G n v s S f) (hk : k < s.length)
    (ho : partAt s k = .outer) :
    G.InTriangle (G.verts \ (range n).image v) (f (k,2)) := by
  have b := z.block k hk
  have h (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 4) :
      f (k,i) ∈ G.verts \ (range n).image v := by
    have hr : i < (partAt s k).rows.length := by rw [ho]; exact lt_of_le_of_lt hi' (by decide)
    refine mem_sdiff.mpr ⟨b.mem _ hr,?_⟩
    intro hu
    obtain ⟨a,ha,he⟩ := mem_image.mp hu
    exact b.away i hr (by rw [ho]; exact hi) a (mem_range.mp ha) he.symm
  have ha : 2 < (partAt s k).rows.length := by rw [ho]; decide
  have hb : 3 < (partAt s k).rows.length := by rw [ho]; decide
  have hc : 4 < (partAt s k).rows.length := by rw [ho]; decide
  refine ⟨h 2 le_rfl (by decide),_,mem_inter.mpr ⟨(b.row 2 ha 3 hb).mpr ?_,
    h 3 (by decide) (by decide)⟩,_,mem_inter.mpr ⟨(b.row 2 ha 4 hc).mpr ?_,
    h 4 (by decide) le_rfl⟩,(b.row 3 hb 4 hc).mpr ?_⟩ <;> rw [ho] <;> decide

private theorem Placed.flame_visit (z : Placed G n v s S f) (p : Port s k j) (q : Bool)
    (seen : ∀ a ∈ (partAt s k).steps j q, ∃ i ≤ t, w i = f (k,a))
    (h : (tag s k j).flame) : ∃ i ≤ t, G.HasTri (w i) := by
  obtain ⟨ha,hs⟩ := (guest_table _ q j p.bound).2 h
  obtain ⟨i,hi,he⟩ := seen 2 hs
  refine ⟨i,hi,he.symm ▸ ?_⟩
  rcases ha with ho|ho
  · exact guest_triangle (z.outer_guest p.blk ho)
  have b := z.block k p.blk
  have h0 := Part.head_lt (partAt s k)
  have h1 : 1 < (partAt s k).rows.length := by rw [ho]; decide
  have h2 : 2 < (partAt s k).rows.length := by rw [ho]; decide
  refine ⟨_,(b.row 2 h2 0 h0).mpr ?_,_,(b.row 2 h2 1 h1).mpr ?_,
    (b.row 0 h0 1 h1).mpr ?_⟩ <;> rw [ho] <;> decide

/-- Row two of an outer piece has no exits. A representative from a
different piece or from the remainder cannot be adjacent to this row. -/
private theorem Placed.guest_neighbors (z : Placed G n v s S f) (H : G.LongStage)
    (hk : k < s.length) (ho : partAt s k = .outer) {y : V} (hy : y ∈ G.nb (f (k,2))) :
    ∃ i < (partAt s k).rows.length, y = f (k,i) := by
  have hr : 2 < (partAt s k).rows.length := by rw [ho]; decide
  have hs : y ∈ S := by
    by_contra hn
    have hx := mem_sdiff.mpr ⟨hy,hn⟩
    rw [z.toArea.no_exit H.cubic hk hr (by rw [ho]; decide)] at hx
    exact notMem_empty _ hx
  have hx := mem_inter.mpr ⟨hy,hs⟩
  rw [z.adj k hk 2 hr,inside,ite_eq_right (by decide),ite_eq_right (by rw [ho]; decide),
    union_empty,union_empty] at hx
  obtain ⟨i,hi,he⟩ := mem_image.mp hx
  exact ⟨i,Part.inner_lt hr hi,he.symm⟩

private def Gathering (G : Frame V) (n : ℕ) (v : ℕ → V) (t : ℕ) (w : ℕ → V)
    (m : ℕ) (P : V → Prop) : Prop :=
  ∃ U : Finset V, U.card = m ∧
    (∀ x ∈ U, G.InTriangle (G.verts \ (range n).image v) x ∧ ∃ i ≤ t, w i = x) ∧
    (∀ x ∈ U, ∀ y ∈ U, y ∉ G.nb x) ∧ ∀ x ∈ U, P x

private theorem Placed.gather_middle (z : Placed G n v s S f) (hb : B ⊆ G.verts \ S)
    {tri : Bool} (hm : tri = true → ∃ i ≤ t, G.InTriangle B (w i)) :
    Gathering G n v t w tri.toNat (fun y => y ∈ B) := by
  cases tri with
  | false => exact ⟨∅,rfl,by simp,by simp,by simp⟩
  | true =>
    have hs : B ⊆ G.verts \ (range n).image v := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hb hx)
      refine mem_sdiff.mpr ⟨h₁,?_⟩
      intro hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact h₂ (z.circle_mem (mem_range.mp hi))
    obtain ⟨i,hi,hx,y,hy,u,hu,h⟩ := hm rfl
    have he : G.InTriangle (G.verts \ (range n).image v) (w i) :=
      ⟨hs hx,y,inter_subset_inter_left hs hy,u,inter_subset_inter_left hs hu,h⟩
    exact ⟨{w i},card_singleton _,by simpa using And.intro he (show ∃ a ≤ t, w a = w i from
      ⟨i,hi,rfl⟩),by simp [G.loop],by simpa using hx⟩

private theorem Placed.gather_end (z : Placed G n v s S f) (H : G.LongStage)
    (p : Port s k j) (q : Bool)
    (seen : ∀ a ∈ (partAt s k).steps j q, ∃ i ≤ t, w i = f (k,a))
    {r : ℕ} {P : V → Prop} (g : Gathering G n v t w r P)
    (apart : (tag s k j).kind.known ≠ 0 → ∀ y, P y →
      ∀ i < (partAt s k).rows.length, y ≠ f (k,i)) :
    Gathering G n v t w (r + (tag s k j).kind.known)
      (fun y => P y ∨ (tag s k j).kind.known ≠ 0 ∧ y = f (k,2)) := by
  obtain ⟨U,hc,hu,hi,hp⟩ := g
  by_cases e : (tag s k j).kind.known = 0
  · exact ⟨U,by rw [e,Nat.add_zero,hc],hu,hi,fun x hx => .inl (hp x hx)⟩
  obtain ⟨one,ho,_,hs⟩ := p.guest q e
  have hout : f (k,2) ∉ U := fun hx =>
    apart e _ (hp _ hx) 2 (by rw [ho]; decide) rfl
  have hfar (y : V) (hy : y ∈ U) : y ∉ G.nb (f (k,2)) := by
    intro he
    obtain ⟨i,hr,he⟩ := z.guest_neighbors H p.blk ho he
    exact apart e y (hp y hy) i hr he
  refine ⟨insert (f (k,2)) U,by rw [card_insert_of_notMem hout,hc,one],?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact ⟨z.outer_guest p.blk ho,seen 2 hs⟩
    exact hu x h
  · intro x hx y hy
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · exact G.loop _
    · exact hfar y hy
    · exact fun h => hfar x hx (G.symm h)
    exact hi x hx y hy
  intro x hx
  exact (mem_insert.mp hx).elim (fun h => .inr ⟨e,h⟩) (fun h => .inl (hp x h))

theorem Placed.outline_guests (z : Placed G n v s S f) (H : G.LongStage)
    (hb : B ⊆ G.verts \ S) (p : Port s k j) (p' : Port s l m) (q : Bool)
    (hne : (tag s k j).root ≠ (tag s l m).root) (w : ℕ → V) (t : ℕ) {tri : Bool}
    (hLeft : ∀ a ∈ (partAt s k).steps j q, ∃ i ≤ t, w i = f (k,a))
    (hRight : ∀ a ∈ (partAt s l).steps m false, ∃ i ≤ t, w i = f (l,a))
    (hMiddle : tri = true → ∃ i ≤ t, G.InTriangle B (w i)) :
    G.Guests n v t w (tri.toNat + (tag s k j).kind.known + (tag s l m).kind.known) ∧
      ((tri = true ∨ (tag s k j).flame ∨ (tag s l m).flame) → ∃ i ≤ t, G.HasTri (w i)) := by
  constructor
  · have out {y : V} (hy : y ∈ B) {a : ℕ} (ha : a < s.length)
        (i : ℕ) (hi : i < (partAt s a).rows.length) : y ≠ f (a,i) :=
      fun h => (mem_sdiff.mp (hb hy)).2 (h.symm ▸ z.toArea.cell ha hi)
    have g := z.gather_end H p q hLeft (z.gather_middle hb hMiddle)
      (fun _ _ hy => out hy p.blk)
    have far : (tag s l m).kind.known ≠ 0 →
        ∀ y, (y ∈ B ∨ (tag s k j).kind.known ≠ 0 ∧ y = f (k,2)) →
        ∀ i < (partAt s l).rows.length, y ≠ f (l,i) := by
      rintro eb y (hy|⟨ea,rfl⟩) i hi
      · exact out hy p'.blk i hi
      obtain ⟨_,ho,hr,_⟩ := p.guest q ea
      obtain ⟨_,_,hr',_⟩ := p'.guest false eb
      have h2 : 2 < (partAt s k).rows.length := by rw [ho]; decide
      intro he
      have hkl : k = l := congrArg Prod.fst (z.inj (Area.coordinates.mpr ⟨p.blk,h2⟩)
        (Area.coordinates.mpr ⟨p'.blk,hi⟩) he)
      exact hne (by rw [hr,hr',hkl])
    obtain ⟨U,hc,hu,hi,_⟩ := z.gather_end H p' false hRight g far
    exact ⟨U,hc,hu,hi⟩
  rintro (h|h|h)
  · obtain ⟨i,hi,ht⟩ := hMiddle h
    exact ⟨i,hi,guest_triangle ht⟩
  · exact z.flame_visit p q hLeft h
  exact z.flame_visit p' false hRight h

end Chroma.TriWord
end

/- RootMeet -/
section
namespace Chroma.TriWord
open Finset Survey
variable {s : Script} {k b i j : ℕ}

/-- A low port has at most one neighbour outside. A tip port has a
neighbour already in a triangle of its own part. -/
private theorem port_data (p : Part) : ∀ i ∈ p.tops,
    (p.routes i).getLastD 0 < p.width ∧
    (1 < p.room i → p.kind i ≠ .low) ∧
    (p.kind i = .tip → ∃ d ∈ p.inner i,
      ∃ l ∈ p.inner d, ∃ m ∈ p.inner d, m ∈ p.inner l) := by
  cases p <;> decide +kernel

/-- In either part with two ports at one root there is a two-edge
path joining them. In the outer part its middle point is on a triangle. -/
private theorem port_pair (p : Part) : ∀ i ∈ p.tops, ∀ j ∈ p.tops,
    (p.routes i).getLastD 0 = (p.routes j).getLastD 0 → i ≠ j →
      (p = .plain ∨ p = .outer) ∧ 3 ≤ (p.kind i).height ∧ ∃ d ∈ p.inner i, d ∈ p.inner j ∧
        ((p.kind i = p.kind j ∧ p.kind i = .stem) ∨
          ∃ l ∈ p.inner d, ∃ m ∈ p.inner d, m ∈ p.inner l) := by
  cases p <;> decide +kernel

private theorem Port.top (p : Port s k i) : i ∈ (partAt s k).tops :=
  ((partAt s k).row_spec i p.bound).2 p.hole

private theorem Port.site_zone (p : Port s k i) : Zone s k (tag s k i).root :=
  Zone.mkPos (port_data _ i p.top).1

private theorem Port.locate (p : Port s k i) (q : Port s b j)
    (he : (tag s k i).root = (tag s b j).root) : k = b :=
  p.site_zone.unique (he.symm ▸ q.site_zone) p.blk q.blk

namespace Placed
variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V}
  {S B : Finset V} {f : ℕ × ℕ → V} {a : V → Name} {x y u w : V}

private theorem row_edge (z : Placed G n v s S f) (hk : k < s.length)
    (hi : i < (partAt s k).rows.length) (hj : j ∈ (partAt s k).inner i) :
    f (k,j) ∈ G.nb (f (k,i)) :=
  ((z.block k hk).row i hi j (Part.inner_lt hi hj)).mpr hj

private theorem row_triangle (z : Placed G n v s S f) (hk : k < s.length)
    (hi : i < (partAt s k).rows.length)
    (ht : ∃ l ∈ (partAt s k).inner i, ∃ m ∈ (partAt s k).inner i, m ∈ (partAt s k).inner l) :
    G.HasTri (f (k,i)) := by
  obtain ⟨l,hl,m,hm,he⟩ := ht
  exact ⟨_,z.row_edge hk hi hl,_,z.row_edge hk hi hm,z.row_edge hk (Part.inner_lt hi hl) he⟩

theorem root_overlap (z : Placed G n v s S f) (H : G.LongStage)
    (tags : Tags s f a) (hb : B ⊆ G.verts \ S)
    (hu : u ∈ B) (hx : x ∈ G.nb u ∩ S) (hw : w ∈ B) (hy : y ∈ G.nb w ∩ S)
    (hne : u ≠ w ∨ x ≠ y) (he : (a x).root = (a y).root) :
    (x = y ∧ (a x).kind ≠ .low ∧
      ((a x).kind = .tip → ∃ c ∈ S, c ∈ G.nb x ∧ G.HasTri c)) ∨
    (x ≠ y ∧ ¬ Regular s ∧ 3 ≤ (a x).height ∧ ∃ c ∈ S, c ∈ G.nb x ∧ c ∈ G.nb y ∧
      (((a x).kind = (a y).kind ∧ (a x).kind = .stem) ∨ G.HasTri c)) := by
  have un := (mem_sdiff.mp (hb hu)).2
  have wn := (mem_sdiff.mp (hb hw)).2
  obtain ⟨xu,xs⟩ := mem_inter.mp hx
  obtain ⟨yw,ys⟩ := mem_inter.mp hy
  obtain ⟨k,hk,i,hi,rfl,ri⟩ := z.exit_index H.cubic xs (G.symm xu) un
  obtain ⟨b,hb',j,hj,rfl,rj⟩ := z.exit_index H.cubic ys (G.symm yw) wn
  have p : Port s k i := ⟨hk,hi,ri⟩
  have q : Port s b j := ⟨hb',hj,rj⟩
  rw [tags k i p,tags b j q] at he ⊢
  obtain rfl := p.locate q he
  by_cases e : i = j
  · subst j
    have hne' := hne.resolve_right (not_not.mpr rfl)
    have hr : 1 < (partAt s k).room i := by
      rw [← z.outside_card H.cubic hk hi]
      exact one_lt_card_iff.mpr ⟨u,w,mem_sdiff.mpr ⟨G.symm xu,un⟩,
        mem_sdiff.mpr ⟨G.symm yw,wn⟩,hne'⟩
    obtain ⟨_,low,tip⟩ := port_data _ _ p.top
    refine .inl ⟨rfl,low hr,?_⟩
    intro ht
    obtain ⟨d,hd,ht'⟩ := tip ht
    exact ⟨_,z.cell hk (Part.inner_lt hi hd),z.row_edge hk hi hd,
      z.row_triangle hk (Part.inner_lt hi hd) ht'⟩
  obtain ⟨bad,high,d,hd,hd',ht⟩ := port_pair _ _ p.top _ q.top (Nat.add_left_cancel he) e
  refine .inr ⟨fun eq => e ((z.block k hk).inj i hi j hj eq),?_,high,_,
    z.cell hk (Part.inner_lt hi hd),z.row_edge hk hi hd,z.row_edge hk hj hd',?_⟩
  · intro reg
    have mem : partAt s k ∈ s := by
      rw [partAt,List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem _
    exact bad.elim (reg _ mem).1 (reg _ mem).2
  exact ht.imp_right (z.row_triangle hk (Part.inner_lt hi hd))

end Placed
end Chroma.TriWord
end

/- RootLoop -/
section
namespace Chroma.Frame.RootLoop
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {B S : Finset V}
  {x y u w c : V} {t : ℕ} {P : Prop} {tri : Bool}

/-- A path that retains a triangle witness under a specified condition.
For a witness on the path, the other two triangle vertices may be anywhere. -/
def PathHit (G : Frame V) (B : Finset V) (u w : V) (t : ℕ) (P : Prop) : Prop :=
  ∃ p : ℕ → V, p 0 = u ∧ p t = w ∧ (∀ i ≤ t, p i ∈ B) ∧
    (∀ i ≤ t, ∀ j ≤ t, p i = p j → i = j) ∧ (∀ i < t, p (i+1) ∈ G.nb (p i)) ∧
    (P → ∃ i ≤ t, G.HasTri (p i))

theorem of_guided (p : G.Guided B u w t tri) : PathHit G B u w t (tri = true) := by
  obtain ⟨z,l,r,m,h,e,k⟩ := p
  refine ⟨z,l,r,m,h,e,?_⟩
  intro ht
  obtain ⟨i,hi,_,a,ha,b,hb,ab⟩ := k ht
  exact ⟨i,hi,a,(mem_inter.mp ha).1,b,(mem_inter.mp hb).1,ab⟩

omit [DecidableEq V] in
private theorem flip_path (p : PathHit G B u w t P) : PathHit G B w u t P := by
  obtain ⟨z,l,r,m,h,e,k⟩ := p
  refine ⟨fun i => z (t-i),r,by simp only [Nat.sub_self,l],fun _ _ => m _ (Nat.sub_le _ _),?_,?_,?_⟩
  · intro i hi j hj he
    have := h _ (Nat.sub_le _ _) _ (Nat.sub_le _ _) he
    omega
  · intro i hi
    have hd := G.symm (e (t-(i+1)) (by omega))
    rwa [show t-(i+1)+1 = t-i by omega] at hd
  intro hp
  obtain ⟨i,hi,ht⟩ := k hp
  exact ⟨t-i,Nat.sub_le _ _,by simpa only [Nat.sub_sub_self hi] using ht⟩

private theorem extend (p : PathHit G B u w t P) (hx : x ∉ B) (he : u ∈ G.nb x) :
    PathHit G (insert x B) x w (t+1) P := by
  obtain ⟨z,rfl,r,m,h,e,k⟩ := p
  let z' (i : ℕ) := if i = 0 then x else z (i-1)
  have s (i : ℕ) : z' (i+1) = z i := by simp [z']
  refine ⟨z',rfl,(s t).trans r,?_,?_,?_,?_⟩
  · rintro (_|i) hi
    · exact mem_insert_self _ _
    rw [s]
    exact mem_insert_of_mem (m i (by omega))
  · rintro (_|i) hi (_|j) hj eq
    · rfl
    · rw [s] at eq
      change x = z j at eq
      exact (hx (eq.symm ▸ m j (by omega))).elim
    · rw [s] at eq
      change z i = x at eq
      exact (hx (eq ▸ m i (by omega))).elim
    rw [s,s] at eq
    exact congrArg Nat.succ (h i (by omega) j (by omega) eq)
  · rintro (_|i) hi
    · rwa [s]
    rw [s,s]
    exact e _ (by omega)
  intro hp
  obtain ⟨i,hi,ht⟩ := k hp
  exact ⟨i+1,by omega,by rwa [s]⟩

theorem via_one (p : PathHit G B u w t P) (hx : x ∉ B)
    (hu : u ∈ G.nb x) (hw : w ∈ G.nb x) (hne : u ≠ w) :
    ∃ z, G.Circuit (t+2) z ∧ ((P ∨ G.HasTri x) → G.Touches (t+2) z) := by
  have hp : 0 < t := by
    by_contra! ht
    obtain ⟨g,hl,hr,_⟩ := p
    rw [show t = 0 by omega,hl] at hr
    exact hne hr
  obtain ⟨z,l,r,_,h,e,k⟩ := extend p hx hu
  refine ⟨z,⟨by omega,fun i hi j hj => h _ (by have := mem_range.mp hi; omega)
    _ (by have := mem_range.mp hj; omega),?_⟩,?_⟩
  · intro i hi
    rw [roll]
    split
    · exact e i (by omega)
    rw [show i = t+1 by omega,r,l]
    exact G.symm hw
  rintro (hP|ht)
  · obtain ⟨i,hi,ht⟩ := k hP
    exact ⟨i,by omega,ht⟩
  exact ⟨0,by omega,by rwa [l]⟩

theorem via_two (p : PathHit G B u w t P) (hb : B ⊆ G.verts \ S)
    (hx : x ∈ G.nb u ∩ S) (hy : y ∈ G.nb w ∩ S) (hne : x ≠ y)
    (hc : c ∈ S) (cx : c ∈ G.nb x) (cy : c ∈ G.nb y) :
    ∃ z, G.Circuit (t+4) z ∧ ((P ∨ G.HasTri c) → G.Touches (t+4) z) := by
  have away {a : V} (ha : a ∈ S) : a ∉ B := fun h => (mem_sdiff.mp (hb h)).2 ha
  obtain ⟨xu,xs⟩ := mem_inter.mp hx
  obtain ⟨yw,ys⟩ := mem_inter.mp hy
  have yn : y ∉ insert x B := fun h => (mem_insert.mp h).elim hne.symm (away ys)
  have cn : c ∉ insert y (insert x B) := fun h =>
    (mem_insert.mp h).elim (G.ne cy).symm fun h' =>
      (mem_insert.mp h').elim (G.ne cx).symm (away hc)
  have q := extend (flip_path (extend p (away xs) (G.symm xu))) yn (G.symm yw)
  exact via_one q cn (G.symm cy) (G.symm cx) hne.symm

end Chroma.Frame.RootLoop
end

/- OutlinePorts -/
section
namespace Chroma.TriWord
open Finset Survey
variable {V : Type} [DecidableEq V] {G : Frame V} {n r : ℕ}
  {v : ℕ → V} {s : Script} {S B : Finset V} {f : ℕ × ℕ → V}
  {a : V → Name} {u x : V} {i j : Name} {tri : Bool}

theorem Placed.port_of_exit (z : Placed G n v s S f) (H : G.LongStage)
    (tags : Tags s f a) (hu : u ∈ G.verts \ S) (hx : x ∈ G.nb u ∩ S) :
    ∃ k j, Port s k j ∧ f (k,j) = x ∧ a x = tag s k j := by
  obtain ⟨he,hs⟩ := mem_inter.mp hx
  obtain ⟨k,hk,j,hj,rfl,hole⟩ := z.toArea.exit_index H.cubic hs (G.symm he) (mem_sdiff.mp hu).2
  have p : Port s k j := ⟨hk,hj,hole⟩
  exact ⟨k,j,p,rfl,tags _ _ p⟩

/-- Recover both physical ports while retaining the path and the distinction
between its two incidences, even if the endpoints in B coincide. -/
theorem Placed.ports_at (z : Placed G n v s S f) (H : G.LongStage) (tags : Tags s f a)
    (hb : B ⊆ G.verts \ S) (h : G.PortsAt S B a i j r tri) :
    ∃ k b l c, Port s k b ∧ Port s l c ∧ i = tag s k b ∧ j = tag s l c ∧
      ∃ u ∈ B, ∃ d ∈ B, f (k,b) ∈ G.nb u ∧ f (l,c) ∈ G.nb d ∧
        (u ≠ d ∨ f (k,b) ≠ f (l,c)) ∧ G.Guided B u d r tri := by
  obtain ⟨u,hu,x,hx,d,hd,y,hy,ne,rfl,rfl,path⟩ := h
  obtain ⟨k,b,p,rfl,tx⟩ := z.port_of_exit H tags (hb hu) hx
  obtain ⟨l,c,p',rfl,ty⟩ := z.port_of_exit H tags (hb hd) hy
  exact ⟨k,b,l,c,p,p',tx,ty,u,hu,d,hd,(mem_inter.mp hx).1,(mem_inter.mp hy).1,ne,path⟩

end Chroma.TriWord
end

/- OutlineTags -/
section
namespace Chroma.TriWord
open Finset Survey
variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ}
  {v : ℕ → V} {s : Script} {S B : Finset V} {f : ℕ × ℕ → V} {a : V → Name}

theorem Placed.tags (z : Placed G n v s S f) : ∃ a, Tags s f a := by
  let label (p : ℕ × ℕ) := tag s p.1 p.2
  refine ⟨label ∘ Function.invFunOn f (↑(cells s) : Set (ℕ × ℕ)),?_⟩
  intro k j p
  exact congrArg label (z.inj.leftInvOn_invFunOn (Area.coordinates.mpr ⟨p.blk,p.bound⟩))

theorem Placed.test_legal (z : Placed G n v s S f) (H : G.LongStage) (tags : Tags s f a)
    (hb : B ⊆ G.verts \ S) : ∀ u ∈ B, ∀ x ∈ G.nb u ∩ S, Fixed s (a x) := by
  intro u hu x hx
  obtain ⟨k,j,p,_,e⟩ := z.port_of_exit H tags (hb hu) hx
  rw [e]
  exact p.fixed

end Chroma.TriWord
end

/- SameRoot -/
section
namespace Chroma.Frame.RootLoop
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {B : Finset V}
  {x u w : V} {n r : ℕ} {v : ℕ → V} {tri : Bool}

/-- At distance one, the returning path and the port make a triangle.
No triangle in B can use either of the two witnesses. No further
neighbour of the port outside B can lie on a triangle. -/
private theorem one_step (H : G.LongStage) (p : G.Guided B u w 1 tri)
    (xn : x ∉ B) (ux : u ∈ G.nb x) (wx : w ∈ G.nb x) :
    tri = false ∧ ∀ c ∉ B, c ∈ G.nb x → ¬ G.HasTri c := by
  obtain ⟨z,l,r,m,_,e,k⟩ := p
  have uw : w ∈ G.nb u := by rw [← r,← l]; exact e 0 (by decide)
  have tx : G.HasTri x := ⟨u,ux,w,wx,uw⟩
  constructor
  · cases tri
    · rfl
    obtain ⟨i,hi,ht⟩ := k rfl
    have no := GuestCut.away H ht tx xn
    interval_cases i
    · rw [l] at no
      exact (no (G.symm ux)).elim
    rw [r] at no
    exact (no (G.symm wx)).elim
  intro c hc he ht
  have tu : u ∈ B := l ▸ m 0 (by decide)
  have tw : w ∈ B := r ▸ m 1 le_rfl
  have tx' : G.InTriangle (insert x B) x :=
    ⟨mem_insert_self _ _,u,mem_inter.mpr ⟨ux,mem_insert_of_mem tu⟩,
      w,mem_inter.mpr ⟨wx,mem_insert_of_mem tw⟩,uw⟩
  have cn : c ∉ insert x B := fun hm => (mem_insert.mp hm).elim (G.ne he).symm hc
  exact GuestCut.away H tx' ht cn he

theorem one_port (H : G.LongStage) (N : G.Near n v) (p : G.Guided B u w r tri)
    (xn : x ∉ B) (ux : u ∈ G.nb x) (wx : w ∈ G.nb x) (hne : u ≠ w)
    (ht : tri = true → r+2 < n) :
    tri = false ∧ G.HasCircuit (r+2) ∧
      (r = 1 → ∀ c ∉ B, c ∈ G.nb x → ¬ G.HasTri c) := by
  obtain ⟨z,hz,hit⟩ := via_one (of_guided p) xn ux wx hne
  have step (hr : r = 1) := one_step H (hr ▸ p : G.Guided B u w 1 tri) xn ux wx
  refine ⟨?_,⟨z,hz⟩,fun h => (step h).2⟩
  cases tri
  · rfl
  have := N.short_tri hz (ht rfl) (hit (.inl rfl))
  exact (step (by omega)).1

end Chroma.Frame.RootLoop

namespace Chroma.TriWord.Placed
open Finset Survey Frame.RootLoop
variable {V : Type} [DecidableEq V] {G : Frame V} {n r : ℕ} {v : ℕ → V}
  {s : Script} {S B : Finset V} {f : ℕ × ℕ → V} {a : V → Name}
  {i j : Name} {tri : Bool}

/-- A repeated root closes the path with one port or a common neighbour
of two ports. The latter gives a short cycle through the outer triangle
if the two names at this root are different. -/
theorem same_root (z : Placed G n v s S f) (H : G.LongStage)
    (hf : G.NoEvenBelow 12) (hn : 11 ≤ n) (tags : Tags s f a)
    (hb : B ⊆ G.verts \ S) (p : G.PortsAt S B a i j r tri) (he : i.root = j.root)
    (hr : r ≤ 6) : tri = false ∧ i.kind = j.kind ∧ i.kind ≠ .low ∧ r % 2 = 1 := by
  obtain ⟨u,hu,x,hx,w,hw,y,hy,ne,rfl,rfl,path⟩ := p
  rcases z.root_overlap H tags hb hu hx hw hy ne he with
    ⟨rfl,low,_⟩|⟨xy,_,_,c,cs,cx,cy,alt⟩
  · have xn : x ∉ B := fun h => (mem_sdiff.mp (hb h)).2 (mem_inter.mp hx).2
    obtain ⟨off,g,_⟩ := one_port H z.plan.near path xn
      (G.symm (mem_inter.mp hx).1) (G.symm (mem_inter.mp hy).1)
      (ne.resolve_right (not_not.mpr rfl)) (by omega)
    have : (r+2) % 2 ≠ 0 := fun h => hf _ (by omega) h g
    exact ⟨off,rfl,low,by omega⟩
  obtain ⟨g,hg,hit⟩ := via_two (of_guided path) hb hx hy xy cs cx cy
  have miss (h : tri = true ∨ G.HasTri c) : False :=
    z.plan.near.least _ (by omega) (by omega) _ hg (hit h)
  obtain ⟨eq,stem⟩ := alt.resolve_right (fun h => miss (.inr h))
  have off : tri = false := by
    cases tri
    · rfl
    exact (miss (.inl rfl)).elim
  have : (r+4) % 2 ≠ 0 := fun h => hf _ (by omega) h ⟨g,hg⟩
  exact ⟨off,eq,by rw [stem]; decide,by omega⟩

/-- In a regular script the port is unique. Only a path of length
eight may close to an even circuit, and a tip excludes length one. -/
theorem same_root_near (z : Placed G n v s S f) (H : G.LongStage)
    (hf : G.NoEvenBelow 10) (hn : 9 ≤ n) (reg : Regular s) (tags : Tags s f a)
    (hb : B ⊆ G.verts \ S) (p : G.PortsAt S B a i j r tri) (he : i.root = j.root)
    (hr : r ≤ 8) (ht : tri = true → r ≤ 4) :
    tri = false ∧ i.kind = j.kind ∧ i.kind ≠ .low ∧ (r % 2 = 1 ∨ r = 8) ∧
      ¬ (i.kind = .tip ∧ r = 1) := by
  obtain ⟨u,hu,x,hx,w,hw,y,hy,ne,rfl,rfl,path⟩ := p
  rcases z.root_overlap H tags hb hu hx hw hy ne he with
    ⟨rfl,low,tip⟩|⟨_,bad,_⟩
  · have away {c : V} (hc : c ∈ S) : c ∉ B := fun h => (mem_sdiff.mp (hb h)).2 hc
    obtain ⟨off,g,no⟩ := one_port H z.plan.near path (away (mem_inter.mp hx).2)
      (G.symm (mem_inter.mp hx).1) (G.symm (mem_inter.mp hy).1)
      (ne.resolve_right (not_not.mpr rfl)) (fun h => by have := ht h; omega)
    refine ⟨off,rfl,low,?_,?_⟩
    · by_cases h : r = 8
      · exact .inr h
      have : (r+2) % 2 ≠ 0 := fun e => hf _ (by omega) e g
      omega
    rintro ⟨tp,one⟩
    obtain ⟨c,hc,cx,tc⟩ := tip tp
    exact no one c (away hc) cx tc
  exact (bad reg).elim

end Chroma.TriWord.Placed
end

/- TriOutlines -/
section
namespace Chroma.TriWord
open Finset Survey
variable {V : Type} [DecidableEq V] {G : Frame V} {n r k m t : ℕ}
  {v w : ℕ → V} {s : Script} {S B : Finset V} {f : ℕ × ℕ → V}
  {a : V → Name} {i j : Name} {tri : Bool}

omit [DecidableEq V] in
private theorem Port.seen (p : Port s k m) (q : Bool)
    (h : ∀ u < (tag s k m).size q, ∃ b ≤ t, w b = way s f k m q u) :
    ∀ x ∈ (partAt s k).steps m q, ∃ b ≤ t, w b = f (k,x) := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨b,hb,he⟩ := h u (by rwa [← p.way_length q])
  exact ⟨b,hb,by rw [he,way,List.getElem?_eq_getElem hu,Option.getD_some]⟩

/-- Distinct primary roots permit both returns at the first port whenever
the selected root is still distinct from the second one. -/
theorem Placed.outlines (z : Placed G n v s S f) (H : G.LongStage) (tags : Tags s f a)
    (hb : B ⊆ G.verts \ S) (h : G.PortsAt S B a i j r tri) (hi : i.root ≠ j.root) :
    G.Outlines n v i j r tri := by
  obtain ⟨k,b,l,c,p,p',rfl,rfl,u,_,y,_,hx,hy,_,path⟩ := z.ports_at H tags hb h
  intro q hd
  obtain ⟨w,ear,left,right,middle⟩ := (z.way_spec p q).ear (z.way_spec p' false)
    hd (z.way_disjoint p p' hi hd) (fun _ e => z.circle_mem e) hb hx hy path
  exact ⟨z.way_gap p p' hd r,w,ear,z.outline_guests H hb p p' q hi w _
    (p.seen q left) (p'.seen false right) middle⟩

end Chroma.TriWord
end

/- OutlineSwap -/
section
namespace Chroma
open Finset Survey TriWord
variable {V : Type} [DecidableEq V] {G : Frame V} {n r : ℕ}
  {v : ℕ → V} {s : Script} {S B : Finset V} {f : ℕ × ℕ → V}
  {a : V → Name} {i j : Name} {tri : Bool} {u d : V}

theorem Frame.Guided.swap (h : G.Guided B u d r tri) : G.Guided B d u r tri := by
  obtain ⟨p,p0,pr,pm,pi',pe,pt⟩ := h
  refine ⟨fun i => p (r-i),pr,by simpa only [Nat.sub_self] using p0,fun i _ => pm _ (Nat.sub_le _ _),?_,?_,?_⟩
  · intro i hi j hj he
    have := pi' (r-i) (by omega) (r-j) (by omega) he
    omega
  · intro i hi
    have e := G.symm (pe (r-(i+1)) (by omega))
    rwa [show r-(i+1)+1 = r-i by omega] at e
  intro ht
  obtain ⟨i,hi,he⟩ := pt ht
  exact ⟨r-i,by omega,by simpa only [Nat.sub_sub_self hi] using he⟩

theorem Frame.PortsAt.swap (h : G.PortsAt S B a i j r tri) : G.PortsAt S B a j i r tri := by
  obtain ⟨u,hu,x,hx,d,hd,y,hy,ne,ti,tj,path⟩ := h
  exact ⟨d,hd,y,hy,u,hu,x,hx,ne.imp Ne.symm Ne.symm,tj,ti,path.swap⟩

theorem TriWord.Placed.both_outlines (z : Placed G n v s S f) (H : G.LongStage) (tags : Tags s f a)
    (hb : B ⊆ G.verts \ S) (h : G.PortsAt S B a i j r tri) (hi : i.root ≠ j.root) :
    G.Outlines n v i j r tri ∧ G.Outlines n v j i r tri :=
  ⟨z.outlines H tags hb h hi,z.outlines H tags hb h.swap hi.symm⟩

end Chroma
end

/- WideCode -/
section
namespace Chroma.Survey
open TriWord OS

def wide (n : ℕ) (b : Bool) (x : Name) : Name :=
  ⟨roll n x.root,(x.promote b).kind⟩

def Family {V : Type} [DecidableEq V] (G : Frame V) (n : ℕ) (v : ℕ → V)
    (s : Script) (b : Bool) : Prop :=
  if b then Special.Shape n s else Layout G n v s

def Origin {V : Type} (n : ℕ) (b : Bool) (f : V → Name) (x : V) := wide n b (f x)

end Chroma.Survey
end

/- LongGap -/
section
namespace Chroma
open Finset Survey TriWord OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n i j t g l : ℕ}
  {v w : ℕ → V} {s : Script} {hot : Bool}

theorem Survey.Family.last {b : Bool} (F : Family G n v s b) (p : Plan G n v s) :
    n-2 ∈ G.turns n v := by
  cases b
  · exact (show Layout G n v s from F).lastTurn
  exact (show Special.Shape n s from F).lastTurn p

namespace Frame.Ear
variable (e : G.Ear n v i j t w)
include e

theorem linear_along (p : G.Near n v) (hn : 5 ≤ n) (hl : 4 ≤ t + arcGap n i j)
    (ht : G.HasTri (v (n-1))) : Nat.dist i j ≤ t := by
  have hi := e.left
  have hj := e.right
  have h : 4 ≤ t + (n - Nat.dist i j) := by unfold arcGap at hl; omega
  rcases lt_or_gt_of_ne e.ne with h' | h'
  · have := e.near_linear p h' (by unfold Nat.dist at h; omega)
      (by omega : n-1 < n) (.inl (by omega)) ht
    unfold Nat.dist
    omega
  have := e.swap.near_linear p h' (by unfold Nat.dist at h; omega)
    (by omega : n-1 < n) (.inl (by omega)) ht
  unfold Nat.dist
  omega

theorem long_valid (p : G.Near n v) (hn : 5 ≤ n) (hf : G.NoEvenBelow 12)
    (hl : 4 ≤ t + arcGap n i j) (ht : G.HasTri (v (n-1))) (hg : l ≤ n)
    (hd : g = Nat.dist i j ∨ g = n - Nat.dist i j)
    (hcross : g = Nat.dist i j ∨ i = n-1 ∨ j = n-1 ∨ hot = true)
    (hh : hot = true → ∃ k ≤ t, G.HasTri (w k)) : BaseOK l g t hot := by
  have hi := e.left
  have hj := e.right
  have small : g ≤ n ∧ arcGap n i j ≤ g ∧ arcGap n i j ≤ n-g := by
    unfold arcGap Nat.dist at *
    omega
  have even : (g+t) % 2 = 1 ∨ 12 ≤ g+t := by
    have b := e.both p.toCircuit
    have c : G.HasCircuit (t+g) := hd.elim (fun e => e.symm ▸ b.1) (fun e => e.symm ▸ b.2)
    by_cases he : (t+g) % 2 = 0
    · exact .inr (le_of_not_gt fun x => hf _ (by omega) he c)
    omega
  have hot_case (u : ∃ k ≤ t, G.HasTri (w k)) : n ≤ t + arcGap n i j := by
    obtain ⟨k,hk,hw⟩ := u
    by_contra! hlt
    obtain ⟨_,_⟩ := e.near_touched p hn hlt hk hw
    omega
  refine ⟨?_,even,fun b => by have := hot_case (hh b); omega⟩
  rcases hcross with h|h|h|h
  · rw [h]; exact e.linear_along p hn hl ht
  · have := hot_case ⟨0,by omega,by rwa [e.first,h]⟩
    omega
  · have := hot_case ⟨t,le_rfl,by rwa [e.last,h]⟩
    omega
  have := hot_case (hh h)
  omega

theorem long_roll (p : G.Near n v) (hn : 5 ≤ n) (hf : G.NoEvenBelow 12)
    (hl : 4 ≤ t + arcGap n i j) (ht : G.HasTri (v (n-1))) (hg : l ≤ n)
    (hh : hot = true → ∃ k ≤ t, G.HasTri (w k)) :
    BaseOK l (Nat.dist (roll n i) (roll n j)) t hot := by
  have := e.left
  have := e.right
  apply e.long_valid p hn hf hl ht hg _ _ hh <;> unfold roll Nat.dist <;> split_ifs <;> omega

end Frame.Ear
end Chroma
end

/- LowFiveB -/
section
namespace Chroma.Frame.Low.Five
def l4 : List (Table × Tree) := [
(graph 15 21391765284604035500011382539014855014324478026521719033448925350,readTree 210 6453467333578994165591114682918451576666664844325708234384173167053044526961819515087197418970033036913811885200679899936542117916661120326507535502359704901614338295928971946937248931183325454722485132088611798350996220167322957599491958243633122990481616448542465427425245148947718507335820276869601040873979645237716085384279796576399292565572983323447692343223014507052633547574841961872285603666134053474059513114004757113148781072687503670584951840777649016475467820785355227148668045464062616910621185639926532347183930991151190682864238704940284396324356888162318842988027051115492430756690071428340514115280378221628686776409544716877300891123020598944645945118433867322221499032145951336090594078100412678434965878062703136860869038145327942386100121662177415578672062186140223582423024041137621482079793969059537465652116148657141144170993304490457538133559069536452187091551024503111834173818053559225401209596335052155158466777306627809986575901445099117292380423189011814063350145160254579365276584035163695640269480745981907435558947861975975238008663721956677621085245967044696103864771279421793190014651877086653068904764920945246819582002984107008202238299384162446258629648736999783157758786792321240353105793518838901439178554540954822384393402593152431015456729139052102846264887581432719182513027798466973885373899213394168502366904807339471090387041074345136502428188657664231754827380154978956290904093279950141846282056707599416421784649627652076125603663339688333254136700090208699989045325199773092306540246764149468559252656812905672415017275597082999176819715123206811013653410028184702559176051455723245656162013571095861869434794816866768911534168087487757626015842167175180522234548849528013147003665642299445595005679402816062802428325290081664636176844910055903280207226839578826589845098037289958328566346416631345208950926005875597717727380146456770036299038155024792810796025638407673964350786597330452958219724076429704331334651956062487754396632140750995169903845688381778123873200793331719037118264004794912958473),
(graph 18 868460105320951129247312894790028200771422166553353239836243970077303246194854,readTree 35 100611646506225986825885447835008109726377484856928989812237492611977606094807334797394962439385551904509373266803338929093836387956301785455855920991020693307652537766307493460742584714848102667726195201591695424090843212768502465929),
(graph 20 1119733251650785463348655817993337384535237748452626615792187045130803917042121451014310,readTree 4 78323457433127371989369729),
(graph 20 37008731179229557105280831785516654399033022045332303822879990043970451103194684690040998,readTree 5 6192155507954017480395013507827983122222470126592921),
(graph 19 18972244360747206409320388443657882329101911524238254147683121642538855350110816422,readTree 21 4253201179603929509501212085231937048040873872215139239454605724350871708992138105361360788850962722039906676476913298033366039111926794157200655774512536594940821371222083209),
(graph 20 621673929388346935764054874055686510254838107620088293375210556911935169136370201692326,readTree 11 8129800544116885763713424655433673271105579274113301913107457778833)]
def p4 := push p3 l4
theorem ok4 : batch true p3 l4 = true := by decide +kernel
def l5 : List (Table × Tree) := [
(graph 17 19436019370515216738763510038757569632722892719197382622454313775971731622,readTree 147 1282276543860118510832869482835998217114471255689294439052844280347560975984748168786126777252784160302814587057510440123716267103330152256669524886616549825195192991994376380985150261849894705524508596072728739320111306409476355486390056171562229109015135133483835389911413640591997081732293917924864184007762492209461011552598137075683641572165056254875360016069308054579622594267287475824290671517873714398766083882648184673604425001271304583077062894498907252770562806264919760395696304328046402435883953182892799808558862596337183506479447710266417321997001338509266406986826498024565546397396464105227823181820627093140633097482022219031316081463526480413562582092826066921607616246999688103492722071458876083235346901501261883315820602771054203129849937835630430731960042512831343822761982502033105701534359973976508080903092870762805225844900539369146876455127725976245354353789387025854315388192649086790472462891938702041031826989515675322947207307184470103619388905197030472635615619859777105802776511166623714921065641879984022869863961253983065204496710174536041295934100923172260797632314408993525956793598138874237752668069455726691926403371935706903682787151065964234240678517728269479138880781285052646484838035747072822511921810845003347805461583930281542629564431358262680240193959323853259566635994220145),
(graph 20 1120100957304021348819676345813797345806356847817603614739955100187653288689819828127910,readTree 13 194601143916584257064279461429634123371410682733088044783001261559887921672339092323086951078202509650831077495018210633),
(graph 20 1120100957304652118398111982082027479957106510939438961836885039248854520675855806793894,readTree 6 212872560673736807713412383881397978449297),
(graph 20 1119012000327323762333124141043477110701393198600938449398806773231608278782507903912102,readTree 19 456497997965745991084743962636799709017014109257562823826937217657175179727747367088472102992158986521733019153556421863825226295393814237096157175953632421010855693344177034344948031927369695111043266573518314497120402481486776298588502994607048352641001081),
(graph 20 1120093368753660349804241419643955053700246527333554482295893343930364892664983880763558,readTree 32 10684080095270087531193034389107846690608596410454067834266360688191273706331869265134058941547942228323496700028894701423862461852179271109185129367989885999812074534937151136911696157465230885982509409471776937182978082176402355925319012682941651579888695334567203722078154616546889),
(graph 20 1119012000327323762332441256652188411776860526913037684082575819688452427734769741367462,readTree 22 1920377266927172039101038881401738496936699709726961321410906388375481263462973424701168839272706178371902664770675595559651227356626210913625912543334612890638660330831711769834460667799316473193962140085049586456179242095115187265496473301375349761961514367814067277875515259379674805070716821868062553),
(graph 16 700980005111497010336590613860952559687774201413487945805842517100710,readTree 24 100039076000380371715799532736105333320795407027927338230222882854803412824361346536513277422742216750434588964047006099216491541472895095109081958437001393252500069473589740838682072698978035746938778634063679199909876038813865094260626490033517427507462704208048890981754194580228641842562516817),
(graph 19 32252333361381399333016912347764841788919160281981667934975306535804875114525526182,readTree 9 2315885267240894869705650844658865722371290593903859922502827715658835473109044475876080933724923773813660923994776654712836876268062415316493280381041),
(graph 16 700980005111497010336229520194697951837866455061917881000645765662886,readTree 36 13094390209096915648706205519610052521199589789914948103031995620647263214465073385455858681135621873043035853745745009561018195911003183912340912037289942802034754924272858459837737895076310856478216785336178525605514234156737871933966312425713905082834166868060037813037407602633007961447979846912975930523903975985821523406127304753030110108364826140808748994945928764932414817500676786209)]
def p5 := push p4 l5
theorem ok5 : batch true p4 l5 = true := by decide +kernel
def l6 : List (Table × Tree) := [
(graph 19 35174109549968272728312198074670902935933830954084133311475486280075717235711707302,readTree 119 23145008129664115877974819789229186644630340135157518052796775430643111579085759480431460880807643452696359404465438257782950085936673186340572384249719436386505836675717473400395129826702983612013009249001239919747355685562543382374851826795918513355579312464124304071542898759756487933878616283986243785685378866820703864524676533146935287661651389565844392038578693968288448198609435156598198875608375869539691077773201934153298506024666421193612684112431653356085468332618486709607304508539694996508064929074920842891728697079692946086087081044804064685836156747344399346339206658167049944185408820314087840864653262270084205425219412973758318387057015398359297087852294082729309857674219402466229794987263942787523238318957410278595504664255537864244958948601422172587960416274889053699155873747779573267234196853798432062658739752252148615362910002792173971141613093681680328521563181575476594296456356326586369907093750663289),
(graph 20 932516242377900657403990670574078221969572167143612423322950639282921342034644865419430,readTree 15 8339941457865709256404012335613217184063417666015026742235717832330676558948139373586900466194164954545703782155617123439872900689941939793),
(graph 20 932516242377900659129427257271719168828276822288907240944350789138198290691029076576422,readTree 51 288913206808744426416837168808658038105005043740251570162706688976759173541254295709299796887439005703633149774482379788295209316116894950152157792148939271531058655147363996532180342560451780097143958680858377570927300580943747077354446840904127751834750757164931629576302472236184092173535732315210469010361322371178827312887913022299099489962492280661756506310397979495115244238745593015387717423365010917560593139898235679459105),
(graph 19 35174109549968250622603975021588932250711689296970000655072657393346612141835716774,readTree 39 22354049257362561089610957252780952082887858133601905369061578809235893317821254840977879592104663362844268132529289470502440770159845511915323289127045935323330351466254821698535027433245839397527399135676347770513579773201444553898620443724603991660359053104196951423700303911800894059604180309061083197851216781848781203159062287383098467415435407278960623820767431810108592842286168720511940022066354414295744899167861345927290106704879740683559176685937),
(graph 20 1120090048767357428170082621900063463832126865924520170224662907787412510811254307719334,readTree 6 6975403971164821227685068847873129594009847185),
(graph 20 1120093843042537556547174261474100619638713258120203682371880351824613001898868956760230,readTree 10 34540505581689972039383340029708767493094861388521329357522209532355462545),
(graph 20 1119012474616200969076056982873622293188598336178894067023863349980376098431497206794406,readTree 20 615508756726304662075628020404138365312385720804875317447395794757337103116029149280246396013939227612002843895709652519832463268700374810801221344656816887081943723707623021354154924201297056332941524456298487412346819786413389646957929608163967459985338610796321),
(graph 20 1119012474616200969053951274650569211217913114037236952891206947151489369326403330803878,readTree 9 12619015988324271627664623332611997910924669616714997894841589423678675541862677349828212551043679699811655587716991469681),
(graph 18 988731151845784544629044364884673294545172581778272427752085124252803398142118,readTree 67 5795310193464085918231264232175373727384651108291902807217540144624702303730625018273933495441227992443816139444101383877432199136566406718973126001139254389953187973428303838241530927003099208628712180470322028854216392014481814492539459029508624602875687052558130874053636623613145582959716533911536432574203596926485803708583556036106856258419304033935427354125916145720320174402367471810577111467742863508156716179753566940817139205016256352356772007089925929008260749054375326182003027237229415754352970709651096044518290930590214070019094848394400181305382547313178630051958851735781373492004770278736200402683497664385414570222139624741801926676966465763477352594382010390759510104537112197640935661163853323097459081)]
def p6 := push p5 l6
theorem ok6 : batch true p5 l6 = true := by decide +kernel
def l7 : List (Table × Tree) := [
(graph 20 1119010558952047277694937331596030262639805712973896743445422266189046313504501443102886,readTree 19 262088339923977860942828255235032286107285904810858387767506239934870451654174461259985769427489696663008728586534795046718731995730229688046173679191771537)]
def p7 := push p6 l7
theorem ok7 : batch true p6 l7 = true := by decide +kernel
theorem certified : check true p7 [[4,1],[0,2],[1,3],[2,4],[3,0]] (readTree 119 130681309901709471336410850070004938733194448264991662731046498277223091717459855482931479672650390487702832147627781591850727179100299806576539617213117243161078540593754324759762503766742396353947674182056792086295482567761245559955838753820082161964619944622668310755955755307820825963417722507691507800726500687258349893229766250184357069475818181052400578804014276214262130620148341665056828762563417995390927059462792885435271499470087310386154371734936930617726665566484169102234054344134156219787314098071350165316441304766627419065520854361140017941516616087090732145227980616324852273107046075736758040912517850008187922112830193529429719544337854012242359322727370400320546081425920487785453481321956716274115694736139122358995132490760367667502676005794501043586808422938178362531505172202007898997987592502880034679773709193744028690817752125759301661406553644756741100959456269309857921004893524412942844446134757495807744213911675229332820550454280132289879639727553684233039063538458524986167232089978114542620948523293086906711935006178610319149572181989247398813853896741788886836134600409410704121154718471232333771949018987859572005629833859766975493467420102991964969196449055403990331008081926471844609) = true := by decide +kernel

end Chroma.Frame.Low.Five
namespace Chroma.Frame
open Low Low.Five
theorem High.five_many {V : Type} [DecidableEq V] {G : Frame V} (h : G.High)
    (h4 : ¬ G.HasCircuit 4) (h6 : ¬ G.HasCircuit 6) (h3 : ¬ G.HasCircuit 3)
    (h5 : G.HasCircuit 5) : 22 ≤ G.verts.card := by
  by_contra hn
  obtain ⟨f,hf⟩ := h5
  have r : Rules G true := ⟨h,small h hn,h4,h6,fun _ => h3⟩
  exact r.exclude (r.push_done (r.push_done (r.push_done (r.push_done (r.push_done (r.push_done (r.push_done (r.push_done (Low.empty G) ok0) ok1) ok2) ok3) ok4) ok5) ok6) ok7) certified f (copy5 hf)
end Chroma.Frame
end

/- ITube4 -/
section
namespace Chroma.Short
open Mix Mix.Tile

def tube4Book : Book := ⟨72,40,
  24223272986826218476805609485973215107466316469526123906301573955437622485698301159790311966427243852237922558757598890988607026959595573724849198699727270875514091884243804047485991246597301025427268531160554869421864135858890844427394377996589656630541586947603622094631285426596597700461909705377959005798036292714839405244947349495509685650284002778149221824887694887016878493887711359270263452263273323985053908192438524067392401296058869095791342932886829244500615453446262606098993139923136385066785663201918484148347517233905660208254573561061891497874724258357442972913143956780253841999073397173783611379790037828868098648316858037197208967746510113711156623768965712993803989316947498824607740137598433714299604029457687798182387649595058630170616870052972139674284116306348309638888234234206701382901517052365753528832221829542746508472177234712617674085222356952386143932005105227432521862438113635636521105438943892740479249072444882574148682495042954937385997451930353368703671902689132407187010180443383180126931323901793061371453756877934981526198460873958026551721134220356221387406935372232893239268189015797491177222856805941701175881782724238687026030557006104836984147514703017509435670784772225392084067277158489828581816933831079973131979650703324805653328217885713265098212⟩

theorem tube4_ready : Ready tube4 (![0,1,2,3,4] : Fin 5 → ℕ) := by decide +kernel
theorem tube4_good : tube4Book.good tube4 (![0,1,2,3,4] : Fin 5 → ℕ) = true := by
  decide +kernel
theorem tube4_direct : tube4Book.direct (0 : Fin 5) 1 = true :=
  Scale.of_direct (by decide +kernel)

theorem tube4_rows : tube4Book.Rows (groups 5) :=
  Scale.of_batch (zs := [324406624604698610444454532823269198656841744,133012360697959327235439808265353907155215,218249277614759066153795280008016955193359,203956227,55907330427917251206456508185573648441949712,1411372685572,7611523631466916886771031339064985274295040782635795,54501798848904198,1814577155,12055099620786423281586052419332532531443542545,53742188901893,206848259,2083924483,941680491600886018248731726746776380174,1481778947,690758234372,3429901059,13057,61497393693412107510228484143174463987485663444754,689885032196,4864591354937752583,1616722271748,10753,1551779075,12033,102322620742811430984711028344865142479446161760018,1020625093146373,492860391300869,18350049071109,2621698,997915631364,14849,273159171,5121,145807123855756533588113638428762007131012624,352635007929093,38596525572,1997164264452,14849,2687777539,5121,3160835,15361,5385731,15105])
    (by decide +kernel)

theorem tube4_strong : Strong tube4 :=
  Book.strong tube4_ready tube4_good (by decide) tube4_direct (by decide) tube4_rows

end Chroma.Short
end
