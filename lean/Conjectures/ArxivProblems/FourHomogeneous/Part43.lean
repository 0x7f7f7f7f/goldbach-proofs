import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part04
import Conjectures.ArxivProblems.FourHomogeneous.Part07
import Conjectures.ArxivProblems.FourHomogeneous.Part10
import Conjectures.ArxivProblems.FourHomogeneous.Part33
import Conjectures.ArxivProblems.FourHomogeneous.Part36
import Conjectures.ArxivProblems.FourHomogeneous.Part38

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- PaneTrace -/
section
namespace Chroma.Frame.EndShore
open Finset Space Pane
variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
  {k n : ℕ} {v w : ℕ → V}

/-- A contact on the path has one edge into S. A contact on a leaf has two. -/
private theorem exits (h : G.EndShore S B 5) (hc : G.Cubic) (p : (G.restrict B).Pane k v w) :
    ∃ x : ℕ → ℕ → V, ∀ i < k, (∀ s ≤ extra v w i, x i s ∈ G.nb (w i) ∩ S) ∧
      (extra v w i = 1 → x i 0 ≠ x i 1) := by
  have pick (i : ℕ) : ∃ f : ℕ → V, i < k →
      (∀ s ≤ extra v w i, f s ∈ G.nb (w i) ∩ S) ∧ (extra v w i = 1 → f 0 ≠ f 1) := by
    by_cases hi : i < k
    · obtain ⟨hw,hb⟩ := mem_inter.mp (p.w_mem hi)
      have hd := card_sdiff_add_card_inter (G.nb (w i)) B
      rw [← G.restrict_nb hb,hc _ hw] at hd
      have sub : G.nb (w i) \ B ⊆ G.nb (w i) ∩ S := by
        intro y hy
        obtain ⟨e,h'⟩ := mem_sdiff.mp hy
        exact mem_inter.mpr ⟨e,h.outside _ hb _ e h'⟩
      unfold extra
      split
      next he =>
        have d : ((G.restrict B).nb (w i)).card = 2 := by
          rcases p.contact i hi with ⟨_,d⟩|⟨e,_⟩
          · rwa [he]
          exact ((G.restrict B).ne e he.symm).elim
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.nb (w i) \ B).card by omega)
        exact ⟨fun _ => x,fun _ => ⟨fun _ _ => sub hx,by omega⟩⟩
      next he =>
        have := ((p.contact i hi).leaf he).2.2
        obtain ⟨x,y,hx,hy,hne⟩ := one_lt_card_iff.mp (show 1 < (G.nb (w i) \ B).card by omega)
        refine ⟨fun s => if s = 0 then x else y, fun _ => ⟨?_,fun _ => hne⟩⟩
        intro s _
        dsimp only
        split
        · exact sub hx
        exact sub hy
    exact ⟨fun _ => w i,fun hi' => (hi hi').elim⟩
  choose x hx using pick
  exact ⟨x,hx⟩

private theorem trace_pane (h : G.EndShore S B 5) (hc : G.Cubic) (r : G.Reached S B n)
    (p : (G.restrict B).Pane k v w) (hk : k ≤ 5) :
    ∃ e tags, Trace n k e tags ∧ ((G.restrict B).Circuit 5 v → Around n k e tags) := by
  obtain ⟨a,ha,hr⟩ := r
  obtain ⟨x,hx⟩ := h.exits hc p
  have wb (i : ℕ) (hi : i < k) := (mem_inter.mp (p.w_mem hi)).2
  have pair (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k) (hij : i < j)
      (s : ℕ) (hs : s ≤ extra v w i) (t : ℕ) (ht : t ≤ extra v w j) :=
    hr _ (wb i hi) _ ((hx i hi).1 s hs) _ (wb j hj) _ ((hx j hj).1 t ht)
      (.inl (fun e => hij.ne (p.w_inj (mem_range.mpr hi) (mem_range.mpr hj) e)))
  refine ⟨extra v w,fun i s => a (x i s),⟨?_,?_,?_,?_⟩,?_⟩
  · intro i _
    unfold extra
    split <;> decide
  · intro i hi s hs
    exact ha _ (mem_inter.mp ((hx i hi).1 s hs)).2
  · intro i hi he
    exact hr _ (wb i hi) _ ((hx i hi).1 0 (Nat.zero_le _)) _ (wb i hi) _
      ((hx i hi).1 1 he.ge) (.inr ((hx i hi).2 he)) 0
      ⟨fun _ => w i,rfl,rfl,fun _ _ => wb i hi,by intros; omega,by intros; omega⟩
  · intro i hi j hj hij s hs t ht
    exact pair i hi j hj hij s hs t ht _ (p.trail_line hi hj hij)
  · intro c i hi j hj hij s hs t ht
    exact pair i hi j hj hij s hs t ht _ (p.trail_wrap c hi hj hij (hj.trans_le hk))

theorem trace_window (h : G.EndShore S B 5) (hc : G.Cubic) (r : G.Reached S B n)
    (p : (G.restrict B).MarkWindow 5) : ∃ e tags, Trace n 5 e tags := by
  obtain ⟨v,w,p⟩ := p
  obtain ⟨e,tags,q,_⟩ := h.trace_pane hc r p le_rfl
  exact ⟨e,tags,q⟩

theorem trace_ring (h : G.EndShore S B 5) (hc : G.Cubic) (r : G.Reached S B n)
    (c : (G.restrict B).Circuit 5 v) (p : (G.restrict B).Pane 4 v w) :
    ∃ e tags, Trace n 4 e tags ∧ Around n 4 e tags := by
  obtain ⟨e,tags,q,f⟩ := h.trace_pane hc r p (by decide)
  exact ⟨e,tags,q,f c⟩

end Chroma.Frame.EndShore
end

/- EntrySurvey -/
section
namespace Chroma.Frame
open Finset Survey
variable {V : Type} [DecidableEq V]

def capture (a : V → Name) (g : ℕ → ℕ → V) : Columns := fun i j => a (g i j)

structure Tickets (G : Frame V) (S B : Finset V) (k : ℕ)
    (v w : ℕ → V) (g : ℕ → ℕ → V) : Prop where
  pane : (G.restrict B).Pane k v w
  hit : ∀ i < k, ∀ j ≤ Pane.extra v w i, g i j ∈ G.nb (w i) ∩ S
  ne : ∀ i < k, Pane.extra v w i = 1 → g i 0 ≠ g i 1

def Detailed (G : Frame V) (S B : Finset V) (a : V → Name)
    (K : Name → Prop) (P : Accept) (m : ℕ) : Prop :=
  (∀ u ∈ B, ∀ x ∈ G.nb u ∩ S, K (a x)) ∧
    ∀ {i j r tri}, G.PortsAt S B a i j r tri → r ≤ m+1 → (tri = true → r ≤ 4) → P i j r tri

end Chroma.Frame
end

/- CagePorts -/
section
namespace Chroma.Ten
open Finset Survey
variable {V : Type} [DecidableEq V]

def Tip (d j : ℕ) : Prop :=
  (d = 0 ∧ j = 0) ∨ (d = 1 ∧ j = 1) ∨ (d = 2 ∧ (j = 2 ∨ j = 3))

def code (j : ℕ) : Role :=
  if j = 0 then .low else if j = 1 then .mid else if j = 2 then .stem else .wing

def number (a : Name) : ℕ :=
  if a.kind = .low then 0 else if a.kind = .mid then 1 else if a.kind = .stem then 2 else 3

def Core.Known (P : Core) (a : Name) : Prop :=
  P.Port a.root ∧ ∃ j, Tip (P.depth a.root) j ∧ a.kind = code j

def Labeled (P : Core) (f : ℕ × ℕ → V) (a : V → Name) : Prop :=
  ∀ i < P.rows.length, ∀ j, Tip (P.depth i) j → a (f (i,j)) = ⟨i,code j⟩

def Visit (G : Frame V) (P : Core) (v : ℕ → V)
    (i j t : ℕ) (tri : Bool) : Prop :=
  ∃ w, Extra G P v i j t w ∧ (tri = true →
    ∃ k ≤ t, G.InTriangle (G.verts \ (range P.rows.length).image v) (w k))

end Chroma.Ten
end

/- FarWorld -/
section
namespace Chroma.Ten
open Finset Survey
variable {V : Type} [DecidableEq V]

def NoTouch (G : Frame V) : Prop :=
  ∀ k, 4 ≤ k → k ≤ 10 → ∀ v, G.Circuit k v → ¬ G.Touches k v

def Slow (G : Frame V) (m : ℕ) : Prop :=
  ∀ v, G.Circuit 10 v → ∀ i j t, G.HasEar 10 v i j t → m ≤ t

def banList : List (ℕ × ℕ) := [(4,1),(3,2),(5,2),(4,3),(2,3),(3,4),(1,4)]

def Bans (G : Frame V) (s : ℕ) : Prop :=
  ∀ v, G.Circuit 10 v → ∀ i j t, G.HasEar 10 v i j t → (arcGap 10 i j,t) ∉ banList.take s

def stageList : List (Core × ℕ) :=
  [(F1,0),(F2,1),(F3,2),(F4,3),(F5,3),(F6,4),(F7,4),(F7plus,4),
    (F8,5),(F9,6),(F10,7),(F10plus,7)]

def minEar (s : ℕ) := if s = 0 then 1 else if s ≤ 2 then 2 else if s ≤ 4 then 3 else 4

def terminal (f : ℕ × ℕ → V) (x : Name) := f (x.root, number x)

def Line (G : Frame V) (S : Finset V) (x y : V) (t : ℕ) (w : ℕ → V) : Prop :=
  w 0 = x ∧ w t = y ∧ (∀ i ≤ t, w i ∈ S) ∧
    (∀ i ≤ t, ∀ j ≤ t, w i = w j → i = j) ∧
    ∀ i < t, w (i+1) ∈ G.nb (w i)

def traffic (G : Frame V) (S : Finset V) (f : ℕ × ℕ → V) (m : ℕ) : Far.Rules where
  m := m
  Short a b r := ∃ t, G.TrailIn S (terminal f a) (terminal f b) t ∧ t+r+2 ≤ 10
  Ten a b r := ∃ t, G.TrailIn S (terminal f a) (terminal f b) t ∧ t+r+2 = 10
  Block a b r c d := ∃ t w, Line G S (terminal f a) (terminal f b) t w ∧
    t+r+2 = 10 ∧ ∃ i ≤ t, ∃ h, G.TrailIn S (terminal f c) (w i) h ∧ h+1+d < m

def skip (P : Core) (i : Name) : Prop :=
  P = F10plus ∧ i.root ∈ [5,6,8,9]

def PairTest (G : Frame V) (S B : Finset V) (a : V → Name) (P : Core) : Accept :=
  fun i j r tri => G.PortsAt S B a i j r tri ∧ r ≤ 8 ∧
    (tri = true → r ≤ 4 ∧ ¬ skip P i ∧ ¬ skip P j)

end Chroma.Ten
end

/- NearRow -/
section
namespace Chroma.Ten
open Finset Survey
variable {V : Type} [DecidableEq V]

def Aux (P : Core) (n : ℕ) : Prop :=
  (P = E9 ∧ n = 9) ∨ (P = T5 ∧ n = 10) ∨ (P = A27 ∧ n = 10)

def Token (P : Core) (i j t : ℕ) : Prop :=
  P = T5 ∧ t = 3 ∧ ((i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2))

def Align (G : Frame V) (P : Core) (n : ℕ) (v : ℕ → V) : Prop :=
  G.Copy P.rows v ∧ G.Near n v ∧ (G.turns n v).card = n-8

def Core.issue (P : Core) (G : Frame V) (v : ℕ → V) : Prop :=
  ∃ w, Extra G P v 2 4 3 w

def Matched (G : Frame V) (P : Core) (v : ℕ → V) : Prop :=
  Peace G P v ∨ (P = T5 ∧ P.issue G v)

def Neat (P : Core) (a b : Name) (r : ℕ) (tri : Bool) : Prop :=
  a = b ∧ a.kind ≠ .low ∧ tri = false ∧ (r % 2 = 1 ∨ r = 8) ∧
    ¬ (a.root = 11 ∧ r = 1 ∧ P ≠ E9)

def Desk (P : Core) (T : Survey.Contact.Table) : Prop :=
  (∀ a, P.Known a → ∃ i < T.n, T.read i = a) ∧
  (∀ i < T.n, P.Known (T.read i)) ∧
  (∀ i < T.n, ∀ j < T.n, ∀ r ≤ 8, ∀ tri,
    Neat P (T.read i) (T.read j) r tri → (T.row i r tri).testBit j = true)

def RowsFit (G : Frame V) (P : Core) (v : ℕ → V) (T : Survey.Contact.Table) : Prop :=
  ∀ i < T.n, ∀ j < T.n, ∀ r ≤ 8, ∀ tri : Bool, (tri = true → r ≤ 4) →
    let a := (T.read i).root
    let b := (T.read j).root
    a ≠ b → Visit G P v a b (P.depth a + P.depth b + 2 + r) tri →
      (T.row i r tri).testBit j = true

end Chroma.Ten
end

/- CoreModels -/
section
namespace Chroma.Ten
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {n s : ℕ} {v : ℕ → V}
    {P : Core} {S : Finset V} {f : ℕ × ℕ → V}

theorem soundF1 : F1.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem soundF2 : F2.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem soundF3 : F3.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem soundF4 : F4.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem soundF5 : F5.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem soundF6 : F6.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem soundF7 : F7.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem soundF7plus : F7plus.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem soundF8 : F8.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem soundF9 : F9.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem soundF10 : F10.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem soundF10plus : F10plus.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem soundE9 : E9.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem soundT5 : T5.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem soundA27 : A27.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem far_models (h : (P,s) ∈ stageList) : P.Sound ∧ P.Versatile := by
  simp only [stageList,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨soundF1,versatileF1 flexF1⟩
  · exact ⟨soundF2,versatileF2 flexF2⟩
  · exact ⟨soundF3,versatileF3 flexF3⟩
  · exact ⟨soundF4,versatileF4 flexF4⟩
  · exact ⟨soundF5,versatileF5 flexF5⟩
  · exact ⟨soundF6,versatileF6 flexF6⟩
  · exact ⟨soundF7,versatileF7 flexF7⟩
  · exact ⟨soundF7plus,versatileF7plus flexF7plus⟩
  · exact ⟨soundF8,versatileF8 flexF8⟩
  · exact ⟨soundF9,versatileF9 flexF9⟩
  · exact ⟨soundF10,versatileF10 flexF10⟩
  · exact ⟨soundF10plus,versatileF10plus flexF10plus⟩

theorem aux_models (h : Aux P n) : P.Sound ∧ P.Versatile ∧
    (∀ i < P.rows.length, P.depth i ≠ 2) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨soundE9,versatileE9 flexE9,by decide +kernel⟩
  · exact ⟨soundT5,versatileT5 flexT5,by decide +kernel⟩
  · exact ⟨soundA27,versatileA27 flexA27,by decide +kernel⟩

theorem Cage.end_cover (z : Cage G P S f) (H : G.LongStage)
    (hf : G.NoEvenBelow 10) (hp : P.Versatile) : ∃ B, G.EndShore S B 7 := by
  have pos : 0 < S.card := by
    rw [z.cover]
    refine card_pos.mpr ⟨f (0,0),mem_image_of_mem _ ?_⟩
    have h := z.sound.live
    have hw : 0 < P.width 0 := by unfold Core.width; split_ifs <;> decide
    simp [Core.cells,h,hw]
  exact H.end_shore z.sub pos (fun he => H.least.bad (z.fill H.cubic hp he).paint) hf (by decide)

end Chroma.Ten
end

/- OctPacket -/
section
namespace Chroma.Oct
open Finset

/-- Boundary modes 0,1,2 are respectively I,G,A. Mode 3 is interior.
4 is a root with exactly one infinite coordinate. The two orientations
of this last option are modes 5 and 6. -/
structure Packet where
  rows : Table
  modes : List ℕ
  deriving DecidableEq, Repr

def Packet.mode (H : Packet) (i : ℕ) := H.modes.getD i 3

def admits (m : ℕ) (a b : Hue) : Prop :=
  match m with
  | 0 => a ≠ topHue ∧ b = topHue
  | 1 => a ≠ b ∧ a ≠ topHue ∧ b ≠ topHue
  | 2 => a ≠ b
  | 4 => a ≠ b ∧ (a = topHue ∨ b = topHue)
  | 5 => a = topHue ∧ b ≠ topHue
  | 6 => a ≠ topHue ∧ b = topHue
  | _ => False

structure Packet.Sound (H : Packet) : Prop where
  wf : WellFormed H.rows
  sizes : ∀ i < H.rows.length,
    let n := (typed H.rows i).card
    (H.mode i = 3 ∧ n = 3) ∨
    (H.mode i = 0 ∧ (n = 1 ∨ n = 2)) ∨ (H.mode i < 7 ∧ H.mode i ≠ 3 ∧ n = 2)

def Packet.Wins (H : Packet) : Prop :=
  ∀ a b : ℕ → Hue, (∀ i < H.rows.length, H.mode i ≠ 3 → admits (H.mode i) (a i) (b i)) →
    ∃ c : ℕ → Hue, LegalOn H.rows c ∧ ∀ i < H.rows.length, H.mode i ≠ 3 →
      (if H.mode i = 0 then c i = topHue else c i ≠ a i ∧ c i ≠ b i) ∧
      (if (typed H.rows i).card = 1 then a i ∉ (typed H.rows i).image c
       else (insert (a i) ((typed H.rows i).image c)).card = 2)

def Packet.Moves (H : Packet) (i : ℕ) : Prop :=
  i < H.rows.length ∧ H.mode i ≠ 0 ∧ H.mode i ≠ 3

variable {V : Type} [DecidableEq V]

def Separate (G : Frame V) (H : Packet) (f : ℕ → V) (S : Finset V) : Prop :=
  ∀ i, H.Moves i → ∀ j, H.Moves j → ∀ x ∈ G.nb (f i) \ S, x ∈ G.nb (f j) → i = j

def Calm (H : Packet) : Prop :=
  ∀ i < H.rows.length, H.mode i ∈ [0,1,2,3]

def Focus (H : Packet) (k : ℕ) : Prop :=
  H.Moves k ∧ H.mode k ∈ [2,4] ∧ ∀ i < H.rows.length, i ≠ k → H.mode i ∈ [0,1,2,3]

end Chroma.Oct
end

/- OctOptions -/
section
/-! At one freely chosen port, identify pairs up to permutations of the
three finite colours. All remaining ports keep their full set of inputs. -/
namespace Chroma.Oct.Ink
open Finset

def ports (H : Packet) : List ℕ :=
  (List.range H.rows.length).filter fun i => H.mode i != 3

theorem mem_ports {H : Packet} {i : ℕ} :
    i ∈ ports H ↔ i < H.rows.length ∧ H.mode i ≠ 3 := by
  simp [ports]

def states : ℕ → List (Hue × Hue)
  | 0 | 6 => [(0,3),(1,3),(2,3)]
  | 1 => [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]
  | 2 => [(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(2,0),(2,1),(2,3),(3,0),(3,1),(3,2)]
  | 4 => [(0,3),(1,3),(2,3),(3,0),(3,1),(3,2)]
  | 5 => [(3,0),(3,1),(3,2)]
  | _ => []

def named (p : Hue × Hue) : Bool :=
  p == (0,1) || p == (0,3) || p == (3,0)

def choices (H : Packet) (anchor i : ℕ) : List (Hue × Hue) :=
  let t := states (H.mode i)
  bif i == anchor then t.filter named else t

private theorem states_complete (m : ℕ) :
    ∀ a b, admits m a b → (a,b) ∈ states m := by
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
    simp only [admits,states]; decide +kernel
  | _+7 => exact fun _ _ h => False.elim h

private theorem pair_ne {m : ℕ} {a b : Hue} (h : admits m a b) : a ≠ b := by
  unfold admits at h
  split at h <;> grind

private theorem pair_map {m : ℕ} {a b : Hue} (h : admits m a b) {e : Equiv.Perm Hue}
    (ht : e topHue = topHue) : admits m (e a) (e b) := by
  have fixed (x : Hue) : e x = topHue ↔ x = topHue := by
    rw [← e.injective.eq_iff (a := x) (b := topHue),ht]
  unfold admits at h ⊢
  match m with
  | 0 | 1 | 2 | 4 | 5 | 6 => simpa only [fixed,Ne,e.injective.eq_iff] using h
  | 3 | _+7 => exact False.elim h

private theorem name_pair {a b : Hue} (h : a ≠ b) :
    ∃ e : Equiv.Perm Hue, e topHue = topHue ∧ named (e a,e b) = true := by
  by_cases ha : a = topHue
  · subst a
    let e := Equiv.swap b (0 : Hue)
    have ht : e topHue = topHue := Equiv.swap_apply_of_ne_of_ne h (by decide)
    refine ⟨e,ht,?_⟩
    rw [ht,show e b = 0 from Equiv.swap_apply_left ..]
    decide
  by_cases hb : b = topHue
  · subst b
    let e := Equiv.swap a (0 : Hue)
    have ht : e topHue = topHue := Equiv.swap_apply_of_ne_of_ne h.symm (by decide)
    refine ⟨e,ht,?_⟩
    rw [ht,show e a = 0 from Equiv.swap_apply_left ..]
    decide
  obtain ⟨e,ht,hx,hy⟩ := move_finite_pair ha hb (by decide : (0 : Hue) ≠ topHue)
    (by decide : (1 : Hue) ≠ topHue) h (by decide)
  exact ⟨e,ht,by rw [hx,hy]; decide⟩

def accepts (m : ℕ) (s : Finset ℕ) (c : ℕ → Hue) (i : ℕ) (a b : Hue) : Prop :=
  (if m = 0 then c i = topHue else c i ≠ a ∧ c i ≠ b) ∧
  (if s.card = 1 then a ∉ s.image c else (insert a (s.image c)).card = 2)

private theorem map_mem (e : Equiv.Perm Hue) (x : Hue) (s : Finset Hue) :
    e x ∈ s.image e ↔ x ∈ s := by
  simp only [mem_image,e.injective.eq_iff,exists_eq_right]

private theorem map_legal {s : Table} {c : ℕ → Hue} (h : LegalOn s c) (e : Equiv.Perm Hue) :
    LegalOn s (e ∘ c) := by
  intro i hi
  rw [← image_image,card_image_of_injective _ e.injective,Function.comp_apply,
    map_mem]
  exact h i hi

private theorem map_accepted {m i : ℕ} {s : Finset ℕ} {c : ℕ → Hue} {a b : Hue}
    (h : accepts m s c i a b) {e : Equiv.Perm Hue} (ht : e topHue = topHue) :
    accepts m s (e ∘ c) i (e a) (e b) := by
  unfold accepts at h ⊢
  constructor
  · by_cases hm : m = 0
    · rw [ite_eq_left hm,Function.comp_apply,ite_eq_left hm |>.mp h.1,ht]
    simpa only [ite_eq_right hm,Function.comp_apply,Ne,e.injective.eq_iff] using h.1
  rw [← image_image,← image_insert,card_image_of_injective _ e.injective,
    map_mem]
  exact h.2

theorem of_choices {H : Packet} {anchor : ℕ}
    (h : ∀ a b : ℕ → Hue, (∀ i ∈ ports H, (a i,b i) ∈ choices H anchor i) →
      ∃ c : ℕ → Hue, LegalOn H.rows c ∧ ∀ i ∈ ports H,
        accepts (H.mode i) (typed H.rows i) c i (a i) (b i)) : H.Wins := by
  intro a b ha
  have norm : ∃ e : Equiv.Perm Hue, e topHue = topHue ∧
      (anchor ∈ ports H → named (e (a anchor),e (b anchor)) = true) := by
    by_cases hx : anchor ∈ ports H
    · obtain ⟨hl,hd⟩ := mem_ports.mp hx
      obtain ⟨e,ht,he⟩ := name_pair (pair_ne (ha _ hl hd))
      exact ⟨e,ht,fun _ => he⟩
    exact ⟨Equiv.refl _,rfl,fun hi => False.elim (hx hi)⟩
  obtain ⟨e,ht,hn⟩ := norm
  have hc (i : ℕ) (hi : i ∈ ports H) : (e (a i),e (b i)) ∈ choices H anchor i := by
    obtain ⟨hl,hm⟩ := mem_ports.mp hi
    have hu := states_complete _ _ _ (pair_map (ha _ hl hm) ht)
    by_cases hh : i = anchor
    · subst i
      simp only [choices,beq_self_eq_true,Bool.cond_true,List.mem_filter]
      exact ⟨hu,hn hi⟩
    simpa [choices,hh] using hu
  obtain ⟨c,hl,hr⟩ := h (e ∘ a) (e ∘ b) hc
  refine ⟨_,map_legal hl e.symm,fun i hi hd => ?_⟩
  have hs : e.symm topHue = topHue := (e.symm_apply_eq).mpr ht.symm
  simpa only [accepts,Function.comp_apply,Equiv.symm_apply_apply] using
    map_accepted (hr i (mem_ports.mpr ⟨hi,hd⟩)) hs

end Chroma.Oct.Ink
end

/- OctTensor -/
section
/-! A block has one bit for each proposed colouring. Consecutive blocks run
through all combinations of boundary states in mixed radix order. -/
namespace Chroma.Oct.Tensor

def ones (w : ℕ) := (1 <<< w) - 1

theorem ones_bit (w i : ℕ) : (ones w).testBit i = decide (i < w) := by
  rw [ones,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]

/-- A one at the first bit of each block. -/
def marks (w n : ℕ) := ones (w*n) / ones w

private theorem marks_succ {w : ℕ} (hw : 0 < w) (n : ℕ) :
    marks w (n+1) = 2^w * marks w n + 1 := by
  have hp : 0 < ones w := by
    rw [ones,Nat.one_shiftLeft]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    omega
  have step {r m : ℕ} (h : r * ones w = ones (w*m)) :
      ones (w*(m+1)) = (2^w * r + 1) * ones w := by
    rw [add_mul,one_mul,mul_assoc,h,Nat.mul_succ,Nat.add_comm (w*m)]
    simp only [ones,Nat.one_shiftLeft,pow_add,Nat.mul_sub_left_distrib,Nat.mul_one]
    have := Nat.le_mul_of_pos_right (2^w) (Nat.two_pow_pos (w*m))
    have := Nat.two_pow_pos w
    omega
  have hd : marks w n * ones w = ones (w*n) := by
    induction n with
    | zero => simp [marks,ones]
    | succ m ih =>
      exact (congrArg (· * ones w) (Nat.div_eq_of_eq_mul_left hp (step ih))).trans (step ih).symm
  exact Nat.div_eq_of_eq_mul_left hp (step hd)

def repeatRow (w n x : ℕ) := marks w n * (x % (1 <<< w))

private theorem repeat_bit {w n j i : ℕ} (hi : i < w) (hj : j < n) (x : ℕ) :
    (repeatRow w n x).testBit (i + w*j) = x.testBit i := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [repeatRow,Nat.one_shiftLeft,marks_succ (by omega),add_mul,mul_assoc,one_mul,
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
    cases j with
    | zero => simp [hi,Nat.testBit_mod_two_pow]
    | succ j =>
      rw [Nat.mul_succ,← Nat.add_assoc,ite_eq_right (by omega),Nat.add_sub_cancel]
      simpa only [repeatRow,Nat.one_shiftLeft] using ih (Nat.lt_of_succ_lt_succ hj)

private theorem marks_bit {w n j : ℕ} (hw : 0 < w) (hj : j < n) :
    (marks w n).testBit (w*j) = true := by
  have h := repeat_bit hw hj 1
  have p : 1 < 2 ^ w := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    omega
  simpa only [repeatRow,Nat.one_shiftLeft,Nat.mod_eq_of_lt p,mul_one,zero_add,show (1 : ℕ).testBit 0 = true by decide] using h

variable {α : Type}

def column (w n rest : ℕ) (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a::as => (repeatRow w n (f a) &&& rest &&& ones (w*n)) |||
      (column w n rest f as <<< (w*n))

private theorem column_bit {w n rest i j d : ℕ} {as : List α} {a : α}
    {f : α → ℕ} (hi : i < w) (hj : j < n) (hd : as[d]? = some a)
    (h : (column w n rest f as).testBit (i + w*j + w*n*d) = true) :
    rest.testBit (i + w*j) = true ∧ (f a).testBit i = true := by
  have hl : i + w*j < w*n := by
    have := Nat.mul_le_mul_left w hj
    rw [Nat.mul_succ] at this
    omega
  induction as generalizing d with
  | nil => simp at hd
  | cons b bs ih =>
    simp only [column,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,ones_bit,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    cases d with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hd
      subst b
      simp only [Nat.mul_zero,Nat.add_zero,not_le.mpr hl,false_and,or_false,
        repeat_bit hi hj] at h
      exact ⟨h.1.2,h.1.1⟩
    | succ d =>
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_sub_cancel] at h
      exact ih hd (h.resolve_left (by omega)).2

def span (options : ℕ → List α) : List ℕ → ℕ
  | [] => 1
  | i::is => span options is * (options i).length

def grid (w base : ℕ) (options : ℕ → List α) (f : ℕ → α → ℕ) : List ℕ → ℕ
  | [] => base
  | i::is => column w (span options is) (grid w base options f is) (f i) (options i)

private theorem locate {options : ℕ → List α} {p : List ℕ} {a : ℕ → α}
    (ha : ∀ i ∈ p, a i ∈ options i) :
    ∃ j < span options p, ∀ w base f i, i < w →
      (grid w base options f p).testBit (i + w*j) = true →
      base.testBit i = true ∧ ∀ x ∈ p, (f x (a x)).testBit i = true := by
  induction p with
  | nil => exact ⟨0,Nat.zero_lt_one,by simp [grid]⟩
  | cons x p ih =>
    obtain ⟨j,hj,hu⟩ := ih (fun i hi => ha i (List.mem_cons_of_mem _ hi))
    obtain ⟨d,hd⟩ := List.mem_iff_getElem?.mp (ha x (List.mem_cons_self ..))
    have dl : d < (options x).length := (List.getElem?_eq_some_iff.mp hd).choose
    refine ⟨j + span options p*d,?_,fun w base f i hi h => ?_⟩
    · rw [span]
      have := Nat.mul_le_mul_left (span options p) dl
      rw [Nat.mul_succ] at this
      omega
    rw [grid,Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc] at h
    obtain ⟨hs,hx⟩ := column_bit hi hj hd h
    obtain ⟨hb,hp⟩ := hu w base f i hi hs
    refine ⟨hb,fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hx
    exact hp _ hy

/-- Reduce a block of length 2^k by successive binary disjunctions. -/
def gather (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 =>
    let t := gather x k
    t ||| (t >>> (1 <<< k))

private theorem gather_bit {x k r : ℕ} (h : (gather x k).testBit r = true) :
    ∃ i < 2^k, x.testBit (i+r) = true := by
  induction k generalizing r with
  | zero => exact ⟨0,Nat.zero_lt_one,by simpa [gather] using h⟩
  | succ k ih =>
    simp only [gather,Nat.one_shiftLeft,Nat.testBit_or,Bool.or_eq_true,
      Nat.testBit_shiftRight] at h
    rw [pow_succ]
    rcases h with h|h <;> obtain ⟨i,hi,he⟩ := ih h
    · exact ⟨i,by omega,he⟩
    exact ⟨i + 2^k,by omega,by rwa [Nat.add_assoc]⟩

def covers (k base : ℕ) (options : ℕ → List α) (f : ℕ → α → ℕ) (p : List ℕ) : Bool :=
  let w := 1 <<< k
  let starts := marks w (span options p)
  starts &&& gather (grid w base options f p) k == starts

theorem covered {k base : ℕ} {options : ℕ → List α} {f : ℕ → α → ℕ} {p : List ℕ}
    {a : ℕ → α} (h : covers k base options f p = true) (ha : ∀ i ∈ p, a i ∈ options i) :
    ∃ i < 2^k, base.testBit i = true ∧ ∀ x ∈ p, (f x (a x)).testBit i = true := by
  obtain ⟨j,hj,hu⟩ := locate ha
  simp only [covers,Nat.one_shiftLeft,beq_iff_eq] at h
  have ht := marks_bit (Nat.two_pow_pos k) hj
  have he := congrArg (fun z : ℕ => z.testBit (2^k*j)) h
  simp only [Nat.testBit_and,ht,Bool.true_and] at he
  obtain ⟨i,hi,hg⟩ := gather_bit he
  exact ⟨i,hi,hu _ _ _ _ hi hg⟩

end Chroma.Oct.Tensor
end

/- OctSheet -/
section
namespace Chroma.Oct
open Ten

structure Sheet where
  core : Core
  rows : Table
  chart : List (ℕ × ℕ)
  deriving DecidableEq, Repr

def sheet : ℕ → Sheet
  | 0 => ⟨⟨[[2,4,5],[3,4,6],[0,5,7],[1,6,8],[0,1],[0,2],[1,3],[2,8],[3,7]],[3,3,3,3,0,0,0,0,1]⟩,
    [[2,4,5],[3,4,6],[0,5,7],[1,6,8],[0,1],[0,2],[1,3],[2,8],[3,7,9],[8]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(8,1)]⟩
  | 1 => ⟨⟨[[1,2,3],[0,2,4],[0,1,8],[0,5,9],[1,10,11],[3,12,13],[7,9,10],[6,8,14],[2,7],[3,6],[4,6],[4,12],[5,11],[5,14],[7,13]],[3,3,3,3,3,3,3,3,0,0,0,1,0,1,0]⟩,
    [[1,2,3],[0,2,4],[0,1,8],[0,5,9],[1,10,11],[3,12,13],[7,9,10],[6,8,14],[2,7],[3,6],[4,6],[4,12,15],[5,11],[5,14,16],[7,13],[11],[13]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(11,1),(13,1)]⟩
  | 2 => ⟨⟨[[1,2,3],[0,2,4],[0,1,11],[0,5,8],[1,6,9],[3,10,12],[4,10,13],[8,9,14],[3,7],[4,7],[5,6],[2,14],[5,13],[6,12],[7,11]],[3,3,3,3,3,3,3,3,0,0,0,0,0,1,1]⟩,
    [[1,2,3],[0,2,4],[0,1,11],[0,5,8],[1,6,9],[3,10,12],[4,10,13],[8,9,14],[3,7],[4,7],[5,6],[2,14],[5,13],[6,12,15],[7,11,16],[13],[14]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(13,1),(14,1)]⟩
  | 3 => ⟨⟨[[1,2,3],[0,2,4],[0,1,8],[0,6,9],[1,7,10],[6,7,11],[3,5],[4,5],[2,11],[3,12],[4,12],[5,8],[9,10]],[3,3,3,3,3,3,0,0,0,1,1,1,0]⟩,
    [[1,2,3],[0,2,4],[0,1,8],[0,6,9],[1,7,10],[6,7,11],[3,5],[4,5],[2,11],[3,12,13],[4,12,14],[5,8,15],[9,10],[9],[10],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(9,1),(10,1),(11,1)]⟩
  | 4 => ⟨⟨[[1,2,3],[0,3,8],[0,4,9],[0,1,12],[2,5,10],[4,10,11],[7,8,11],[6,9,13],[1,6],[2,7],[4,5],[5,6],[3,13],[7,12]],[3,3,3,3,3,3,3,3,0,0,0,0,1,0]⟩,
    [[1,2,3],[0,3,8],[0,4,9],[0,1,12],[2,5,10],[4,10,11],[7,8,11],[6,9,13],[1,6],[2,7],[4,5],[5,6],[3,13,14],[7,12],[12]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(12,1)]⟩
  | 5 => ⟨⟨[[1,2,5],[0,2,8],[0,1,12],[4,6,9],[3,7,8],[0,10,11],[3,9,10],[4,11,13],[1,4],[3,6],[5,6],[5,7],[2,13],[7,12]],[3,3,3,3,3,3,3,3,1,0,0,0,0,1]⟩,
    [[1,2,5],[0,2,8],[0,1,12],[4,6,9],[3,7,8],[0,10,11],[3,9,10],[4,11,13],[1,4,14],[3,6],[5,6],[5,7],[2,13],[7,12,15],[8],[13]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(8,1),(13,1)]⟩
  | 6 => ⟨⟨[[1,2,3],[0,2,4],[0,1,8],[0,9,11],[1,10,13],[6,8,12],[5,9,10],[11,12,14],[2,5],[3,6],[4,6],[3,7],[5,7],[4,14],[7,13]],[3,3,3,3,3,3,3,3,0,0,0,1,0,1,0]⟩,
    [[1,2,3],[0,2,4],[0,1,8],[0,9,11],[1,10,13],[6,8,12],[5,9,10],[11,12,14],[2,5],[3,6],[4,6],[3,7,15],[5,7],[4,14,16],[7,13],[11],[13]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(11,1),(13,1)]⟩
  | 7 => ⟨⟨[[1,2,3],[0,2,6],[0,1,8],[0,7,10],[5,6,11],[4,7,9],[1,4],[3,5],[2,9],[5,8],[3,12],[4,12],[10,11]],[3,3,3,3,3,3,0,0,1,0,1,0,1]⟩,
    [[1,2,3],[0,2,6],[0,1,8],[0,7,10],[5,6,11],[4,7,9],[1,4],[3,5],[2,9,13],[5,8],[3,12,14],[4,12],[10,11,15],[8],[10],[12]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(8,1),(10,1),(12,1)]⟩
  | 8 => ⟨⟨[[1,2,3],[0,2,5],[0,1,11],[0,4,9],[3,6,8],[1,10,12],[4,8,13],[9,10,14],[4,6],[3,7],[5,7],[2,14],[5,13],[6,12],[7,11]],[3,3,3,3,3,3,3,3,0,0,0,0,1,0,1]⟩,
    [[1,2,3],[0,2,5],[0,1,11],[0,4,9],[3,6,8],[1,10,12],[4,8,13],[9,10,14],[4,6],[3,7],[5,7],[2,14],[5,13,15],[6,12],[7,11,16],[12],[14]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(12,1),(14,1)]⟩
  | 9 => ⟨⟨[[1,2,3],[0,3,8],[0,4,9],[0,1,11],[2,5,10],[4,10,12],[7,9,13],[6,8,14],[1,7],[2,6],[4,5],[3,13],[5,14],[6,11],[7,12]],[3,3,3,3,3,3,3,3,0,0,0,1,0,0,1]⟩,
    [[1,2,3],[0,3,8],[0,4,9],[0,1,11],[2,5,10],[4,10,12],[7,9,13],[6,8,14],[1,7],[2,6],[4,5],[3,13,15],[5,14],[6,11],[7,12,16],[11],[14]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(11,1),(14,1)]⟩
  | 10 => ⟨⟨[[1,2,3],[0,2,7],[0,1,8],[0,4,6],[3,9,10],[6,11,12],[3,5],[1,11],[2,12],[4,10],[4,9],[5,7],[5,8]],[3,3,3,3,3,3,0,0,1,0,1,1,0]⟩,
    [[1,2,3],[0,2,7],[0,1,8],[0,4,6],[3,9,10],[6,11,12],[3,5],[1,11],[2,12,13],[4,10],[4,9,14],[5,7,15],[5,8],[8],[10],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(8,1),(10,1),(11,1)]⟩
  | 11 => ⟨⟨[[1,2,4],[0,2,5],[0,1,6],[7,8,9],[0,7],[1,8],[2,9],[3,4],[3,5],[3,6]],[3,3,3,3,0,1,2,1,0,0]⟩,
    [[1,2,4],[0,2,5],[0,1,6],[7,8,9],[0,7],[1,8,10],[2,9,11],[3,4,14],[3,5],[3,6],[5],[6,12,13],[11],[11],[7]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(5,1),(6,1),(6,2),(6,3),(7,1)]⟩
  | 12 => ⟨⟨[[1,2,4],[0,4,6],[0,5,7],[5,8,9],[0,1],[2,3],[1,8],[2,9],[3,6],[3,7]],[3,3,3,3,0,0,0,1,1,0]⟩,
    [[1,2,4],[0,4,6],[0,5,7],[5,8,9],[0,1],[2,3],[1,8],[2,9,10],[3,6,11],[3,7],[7],[8]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(7,1),(8,1)]⟩
  | 13 => ⟨⟨[[1,4,5],[0,4,6],[5,7,8],[6,7,9],[0,1],[0,2],[1,3],[2,3],[2,9],[3,8]],[3,3,3,3,0,0,1,0,1,0]⟩,
    [[1,4,5],[0,4,6],[5,7,8],[6,7,9],[0,1],[0,2],[1,3,10],[2,3],[2,9,11],[3,8],[6],[8]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(6,1),(8,1)]⟩
  | 14 => ⟨⟨[[1,2,5],[0,3,9],[0,6,11],[1,4,8],[3,7,8],[0,10,12],[2,9,13],[4,10,14],[3,4],[1,6],[5,7],[2,12],[5,11],[6,14],[7,13]],[3,3,3,3,3,3,3,3,0,0,0,0,1,0,1]⟩,
    [[1,2,5],[0,3,9],[0,6,11],[1,4,8],[3,7,8],[0,10,12],[2,9,13],[4,10,14],[3,4],[1,6],[5,7],[2,12],[5,11,15],[6,14],[7,13,16],[12],[14]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(12,1),(14,1)]⟩
  | 15 => ⟨⟨[[1,3,4],[0,2,7],[1,5,6],[0,8,9],[0,10,11],[2,6,12],[2,5],[1,8],[3,7],[3,10],[4,9],[4,12],[5,11]],[3,3,3,3,3,3,0,0,1,0,1,0,1]⟩,
    [[1,3,4],[0,2,7],[1,5,6],[0,8,9],[0,10,11],[2,6,12],[2,5],[1,8],[3,7,13],[3,10],[4,9,14],[4,12],[5,11,15],[8],[10],[12]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(8,1),(10,1),(12,1)]⟩
  | 16 => ⟨⟨[[1,2,8],[0,4,9],[0,3,10],[2,9,13],[1,11,14],[6,8,12],[5,11,12],[10,13,14],[0,5],[1,3],[2,7],[4,6],[5,6],[3,7],[4,7]],[3,3,3,3,3,3,3,3,0,1,0,0,0,0,1]⟩,
    [[1,2,8],[0,4,9],[0,3,10],[2,9,13],[1,11,14],[6,8,12],[5,11,12],[10,13,14],[0,5],[1,3,15],[2,7],[4,6],[5,6],[3,7],[4,7,16],[9],[14]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(9,1),(14,1)]⟩
  | 17 => ⟨⟨[[1,2,10],[0,3,9],[0,4,8],[1,5,11],[2,8,12],[3,12,13],[9,11,14],[10,13,14],[2,4],[1,6],[0,7],[3,6],[4,5],[5,7],[6,7]],[3,3,3,3,3,3,3,3,0,1,1,0,0,0,0]⟩,
    [[1,2,10],[0,3,9],[0,4,8],[1,5,11],[2,8,12],[3,12,13],[9,11,14],[10,13,14],[2,4],[1,6,15],[0,7,16],[3,6],[4,5],[5,7],[6,7],[9],[10]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(9,1),(10,1)]⟩
  | 18 => ⟨⟨[[1,4,5],[0,4,6],[3,5,8],[2,7,9],[0,1],[0,2],[1,7],[3,6],[2,10],[3,10],[8,9]],[3,3,3,3,0,1,0,1,1,0,1]⟩,
    [[1,4,5],[0,4,6],[3,5,8],[2,7,9],[0,1],[0,2,11],[1,7],[3,6,12],[2,10,13],[3,10],[8,9,14],[5],[7],[8],[10]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(5,1),(7,1),(8,1),(10,1)]⟩
  | 19 => ⟨⟨[[1,2,10],[0,3,6],[0,4,7],[1,6,8],[2,7,9],[8,9,11],[1,3],[2,4],[3,5],[4,5],[0,11],[5,10]],[3,3,3,3,3,3,0,0,0,0,0,1]⟩,
    [[1,2,10],[0,3,6],[0,4,7],[1,6,8],[2,7,9],[8,9,11],[1,3],[2,4],[3,5],[4,5],[0,11],[5,10,12],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(11,1)]⟩
  | 20 => ⟨⟨[[1,2,8],[0,3,6],[0,4,7],[1,6,9],[2,7,10],[8,11,12],[1,3],[2,4],[0,5],[3,11],[4,12],[5,9],[5,10]],[3,3,3,3,3,3,0,0,1,0,0,1,1]⟩,
    [[1,2,8],[0,3,6],[0,4,7],[1,6,9],[2,7,10],[8,11,12],[1,3],[2,4],[0,5,13],[3,11],[4,12],[5,9,14],[5,10,15],[8],[11],[12]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(8,1),(11,1),(12,1)]⟩
  | 21 => ⟨⟨[[1,2,9],[0,3,6],[0,4,7],[1,6,8],[2,7,10],[8,11,12],[1,3],[2,4],[3,5],[0,11],[4,12],[5,9],[5,10]],[3,3,3,3,3,3,0,1,0,1,0,0,1]⟩,
    [[1,2,9],[0,3,6],[0,4,7],[1,6,8],[2,7,10],[8,11,12],[1,3],[2,4,13],[3,5],[0,11,14],[4,12],[5,9],[5,10,15],[7],[9],[12]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(7,1),(9,1),(12,1)]⟩
  | 22 => ⟨⟨[[1,2,3],[0,2,9],[0,1,10],[0,4,13],[3,5,8],[4,8,11],[9,11,12],[10,12,14],[4,5],[1,6],[2,7],[5,6],[6,7],[3,14],[7,13]],[3,3,3,3,3,3,3,3,0,0,0,0,1,1,0]⟩,
    [[1,2,3],[0,2,9],[0,1,10],[0,4,13],[3,5,8],[4,8,11],[9,11,12],[10,12,14],[4,5],[1,6],[2,7],[5,6],[6,7,15],[3,14,16],[7,13],[12],[13]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(12,1),(13,1)]⟩
  | 23 => ⟨⟨[[1,2,3],[0,3,9],[0,4,10],[0,1,13],[2,5,8],[4,8,11],[9,11,12],[10,12,14],[4,5],[1,6],[2,7],[5,6],[6,7],[3,14],[7,13]],[3,3,3,3,3,3,3,3,0,1,0,0,0,0,1]⟩,
    [[1,2,3],[0,3,9],[0,4,10],[0,1,13],[2,5,8],[4,8,11],[9,11,12],[10,12,14],[4,5],[1,6,15],[2,7],[5,6],[6,7],[3,14],[7,13,16],[9],[14]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(9,1),(14,1)]⟩
  | 24 => ⟨⟨[[1,2,3],[0,3,10],[0,7,13],[0,1,15],[5,6,10],[4,6,11],[4,5,14],[2,8,12],[7,11,12],[13,14,16],[1,4],[5,8],[7,8],[2,9],[6,9],[3,16],[9,15]],[3,3,3,3,3,3,3,3,3,3,0,0,0,0,1,0,1]⟩,
    [[1,2,3],[0,3,10],[0,7,13],[0,1,15],[5,6,10],[4,6,11],[4,5,14],[2,8,12],[7,11,12],[13,14,16],[1,4],[5,8],[7,8],[2,9],[6,9,17],[3,16],[9,15,18],[14],[16]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(14,1),(16,1)]⟩
  | 25 => ⟨⟨[[1,2,4],[0,3,5],[0,4,8],[1,6,7],[0,2],[1,9],[3,7],[3,6],[2,10],[5,10],[8,9]],[3,3,3,3,1,0,0,1,0,1,1]⟩,
    [[1,2,4],[0,3,5],[0,4,8],[1,6,7],[0,2,11],[1,9],[3,7],[3,6,12],[2,10],[5,10,13],[8,9,14],[4],[7],[9],[10]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(4,1),(7,1),(9,1),(10,1)]⟩
  | 26 => ⟨⟨[[2,4,6],[3,5,7],[0,6,8],[1,7,9],[0,9,10],[1,8,11],[0,2],[1,3],[2,5],[3,4],[4,11],[5,10]],[3,3,3,3,3,3,0,0,0,0,0,1]⟩,
    [[2,4,6],[3,5,7],[0,6,8],[1,7,9],[0,9,10],[1,8,11],[0,2],[1,3],[2,5],[3,4],[4,11],[5,10,12],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(11,1)]⟩
  | 27 => ⟨⟨[[1,2,3],[0,4,6],[0,7,9],[0,10,11],[1,6,8],[7,8,12],[1,4],[2,5],[4,5],[2,10],[3,9],[3,12],[5,11]],[3,3,3,3,3,3,0,1,0,1,0,1,0]⟩,
    [[1,2,3],[0,4,6],[0,7,9],[0,10,11],[1,6,8],[7,8,12],[1,4],[2,5,13],[4,5],[2,10,14],[3,9],[3,12,15],[5,11],[7],[9],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(7,1),(9,1),(11,1)]⟩
  | 28 => ⟨⟨[[1,2,6],[0,3,9],[0,6,7],[1,8,10],[5,7,11],[4,8,12],[0,2],[2,4],[3,5],[1,11],[3,12],[4,9],[5,10]],[3,3,3,3,3,3,0,0,0,1,1,0,0]⟩,
    [[1,2,6],[0,3,9],[0,6,7],[1,8,10],[5,7,11],[4,8,12],[0,2],[2,4],[3,5],[1,11,13],[3,12,14],[4,9],[5,10],[9],[10]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(9,1),(10,1)]⟩
  | 29 => ⟨⟨[[1,2,8],[0,3,9],[0,4,10],[1,9,11],[2,12,13],[6,8,14],[5,11,12],[10,13,14],[0,5],[1,3],[2,7],[3,6],[4,6],[4,7],[5,7]],[3,3,3,3,3,3,3,3,0,0,1,0,0,0,0]⟩,
    [[1,2,8],[0,3,9],[0,4,10],[1,9,11],[2,12,13],[6,8,14],[5,11,12],[10,13,14],[0,5],[1,3],[2,7,15],[3,6],[4,6],[4,7],[5,7],[10]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(10,1)]⟩
  | 30 => ⟨⟨[[1,2,4],[0,4,5],[0,6,7],[5,8,9],[0,1],[1,3],[2,8],[2,10],[3,6],[3,10],[7,9]],[3,3,3,3,0,0,1,1,1,0,1]⟩,
    [[1,2,4],[0,4,5],[0,6,7],[5,8,9],[0,1],[1,3],[2,8,11],[2,10,12],[3,6,13],[3,10],[7,9,14],[6],[7],[8],[10]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(6,1),(7,1),(8,1),(10,1)]⟩
  | 31 => ⟨⟨[[1,2,3],[0,2,6],[0,1,7],[0,9,10],[6,8,11],[7,8,12],[1,4],[2,5],[4,5],[3,11],[3,12],[4,9],[5,10]],[3,3,3,3,3,3,0,1,0,0,1,1,0]⟩,
    [[1,2,3],[0,2,6],[0,1,7],[0,9,10],[6,8,11],[7,8,12],[1,4],[2,5,13],[4,5],[3,11],[3,12,14],[4,9,15],[5,10],[7],[10],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(7,1),(10,1),(11,1)]⟩
  | 32 => ⟨⟨[[1,2,6],[0,2,8],[0,1,9],[4,5,8],[3,5,10],[3,4,11],[0,12,13],[9,10,14],[1,3],[2,7],[4,7],[5,12],[6,11],[6,14],[7,13]],[3,3,3,3,3,3,3,3,0,0,1,1,0,1,0]⟩,
    [[1,2,6],[0,2,8],[0,1,9],[4,5,8],[3,5,10],[3,4,11],[0,12,13],[9,10,14],[1,3],[2,7],[4,7,15],[5,12,16],[6,11],[6,14,17],[7,13],[10],[11],[13]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(10,1),(11,1),(13,1)]⟩
  | 33 => ⟨⟨[[1,2,6],[0,2,8],[0,1,11],[4,5,8],[3,5,9],[3,4,12],[0,10,13],[9,10,14],[1,3],[4,7],[6,7],[2,14],[5,13],[6,12],[7,11]],[3,3,3,3,3,3,3,3,0,1,0,0,0,1,1]⟩,
    [[1,2,6],[0,2,8],[0,1,11],[4,5,8],[3,5,9],[3,4,12],[0,10,13],[9,10,14],[1,3],[4,7,15],[6,7],[2,14],[5,13],[6,12,16],[7,11,17],[9],[13],[14]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(9,1),(13,1),(14,1)]⟩
  | 34 => ⟨⟨[[2,4,6],[3,5,7],[0,4,10],[1,5,10],[0,2,11],[1,3,12],[0,13,15],[1,14,16],[9,11,12],[8,13,14],[2,3],[4,8],[5,8],[6,9],[7,9],[6,16],[7,15]],[3,3,3,3,3,3,3,3,3,3,0,0,0,0,0,1,1]⟩,
    [[2,4,6],[3,5,7],[0,4,10],[1,5,10],[0,2,11],[1,3,12],[0,13,15],[1,14,16],[9,11,12],[8,13,14],[2,3],[4,8],[5,8],[6,9],[7,9],[6,16,17],[7,15,18],[15],[16]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(15,1),(16,1)]⟩
  | 35 => ⟨⟨[[1,2,7],[0,2],[0,1,3],[2,4],[3,5],[4,6],[5,7],[0,6]],[3,1,3,0,1,1,0,2]⟩,
    [[1,2,7],[0,2,8],[0,1,3],[2,4],[3,5,9],[4,6,10],[5,7],[0,6,11],[1],[4],[5],[7,12,13],[11],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(1,1),(4,1),(5,1),(7,1),(7,2),(7,3)]⟩
  | 36 => ⟨⟨[[1,2,3],[0,4,5],[0,6,8],[0,7,9],[1,6],[1,7],[2,4],[3,5],[2,9],[3,8]],[3,3,3,3,0,1,1,0,0,1]⟩,
    [[1,2,3],[0,4,5],[0,6,8],[0,7,9],[1,6],[1,7,10],[2,4,11],[3,5],[2,9],[3,8,12],[5],[6],[9]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(5,1),(6,1),(9,1)]⟩
  | 37 => ⟨⟨[[1,2,3],[0,4,8],[0,5,9],[0,10,13],[1,8,12],[2,10,11],[7,9,11],[6,12,14],[1,4],[2,6],[3,5],[5,6],[4,7],[3,14],[7,13]],[3,3,3,3,3,3,3,3,0,0,0,0,0,1,0]⟩,
    [[1,2,3],[0,4,8],[0,5,9],[0,10,13],[1,8,12],[2,10,11],[7,9,11],[6,12,14],[1,4],[2,6],[3,5],[5,6],[4,7],[3,14,15],[7,13],[13]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(13,1)]⟩
  | 38 => ⟨⟨[[1,2,9],[0,3,6],[0,4,7],[1,6,11],[2,8,10],[7,8,12],[1,3],[2,5],[4,5],[0,10],[4,9],[3,12],[5,11]],[3,3,3,3,3,3,0,0,0,1,0,0,1]⟩,
    [[1,2,9],[0,3,6],[0,4,7],[1,6,11],[2,8,10],[7,8,12],[1,3],[2,5],[4,5],[0,10,13],[4,9],[3,12],[5,11,14],[9],[12]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(9,1),(12,1)]⟩
  | 39 => ⟨⟨[[1,2,3],[0,4,11],[0,5,12],[0,7,10],[1,6,10],[2,9,13],[4,8,15],[3,12,14],[6,11,14],[5,13,16],[3,4],[1,8],[2,7],[5,9],[7,8],[6,16],[9,15]],[3,3,3,3,3,3,3,3,3,3,0,0,0,0,0,0,1]⟩,
    [[1,2,3],[0,4,11],[0,5,12],[0,7,10],[1,6,10],[2,9,13],[4,8,15],[3,12,14],[6,11,14],[5,13,16],[3,4],[1,8],[2,7],[5,9],[7,8],[6,16],[9,15,17],[16]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(16,1)]⟩
  | 40 => ⟨⟨[[1,2,3],[0,4,8],[0,5,10],[0,6,9],[1,9,11],[2,8,12],[3,13,14],[10,11,12],[1,5],[3,4],[2,7],[4,7],[5,7],[6,14],[6,13]],[3,3,3,3,3,3,3,3,0,0,0,0,1,0,1]⟩,
    [[1,2,3],[0,4,8],[0,5,10],[0,6,9],[1,9,11],[2,8,12],[3,13,14],[10,11,12],[1,5],[3,4],[2,7],[4,7],[5,7,15],[6,14],[6,13,16],[12],[14]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(12,1),(14,1)]⟩
  | 41 => ⟨⟨[[1,2,4],[0,3,8],[0,5,13],[1,6,9],[0,10,14],[2,8,11],[3,9,12],[10,11,12],[1,5],[3,6],[4,7],[5,7],[6,7],[2,14],[4,13]],[3,3,3,3,3,3,3,3,0,0,0,1,0,0,1]⟩,
    [[1,2,4],[0,3,8],[0,5,13],[1,6,9],[0,10,14],[2,8,11],[3,9,12],[10,11,12],[1,5],[3,6],[4,7],[5,7,15],[6,7],[2,14],[4,13,16],[11],[14]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(11,1),(14,1)]⟩
  | 42 => ⟨⟨[[1,2,4],[0,3,13],[0,5,9],[1,6,8],[0,10,14],[2,10,11],[3,8,12],[9,11,12],[3,6],[2,7],[4,5],[5,7],[6,7],[1,14],[4,13]],[3,3,3,3,3,3,3,3,0,1,0,0,0,0,1]⟩,
    [[1,2,4],[0,3,13],[0,5,9],[1,6,8],[0,10,14],[2,10,11],[3,8,12],[9,11,12],[3,6],[2,7,15],[4,5],[5,7],[6,7],[1,14],[4,13,16],[9],[14]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(9,1),(14,1)]⟩
  | 43 => ⟨⟨[[1,2,8],[0,3,10],[0,4,9],[1,5,11],[2,9,12],[3,8,13],[10,11,14],[12,13,14],[0,5],[2,4],[1,6],[3,6],[4,7],[5,7],[6,7]],[3,3,3,3,3,3,3,3,0,1,0,0,0,0,1]⟩,
    [[1,2,8],[0,3,10],[0,4,9],[1,5,11],[2,9,12],[3,8,13],[10,11,14],[12,13,14],[0,5],[2,4,15],[1,6],[3,6],[4,7],[5,7],[6,7,16],[9],[14]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(9,1),(14,1)]⟩
  | 44 => ⟨⟨[[1,2,7],[0,6,10],[0,8,15],[4,5,11],[3,5,12],[3,4,13],[1,9,14],[0,11,16],[2,10,12],[6,13,14],[1,8],[3,7],[4,8],[5,9],[6,9],[2,16],[7,15]],[3,3,3,3,3,3,3,3,3,3,0,1,0,0,0,0,1]⟩,
    [[1,2,7],[0,6,10],[0,8,15],[4,5,11],[3,5,12],[3,4,13],[1,9,14],[0,11,16],[2,10,12],[6,13,14],[1,8],[3,7,17],[4,8],[5,9],[6,9],[2,16],[7,15,18],[11],[16]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(11,1),(16,1)]⟩
  | 45 => ⟨⟨[[1,2,4],[0,3,5],[0,7,8],[1,6,9],[0,6],[1,10],[3,4],[2,8],[2,7],[3,10],[5,9]],[3,3,3,3,0,1,1,0,1,0,1]⟩,
    [[1,2,4],[0,3,5],[0,7,8],[1,6,9],[0,6],[1,10,11],[3,4,12],[2,8],[2,7,13],[3,10],[5,9,14],[5],[6],[8],[10]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(5,1),(6,1),(8,1),(10,1)]⟩
  | 46 => ⟨⟨[[1,2,6],[0,3,7],[0,8,9],[1,8,10],[5,6,7],[4,11,12],[0,4],[1,4],[2,3],[2,11],[3,12],[5,9],[5,10]],[3,3,3,3,3,3,0,1,0,0,1,1,0]⟩,
    [[1,2,6],[0,3,7],[0,8,9],[1,8,10],[5,6,7],[4,11,12],[0,4],[1,4,13],[2,3],[2,11],[3,12,14],[5,9,15],[5,10],[7],[10],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(7,1),(10,1),(11,1)]⟩
  | 47 => ⟨⟨[[1,2,5],[0,3,8],[0,6,12],[1,4,9],[3,7,10],[0,9,13],[2,10,11],[4,8,11],[1,7],[3,5],[4,6],[6,7],[2,13],[5,12]],[3,3,3,3,3,3,3,3,0,0,0,0,0,1]⟩,
    [[1,2,5],[0,3,8],[0,6,12],[1,4,9],[3,7,10],[0,9,13],[2,10,11],[4,8,11],[1,7],[3,5],[4,6],[6,7],[2,13],[5,12,14],[13]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(13,1)]⟩
  | 48 => ⟨⟨[[1,2,6],[0,3,9],[0,7,10],[1,8,11],[5,6,7],[4,8,12],[0,4],[2,4],[3,5],[1,10],[2,9],[3,12],[5,11]],[3,3,3,3,3,3,1,0,0,0,1,0,1]⟩,
    [[1,2,6],[0,3,9],[0,7,10],[1,8,11],[5,6,7],[4,8,12],[0,4,13],[2,4],[3,5],[1,10],[2,9,14],[3,12],[5,11,15],[6],[10],[12]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(6,1),(10,1),(12,1)]⟩
  | 49 => ⟨⟨[[1,2,5],[0,3,9],[0,6,8],[1,4,8],[3,7,11],[0,10,12],[2,10,13],[4,9,14],[2,3],[1,7],[5,6],[4,12],[5,11],[6,14],[7,13]],[3,3,3,3,3,3,3,3,0,0,0,0,1,1,0]⟩,
    [[1,2,5],[0,3,9],[0,6,8],[1,4,8],[3,7,11],[0,10,12],[2,10,13],[4,9,14],[2,3],[1,7],[5,6],[4,12],[5,11,15],[6,14,16],[7,13],[12],[13]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(12,1),(13,1)]⟩
  | 50 => ⟨⟨[[1,3,4],[0,2,7],[1,5,6],[0,6,8],[0,9,10],[2,11,12],[2,3],[1,11],[3,9],[4,8],[4,12],[5,7],[5,10]],[3,3,3,3,3,3,0,0,1,0,1,1,0]⟩,
    [[1,3,4],[0,2,7],[1,5,6],[0,6,8],[0,9,10],[2,11,12],[2,3],[1,11],[3,9,13],[4,8],[4,12,14],[5,7,15],[5,10],[8],[10],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(8,1),(10,1),(11,1)]⟩
  | 51 => ⟨⟨[[1,2,4],[0,5,6],[0,7,8],[4,5,9],[0,3],[1,3],[1,7],[2,6],[2,10],[3,10],[8,9]],[3,3,3,3,1,0,1,0,1,1,0]⟩,
    [[1,2,4],[0,5,6],[0,7,8],[4,5,9],[0,3,11],[1,3],[1,7,12],[2,6],[2,10,13],[3,10,14],[8,9],[4],[6],[8],[9]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(4,1),(6,1),(8,1),(9,1)]⟩
  | 52 => ⟨⟨[[1,2,3],[0,4,9],[0,6,11],[0,7,10],[1,6,8],[7,8,12],[2,4],[3,5],[4,5],[1,10],[3,9],[2,12],[5,11]],[3,3,3,3,3,3,0,0,1,0,1,1,0]⟩,
    [[1,2,3],[0,4,9],[0,6,11],[0,7,10],[1,6,8],[7,8,12],[2,4],[3,5],[4,5,13],[1,10],[3,9,14],[2,12,15],[5,11],[8],[10],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(8,1),(10,1),(11,1)]⟩
  | 53 => ⟨⟨[[1,2,8],[0,2,9],[0,1,13],[4,5,10],[3,6,11],[3,8,12],[4,12,14],[9,10,11],[0,5],[1,7],[3,7],[4,7],[5,6],[2,14],[6,13]],[3,3,3,3,3,3,3,3,0,1,0,0,0,1,0]⟩,
    [[1,2,8],[0,2,9],[0,1,13],[4,5,10],[3,6,11],[3,8,12],[4,12,14],[9,10,11],[0,5],[1,7,15],[3,7],[4,7],[5,6],[2,14,16],[6,13],[9],[13]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(9,1),(13,1)]⟩
  | 54 => ⟨⟨[[1,5,6],[0,7,11],[3,4,8],[2,4,9],[2,3,12],[0,8,13],[0,10,14],[1,9,10],[2,5],[3,7],[6,7],[1,13],[4,14],[5,11],[6,12]],[3,3,3,3,3,3,3,3,0,1,0,0,0,1,1]⟩,
    [[1,5,6],[0,7,11],[3,4,8],[2,4,9],[2,3,12],[0,8,13],[0,10,14],[1,9,10],[2,5],[3,7,15],[6,7],[1,13],[4,14],[5,11,16],[6,12,17],[9],[13],[14]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(9,1),(13,1),(14,1)]⟩
  | 55 => ⟨⟨[[2,3,6],[4,5,7],[0,3,10],[0,2,15],[1,9,11],[1,8,12],[0,11,13],[1,14,16],[5,10,14],[4,12,13],[2,8],[4,6],[5,9],[6,9],[7,8],[3,16],[7,15]],[3,3,3,3,3,3,3,3,3,3,1,0,0,0,0,0,1]⟩,
    [[2,3,6],[4,5,7],[0,3,10],[0,2,15],[1,9,11],[1,8,12],[0,11,13],[1,14,16],[5,10,14],[4,12,13],[2,8,17],[4,6],[5,9],[6,9],[7,8],[3,16],[7,15,18],[10],[16]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(10,1),(16,1)]⟩
  | 56 => ⟨⟨[[1,4,7],[0,2],[1,3],[2,4],[0,3,5],[4,6],[5,7],[0,6]],[3,0,1,1,3,2,0,1]⟩,
    [[1,4,7],[0,2],[1,3,8],[2,4,9],[0,3,5],[4,6,10],[5,7],[0,6,13],[2],[3],[5,11,12],[10],[10],[7]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(2,1),(3,1),(5,1),(5,2),(5,3),(7,1)]⟩
  | 57 => ⟨⟨[[1,7,8],[0,2,8],[1,3],[2,4,9],[3,5,9],[4,6],[5,7],[0,6],[0,1],[3,4]],[3,3,0,3,3,0,1,1,1,0]⟩,
    [[1,7,8],[0,2,8],[1,3],[2,4,9],[3,5,9],[4,6],[5,7,10],[0,6,11],[0,1,12],[3,4],[6],[7],[8]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(6,1),(7,1),(8,1)]⟩
  | 58 => ⟨⟨[[1,7,8],[0,2,8],[1,3],[2,4],[3,5,9],[4,6,9],[5,7],[0,6],[0,1],[4,5]],[3,3,0,1,3,3,0,1,0,0]⟩,
    [[1,7,8],[0,2,8],[1,3],[2,4,10],[3,5,9],[4,6,9],[5,7],[0,6,11],[0,1],[4,5],[3],[7]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(3,1),(7,1)]⟩
  | 59 => ⟨⟨[[1,7,8],[0,2,8],[1,3],[2,4],[3,5,9],[4,6],[5,7,10],[0,6],[0,1],[4,10],[6,9]],[3,3,0,1,3,0,3,0,0,0,1]⟩,
    [[1,7,8],[0,2,8],[1,3],[2,4,11],[3,5,9],[4,6],[5,7,10],[0,6],[0,1],[4,10],[6,9,12],[3],[10]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(3,1),(10,1)]⟩
  | 60 => ⟨⟨[[1,7,8],[0,2,8],[1,3],[2,4,9],[3,5],[4,6],[5,7,10],[0,6,11],[0,1],[3,12],[6,12],[7,12],[9,10,11]],[3,3,0,3,0,1,3,3,0,1,0,1,3]⟩,
    [[1,7,8],[0,2,8],[1,3],[2,4,9],[3,5],[4,6,13],[5,7,10],[0,6,11],[0,1],[3,12,14],[6,12],[7,12,15],[9,10,11],[5],[9],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(5,1),(9,1),(11,1)]⟩
  | 61 => ⟨⟨[[1,7,8],[0,2,8],[1,3],[2,4],[3,5],[4,6],[5,7],[0,6],[0,1]],[3,3,0,1,1,0,1,1,1]⟩,
    [[1,7,8],[0,2,8],[1,3],[2,4,9],[3,5,10],[4,6],[5,7,11],[0,6,12],[0,1,13],[3],[4],[6],[7],[8]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(3,1),(4,1),(6,1),(7,1),(8,1)]⟩
  | 62 => ⟨⟨[[1,7,8],[0,2],[1,3,11],[2,4,8],[3,5],[4,6,9],[5,7],[0,6,10],[0,3],[5,10,12],[7,9],[2,12],[9,11]],[3,0,3,3,0,3,0,3,0,3,0,0,1]⟩,
    [[1,7,8],[0,2],[1,3,11],[2,4,8],[3,5],[4,6,9],[5,7],[0,6,10],[0,3],[5,10,12],[7,9],[2,12],[9,11,13],[12]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(12,1)]⟩
  | 63 => ⟨⟨[[1,7,8],[0,2],[1,3],[2,4,8],[3,5],[4,6,9],[5,7],[0,6,10],[0,3],[5,10],[7,9]],[3,0,1,3,0,3,0,3,0,1,0]⟩,
    [[1,7,8],[0,2],[1,3,11],[2,4,8],[3,5],[4,6,9],[5,7],[0,6,10],[0,3],[5,10,12],[7,9],[2],[9]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(2,1),(9,1)]⟩
  | 64 => ⟨⟨[[1,7,8],[0,2],[1,3],[2,4,8],[3,5],[4,6,9],[5,7],[0,6],[0,3],[5,10,11],[9,11],[9,10]],[3,0,1,3,0,3,0,1,0,3,0,1]⟩,
    [[1,7,8],[0,2],[1,3,12],[2,4,8],[3,5],[4,6,9],[5,7],[0,6,13],[0,3],[5,10,11],[9,11],[9,10,14],[2],[7],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(2,1),(7,1),(11,1)]⟩
  | 65 => ⟨⟨[[1,7,8],[0,2,9],[1,3],[2,4,8],[3,5],[4,6,10],[5,7],[0,6],[0,3],[1,10],[5,9]],[3,3,0,3,0,3,1,1,1,1,0]⟩,
    [[1,7,8],[0,2,9],[1,3],[2,4,8],[3,5],[4,6,10],[5,7,11],[0,6,12],[0,3,13],[1,10,14],[5,9],[6],[7],[8],[9]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(6,1),(7,1),(8,1),(9,1)]⟩
  | 66 => ⟨⟨[[1,7,8],[0,2],[1,3,9],[2,4,8],[3,5],[4,6,11],[5,7],[0,6,12],[0,3],[2,10,13],[9,11],[5,10,14],[7,13],[9,12,14],[11,13]],[3,0,3,3,0,3,0,3,0,3,0,3,0,3,0]⟩,
    [[1,7,8],[0,2],[1,3,9],[2,4,8],[3,5],[4,6,11],[5,7],[0,6,12],[0,3],[2,10,13],[9,11],[5,10,14],[7,13],[9,12,14],[11,13]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0)]⟩
  | 67 => ⟨⟨[[1,7,8],[0,2],[1,3,9],[2,4,8],[3,5],[4,6,11],[5,7],[0,6,12],[0,3],[2,10,13],[9,11],[5,10],[7,13],[9,12]],[3,0,3,3,0,3,0,3,0,3,0,1,0,1]⟩,
    [[1,7,8],[0,2],[1,3,9],[2,4,8],[3,5],[4,6,11],[5,7],[0,6,12],[0,3],[2,10,13],[9,11],[5,10,14],[7,13],[9,12,15],[11],[13]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(11,1),(13,1)]⟩
  | 68 => ⟨⟨[[1,7,8],[0,2],[1,3,9],[2,4,8],[3,5],[4,6,11],[5,7],[0,6,14],[0,3],[2,10,12],[9,11],[5,10,13],[9,13,15],[11,12],[7,15],[12,14]],[3,0,3,3,0,3,0,3,0,3,0,3,3,0,0,1]⟩,
    [[1,7,8],[0,2],[1,3,9],[2,4,8],[3,5],[4,6,11],[5,7],[0,6,14],[0,3],[2,10,12],[9,11],[5,10,13],[9,13,15],[11,12],[7,15],[12,14,16],[15]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(15,1)]⟩
  | 69 => ⟨⟨[[1,7,8],[0,2],[1,3,9],[2,4,8],[3,5],[4,6,11],[5,7],[0,6],[0,3],[2,10,12],[9,11],[5,10,13],[9,13],[11,12]],[3,0,3,3,0,3,0,1,0,3,0,3,1,0]⟩,
    [[1,7,8],[0,2],[1,3,9],[2,4,8],[3,5],[4,6,11],[5,7],[0,6,14],[0,3],[2,10,12],[9,11],[5,10,13],[9,13,15],[11,12],[7],[12]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(7,1),(12,1)]⟩
  | 70 => ⟨⟨[[1,7,8],[0,2],[1,3,9],[2,4,8],[3,5],[4,6,11],[5,7],[0,6],[0,3],[2,10],[9,11],[5,10]],[3,0,3,3,0,3,0,1,0,1,0,1]⟩,
    [[1,7,8],[0,2],[1,3,9],[2,4,8],[3,5],[4,6,11],[5,7],[0,6,12],[0,3],[2,10,13],[9,11],[5,10,14],[7],[9],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(7,1),(9,1),(11,1)]⟩
  | 71 => ⟨⟨[[1,7,8],[0,2],[1,3],[2,4,8],[3,5],[4,6],[5,7],[0,6],[0,3]],[3,0,1,3,0,2,0,1,0]⟩,
    [[1,7,8],[0,2],[1,3,9],[2,4,8],[3,5],[4,6,10],[5,7],[0,6,13],[0,3],[2],[5,11,12],[10],[10],[7]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(2,1),(5,1),(5,2),(5,3),(7,1)]⟩
  | 72 => ⟨⟨[[1,7,8],[0,2],[1,3,9],[2,4],[3,5],[4,6,10],[5,7],[0,6,11],[0,9],[2,8],[5,11],[7,10]],[3,0,3,0,1,3,0,3,0,1,0,1]⟩,
    [[1,7,8],[0,2],[1,3,9],[2,4],[3,5,12],[4,6,10],[5,7],[0,6,11],[0,9],[2,8,13],[5,11],[7,10,14],[4],[9],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(4,1),(9,1),(11,1)]⟩
  | 73 => ⟨⟨[[1,7,8],[0,2],[1,3,9],[2,4],[3,5],[4,6,10],[5,7],[0,6],[0,9],[2,8,11],[5,11],[9,10]],[3,0,3,0,1,3,0,1,0,3,0,1]⟩,
    [[1,7,8],[0,2],[1,3,9],[2,4],[3,5,12],[4,6,10],[5,7],[0,6,13],[0,9],[2,8,11],[5,11],[9,10,14],[4],[7],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(4,1),(7,1),(11,1)]⟩
  | 74 => ⟨⟨[[1,7,8],[0,2],[1,3,9],[2,4],[3,5],[4,6],[5,7],[0,6],[0,9],[2,8]],[3,0,3,0,1,1,0,1,0,1]⟩,
    [[1,7,8],[0,2],[1,3,9],[2,4],[3,5,10],[4,6,11],[5,7],[0,6,12],[0,9],[2,8,13],[4],[5],[7],[9]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(4,1),(5,1),(7,1),(9,1)]⟩
  | 75 => ⟨⟨[[1,7,8],[0,2],[1,3,10],[2,4,16],[3,5,9],[4,6],[5,7,11],[0,6,14],[0,9],[4,8,12],[2,11,13],[6,10],[9,13,15],[10,12],[7,15,16],[12,14],[3,14]],[3,0,3,3,3,0,3,3,0,3,3,0,3,0,3,0,1]⟩,
    [[1,7,8],[0,2],[1,3,10],[2,4,16],[3,5,9],[4,6],[5,7,11],[0,6,14],[0,9],[4,8,12],[2,11,13],[6,10],[9,13,15],[10,12],[7,15,16],[12,14],[3,14,17],[16]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(16,1)]⟩
  | 76 => ⟨⟨[[1,7,8],[0,2],[1,3,10],[2,4],[3,5,9],[4,6],[5,7,11],[0,6,14],[0,9],[4,8,12],[2,11,13],[6,10],[9,13,15],[10,12],[7,15],[12,14]],[3,0,3,0,3,0,3,3,0,3,3,0,3,0,1,0]⟩,
    [[1,7,8],[0,2],[1,3,10],[2,4],[3,5,9],[4,6],[5,7,11],[0,6,14],[0,9],[4,8,12],[2,11,13],[6,10],[9,13,15],[10,12],[7,15,16],[12,14],[14]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(14,1)]⟩
  | 77 => ⟨⟨[[1,7,8],[0,2],[1,3,10],[2,4],[3,5,9],[4,6],[5,7,11],[0,6],[0,9],[4,8,12],[2,11,13],[6,10],[9,13],[10,12]],[3,0,3,0,3,0,3,1,0,3,3,0,1,0]⟩,
    [[1,7,8],[0,2],[1,3,10],[2,4],[3,5,9],[4,6],[5,7,11],[0,6,14],[0,9],[4,8,12],[2,11,13],[6,10],[9,13,15],[10,12],[7],[12]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(7,1),(12,1)]⟩
  | 78 => ⟨⟨[[1,7,8],[0,2],[1,3,10],[2,4],[3,5,9],[4,6],[5,7,11],[0,6],[0,9],[4,8],[2,11],[6,10]],[3,0,3,0,3,0,3,1,0,1,1,0]⟩,
    [[1,7,8],[0,2],[1,3,10],[2,4],[3,5,9],[4,6],[5,7,11],[0,6,12],[0,9],[4,8,13],[2,11,14],[6,10],[7],[9],[10]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(7,1),(9,1),(10,1)]⟩
  | 79 => ⟨⟨[[1,7,8],[0,2],[1,3],[2,4],[3,5,9],[4,6],[5,7],[0,6],[0,9],[4,8]],[3,0,1,1,3,1,1,0,1,1]⟩,
    [[1,7,8],[0,2],[1,3,10],[2,4,11],[3,5,9],[4,6,12],[5,7,13],[0,6],[0,9,14],[4,8,15],[2],[3],[5],[6],[8],[9]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(2,1),(3,1),(5,1),(6,1),(8,1),(9,1)]⟩
  | 80 => ⟨⟨[[1,7,8],[0,2],[1,3],[2,4,10],[3,5],[4,6,11],[5,7],[0,6],[0,9,12],[8,10],[3,9],[5,12],[8,11]],[3,0,1,3,0,3,1,0,3,1,0,0,1]⟩,
    [[1,7,8],[0,2],[1,3,13],[2,4,10],[3,5],[4,6,11],[5,7,14],[0,6],[0,9,12],[8,10,15],[3,9],[5,12],[8,11,16],[2],[6],[9],[12]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(2,1),(6,1),(9,1),(12,1)]⟩
  | 81 => ⟨⟨[[1,7,8],[0,2],[1,3],[2,4,10],[3,5],[4,6,11],[5,7],[0,6],[0,9],[8,10,12],[3,9],[5,12],[9,11]],[3,0,1,3,0,3,1,0,1,3,0,1,0]⟩,
    [[1,7,8],[0,2],[1,3,13],[2,4,10],[3,5],[4,6,11],[5,7,14],[0,6],[0,9,15],[8,10,12],[3,9],[5,12,16],[9,11],[2],[6],[8],[11]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(2,1),(6,1),(8,1),(11,1)]⟩
  | 82 => ⟨⟨[[1,7,8],[0,2],[1,3],[2,4,10],[3,5],[4,6],[5,7],[0,6],[0,9],[8,10],[3,9]],[3,0,1,3,0,1,1,0,1,1,0]⟩,
    [[1,7,8],[0,2],[1,3,11],[2,4,10],[3,5],[4,6,12],[5,7,13],[0,6],[0,9,14],[8,10,15],[3,9],[2],[5],[6],[8],[9]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(2,1),(5,1),(6,1),(8,1),(9,1)]⟩
  | 83 => ⟨⟨[[1,7],[0,2],[1,3],[2,4],[3,5],[4,6],[5,7],[0,6]],[0,1,1,0,1,1,0,2]⟩,
    [[1,7],[0,2,8],[1,3,9],[2,4],[3,5,10],[4,6,11],[5,7],[0,6,12],[1],[2],[4],[5],[7,13,14],[12],[12]],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(1,1),(2,1),(4,1),(5,1),(7,1),(7,2),(7,3)]⟩
  | _ => ⟨⟨[],[]⟩,[],[]⟩

end Chroma.Oct
end

/- OctPlanes -/
section
/-! Two planes hold the low and high bits of the proposed colours.
A bit at position j in the resulting mask certifies the j-th colouring. -/
namespace Chroma.Oct.Ink
open Finset OS.Ink Tensor

def row (H : Packet) (i : ℕ) := H.rows[i]?.getD []

def shape (H : Packet) (i : ℕ) : Bool :=
  let ns := row H i
  let m := H.mode i
  ns.all (· < H.rows.length) && decide ns.Nodup &&
    (bif m == 3 then ns.length == 3
     else m < 7 && (ns.length == 2 || (m == 0 && ns.length == 1)))

private theorem shape_ok {H : Packet} (h : everyIndex (shape H) H.rows.length = true) :
    H.Sound := by
  simp only [everyIndex_iff,shape,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at h
  constructor
  · intro i hi x hx
    exact mem_range.mpr ((h i hi).1.1 x (List.mem_toFinset.mp hx))
  intro i hi
  have hs := h i hi
  have eq : (typed H.rows i).card = (Chroma.Oct.Ink.row H i).length :=
    List.toFinset_card_of_nodup hs.1.2
  dsimp only
  rw [eq]
  have hu := hs.2
  by_cases he : H.mode i = 3
  · exact .inl ⟨he,by simpa [he] using hu⟩
  simp only [beq_eq_false_iff_ne.mpr he,Bool.cond_false,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hu
  rcases hu.2 with e|⟨e,d⟩
  · exact .inr (.inr ⟨hu.1,he,e⟩)
  exact .inr (.inl ⟨e,.inl d⟩)

def planes (w low high : ℕ) (i : ℕ) : Plane := (low >>> (w*i), high >>> (w*i))

def plain (s : ℕ) (a : Hue) : Plane :=
  (bif a.val.testBit 0 then s else 0, bif a.val.testBit 1 then s else 0)

private theorem read_plain {j s : ℕ} (hs : s.testBit j = true) (a : Hue) :
    read j (plain s a) = a := by
  have h (p : Bool) : (bif p then s else 0).testBit j = p := by cases p <;> simp [hs]
  simp only [plain,OS.Ink.read,h]
  exact (by decide +kernel : ∀ x : Hue, tint (x.val.testBit 0) (x.val.testBit 1) = x) a

def interior (s : ℕ) (C : ℕ → Plane) (i : ℕ) : List ℕ → ℕ
  | [x] => apart (C i) (C x)
  | [x,y] => apart (C i) (C x) &&& apart (C i) (C y)
  | [x,y,z] => apart (C i) (C x) &&& apart (C i) (C y) &&& apart (C i) (C z) &&&
      mix s (C x) (C y) (C z)
  | _ => 0

private theorem interior_bit {s j i : ℕ} {C : ℕ → Plane} {ns : List ℕ}
    (hs : s.testBit j = true) (h : (interior s C i ns).testBit j = true) :
    let c := read j ∘ C
    c i ∉ ns.toFinset.image c ∧
      (ns.toFinset.card = 3 → (ns.toFinset.image c).card = 2) := by
  match ns with
  | [x] =>
    rw [interior,apart_bit] at h
    simp [h]
  | [x,y] =>
    simp only [interior,Nat.testBit_and,Bool.and_eq_true,apart_bit] at h
    have lt : [x,y].toFinset.card ≠ 3 := by
      have h' := List.toFinset_card_le (l := [x,y])
      simp only [List.length_cons,List.length_nil] at h'
      omega
    refine ⟨?_,fun eq => False.elim (lt eq)⟩
    simp [h.1,h.2]
  | [x,y,z] =>
    simp only [interior,Nat.testBit_and,Bool.and_eq_true,apart_bit,mix_bit hs] at h
    refine ⟨?_,fun _ => ?_⟩
    · simp [h.1.1.1,h.1.1.2,h.1.2]
    simpa only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,image_insert,
      image_singleton,Function.comp_apply] using h.2
  | [] | _::_::_::_::_ => simp [interior] at h

def side (s : ℕ) (C : ℕ → Plane) (a : Hue) : List ℕ → ℕ
  | [x] => apart (plain s a) (C x)
  | [x,y] => mix s (plain s a) (C x) (C y)
  | _ => 0

def allowed (s : ℕ) (C : ℕ → Plane) (H : Packet) (i : ℕ) (p : Hue × Hue) : ℕ :=
  let mine := bif H.mode i == 0 then same s (C i) (plain s topHue)
    else apart (C i) (plain s p.1) &&& apart (C i) (plain s p.2)
  mine &&& side s C p.1 (Chroma.Oct.Ink.row H i)

private theorem side_bit {s j : ℕ} {C : ℕ → Plane} {ns : List ℕ} {a : Hue}
    (hs : s.testBit j = true) (h : (side s C a ns).testBit j = true)
    (one : ns.toFinset.card = 1 → ns.length = 1) :
    let c := read j ∘ C
    if ns.toFinset.card = 1 then a ∉ ns.toFinset.image c
    else (insert a (ns.toFinset.image c)).card = 2 := by
  match ns with
  | [x] =>
    rw [side,apart_bit,read_plain hs] at h
    simp [h]
  | [x,y] =>
    have h' : [x,y].toFinset.card ≠ 1 := fun eq => by have := one eq; simp at this
    rw [side,mix_bit hs,read_plain hs] at h
    dsimp only
    rw [ite_eq_right h']
    simpa only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,image_insert,
      image_singleton,Function.comp_apply] using h
  | [] | _::_::_::_ => simp [side] at h

private theorem allowed_bit {s j i : ℕ} {C : ℕ → Plane} {H : Packet} {a b : Hue}
    (hs : s.testBit j = true) (h : (allowed s C H i (a,b)).testBit j = true)
    (hd : shape H i = true) :
    accepts (H.mode i) (typed H.rows i) (read j ∘ C) i a b := by
  simp only [allowed,Nat.testBit_and,Bool.and_eq_true] at h
  refine ⟨?_,side_bit hs h.2 ?_⟩
  · by_cases he : H.mode i = 0
    · simpa only [he,ite_true,beq_self_eq_true,Bool.cond_true,same_bit hs,read_plain hs,
        Function.comp_apply] using h.1
    simpa only [ite_eq_right he,beq_eq_false_iff_ne.mpr he,Bool.cond_false,
      Nat.testBit_and,Bool.and_eq_true,apart_bit,read_plain hs,Function.comp_apply] using h.1
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at hd
  exact fun eq => (List.toFinset_card_of_nodup hd.1.2).symm.trans eq

def common (s : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => s
  | i+1 => f i &&& common s f i

private theorem common_bit {s j n : ℕ} {f : ℕ → ℕ}
    (h : (common s f n).testBit j = true) : ∀ i < n, (f i).testBit j = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [common,Nat.testBit_and,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · exact h.1
    exact ih h.2 _ hl

end Chroma.Oct.Ink

namespace Chroma.Oct
open Ink OS.Ink Tensor

def checkColumns (H : Packet) (k anchor : ℕ) (C : ℕ → Plane) : Bool :=
  let w := 1 <<< k
  let s := ones w
  let b := common s (fun i => interior s C i (Chroma.Oct.Ink.row H i)) H.rows.length
  everyIndex (shape H) H.rows.length &&
    covers k b (choices H anchor) (allowed s C H) (ports H)

theorem certified_columns {H : Packet} {k anchor : ℕ} {C : ℕ → Plane}
    (h : checkColumns H k anchor C = true) : H.Sound ∧ H.Wins := by
  simp only [checkColumns,Bool.and_eq_true,Nat.one_shiftLeft] at h
  refine ⟨shape_ok h.1,of_choices (anchor := anchor) ?_⟩
  intro a b ha
  obtain ⟨j,hj,hc,hp⟩ := covered h.2 (a := fun i => (a i,b i)) ha
  have hs : (ones (2^k)).testBit j = true := by rw [ones_bit,decide_eq_true hj]
  refine ⟨OS.Ink.read j ∘ C,fun i hi => ?_,fun i hi => ?_⟩
  · exact interior_bit hs (common_bit hc i hi)
  exact allowed_bit hs (hp i hi) ((everyIndex_iff _ _).mp h.1 _ (mem_ports.mp hi).1)

/-- The witness width is 2^k. In each plane the i-th block records
the corresponding bit of the colour at vertex i. -/
def check (H : Packet) (k low high anchor : ℕ) : Bool :=
  checkColumns H k anchor (planes (1 <<< k) low high)

theorem certified {H : Packet} {k low high anchor : ℕ}
    (h : check H k low high anchor = true) : H.Sound ∧ H.Wins :=
  certified_columns h

/-- Reading all ordered pairs of distinct members of x, y, 1+x+y
effects the six permutations fixing the fourth colour. The checker
verifies the resulting bit planes directly. -/
def orbit (stride low high i : ℕ) : Plane :=
  let m := ones stride
  let x := (low >>> (stride*i)) &&& m
  let y := (high >>> (stride*i)) &&& m
  let z := m ^^^ x ^^^ y
  let join := fun a b c d e f : ℕ =>
    a ||| (b <<< stride) ||| (c <<< (2*stride)) ||| (d <<< (3*stride)) |||
      (e <<< (4*stride)) ||| (f <<< (5*stride))
  (join x y x z y z,join y x z x z y)

structure Sample where
  graph : Packet
  anchor : ℕ
  k : ℕ
  stride : ℕ
  low : ℕ
  high : ℕ

def Sample.test (a : Sample) : Bool :=
  checkColumns a.graph a.k a.anchor (orbit a.stride a.low a.high)

theorem Sample.success {a : Sample} (h : a.test = true) : a.graph.Sound ∧ a.graph.Wins :=
  certified_columns h

theorem check_orbit {H : Packet} {anchor k stride low high : ℕ}
    (h : checkColumns H k anchor (orbit stride low high) = true) : H.Sound ∧ H.Wins :=
  certified_columns h

end Chroma.Oct
end

/- OctModels -/
section
namespace Chroma.Oct
open Ten

/-- The boundary pair at depth one is (∞,e), while at depths zero
and two it is (e,∞). Only a depth-zero port must be coloured ∞. -/
def inkMode : ℕ → ℕ
  | 0 => 0
  | 1 => 5
  | 2 => 6
  | _ => 3

def coreInk (P : Core) : Packet := ⟨P.rows, P.types.map inkMode⟩

theorem coreInk_mode (P : Core) (i : ℕ) :
    (coreInk P).mode i = inkMode (P.depth i) := by
  simp only [coreInk,Packet.mode,List.getD_eq_getElem?_getD,List.getElem?_map,Core.depth]
  cases P.types[i]? <;> rfl

private theorem inkMode_port (d : ℕ) : inkMode d ≠ 3 ↔ d < 3 := by
  match d with
  | 0 | 1 | 2 => decide
  | _+3 => simp [inkMode]

theorem versatile_of_ink {P : Core} (hp : P.Sound) (hw : (coreInk P).Wins) :
    P.Versatile := by
  intro e he
  let a (i : ℕ) := if P.depth i = 1 then topHue else e i
  let b (i : ℕ) := if P.depth i = 1 then e i else topHue
  have had (i : ℕ) (hi : i < (coreInk P).rows.length) (hm : (coreInk P).mode i ≠ 3) :
      admits ((coreInk P).mode i) (a i) (b i) := by
    rw [coreInk_mode, inkMode_port] at hm
    have hn := he i ⟨hi,hm⟩
    rw [coreInk_mode]
    rcases (show P.depth i = 0 ∨ P.depth i = 1 ∨ P.depth i = 2 by omega) with hd|hd|hd <;>
      simp [a,b,hd,admits,inkMode,hn]
  obtain ⟨c,hc,hr⟩ := hw a b had
  refine ⟨c,hc,fun i hi => ?_⟩
  have hd := hi.2
  have hm : (coreInk P).mode i ≠ 3 := by rw [coreInk_mode,inkMode_port]; exact hd
  obtain ⟨hx,hy⟩ := hr i hi.1 hm
  have hcard : (typed (coreInk P).rows i).card ≠ 1 := by
    change (typed P.rows i).card ≠ 1
    rw [hp.sizes i hi.1,ite_eq_left hd]
    decide
  rw [ite_eq_right hcard] at hy
  rw [coreInk_mode] at hx
  have hn := he i hi
  refine ⟨?_,?_,hy⟩ <;>
    rcases (show P.depth i = 0 ∨ P.depth i = 1 ∨ P.depth i = 2 by omega) with h|h|h <;>
    simp [a,b,h,inkMode] at hx ⊢ <;> grind

private def coreShape (P : Core) : Bool :=
  decide (0 < P.rows.length ∧ (∀ i < P.rows.length,
    (typed P.rows i).card = if P.depth i < 3 then 2 else 3) ∧
    (∀ i < P.rows.length, ∀ j ∈ typed P.rows i, i ∈ typed P.rows j))

private theorem model_of_ink {P : Core} (hs : coreShape P = true)
    (h : (coreInk P).Sound ∧ (coreInk P).Wins) : P.Sound ∧ P.Versatile := by
  simp only [coreShape,decide_eq_true_eq] at hs
  have hp : P.Sound := ⟨hs.1,h.1.wf,hs.2.1,hs.2.2⟩
  exact ⟨hp,versatile_of_ink hp h.2⟩

structure OrbitData where
  anchor : ℕ
  width : ℕ
  stride : ℕ
  low : ℕ
  high : ℕ

def OrbitData.fits (d : OrbitData) (H : Packet) : Bool :=
  checkColumns H d.width d.anchor (orbit d.stride d.low d.high)

theorem OrbitData.valid {d : OrbitData} {H : Packet} (h : d.fits H = true) :
    H.Sound ∧ H.Wins :=
  check_orbit (anchor := d.anchor) (k := d.width) (stride := d.stride)
    (low := d.low) (high := d.high) h

theorem moreInkChecks {f : ℕ → Bool} {a b : ℕ} (ha : everyIndex f a = true)
    (hb : everyIndex (fun i => f (a+i)) b = true) : everyIndex f (a+b) = true := by
  rw [everyIndex_iff] at ha hb ⊢
  intro i hi
  by_cases h : i < a
  · exact ha i h
  have e := hb (i-a) (by omega)
  rwa [Nat.add_sub_of_le (by omega : a ≤ i)] at e

private def coreColors : List OrbitData :=
  [⟨4,5,4,25769774928,47244578976⟩,
   ⟨8,7,12,1532473892350606927231823451969507750821050610746093677,1532128064543036069818577389996904831847625919100353224⟩,
   ⟨8,7,12,2170969338402723103559140014310773303065978303414271,257411451723669602358810956778295347162255551132069952⟩,
   ⟨6,7,11,11150371479114098407994358213963940989222024,11144929171962627660599608957273962620910892⟩,
   ⟨8,6,7,316235651598072595286641962623,315133111250512561452638048767⟩,
   ⟨8,6,6,19342813095824020144738240,302231454868508355207134⟩,
   ⟨8,7,12,1532129160651890611470250647545628378681288311093323777,1532183601605091308593347080177052552087553777646693467⟩,
   ⟨6,7,12,26114170258794818313723495049768610226272501759,52206039856132903988313890336978127212132143103⟩,
   ⟨8,7,12,388735985582820074938966836740536133457044320836120576,1114202046195447877788845183471668602043716776253976576⟩,
   ⟨8,7,12,865396041487945259489225165300230014475150799028150271,414926160831382814574078571644720563880830957374541823⟩,
   ⟨6,7,11,11150260528729528551360926872278181038573567,11144928498076093991067594906894624385738751⟩,
   ⟨4,6,6,1152917367463080306,1152642779466430976⟩,
   ⟨4,6,6,1135263347851328464,1136600353999945728⟩,
   ⟨4,6,6,1135466826230975440,1136873101590724608⟩,
   ⟨8,7,12,875123786617520230818731584630858510633648792362168319,194929157191799849231354208180146082323266963631017919⟩,
   ⟨6,7,12,200702978301986691701963515550391938305718142,22296094229535924917836455301944797919446910⟩,
   ⟨8,7,12,60611395903387205160751802643501338138383212246726650,582542860626999255092873273454561526966035706913224709⟩,
   ⟨8,7,11,46768052394586491961066404924816612953950244184063,46768052394586308027499412986076031110899582437838⟩,
   ⟨4,7,12,1407652189353095455160897169689587740672,3521124649046721876624436526084834459648⟩,
   ⟨6,6,6,737869762932275675199,2582544170255986458624⟩,
   ⟨6,6,10,53213254353623072674625953095892337663,619019141103184226583221583956236304553⟩,
   ⟨6,7,12,401413412411450232723655995493178198273830397,24508518971856251276881385778981350701742948352⟩,
   ⟨8,7,13,50211071168629060122243151842789562848021118019359437037567,50210953285003119239611946712846417212267449195216616038399⟩,
   ⟨8,7,12,612474414159536146480594175337088773714838306437462528,821247000048980967298878527754197088501268694804986368⟩,
   ⟨10,7,13,1179003982672359126597139179507719321842459149782298383992865595391,2137921777740280370696495186326826913941312602843998699103228796927⟩,
   ⟨4,7,12,2855437131047728476831355627795413729279,865006151808649571098559646817417433087⟩,
   ⟨6,6,6,1401952549543929705600,2508757193977259624512⟩,
   ⟨6,7,11,11147501465740998204634667155509817055971327,11147801871725033822876551983168915716965434⟩,
   ⟨6,7,12,91343850974992427318675452452591027885250191521,91343847346625442649701312451704617918975541764⟩,
   ⟨8,7,12,1532495540865887183531072262039908296060890182964610831,1532495540865883553409415795161487800820201387335895280⟩,
   ⟨4,7,13,4467226861441711293329720592630179900157952,5930440974565276862864907136632207462891520⟩,
   ⟨6,7,13,748288830171145818417479697061377558626399854909601,748197496569478658127711247852125526869227693815340⟩,
   ⟨8,7,12,1532134001878291077895297779584663389041842712194547711,1532152544692014983959510032759315656222981453286215679⟩,
   ⟨8,7,12,994656361570748594929925858798659577780503477103890431,489574640567776857268328596717736407768669948116733951⟩,
   ⟨10,7,12,10671590933650169968954967098895464021299500082046850866085887,12970320452489135463492761127122456416001091473324475804549119⟩,
   ⟨1,6,6,224261264125311,39518010606271⟩,
   ⟨4,6,8,170005152287958682960127,1024753495821561330991326⟩,
   ⟨8,7,11,46746086160568340718723501813322737516033167345151,46751114978610609374241608783940978713332514031614⟩,
   ⟨6,7,12,57312915158894797996515534201449916363175890943,9388613727733100843323408776052285793240088576⟩,
   ⟨10,7,11,25477738366895402270207209385580447612984685418162161663,113883574880596365786753406579714937056501528383524440062⟩,
   ⟨8,7,14,67993560634722421841571689069979328940956614358909217180499967,1344504968905041587313025320434977158220905413078137346335980463⟩,
   ⟨8,6,10,186768739925244366868153089684408659505689823,93384370198222653389618654926665024914063583⟩,
   ⟨8,7,11,342539446249430049470486078134164195058254871614,24502988388375918034374191151283272309454984447038⟩,
   ⟨8,7,12,817879700276570566292225701913625414262262686298402816,222615929398243131171881760056672751573693622258761728⟩,
   ⟨10,7,11,184569931703035487177331858428777839145973095379220035584,3160772053035890392306321723814128675265131376235511808⟩,
   ⟨4,7,12,2726246595903312534033290282584057573079,1474113525421429314447811099128166866976⟩,
   ⟨6,7,13,748236627091176038842415920278308213422154764509184,748249701318193165069417625921495418424923239727104⟩,
   ⟨8,6,8,3529139271035390584312875505025279,1358921443444643472818177880162550⟩,
   ⟨6,7,12,6467215118628251847066470395990532821528629247,84319113045696856526361653488675738738197794558⟩,
   ⟨8,6,9,43503172775922119301498310217327643597047,43515648567198963856343455900223642009847⟩,
   ⟨6,7,11,11144945057608522019156272078789364632506271,11144929424900958826560378405920611212724127⟩,
   ⟨4,6,9,633462867931251382112753812991,632948531376600291230895833598⟩,
   ⟨6,7,12,91321651169756661983131211938642269704198027262,91323860862425794438533840840190999054029686782⟩,
   ⟨8,7,12,1532158482050779418459075091185763767129407701322297749,1532121487790584479139753061631192571245821406153273344⟩,
   ⟨8,7,14,539668022736743242147018784493157039757877938768181513056567039,1080120027282318328788338320146121375426423850656439749302042298⟩,
   ⟨10,7,12,24493250971478828340482798744739247240642580493239949520269898,1224034838400402748946986004212703127203252043875009585653012⟩,
   ⟨1,6,7,72053573694422912,561369338724224⟩,
   ⟨2,6,6,1135014995659325439,1145199289774108735⟩,
   ⟨2,6,6,1152776319768721313,1152644394802212864⟩,
   ⟨2,7,12,29243015907257434154014720989830549510,3417445177163000353396043138243997204480⟩,
   ⟨2,6,10,598212308306379933724394939213642955808,43639956807606509268944191977742663680⟩,
   ⟨2,7,13,89573433224053123644728857800933375,44337352724038704712989533641121791⟩,
   ⟨1,7,12,24664624189161108038624006885664983718649917440,49351549123355242158814936881312638552265191424⟩,
   ⟨1,7,11,2657899492956331491238895002696284160,2657384192678004865920499897107216384⟩,
   ⟨1,7,19,321156415460326068419413932950118831949202339604257114408149931542835,448399990300756205790449908867128520259018980067820047026108596800⟩,
   ⟨2,7,12,5443360061105967707605480897111586152413,5443523955020838844079392209178494857181⟩,
   ⟨1,7,14,1645493744032316237405239712205843950223810122370128026502414592,1645414943111725738481812137800715106739302135840843837244162048⟩,
   ⟨1,7,21,19120627509123379834582141892545348667034126154089460902982276611638615787388216098684928,12708074798192758797470392991984047430159390198568468490895811365101422480790793719119872⟩,
   ⟨1,8,22,61113972501162136169306178493926626647801555834128600514974571232618269522751663743407304427516794504192,4739601715048253765070335996194949951841909791606513990849311707681691715726163482471059401811488409649152⟩,
   ⟨1,8,22,521481091610294642500096487710759444373792875725730923900041866986137357068104527069434909393,521481194408043707295282187352880414773899708068990807107943037136424039658484054804440049956⟩,
   ⟨1,7,20,172828423106382045945321231923277767766857616723314738604210416523345725,456947506053262651198021808003857165533324548734358023836847471336685762⟩,
   ⟨1,6,10,1237940038867670551295425536,1236732292997913747884342272⟩,
   ⟨1,7,19,424619160006878607050861190623019545113607373786006024274736924581887,822751348570501700670383698905367321869913863080975327248777216⟩,
   ⟨1,7,21,7237005577330616710200502764179490382789438570193767470966530524190976129458,3450871527891509209859136106302879187682608733880658180372361354674176⟩,
   ⟨1,8,23,7505351974010919661253650740847926367376815142903176957209589579776,323589499637538974017820185327190155534322582219353823107707773648896⟩,
   ⟨1,7,13,1745468908967785199473846419695500358951109659080798943162589507437,411376139329761759705336657035471796846399381843888261130346496⟩,
   ⟨1,7,18,497321636524963641127178285565446955679471920371681792674845586761408670359945597525413,497322773292088724510042633617390867695451115102587108397235130136897618085729500291674⟩,
   ⟨1,8,24,139984040265593986553799491099920255567568601238418130559368387927847233529890147717554069738971141489,139984043013944425399864031856401598518693266162363554933624256529481208326886867113159276807011232398⟩,
   ⟨1,7,21,7237002161846129162883276996981290939612693236270974057512503122804494294735,7237005002515589065122942125818352236003626732507110268295612566134599459120⟩,
   ⟨1,8,24,1050860430087496152753215782734919695805229440613525382942651468471616148,6277101497167890710793388221352188355074627230132233830400⟩,
   ⟨1,8,32,88589135690282136331261115679758303205341043257971755768456479300883144460255314013150401432956530945122430969843959395498038,11434289972024593427134740563276696865739258411963065617800945364176144631418648608464863115407314456776130286404245709408201⟩,
   ⟨1,8,36,762145642161892062654125555967875130234984980154588274761642138107072741108769933879946566464582419492773261197125904898301969679072963974971,762145642158174924964364587511360996780444440702713322002282084970295037382290726079599322433913377545350439110264274518286986944209099948032⟩,
   ⟨1,8,36,161390617379990686961030091778136726631501239363927634100410561332631625481684644883695335149653234559910656618064377462,161390617378524344163175482525508589984662612426745327488358804124191318524987332809933103765831928371071202928838445449⟩,
   ⟨0,7,18,12654846013773133064766231403631963191377919,85070457519283369514709430536511946751⟩]

private def inkCheck (k : ℕ) : Bool :=
  let P := (sheet k).core
  coreShape P && (coreColors.getD k ⟨0,0,0,0,0⟩).fits (coreInk P)

private theorem inkCheck14 : everyIndex inkCheck 14 = true :=
  by decide +kernel
private theorem inkCheck28 : everyIndex inkCheck 28 = true :=
  moreInkChecks (b := 14) inkCheck14 (by decide +kernel)
private theorem inkCheck42 : everyIndex inkCheck 42 = true :=
  moreInkChecks (b := 14) inkCheck28 (by decide +kernel)
private theorem inkCheck56 : everyIndex inkCheck 56 = true :=
  moreInkChecks (b := 14) inkCheck42 (by decide +kernel)
private theorem inkCheck70 : everyIndex inkCheck 70 = true :=
  moreInkChecks (b := 14) inkCheck56 (by decide +kernel)
private theorem inkCheck84 : everyIndex inkCheck 84 = true :=
  moreInkChecks (b := 14) inkCheck70 (by decide +kernel)

theorem models (k : ℕ) (hk : k < 84) :
    (sheet k).core.Sound ∧ (sheet k).core.Versatile := by
  have h := (everyIndex_iff _ _).mp inkCheck84 k hk
  simp only [inkCheck,Bool.and_eq_true] at h
  exact model_of_ink h.1 (OrbitData.valid h.2)

end Chroma.Oct
end

/- OctRejectDef -/
section
namespace Chroma.Oct
open Finset

def Prior {V : Type} [DecidableEq V] (G : Frame V) (k : ℕ) : Prop :=
  ∀ j < k, ∀ v, ¬ G.Copy (sheet j).core.rows v

namespace Reject

def clean (n : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | m, x :: xs => decide (x < n) && !m.testBit x && clean n (m ||| (1 <<< x)) xs

def fitsRows (R : Table) (w : List ℕ) : Table → List ℕ → Bool
  | [], [] => true
  | row :: rest, x :: xs =>
    row.all (fun i => (R.getD x []).contains (w.getD i 0)) && fitsRows R w rest xs
  | _, _ => false

def fits (R S : Table) (w : List ℕ) : Bool :=
  clean R.length 0 w && fitsRows R w S w

def mark : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| mark xs

def inside (R : Table) (bits i : ℕ) : ℕ :=
  ((R.getD i []).filter bits.testBit).dedup.length

def small (n b : ℕ) : Bool :=
  (decide (0 < n) && decide (n < 22) && decide (b ≤ 2)) ||
  (decide (4 ≤ n) && decide (n ≤ 18) && decide (b ≤ 3)) ||
  (decide (6 ≤ n) && decide (n ≤ 12) && decide (b ≤ 4))

def shore (R : Table) (w : List ℕ) : Bool :=
  clean R.length 0 w && small w.length (3 * w.length - (w.map (inside R (mark w))).sum)

end Reject

/-- Tags 0 and 1 give circular orders. Tag 2 gives two disjoint triangles
and an edge between them, yielding a 6-vertex shore with at least 7 edges.
Tag 3 gives the earlier sheet index and the images of its vertices.
Tag 4 gives a shore and tag 5 a centre with four neighbours. -/
def reject (R : Table) (k : ℕ) : List ℕ → Bool
  | 0 :: w => Reject.fits R [[1],[2],[3],[0]] w
  | 1 :: w => Reject.fits R [[1],[2],[3],[4],[5],[0]] w
  | 2 :: w => Reject.shore R w
  | 3 :: j :: w => decide (j < k) && Reject.fits R (sheet j).core.rows w
  | 4 :: w => Reject.shore R w
  | 5 :: w => Reject.fits R [[1,2,3,4],[],[],[],[]] w
  | _ => false

end Chroma.Oct
end

/- OctKeep -/
section
namespace Chroma.Oct
open Ten

/-- Initial, possibly noninduced, cases passed to the boundary argument. -/
def keepN : ℕ := 27

def keepEntry : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1,8,13,2)
  | 1 => (1,11,13,2)
  | 2 => (1,13,14,2)
  | 3 => (2,9,13,2)
  | 4 => (2,10,14,2)
  | 5 => (2,11,13,2)
  | 6 => (2,13,14,3)
  | 7 => (3,11,12,2)
  | 8 => (6,12,13,2)
  | 9 => (6,13,14,2)
  | 10 => (9,9,14,2)
  | 11 => (9,13,14,2)
  | 12 => (14,12,14,3)
  | 13 => (14,13,14,2)
  | 14 => (23,9,14,3)
  | 15 => (32,9,11,2)
  | 16 => (32,11,13,2)
  | 17 => (37,13,14,2)
  | 18 => (41,11,14,3)
  | 19 => (42,9,14,3)
  | 20 => (46,7,11,2)
  | 21 => (46,8,11,2)
  | 22 => (46,10,11,2)
  | 23 => (48,7,12,2)
  | 24 => (48,10,12,3)
  | 25 => (49,12,13,3)
  | 26 => (50,9,11,2)
  | _ => (84,0,0,0)

def keepK (x : ℕ) : ℕ := (keepEntry x).1

/-- Only the last new two-neighbour row can arrive in reverse order. -/
def keepRow : List ℕ → List ℕ
  | [a,b] => if b < a then [b,a] else [a,b]
  | r => r

theorem keepRow_mem (r : List ℕ) (i : ℕ) : i ∈ keepRow r ↔ i ∈ r := by
  unfold keepRow
  split
  · split <;> simp [or_comm]
  rfl

def keepR (x : ℕ) : Table :=
  let z := (keepEntry x).2
  (addEar (sheet (keepK x)).core.rows z.1 z.2.1 z.2.2).map keepRow

variable {V : Type} [DecidableEq V]

def KeptOut (G : Frame V) (k : ℕ) : Prop :=
  ∀ x < keepN, keepK x = k → ∀ u, ¬ G.Copy (keepR x) u

def NoExtra (G : Frame V) (P : Core) : Prop :=
  ∀ i j t, P.Port i → P.Port j → i < j → 0 < t → t < P.depth i + P.depth j + 2 →
    (t = 1 → j ∉ typed P.rows i) → ∀ w, ¬ G.Copy (addEar P.rows i j t) w

def NoTri (G : Frame V) (P : Core) : Prop :=
  ∀ i < P.rows.length, P.depth i = 2 → ∀ w, ¬ G.Copy (addTri P.rows i) w

theorem sortedCopy {G : Frame V} {R : Table} {u : ℕ → V} (c : G.Copy R u) :
    G.Copy (R.map keepRow) u := by
  refine ⟨by simpa only [List.length_map] using c.verts,
    by simpa only [List.length_map] using c.inj, ?_⟩
  intro i hi
  rw [List.length_map] at hi
  have he : typed (R.map keepRow) i = typed R i := by
    ext j
    simp [typed,List.getElem?_eq_getElem hi,keepRow_mem]
  rw [he]
  exact c.nb i hi

end Chroma.Oct
end

/- OctInspect -/
section
namespace Chroma.Oct.Inspect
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

def graph (P : Core) (e : Event) : Table :=
  if e.2.2 = 0 then addTri P.rows e.1 else addEar P.rows e.1 e.2.1 e.2.2

def digits (n z : ℕ) : List ℕ :=
  (List.range n).map fun i => (z >>> (5*i)) &&& 31

/-- The low three bits give the witness tag. Tag 3 has a seven-bit
earlier sheet number. Each vertex then takes five bits. -/
def decode (z : ℕ) : List ℕ :=
  match z &&& 7 with
  | 0 => 0 :: digits 4 (z >>> 3)
  | 1 => 1 :: digits 6 (z >>> 3)
  | 2 => 2 :: digits 6 (z >>> 3)
  | 3 =>
    let j := (z >>> 3) &&& 127
    3 :: j :: digits (sheet j).core.rows.length (z >>> 10)
  | _ => [6,z >>> 3]

def keep (R : Table) (k x : ℕ) : Bool :=
  decide (x < keepN) && (keepK x == k) && (R.map keepRow == keepR x)

def check (k : ℕ) (e : Event) (z : ℕ) : Bool :=
  let R := graph (sheet k).core e
  (k == 83 && e.2.2 == 0) || reject R k (decode z) || (z &&& 7 == 6 && keep R k (z >>> 3))

def walk (k : ℕ) : List Event → List ℕ → Bool
  | [], [] => true
  | e :: E, z :: Z => check k e z && walk k E Z
  | _, _ => false

def valid (k : ℕ) (Z : List ℕ) : Bool :=
  walk k (events (sheet k).core) Z

end Chroma.Oct.Inspect
end

/- FarData -/
section
namespace Chroma.Ten
open Survey

/-- At each pair there is at most one ten-cycle length of each parity
among the selected routes. The ten mask disambiguates lengths. -/
def unpackBook (n m : ℕ) (names : List Name) (pairs short ten block : ℕ) :
    Far.Book where
  T := {
    n := n
    read := fun i => names.getD i ⟨0,.low⟩
    row := fun i r tri => (pairs >>> (n*(r+9*tri.toNat+18*i))) % (1 <<< n) }
  m := m
  short i r := (short >>> (n*(r+9*i))) % (1 <<< n)
  ten i r := (ten >>> (n*(r+9*i))) % (1 <<< n)
  block i j r d :=
    if ((ten >>> (n*(r+9*i))) % (1 <<< n)).testBit j then
      (block >>> (n*(d+3*(r % 2+2*(j+n*i))))) % (1 <<< n)
    else 0

def bookF1 : Far.Book :=
  unpackBook 8 1 [⟨1,.mid⟩,⟨2,.mid⟩,⟨3,.low⟩,⟨5,.mid⟩,⟨6,.mid⟩,⟨7,.low⟩,⟨8,.mid⟩,⟨9,.mid⟩]
    0x7f7f7f1f1a00000000ffff7fff7f9f7a8140bfbf9f1f0f02000000ffffbfff9f7f8f7281dfdf8f070302000000dfdfdfdf8f578b5200efefcfc78303000000ffffefffcff78b7708f7f7f7c3c300000000fffff7fff7cbf70810fbfbf9f04000000000fbfbfbfbf9f2481000fdfdf9f8f870000000fffffdfff9fef97200fefefef87810000000fffffefffef97a9140
    0x808000e0659f7a8140404020e0907d8f7281000050d88c558b5200101020384cf48b77080808003c34cbf708100000020bb9f248100002020407018ef972000101000786e97a9140
    0x80000060051e3a014040002080100d0e32810000508804058b52001000200844808367080800003400c3e7001000000209b1e248100002000401008cf970000100000684683a9040
    0

def bookF2 : Far.Book :=
  unpackBook 9 2 [⟨1,.mid⟩,⟨2,.low⟩,⟨4,.mid⟩,⟨5,.mid⟩,⟨6,.low⟩,⟨7,.mid⟩,⟨8,.mid⟩,⟨9,.low⟩,⟨10,.low⟩]
    0x1feff3e9e040000000000ff7fbfdfe7d3c0800000bfdfc7e0c060000000005feff7fbf8fc983c200837fbf9fc3c1e040000001ffffeffff3fe78fd8838eff7f9f0f8380c0000007ffffdffff3e7fc71db13dfefe3c0c02010000001eff7fbfdfc795b145244fbfdfcfe3608040000007fffff7fff9ff6c51c913f7fbfdb85c2400000001fffffeffffb72be48838feff5f878300800000007f7fbfdfebf0f06010003fdfefe1f0f8380000001ffffffbfffc3e9f07200
    0x2090e5d3c0800000000028173199307840101008080784c3963f620e04020083c1913ce38ed8800000a1d9c695314524404020201c937e98a392201008008f4694af9220e0000080e1538583008000010080b0780229f07200
    0x2080e59180800000000028033010303800101000080184001606020604000083001104818090800000a189028020402440400020049130102012001000008d00142c1200c0000080e1130403008000010000b0100220f03000
    0x60000000000001c0000034000004c00000c800001100000000000042000008200000000000204000040800008080001030000000000060000000000000000000000000030000005000001b00000120000064000004c00001880000308000021800004100001820000102000000000000000001c000000000000300000000000004000000c0000000000002800001d000000b000007200000e20000054000018400007080000608000000000034000004c000005000001b000000c000000000000000000020000000000000c00000000000038000006800006900000d100000a2000000000002840000c800001100000120000064000002800001d0000000000000c000000000000000000000000006000000a00001940000000000004800008880000130000000000042000004c000018800000b00000720000000000003800000000000060000000000000800000180000000000000000000a0000212000002c0000820000000000030800002180000e200000540000068000069000000a0000194000001800000000000000000004000000c00000000000038000105000020400004080000410000182000018400007080000d100000a200000000000048000000000000a000000c000000000000000000000000000000000c00008080001030000102000000000006080000000000000000028400008880000130000212000002c00000380001050000000000000c0000000000001

def bookF3 : Far.Book :=
  unpackBook 9 2 [⟨1,.mid⟩,⟨2,.mid⟩,⟨3,.low⟩,⟨4,.mid⟩,⟨6,.low⟩,⟨7,.mid⟩,⟨8,.mid⟩,⟨9,.low⟩,⟨10,.low⟩]
    0x1feff3798800000000000ff7fbfdfe6f790240000bfdfc7e0e040000000005feff7fbf8fe9c29010037fbf9fc3c1e0e0000001ffffeffff3fe78fc9c01eff7f9f0f0780c0400007ffffdffff3e7ecf1183bdfef6780c06000000001eff7fbfdecf9193c0000fbfdfe6e3709000000007fffff7fffcddff125083f7fbf8b80c0400000001fbfdfeff7f1751c48020feff7f3f8381804000007fffffdfffe7fc7175083fdfeff1e0f0200000001ffffffbfffe3cff84240
    0x2413a6f7902400000000281711bd385202001008080784c3823f270044020083c3813c6688c1c0000483d8cc9193c000004020091c892bfe24a10000000a8de4554712008004020201f139e28ba84001008030f862cff84240
    0x2401a667902400000000280310b430500200100008018402021e06004400008302010c4080c1c000048198808191c000004000091001287824210000000a88e014051200800400020071110282a04001000030c002c4f04040
    0x32000006000000a800001c0000034000004c00000c80000110000021000004300000820000104000020c000040800008080001050000320000060000000000000000000000000030000005000001b0000012000006400000c4000008c000030800002100000c30000082000010200000000000a800001c000000000000300000000000004000000c0000000000002800001d0000039000001600000e200000c4000000000003080000608000151000034000004c000005000001b000000c000000000000000000020000000000000c000001c00001a8000006800004d00000510000132000026200002840000c800001100000120000064000002800001d0000000000000c000000000000000000030000000000000a0000114000002c00004480000888000091000021000004300000c4000008c0000390000016000001c00001a800000300000000000000000000800000000000030000085000000e000001a00004240000820000104000030800002100000e200000c4000006800004d000000a0000114000000000000300000000000000000000000000180000028000105000020c00004080000c30000082000000000003080000510000132000002c0000448000085000000e000000000000180000000000002000000600000000000808000105000010200000000000608000151000026200002840000888000091000001a00004240000028000105000000600000000000000000001

def bookF4 : Far.Book :=
  unpackBook 10 3 [⟨2,.low⟩,⟨3,.mid⟩,⟨5,.low⟩,⟨6,.mid⟩,⟨8,.low⟩,⟨9,.mid⟩,⟨10,.mid⟩,⟨11,.low⟩,⟨12,.low⟩,⟨13,.mid⟩]
    0x7fdff3fcef388c200000003ffffdffffcfffbce2b3800bfeff3f8ee0000000000002ffbfeffbfcfebbc0000000dff7fcef3880200000000037fdff7fdff3bdf20082000effbfcff3f82a0800000003fffffbffff3fffe0a9a000f7fdff3fcf8380200000003fffffdffffcfffe0e18800fbfeff3cc30080200000003effbfeffbfcf38c0e00800fdff7fcfe318c4000000003ffffff7ffff3fbc73b3002feffbdcf600800000000003fbfeffbfef73fa03282000ff7fdff3789e23000000003ffffffdffffcdee7c8c808ffbfebf2780200000000003feffbfeffafcde80800000
    0x80200403100772d38ace0000000201844febbc000000000000110474ed7c802080004010080301357de0a9a0000802004030707fd838620000000020cb3cd3840e00800020080101ce43af1cecc008000008826f53fa0328200000802004876114b9f232020000010261af4de80800000
    0x800004001003420388c60000000201040fe290000000000000110034e5108020800040000800013500e0a8200008000040007070c818020000000020c31c120406008000200001010e0023104c0008000008804f4048030800000080000484400489c2300200000102212f01600800000
    0x802000000000000c030000381e1c00e03c100250fc000d03c100230cc000c833100210c40000000000000000008231c00305e1c008131c00206e7c00c0f030000000000c07010000000000c03000000000000000000018161c00601c10000000000501c100130cc0004813100110c40004413100000000004231c0010561c004131c000000000040d0300000000004050100381e1c00e03c10018161c00601c10000000000000000000000000300c00000000000280f00009427000240f0000983f0002308c0000000000210840008221c00000000008121c00205c100250fc000d03c10000000000501c10000000000300c00000000000100400000000000180f00000000000140f0000583f000330cc0000000000310c4000c231c0010dc3000c131c00105c100230cc000c833100130cc000481310000000000280f00000000000180f000000000000802000000000000c030000380f00000000000340f000290f4000a23dc0008d3300000000000853100210c40000000000110c4000441310009427000240f00000000000140f000000000000c0300000000000000000001807000000000001407000250f400113c4c0004d3300111c44000453100000000008231c00000000004231c000983f0002308c000583f000330cc000380f0000000000018070000000000000000000200800000000000300c0000e23c0042f1f0000d23c004271d00305e1c008131c0010561c004131c0000000000210840000000000310c4000340f000290f40001407000250f400000000000300c0000000000000000000621c00000000000521c000000000206e7c00c0f03000000000040d030008221c0000000000c231c0010dc3000a23dc0008d3300113c4c0004d330000e23c0042f1f0000621c0000000000000000000802000000000000c030000000000c07010000000000405010008121c00205c1000c131c00105c100000000000853100111c4400045310000d23c004271d0000521c0000000000000000000c03000000000000000

def bookF5 : Far.Book :=
  unpackBook 10 3 [⟨1,.mid⟩,⟨2,.low⟩,⟨3,.mid⟩,⟨5,.mid⟩,⟨6,.low⟩,⟨7,.mid⟩,⟨8,.mid⟩,⟨9,.low⟩,⟨10,.low⟩,⟨11,.mid⟩]
    0x7fdff3fcff1846000000003ffffdffffcffffc619e000bfeff1fc7c0800000000002ffbfeffbfc7fbf02010000dff7f8fe0c03000000000037fdff7fdfe3fd303d10000effbfcff0f83e0401000003fffffbffff3ff3e3ff102df7fdff3f0fc1e0700000003fffffdffffcfcffc78fc40fbfeff1f070040100000003effbfeffbfc7cbcc18b400fdff7f9fe73040100000003ffffff7fffe7ffcc18f440feffbfe7f93806010000003ffffffbffff9ffce01f040ff7fdfe2781802000000003fdff7fdff7f89f46008000ffbfeff27c9e03800000003ffffffeffffc9fef80e440
    0x802004030027b9f186780000000280a0c5fbf0201000000000501738cf4c0f44000040100803c13072e3bf102d08020040f032138f1e3f10000000283a3c6cb8c18b4000200804018c9bfe3063d100040100201b19e7ca01f0400000001585e625d18020000010040260d8491ef80e440
    0x80000400002780318470000000028000c5e0d0201000000000500338000c0700000040000800c10002e00c100c08000040c002100c1e0000000000283030640081804000200004000c98c020401100040000200319600a0100400000001580c6240080000000100002600049023806000
    0x802000000000000c03000000000000e038000250fe000f03c0003a0fc0008c33800390fc0008431800000000008231800000000008130600302e0c0080b0600301e0c0080f070000000000c030000000000000000000000000006018000150fe000701c0001a07c0004c338001907c000443180000000000423180010661c00413060010260c0040b060010160c00000000000000000e03800000000000601800000000000000000000000000300c0000a03c00000000000903c00064398000983e000623980008661c00613860008260c00000000008160c000000000250fe000f03c000150fe000701c00000000000300c0000000000010040000603c00000000000503c00000000000583e000723d8000c671c00713c6000c270c0000000000c170c0000000003a0fc0008c338001a07c0004c338000a03c00000000000603c0000000000000000000802000000000000c03000000000000e03800000000000d03e0000000000289f30000000000285f300390fc00084318001907c00044318000903c00064398000503c0000000000000000000c03000000000000000000000000000601800000000000501e00000000000481e00111e6c0004c1f000000000082318000000000042318000983e00062398000583e000723d800000000000e03800000000000601800000000000200800000000000301e00000000000281e00109e6c0002c1f0000000000813060010661c00413060008661c0061386000c671c00713c600000000000d03e00000000000501e00000000000301e000000000001004000000000001806000000000001c0700302e0c0080b060010260c0040b060008260c0000000000c270c00000000000000000289f300000000000481e00000000000281e000000000001806000000000000000000000000000c0300301e0c0080f070010160c00000000008160c0000000000c170c00000000000000000285f300111e6c0004c1f00109e6c0002c1f000000000001c07000000000000c03000000000000401

def bookF6 : Far.Book :=
  unpackBook 10 3 [⟨1,.low⟩,⟨3,.low⟩,⟨4,.mid⟩,⟨6,.low⟩,⟨8,.low⟩,⟨9,.mid⟩,⟨10,.low⟩,⟨11,.mid⟩,⟨12,.low⟩,⟨13,.mid⟩]
    0x7fdff3fce739cc120080003ffffdffffcf7b9ce1b0480bfeff3dce1384c000000002ffbfeffbdce7384c120000dff7fcff3ccf30880200003fffff7ffff3eef30ce2200effbfcfb0cc330000000003bfeffbfefb3cc330880000f7fdff3f8ee180401000003fffffdffffcfefa040d000fbfeff1c862180000000003effbfeffbec72980008000fdff7b9ce13048000000003f7fdff7bdce7384c120000feffbfe6f1bc02008000003ffffffbffff9bdca009800ff7fdfe2308c00000000003fdff7fdff7b88d00001000ffbfeef30cc220000000003feffbfeefb3cc330880000
    0x80200403180422618641200000020885806084c12000020080100c3008b44318880000000812c83003308800000802004071127ba800340000000028da641298000800000000442160986130480000040100243909b5c800980000000015cd622340000400000000422c8344330880000
    0x80000400180002610401200000020805800084c1000002000010003000344200880000000810c8000330800000080000404102382000040000000028d0400218000000000000442060804130080000040000242001b40000800000000015c8002300000000000000422c0044230080000
    0x802000000000000c03000000000000b43f900000000009437900230ce0000000000210c60000000000208c60000000000304c38000000000302c38000000000303c3c00847790000000000c03000000000000000000000000000609cf0000000000509cf00130ce0000000000110c6000000000000000000421080010443800000000010243800000000010343c00447790000000000b43f90000000000609cf0000000000200800000000000300c0000e03c40000000000d03c40000000000d83e400229cf0008631c00000000008230c00000000008130c00000000000000000943790000000000509cf0000000000300c0000000000000000000601c40000000000501c40000000000581e400129cf0004631c00000000004230c000000000000000001044100230ce0000000000130ce00000000000e03c40000000000601c4000000000000000000802000000000000c03000000000000e038000271dc0000000000231cc0000000000211c4000000000210c60000000000110c600000000000d03c40000000000501c4000000000000000000c0300000000000000000000000000060180001c4780000000000131cc0000000000111c4000000000208c600000000000000000042108000d83e400229cf000581e400129cf00000000000e0380000000000060180000000000000000000c43800000000000a4380000000000191e4000000000304c3800000000010443800000000008631c00000000004631c0000000000271dc00000000001c47800000000000c4380000000000000000001004000000000001806000000000001c0700302c3800000000010243800000000008230c00000000004230c0000000000231cc0000000000131cc00000000000a4380000000000000000001806000000000000000000000000000c0300303c3c00847790010343c00447790008130c0000000000000000010441000211c40000000000111c40000000000191e40000000000000000001c07000000000000c03000000000000000

def bookF7 : Far.Book :=
  unpackBook 11 3 [⟨1,.low⟩,⟨3,.low⟩,⟨4,.mid⟩,⟨5,.mid⟩,⟨6,.low⟩,⟨7,.stem⟩,⟨7,.wing⟩,⟨8,.low⟩,⟨9,.mid⟩,⟨10,.low⟩,⟨11,.mid⟩]
    0x1ffbff3fe7f0fe0780c0180007ffffefffff9febf81f23c060bff7fcff07c0f81a0000000017feffdffbfc7f03e0780c00037feffcff1fa3700c008000007fffffbffffe7fbfc1b0ce060effdff37c0e80c00000000001dffbff7feff9be8f064230193dffbff3fc3f87e07801000007fffffefffff9fedfe7f33d98fbff7fcff0fe1f81e00400001ffffffdffffe7fb7f9fccf663f7fefecfc0700c00000000007effdffbff7f67f1399ec4064feffdff3fe1ec3c0000000001fffffff7ffff9ffcf67b3019bfdffbff3f87f0160200000007ffffffefffff9fcf7e0b3098ffbff7fc1e03c018000000001ff7feffdffb7e0f20780c8023ff7febf81f03c060000000007feffdffaff1fc0f81e030000
    0x100200200c0600ac201c83018000000803608c00140f018000100200201c0a11be41a0ce060000000883714d3478321180c8100200201e0240b439f4cf660100200803c04816873e99ecc0000002207716671399ec40640100200801e10c3e7b3d980cc0100200203c06743cf82cc2600000000b8760c1840f01900400000080ac11840381e030000
    0x100000200006000c201802018000000802608000140f000000100000201008108c40200200000000088261011018000000081000002012000084207001000100000802400010840e002000000002203310040380200000010000080061001878000000001000002030007400602002000000000b860001800c00000000000080ac000403018000000
    0x20040000000000000c0180000700f0200000000001a03c080000000000000000003607f100000000000d41fc400690f220020961f0000000000081587c00406c0e0000000000100b0180000000000401c060000000000000000000c018000000000000000000000c01c0800000000002807020000000000000000000580fc400000000001503f1000a41c880042587c000000000010561f00081b0380000000000202c06000000000000000000040280400700f0200000000000c01c0800000000000000000008010000000000000300600001c03e000000000000680f800000000000000000000c8190000000000003306600010770e0000000000040dc18000000000010170200000000001a03c0800000000002807020000000000000000000300600000000000000000000030078000000000000a01e00000000000000000000120240000000000004c0980002504f00050de1c0008370600000000000205c080000000000000000003607f100000000000580fc4001c03e000000000000300780000000000000000000020040000000000000c0180000501e0000000000001607c000000000000000000002a0fe000000000000a43f80000000000060bf100000000000d41fc400000000001503f1000680f8000000000000a01e000000000000000000000c018000000000000100200000c078000000000000381f000000000000000000000683f800000000000190fe00000000000142fc400690f220020961f000a41c880042587c00000000000c819000000000000120240000501e0000000000000c0780000000000000000000000000000000000000300600001403c000000000000480f00000000000091722000000000000000000081587c000000000010561f00000000000330660000000000004c0980001607c000000000000381f0000000000000000000003006000000000000040080000300f0000000000000a03c0000000000002c0f80000000000406c0e0000000000081b038000000000010770e000000000002504f00050de1c000000000002a0fe000000000000683f80001403c000000000000300f00000000000000000000020040000000000000c018000000000000380700100b0180000000000202c060000000000040dc18000000000008370600000000000000000000a43f800000000000190fe0000480f0000000000000a03c000000000000000000000c01800000000000000000000000000000600c00401c0600000000000000000004028040010170200000000000205c08000000000000000000060bf100000000000142fc4000917220000000000002c0f80000000000000000000038070000000000000600c0000000000000000

def bookF7plus : Far.Book :=
  unpackBook 11 3 [⟨1,.low⟩,⟨3,.low⟩,⟨4,.mid⟩,⟨5,.mid⟩,⟨6,.low⟩,⟨8,.low⟩,⟨9,.mid⟩,⟨10,.low⟩,⟨11,.mid⟩,⟨13,.low⟩,⟨14,.mid⟩]
    0x1ffbff3fe7fce79cf30e400807ffffe7feff9cfb9e61c80100bff7fcff9cf39e61c801000017feff9ff39e73cc39002000037feffcff9f33e618c01802007fffffbffffe7eef98738c400effdff3f61cc3982200000001dffbff7fefd9f30e418000003dffbff3fc7b8740c008000007fffffefffff9fafc0303e000fbff7fc7d0e20c00000000001f7feffdfbbe63caf0040b0013f7feff8f704c0900000000007effdffbef79c73d261cb4004feffdff3fe1f8370000000001fffffff7ffff9efc9c72f001bfdffbff3f87f0640880000007ffffffefffff9fcf5e023038ffbff7fc660cc180200000001ff7feffdffbde332418008023ff7feef98730c600800000007feffdffbbf67cc3906000000
    0x10020000080000200000000000000000000000000000000000100200200c18022c80708c000000000809620c00500c000000100200201c2244b90080f8000000000a03444495e008160020000000a0170461d261cb40040100200801e04c0e4e397800c0100200203c064d393808c0e00000000a6748c06403001004000000208b106403806000000
    0x10000000000000000000000000000000000000000000000000100000200018000c806008000000000808620000500c0000001000002010204081008008000000000a020404106000000020000000a0030401026008000001000008006040004e000000001000002030004d00000800800000000a6600006000000000000000208b000403000000000
    0x20040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008010000000000000300600001c03c200000000000680f0800000000001b03e20008919f0000000000021467c0010630e00000000000408c1800000000001013060000000000000000000000000000000000000000000000000000300600000000000000000000030070800000000000a01c2000000000002c07880012467c000000000004519f000218c3800000000000823060000000000000000000102204000000000000000000000000000000000001c03c200000000000300708000000000000000000020040000000000000c01800000000000038070000000000000f01e0000471ce0000000000010c71800000000000411c200000000000000000000000000000000000000000000680f0800000000000a01c200000000000000000000c01800000000000000000000000000000600c0000000000001c0380000d01f00014c79c000231c60000000000008470800000000000000000000000000000000000000000001b03e20008919f0002c07880012467c0000000000038070000000000000600c00000000000000000000000000000300600001403c000000000000480f000000000000311e2000000000000000000000000000000000000000000000000000021467c000000000004519f000000000000f01e0000000000001c0380000000000003006000000000000040080000300f0000000000000a03c0000000000002c0f8000000000000000000000000000000000000000000010630e00000000000218c3800000000000471ce000000000000d01f00014c79c0001403c000000000000300f00000000000000000000020040000000000000c0180000000000003807000000000000000000000000000000000000408c1800000000000823060000000000010c71800000000000231c6000000000000480f0000000000000a03c000000000000000000000c01800000000000000000000000000000600c000000000000000000000000000000000001013060000000000000000000102204000411c20000000000008470800000000000311e20000000000002c0f80000000000000000000038070000000000000600c0000000000000000

def bookF8 : Far.Book :=
  unpackBook 11 4 [⟨1,.mid⟩,⟨2,.mid⟩,⟨4,.low⟩,⟨5,.mid⟩,⟨6,.mid⟩,⟨7,.low⟩,⟨8,.mid⟩,⟨9,.mid⟩,⟨10,.mid⟩,⟨11,.mid⟩,⟨12,.low⟩]
    0x1ffbff3f63e478040000000003ff7feffdff9fb5f81c004010bff7fcff8ff1f61e008000001fffffdffffe7ff7f9f84f00437feffdfe3fc3f018030000007fffffbffffeff3fe9e0cc070effdffbff1fc3c03000000001ffffff7ffffdffcfa7e3121c3dffbff3fc7f87e02000000007fffffefffff9feffe3d3918dfbff7fc7f03e0680800000001f7feffdffbfe3fa9f8f4a4627f7feff9ff0fc1b03602000007ffffffbffffcffe7e3db9f8dfeffdff9fc3786e0480000001fffffff7ffffcfe7bf3f1a1cbfdffb7e6f04e0080000000007fbff7feffdbf3f923c804050ffbff7febf87f01c000000001fffffffdfffff5fd0fd0e4023ff7feffdff13c018020000007fffffffbffffe7fa1e84c870
    0x20460c42d5e07001004100200801c00826873d09e008100200003806813ce980cc070100200000e02c3e4d3f1890e0100200201c0240bef8f4e4634000000a037046551f1e948c48100200801e04c9e1239b9f8d0100200203c86113979f8d0e4000004088748cfa48f20101400100200101e02b8a1fa1c80400100200001d867ca1a84c870
    0x2042040245806000004100000800400020830d00c008100000003000810cc0000c03010000000060203848060000001000002010004086e02000010000000a023000501c04800800100000800604090000980f00010000020308001094090000000000408064804a008000010001000001014003880e000000001000000015844c002008000
    0x600c01c1280700e0800000000901e03f280000000000000001103f07e58490f33f420fc1fd60a43cc7d0c3f87fd0000000040c8198f8000000010120260e80501b038000000000000000100603e0700000000600c01c100000000080100600601c038000000000140780fc20000000000000000240fc1f871263cefc883f07f1c298f39f230fe1ff4000000018330673e00000000604c09c3b01606e0e00000000403c07c180000000280700e0800000000601c0380000000000000000004008010000000000180301f84a01e0fc200000000240783f8d24e79df8981f0ffb4539e73ea19c339f00000000282704e1c0000000020440fc38000000000000000040480f83901e03f280000000140780fc20000000000000000180301f84000000002004008018038070000000000500e01e0000000001603c07e000000000000000002a07e0fc0000000008490f7bc41083bce000000000000000008110278c00000001103f07e500000000240fc1f84a01e0fc200000000180380700000000000000000010020060000000000600c03c0000000001c0380fc0d01f07e0000000003207c9f9113f27ef000000000421c779c208e13c6000000008490f33f420fc1fd71263cefc883f07f1240783f8d24e79df8500e01e000000000000000000600c03c00000000000000000000000000300601f01403c0f8000000000480f23e0000000000000000008871df7042384f98000000020a43cc7d0c3f87fdc298f39f230fe1ff4981f0ffb4539e73e1603c07e000000000000000001c0380fc000000000300601f000000000040080300300f01e0000000000a03c878000000000000000001687d0fc0ac3f87e000000000000000040c8198f8000000018330673ea19c339f000000000000000002a07e0fc0d01f07e0000000001403c0f8000000000300f01e000000000000000000200400c0000000000c0190f00740e87e000000000000000000d81f0fc000000010120260e00000000604c09c3a82704e1c000000000000000008490f7bc3207c9f9113f27ef0480f23e0000000000a03c878000000000000000000c0190f0000000000000000000d01a078000000000000000001603c0f80501b0380000000301606e0e0000000020440fc380000000041083bce00000000000000000421c779c0000000008871df70000000001687d0fc0740e87e0000000000d01a07800000000000000000080100200600e038000000000000000100603e07403c07c18000000000000000040480f830000000008110278c208e13c600000000042384f98000000000ac3f87e000000000000000000d81f0fc0000000001603c0f00600e038000000000000000000400801

def bookF9 : Far.Book :=
  unpackBook 11 4 [⟨2,.mid⟩,⟨3,.mid⟩,⟨4,.low⟩,⟨5,.mid⟩,⟨6,.mid⟩,⟨7,.low⟩,⟨8,.mid⟩,⟨9,.mid⟩,⟨10,.low⟩,⟨11,.mid⟩,⟨12,.mid⟩]
    0x1ffbff7fe3fc7f078030040007ffffefff7faff8fe07a0c008bff7fe7f8ff1fe1f80c018001fffffdfffff3fd3f0184300037feff9fe1fc0f018010000006ffdffbfd7f8fe0f006008000effdffbfe1fc3e03800000001ffffff7ffffdfc4f87f11c1c3dffbff3fc7f07e03004000007fffffefffff9fefe23c3988efbff7fc7f03c0780400000001f7feffdffbfe3fa988b0a222bf7feff9ff0fc1f01c01800007ffffffbffffcffe7e3fb888efeffdff9fc3f83e0380200001fffffff7ffffcfe7ff1d1d1c7fdffbfe3f03e0280000000007fbff7feffdff1d9534445051ffbff7fcff8fe0b0020000001fffffffdffffe77f4f119c1c7ff7feffdfe17c070000000007fffffffbffefe9f23f83880e
    0x100200000c008060380681002100200201c020020000080000000000801400e00c004008000100200001e02c02443f88e0e0100200201c0640be08d0e6238000000a0370c6152116144450100200801e04c1e463cb888e0100200203c06413c78c8e8e20000000a0760c6254d11141440100200801c04c3e9623383880100200003c069123f83880e
    0x10000000040000403000010001000002010000000000000000000000800400600000400000010000000160000044070000001000002010044006001004000000000a02308000200200000010000080060401044040000001000002030004104404000000000000a06200220080000000010000080040443010010000001000000034001101c000000
    0x100200400c01c0380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081903f9f80000000202407e1e0000000080501f838000000000000000100600f07c01c0380000000000000000008010030000000000300601c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300601c000000000000000000300601f000000000000000000500f03e0000000001203c0fc0000000004c0f83fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300601f00000000000000000020040080180380f0000000000500e03e0000000001603c0fe000000000000000002a07e1fc0000000008430f7bc00000000208c3de7102606f380000000000000000000000000000000000000000000000000500f03e0180380f00000000000000000010020060000000000600c03c0000000001c0380fc0d01f07e0000000003207c1fc0000000008479ef380000000000000000104f0de7000000000000000000000000000000000000000001203c0fc0500e03e000000000000000000600c03c00000000000000000000000000300601f01403c0f8000000000480f03f0000000001303e0fe00000000000000000213c37dc000000000000000000000000000000000000000004c0f83fc1603c0fe000000000000000001c0380fc000000000300601f000000000040080300300f01e0000000000a03c07c0000000002c0f81f800000000000000000541f83f81903f9f800000000000000000000000000000000000000000000000002a07e1fc0d01f07e0000000001403c0f8000000000300f01e000000000000000000200400c0000000000c0180f8000000000380703f01a03c1f80000000202407e1e000000000000000000000000000000000000000000000000008430f7bc3207c1fc000000000480f03f0000000000a03c07c000000000000000000c0180f800000000000000000000000000600c03c0280701e0000000080501f8380000000000000000000000000000000000000000000000000208c3de708479ef38000000001303e0fe0000000002c0f81f800000000000000000380703f0000000000600c03c000000000080100600601c038000000000000000100600f07000000000000000000000000000000000102606f380000000000000000104f0de7000000000213c37dc000000000541f83f01a03c1f8000000000280701e0000000000601c038000000000000000000400801

def bookF10 : Far.Book :=
  unpackBook 11 4 [⟨0,.low⟩,⟨1,.mid⟩,⟨2,.mid⟩,⟨3,.low⟩,⟨4,.mid⟩,⟨5,.mid⟩,⟨6,.low⟩,⟨7,.mid⟩,⟨8,.stem⟩,⟨8,.wing⟩,⟨9,.mid⟩]
    0x1ffbff7fcff81e030020000007ffffefffffbfeffe0f3f981cbff7fe7fcff07c0f80e000001fffffdfffff3ffff83effe0737feff9ff3fc1f03e038000007fffffbffffcffffe0fbff81ceffdff9ff3f03c01802000001ffffff7ffffcffff81efce073dffbfe3fc1c03002000000007bff7feffdff1ff4e05bd1014fbff7fcff87e0fc0c00000001ffffffdffffe7ff3f1ffc6073f7feffcfe1fc1f00e00000007ffffffbffffe7f3ff8f8e7e3feffdff1f80f00c0180000001fdffbff7feff8fca7a2629e8bfdffbfe7fc3f0380700000007ffffffefffff3ff9f8dce7e3ffbff7fe7f07e0f8000000001fffffffdfffff3f9bfcfc6073ff7fe7f8fc018020000000007feffdffbff3fcfe40d3d1014
    0x100200001802f0be782cfe607100200200c0260fc1045ffc0e100200801804c1f8208bff81c100200200c0e43fe40d7e7038000000a0171c67d2816f44050100200801e04c0e4e3ff8c0e0100200203c06413e38f8e7e30000000a0770c725251314f440100200801e04e3e463739f8c0100200203e064137f9f8c0e00000100a073ccfa40d3d1014
    0x100000001000f0806020020001000002000026080004407000100000800004c10000880e00010000020000e4206001004000000000a0031c04020020000001000008006040004e060000001000002030004106003800000000000a06300120000300000010000080060423000070000001000002032000107c000000000001008063c002008000000
    0x10020040100000000600e03f040000000140380fc100000000480983f040000000110260fe1000000004609c3fe60cc1f8fe0000000081303e0f80000000202c0f81e000000000000000040380703c0000000100600c0300000000600e03f04000000008010030000000000300600c0000000000a01e07c100000000240781f8400000000981f07f94a0fe3fc80000000104f0ffbe0000000040bc3fe78000000000000000080f81fcf00000000201e03f0c0000000140380fc100000000300600c00000000004008030000000000180781f0400000000501e07e1000000001607c1fe4a83f8ff200000000213c3fef80000000082f0ff9e0000000000000000103e07f3c0000000040780fc300000000480983f0400000000a01e07c100000000180781f0400000000200400c0000000000c018038000000000380700f81a03e07c000000000640f81f80000000010b33fe78000000000000000020e61fcf00000000081983f0c0000000110260fe100000000240781f8400000000501e07e1000000000c01803800000000000000000000000000600c03e0280781f0000000000901e07e0000000002607c1fe0000000000000000043987fbc0000000010660fe3000000004609c3fe400000000981f07f9000000001607c1fe400000000380700f8000000000600c03e000000000080100600601e03c000000000140780f8000000000581f03f800000000000000000a83f87f000000000290ff1fe0cc1f8fe000000004a0fe3fc800000000a83f8ff2000000001a03e07c000000000280781f0000000000601e03c0000000000000000004008018000000000180301f0000000000700e07f03407c3f8000000000c81f8fe0000000081303e0f80000000104f0ffbe00000000213c3fef800000000640f81f8000000000901e07e000000000140780f800000000000000000180301f000000000000000000000000000c01807c0500f03e0000000001203e0f80000000202c0f81e0000000040bc3fe780000000082f0ff9e0000000010b33fe78000000002607c1fe000000000581f03f800000000000000000700e07f0000000000c01807c000000000100200c00c03c078000000000280f81e000000000000000040380703c0000000080f81fcf00000000103e07f3c0000000020e61fcf00000000043987fbc000000000a83f87f03407c3f8000000000500f03e0000000000c03c0780000000000000000008010030000000000300703c0000000100600c0300000000201e03f0c0000000040780fc300000000081983f0c0000000010660fe3000000000290ff1fc0c81f8fe0000000001203e0f8000000000280f81e000000000000000000300703c0000000000000000

def bookF10plus : Far.Book :=
  unpackBook 12 4 [⟨0,.low⟩,⟨2,.low⟩,⟨4,.low⟩,⟨5,.mid⟩,⟨6,.mid⟩,⟨7,.low⟩,⟨8,.mid⟩,⟨9,.mid⟩,⟨11,.low⟩,⟨12,.mid⟩,⟨14,.low⟩,⟨15,.mid⟩]
    0x727727327327321321320200000ffffff3ffbff3f9bf93f02c0040b27b27327321321320200000000bffbff3ff3f93f93f02c0040000d27d27c27c27c24c24c20800000ffffffcffeffcfcefcc78818010e27e27c27c24c24c20800000000effeffcffcfccfcc78818010000000000000000000000000000000fffffff7fffff7ee9fc7c88f070000000000000000000000000000fffffffbfffff9ff7ee8fc7088ff07f07f07f02f02f00a00000000fdffdffdffdff8ff52a8a050088000000000000000000000000000fffffffefffffcfff3b8f37028f000000000000000000000000000ffffffff7fffff3bcf3f128f070f23f23f21b01300200000000000ffbffbffbbfb3f12cb0d0088050f25f25f20a20020000000000000ffdffdffdafd0f80fd070088050f26f26f24e04c00800000000000ffeffeffeefec7c89e058088050
    0x8008000008000008000000000000000000000000000000000000002002000002000002000000000000000000000000000000000000000800800010e106209307c08f0700400400200e109107e08f07008f0000000500dd08d05208a05008801001002003c04c0f308f07008f00800800403c03204e0f108f07000000000a03a03104b0d00880500000000050050880fd0700880500000000820e2064096058088050
    0x80000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000008000000106000201000c00000004000002008101000e00000000000000005008d00000200000000001000002000c04008300000000000800000403000204008100000000000000a030001040080000000000000005000088070000000000000000082060004010008000000
    0x800800c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002002003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800800810c00e10e10000000000a00e10f10000000000b00f10fd0000000000000000000a80fd0fd0000000000870875ef0000000000830831e70000000000810810e30000000000000000000000000000000000000000000000000000000000000000000000000c00e10e10000000000000000000400400600000000000600600f10000000000700700fd06807c0fd00000000006407c0ff0000000000430e31e70000000000410e10e30000000000000000000000000000000000000000000000000000000000000000000000000000000000a00e10f10000000000000000000600600f100000000000000000000000000003003007c02803c07c00000000002403c07e0000000000230e31f70000000000210e10f30000000000000000000000000000000000000000000000000000000000000000000000000000000000b00f10fd0000000000000000000700700fd00000000003003007c00000000001001003001803c03c00000000001403c03e00000000001603e43f0000000000310f10ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80fd0fd06807c0fd00000000002803c07c00000000001803c03c00000000000000000000800800c00000000000c00c03e00000000000e00e43f00000000000f00f5bf0000000000000000000000000000000000000000000000000000000000000000000000000000000000870875ef06407c0ff00000000002403c07e00000000001403c03e00000000000000000000c00c03e00000000000000000000000000000600640f00000000000700758f0000000000000000000000000000000000000000000000000000000000000000000000000000000000830831e70430e31e70000000000230e31f700000000001603e43f00000000000000000000e00e43f00000000000600640f0000000000000000000000000000030031870000000000000000000000000000000000000000000000000000000000000000000000000000000000810810e30410e10e30000000000210e10f30000000000310f10ff00000000000000000000f00f5bf00000000000700758f000000000003003187000000000000000000

def book (P : Core) : Far.Book :=
  if P = F1 then bookF1 else
  if P = F2 then bookF2 else
  if P = F3 then bookF3 else
  if P = F4 then bookF4 else
  if P = F5 then bookF5 else
  if P = F6 then bookF6 else
  if P = F7 then bookF7 else
  if P = F7plus then bookF7plus else
  if P = F8 then bookF8 else
  if P = F9 then bookF9 else
  if P = F10 then bookF10 else
  bookF10plus

end Chroma.Ten
end

/- FarRoads -/
section
namespace Chroma.Ten.FarRoads
open Survey Contact

abbrev Site := ℕ × ℕ

def point (B : Far.Book) (i : ℕ) : Site :=
  let x := B.T.read i
  (x.root, number x)

def lanes (P : Core) (x : Site) : List Site :=
  let i := x.1
  if x.2 = 0 then
    (P.rows[i]?.getD []).map (fun k => (k,0)) ++ (if 1 < P.width i then [(i,1)] else [])
  else if x.2 = 1 then (i,0) :: (if P.depth i = 2 then [(i,2),(i,3)] else [])
  else [(i,1)]

def way (P : Core) (x : Site) (w : ℕ) : ℕ → Site
  | 0 => x
  | i+1 =>
    let y := way P x w i
    (lanes P y).getD ((w >>> (2*i)) % 4) y

def fresh (p : ℕ → Site) (t : ℕ) : Bool :=
  (List.range (t+1)).all fun i => (List.range i).all fun j => p i != p j

def span (f : Site → ℕ) : List Site → ℕ
  | [] => 0
  | x::l => f x ||| span f l

def halo (P : Core) (B : Far.Book) : ℕ → Site → ℕ
  | 0, x => joinBits (fun i => if point B i = x then 1 <<< i else 0) B.T.n
  | h+1, x => span (halo P B h) (x :: lanes P x)

def meets (P : Core) (B : Far.Book) (p : ℕ → Site) (t d : ℕ) : ℕ :=
  if d+1 < B.m then joinBits (fun i => halo P B (B.m-2-d) (p i)) (t+1)
  else 0

def agrees (a b : ℕ) : Bool := a == 0 || (a &&& b) == a

/-- Each unordered pair uses one sixteen-bit path word per parity.
The word gives successive exits in base four, low positions first. -/
def claim (P : Core) (B : Far.Book) (c i j r : ℕ) : Bool :=
  let a := min i j
  let b := max i j
  let w := c >>> (16 * (r % 2 + 2*a + b*(b+1)))
  let p := way P (point B a) w
  let t := 8-r
  p t == point B b &&
    (fresh p t && (List.range 3).all fun d => agrees (B.block i j r d) (meets P B p t d))

def test (P : Core) (B : Far.Book) (c : ℕ) : Bool :=
  (List.range B.T.n).all fun i => (List.range 9).all fun r =>
    agrees (B.short i r) (joinBits (fun a => B.ten i (r+a)) (9-r)) &&
    (bits B.T.n (B.ten i r % (1 <<< B.T.n))).all fun j => claim P B c i j r

end Chroma.Ten.FarRoads
end

/- FarProofC -/
section
namespace Chroma.Ten
open Survey

theorem pass_F8 : Far.pass (book F8) = true := by decide +kernel

theorem pass_F9 : Far.pass (book F9) = true := by decide +kernel

theorem pass_F10plus : Far.pass (book F10plus) = true := by decide +kernel

end Chroma.Ten
end

/- FarProofD -/
section
namespace Chroma.Ten
open Survey

theorem pass_F10 : Far.pass (book F10) = true := by decide +kernel

end Chroma.Ten
end
