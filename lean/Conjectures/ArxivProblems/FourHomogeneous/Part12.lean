import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part02
import Conjectures.ArxivProblems.FourHomogeneous.Part03
import Conjectures.ArxivProblems.FourHomogeneous.Part04
import Conjectures.ArxivProblems.FourHomogeneous.Part05
import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part07

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- QuadDemand -/
section
/-! Pinning the first pair to (0,1) leaves six free digits.
The bit sets for these digits are the three-port planes. -/
namespace Chroma.Border.Quad

def tail (p : Border 4) : Border 3 := fun i => p i.succ

def edge (i j : Fin 3) : ℕ := ThreeCut.permit j i &&& ThreeCut.permit i j

def path (i j : Fin 3) : ℕ :=
  anyHue fun t => acceptsMask i t &&& acceptsMask j t

def head (j : Fin 3) : ℕ := box j.val (0 : Hue).val (1 : Hue).val

def demand (n : ℕ) : ℕ :=
  if n = 6 ∨ n = 8 then goodMask &&& (head 0 &&& edge 1 2)
  else if n = 10 then goodMask &&& (head 0 &&& path 1 2)
  else if n = 12 then
    goodMask &&& ((head 0 &&& path 1 2) ||| (head 1 &&& path 0 2))
  else goodMask

variable {p : Border 4} {w : ℕ}

private theorem head_edge (hw : w < 4096) (hp : Border.read w = tail p)
    (h : p 0 = (0,1)) (j : Fin 3) :
    (head j).testBit w = true ↔ p.PairEdge 0 j.succ := by
  have hj : 2 * j.val < 6 := by omega
  have hk : 2 * j.val + 1 < 6 := by omega
  have ha : pickHue w (2 * j.val) = (p j.succ).1 := congrArg Prod.fst (congrFun hp j)
  have hb : pickHue w (2 * j.val + 1) = (p j.succ).2 := congrArg Prod.snd (congrFun hp j)
  simp only [head, box, reject_iff hw, Nat.testBit_or, Bool.or_eq_true, not_or,
    plane_hue_iff hj hw (0 : Hue), plane_hue_iff hj hw (1 : Hue),
    plane_hue_iff hk hw (0 : Hue), ha, hb, PairEdge, Accepts, h]
  exact ⟨fun he => ⟨he.1, Ne.symm he.1.1, Ne.symm he.2⟩, fun he => ⟨he.1, he.2.2.symm⟩⟩

private theorem tail_edge (hw : w < 4096) (hp : Border.read w = tail p) (i j : Fin 3) :
    (edge i j).testBit w = true ↔ p.PairEdge i.succ j.succ := by
  rw [edge, Nat.testBit_and, Bool.and_eq_true, ThreeCut.permit_iff hw,
    ThreeCut.permit_iff hw, hp]
  rfl

private theorem tail_path (hw : w < 4096) (hp : Border.read w = tail p) (i j : Fin 3) :
    (path i j).testBit w = true ↔ p.PairPath i.succ j.succ := by
  simp only [path, anyHue_iff, Nat.testBit_and, Bool.and_eq_true, acceptsMask_iff hw, hp]
  rfl

theorem demand_bit {n : ℕ} (h : p 0 = (0,1)) (hg : p.Good) (ht : goal n p) :
    (demand n).testBit (write (tail p)) = true := by
  have hw := write_lt (tail p)
  have hp := read_write (tail p)
  have ha : goodMask.testBit (write (tail p)) = true := by
    rw [goodMask_iff hw, hp]
    exact fun i => hg i.succ
  unfold demand
  unfold goal at ht
  split_ifs at * <;>
    simp only [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true,
      ha, true_and, head_edge hw hp h 0, head_edge hw hp h 1, tail_edge hw hp,
      tail_path hw hp] <;> exact ht

end Chroma.Border.Quad
end

/- QuadLane -/
section
/-! Each of the eight changes of palette has a block of 4096 bits.
Intersect the three tests using the same palette, then take the union
over the changes. The lookup key is the pair at just one port. -/
namespace Chroma.Border.Quad
open ThreeCut

def changes : List ℕ := [198,54,78,30,135,39,75,27]

def stack (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => (f k &&& ((1 <<< 4096) - 1)) ||| (stack f ks <<< 4096)

private theorem ones (n w : ℕ) :
    (((1 : ℕ) <<< n) - 1).testBit w = decide (w < n) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

private theorem stack_bit {w : ℕ} (hw : w < 4096) (f : ℕ → ℕ) (ks : List ℕ) (i : ℕ) :
    (stack f ks).testBit (w + 4096*i) = true ↔
    ∃ k, ks[i]? = some k ∧ (f k).testBit w = true := by
  induction ks generalizing i with
  | nil => simp [stack]
  | cons k ks ih =>
    rw [stack, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, ones,
      Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
    cases i with
    | zero => simp [hw, not_le.mpr hw]
    | succ i =>
      have he : 4096 ≤ w + 4096*(i+1) := by omega
      have hs : w + 4096*(i+1) - 4096 = w + 4096*i := by omega
      simp only [he, not_lt.mpr he, hs, and_false, false_or, true_and, ih, List.getElem?_cons_succ]

def column (i x : ℕ) : ℕ :=
  stack (fun k => box i (bitPair k (x % 4)) (bitPair k (x / 4))) changes

def lookup (i : ℕ) : ℕ → ℕ
  | 0 => column i 0
  | x + 1 => column i (x + 1)

def block (q i j : ℕ) : ℕ := lookup i (bitPair q j + 4 * bitPair q (j+1))

private theorem block_bit {w : ℕ} (hw : w < 4096) (q i j d : ℕ) :
    (block q i j).testBit (w + 4096*d) = true ↔ ∃ k, changes[d]? = some k ∧
      (box i (bitPair k (bitPair q j)) (bitPair k (bitPair q (j+1)))).testBit w = true := by
  have h (x : ℕ) : lookup i x = column i x := by cases x <;> rfl
  have ht : bitPair q j < 4 := Nat.mod_lt _ (by decide)
  simp only [block, h, column, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
    Nat.add_mul_div_left _ _ (show 0 < 4 by decide), Nat.div_eq_of_lt ht,
    zero_add, stack_bit hw]

def joint : ℕ → ℕ
  | 0 => 0
  | v+1 =>
    let q := v+1
    if bitPair q 0 = 0 ∧ bitPair q 1 = 1 then
      block q 0 2 &&& block q 1 4 &&& block q 2 6
    else 0

def expose (x : ℕ) : ℕ :=
  unionBits (fun i => x >>> (4096*i)) [0,1,2,3,4,5,6,7]

theorem expose_sound {w : ℕ} (hw : w < 4096) {ws : List ℕ}
    (h : (expose (unionBits joint ws)).testBit w = true) :
    ∃ q ∈ ws, read q 0 = (0,1) ∧ ∃ k ∈ changes,
      (fitMask (recolor k (tail (read q)))).testBit w = true := by
  obtain ⟨i, _, hi⟩ := (unionBits_iff _ _ _).mp h
  rw [Nat.testBit_shiftRight, Nat.add_comm, unionBits_iff] at hi
  obtain ⟨q, hq, hf⟩ := hi
  cases q with
  | zero => simp [joint] at hf
  | succ q =>
    rw [joint] at hf
    split at hf
    · rename_i h0
      simp only [Nat.testBit_and, Bool.and_eq_true, block_bit hw] at hf
      obtain ⟨⟨⟨k, hk, ha⟩, l, hl, hb⟩, m, hm, hc⟩ := hf
      rw [hk, Option.some.injEq] at hl hm
      subst l
      subst m
      refine ⟨_, hq, Prod.ext (Fin.ext h0.1) (Fin.ext h0.2), k, List.mem_of_getElem? hk, ?_⟩
      rw [fitMask, allPorts, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true]
      exact ⟨⟨ha, hb⟩, hc⟩
    · simp at hf

end Chroma.Border.Quad
end

/- QuadCheck -/
section
/-! Both first pairs are named (0,1) independently. This leaves eight
changes of the inner palette that fit the outer pair. -/
namespace Chroma.Border.Quad
open ThreeCut

def check (n : ℕ) (ws : List ℕ) : Bool :=
  demand n &&& expose (unionBits joint ws) == demand n

private theorem valid : ∀ k ∈ changes,
    (pickHue k 0 ≠ 0 ∧ pickHue k 0 ≠ 1) ∧
    ((0 : Hue) ≠ pickHue k 0 ∧ (0 : Hue) ≠ pickHue k 1) ∧
    ∀ x y : Hue, pickHue k x.val = pickHue k y.val → x = y := by decide +kernel

private theorem fits {q k : ℕ} {p : Border 4} (hp : p 0 = (0,1))
    (hq : read q 0 = (0,1)) (hk : k ∈ changes)
    (hf : (fitMask (recolor k (tail (read q)))).testBit (write (tail p)) = true) :
    ∃ e : Equiv.Perm Hue, p.Fits ((read q).permute e) := by
  obtain ⟨ha, hb, hi⟩ := valid k hk
  let f : Hue → Hue := fun x => pickHue k x.val
  have hfi : Function.Injective f := fun x y => hi x y
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  rw [fitMask_iff _ (write_lt (tail p)), read_write] at hf
  refine ⟨e, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Accepts, permute, hp, hq]
    exact ⟨ha, hb⟩
  | succ j => exact hf j

theorem goal_permute {n : ℕ} {p : Border 4} (h : goal n p) (e : Equiv.Perm Hue) :
    goal n (p.permute e) := by
  have a {i j : Fin 4} (he : p.PairEdge i j) : (p.permute e).PairEdge i j :=
    ⟨(p.accepts_permute_iff e i _).mpr he.1, (p.accepts_permute_iff e j _).mpr he.2⟩
  have b {i j : Fin 4} (he : p.PairPath i j) : (p.permute e).PairPath i j := by
    obtain ⟨t, hi, hj⟩ := he
    exact ⟨e t, (p.accepts_permute_iff e i _).mpr hi, (p.accepts_permute_iff e j _).mpr hj⟩
  unfold goal at *
  split_ifs at *
  · exact ⟨a h.1, a h.2⟩
  · exact ⟨a h.1, b h.2⟩
  · exact h.imp (fun t => ⟨a t.1, b t.2⟩) (fun t => ⟨a t.1, b t.2⟩)
  · exact h

theorem check_sound {V : Type} {G : Frame V} {a : Fin 4 → V} {n : ℕ} {ws : List ℕ}
    (hd : ∀ i, (G.nb (a i)).card = 2)
    (hn : ∀ x ∈ G.verts, (∀ i, x ≠ a i) → (G.nb x).card = 3)
    (ho : ∀ w ∈ ws, G.Offers a (read w)) (hc : check n ws = true) :
    G.Covers a (goal n) := by
  intro p hp ht
  obtain ⟨e, hx, hy⟩ := Frame.move_two_hue (hp 0) (by decide : (0 : Hue) ≠ 1)
  have h0 : p.permute e 0 = (0,1) := Prod.ext hx hy
  rw [check, beq_iff_eq] at hc
  have hb : (demand n &&& expose (unionBits joint ws)).testBit (write (tail (p.permute e))) =
      true := by
    rw [hc]
    exact demand_bit h0 (hp.permute e) (goal_permute ht e)
  rw [Nat.testBit_and, Bool.and_eq_true] at hb
  obtain ⟨q, hq, hq0, k, hk, hf⟩ := expose_sound (write_lt _) hb.2
  obtain ⟨u, hu⟩ := fits h0 hq0 hk hf
  exact ⟨_, ((ho q hq).permute_of_full u hd hn).permute_of_full e.symm hd hn,
    (fits_permute_left_iff p _ e).mp hu⟩

end Chroma.Border.Quad
end

/- IChoices -/
section
/-! A port sees a marked neighbour (M), a designated top-coloured
neighbour (I), or an arbitrary pair of distinct hues (A). A bit is a
tuple of these states. Order the ports so that the first is M, or take
all A. Fix its pair to (0,1) by changing the palette. -/
namespace Chroma.Mix
open Border Border.ThreeCut

inductive Kind | M | I | A

def Kind.allows : Kind → Hue × Hue → Prop
  | .M, t => topHue ≠ t.1 ∧ topHue ≠ t.2
  | .I, t => t.1 = topHue
  | .A, _ => True

def Kind.states : Kind → List (Hue × Hue)
  | .M => [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]
  | .I => [(3,0),(3,1),(3,2)]
  | .A => [(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(2,0),(2,1),(2,3),(3,0),(3,1),(3,2)]

private theorem Kind.mem (d : Kind) : ∀ x y : Hue, x ≠ y → d.allows (x,y) →
    (x,y) ∈ d.states := by
  cases d <;> simp only [Kind.allows] <;> decide +kernel

variable {n : ℕ} {d : ℕ → Kind}

def Allows (d : ℕ → Kind) (p : Border n) : Prop := ∀ i, (d i.val).allows (p i)

def oneTop (j i : ℕ) : Kind := if i = j then .I else .M

def Standard (n : ℕ) (d : ℕ → Kind) : Prop :=
  0 < n ∧ (d 0 = .M ∨ ∀ i < n, d i = .A)

def slots (d : ℕ → Kind) (j : ℕ) : List (Hue × Hue) :=
  if j = 0 then [(0,1)] else (d j).states

private theorem normalize {p : Border n} (hs : Standard n d) (hg : p.Good)
    (ha : Allows d p) :
    ∃ e : Equiv.Perm Hue, ∀ i : Fin n, p.permute e i ∈ slots d i.val := by
  let j : Fin n := ⟨0,hs.1⟩
  have h : ∃ e : Equiv.Perm Hue, p.permute e j = (0,1) ∧ Allows d (p.permute e) := by
    rcases hs.2 with hu | hu
    · have hm := ha j
      rw [show d j.val = .M from hu,Kind.allows] at hm
      obtain ⟨e,he,hx,hy⟩ := move_finite_pair hm.1.symm hm.2.symm
        (by decide : (0 : Hue) ≠ topHue) (by decide : (1 : Hue) ≠ topHue)
        (hg j) (by decide)
      refine ⟨e,Prod.ext hx hy,fun i => ?_⟩
      have hi := ha i
      cases ht : d i.val <;> rw [ht,Kind.allows] at hi <;> rw [Kind.allows]
      · exact ⟨he ▸ e.injective.ne hi.1,he ▸ e.injective.ne hi.2⟩
      · exact (congrArg e hi).trans he
      trivial
    obtain ⟨e,hx,hy⟩ := Frame.move_two_hue (hg j) (by decide : (0 : Hue) ≠ 1)
    refine ⟨e,Prod.ext hx hy,fun i => ?_⟩
    rw [hu i.val i.isLt,Kind.allows]
    trivial
  obtain ⟨e,h0,he⟩ := h
  refine ⟨e,fun i => ?_⟩
  rw [slots]
  split
  · rename_i hi
    rw [show i = j from Fin.ext hi,h0]
    exact List.mem_singleton_self _
  exact Kind.mem _ _ _ (hg.permute e i) (he i)

def span (d : ℕ → Kind) : ℕ → ℕ
  | 0 => 1
  | r+1 => span d r * (slots d r).length

def fits (p q : Hue × Hue) : Bool :=
  q.1.val != p.1.val && q.1.val != p.2.val && p.1.val != q.2.val

def stripe (m x : ℕ) (q : Hue × Hue) : List (Hue × Hue) → ℕ
  | [] => 0
  | p :: ps => (bif fits p q then x &&& ((1 <<< m)-1) else 0) |||
      (stripe m x q ps <<< m)

private theorem stripe_bit {m i j x : ℕ} {q p : Hue × Hue} {ps : List (Hue × Hue)}
    (hi : i < m) (hj : ps[j]? = some p) (h : (stripe m x q ps).testBit (i+m*j) = true) :
    x.testBit i = true ∧ fits p q = true := by
  induction ps generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    rw [stripe,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hj
      subst a
      simp only [Nat.mul_zero,Nat.add_zero,not_le.mpr hi,false_and,or_false] at h
      cases he : fits p q <;> simp [he,Nat.testBit_and] at h
      exact ⟨h.1,rfl⟩
    | succ j =>
      have hl : m ≤ i + m * (j+1) := by rw [Nat.mul_succ]; omega
      have hn := h.resolve_left (by
        cases fits a q <;> simp [Nat.one_shiftLeft,not_lt.mpr hl])
      apply ih (j := j) hj
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_sub_cancel] at hn
      exact hn.2

def read (w : ℕ) : Border n := fun i => (pickHue w (2*i.val),pickHue w (2*i.val+1))

def recolored (k w i : ℕ) : Hue × Hue :=
  (pickHue k (bitPair w (2*i)),pickHue k (bitPair w (2*i+1)))

def mask (d : ℕ → Kind) (k w : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => stripe (span d r) (mask d k w r) (recolored k w r) (slots d r)

private theorem locate {p : Border n} (hp : ∀ i, p i ∈ slots d i.val) (r : ℕ) (hr : r ≤ n) :
    ∃ x < span d r, ∀ k w, (mask d k w r).testBit x = true →
      ∀ i : Fin n, i.val < r → fits (p i) (recolored k w i.val) = true := by
  induction r with
  | zero => exact ⟨0,Nat.zero_lt_one,fun _ _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ r ih =>
    obtain ⟨x,hx,hu⟩ := ih (by omega)
    let u : Fin n := ⟨r,hr⟩
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (hp u)
    have hj' : j < (slots d r).length := (List.getElem?_eq_some_iff.mp hj).choose
    refine ⟨x + span d r * j,?_,fun k w h i hi => ?_⟩
    · rw [span]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (span d r) hj')
      rw [Nat.mul_succ]; omega
    rw [mask] at h
    obtain ⟨h₁,h₂⟩ := stripe_bit hx hj h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | lt
    · rw [show i = u from Fin.ext e]
      exact h₂
    exact hu k w h₁ i lt

def check (n : ℕ) (d : ℕ → Kind) (ws : List ℕ) : Bool :=
  unionBits (fun w => unionBits (fun k => mask d k w n) Quad.changes) ws ==
    (1 <<< span d n) - 1

private theorem palette : ∀ k ∈ Quad.changes, ∀ x y : Hue, pickHue k x.val = pickHue k y.val →
    x = y := by decide +kernel

theorem covers {V : Type} {G : Frame V} {a : Fin n → V} {ws : List ℕ}
    (hd : ∀ i, (G.nb (a i)).card = 2)
    (hn : ∀ x ∈ G.verts, (∀ i, x ≠ a i) → (G.nb x).card = 3)
    (ho : ∀ w ∈ ws, G.Offers a (read w))
    (hs : Standard n d) (hc : check n d ws = true) :
    G.Covers a (Allows d) := by
  intro p hg ha
  obtain ⟨e,he⟩ := normalize hs hg ha
  obtain ⟨x,hx,h⟩ := locate he n le_rfl
  rw [check,beq_iff_eq] at hc
  have hb : (unionBits (fun w => unionBits (fun k => mask d k w n) Quad.changes) ws).testBit x =
      true := by
    rw [hc,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hx
  simp only [unionBits_iff] at hb
  obtain ⟨w,hw,k,hk,hb⟩ := hb
  let f (x : Hue) := pickHue k x.val
  have hi : Function.Injective f := fun x y => palette k hk x y
  let u := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  refine ⟨_,((ho w hw).permute_of_full u hd hn).permute_of_full e.symm hd hn,
    (fits_permute_left_iff p _ e).mp ?_⟩
  intro i
  have hf := h k w hb i i.isLt
  simp only [fits,Bool.and_eq_true,bne_iff_ne] at hf
  exact ⟨⟨fun z => hf.1.1 (congrArg Fin.val z),fun z => hf.1.2 (congrArg Fin.val z)⟩,
    ⟨fun z => hf.1.1 (congrArg Fin.val z.symm),fun z => hf.2 (congrArg Fin.val z)⟩⟩

end Chroma.Mix
end

/- IOffers -/
section
/-! Derive the border of each packed colouring. The verification checks
properness, all full vertices, and the unique extra ban at each port. -/
namespace Chroma.Mix
open Finset

variable {n : ℕ} {s : Table} {b : Fin n → ℕ} {d : ℕ → Kind}

def Ready (s : Table) (b : Fin n → ℕ) : Prop :=
  WellFormed s ∧ (∀ i, b i < s.length) ∧ (∀ i j, b i = b j → i = j) ∧
  (∀ i, (typed s (b i)).card = 2) ∧
  ∀ i < s.length, (∀ j, i ≠ b j) → (typed s i).card = 3

instance (s : Table) (b : Fin n → ℕ) : Decidable (Ready s b) := by
  unfold Ready WellFormed
  infer_instance

def pairAt (s : Table) (c i : ℕ) : ℕ :=
  match s[i]?.getD [] with
  | [j,k] =>
    let a := bitPair c j
    let z := bitPair c k
    let h := bitPair c i
    h + 4 * (bif a == z then a else 6 - h - a - z)
  | _ => 0

def word (s : Table) (b : Fin n → ℕ) (c : ℕ) :=
  (List.finRange n).foldr (fun i w => pairAt s c (b i) + 16*w) 0

def painted (s : Table) (b : Fin n → ℕ) (c w : ℕ) : Bool :=
  PaintTest.rows (PaintTest.row (pickHue c)) 0 s &&
  (List.finRange n).all (fun i => OfferTest.port (bitPair c) (b i)
    (bitPair w (2*i.val)) (bitPair w (2*i.val+1)) (s[b i]?.getD []))

def checkTable (s : Table) (b : Fin n → ℕ) (d : ℕ → Kind) (cs : List ℕ) : Bool :=
  cs.all (fun c => painted s b c (word s b c)) && check n d (cs.map (word s b))

variable {V : Type} [DecidableEq V] {G : Frame V} {f : ℕ → V}

theorem Ready.degrees (r : Ready s b) (m : G.Models s f) :
    (∀ i, (G.nb ((f ∘ b) i)).card = 2) ∧
    ∀ x ∈ G.verts, (∀ i, x ≠ (f ∘ b) i) → (G.nb x).card = 3 := by
  obtain ⟨hw,hb,_,hp,he⟩ := r
  constructor
  · intro i
    rw [Function.comp_apply,m.nb _ (hb i),m.copy.card (hb i) hw,hp]
  intro x hx hn
  rw [m.verts] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hl := mem_range.mp hi
  rw [m.nb _ hl,m.copy.card hl hw]
  exact he i hl fun j eq => hn j (congrArg f eq)

theorem Ready.offer (r : Ready s b) (m : G.Models s f) {c w : ℕ}
    (hc : painted s b c w = true) : G.Offers (f ∘ b) (read w) := by
  classical
  rw [painted,Bool.and_eq_true] at hc
  obtain ⟨hd,he⟩ := r.degrees m
  let C := pickHue c ∘ Function.invFunOn f (↑(range s.length) : Set ℕ)
  have col (i : ℕ) (hi : i < s.length) : C (f i) = pickHue c i :=
    congrArg (pickHue c) (m.inj.leftInvOn_invFunOn (mem_range.mpr hi))
  have seen (i : ℕ) (hi : i < s.length) :
      (typed s i).image (C ∘ f) = (typed s i).image (pickHue c) :=
    image_congr fun j hj => col j (mem_range.mp (r.1 i hi hj))
  have hv : G.Valid C := by
    apply m.valid r.1
    intro i hi
    rw [seen i hi,Function.comp_apply,col i hi]
    have hh := PaintTest.rows_sound hc.1 i hi
    rw [Nat.zero_add] at hh
    exact PaintTest.row_sound hh
  obtain ⟨p,hp⟩ := Frame.exists_realizes (a := f ∘ b) hv.1 (by
    intro x hx hn
    have h3 := he x hx hn
    rw [Frame.Local,ite_eq_left h3]
    exact hv.2 x hx h3) hd
  have eq : p = read w := by
    funext j
    have hl := r.2.1 j
    have hq := List.all_eq_true.mp hc.2 j (List.mem_finRange j)
    obtain ⟨_,_,hu,hn,ht⟩ := OfferTest.port_sound (v := pickHue c)
      (p := (read w j).1) (q := (read w j).2) (i := b j) (r := s[b j]?.getD []) hq
    apply Prod.ext
    · exact (hp.hue j).symm.trans ((col _ hl).trans hu)
    · by_contra h
      have ha : (p j).1 ≠ (read w j).2 := (hp.hue j) ▸ ((col _ hl) ▸ hn)
      have hf := (hp.test j ((read w j).2)).mpr ⟨ha.symm,Ne.symm h⟩
      rw [Frame.Front,ite_eq_left (hd j),Function.comp_apply,m.nb _ hl,
        image_image,seen _ hl] at hf
      exact ht hf.2
  exact ⟨C,eq ▸ hp⟩

theorem Ready.covers (r : Ready s b) (m : G.Models s f) (hs : Standard n d) {cs : List ℕ}
    (hc : checkTable s b d cs = true) : G.Covers (f ∘ b) (Allows d) := by
  rw [checkTable,Bool.and_eq_true] at hc
  obtain ⟨hd,he⟩ := r.degrees m
  refine Mix.covers hd he ?_ hs hc.2
  intro w hw
  obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hw
  exact r.offer m (List.all_eq_true.mp hc.1 c hc')

end Chroma.Mix
end

/- IEars -/
section
namespace Chroma.Mix

def ear11 : Table := [[1,3,4],[0,2,5],[1,3,7],[0,2],[0,6],[1,6,8],[4,5],[2,8],[5,7]]
def exits11 : Fin 5 → ℕ := ![3,4,7,8,6]
def inks11 : List ℕ := [143897,140061,76825,71709,138265,22567,44057,183843,138279,142390,142375,76839,22582,76854,18742,106290]

theorem ready11 : Ready ear11 exits11 := by decide +kernel
theorem check11 : checkTable ear11 exits11 (oneTop 4) inks11 = true := by
  decide +kernel

def ear12 : Table := [[1,3,4],[0,2,5],[1,3,7],[0,2],[0,6],[1,6],[4,5,8],[2,8],[6,7]]
def exits12 : Fin 5 → ℕ := ![4,5,7,8,3]
def inks12 : List ℕ := [47174,44103,74779,111838,135389,73847,107547,153837,74899,73915,184473,107667,143462,186397,161846,192558]

theorem ready12 : Ready ear12 exits12 := by decide +kernel
theorem check12 : checkTable ear12 exits12 (oneTop 4) inks12 = true := by
  decide +kernel

end Chroma.Mix
end

/- IStrongDef -/
section
/-! A port map may now repeat an outside endpoint. For a double
occurrence the second entry of its state is the colour of its only
neighbour on the outside. A triple occurrence uses only its first hue. -/
namespace Chroma.Mix
open Finset

variable {n : ℕ} {V : Type} [DecidableEq V]

def fiber (y : Fin n → V) (i : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => y j = y i)

def GroupFits (y : Fin n → V) (p q : Border n) : Prop :=
  ∀ i, (q i).1 ≠ (p i).1 ∧ (p i).1 ≠ (q i).2 ∧
    (if (fiber y i).card = 1 then (q i).1 ≠ (p i).2 else
      let T := (fiber y i).image (fun j => (q j).1)
      if (fiber y i).card = 2 then (insert (p i).2 T).card = 2 else T.card = 2)

def AcceptsAll (H : Frame V) (a : Fin n → V) (i j : Fin n) : Prop :=
  ∀ (y : Fin n → V) (p : Border n),
    (∀ k, (fiber y k).card ≤ 3) → p.Good →
    (∀ k l, y k = y l → p k = p l) →
    (Function.Injective y → (p i).1 ≠ (p j).1) →
    ∃ q, H.Offers a q ∧ GroupFits y p q

def Strong (s : Table) : Prop :=
  ∃ n : ℕ, ∃ b : Fin n → ℕ, Ready s b ∧ ∃ i j : Fin n, i ≠ j ∧
    ∀ {U : Type} [DecidableEq U] (H : Frame U) (f : ℕ → U),
      H.Models s f → AcceptsAll H (f ∘ b) i j

end Chroma.Mix
end

/- ICell -/
section
/-! For each block of one, two or three coincident ports, compute a
12-bit set of acceptable ordered pairs. Bit 3a+r uses the r-th hue other
than a as the second entry. -/
namespace Chroma.Mix.Tile
open Finset

def index (p : Hue × Hue) :=
  3 * p.1.val + (if p.2.val < p.1.val then p.2.val else p.2.val - 1)

def free (x : Hue) : ℕ := 4095 ^^^ (7 <<< (3*x.val))

def second (x : Hue) : ℕ :=
  match x.val with
  | 0 => 584
  | 1 => 1153
  | 2 => 2066
  | _ => 292

theorem index_lt : ∀ a b : Hue, index (a,b) < 12 := by decide +kernel

theorem index_ge : ∀ a b : Hue, a ≠ 0 → 3 ≤ index (a,b) := by decide +kernel

private theorem free_bit : ∀ a b x : Hue,
    (free x).testBit (index (a,b)) = true ↔ a ≠ x := by decide +kernel

private theorem second_bit : ∀ a b x : Hue, a ≠ b →
    ((second x).testBit (index (a,b)) = true ↔ b = x) := by decide +kernel

private theorem not_second_bit : ∀ a b x : Hue, a ≠ b →
    ((4095 ^^^ second x).testBit (index (a,b)) = true ↔ x ≠ b) := by decide +kernel

def proper (q : Hue × Hue) := free q.1 &&& free q.2

def pair (x y : Hue) :=
  if x.val == y.val then 4095 ^^^ second x else second x ||| second y

private theorem pair_bit {a b : Hue} (h : a ≠ b) (x y : Hue) :
    (pair x y).testBit (index (a,b)) = true → ({b,x,y} : Finset Hue).card = 2 := by
  rw [pair]
  by_cases he : x = y
  · subst y
    rw [ite_eq_left (by simp),not_second_bit _ _ _ h]
    intro hx
    simp [hx.symm]
  rw [ite_eq_right (by simpa using (show x.val ≠ y.val from fun e => he (Fin.ext e))),Nat.testBit_or,Bool.or_eq_true,
    second_bit _ _ _ h,second_bit _ _ _ h]
  rintro (rfl|rfl)
  · simp [he]
  rw [insert_eq_of_mem (show b ∈ ({x,b} : Finset Hue) by simp)]
  simp [he]

private theorem proper_bit (a b : Hue) (q : Hue × Hue) :
    (proper q).testBit (index (a,b)) = true ↔ q.1 ≠ a ∧ a ≠ q.2 := by
  rw [proper,Nat.testBit_and,Bool.and_eq_true,free_bit,free_bit,ne_comm (a := a) (b := q.1)]

variable {n : ℕ} {q : Border n} {g : List (Fin n)} {t : Hue × Hue}

def cell (q : Border n) : List (Fin n) → ℕ
  | [i] => proper (q i) &&& (4095 ^^^ second (q i).1)
  | [i,j] => proper (q i) &&& proper (q j) &&& pair (q i).1 (q j).1
  | [i,j,k] => bif mixB (q i).1.val (q j).1.val (q k).1.val then
      proper (q i) &&& proper (q j) &&& proper (q k) else 0
  | _ => 0

private theorem good_cell (ht : t.1 ≠ t.2) (h : (cell q g).testBit (index t) = true) :
    (∀ i ∈ g, (q i).1 ≠ t.1 ∧ t.1 ≠ (q i).2) ∧
    (if g.length = 1 then ∀ i ∈ g, (q i).1 ≠ t.2 else
      let T := g.toFinset.image (fun i => (q i).1)
      if g.length = 2 then (insert t.2 T).card = 2 else T.card = 2) := by
  obtain ⟨a,b⟩ := t
  change a ≠ b at ht
  match g with
  | [] | _::_::_::_::_ => simp [cell] at h
  | [i] =>
    rw [cell,Nat.testBit_and,Bool.and_eq_true,proper_bit,not_second_bit _ _ _ ht] at h
    simpa using h
  | [i,j] =>
    simp only [cell,Nat.testBit_and,Bool.and_eq_true,proper_bit] at h
    have hx := pair_bit ht _ _ h.2
    simpa using And.intro h.1 hx
  | [i,j,k] =>
    cases he : mixB (q i).1.val (q j).1.val (q k).1.val with
    | false => simp [cell,he] at h
    | true =>
      simp only [cell,he,Bool.cond_true,Nat.testBit_and,Bool.and_eq_true,proper_bit] at h
      have hx := (mixB_iff _ _ _).mp he
      simpa [and_assoc] using And.intro h hx

variable {V : Type} [DecidableEq V] {y : Fin n → V} {p : Border n}

theorem to_group (u : Fin n) {P : List (List (Fin n))}
    (h₁ : ∀ g ∈ P, g.Nodup ∧ ∃ i, g.toFinset = fiber y i)
    (h₂ : ∀ i, ∃ g ∈ P, g.toFinset = fiber y i)
    (hg : p.Good) (hs : ∀ i j, y i = y j → p i = p j)
    (h : ∀ g ∈ P, (cell q g).testBit (index (p (g.headD u))) = true) :
    GroupFits y p q := by
  intro i
  obtain ⟨g,hg',ef⟩ := h₂ i
  have hi : i ∈ g := List.mem_toFinset.mp (by rw [ef]; simp [fiber])
  have hm : g.headD u ∈ g := by
    cases g with
    | nil => contradiction
    | cons => exact List.mem_cons_self ..
  have hfe : g.headD u ∈ fiber y i := ef ▸ List.mem_toFinset.mpr hm
  have he := (mem_filter.mp hfe).2
  have h0 := h g hg'
  rw [hs _ _ he] at h0
  obtain ⟨hp,hl⟩ := good_cell (hg i) h0
  have hc := List.toFinset_card_of_nodup (h₁ g hg').1
  refine ⟨(hp _ hi).1,(hp _ hi).2,?_⟩
  rw [← ef,hc]
  split
  · rename_i h1
    rw [ite_eq_left h1] at hl
    exact hl _ hi
  rename_i h1
  rwa [ite_eq_right h1] at hl

theorem unpermute (e : Equiv.Perm Hue) (h : GroupFits y (p.permute e) q) :
    GroupFits y p (q.permute e.symm) := by
  intro i
  obtain ⟨ha,hb,hd⟩ := h i
  refine ⟨fun z => ha (e.symm_apply_eq.mp z),fun z => hb (e.eq_symm_apply.mp z),?_⟩
  simp only [Border.permute] at hd ⊢
  split
  · rename_i h1
    rw [ite_eq_left h1] at hd
    exact fun z => hd (e.symm_apply_eq.mp z)
  rename_i h1
  rw [ite_eq_right h1] at hd
  have eq : (fiber y i).image (fun j => e.symm (q j).1) =
      ((fiber y i).image (fun j => (q j).1)).image e.symm := (image_image ..).symm
  rw [eq]
  split
  · rename_i h2
    rw [ite_eq_left h2] at hd
    rw [← e.symm_apply_apply (p i).2,← image_insert,card_image_of_injective _ e.symm.injective]
    exact hd
  rename_i h2
  rw [ite_eq_right h2] at hd
  rwa [card_image_of_injective _ e.symm.injective]

end Chroma.Mix.Tile
end

/- GroupsDef -/
section
/-! Partition the remaining ports by choosing the block of the first
port. Only blocks of size at most three need to be considered. -/
namespace Chroma.Mix

def portPartitions {n : ℕ} : ℕ → List (Fin n) → List (List (List (Fin n)))
  | _, [] => [[]]
  | 0, _ :: _ => []
  | k + 1, i :: is =>
    (is.sublists.filter (fun t => t.length ≤ 2)).flatMap fun t =>
      (portPartitions k (is.filter fun j => j ∉ t)).map ((i :: t) :: ·)

def groups (n : ℕ) : List (List (List (Fin n))) :=
  (portPartitions n (List.finRange n)).filter fun P => P.any fun g => 2 ≤ g.length

end Chroma.Mix
end

/- ISlice -/
section
/-! The first exterior state is (0,1). For a cut with distinct
endpoints the second port has nonzero first hue. Every other block has
the twelve possible ordered pairs of distinct colours. -/
namespace Chroma.Mix.Tile
open Border.ThreeCut

inductive Stage | fix | fixTwo | nonzero | any

def Stage.width : Stage → ℕ
  | .fix | .fixTwo => 1
  | .nonzero => 9
  | .any => 12

def Stage.start : Stage → ℕ
  | .nonzero => 3
  | _ => 0

def Stage.next : Stage → Stage
  | .fixTwo => .nonzero
  | _ => .any

def extendBits (m x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, c => (bif c.testBit 0 then x &&& ((1 <<< m)-1) else 0) |||
    (extendBits m x n (c >>> 1) <<< m)

private theorem extend_bit {m x n c i j : ℕ} (hi : i < m) (hj : j < n)
    (h : (extendBits m x n c).testBit (i+m*j) = true) :
    x.testBit i = true ∧ c.testBit j = true := by
  induction n generalizing j c with
  | zero => omega
  | succ n ih =>
    rw [extendBits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    cases j with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,not_le.mpr hi,false_and,or_false] at h
      cases he : c.testBit 0 <;> simp [he,Nat.testBit_and] at h
      exact ⟨h.1,rfl⟩
    | succ j =>
      have hl : m ≤ i + m*(j+1) := by rw [Nat.mul_succ]; omega
      have hn := h.resolve_left (by
        cases c.testBit 0 <;> simp [Nat.one_shiftLeft,not_lt.mpr hl])
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_sub_cancel] at hn
      have hx := ih (Nat.lt_of_succ_lt_succ hj) hn.2
      rw [Nat.testBit_shiftRight,Nat.add_comm] at hx
      exact hx

variable {n : ℕ}

abbrev Row (n : ℕ) := List (List (Fin n))

def size : Stage → Row n → ℕ
  | _, [] => 1
  | t, _ :: P => size t.next P * t.width

def grid (q : Border n) : Stage → Row n → ℕ
  | _, [] => 1
  | t, g :: P => extendBits (size t.next P) (grid q t.next P) t.width (cell q g >>> t.start)

def Uses (u : Fin n) (p : Border n) : Stage → Row n → Prop
  | _, [] => True
  | t, g :: P => t.start ≤ index (p (g.headD u)) ∧
      index (p (g.headD u)) < t.start + t.width ∧ Uses u p t.next P

theorem Uses.any (u : Fin n) (p : Border n) (P : Row n) : Uses u p .any P := by
  induction P with
  | nil => exact True.intro
  | cons g P ih => exact ⟨Nat.zero_le _,index_lt _ _,ih⟩

private theorem digit {u : Fin n} {p : Border n} {t : Stage} {P : Row n}
    (h : Uses u p t P) : ∃ i < size t P, ∀ q : Border n, (grid q t P).testBit i = true →
      ∀ g ∈ P, (cell q g).testBit (index (p (g.headD u))) = true := by
  induction P generalizing t with
  | nil => exact ⟨0,Nat.zero_lt_one,fun _ _ _ h => (List.not_mem_nil h).elim⟩
  | cons g P ih =>
    rw [Uses] at h
    obtain ⟨lo,hi,h⟩ := h
    obtain ⟨i,hi',hr⟩ := ih h
    let j := index (p (g.headD u)) - t.start
    have hj : j < t.width := by unfold j; omega
    refine ⟨i + size t.next P * j,?_,fun q he g' hg' => ?_⟩
    · rw [size]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (size t.next P) hj)
      rw [Nat.mul_succ]; omega
    rw [grid] at he
    obtain ⟨hx,hc⟩ := extend_bit hi' hj he
    rcases List.mem_cons.mp hg' with rfl|hg'
    · rw [Nat.testBit_shiftRight,show t.start + j = _ from Nat.add_sub_of_le lo] at hc
      exact hc
    exact hr q hx _ hg'

def palette : List ℕ := [201,57,141,45,198,54,78,30,135,39,75,27]

private theorem valid : ∀ k ∈ palette, ∀ x y : Hue,
    pickHue k x.val = pickHue k y.val → x = y := by decide +kernel

def hits (t : Stage) (P : Row n) (w : ℕ) :=
  unionBits (fun k => grid (fun i => recolored k w i.val) t P) palette

def covers (t : Stage) (P : Row n) (ws : List ℕ) :=
  unionBits (hits t P) ws == (1 <<< size t P) - 1

theorem recover {u : Fin n} {p : Border n} {t : Stage} {P : Row n} {ws : List ℕ}
    (h : Uses u p t P) (hc : covers t P ws = true) :
    ∃ w ∈ ws, ∃ e : Equiv.Perm Hue, ∀ g ∈ P,
      (cell ((read w : Border n).permute e) g).testBit (index (p (g.headD u))) = true := by
  obtain ⟨i,hi,he⟩ := digit h
  rw [covers,beq_iff_eq] at hc
  have hb : (unionBits (hits t P) ws).testBit i = true := by
    rw [hc,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  obtain ⟨w,hw,hk⟩ := (unionBits_iff _ _ _).mp hb
  rw [hits,unionBits_iff] at hk
  obtain ⟨k,hk,hb⟩ := hk
  let f (x : Hue) := pickHue k x.val
  have hfi : Function.Injective f := fun x y => valid k hk x y
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  exact ⟨w,hw,e,he _ hb⟩

end Chroma.Mix.Tile
end

/- GroupsComplete -/
section
namespace Chroma.Mix
open Finset

variable {V : Type} [DecidableEq V] {n : ℕ}

/-- Taking out one whole fibre leaves a union of whole fibres. -/
private theorem portPartitions_complete (y : Fin n → V) (hf : ∀ k, (fiber y k).card ≤ 3)
    (k : ℕ) (l : List (Fin n)) (hl : l.length ≤ k) (hd : l.Nodup)
    (hc : ∀ i ∈ l, ∀ j, y j = y i → j ∈ l) :
    ∃ P ∈ portPartitions k l,
      (∀ g ∈ P, g.Nodup ∧ ∃ i, g.toFinset = fiber y i) ∧
      ∀ i ∈ l, ∃ g ∈ P, g.toFinset = fiber y i := by
  induction k generalizing l with
  | zero =>
    have e : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst l
    simp [portPartitions]
  | succ k ih =>
    cases l with
    | nil => simp [portPartitions]
    | cons i is =>
      obtain ⟨hi,hd⟩ := List.nodup_cons.mp hd
      let t := is.filter fun j => decide (y j = y i)
      have tm (j) : j ∈ t ↔ j ∈ is ∧ y j = y i := by simp [t]
      have tn : (i :: t).Nodup :=
        List.nodup_cons.mpr ⟨fun h => hi ((tm i).mp h).1, hd.filter _⟩
      have te : (i :: t).toFinset = fiber y i := by
        ext j
        rw [List.mem_toFinset, List.mem_cons, tm, fiber, mem_filter, and_iff_right (mem_univ _)]
        constructor
        · rintro (rfl | h)
          · rfl
          exact h.2
        intro h
        exact (List.mem_cons.mp (hc i List.mem_cons_self j h)).imp id fun a => ⟨a,h⟩
      have ts : t ∈ is.sublists.filter (fun s => s.length ≤ 2) := by
        have ht := hf i
        rw [← te, List.toFinset_card_of_nodup tn, List.length_cons] at ht
        exact List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist,
          decide_eq_true (Nat.le_of_succ_le_succ ht)⟩
      let u := is.filter fun j => decide (j ∉ t)
      have um (j) : j ∈ u ↔ j ∈ i :: is ∧ y j ≠ y i := by
        simp only [u, List.mem_filter, decide_eq_true_eq, tm, List.mem_cons]
        constructor
        · exact fun h => ⟨.inr h.1,fun e => h.2 ⟨h.1,e⟩⟩
        exact fun h => ⟨h.1.resolve_left (fun e => h.2 (congrArg y e)),fun e => h.2 e.2⟩
      have ul : u.length ≤ k :=
        (List.length_filter_le _ is).trans (Nat.le_of_succ_le_succ hl)
      have uc : ∀ a ∈ u, ∀ b, y b = y a → b ∈ u := by
        intro a ha b hb
        obtain ⟨ha,hn⟩ := (um a).mp ha
        exact (um b).mpr ⟨hc a ha b hb,fun e => hn (hb.symm.trans e)⟩
      obtain ⟨P,hp,hg,hz⟩ := ih u ul (hd.filter _) uc
      refine ⟨(i :: t) :: P,?_,?_,?_⟩
      · rw [portPartitions]
        exact List.mem_flatMap.mpr ⟨t,ts,List.mem_map.mpr ⟨P,hp,rfl⟩⟩
      · intro g h
        rcases List.mem_cons.mp h with rfl | hm
        · exact ⟨tn,i,te⟩
        exact hg g hm
      intro j hj
      by_cases he : y j = y i
      · exact ⟨i :: t,List.mem_cons_self,te.trans (by simp only [fiber,he])⟩
      obtain ⟨g,hg',hge⟩ := hz j ((um j).mpr ⟨hj,he⟩)
      exact ⟨g,List.mem_cons_of_mem _ hg',hge⟩

theorem groups_complete (_hn : 4 ≤ n ∧ n ≤ 6) (y : Fin n → V)
    (hf : ∀ k, (fiber y k).card ≤ 3) (h : ¬ Function.Injective y) :
    ∃ P ∈ groups n,
      (∀ g ∈ P, g.Nodup ∧ ∃ i, g.toFinset = fiber y i) ∧
      ∀ i, ∃ g ∈ P, g.toFinset = fiber y i := by
  obtain ⟨P,hp,hg,hz⟩ := portPartitions_complete y hf n (List.finRange n)
    List.length_finRange.le (List.nodup_finRange n) (fun _ _ j _ => List.mem_finRange j)
  refine ⟨P,List.mem_filter.mpr ⟨hp,?_⟩,hg,fun i => hz i (List.mem_finRange i)⟩
  apply List.any_eq_true.mpr
  by_contra he
  apply h
  intro i j hij
  obtain ⟨g,hm,ge⟩ := hz j (List.mem_finRange j)
  have hn : g.length < 2 := Nat.not_le.mp (fun e => he ⟨g,hm,decide_eq_true e⟩)
  have hb : (fiber y j).card ≤ 1 := by
    rw [← ge,List.toFinset_card_of_nodup (hg g hm).1]
    exact Nat.le_of_lt_succ hn
  exact card_le_one.mp hb i (mem_filter.mpr ⟨mem_univ _,hij⟩) j
    (mem_filter.mpr ⟨mem_univ _,rfl⟩)

end Chroma.Mix
end

/- ISeparateDef -/
section
namespace Chroma.Mix

/-- Only the distinct-port test is necessary when the cut estimate
already precludes two ports with a common exterior neighbour. -/
def Distinct (s : Table) : Prop :=
  ∃ n : ℕ, ∃ b : Fin n → ℕ, Ready s b ∧ ∃ i j : Fin n, i ≠ j ∧
    ∀ {U : Type} [DecidableEq U] (H : Frame U) (f : ℕ → U),
      H.Models s f → H.Covers (f ∘ b) (fun p => (p i).1 ≠ (p j).1)

end Chroma.Mix
end

/- IReach -/
section
namespace Chroma.Mix.Tile
open Finset

variable {n : ℕ} {p : Border n} {i j : Fin n} {P : Row n} {t : Stage}
  {V : Type} {H : Frame V} {a : Fin n → V} {ws : List ℕ}

def singles (i j : Fin n) : Row n :=
  [i] :: [j] :: (((List.finRange n).filter fun l => l != i && l != j).map fun l => [l])

private theorem mem_singles {g : List (Fin n)} :
    g ∈ singles i j ↔ ∃ u, g = [u] := by
  simp only [singles,List.mem_cons,List.mem_map,List.mem_filter,List.mem_finRange,true_and,
    Bool.and_eq_true,bne_iff_ne]
  constructor
  · rintro (rfl|rfl|⟨u,_,rfl⟩)
    · exact ⟨i,rfl⟩
    · exact ⟨j,rfl⟩
    exact ⟨u,rfl⟩
  rintro ⟨u,rfl⟩
  by_cases hi : u = i
  · exact .inl (by rw [hi])
  by_cases hj : u = j
  · exact .inr (.inl (by rw [hj]))
  exact .inr (.inr ⟨u,⟨hi,hj⟩,rfl⟩)

private theorem turn (u : Fin n) (hg : p.Good) :
    ∃ e : Equiv.Perm Hue, p.permute e u = (0,1) := by
  obtain ⟨e,hx,hy⟩ := Frame.move_two_hue (hg u) (by decide : (0 : Hue) ≠ 1)
  exact ⟨e,Prod.ext hx hy⟩

private theorem enter_singles (hne : (p i).1 ≠ (p j).1) (hg : p.Good) :
    ∃ e : Equiv.Perm Hue, Uses i (p.permute e) .fixTwo (singles i j) := by
  obtain ⟨e,he⟩ := turn i hg
  have h0 : (p.permute e j).1 ≠ 0 := by
    rw [← show (p.permute e i).1 = 0 from congrArg Prod.fst he]
    exact e.injective.ne hne.symm
  refine ⟨e,?_,?_,?_,?_,Uses.any _ _ _⟩
  · exact Nat.zero_le _
  · change index (p.permute e i) < 1
    rw [he]; decide
  · exact index_ge _ _ h0
  exact index_lt _ _

private theorem enter_repeat (i : Fin n) (hg : p.Good) (P : Row n) :
    ∃ e : Equiv.Perm Hue, Uses i (p.permute e) .fix P := by
  cases P with
  | nil => exact ⟨Equiv.refl _,True.intro⟩
  | cons g gs =>
    obtain ⟨e,he⟩ := turn (g.headD i) hg
    refine ⟨e,Nat.zero_le _,?_,Uses.any _ _ _⟩
    change index (p.permute e (g.headD i)) < 1
    rw [he]; decide

private theorem solve {U : Type} [DecidableEq U] {y : Fin n → U}
    (h₁ : ∀ g ∈ P, g.Nodup ∧ ∃ i, g.toFinset = fiber y i)
    (h₂ : ∀ i, ∃ g ∈ P, g.toFinset = fiber y i)
    (hg : p.Good) (hs : ∀ i j, y i = y j → p i = p j)
    (hd : ∀ k, (H.nb (a k)).card = 2)
    (he : ∀ x ∈ H.verts, (∀ k, x ≠ a k) → (H.nb x).card = 3)
    (ho : ∀ w ∈ ws, H.Offers a (read w))
    (hu : ∃ e : Equiv.Perm Hue, Uses i (p.permute e) t P)
    (hc : covers t P ws = true) : ∃ q, H.Offers a q ∧ GroupFits y p q := by
  obtain ⟨e,hu⟩ := hu
  obtain ⟨w,hw,k,hk⟩ := recover hu hc
  refine ⟨_,((ho w hw).permute_of_full k hd he).permute_of_full e.symm hd he,
    unpermute e (to_group i h₁ h₂ (hg.permute e) ?_ hk)⟩
  intro a b eq
  simp only [Border.permute,hs a b eq]

theorem single_cover (hd : ∀ k, (H.nb (a k)).card = 2)
    (he : ∀ x ∈ H.verts, (∀ k, x ≠ a k) → (H.nb x).card = 3)
    (ho : ∀ w ∈ ws, H.Offers a (read w)) (hc : covers .fixTwo (singles i j) ws = true) :
    H.Covers a (fun p => (p i).1 ≠ (p j).1) := by
  intro p hg hn
  have eq (k : Fin n) : fiber id k = {k} := by ext; simp [fiber]
  have h₁ : ∀ g ∈ singles i j, g.Nodup ∧ ∃ i, g.toFinset = fiber id i := by
    intro g h
    obtain ⟨u,rfl⟩ := mem_singles.mp h
    exact ⟨by simp,u,by simp [eq]⟩
  have h₂ : ∀ i', ∃ g ∈ singles i j, g.toFinset = fiber id i' :=
    fun u => ⟨[u],mem_singles.mpr ⟨u,rfl⟩,by simp [eq]⟩
  obtain ⟨q,hq,hf⟩ := solve h₁ h₂ hg (fun _ _ => congrArg p) hd he ho (enter_singles hn hg) hc
  refine ⟨q,hq,fun k => ?_⟩
  obtain ⟨h₃,h₄,h₅⟩ := hf k
  rw [eq,card_singleton,ite_eq_left rfl] at h₅
  exact ⟨⟨h₃,h₅⟩,h₃.symm,h₄⟩

theorem all_cover [DecidableEq V] (hn : 4 ≤ n ∧ n ≤ 6) (hs : H.Covers a (fun p => (p i).1 ≠ (p j).1))
    (hd : ∀ k, (H.nb (a k)).card = 2)
    (he : ∀ x ∈ H.verts, (∀ k, x ≠ a k) → (H.nb x).card = 3)
    (hc : ∀ P ∈ groups n, ∃ ws, (∀ w ∈ ws, H.Offers a (read w)) ∧ covers .fix P ws = true) :
    AcceptsAll H a i j := by
  intro y p hf hg hy hne
  by_cases hi : Function.Injective y
  · obtain ⟨q,hq,hf⟩ := hs p hg (hne hi)
    refine ⟨q,hq,fun k => ⟨(hf k).1.1,(hf k).2.2,?_⟩⟩
    have eq : fiber y k = {k} := by ext; simp [fiber,hi.eq_iff]
    rw [eq,card_singleton,ite_eq_left rfl]
    exact (hf k).1.2
  obtain ⟨P,hP,h₁,h₂⟩ := groups_complete hn y hf hi
  obtain ⟨w,hw,hm⟩ := hc P hP
  exact solve h₁ h₂ hg hy hd he hw (enter_repeat i hg P) hm

end Chroma.Mix.Tile
end

/- IBook -/
section
/-! Each 60-bit record consists of its six possible border pairs followed
by the vertex colours. For each partition a smaller list of records is
enough, indexed by nine-bit offsets following an eight-bit length. -/
namespace Chroma.Mix.Tile

structure Book where
  count : ℕ
  ordinary : ℕ
  data : ℕ

namespace Book
variable {n : ℕ} {s : Table} {b : Fin n → ℕ} {i j : Fin n} {B : Book}

def item (B : Book) (k : ℕ) := B.data >>> (60*k)
def state (B : Book) (k : ℕ) := B.item (k % B.count) % 16777216
def ink (B : Book) (k : ℕ) := (B.item k >>> 24) % 68719476736

def good (B : Book) (s : Table) (b : Fin n → ℕ) : Bool :=
  (0 < B.count) && everyIndex (fun k => painted s b (B.ink k) (B.state k)) B.count

def direct (B : Book) (i j : Fin n) :=
  covers .fixTwo (singles i j) ((List.range B.ordinary).map B.state)

def pick (z i : ℕ) := (z >>> (8 + 9*i)) % 512

def test (B : Book) (P : Row n) (z : ℕ) :=
  covers .fix P ((List.range (z % 256)).map fun i => B.state (pick z i))

def batch (B : Book) : List (Row n) → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | P::Ps, z::zs => B.test P z && B.batch Ps zs

def Rows (B : Book) (Ps : List (Row n)) := ∀ P ∈ Ps, ∃ z, B.test P z = true

theorem of_batch {Ps : List (Row n)} {zs : List ℕ} (h : B.batch Ps zs = true) :
    B.Rows Ps := by
  induction Ps generalizing zs with
  | nil => exact fun _ h => (List.not_mem_nil h).elim
  | cons P Ps ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      rw [batch,Bool.and_eq_true] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨z,h.1⟩
      exact ih h.2 _ hp

theorem join {Ps : List (Row n)} (a k : ℕ)
    (ha : B.Rows ((Ps.drop a).take k)) (hb : B.Rows (Ps.drop (a+k))) :
    B.Rows (Ps.drop a) := by
  rw [← List.drop_drop] at hb
  rw [← List.take_append_drop k (Ps.drop a)]
  intro P h
  exact (List.mem_append.mp h).elim (ha P) (hb P)

variable {V : Type} [DecidableEq V] {H : Frame V} {f : ℕ → V}

theorem offer (h : B.good s b = true) (r : Ready s b) (m : H.Models s f) (k : ℕ) :
    H.Offers (f ∘ b) (read (B.state k)) := by
  rw [good,Bool.and_eq_true,decide_eq_true_eq,everyIndex_iff] at h
  have ht := h.2 _ (Nat.mod_lt k h.1)
  rw [show B.state (k % B.count) = B.state k by simp [state]] at ht
  exact r.offer m ht

theorem cover (h : B.good s b = true) (r : Ready s b) (m : H.Models s f)
    (hc : B.direct i j = true) : H.Covers (f ∘ b) (fun p => (p i).1 ≠ (p j).1) := by
  obtain ⟨hd,he⟩ := r.degrees m
  refine single_cover hd he ?_ hc
  intro w hw
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hw
  exact offer h r m k

theorem distinct (r : Ready s b) (h : B.good s b = true) (hij : i ≠ j)
    (hc : B.direct i j = true) : Distinct s :=
  ⟨n,b,r,i,j,hij,fun _ _ m => cover h r m hc⟩

theorem strong (r : Ready s b) (h : B.good s b = true) (hij : i ≠ j)
    (hc : B.direct i j = true) (hn : 4 ≤ n ∧ n ≤ 6) (hr : B.Rows (groups n)) :
    Strong s := by
  refine ⟨n,b,r,i,j,hij,?_⟩
  intro U _ H f m
  obtain ⟨hd,he⟩ := r.degrees m
  refine all_cover hn (cover h r m hc) hd he ?_
  intro P hP
  obtain ⟨z,hz⟩ := hr P hP
  refine ⟨_,?_,hz⟩
  intro w hw
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hw
  exact offer h r m _

end Book
end Chroma.Mix.Tile
end

/- StrongFill -/
section
/-! An injective list of degree-two ports on one shore may hit the
same vertex several times on the other shore. The whole fibre at that
vertex contributes to a single neighbourhood of the final colouring. -/
namespace Chroma.Mix
open Finset
variable {V : Type} {n : ℕ} {G H : Frame V} {c d : V → Hue}

namespace Strong

private theorem fourth : ∀ h u v : Hue, h ≠ u → h ≠ v → u ≠ v →
    ∃ e : Hue, h ≠ e ∧ ∀ t : Hue, t ≠ h → t ≠ e → t = u ∨ t = v := by decide

private theorem state (hd : H.Valid d) (x : V) :
    ∃ e : Hue, d x ≠ e ∧
      (∀ t, t ≠ d x → t ≠ e → H.Allow d x t) ∧
      ((H.nb x).card = 1 → (H.nb x).image d = {e}) := by
  by_cases h : (H.nb x).card = 1
  · obtain ⟨z,hz⟩ := card_eq_one.mp h
    refine ⟨d z,hd.1 (by rw [hz]; exact mem_singleton_self _),
      fun _ hn _ => ⟨hn.symm,fun _ => by omega⟩,fun _ => ?_⟩
    rw [hz,image_singleton]
  obtain ⟨u,v,hne,hu,hv⟩ := Frame.two_allow hd x
  obtain ⟨e,he,ht⟩ := fourth _ _ _ hu.1 hv.1 hne
  refine ⟨e,he,fun t h1 h2 => ?_,fun h' => (h h').elim⟩
  rcases ht t h1 h2 with rfl | rfl
  · exact hu
  exact hv

variable [DecidableEq V] {S : Finset V} {a y : Fin n → V}
  {s : Table} {b : Fin n → ℕ} {f : ℕ → V} {p q : Border n}

private theorem layout (r : Ready s b) (m : (G.restrict S).Models s f)
    (hs : S ⊆ G.verts) (hc : G.Cubic) :
    ∃ y, Function.Injective (f ∘ b) ∧ G.Shore (G.restrict S) (f ∘ b) y := by
  obtain ⟨degrees,full⟩ := r.degrees m
  have hl (i) : (f ∘ b) i ∈ (G.restrict S).verts := by
    rw [m.verts]
    exact mem_image_of_mem f (mem_range.mpr (r.2.1 i))
  have far (i) : ∃ z, G.nb ((f ∘ b) i) \ S = {z} := by
    apply card_eq_one.mp
    have eq := card_sdiff_add_card_inter (G.nb ((f ∘ b) i)) S
    rw [← G.restrict_nb (mem_inter.mp (hl i)).2,degrees,hc _ (hs (mem_inter.mp (hl i)).2)] at eq
    exact Nat.add_right_cancel eq
  choose y hy using far
  refine ⟨y,?_,inter_subset_left,hl,?_,degrees,?_,fun x hx hn =>
    (G.restrict_full (full x hx hn)).symm⟩
  · intro i j e
    exact r.2.2.1 i j (m.inj (mem_range.mpr (r.2.1 i)) (mem_range.mpr (r.2.1 j)) e)
  · intro i hi
    have hm : y i ∈ G.nb ((f ∘ b) i) \ S := by rw [hy]; exact mem_singleton_self _
    exact (mem_sdiff.mp hm).2 (mem_inter.mp hi).2
  intro i
  rw [G.restrict_nb (mem_inter.mp (hl i)).2,← singleton_union,← hy]
  ext z
  simp only [mem_union,mem_sdiff,mem_inter]
  tauto

private theorem right (h : G.Shore (G.restrict S) a y) (i : Fin n) :
    y i ∈ G.verts \ S := by
  have hv : y i ∈ G.verts := G.sub (x := a i) (by rw [h.port_nb]; exact mem_insert_self ..)
  exact mem_sdiff.mpr ⟨hv,fun e => h.right i (mem_inter.mpr ⟨hv,e⟩)⟩

private theorem trace (h : G.Shore (G.restrict S) a y) {x z : V}
    (hx : x ∈ S) (hz : z ∈ G.nb x) (hn : z ∉ S) :
    ∃ i, x = a i ∧ z = y i := by
  by_cases hu : ∃ i, x = a i
  · obtain ⟨i,rfl⟩ := hu
    rw [h.port_nb,mem_insert] at hz
    exact ⟨i,rfl,hz.resolve_right (fun e => hn (G.restrict_mem.mp e).2.2)⟩
  rw [h.nb_else (mem_inter.mpr ⟨G.src hz,hx⟩) (not_exists.mp hu)] at hz
  exact (hn (G.restrict_mem.mp hz).2.2).elim

private theorem incident (h : G.Shore (G.restrict S) a y) (i : Fin n) :
    G.nb (y i) ∩ S = (fiber y i).image a := by
  ext x
  rw [mem_inter,mem_image]
  constructor
  · rintro ⟨hx,hs⟩
    obtain ⟨j,hj,he⟩ := trace h hs (G.symm hx) (mem_sdiff.mp (right h i)).2
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,he.symm⟩,hj.symm⟩
  rintro ⟨j,hj,rfl⟩
  rw [← (mem_filter.mp hj).2]
  exact ⟨G.symm (by rw [h.port_nb]; exact mem_insert_self ..),(mem_inter.mp (h.left j)).2⟩

private theorem remainder {x : V} (hx : x ∈ G.verts \ S) :
    (G.restrict (G.verts \ S)).nb x = G.nb x \ S := by
  rw [G.restrict_nb hx]
  ext z
  rw [mem_inter,mem_sdiff,mem_sdiff]
  exact ⟨fun hz => ⟨hz.1,hz.2.2⟩,fun hz => ⟨hz.1,G.sub hz.1,hz.2⟩⟩

private theorem counts (h : G.Shore (G.restrict S) a y) (ha : Function.Injective a)
    (hc : G.Cubic) (i : Fin n) :
    ((G.restrict (G.verts \ S)).nb (y i)).card + (fiber y i).card = 3 := by
  have eq := card_sdiff_add_card_inter (G.nb (y i)) S
  rwa [← remainder (right h i),incident h,card_image_of_injective _ ha,
    hc _ (mem_sdiff.mp (right h i)).1] at eq

private theorem chosen (h : G.Shore (G.restrict S) a y) (ha : Function.Injective a)
    (hc : G.Cubic) (hp : (G.restrict (G.verts \ S)).Paired)
    {i j : Fin n} (hne : i ≠ j) :
    ∃ d : V → Hue, (G.restrict (G.verts \ S)).Valid d ∧
      (Function.Injective y → d (y i) ≠ d (y j)) := by
  by_cases hy : Function.Injective y
  · have hv (k) : y k ∈ (G.restrict (G.verts \ S)).verts :=
      mem_inter.mpr ⟨(mem_sdiff.mp (right h k)).1,right h k⟩
    have hd (k) : ((G.restrict (G.verts \ S)).nb (y k)).card < 3 := by
      have := counts h ha hc k
      have := card_pos.mpr (show (fiber y k).Nonempty from
        ⟨k,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
      omega
    obtain ⟨d,hd',he⟩ := hp.2 _ (hv i) (hd i) _ (hv j) (hd j) (hy.ne hne)
    exact ⟨d,hd',fun _ => he⟩
  obtain ⟨d,hd⟩ := hp.1
  exact ⟨d,hd,fun he => (hy he).elim⟩

private theorem seen (h : G.Shore (G.restrict S) a y) {g : V → Hue}
    (hi : ∀ i, g (a i) = (q i).1) (ho : ∀ x ∈ G.verts \ S, g x = d x) (i : Fin n) :
    (G.nb (y i)).image g = (fiber y i).image (fun j => (q j).1) ∪
      ((G.restrict (G.verts \ S)).nb (y i)).image d := by
  have hs : G.nb (y i) = (fiber y i).image a ∪ (G.restrict (G.verts \ S)).nb (y i) := by
    rw [← incident h,remainder (right h i)]
    ext z
    simp only [mem_inter,mem_sdiff,mem_union]
    tauto
  have ho' (x) (hx : x ∈ (G.restrict (G.verts \ S)).nb (y i)) := ho x (G.restrict_mem.mp hx).2.2
  rw [hs,image_union,image_image,image_congr ho']
  congr 1
  exact image_congr fun j _ => hi j

private theorem painted (hf : GroupFits y p q) (i : Fin n)
    (hd : (H.nb (y i)).card + (fiber y i).card = 3)
    (he : d (y i) = (p i).1)
    (ht : ∀ t, t ≠ d (y i) → t ≠ (p i).2 → H.Allow d (y i) t)
    (hu : (H.nb (y i)).card = 1 → (H.nb (y i)).image d = {(p i).2}) :
    ((fiber y i).image (fun j => (q j).1) ∪ (H.nb (y i)).image d).card = 2 := by
  have hj : i ∈ fiber y i := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hp := (hf i).2.2
  by_cases h1 : (fiber y i).card = 1
  · rw [ite_eq_left h1] at hp
    have eq : fiber y i = {i} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
      (by rw [h1,card_singleton])).symm
    rw [eq,image_singleton,singleton_union]
    exact (ht _ (he ▸ (hf i).1) hp).2 (by omega)
  rw [ite_eq_right h1] at hp
  by_cases h2 : (fiber y i).card = 2
  · rw [hu (by omega),union_singleton]
    simpa only [h2,ite_true] using hp
  have h0 : H.nb (y i) = ∅ := card_eq_zero.mp (by have := card_pos.mpr ⟨i,hj⟩; omega)
  rw [h0,image_empty,union_empty]
  simpa only [h2,ite_false] using hp

private theorem install (h : G.Shore (G.restrict S) a y) (ha : Function.Injective a)
    (hc : G.Cubic) (hd : (G.restrict (G.verts \ S)).Valid d)
    (he : ∀ i, d (y i) = (p i).1)
    (ht : ∀ i t, t ≠ d (y i) → t ≠ (p i).2 → (G.restrict (G.verts \ S)).Allow d (y i) t)
    (hu : ∀ i, ((G.restrict (G.verts \ S)).nb (y i)).card = 1 →
      ((G.restrict (G.verts \ S)).nb (y i)).image d = {(p i).2})
    (hq : (G.restrict S).Realizes a c q) (hf : GroupFits y p q) : G.Filled := by
  let g (x : V) := if x ∈ S then c x else d x
  have hi (x) (hx : x ∈ (G.restrict S).verts) : g x = c x := ite_eq_left (mem_inter.mp hx).2
  have ho (x) (hx : x ∈ G.verts \ S) : g x = d x := ite_eq_right (mem_sdiff.mp hx).2
  have ok := h.install hq hi (by
    intro i
    rw [ho _ (right h i),he]
    exact ⟨(hf i).1.symm,(hf i).2.1⟩)
  refine ⟨g,?_,?_⟩
  · intro x z hz
    by_cases hx : x ∈ S
    · exact (ok _ (mem_inter.mpr ⟨G.src hz,hx⟩)).2 _ hz
    by_cases hs : z ∈ S
    · exact ((ok _ (mem_inter.mpr ⟨G.sub hz,hs⟩)).2 _ (G.symm hz)).symm
    have hxo := mem_sdiff.mpr ⟨G.src hz,hx⟩
    have hzo := mem_sdiff.mpr ⟨G.sub hz,hs⟩
    rw [ho _ hxo,ho _ hzo]
    exact hd.1 (G.restrict_mem.mpr ⟨hxo,hz,hzo⟩)
  intro x hx
  by_cases hs : x ∈ S
  · exact (ok _ (mem_inter.mpr ⟨hx,hs⟩)).1
  rw [ite_eq_left (hc _ hx)]
  by_cases hy : ∃ i, x = y i
  · obtain ⟨i,rfl⟩ := hy
    rw [seen h (q := q) (fun j => (hi _ (h.left j)).trans (hq.hue j)) ho i]
    exact painted hf i (counts h ha hc i) (he i) (ht i) (hu i)
  have hall (z) (hz : z ∈ G.nb x) : z ∈ G.verts \ S := by
    refine mem_sdiff.mpr ⟨G.sub hz,fun hn => ?_⟩
    obtain ⟨i,_,e⟩ := trace h hn (G.symm hz) hs
    exact hy ⟨i,e⟩
  have hxo := mem_sdiff.mpr ⟨hx,hs⟩
  have eq := (G.restrict_nb hxo).trans (inter_eq_left.mpr hall)
  rw [image_congr (fun z hz => ho z (hall z hz)),← eq]
  exact hd.2 _ (mem_inter.mpr ⟨hx,hxo⟩) ((congrArg card eq).trans (hc _ hx))

theorem fill (p : Strong s) (m : (G.restrict S).Has s) (hs : S ⊆ G.verts)
    (hc : G.Cubic) (hp : (G.restrict (G.verts \ S)).Paired) : G.Filled := by
  obtain ⟨n,b,r,i,j,hne,h⟩ := p
  obtain ⟨f,m⟩ := m
  obtain ⟨y,ha,cut⟩ := layout r m hs hc
  obtain ⟨d,hd,hdiff⟩ := chosen cut ha hc hp hne
  choose e he ht hu using state hd
  let w : Border n := fun k => (d (y k),e (y k))
  have hle (k) : (fiber y k).card ≤ 3 := by have := counts cut ha hc k; omega
  have hw : ∀ k l, y k = y l → w k = w l := by
    intro k l hkl
    simp only [w,hkl]
  obtain ⟨q,⟨c,hq⟩,hf⟩ := h _ _ m y w hle (fun k => he (y k)) hw hdiff
  exact install cut ha hc hd (fun _ => rfl) (fun k => ht (y k)) (fun k => hu (y k)) hq hf

end Strong
end Chroma.Mix
end

/- DartLayout -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V}
  {x y u v : V} {l : List V}

def SingleLeg (G : Frame V) (x y : V) : Prop := ∃ l, G.Arm x y l ∧ l.length = 1
def ActiveJoint (G : Frame V) (x : V) : Prop := ∃ y, G.SingleLeg x y
def TightTriangle (G : Frame V) (x u v : V) : Prop :=
  G.Arm x u [] ∧ G.Arm x v [] ∧ G.Arm u v []

def cup (G : Frame V) (x : V) := insert x (G.nb x ∩ G.joints)

theorem Arm.direct (h : G.Arm x u []) : u ∈ G.nb x := h.head_mem

theorem SingleLeg.symm (h : G.SingleLeg x y) : G.SingleLeg y x := by
  obtain ⟨l,hp,hl⟩ := h
  exact ⟨_,hp.reverse,by rw [List.length_reverse,hl]⟩

theorem SingleLeg.parts (h : G.SingleLeg x y) :
    ∃ a ∈ G.nb x, a ∉ G.joints ∧ G.Arm x y [a] := by
  obtain ⟨l,hp,hl⟩ := h
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
  refine ⟨a,hp.head_mem,?_,hp⟩
  intro hh
  have := hp.degree (a := a) (by simp)
  rw [mem_joints.mp hh] at this
  contradiction

theorem TightTriangle.turn (h : G.TightTriangle x u v) : G.TightTriangle u v x :=
  ⟨h.2.2,h.1.reverse,h.2.1.reverse⟩

theorem TightTriangle.set_eq (h : G.TightTriangle x u v) (leg : G.ActiveJoint x) :
    G.nb x ∩ G.joints = {u,v} := by
  obtain ⟨y,hy⟩ := leg
  obtain ⟨a,ha,hj,_⟩ := hy.parts
  have hlt : G.nb x ∩ G.joints ⊂ G.nb x :=
    ⟨inter_subset_left,fun he => hj (mem_inter.mp (he ha)).2⟩
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_inter.mpr ⟨h.1.direct,h.1.right_joint⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨h.2.1.direct,h.2.1.right_joint⟩))
  rw [card_pair h.2.2.ne]
  have := card_lt_card hlt
  have := G.bound x
  omega

theorem TightTriangle.unique_leg (h : G.TightTriangle x u v) {z : V}
    (hp : G.SingleLeg x y) (hq : G.SingleLeg x z) : y = z := by
  obtain ⟨a,ha,hta,pa⟩ := hp.parts
  obtain ⟨b,hb,htb,pb⟩ := hq.parts
  have hs : (G.nb x \ G.joints).card ≤ 1 := by
    have hc := card_sdiff_add_card_inter (G.nb x) G.joints
    rw [h.set_eq ⟨y,hp⟩,card_pair h.2.2.ne] at hc
    have := G.bound x
    omega
  have e : a = b := card_le_one_iff.mp hs (mem_sdiff.mpr ⟨ha,hta⟩) (mem_sdiff.mpr ⟨hb,htb⟩)
  exact (pa.unique pb e).1

theorem TightTriangle.cup_card (h : G.TightTriangle x u v) (leg : G.ActiveJoint x) :
    (G.cup x).card = 3 := by
  have he : x ∉ ({u,v} : Finset V) := by simp [h.1.ne,h.2.1.ne]
  rw [cup,h.set_eq leg,card_insert_of_notMem he,card_pair h.2.2.ne]

theorem TightTriangle.next_cup (h : G.TightTriangle x u v)
    (legs : ∀ z ∈ G.joints, G.ActiveJoint z) : G.cup u = G.cup x := by
  rw [cup,cup,h.turn.set_eq (legs _ h.1.right_joint),h.set_eq (legs _ h.1.left_joint),
    pair_comm v x,insert_comm u x]

theorem TightTriangle.cup_same (h : G.TightTriangle x u v)
    (legs : ∀ z ∈ G.joints, G.ActiveJoint z) (hy : y ∈ G.cup x) : G.cup y = G.cup x := by
  rw [cup,h.set_eq (legs _ h.1.left_joint),mem_insert,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · rfl
  · exact h.next_cup legs
  · exact (h.turn.next_cup legs).trans (h.next_cup legs)

theorem layout_of_triangles (R : G.Routes) (hr : R.Simple)
    (hs : ∀ ⦃a b : V⦄ ⦃l : List V⦄, G.Arm a b l → l.length ≤ 1)
    (legs : ∀ z ∈ G.joints, G.ActiveJoint z)
    (tri : ∀ z ∈ G.joints, ∃ u v, G.TightTriangle z u v) :
    ∃ D : Darts G.joints, G.DartLayout D := by
  have ex : ∀ x, ∃ y, x ∈ G.joints → G.SingleLeg x y := by
    intro x
    by_cases hx : x ∈ G.joints
    · obtain ⟨y,hy⟩ := legs x hx
      exact ⟨y,fun _ => hy⟩
    exact ⟨x,fun he => (hx he).elim⟩
  choose m hm using ex
  have mate {x} (hx : x ∈ G.joints) : m x ∈ G.joints := by
    obtain ⟨l,p,_⟩ := hm x hx
    exact p.right_joint
  have invol {x} (hx : x ∈ G.joints) : m (m x) = x := by
    obtain ⟨u,v,h⟩ := tri _ (mate hx)
    exact h.unique_leg (hm _ (mate hx)) (hm x hx).symm
  have out {x} (hx : x ∈ G.joints) : m x ∉ G.cup x := by
    obtain ⟨l,p,hl⟩ := hm x hx
    rw [cup,mem_insert]
    rintro (he|he)
    · exact p.ne he.symm
    have e := R.arm_unique hr p (direct_arm hx (mate hx) (mem_inter.mp he).1)
    rw [e] at hl
    contradiction
  let D : Darts G.joints :=
    ⟨G.cup,m,fun _ hx => insert_subset hx inter_subset_right,
      fun _ _ => mem_insert_self _ _,
      fun x hx => by obtain ⟨u,v,h⟩ := tri x hx; exact h.cup_card (legs x hx),
      fun x _ hx => by obtain ⟨u,v,h⟩ := tri x hx; exact h.cup_same legs,
      fun _ hx => mate hx,fun _ hx => invol hx,fun _ hx => out hx⟩
  refine ⟨D,?_⟩
  intro x y l p
  have hlen := hs p
  by_cases he : l.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp he
    exact .inl ⟨mem_insert_of_mem (mem_inter.mpr ⟨p.direct,p.right_joint⟩),rfl⟩
  obtain ⟨u,v,h⟩ := tri _ p.left_joint
  have hp : l.length = 1 := by omega
  exact .inr ⟨h.unique_leg ⟨l,p,hp⟩ (hm x p.left_joint),hp⟩

end Chroma.Frame
end

/- TriangleFill -/
section
namespace Chroma.Frame.Routes
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} (R : G.Routes)
  {i j k I J : V} {a b c d e : List V}
  {f : V → Hue} {r : V → V → Hue}

private theorem fill_triangle_arms (hs : R.Simple) (h : TriangleRows.Shape R.core i j k I J)
    (hij : G.Arm i j a) (hik : G.Arm i k b) (hjk : G.Arm j k c)
    (hiI : G.Arm i I d) (hjJ : G.Arm j J e)
    (u : ArmFit a.length (f i) (r i j) (f j) (r j i))
    (v : ArmFit b.length (f i) (r i k) (f k) (r k i))
    (w : ArmFit c.length (f j) (r j k) (f k) (r k j))
    (p : ArmFit d.length (f i) (r i I) (f I) (r I i))
    (q : ArmFit e.length (f j) (r j J) (f J) (r J j)) :
    ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l →
      x ∈ ({i,j,k,I,J} : Finset V) → y ∈ ({i,j,k,I,J} : Finset V) →
      ArmFit l.length (f x) (r x y) (f y) (r y x) := by
  have row_i {y : V} {l : List V} (t : G.Arm i y l) :
      ArmFit l.length (f i) (r i y) (f y) (r y i) := by
    have hy := R.core_mem_iff_arm.mpr ⟨l,t⟩
    rw [h.row_i,mem_insert,mem_insert,mem_singleton] at hy
    rcases hy with h|h|h <;> subst y
    · rwa [R.arm_unique hs t hij]
    · rwa [R.arm_unique hs t hik]
    · rwa [R.arm_unique hs t hiI]
  have row_j {y : V} {l : List V} (t : G.Arm j y l) :
      ArmFit l.length (f j) (r j y) (f y) (r y j) := by
    have hy := R.core_mem_iff_arm.mpr ⟨l,t⟩
    rw [h.row_j,mem_insert,mem_insert,mem_singleton] at hy
    rcases hy with h|h|h <;> subst y
    · rw [← List.length_reverse]
      exact (row_i t.reverse).symm
    · rwa [R.arm_unique hs t hjk]
    · rwa [R.arm_unique hs t hjJ]
  intro x y l t hx hy
  rcases mem_insert.mp hx with he|hx
  · subst x
    exact row_i t
  rcases mem_insert.mp hx with he|hx
  · subst x
    exact row_j t
  rcases mem_insert.mp hy with he|hy
  · subst y
    rw [← List.length_reverse]
    exact (row_i t.reverse).symm
  rcases mem_insert.mp hy with he|hy
  · subst y
    rw [← List.length_reverse]
    exact (row_j t.reverse).symm
  exact (h.free _ hx _ hy (R.core_mem_iff_arm.mpr ⟨l,t⟩)).elim

/-- The triangle region contains the triangle i,j,k and two outside
vertices I,J. The three vertices k,I,J must be independent in the
contracted graph. No length assumption is needed on the exterior arms. -/
theorem canFill_triangle (hs : R.Simple) (hd : ({i,j,k,I,J} : Finset V).card = 5)
    (hij : G.Arm i j a) (hik : G.Arm i k b) (hjk : G.Arm j k c)
    (hiI : G.Arm i I d) (hjJ : G.Arm j J e)
    (hkI : I ∉ R.core.nb k) (hkJ : J ∉ R.core.nb k) (hIJ : J ∉ R.core.nb I)
    (hp : TriangleOK a.length b.length c.length d.length e.length) :
    R.CanFill {i,j,k,I,J} := by
  have hc := R.core_cubic hs
  have eiI := R.core_mem_iff_arm.mpr ⟨_,hiI⟩
  have ejJ := R.core_mem_iff_arm.mpr ⟨_,hjJ⟩
  have h := TriangleRows.shape hc hd (R.core_mem_iff_arm.mpr ⟨_,hij⟩)
    (R.core_mem_iff_arm.mpr ⟨_,hik⟩) (R.core_mem_iff_arm.mpr ⟨_,hjk⟩) eiI ejJ hkI hkJ hIJ
  obtain ⟨dij,dik,diI,diJ,djk,djI,djJ,dkI,dkJ,_⟩ := TriangleRows.distinct hd
  intro t ht
  obtain ⟨z,hz,ho,hk⟩ := h.row_k
  obtain ⟨u,hu,bu⟩ := sight_ban hc (R.core.symm eiI) (t I)
    (fun y hy he => ht _ (by simp) y hy (h.only_i y hy he))
  obtain ⟨v,hv,bv⟩ := sight_ban hc (R.core.symm ejJ) (t J)
    (fun y hy he => ht _ (by simp) y hy (h.only_j y hy he))
  obtain ⟨g,h₁,h₂,h₃,h₄,h₅,si,sj,sk,sI,sJ⟩ :=
    TriangleColors.exists_fit hp (ht k (by simp) z hz ho) hu hv
  let f := fun x => if x = i then g 0 else if x = j then g 1 else topHue
  let r := fun x y =>
    if x = i then (if y = j then g 2 else if y = k then g 4 else g 8)
    else if x = j then (if y = i then g 3 else if y = k then g 6 else g 10)
    else if y = i then (if x = k then g 5 else g 9)
    else if y = j then (if x = k then g 7 else g 11) else t x y
  have ext : ∀ x ∈ ({i,j,k,I,J} : Finset V), ∀ y ∈ R.core.nb x,
      y ∉ ({i,j,k,I,J} : Finset V) → f x = topHue ∧ r x y = t x y := by
    intro x _ y hy hno
    have hi : x ≠ i := by
      rintro rfl
      rw [h.row_i,mem_insert,mem_insert,mem_singleton] at hy
      rcases hy with he|he|he <;> exact hno (by simp [he])
    have hj : x ≠ j := by
      rintro rfl
      rw [h.row_j,mem_insert,mem_insert,mem_singleton] at hy
      rcases hy with he|he|he <;> exact hno (by simp [he])
    have yi : y ≠ i := fun e => hno (by simp [e])
    have yj : y ≠ j := fun e => hno (by simp [e])
    simp only [f,r,hi,hj,yi,yj,ite_false,and_self]
  have hiJ : r i j = g 2 := by simp only [r,ite_true]
  have hiK : r i k = g 4 := by simp only [r,ite_true,djk.symm,ite_false]
  have hiL : r i I = g 8 := by simp only [r,ite_true,djI.symm,dkI.symm,ite_false]
  have hjI : r j i = g 3 := by simp only [r,dij.symm,ite_false,ite_true]
  have hjK : r j k = g 6 := by simp only [r,dij.symm,dik.symm,ite_false,ite_true]
  have hjL : r j J = g 10 := by simp only [r,dij.symm,diJ.symm,dkJ.symm,ite_false,ite_true]
  have hki : r k i = g 5 := by simp only [r,dik.symm,djk.symm,ite_false,ite_true]
  have hkj : r k j = g 7 := by simp only [r,dik.symm,djk.symm,dij.symm,ite_false,ite_true]
  have hIi : r I i = g 9 := by simp only [r,diI.symm,djI.symm,dkI.symm,ite_false,ite_true]
  have hJj : r J j = g 11 := by
    simp only [r,diJ.symm,djJ.symm,dkJ.symm,dij.symm,ite_false,ite_true]
  refine ⟨f,r,?_,ext,R.fill_triangle_arms hs h hij hik hjk hiI hjJ ?_ ?_ ?_ ?_ ?_⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with he|he|he|he|he <;> subst x
    · rwa [h.row_i,image_insert,image_insert,image_singleton,hiJ,hiK,hiL]
    · rwa [h.row_j,image_insert,image_insert,image_singleton,hjI,hjK,hjL]
    · rwa [hk,image_insert,image_insert,image_singleton,hki,hkj,(ext k (by simp) z hz ho).2]
    · apply bu
      · rw [hIi]; exact h₄.2.1.symm
      · rwa [hIi]
      exact fun y hy he => (ext _ (by simp) y hy (h.only_i y hy he)).2
    · apply bv
      · rw [hJj]; exact h₅.2.1.symm
      · rwa [hJj]
      exact fun y hy he => (ext _ (by simp) y hy (h.only_j y hy he)).2
  · simpa only [f,hiJ,hjI,dij.symm,ite_true,ite_false] using h₁
  · simpa only [f,hiK,hki,dik.symm,djk.symm,ite_true,ite_false] using h₂
  · simpa only [f,hjK,hkj,dij.symm,dik.symm,djk.symm,ite_true,ite_false] using h₃
  · simpa only [f,hiL,hIi,diI.symm,djI.symm,ite_true,ite_false] using h₄
  · simpa only [f,hjL,hJj,dij.symm,diJ.symm,djJ.symm,ite_true,ite_false] using h₅

end Chroma.Frame.Routes
end

/- IrisCheck -/
section
/-! A certificate for a shore left behind by deleting a vertex or a
triangle. The three degree-two vertices determine the port order up to
permutation. All colours and all three pairs are checked on the table. -/
namespace Chroma
open Finset
open Border.ThreeCut

structure DeletedTable where
  tab : Table
  port : Fin 3 → ℕ
  draws : List (ℕ × ℕ)

def DeletedTable.Checked (r : DeletedTable) (tri : Bool) : Prop :=
  WellFormed r.tab ∧
  (∀ i < r.tab.length, (typed r.tab i).card = 2 → ∃ j, i = r.port j) ∧
  r.draws.all (fun cw => checkOffer r.tab r.port cw.1 cw.2) = true ∧
  Frame.replyCheck tri (r.draws.map Prod.snd) = true

def ReplyAfter (s : Table) (D : Finset ℕ) (tri : Bool) : Prop :=
  ∃ r : DeletedTable, r.Checked tri ∧ ∃ w, TrimMap s r.tab D w

variable {V : Type} [DecidableEq V] {A H : Frame V} {s : Table} {D : Finset ℕ}
    {f : ℕ → V} {r : DeletedTable} {tri : Bool} {a : Fin 3 → V}

theorem DeletedTable.Checked.sound (ok : r.Checked tri) (m : A.Models r.tab f)
    (ha : Function.Injective a) (hd : ∀ i, (A.nb (a i)).card = 2)
    (hs : Stable (A.Offers a)) : A.DeletedReply a tri := by
  obtain ⟨hw,hp,hc,hr⟩ := ok
  have chosen (i : Fin 3) : ∃ j, r.port j < r.tab.length ∧ f (r.port j) = a i := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A.nb (a i)).card by rw [hd]; decide)
    have hv := A.src hx
    rw [m.verts] at hv
    obtain ⟨k,hk,he⟩ := mem_image.mp hv
    have hl := mem_range.mp hk
    have he' : (typed r.tab k).card = 2 := by
      rw [← m.copy.card hl hw,← m.nb k hl,he,hd]
    obtain ⟨j,rfl⟩ := hp k hl he'
    exact ⟨j,hl,he⟩
  choose b hb he using chosen
  have inj : Function.Injective b := fun i j e =>
    ha ((he i).symm.trans ((congrArg (f ∘ r.port) e).trans (he j)))
  let σ := Equiv.ofBijective b (Finite.injective_iff_bijective.mp inj)
  have eq : a = (f ∘ r.port) ∘ σ := funext fun i => (he i).symm
  have hi : ∀ i, r.port i < r.tab.length := by
    intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact hb j
  have hj : Function.Injective r.port := by
    intro i j h
    obtain ⟨x,rfl⟩ := σ.surjective i
    obtain ⟨y,rfl⟩ := σ.surjective j
    exact congrArg σ (ha ((he x).symm.trans ((congrArg f h).trans (he y))))
  rw [eq] at hs ⊢
  refine Frame.DeletedReply.reindex (Frame.deletedReply_of_check ?_ ?_ hr) σ
  · intro q h e
    exact (Frame.offers_reindex_iff σ).mp (hs (h.reindex σ) e)
  · intro w h
    obtain ⟨cw,hcw,rfl⟩ := List.mem_map.mp h
    exact m.offer_all hw hi hj hc cw hcw

theorem ReplyAfter.sound (ok : ReplyAfter s D tri) (m : H.Models s f)
    (hw : WellFormed s) (hd : D ⊆ range s.length) (hv : A.verts = H.verts \ D.image f)
    (hn : ∀ x ∈ A.verts, A.nb x = H.nb x ∩ A.verts)
    (ha : Function.Injective a) (hp : ∀ i, (A.nb (a i)).card = 2)
    (hs : Stable (A.Offers a)) : A.DeletedReply a tri := by
  obtain ⟨r,hr,w,ht⟩ := ok
  exact hr.sound (m.trimmed hw hd hv hn ht) ha hp hs

end Chroma
end

/- IrisTables -/
section
/-! Representatives for all vertex and triangle deletions. Each map in the
case analysis lists the old vertex indices in hexadecimal, low digit first.
The last field of each table lists packed vertex colours and border words. -/
namespace Chroma
open Finset

private def vA0 : DeletedTable :=
  ⟨[[3,4],[5,6],[3,7],[0,2,8],[0,5,8],[1,4,6],[1,5,7],[2,6,8],[3,4,7]], ![0,1,2], [(204144,2948),(233848,996)]⟩

private theorem checked_vA0 : vA0.Checked false := by
  unfold DeletedTable.Checked WellFormed
  decide +kernel

private def vA1 : DeletedTable :=
  ⟨[[1,2],[0,5,6],[0,3,7],[2,8],[5,8],[1,4,6],[1,5,7],[2,6,8],[3,4,7]], ![0,3,4], [(46008,868),(201400,1764)]⟩

private theorem checked_vA1 : vA1.Checked false := by
  unfold DeletedTable.Checked WellFormed
  decide +kernel

private def vA2 : DeletedTable :=
  ⟨[[1,2],[0,3,4],[0,3,7],[1,2,8],[1,5,8],[4,6],[5,7],[2,6,8],[3,4,7]], ![0,5,6], [(210068,2964),(227628,804)]⟩

private theorem checked_vA2 : vA2.Checked false := by
  unfold DeletedTable.Checked WellFormed
  decide +kernel

private def vA4 : DeletedTable :=
  ⟨[[1,2,3],[0,4],[0,5,6],[0,7],[1,5,8],[2,4,6],[2,5,7],[3,6,8],[4,7]], ![1,3,8], [(52899,1252),(39730,1156),(208515,1892)]⟩

private theorem checked_vA4 : vA4.Checked false := by
  unfold DeletedTable.Checked WellFormed
  decide +kernel

private def tA : DeletedTable :=
  ⟨[[1,2],[0,3,4],[0,3,5],[1,2,6],[1,6],[2,6],[3,4,5]], ![0,4,5], [(12436,2180),(9324,2372)]⟩

private theorem checked_tA : tA.Checked true := by
  unfold DeletedTable.Checked WellFormed
  decide +kernel

private def vB0 : DeletedTable :=
  ⟨[[3,4],[5,6],[3,7],[0,2,5],[0,7,8],[1,3,6],[1,5,8],[2,4,8],[4,6,7]], ![0,1,2], [(204144,2948),(21432,996)]⟩

private theorem checked_vB0 : vB0.Checked false := by
  unfold DeletedTable.Checked WellFormed
  decide +kernel

private def vB2 : DeletedTable :=
  ⟨[[1,2],[0,3,4],[0,3,7],[1,2,5],[1,7,8],[3,6],[5,8],[2,4,8],[4,6,7]], ![0,5,6], [(129556,868),(74388,3716),(80852,996)]⟩

private theorem checked_vB2 : vB2.Checked false := by
  unfold DeletedTable.Checked WellFormed
  decide +kernel

private def vB7 : DeletedTable :=
  ⟨[[1,2,3],[0,4,5],[0,6],[0,4,7],[1,3,6],[1,7,8],[2,4],[3,5,8],[5,7]], ![2,6,8], [(107335,3428),(136329,3604),(27523,3172)]⟩

private theorem checked_vB7 : vB7.Checked false := by
  unfold DeletedTable.Checked WellFormed
  decide +kernel

private def tB : DeletedTable :=
  ⟨[[1,2],[0,3,4],[0,3,5],[1,2],[1,5,6],[2,4,6],[4,5]], ![0,3,6], [(2872,1092),(6292,3428)]⟩

private theorem checked_tB : tB.Checked true := by
  unfold DeletedTable.Checked WellFormed
  decide +kernel

private def vG0 : DeletedTable :=
  ⟨[[1,7],[0,2,8],[1,3,9],[2,4,10],[3,5,11],[4,12],[8,11],[0,9,12],[1,6,10],[2,7,11],[3,8,12],[4,6,9],[5,7,10]], ![0,5,6], [(25266652,3172),(55620828,2964)]⟩

private theorem checked_vG0 : vG0.Checked false := by
  unfold DeletedTable.Checked WellFormed
  decide +kernel

private def vG7 : DeletedTable :=
  ⟨[[1,6],[0,2,7],[1,3,8],[2,4,9],[3,5,10],[4,6,11],[0,5,12],[1,9,12],[2,10],[3,7,11],[4,8,12],[5,9],[6,7,10]], ![0,8,11], [(47897460,2852),(1766600,3300)]⟩

private theorem checked_vG7 : vG7.Checked false := by
  unfold DeletedTable.Checked WellFormed
  decide +kernel

private theorem point_A (i : ℕ) (hi : i < tenA.length) :
    ReplyAfter tenA {i} false := by
  change i < 10 at hi
  interval_cases i
  · exact ⟨vA0, checked_vA0, 0x987654321, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vA1, checked_vA1, 0x987654320, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vA2, checked_vA2, 0x987654310, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vA1, checked_vA1, 0x956784120, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vA4, checked_vA4, 0x987653210, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vA0, checked_vA0, 0x387204961, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vA2, checked_vA2, 0x387204915, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vA2, checked_vA2, 0x156204938, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vA0, checked_vA0, 0x156204973, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vA1, checked_vA1, 0x302784165, by unfold TrimMap; decide +kernel⟩

private theorem face_A (i j k : ℕ) (hi : i < tenA.length)
    (hj : j ∈ typed tenA i) (hk : k ∈ typed tenA i) (he : k ∈ typed tenA j) :
    ReplyAfter tenA {i,j,k} true := by
  have all : ∀ i < tenA.length, ∀ j ∈ typed tenA i, ∀ k ∈ typed tenA i,
      k ∈ typed tenA j → ({i,j,k} : Finset ℕ) = {2,6,7} := by
    decide +kernel
  have h := all i hi j hj k hk he
  rw [h]
  exact ⟨tA, checked_tA, 0x9854310, by unfold TrimMap; decide +kernel⟩

private theorem point_B (i : ℕ) (hi : i < tenB.length) :
    ReplyAfter tenB {i} false := by
  change i < 10 at hi
  interval_cases i
  · exact ⟨vB0, checked_vB0, 0x987654321, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vB0, checked_vB0, 0x769823450, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vB2, checked_vB2, 0x987654310, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vB0, checked_vB0, 0x769521480, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vB0, checked_vB0, 0x987250361, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vB2, checked_vB2, 0x769823401, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vB2, checked_vB2, 0x987250314, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vB7, checked_vB7, 0x986543210, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vB2, checked_vB2, 0x769521403, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vB7, checked_vB7, 0x768234501, by unfold TrimMap; decide +kernel⟩

private theorem face_B (i j k : ℕ) (hi : i < tenB.length)
    (hj : j ∈ typed tenB i) (hk : k ∈ typed tenB i) (he : k ∈ typed tenB j) :
    ReplyAfter tenB {i,j,k} true := by
  have all : ∀ i < tenB.length, ∀ j ∈ typed tenB i, ∀ k ∈ typed tenB i,
      k ∈ typed tenB j → ({i,j,k} : Finset ℕ) = {2,6,7} ∨ ({i,j,k} : Finset ℕ) = {5,8,9} := by
    decide +kernel
  have h := all i hi j hj k hk he
  rcases h with h | h
  · rw [h]
    exact ⟨tB, checked_tB, 0x9854310, by unfold TrimMap; decide +kernel⟩
  · rw [h]
    exact ⟨tB, checked_tB, 0x7623401, by unfold TrimMap; decide +kernel⟩

private theorem point_G (i : ℕ) (hi : i < petersenSeven.length) :
    ReplyAfter petersenSeven {i} false := by
  change i < 14 at hi
  interval_cases i
  · exact ⟨vG0, checked_vG0, 0xdcba987654321, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vG0, checked_vG0, 0x7dcba98065432, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vG0, checked_vG0, 0x87dcba9106543, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vG0, checked_vG0, 0x987dcba210654, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vG0, checked_vG0, 0xa987dcb321065, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vG0, checked_vG0, 0xba987dc432106, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vG0, checked_vG0, 0xcba987d543210, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vG7, checked_vG7, 0xdcba986543210, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vG7, checked_vG7, 0x7dcba90654321, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vG7, checked_vG7, 0x87dcba1065432, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vG7, checked_vG7, 0x987dcb2106543, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vG7, checked_vG7, 0xa987dc3210654, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vG7, checked_vG7, 0xba987d4321065, by unfold TrimMap; decide +kernel⟩
  · exact ⟨vG7, checked_vG7, 0xcba9875432106, by unfold TrimMap; decide +kernel⟩

private theorem face_G (i j k : ℕ) (hi : i < petersenSeven.length)
    (hj : j ∈ typed petersenSeven i) (hk : k ∈ typed petersenSeven i) (he : k ∈ typed petersenSeven j) :
    ReplyAfter petersenSeven {i,j,k} true := by
  have all : ∀ i < petersenSeven.length, ∀ j ∈ typed petersenSeven i, ∀ k ∈ typed petersenSeven i,
      k ∈ typed petersenSeven j → False := by
    decide +kernel
  have h := all i hi j hj k hk he
  exact h.elim

theorem triple_point_reply {s : Table} (hs : s ∈ tripleExceptions) {i : ℕ}
    (hi : i < s.length) : ReplyAfter s {i} false := by
  simp only [tripleExceptions,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact point_A i hi
  · exact point_B i hi
  · exact point_G i hi

theorem triple_face_reply {s : Table} (hs : s ∈ tripleExceptions) {i j k : ℕ}
    (hi : i < s.length) (hj : j ∈ typed s i) (hk : k ∈ typed s i) (he : k ∈ typed s j) :
    ReplyAfter s {i,j,k} true := by
  simp only [tripleExceptions,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact face_A i j k hi hj hk he
  · exact face_B i j k hi hj hk he
  · exact face_G i j k hi hj hk he

end Chroma
end

/- RouteInfinity -/
section
/-! The moving-region extension with all outgoing joints infinite, following
the local criterion in August Norman, Hexagon 2612.08707v1, section 3.
The exterior is left unchanged, including all crossing arm interiors. -/

namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V}
  {S D : Finset V} {x y : V} {l : List V} {c f g : V → Hue} {r : V → V → Hue}

/-- Each endpoint of an edge lost in restriction carries a mark. -/
theorem Marked.at_exit (hc : (G.restrict S).Marked c) (hx : x ∈ S)
    (he : y ∈ G.nb x) (hy : y ∉ S) :
    c x ≠ topHue ∧ (insert topHue (((G.restrict S).nb x).image c)).card = 2 := by
  have hn : ((G.restrict S).nb x).card ≠ 3 := by
    intro h
    have hm : y ∈ (G.restrict S).nb x := by rwa [G.restrict_full h]
    exact hy (G.restrict_mem.mp hm).2.2
  have h := hc.2 x (mem_inter.mpr ⟨G.src he,hx⟩)
  rwa [ite_eq_right hn] at h

/-- Infinite endpoints replace any number of virtual neighbours at once. -/
theorem Marked.extend_top (hc : (G.restrict S).Marked c)
    (ho : ∀ x ∈ S, g x = c x)
    (ht : ∀ x ∈ S, ∀ y ∈ G.nb x, y ∉ S → g y = topHue)
    (hi : ∀ x ∈ G.verts, x ∉ S → (∀ y ∈ G.nb x, g x ≠ g y) ∧ G.Local g x) :
    G.Marked g := by
  constructor
  · intro x y h
    by_cases hx : x ∈ S
    · rw [ho x hx]
      by_cases hy : y ∈ S
      · rw [ho y hy]
        exact hc.1 (G.restrict_mem.mpr ⟨hx,h,hy⟩)
      rw [ht x hx y h hy]
      exact (hc.at_exit hx h hy).1
    exact (hi x (G.src h) hx).1 y h
  intro x hx
  by_cases hs : x ∈ S
  · by_cases hn : G.nb x ⊆ S
    · have h := hc.2 x (mem_inter.mpr ⟨hx,hs⟩)
      rw [G.restrict_nb hs,inter_eq_left.mpr hn] at h
      rw [ho x hs,image_congr (fun y hy => ho y (hn hy))]
      exact h
    obtain ⟨y,hy,hn⟩ := not_subset.mp hn
    have him : (G.nb x).image g = insert topHue (((G.restrict S).nb x).image c) := by
      ext u
      rw [mem_insert,mem_image,mem_image]
      constructor
      · rintro ⟨z,hz,rfl⟩
        by_cases he : z ∈ S
        · exact .inr ⟨z,G.restrict_mem.mpr ⟨hs,hz,he⟩,(ho z he).symm⟩
        exact .inl (ht x hs z hz he)
      rintro (rfl | ⟨z,hz,rfl⟩)
      · exact ⟨y,hy,ht x hs y hy hn⟩
      exact ⟨z,(G.restrict_mem.mp hz).2.1,ho z (G.restrict_mem.mp hz).2.2⟩
    have h := hc.at_exit hs hy hn
    rw [ho x hs,him,insert_idem]
    split
    · exact h.2
    · exact h
  exact (hi x hx hs).2

namespace Routes
variable (R : G.Routes)

/-- Insert whole internal arms. Intersecting arm interiors agree up to
reversal, so a new realization never invalidates an earlier one. -/
private theorem paint_inside (hr : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l →
    x ∈ D → y ∈ D → ArmFit l.length (f x) (r x y) (f y) (r y x)) (U : Finset V) :
    ∃ g : V → Hue, (∀ v, v ∉ R.zone D ∨ v ∈ G.joints → g v = f v) ∧
      ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → x ∈ D → y ∈ D →
        ∀ a ∈ l, a ∈ U → G.ArmPaint (fun u b => r u (R.dst u b)) g x y l := by
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨f,fun _ _ => rfl,fun _ _ _ _ _ _ a _ ha => (notMem_empty a ha).elim⟩
  | @insert t U _ ih =>
    obtain ⟨g,hg,hU⟩ := ih
    by_cases ht : ∃ x ∈ D, ∃ y ∈ D, ∃ l, G.Arm x y l ∧ t ∈ l
    · obtain ⟨x,hx,y,hy,l,p,ht⟩ := ht
      have h := hr p hx hy
      rw [← hg x (.inr p.left_joint),← hg y (.inr p.right_joint)] at h
      obtain ⟨k,hk,hb,hd,hl⟩ := p.realize h
      have hp : G.ArmPaint (fun u b => r u (R.dst u b)) k x y l := by
        exact ⟨hb.trans (congrArg (r x) (R.of_arm p).1.symm),
          hd.trans (congrArg (r y) (R.of_arm p.reverse).1.symm),hl⟩
      have fixed (z : V) (hz : z ∉ R.zone D ∨ z ∈ G.joints) : k z = g z := by
        apply hk z
        intro hzl
        rcases hz with hz | hz
        · apply hz
          refine R.zone_mem.mpr (.inr ⟨x,hx,_,p.head_mem,?_,?_⟩)
          · rwa [(R.of_arm p).1]
          · rwa [(R.of_arm p).2]
        have he := p.degree hzl
        rw [mem_joints.mp hz] at he
        contradiction
      refine ⟨k,fun z hz => (fixed z hz).trans (hg z hz),?_⟩
      intro u v m q hu hv a ha hma
      by_cases hov : ∃ z, z ∈ m ∧ z ∈ l
      · obtain ⟨z,hzm,hzl⟩ := hov
        rcases q.overlap p hzm hzl with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,hm⟩
        · exact hp
        rw [hm]
        exact hp.reverse
      have hne : a ≠ t := fun e => hov ⟨a,ha,e.symm ▸ ht⟩
      have hq := hU q hu hv a ha ((mem_insert.mp hma).resolve_left hne)
      exact hq.congr q (fixed u (.inr q.left_joint)) (fixed v (.inr q.right_joint))
        (fun z hz => hk z (fun he => hov ⟨z,hz,he⟩))
    refine ⟨g,hg,?_⟩
    intro x y l p hx hy a ha hma
    have hne : a ≠ t := fun e => ht ⟨x,hx,y,hy,l,p,e ▸ ha⟩
    exact hU p hx hy a ha ((mem_insert.mp hma).resolve_left hne)

theorem realize_inside (hr : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l →
    x ∈ D → y ∈ D → ArmFit l.length (f x) (r x y) (f y) (r y x)) :
    ∃ g : V → Hue, (∀ v, v ∉ R.zone D ∨ v ∈ G.joints → g v = f v) ∧
      ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → x ∈ D → y ∈ D →
        g (l.headD y) = r x y ∧ G.InteriorFit l g := by
  obtain ⟨g,hg,hU⟩ := R.paint_inside hr G.verts
  refine ⟨g,hg,?_⟩
  intro x y l p hx hy
  cases l with
  | nil =>
    have h := armFit_zero.mp (hr p hx hy)
    exact ⟨(hg y (.inr p.right_joint)).trans h.2.2.symm,fun _ h => (List.not_mem_nil h).elim⟩
  | cons t l =>
    have ht : t ∈ t :: l := List.mem_cons_self ..
    have h := hU p hx hy t ht (p.in_verts ht)
    refine ⟨?_,h.2.2⟩
    exact h.1.trans (congrArg (r x) (R.of_arm p).1)

private theorem outside_sights (hR : R.Simple) (hd : D ⊆ G.joints)
    (hc : (G.restrict (G.verts \ R.zone D)).Marked c) :
    ∃ t : V → V → Hue,
      (∀ x ∈ D, ∀ y ∈ R.core.nb x, y ∉ D → t x y ≠ topHue) ∧
      ∀ x ∈ D, ∀ a ∈ G.nb x, t x (R.dst x a) = c a := by
  have each : ∀ x y : V, ∃ a, y ∈ R.core.nb x → a ∈ G.nb x ∧ R.dst x a = y := by
    intro x y
    by_cases hy : y ∈ R.core.nb x
    · obtain ⟨a,ha,_⟩ := R.core_unique_exit hR hy
      exact ⟨a,fun _ => ha⟩
    exact ⟨x,fun h => (hy h).elim⟩
  choose s hs using each
  refine ⟨fun x y => c (s x y),?_,?_⟩
  · intro x hx y hy hn
    obtain ⟨ha,he⟩ := hs x y hy
    have hu : s x y ∉ R.zone D := by rwa [R.zone_touch hd hx ha,he]
    have hv : x ∉ G.verts \ R.zone D := fun h => (mem_sdiff.mp h).2 (R.zone_in hx)
    exact (hc.at_exit (mem_sdiff.mpr ⟨G.sub ha,hu⟩) (G.symm ha) hv).1
  intro x hx a ha
  obtain ⟨hm,he⟩ := hs x _ (R.core_mem.mpr ⟨hd hx,a,ha,rfl⟩)
  exact congrArg c (hR x (hd hx) hm ha he)

/-- Any solution of the marked remainder extends through a fillable zone. -/
theorem fill_zone (hR : R.Simple) (hd : D ⊆ G.joints)
    (hf : (G.restrict (G.verts \ R.zone D)).Filled) (h : R.CanFill D) : G.Filled := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨t,ht,he⟩ := R.outside_sights hR hd hc
  obtain ⟨f,r,hcard,hout,hr⟩ := h t ht
  let k := fun x => if x ∈ D then f x else c x
  have hj (x : V) (hx : x ∈ D) : k x = f x := ite_eq_left hx
  have hk : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → x ∈ D → y ∈ D →
      ArmFit l.length (k x) (r x y) (k y) (r y x) := by
    intro x y l p hx hy
    rw [hj x hx,hj y hy]
    exact hr p hx hy
  obtain ⟨g,hg,hp⟩ := R.realize_inside hk
  have joint (x : V) (hx : x ∈ D) : g x = f x :=
    (hg x (.inr (hd hx))).trans (hj x hx)
  have away (x : V) (hx : x ∈ G.verts \ R.zone D) : g x = c x := by
    have hn := (mem_sdiff.mp hx).2
    exact (hg x (.inl hn)).trans (ite_eq_right (fun h => hn (R.zone_in h)))
  have near (x : V) (hx : x ∈ D) (a : V) (ha : a ∈ G.nb x) :
      g a = r x (R.dst x a) ∧ g x ≠ g a := by
    rw [joint x hx]
    by_cases hy : R.dst x a ∈ D
    · have p := R.arm (hd hx) ha
      have e := (hp p hx hy).1
      rw [R.head (hd hx) ha] at e
      exact ⟨e,by rw [e]; exact (hr p hx hy).1⟩
    have hm := R.core_mem.mpr ⟨hd hx,a,ha,rfl⟩
    have hu : a ∉ R.zone D := by rwa [R.zone_touch hd hx ha]
    obtain ⟨htop,hs⟩ := hout x hx _ hm hy
    rw [away a (mem_sdiff.mpr ⟨G.sub ha,hu⟩),hs,htop,← he x hx a ha]
    exact ⟨rfl,(ht x hx _ hm hy).symm⟩
  refine ⟨g,hc.extend_top away ?_ ?_⟩
  · intro v hv x he' hx
    have hz : x ∈ R.zone D := by
      by_contra hn
      exact hx (mem_sdiff.mpr ⟨G.sub he',hn⟩)
    have ha := G.symm he'
    have hn := (mem_sdiff.mp hv).2
    have hx' : x ∈ D := by
      by_contra hn'
      exact hn (R.zone_inside hd hz hn' ha)
    exact (joint x hx').trans (hout x hx' _ (R.core_mem.mpr ⟨hd hx',v,ha,rfl⟩)
      (mt (R.zone_touch hd hx' ha).mpr hn)).1
  intro v hv hn
  have hz : v ∈ R.zone D := by
    by_contra he'
    exact hn (mem_sdiff.mpr ⟨hv,he'⟩)
  rcases R.zone_mem.mp hz with hj' | ⟨x,hx,a,ha,hy,hm⟩
  · refine ⟨fun a ha => (near v hj' a ha).2,?_⟩
    have e : (G.nb v).image g = (G.nb v).image (fun a => r v (R.dst v a)) :=
      image_congr fun a ha => (near v hj' a ha).1
    rw [Local,ite_eq_left (mem_joints.mp (hd hj')),e]
    have h' := hcard v hj'
    rw [R.core_nb (hd hj'),image_image] at h'
    exact h'
  have p := R.arm (hd hx) ha
  have h' := (hp p hx hy).2 v hm
  rw [Local,p.degree hm,ite_eq_right (by decide : 2 ≠ 3)]
  exact h'

private theorem long_pair (m : ℕ) (hm : 2 ≤ m) (a b : Hue) :
    ∃ c d : Hue, c ≠ topHue ∧ c ≠ a ∧ d ≠ topHue ∧ d ≠ b ∧
      ArmFit m topHue c topHue d := by
  obtain ⟨c,hc,hca,hcb⟩ := sight_avoid a b
  by_cases he : m % 2 = 0
  · obtain ⟨d,hd,hdb,hdc⟩ := sight_avoid b c
    exact ⟨c,d,hc,hca,hd,hdb,(armFit_even (by omega) he).mpr
      ⟨hc.symm,hd.symm,hc,hd,hdc.symm,.inr rfl,.inr rfl⟩⟩
  exact ⟨c,c,hc,hca,hc,hcb,(armFit_odd (by omega) (by omega)).mpr
    ⟨hc.symm,hc.symm,hc,hc,rfl,.inl rfl⟩⟩

/-- Both ends of a long arm can be made infinite. Parity dictates whether
the two internal sightings must coincide or differ. -/
theorem canFill_long (hR : R.Simple) (p : G.Arm x y l) (hm : 2 ≤ l.length) :
    R.CanFill {x,y} := by
  intro t ht
  have hx : x ∈ ({x,y} : Finset V) := by simp
  have hy : y ∈ ({x,y} : Finset V) := by simp
  have hxy := R.core_mem_iff_arm.mpr ⟨l,p⟩
  have hyx := R.core.symm hxy
  have nx (z : V) (hz : z ∈ R.core.nb x) (hn : z ≠ y) :
      z ∉ ({x,y} : Finset V) := by simp [(R.core.ne hz).symm,hn]
  have ny (z : V) (hz : z ∈ R.core.nb y) (hn : z ≠ x) :
      z ∉ ({x,y} : Finset V) := by simp [(R.core.ne hz).symm,hn]
  obtain ⟨a,_,ha⟩ := sight_ban (R.core_cubic hR) hxy (t x)
    (fun z hz hn => ht x hx z hz (nx z hz hn))
  obtain ⟨b,_,hb⟩ := sight_ban (R.core_cubic hR) hyx (t y)
    (fun z hz hn => ht y hy z hz (ny z hz hn))
  obtain ⟨c,d,hc,hca,hd,hdb,hfit⟩ := long_pair _ hm a b
  let r (u v : V) := if v ∈ ({x,y} : Finset V) then (if u = x then c else d) else t u v
  have ex : r x y = c := by simp [r]
  have ey : r y x = d := by simp [r,p.ne.symm]
  refine ⟨fun _ => topHue,r,?_,?_,?_⟩
  · intro u hu
    rw [mem_insert,mem_singleton] at hu
    rcases hu with hu | hu <;> subst u
    · exact ha (r x) (by rwa [ex]) (by rwa [ex])
        (fun z hz hn => ite_eq_right (nx z hz hn))
    exact hb (r y) (by rwa [ey]) (by rwa [ey])
      (fun z hz hn => ite_eq_right (ny z hz hn))
  · exact fun _ _ _ _ hn => ⟨rfl,ite_eq_right hn⟩
  intro u v k q hu hv
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> subst u <;> subst v
  · exact (q.ne rfl).elim
  · rw [R.arm_unique hR q p,ex,ey]
    exact hfit
  · rw [R.arm_unique hR q p.reverse,List.length_reverse,ex,ey]
    exact hfit.symm
  exact (q.ne rfl).elim

theorem fill_long (hR : R.Simple) (p : G.Arm x y l) (hm : 2 ≤ l.length)
    (hf : (G.restrict (G.verts \ R.zone {x,y})).Filled) : G.Filled := by
  have hd : ({x,y} : Finset V) ⊆ G.joints := by
    intro u hu
    rw [mem_insert,mem_singleton] at hu
    rcases hu with hu | hu <;> subst u
    · exact p.left_joint
    exact p.right_joint
  exact R.fill_zone hR hd hf (R.canFill_long hR p hm)

end Routes
end Chroma.Frame
end

/- DartExpansion -/
section
/-! Lifting the two edge colours to the expanded triangles. Each subdividing
vertex gets the other finite colour. -/

namespace Chroma.Frame
open Finset Darts
variable {V : Type} [DecidableEq V] {G : Frame V} {D : Darts G.joints}
  {x : V} {f : V → Hue} {e : V → Bool}

theorem DartLayout.core_nb (h : G.DartLayout D) (R : G.Routes) (hs : R.Simple)
    (hx : x ∈ G.joints) : R.core.nb x = insert (D.m x) ((D.T x).erase x) := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨l,p⟩ := R.core_mem_iff_arm.mp hy
    rcases h p with ⟨hm,_⟩ | ⟨hm,_⟩
    · exact mem_insert_of_mem (mem_erase.mpr ⟨p.ne.symm,hm⟩)
    exact mem_insert.mpr (.inl hm)
  rw [card_insert_of_notMem (fun he => D.out hx (mem_of_mem_erase he)),
    card_erase_of_mem (D.mem hx),D.card hx,R.core_cubic hs x hx]

private theorem one_tone : ∀ (b : Bool) (a c : Hue), (a = topHue ∨ a = tone b) →
    (c = topHue ∨ c = tone b) → (a = topHue → c ≠ topHue) →
    ArmFit 1 a (tone (!b)) c (tone (!b)) := by decide

namespace Routes
variable (R : G.Routes)

/-- A skeleton assignment using destination colours in place of raw exits. -/
theorem fill_via_core (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hj : G.joints.Nonempty) (f : V → Hue) (r : V → V → Hue)
    (hc : ∀ x ∈ G.joints, ((R.core.nb x).image (r x)).card = 2)
    (ha : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l →
      ArmFit l.length (f x) (r x y) (f y) (r y x)) : G.Filled := by
  refine (filled_iff_skelFit hl hn hj).mpr ⟨f,fun x a => r x (R.dst x a),?_,?_⟩
  · intro x hx
    have h := hc x hx
    rw [R.core_nb hx,image_image] at h
    exact h
  intro x y l p
  change ArmFit _ _ (r x (R.dst x (l.headD y))) _ (r y (R.dst y (l.reverse.headD x)))
  rw [(R.of_arm p).1,(R.of_arm p.reverse).1]
  exact ha p

/-- Expand every triple to a triangle. The common colour of the matched
pair is retained by at least one endpoint, and its opposite colour is
already visible across a triangle edge at both endpoints. -/
theorem fill_expansion (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hj : G.joints.Nonempty) (hR : R.Simple) (D : Darts G.joints)
    (h : G.DartLayout D) (e : V → Bool) (he : D.Bicolor e) : G.Filled := by
  obtain ⟨f,hf,hpair,hpalette⟩ := he.paint
  have hinj {x : V} (hx : x ∈ G.joints) : Set.InjOn f (↑(D.T x) : Set V) :=
    card_image_iff.mp (by rw [hpalette hx,D.card hx]; decide)
  let r := fun x y => if y = D.m x then tone (!(e x)) else f y
  have tri {x y : V} (hx : x ∈ G.joints) (hy : y ∈ D.T x) : r x y = f y :=
    ite_eq_right (fun he' : y = D.m x => D.out hx (he' ▸ hy))
  have leg (x : V) : r x (D.m x) = tone (!(e x)) := ite_eq_left rfl
  apply R.fill_via_core hl hn hj f r
  · intro x hx
    have hne : f x ≠ tone (!(e x)) := by
      rcases hf hx with h' | h'
      · rw [h']
        exact (tone_finite _).symm
      rw [h']
      cases e x <;> decide
    have hm : tone (!(e x)) ∈ (D.T x).image f := by
      rw [hpalette hx]
      cases e x <;> decide
    obtain ⟨y,hy,heq⟩ := mem_image.mp hm
    have hhit : tone (!(e x)) ∈ ((D.T x).erase x).image f :=
      mem_image.mpr ⟨y,mem_erase.mpr ⟨fun e' => hne (e' ▸ heq),hy⟩,heq⟩
    have hi := (hinj hx).mono (coe_subset.mpr (erase_subset x (D.T x)))
    have ht : ((D.T x).erase x).image (r x) = ((D.T x).erase x).image f :=
      image_congr fun _ hz => tri hx (mem_of_mem_erase hz)
    rw [h.core_nb R hR hx,image_insert,leg,ht,insert_eq_of_mem hhit,
      card_image_of_injOn hi,card_erase_of_mem (D.mem hx),D.card hx]
  intro x y l p
  have hx := p.left_joint
  have hy := p.right_joint
  rcases h p with ⟨hm,hlen⟩ | ⟨hm,hlen⟩
  · have hn' : x ∈ D.T y := by rw [D.same hx hm]; exact D.mem hx
    rw [hlen,tri hx hm,tri hy hn']
    exact armFit_zero.mpr ⟨fun eq => p.ne (hinj hx (D.mem hx) hm eq),rfl,rfl⟩
  subst y
  have hback : r (D.m x) x = tone (!(e x)) := by
    unfold r
    rw [D.invol hx,he.1 hx,ite_eq_left rfl]
  have hf' := hf hy
  rw [he.1 hx] at hf'
  rw [hlen,leg,hback]
  exact one_tone _ _ _ (hf hx) hf' (hpair hx)

end Routes
end Chroma.Frame
end

/- OSColorCheck -/
section
namespace Chroma.OS.Ink

def column (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | m :: ms => ((m >>> k) &&& 1) ||| (column k ms <<< 1)

def full (n : ℕ) := ((1 : ℕ) <<< n) - 1

def shade (n w i : ℕ) : Plane :=
  ((w >>> (2*i*n)) &&& full n,(w >>> ((2*i+1)*n)) &&& full n)

def paint (n w x : ℕ) := shade n w (4*x)

def port (g : Core) (n w x y : ℕ) :=
  shade n w (4*x + 1 + (g.table[x]?.getD []).idxOf y)

def listed (g : Core) (x y : ℕ) : Bool :=
  decide (y < g.table.length) && (g.edges.contains (x,y) || g.edges.contains (y,x))

def row (g : Core) (n w x : ℕ) : Bool :=
  match g.table[x]? with
  | some [a,b,c] =>
    let z := port g n w x
    listed g x a && listed g x b && listed g x c &&
    (mix (full n) (z a) (z b) (z c) == full n)
  | _ => false

def beam (g : Core) (t : ℕ) (ms : List ℕ) (w k : ℕ) : Bool :=
  let n := ms.length
  let e := g.edges[k]?.getD (0,0)
  fit (full n) (column k ms) (t.testBit k)
    (paint n w e.1) (port g n w e.1 e.2)
    (paint n w e.2) (port g n w e.2 e.1) == full n

def check (g : Core) (t : ℕ) (ms : List ℕ) (w : ℕ) : Bool :=
  everyIndex (row g ms.length w) g.table.length &&
  everyIndex (beam g t ms w) g.edges.length

variable {g : Core} {ms : List ℕ} {m j t w x y : ℕ}

theorem column_bit (k : ℕ) (hm : ms[j]? = some m) :
    (column k ms).testBit j = m.testBit k := by
  induction ms generalizing j with
  | nil => simp at hm
  | cons p ps ih =>
    rw [column,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
      show (1 : ℕ) = 2^0 by decide,Nat.testBit_two_pow,Nat.testBit_shiftLeft]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hm
      simp [hm]
    | succ j => simp [ih (show ps[j]? = some m from hm)]

theorem full_bit (hm : ms[j]? = some m) : (full ms.length).testBit j = true := by
  rw [full,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact (List.getElem?_eq_some_iff.mp hm).choose

theorem beam_sound (hm : ms[j]? = some m) (k : ℕ) (hk : k < g.edges.length)
    (h : beam g t ms w k = true) :
    ArmFit (armLength m t k)
      (read j (paint ms.length w g.edges[k].1))
      (read j (port g ms.length w g.edges[k].1 g.edges[k].2))
      (read j (paint ms.length w g.edges[k].2))
      (read j (port g ms.length w g.edges[k].2 g.edges[k].1)) := by
  simp only [beam,List.getElem?_eq_getElem hk,Option.getD_some,beq_iff_eq] at h
  rw [armLength,← column_bit k hm]
  apply fit_bit (full_bit hm)
  rw [h]
  exact full_bit hm

theorem row_sound (hm : ms[j]? = some m) (h : row g ms.length w x = true) :
    (∀ y ∈ typed g.table x, y < g.table.length ∧ ((x,y) ∈ g.edges ∨ (y,x) ∈ g.edges)) ∧
    ((typed g.table x).image (fun y => read j (port g ms.length w x y))).card = 2 := by
  unfold row at h
  split at h
  · rename_i a b c e
    simp only [Bool.and_eq_true,listed,decide_eq_true_eq,Bool.or_eq_true,
      List.contains_iff_mem,beq_iff_eq] at h
    obtain ⟨⟨⟨ha,hb⟩,hc⟩,hz⟩ := h
    simp only [typed,e,Option.getD_some,List.toFinset_cons,List.toFinset_nil]
    constructor
    · intro y hy
      simp only [Finset.mem_insert,Finset.notMem_empty,or_false] at hy
      rcases hy with rfl|rfl|rfl <;> assumption
    · simp only [Finset.image_insert,Finset.image_empty]
      apply (mix_bit (full_bit hm) _ _ _).mp
      rw [hz]
      exact full_bit hm
  · contradiction

end Chroma.OS.Ink
end

/- OSColorLift -/
section
namespace Chroma.OS
open Finset

def Colorable (g : Core) (t : ℕ) (ms : List ℕ) : Prop :=
  ∀ {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {f : ℕ → V} {m : ℕ},
    G.Linked 2 → 3 ≤ G.verts.card → G.joints.Nonempty → R.Simple →
    R.core.Models g.table f → m ∈ ms →
    (∀ (i : ℕ) (hi : i < g.edges.length), ∃ l,
      G.Arm (f g.edges[i].1) (f g.edges[i].2) l ∧ l.length = armLength m t i) → G.Filled

namespace Ink

variable {g : Core} {ms : List ℕ} {t : ℕ}

theorem empty (g : Core) (t : ℕ) : Colorable g t [] := by
  intro V _ G R f m _ _ _ _ _ hm
  exact (List.not_mem_nil hm).elim

private theorem lift {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
    {f : ℕ → V} {m : ℕ} (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hj : G.joints.Nonempty) (hs : R.Simple) (hf : R.core.Models g.table f)
    (we : ∀ (i : ℕ) (hi : i < g.edges.length), ∃ l,
      G.Arm (f g.edges[i].1) (f g.edges[i].2) l ∧ l.length = armLength m t i)
    (c : ℕ → Hue) (p : ℕ → ℕ → Hue)
    (hv : ∀ x < g.table.length,
      (∀ y ∈ typed g.table x, y < g.table.length ∧ ((x,y) ∈ g.edges ∨ (y,x) ∈ g.edges)) ∧
      ((typed g.table x).image (p x)).card = 2)
    (he : ∀ (k : ℕ) (hk : k < g.edges.length),
      ArmFit (armLength m t k) (c g.edges[k].1) (p g.edges[k].1 g.edges[k].2)
        (c g.edges[k].2) (p g.edges[k].2 g.edges[k].1)) : G.Filled := by
  classical
  let u := Function.invFunOn f (↑(range g.table.length) : Set ℕ)
  have hu (i : ℕ) (hi : i < g.table.length) : u (f i) = i :=
    hf.inj.leftInvOn_invFunOn (mem_range.mpr hi)
  have index {x : V} (hx : x ∈ G.joints) : ∃ i < g.table.length, f i = x := by
    rw [← R.core_verts,hf.verts] at hx
    obtain ⟨i,hi,ei⟩ := mem_image.mp hx
    exact ⟨i,mem_range.mp hi,ei⟩
  apply R.fill_via_core hl hn hj (c ∘ u) (fun x y => p (u x) (u y))
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := index hx
    rw [hf.nb i hi,image_image,hu i hi,← (hv i hi).2]
    apply congrArg Finset.card
    apply image_congr
    intro j hj'
    exact congrArg (p i) (hu j ((hv i hi).1 j hj').1)
  intro x y l a
  obtain ⟨i,hi,rfl⟩ := index a.left_joint
  have hy := R.core_mem_iff_arm.mpr ⟨l,a⟩
  rw [hf.nb i hi] at hy
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hy
  obtain ⟨hj'',hed⟩ := (hv i hi).1 j hj'
  simp only [Function.comp_apply,hu i hi,hu j hj'']
  rcases hed with hk|hk
  · obtain ⟨k,hk,ek⟩ := List.mem_iff_getElem.mp hk
    obtain ⟨q,hq,eq⟩ := we k hk
    rw [ek] at hq
    rw [R.arm_unique hs a hq,eq]
    simpa only [ek] using he k hk
  · obtain ⟨k,hk,ek⟩ := List.mem_iff_getElem.mp hk
    obtain ⟨q,hq,eq⟩ := we k hk
    rw [ek] at hq
    rw [R.arm_unique hs a hq.reverse,List.length_reverse,eq]
    simpa only [ek] using (he k hk).symm

theorem sound (w : ℕ) (h : check g t ms w = true) : Colorable g t ms := by
  intro V _ G R f m hl hn hj hs hf hm we
  obtain ⟨j,hj',hj''⟩ := List.mem_iff_getElem.mp hm
  have eq : ms[j]? = some m := (List.getElem?_eq_getElem hj').trans (congrArg some hj'')
  rw [check,Bool.and_eq_true,everyIndex_iff,everyIndex_iff] at h
  exact lift hl hn hj hs hf we (fun i => read j (paint ms.length w i))
    (fun i k => read j (port g ms.length w i k))
    (fun i hi => row_sound eq (h.1 i hi)) (fun k hk => beam_sound eq k hk (h.2 k hk))

end Ink
end Chroma.OS
end

/- StarMove -/
section
/-! Choosing an extendible star with connected complement. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {v w : V} {D : Finset V}

theorem Cubic.cross_star (hc : G.Cubic) (hv : v ∈ G.verts)
    (htri : ∀ x ∈ G.nb v, ∀ y ∈ G.nb v, y ∉ G.nb x) :
    G.cross (insert v (G.nb v)) = 6 := by
  have each (x : V) (hx : x ∈ G.nb v) : (G.nb x \ insert v (G.nb v)).card = 2 := by
    have he : G.nb x ∩ insert v (G.nb v) = {v} := by
      ext y
      rw [mem_inter,mem_insert,mem_singleton]
      exact ⟨fun h => h.2.resolve_right (fun e => htri x hx y e h.1),
        by rintro rfl; exact ⟨G.symm hx,.inl rfl⟩⟩
    have hu := card_sdiff_add_card_inter (G.nb x) (insert v (G.nb v))
    rw [he,card_singleton,hc x (G.sub hx)] at hu
    omega
  rw [cross,sum_insert (G.loop v),sdiff_eq_empty_iff_subset.mpr (subset_insert _ _),
    card_empty,zero_add,sum_congr rfl each,sum_const,smul_eq_mul,hc v hv]

namespace Routes
variable {R : G.Routes}

structure StarMove (R : G.Routes) (D : Finset V) : Prop where
  center : ∃ v ∈ G.joints, D = insert v (R.core.nb v) ∧
    (∀ x ∈ R.core.nb v, ∀ y ∈ R.core.nb v, y ∉ R.core.nb x) ∧
    (∀ ⦃x : V⦄ ⦃l : List V⦄, G.Arm v x l → l.length ≤ 1) ∧
    ∃ x l, G.Arm v x l ∧ l.length = 1
  sub : D ⊆ G.joints
  card : D.card = 4
  cross : R.crossing D = 6
  linked : (R.core.restrict (G.joints \ D)).Linked 1
  fill : R.CanFill D

theorem StarMove.mark (h : R.StarMove D) :
    ∃ x ∈ D, ∃ y ∈ D, ∃ l, G.Arm x y l ∧ l.length = 1 := by
  obtain ⟨v,_,rfl,_,_,x,l,p,he⟩ := h.center
  exact ⟨v,mem_insert_self _ _,x,mem_insert_of_mem (R.core_mem_iff_arm.mpr ⟨l,p⟩),l,p,he⟩

theorem StarMove.residue (h : R.StarMove D) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hj : 5 ≤ G.joints.card) : (G.restrict (G.verts \ R.zone D)).Linked 1 := by
  refine R.residue_linked hl hn h.sub ?_ h.linked
  apply card_pos.mp
  rw [card_sdiff_of_subset h.sub,h.card]
  omega

variable (R)

theorem make_star_move (hs : R.Simple) (hv : v ∈ G.joints)
    (htri : ∀ x ∈ R.core.nb v, ∀ y ∈ R.core.nb v, y ∉ R.core.nb x)
    (hshort : ∀ ⦃x : V⦄ ⦃l : List V⦄, G.Arm v x l → l.length ≤ 1)
    (hmark : ∃ x l, G.Arm v x l ∧ l.length = 1)
    (hlink : (R.core.restrict (G.joints \ insert v (R.core.nb v))).Linked 1) :
    R.StarMove (insert v (R.core.nb v)) := by
  have hd : insert v (R.core.nb v) ⊆ G.joints := insert_subset hv (R.core.nb_sub v)
  have hc := R.core_cubic hs
  refine ⟨⟨v,hv,rfl,htri,hshort,hmark⟩,hd,?_,?_,hlink,R.canFill_star hs hv htri hshort hmark⟩
  · rw [card_insert_of_notMem (R.core.loop v),hc v hv]
  · rw [← R.core_cross hs hd]
    exact hc.cross_star hv htri

/-- The chosen marked arm remains inside the moved zone, even if the
centre changes to the other end of that arm. -/
theorem star_move_edge (ht : R.Stable 3) (hn : 7 ≤ G.joints.card)
    (hshort : ∀ ⦃a b : V⦄ ⦃l : List V⦄, G.Arm a b l → l.length ≤ 1)
    (htri : ∀ x ∈ R.core.nb v, ∀ y ∈ R.core.nb v, y ∉ R.core.nb x)
    {l : List V} (p : G.Arm v w l) (he : l.length = 1) :
    R.StarMove (insert v (R.core.nb v)) ∨ R.StarMove (insert w (R.core.nb w)) := by
  have hs := R.simple_of_stable ht (by omega)
  by_cases h : (R.core.restrict (G.joints \ insert v (R.core.nb v))).Linked 1
  · exact .inl (R.make_star_move hs p.left_joint htri (fun _ _ q => hshort q)
      ⟨w,l,p,he⟩ h)
  obtain ⟨ht',hl⟩ := ((R.stable_iff hs).mp ht).switch_star hn
    (R.core_mem_iff_arm.mpr ⟨l,p⟩) h
  exact .inr (R.make_star_move hs p.right_joint ht' (fun _ _ q => hshort q)
    ⟨v,_,p.reverse,by rw [List.length_reverse,he]⟩ hl)

theorem star_move (ht : R.Stable 3) (hn : 7 ≤ G.joints.card)
    (hshort : ∀ ⦃a b : V⦄ ⦃l : List V⦄, G.Arm a b l → l.length ≤ 1)
    (htri : ∀ x ∈ R.core.nb v, ∀ y ∈ R.core.nb v, y ∉ R.core.nb x)
    (hmark : ∃ x l, G.Arm v x l ∧ l.length = 1) : ∃ D, R.StarMove D := by
  obtain ⟨x,l,p,he⟩ := hmark
  rcases R.star_move_edge ht hn hshort htri p he with h | h
  · exact ⟨_,h⟩
  · exact ⟨_,h⟩

end Routes
end Chroma.Frame
end

/- RouteBlock -/
section
/-! Lifting bridgeless blocks of the residual core along the subdivided edges. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V}
  {x y u w a v : V} {l m : List V} {D S T U : Finset V}

private theorem Line.exit_edge (p : G.Line y x l) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ a ∈ U, ∃ b ∈ G.nb a, b ∉ U ∧ (a = x ∨ a ∈ l) ∧ (b = y ∨ b ∈ l) := by
  induction l generalizing x with
  | nil =>
    rw [Line] at p
    exact ⟨x,hx,y,p,hy,.inl rfl,.inl rfl⟩
  | cons z l ih =>
    rw [Line] at p
    by_cases hz : z ∈ U
    · obtain ⟨a,ha,b,hb,hb',ha',hb''⟩ := ih p.2.2.2 hz
      exact ⟨a,ha,b,hb,hb',.inr (List.mem_cons.mpr ha'),
        hb''.imp_right (List.mem_cons_of_mem z)⟩
    exact ⟨x,hx,z,p.1,hz,.inl rfl,.inr (List.mem_cons_self ..)⟩

private theorem Arm.same_start (p : G.Arm x y l) (q : G.Arm u w m)
    (ha : a = x ∨ a ∈ l) (ha' : a = u ∨ a ∈ m) (hne : x ≠ w) : x = u := by
  rcases ha with rfl | ha
  · rcases ha' with h | h
    · exact h
    have he := q.degree h
    rw [p.1] at he
    contradiction
  rcases ha' with rfl | h
  · have he := p.degree ha
    rw [q.1] at he
    contradiction
  exact ((p.overlap q ha h).resolve_right fun e => hne e.1).1

/-- A bridgeless induced subgraph containing a joint cannot truncate a
chain through one of its degree-two vertices. -/
private theorem Line.start_inside (p : G.Line y x l)
    (hu : U ⊆ G.verts) (hc : (G.restrict U).Linked 2)
    (hj : (G.joints ∩ U).Nonempty) (hv : v ∈ l) (hm : v ∈ U) : x ∈ U := by
  induction l generalizing x with
  | nil => contradiction
  | cons a l ih =>
    have hd := p.degree (List.mem_cons_self ..)
    rw [Line] at p
    have ha : a ∈ U := by
      rcases List.mem_cons.mp hv with rfl | h
      · exact hm
      exact ih p.2.2.2 h
    have hs : {a} ⊂ (G.restrict U).verts := by
      rw [G.restrict_verts hu]
      refine ⟨singleton_subset_iff.mpr ha,fun h => ?_⟩
      obtain ⟨z,hz⟩ := hj
      obtain ⟨hz,hz'⟩ := mem_inter.mp hz
      rw [mem_singleton.mp (h hz')] at hz
      rw [mem_joints.mp hz] at hd
      contradiction
    have h := hc _ hs (singleton_nonempty _)
    rw [(G.restrict U).cross_single,← hd] at h
    have he := eq_of_subset_of_card_le (G.restrict_sub U a) h
    exact (G.restrict_mem.mp (he.symm ▸ G.symm p.1 : x ∈ (G.restrict U).nb a)).2.2

namespace Routes
variable (R : G.Routes)

/-- A shore with no joint sees all its incident edges inside the zone. -/
private theorem zone_meets (hl : G.Linked 2) (ht : T ⊆ G.joints)
    (hu : U ⊂ R.zone T) (hu' : U.Nonempty) (hk : (G.restrict (R.zone T)).cross U ≤ 1) :
    (T ∩ U).Nonempty := by
  by_contra h
  have he : (G.restrict (R.zone T)).cross U = G.cross U := by
    unfold cross
    apply sum_congr rfl
    intro x hx
    rw [G.restrict_nb (hu.1 hx),inter_eq_left.mpr (R.zone_inside ht (hu.1 hx)
      (fun hx' => h ⟨x,mem_inter.mpr ⟨hx',hx⟩⟩))]
  rw [he] at hk
  have hv := R.zone_sub ht
  have := hl U ⟨hu.1.trans hv,fun e => hu.2 (hv.trans e)⟩ hu'
  omega

private theorem zone_exit (ht : T ⊆ G.joints) (hx : x ∈ T ∩ U)
    (hy : y ∈ (R.core.restrict T).nb x) (hy' : y ∉ T ∩ U) :
    ∃ l, G.Arm x y l ∧ y ∉ U ∧ ∃ a ∈ U, ∃ b ∈ (G.restrict (R.zone T)).nb a,
      b ∉ U ∧ (a = x ∨ a ∈ l) ∧ (b = y ∨ b ∈ l) := by
  obtain ⟨hx',he,hy⟩ := R.core.restrict_mem.mp hy
  obtain ⟨l,p⟩ := R.core_mem_iff_arm.mp he
  have hn : y ∉ U := fun h => hy' (mem_inter.mpr ⟨hy,h⟩)
  obtain ⟨a,ha,b,hb,hb',ha',hb''⟩ := p.line.exit_edge (mem_inter.mp hx).2 hn
  have hi {v} (hv : v ∈ l) := (R.arm_mem_zone_iff ht p hv).mpr ⟨hx',hy⟩
  refine ⟨l,p,hn,a,ha,b,G.restrict_mem.mpr ⟨?_,hb,?_⟩,hb',ha',hb''⟩
  · exact ha'.elim (fun e => e.symm ▸ R.zone_in hx') hi
  · exact hb''.elim (fun e => e.symm ▸ R.zone_in hy) hi

/-- Distinct crossing core edges give distinct crossing edges of the zone. -/
theorem zone_linked (hl : G.Linked 2) (ht : T ⊆ G.joints)
    (hc : (R.core.restrict T).Linked 2) : (G.restrict (R.zone T)).Linked 2 := by
  intro U hu hun
  by_contra! hsmall
  have hk : (G.restrict (R.zone T)).cross U ≤ 1 := by omega
  have hkc := (G.restrict (R.zone T)).cross_compl hu.1
  rw [G.restrict_verts (R.zone_sub ht)] at hu hkc
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hu.2
  have h1 := R.zone_meets hl ht hu hun hk
  have hs : R.zone T \ U ⊂ R.zone T := by
    obtain ⟨v,hv⟩ := hun
    exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hu.1 hv))).2 hv⟩
  obtain ⟨v,hv⟩ := R.zone_meets hl ht hs ⟨z,mem_sdiff.mpr ⟨hz,hz'⟩⟩ (hkc.le.trans hk)
  obtain ⟨hv,hv'⟩ := mem_inter.mp hv
  have h2 : T ∩ U ⊂ (R.core.restrict T).verts := by
    rw [R.core.restrict_verts ht]
    exact ⟨inter_subset_left,fun h => (mem_sdiff.mp hv').2 (mem_inter.mp (h hv)).2⟩
  obtain ⟨x,hx,y,hy,hy',u,hu,w,hw,hw',hne⟩ := hc.two_edges h2 h1
  obtain ⟨l,p,hny,a,ha,b,hb,hb',ha',hb''⟩ := R.zone_exit ht hx hy hy'
  obtain ⟨m,q,hnw,c,hc,d,hd,hd',hc',hd''⟩ := R.zone_exit ht hu hw hw'
  obtain ⟨rfl,rfl⟩ := cross_unique_of_le_one hk ha hb hb' hc hd hd'
  rcases hne with hn | hn
  · exact hn (p.same_start q ha' hc' (fun e => hnw (e ▸ (mem_inter.mp hx).2)))
  · exact hn (p.reverse.same_start q.reverse (hb''.imp_right List.mem_reverse.mpr)
      (hd''.imp_right List.mem_reverse.mpr) (fun e => hny (e.symm ▸ (mem_inter.mp hu).2)))


/-- All internal chains through a vertex of a bridgeless set with a joint
have both endpoints in the set. -/
theorem linked_subset_zone (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hu : U ⊆ G.verts) (hc : (G.restrict U).Linked 2)
    (hj : (G.joints ∩ U).Nonempty) : U ⊆ R.zone (G.joints ∩ U) := by
  intro v hv
  rcases joint_or_arm hl hn (hj.mono inter_subset_left) (hu hv) with hv' | ⟨x,y,l,p,hm⟩
  · exact R.zone_in (mem_inter.mpr ⟨hv',hv⟩)
  exact (R.arm_mem_zone_iff inter_subset_left p hm).mpr
    ⟨mem_inter.mpr ⟨p.left_joint,p.line.start_inside hu hc hj hm hv⟩,
      mem_inter.mpr ⟨p.right_joint,
        p.reverse.line.start_inside hu hc hj (List.mem_reverse.mpr hm) hv⟩⟩

/-- For nested sets of joints, expanding both sets preserves the cut size. -/
theorem zone_restrict_cross (hR : R.Simple) (ht : T ⊆ G.joints) (hs : S ⊆ T) :
    (G.restrict (R.zone T)).cross (R.zone S) = (R.core.restrict T).cross S := by
  have hj := hs.trans ht
  unfold cross
  rw [← sum_subset (s₁ := S) R.zone_in (fun i hi hn =>
    show ((G.restrict (R.zone T)).nb i \ R.zone S).card = 0 by
      rw [sdiff_eq_empty_iff_subset.mpr ((G.restrict_sub _ i).trans
        (R.zone_inside hj hi hn)),card_empty])]
  apply sum_congr rfl
  intro x hx
  have he : (R.core.restrict T).nb x \ S =
      ((G.restrict (R.zone T)).nb x \ R.zone S).image (R.dst x) := by
    ext y
    rw [mem_sdiff,mem_image]
    constructor
    · rintro ⟨hy,hy'⟩
      obtain ⟨_,he,hy⟩ := R.core.restrict_mem.mp hy
      obtain ⟨_,a,ha,rfl⟩ := R.core_mem.mp he
      exact ⟨a,mem_sdiff.mpr ⟨G.restrict_mem.mpr
        ⟨R.zone_in (hs hx),ha,(R.zone_touch ht (hs hx) ha).mpr hy⟩,
        mt (R.zone_touch hj hx ha).mp hy'⟩,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
      obtain ⟨_,ha,hz⟩ := G.restrict_mem.mp ha
      exact ⟨R.core.restrict_mem.mpr ⟨hs hx,R.core_mem.mpr ⟨hj hx,a,ha,rfl⟩,
        (R.zone_touch ht (hs hx) ha).mp hz⟩,mt (R.zone_touch hj hx ha).mpr ha'⟩
  rw [he,card_image_of_injOn ((hR x (hj hx)).mono
    (coe_subset.mpr (sdiff_subset.trans (G.restrict_sub _ _))))]

/-- Contract a bridgeless set between a set of joints and its zone. -/
theorem core_linked_of_zone (hR : R.Simple) (ht : T ⊆ G.joints)
    (htu : T ⊆ U) (hu : U ⊆ R.zone T) (hc : (G.restrict U).Linked 2) :
    (R.core.restrict T).Linked 2 := by
  rintro S hs ⟨x,hx⟩
  rw [R.core.restrict_verts ht] at hs
  rw [← R.zone_restrict_cross hR ht hs.1]
  by_contra! hk
  have hu' : U ⊆ (G.restrict (R.zone T)).verts := by
    rw [G.restrict_verts (R.zone_sub ht)]
    exact hu
  have hc' : ((G.restrict (R.zone T)).restrict U).Linked 2 := by
    rwa [G.restrict_restrict hu]
  have he := linked_side hu' hc' (S := R.zone S) (by omega) (htu (hs.1 hx)) (R.zone_in hx)
  exact hs.2 fun z hz => (R.zone_joint (hs.1.trans ht) (ht hz)).mp (he (htu hz))

theorem zone_sub_residue (hd : D ⊆ G.joints) (ht : T ⊆ G.joints \ D) :
    R.zone T ⊆ G.verts \ R.zone D := by
  intro v hv
  rcases R.zone_mem.mp hv with h | ⟨x,hx,a,ha,_,hm⟩
  · exact R.residue_joint hd (ht h)
  exact R.residue_arm hd (ht hx) (R.arm (mem_sdiff.mp (ht hx)).1 ha) hm

/-- Every residual core block lifts to a block after deleting the zone,
including the case of a single surviving joint. -/
theorem residue_block (hR : R.Simple) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hd : D ⊆ G.joints) (ht : (R.core.restrict (G.joints \ D)).Block T) :
    (G.restrict (G.verts \ R.zone D)).Block (R.zone T) := by
  obtain ⟨htn,ht,hc,hmax⟩ := ht
  rw [R.core.restrict_verts (S := G.joints \ D) sdiff_subset] at ht hmax
  rw [R.core.restrict_restrict ht] at hc
  have hj := ht.trans sdiff_subset
  have hz := R.zone_sub_residue hd ht
  refine ⟨htn.mono R.zone_in,by rwa [G.restrict_verts sdiff_subset],?_,?_⟩
  · rw [G.restrict_restrict hz]
    exact R.zone_linked hl hj hc
  intro U hu htu huc
  rw [G.restrict_verts sdiff_subset] at hu
  rw [G.restrict_restrict hu] at huc
  have htu' : T ⊆ G.joints ∩ U := subset_inter hj (R.zone_in.trans htu)
  have hsub : G.joints ∩ U ⊆ G.joints \ D := by
    intro z hz'
    obtain ⟨hz',hzu⟩ := mem_inter.mp hz'
    exact mem_sdiff.mpr ⟨hz',fun e => (mem_sdiff.mp (hu hzu)).2 (R.zone_in e)⟩
  have hzu := R.linked_subset_zone hl hn (hu.trans sdiff_subset) huc (htn.mono htu')
  have hcu := R.core_linked_of_zone hR inter_subset_left inter_subset_right hzu huc
  have he := hmax _ hsub htu' (by rwa [R.core.restrict_restrict hsub])
  rw [he] at hzu
  exact Subset.antisymm hzu htu

end Routes
end Chroma.Frame
end

/- BorderPair -/
section
/-! Turning a deleted vertex or an added edge into a boundary constraint. -/
namespace Chroma.Frame.PortCut
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S : Finset V}
    {a b : Fin 3 → V} {c : V → Hue} {i j : Fin 3}

theorem middle_of_filled_erase (h : G.PortCut S a b) (i : Fin 3)
    (hf : (G.restrict (S.erase (a i))).Filled) :
    ∃ p, (G.restrict S).Offers a p ∧ p.Middle i := by
  obtain ⟨d, ht, hp, hl⟩ := filled_erase_top hf
  obtain ⟨p, hr⟩ := exists_realizes hp (fun x hx hn => hl x hx (hn i)) h.port_card
  refine ⟨p, ⟨d, hr⟩, fun j hj => ?_⟩
  rw [← hr.hue i, ht, ← hr.test]
  exact (hl _ (h.shore.left j) (h.injA.ne hj)).front_top (h.port_card j).le

theorem realizes_of_valid (h : G.PortCut S a b) (hc : G.Cubic)
    (hv : (G.restrict S).Valid c) : ∃ p, (G.restrict S).Realizes a c p := by
  refine exists_realizes hv.1 (fun x hx hn => ?_) h.port_card
  have hd := h.full_else hc x hx hn
  rw [Local, ite_eq_left hd]
  exact hv.2 x hx hd

theorem mutual_of_adds (h : G.PortCut S a b) (hc : G.Cubic)
    (e : (G.restrict S).Adds H (a i) (a j)) (hf : H.Paint) :
    ∃ p, (G.restrict S).Offers a p ∧ p.Mutual i j := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨p, hr⟩ := h.realizes_of_valid hc (e.restriction hd)
  refine ⟨p, ⟨d, hr⟩, ?_, ?_⟩
  · rw [← hr.hue j, ← hr.test, Front, ite_eq_left (h.port_card i)]
    exact ⟨(e.permit hd).1, (e.permit hd).2 (h.port_card i)⟩
  · rw [← hr.hue i, ← hr.test, Front, ite_eq_left (h.port_card j)]
    exact ⟨(e.symm.permit hd).1, (e.symm.permit hd).2 (h.port_card j)⟩

end Chroma.Frame.PortCut
end
