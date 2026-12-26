import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Lift.Engine

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {m n : ℕ}

def digitRow (n w : ℕ) := assemble 2 (trit w) n

def redigit (n : ℕ) (q : ℕ → ℕ) :=
  assemble (2*n) (fun i => forced (q i) (digitRow n)) 7

lemma digitRow_lt (n w : ℕ) : digitRow n w < 2^(2*n) :=
  assemble_lt fun _ _ => (Nat.mod_lt _ (show 0 < 3 by decide)).trans (by decide)

lemma redigit_cell (q : ℕ → ℕ) (i : Index) (j : Fin n) :
    cell 2 (redigit n q) (i.val*n+j.val) = trit (q i.val) j.val := by
  have hp : ∀ k < n, trit (q i.val) k < 2^2 :=
    fun k _ => (Nat.mod_lt _ (show 0 < 3 by decide)).trans (by decide)
  have hr : ∀ k < 7, forced (q k) (digitRow n) < 2^(2*n) := fun _ _ => digitRow_lt _ _
  apply cell_ext (cell_size _ _ _) (hp _ j.isLt)
  intro b hb
  rw [cell_read hb,redigit,show 2*(i.val*n+j.val)+b = 2*n*i.val+(2*j.val+b) by ring,
    assemble_read hr i.isLt (show 2*j.val+b < 2*n by omega),
    forced_eq,digitRow,assemble_read hp j.isLt hb]

lemma redigit_eq {q : ℕ → ℕ} {y : View n} (hq : holdsRows y q 7) :
    decode n (redigit n q) = y := by
  funext j i
  have he := redigit_cell q i j
  rw [cell,board,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,
    hq i i.isLt,rwCode_read] at he
  rw [decode,Zhex,he,ZMod.natCast_zmod_val]

def rows10 (w i : ℕ) := cell 10 w i

def given (m g rows : ℕ) :=
  every (fun i => rows10 rows i == rwCode (decode m g) (Fin.ofNat 7 i)) 7

lemma given_sound {g rows : ℕ} (ht : given m g rows = true) :
    holdsRows (decode m g) (rows10 rows) 7 := by
  intro i hi
  have h := beq_iff_eq.mp (every_sound ht hi)
  rwa [show Fin.ofNat 7 i.val = i by exact Fin.ext (Nat.mod_eq_of_lt i.isLt)] at h

structure Shelf where
  scale : ℕ
  groups : ℕ
  slots : ℕ
  width : ℕ
  offsets : ℕ
  data : ℕ

def Shelf.fetch (p : Shelf) (q : ℕ → ℕ) (b : ℕ) :=
  let key := (b <<< 56) + assemble 8 q 7
  let t := (p.scale * key) % (board 89)
  let d := cell 16 p.offsets (t % p.groups)
  cell p.width p.data ((t/p.groups + d) % p.slots)

def finishLeaf (m n g a : ℕ) (p : Shelf) (q : ℕ → ℕ) (b : ℕ) :=
  forced (redigit n q) fun y => forced b fun c =>
    forced (p.fetch q c) (fastDone m n g y a c)

variable {g rows : ℕ} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K}

lemma finishLeaf_sound (h : Extension (decode m g) y s t u v)
    (hf : Further (decode m g) y s t u v) {q : ℕ → ℕ} (hq : holdsRows y q 7)
    (p : Shelf) :
    finishLeaf m n g (signCode s t) p q (ternary u v) ≠ true := by
  rw [finishLeaf,forced_eq,forced_eq,forced_eq]
  have he := redigit_eq hq
  rw [← he] at h hf
  exact fastDone_sound h hf

def emptyShelf : Shelf := ⟨1,1,1,1,0,0⟩

def fullSign (m item : ℕ) := sigA item + 2^m * board (sigB item)

def urgent (m n item rows : ℕ) (p : Shelf) (q : ℕ → ℕ) :=
  traverseSet longChoice (finishLeaf m n (dest item) (fullSign m item) p q)
    (3^(m+n)) (surviving m n (rows10 rows) q)

def meet (m n item X tape k : ℕ) (p : Shelf) (q : ℕ → ℕ) :=
  slimScan m n X tape k q (finishLeaf m n (dest item) (fullSign m item) p q)

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {m n : ℕ}

def gate (H a b : ℕ) := board (min H b) ^^^ board (min H a)

lemma gate_bit {H a b j : ℕ} (hj : j < H) (ha : a ≤ j) (hb : j < b) :
    (gate H a b).testBit j = true := by
  have h₁ : j < min H b := lt_min hj hb
  have h₂ : ¬ j < min H a := by omega
  simp [gate,Nat.testBit_xor,board,Nat.shiftLeft_eq,h₁,h₂]

def rowOffset (y : View n) := rwCode y 0 * 3^n + rwCode y 1

def headGate (n a b : ℕ) := gate (3^n) (a / 3^n) (b / 3^n + 1)

def laterGate (n a b w : ℕ) := gate (3^n) (a - w * 3^n) (b - w * 3^n)

lemma gate_read {y : View n} {a b : ℕ} (ha : a ≤ rowOffset y) (hb : rowOffset y < b) :
    (headGate n a b).testBit (rwCode y 0) = true ∧
    (laterGate n a b (rwCode y 0)).testBit (rwCode y 1) = true := by
  have h₀ : rwCode y 0 < 3^n := imageTrit_lt _ _
  have h₁ : rwCode y 1 < 3^n := imageTrit_lt _ _
  have he : rowOffset y / 3^n = rwCode y 0 := by
    rw [rowOffset,add_comm,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt h₁,zero_add]
  refine ⟨gate_bit h₀ ?_ ?_,gate_bit h₁ ?_ ?_⟩
  · exact (Nat.div_le_div_right ha).trans_eq he
  · exact Nat.lt_succ_of_le (he.symm.trans_le (Nat.div_le_div_right hb.le))
  · unfold rowOffset at ha
    omega
  · unfold rowOffset at hb
    omega

def updateZero (n z w : ℕ) := z &&& zeroRow n w
def updateTie (n e w : ℕ) := e &&& tieRow n w

def headWalk (m n s t a b : ℕ) (r : ℕ → ℕ) (finish : (ℕ → ℕ) → Bool) :=
  let z := board n
  let e := startTies n t
  let q := fun (_ : ℕ) => 0
  traverseSet shortChoice (fun w =>
    forced (updateZero n z w) fun z₁ => forced (updateTie n e w) fun e₁ =>
      let q₁ := enter q 0 w
      traverseSet shortChoice (fun d =>
        forced (updateZero n z₁ d) fun z₂ => forced (updateTie n e₁ d) fun e₂ =>
          fixedWalk m n s t r finish 4 z₂ e₂ (enter q₁ 1 d))
        (3^n) (domains m n s t r q₁ 1 z₁ e₁ &&& laterGate n a b w))
    (3^n) (available n z e &&& headGate n a b)

lemma headWalk_sound {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v)
    (hp : ∀ j, positive (y j)) (ho : inOrder y t)
    {r : ℕ → ℕ} {a b : ℕ} (hn : n ≤ 6) (hr : holdsRows x r 7)
    (ha : a ≤ rowOffset y) (hb : rowOffset y < b)
    {finish : (ℕ → ℕ) → Bool} (hf : ∀ k, holdsRows y k 7 → finish k ≠ true)
    (hw : headWalk m n (sgCode s) (sgCode t) a b r finish = true) : False := by
  obtain ⟨h₀,h₁⟩ := gate_read ha hb
  have hc := initial_clean y h.right
  have hq : holdsRows y (fun _ => 0) (0:Index).val :=
    fun i hi => False.elim (Nat.not_lt_zero _ hi)
  have hv := clean.available (i:=0) hc hp ho
  rw [headWalk] at hw
  have hx := traverseSet_sound (j := rwCode y 0) hw (by rw [Nat.testBit_and,hv,h₀]; rfl)
  rw [forced_eq,forced_eq] at hx
  let q₁ := enter (fun _ => 0) 0 (rwCode y 0)
  have hq₁ : holdsRows y q₁ (1:Index).val := hq.enter
  have hc₁ : clean y t (1:Index).val (updateZero n (board n) (rwCode y 0))
      (updateTie n (startTies n (sgCode t)) (rwCode y 0)) :=
    clean.next (i := 0) hc
  have hd := domains_sound (i:=1) h hp ho hr hq₁ hc₁
  have hy := traverseSet_sound (j := rwCode y 1) hx (by
    rw [Nat.testBit_and,h₁,Bool.and_true]
    exact hd)
  rw [forced_eq,forced_eq] at hy
  exact fixedWalk_sound (d := 4) h hp ho hn (by decide) hr hq₁.enter hc₁.next hf hy

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {m n item a b rows tape k : ℕ}

def Segment (m n item a b : ℕ) :=
  ∀ {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ} {u : Fin m → K} {v : Fin n → K},
    Extension (decode m (dest item)) y s t u v →
    Further (decode m (dest item)) y s t u v →
    sgCode s = sigA item → sgCode t = board (sigB item) →
    (∀ j, positive (y j)) → inOrder y t →
    a ≤ rowOffset y → rowOffset y < b → False

lemma Segment.attach {d : ℕ} (h : Segment m n item a b)
    (h' : Segment m n item b d) : Segment m n item a d := by
  intro y s t u v h₁ h₂ h₃ h₄ h₅ h₆ ha hd
  by_cases hb : rowOffset y < b
  · exact h h₁ h₂ h₃ h₄ h₅ h₆ ha hb
  exact h' h₁ h₂ h₃ h₄ h₅ h₆ (Nat.le_of_not_lt hb) hd

lemma Segment.complete (h : Segment m n item 0 (3^n*3^n)) : ¬ reached m n item := by
  intro he
  obtain ⟨y,s,t,u,v,h₁,h₂,h₃,h₄,h₅,h₆⟩ := activeProblem.ordered he
  refine h h₁ h₂ h₃ h₄ h₅ h₆ (Nat.zero_le _) ?_
  have hx : rwCode y 0 < 3^n := imageTrit_lt _ _
  have hy : rwCode y 1 < 3^n := imageTrit_lt _ _
  have hl := Nat.mul_le_mul_right (3^n) hx
  rw [Nat.succ_mul] at hl
  unfold rowOffset
  omega

def directly (m n item rows a b : ℕ) (p : Shelf) :=
  headWalk m n (sigA item) (board (sigB item)) a b (rows10 rows)
    (urgent m n item rows p)

def viaMatrix (m n item rows tape k a b : ℕ) (p : Shelf) :=
  forced (slimPack m (rows10 rows)) fun X =>
    flatten m X tape k == 0 &&
      headWalk m n (sigA item) (board (sigB item)) a b (rows10 rows)
        (meet m n item X tape k p)

def runRange (m n item rows tape k a b : ℕ) (p : Shelf) :=
  given m (dest item) rows &&
    if k = 0 then directly m n item rows a b p else viaMatrix m n item rows tape k a b p

theorem runRange_sound {p : Shelf} (hm : m ≤ 6) (hn : n ≤ 6)
    (h : runRange m n item rows tape k a b p = true) : Segment m n item a b := by
  intro y s t u v he hf hs ht hp ho ha hb
  rw [runRange,Bool.and_eq_true] at h
  have hr := given_sound h.1
  have hsig : fullSign m item = signCode s t := by rw [fullSign,sign_split,hs,ht]
  have hw := h.2
  split at hw
  · rw [directly,← hs,← ht] at hw
    refine headWalk_sound he hp ho hn hr ha hb ?_ hw
    intro q hq hc
    have hv := surviving_sound he hm hn hr hq
    have hw' := traverseSet_sound hc hv
    rw [hsig] at hw'
    exact finishLeaf_sound he hf hq p hw'
  rw [viaMatrix,forced_eq,Bool.and_eq_true,beq_iff_eq,slimPack_eq,← hs,← ht] at hw
  refine headWalk_sound he hp ho hn hr ha hb ?_ hw.2
  intro q hq hc
  rw [meet,slimScan_eq,hsig] at hc
  exact finishLeaf_sound he hf hq p (crossScan_sound he hr hq hw.1 hc)

def runSafe (m n item rows tape k a b : ℕ) (p : Shelf) :=
  forced item fun w => runRange m n w rows tape k a b p

theorem verifyRange (rows tape k : ℕ) (p : Shelf)
    (hm : m ≤ 6) (hn : n ≤ 6)
    (h : runSafe m n item rows tape k a b p = true) : Segment m n item a b :=
  runRange_sound hm hn h

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {m n a b c : ℕ} {z : Register}

def Covered (m n : ℕ) (z : Register) (a b : ℕ) :=
  ∀ i, a ≤ i → i < b → ¬ reached m n (z.item i)

lemma Covered.one (h : ¬ reached m n (z.item a)) : Covered m n z a (a+1) := by
  intro i ha hb
  have he : i = a := by omega
  rwa [he]

lemma Covered.pair (h : Covered m n z a b) (h' : Covered m n z b c) : Covered m n z a c := by
  intro i ha hc
  by_cases hb : i < b
  · exact h i ha hb
  exact h' i (by omega) hc

lemma Covered.finish (h : Covered m n z 0 z.count) : z.clear m n :=
  fun i hi => h i (Nat.zero_le _) hi

end ElevenGeom.Recovery.Seven
end
