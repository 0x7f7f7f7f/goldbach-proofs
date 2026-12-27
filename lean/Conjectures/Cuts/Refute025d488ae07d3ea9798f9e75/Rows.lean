import Conjectures.Cuts.Refute025d488ae07d3ea9798f9e75.Flags

/- Changes of binary coordinates, the finite board and the realification of its cuts. -/

noncomputable section
namespace ReefObstruction

abbrev Trio := Bool × Bool × Bool

namespace Trio

def zero : Trio := (false, false, false)

def add (f g : Trio) : Trio := (f.1 ^^ g.1, f.2.1 ^^ g.2.1, f.2.2 ^^ g.2.2)

def eval (f x : Trio) : Bool :=
  (f.1 && x.1) ^^ (f.2.1 && x.2.1) ^^ (f.2.2 && x.2.2)

def points : Finset Trio := Finset.univ.erase zero

theorem mem_points {f : Trio} : f ∈ points ↔ f ≠ zero := by simp [points]

theorem points_card : points.card = 7 := by decide

theorem add_comm (f g : Trio) : add f g = add g f := by
  simp only [add, Bool.xor_comm]

theorem add_self (f : Trio) : add f f = zero := by simp [add, zero]

theorem add_cancel (f g : Trio) : add f (add f g) = g := by
  simp [add]

theorem add_eq_zero {f g : Trio} : add f g = zero ↔ f = g := by
  constructor
  · intro h
    have k := add_cancel f g
    rw [h] at k
    simpa [add, zero] using k
  · rintro rfl
    exact add_self _

theorem add_ne_left {f g : Trio} (hg : g ≠ zero) : add f g ≠ f :=
  fun h => hg ((add_cancel f g).symm.trans (by rw [h, add_self]))

theorem add_ne_right {f g : Trio} (hf : f ≠ zero) : add f g ≠ g := by
  rw [add_comm]
  exact add_ne_left hf

theorem eval_comm (f x : Trio) : eval f x = eval x f := by
  simp only [eval, Bool.and_comm]

private theorem distribute (a b c : Bool) : ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by
  cases c <;> simp

theorem eval_add (f g x : Trio) : eval (add f g) x = (eval f x ^^ eval g x) := by
  have exchange : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
    decide
  simp only [eval, add, distribute]
  rw [exchange (f.1 && x.1), exchange]

theorem eval_add_right (f x y : Trio) : eval f (add x y) = (eval f x ^^ eval f y) := by
  rw [eval_comm, eval_add, eval_comm x, eval_comm y]

def completions (f g : Trio) : Finset Trio := Finset.univ \ {zero, f, g, add f g}

def Independent (f g h : Trio) : Prop := f ≠ zero ∧ g ≠ zero ∧ f ≠ g ∧ h ∈ completions f g

variable {f g h : Trio}

theorem span_card (hf : f ≠ zero) (hg : g ≠ zero) (hne : f ≠ g) :
    ({zero, f, g, add f g} : Finset Trio).card = 4 := by
  simp [Ne.symm hf, Ne.symm hg, Ne.symm (mt add_eq_zero.mp hne),
    hne, Ne.symm (add_ne_left (f:=f) hg), Ne.symm (add_ne_right (g:=g) hf)]

theorem completions_card (hf : f ≠ zero) (hg : g ≠ zero) (hne : f ≠ g) :
    (completions f g).card = 4 := by
  rw [completions, Finset.card_sdiff_of_subset (Finset.subset_univ _), span_card hf hg hne]
  decide

theorem complete (hf : f ≠ zero) (hg : g ≠ zero) (hne : f ≠ g) :
    ∃ h, Independent f g h := by
  obtain ⟨h, hm⟩ := Finset.card_pos.mp (show 0 < (completions f g).card by
    rw [completions_card hf hg hne]
    decide)
  exact ⟨h, hf, hg, hne, hm⟩

private theorem orthogonal_size :
    ∀ x : Trio, x ≠ zero → (Finset.univ.filter (fun y => eval y x = false)).card = 4 := by
  decide +kernel

def transform (f g h x : Trio) : Trio := (eval f x, eval g x, eval h x)

theorem Independent.injective (ok : Independent f g h) :
    Function.Injective (transform f g h) := by
  intro x y e
  by_contra ne
  let K := Finset.univ.filter fun v => eval v (add x y) = false
  have k {v : Trio} (he : eval v x = eval v y) : v ∈ K := by
    simp [K, eval_add_right, he]
  have a : eval f x = eval f y := congrArg Prod.fst e
  have b : eval g x = eval g y := congrArg (fun u : Trio => u.2.1) e
  have c : eval h x = eval h y := congrArg (fun u : Trio => u.2.2) e
  have sub : ({zero, f, g, add f g} : Finset Trio) ⊆ K := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨k (by simp [eval, zero]), k a, k b, k (by rw [eval_add, eval_add, a, b])⟩
  obtain ⟨hf, hg, hne, hh⟩ := ok
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [span_card hf hg hne]
    exact (orthogonal_size _ (mt add_eq_zero.mp ne)).le)
  exact (Finset.mem_sdiff.mp hh).2 (eq.symm ▸ k c)

def perm (ok : Independent f g h) : Equiv.Perm Trio :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp ok.injective)

theorem perm_apply (ok : Independent f g h) (x : Trio) :
    perm ok x = (eval f x, eval g x, eval h x) := rfl

theorem independent_iff :
    Independent f g h ↔ f ≠ zero ∧ g ≠ zero ∧ h ≠ zero ∧ f ≠ g ∧
      f ≠ h ∧ g ≠ h ∧ add f g ≠ h := by
  simp only [Independent, completions, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_insert, Finset.mem_singleton]
  grind

theorem Independent.swap (ok : Independent f g h) : Independent g f h := by
  rw [independent_iff] at *
  rw [add_comm]
  grind

theorem Independent.rotate (ok : Independent f g h) : Independent g h f := by
  rw [independent_iff] at *
  obtain ⟨a, b, c, ab, ac, bc, sum⟩ := ok
  refine ⟨b, c, a, bc, ab.symm, ac.symm, ?_⟩
  intro eq
  exact sum (by rw [← eq, add_comm _ g, add_cancel])

def first : Trio := (true, false, false)
def second : Trio := (false, true, false)
def third : Trio := (false, false, true)

theorem eval_first (x : Trio) : eval first x = x.1 := by simp [first, eval]
theorem eval_second (x : Trio) : eval second x = x.2.1 := by simp [second, eval]
theorem eval_third (x : Trio) : eval third x = x.2.2 := by simp [third, eval]

theorem standard : Independent first second third := by
  rw [independent_iff]
  decide

end Trio

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open scoped Classical

/-- Three ordered columns in an arbitrary index type. -/
structure Slots (I : Type) where
  a : I
  b : I
  c : I
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

namespace Slots

variable {I R : Type} (s : Slots I)

def read (x : I → Bool) : Trio := (x s.a, x s.b, x s.c)

def put (x : I → Bool) (y : Trio) (i : I) : Bool :=
  if i = s.a then y.1 else if i = s.b then y.2.1 else if i = s.c then y.2.2 else x i

theorem read_put (x : I → Bool) (y : Trio) : s.read (s.put x y) = y := by
  simp [read, put, s.ab.symm, s.ac.symm, s.bc.symm]

theorem put_read (x : I → Bool) : s.put x (s.read x) = x := by
  funext i
  simp only [read, put]
  split_ifs <;> simp_all

theorem put_put (x : I → Bool) (y z : Trio) : s.put (s.put x y) z = s.put x z := by
  funext i
  simp only [put]
  split_ifs <;> rfl

def gate (p : Equiv.Perm Trio) : Equiv.Perm (I → Bool) where
  toFun x := s.put x (p (s.read x))
  invFun x := s.put x (p.symm (s.read x))
  left_inv x := by simp only [read_put, p.symm_apply_apply, put_put, put_read]
  right_inv x := by simp only [read_put, p.apply_symm_apply, put_put, put_read]

theorem read_gate (p : Equiv.Perm Trio) (x : I → Bool) :
    s.read (s.gate p x) = p (s.read x) :=
  s.read_put _ _

theorem gate_off (p : Equiv.Perm Trio) (x : I → Bool) {i : I}
    (a : i ≠ s.a) (b : i ≠ s.b) (c : i ≠ s.c) : s.gate p x i = x i := by
  change s.put _ _ _ = _
  simp [put, a, b, c]

def onTape (p : Equiv.Perm Trio) : Equiv.Perm (R → I → Bool) :=
  Equiv.arrowCongr (Equiv.refl R) (s.gate p)

theorem onTape_row (p : Equiv.Perm Trio) (x : R → I → Bool) (r : R) :
    s.onTape p x r = s.gate p (x r) := rfl

def column (f : Trio) (x : R → I → Bool) (r : R) : Bool := Trio.eval f (s.read (x r))

theorem column_add (f g : Trio) (x : R → I → Bool) :
    s.column (Trio.add f g) x = fun r => (s.column f x r ^^ s.column g x r) :=
  funext fun _ => Trio.eval_add ..

theorem column_first (x : R → I → Bool) : s.column Trio.first x = fun r => x r s.a :=
  funext fun _ => Trio.eval_first _

theorem column_second (x : R → I → Bool) : s.column Trio.second x = fun r => x r s.b :=
  funext fun _ => Trio.eval_second _

theorem column_third (x : R → I → Bool) : s.column Trio.third x = fun r => x r s.c :=
  funext fun _ => Trio.eval_third _

variable {f g h : Trio}

def changeBasis (ok : Trio.Independent f g h) : Equiv.Perm (R → I → Bool) :=
  s.onTape (Trio.perm ok)

theorem changeBasis_read (ok : Trio.Independent f g h) (x : R → I → Bool) (r : R) :
    s.read (s.changeBasis ok x r) = (s.column f x r, s.column g x r, s.column h x r) :=
  s.read_gate (Trio.perm ok) (x r)

theorem changeBasis_a (ok : Trio.Independent f g h) (x : R → I → Bool) (r : R) :
    s.changeBasis ok x r s.a = s.column f x r :=
  congrArg Prod.fst (s.changeBasis_read ok x r)

theorem changeBasis_b (ok : Trio.Independent f g h) (x : R → I → Bool) (r : R) :
    s.changeBasis ok x r s.b = s.column g x r :=
  congrArg (fun t : Trio => t.2.1) (s.changeBasis_read ok x r)

theorem changeBasis_c (ok : Trio.Independent f g h) (x : R → I → Bool) (r : R) :
    s.changeBasis ok x r s.c = s.column h x r :=
  congrArg (fun t : Trio => t.2.2) (s.changeBasis_read ok x r)

theorem pair_perm (hf : f ≠ Trio.zero) (hg : g ≠ Trio.zero) (hne : f ≠ g) :
    ∃ p : Equiv.Perm (R → I → Bool), ∀ x r,
      p x r s.a = s.column f x r ∧ p x r s.b = s.column g x r := by
  obtain ⟨h, ok⟩ := Trio.complete hf hg hne
  exact ⟨s.changeBasis ok, fun x r => ⟨s.changeBasis_a ok x r, s.changeBasis_b ok x r⟩⟩

end Slots

namespace Trio

def xorLeft : Equiv.Perm Trio where
  toFun x := (x.1 ^^ x.2.1, x.2.1, x.2.2)
  invFun x := (x.1 ^^ x.2.1, x.2.1, x.2.2)
  left_inv x := by simp
  right_inv x := by simp

def xorRight : Equiv.Perm Trio where
  toFun x := (x.1, x.1 ^^ x.2.1, x.2.2)
  invFun x := (x.1, x.1 ^^ x.2.1, x.2.2)
  left_inv x := by simp
  right_inv x := by simp

end Trio

namespace Slots

variable {I R : Type} (s : Slots I)

theorem xorLeft_row (x : I → Bool) :
    s.read (s.gate Trio.xorLeft x) = (x s.a ^^ x s.b, x s.b, x s.c) :=
  s.read_gate Trio.xorLeft x

theorem xorRight_row (x : I → Bool) :
    s.read (s.gate Trio.xorRight x) = (x s.a, x s.a ^^ x s.b, x s.c) :=
  s.read_gate Trio.xorRight x

theorem xorLeft_changeBasis {f g h : Trio} (ok : Trio.Independent f g h)
    (x : R → I → Bool) (r : R) :
    s.read (s.onTape Trio.xorLeft (s.changeBasis ok x) r) =
      (s.column (Trio.add f g) x r, s.column g x r, s.column h x r) := by
  rw [onTape_row, xorLeft_row, changeBasis_a, changeBasis_b, changeBasis_c, column_add]

theorem xorRight_changeBasis {f g h : Trio} (ok : Trio.Independent f g h)
    (x : R → I → Bool) (r : R) :
    s.read (s.onTape Trio.xorRight (s.changeBasis ok x) r) =
      (s.column f x r, s.column (Trio.add f g) x r, s.column h x r) := by
  rw [onTape_row, xorRight_row, changeBasis_a, changeBasis_b, changeBasis_c, column_add]

end Slots

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open Conjectures.Bsd.ErXtrClean.XTR
open scoped Classical

namespace Trio

/-- A reversible operation on the first two bits, leaving the third alone. -/
def OnPair (p : Equiv.Perm Trio) : Prop :=
  (∀ x, (p x).2.2 = x.2.2) ∧
    ∀ x y, ((p x).1 = (p y).1 ∧ (p x).2.1 = (p y).2.1) ↔
      (x.1 = y.1 ∧ x.2.1 = y.2.1)

theorem xorLeft_pair : OnPair xorLeft := by
  constructor
  · exact fun _ => rfl
  · intro x y
    change ((x.1 ^^ x.2.1) = (y.1 ^^ y.2.1) ∧ x.2.1 = y.2.1) ↔ _
    by_cases h : x.2.1 = y.2.1
    · simp [h]
    · simp [h]

theorem xorRight_pair : OnPair xorRight := by
  constructor
  · exact fun _ => rfl
  · intro x y
    change (x.1 = y.1 ∧ (x.1 ^^ x.2.1) = (y.1 ^^ y.2.1)) ↔ _
    by_cases h : x.1 = y.1
    · simp [h]
    · simp [h]

end Trio

namespace Slots

variable {I : Type} (s : Slots I)

def pair : Finset I := {s.a, s.b}
def triple : Finset I := {s.a, s.b, s.c}

def menu : Finset (Local.Op I) := Finset.univ.image s.gate

theorem gate_mem (p : Equiv.Perm Trio) : s.gate p ∈ s.menu :=
  Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩

theorem gate_injective : Function.Injective s.gate := by
  intro p q h
  apply Equiv.ext
  intro x
  let y := s.put (fun _ => false) x
  have e := s.read_gate p y
  rw [h, read_gate] at e
  simpa only [y, read_put] using e.symm

theorem menu_card : s.menu.card = Fintype.card (Equiv.Perm Trio) := by
  rw [menu, Finset.card_image_of_injective _ s.gate_injective, Finset.card_univ]

theorem triple_agree (x y : I → Bool) :
    (∀ i ∈ s.triple, x i = y i) ↔ s.read x = s.read y := by
  simp [triple, read]

theorem pair_agree (x y : I → Bool) :
    (∀ i ∈ s.pair, x i = y i) ↔
      (s.read x).1 = (s.read y).1 ∧ (s.read x).2.1 = (s.read y).2.1 := by
  simp [pair, read]

theorem triple_gate (p : Equiv.Perm Trio) :
    Local.Pres s.triple (s.gate p) ∧ ∀ x i, i ∉ s.triple → s.gate p x i = x i := by
  constructor
  · intro x y
    rw [triple_agree, triple_agree, read_gate, read_gate, p.injective.eq_iff]
  · intro x i h
    simp only [triple, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact s.gate_off p x h.1 h.2.1 h.2.2

theorem pair_gate {p : Equiv.Perm Trio} (hp : Trio.OnPair p) :
    Local.Pres s.pair (s.gate p) ∧ ∀ x i, i ∉ s.pair → s.gate p x i = x i := by
  constructor
  · intro x y
    rw [pair_agree, pair_agree, read_gate, read_gate, hp.2]
  · intro x i h
    simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    by_cases hc : i = s.c
    · subst i
      exact (congrArg (fun t : Trio => t.2.2) (s.read_gate p x)).trans (hp.1 _)
    · exact s.gate_off p x h.1 h.2 hc

end Slots

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W2 W2.ScaleExt
open W3.XTR (Packet Tape Menu Pure Preserves hpermApply)
open Filter GermKit
open scoped Classical

namespace GateTransfer

variable {U R : Obj.{0}} {j : Stage} {A B : Sample → Type}
  {S : HFinset U} {ss : ∀ k, Finset (A k)}
  {p : HPerm (Packet U)} {ps : ∀ k, XTR.Local.Op (A k)}

/-- Agreement on a packet mask can be tested on its finite representatives. -/
theorem agree_iff (ha : U.token = g j A) (hs : payload S = pay j ss)
    {x y : Packet U} {xs ys : ∀ k, A k → Bool}
    (hx : payload x = pay j xs) (hy : payload y = pay j ys) :
    (∀ i : U, HFinset.mem i S → ieval x i = ieval y i) ↔
      ∀ᶠ k in base j, ∀ i ∈ ss k, xs k i = ys k i := by
  constructor
  · intro h
    apply P751.allAt ha
    intro i r v hv
    by_cases hi : HFinset.mem i S
    · have ex := evalPay (fixedTok Bool r.stage) (payAt hx r) hv
      have ey := evalPay (fixedTok Bool r.stage) (payAt hy r) hv
      have he := pay_eq.mp (ex.symm.trans ((congrArg payload (h i hi)).trans ey))
      exact he.mono fun k e _ => e
    · have hn := mt (XTR.memPay hv (payAt hs r)).mpr hi
      exact (Ultrafilter.eventually_not.mpr hn).mono fun _ hnot hm => (hnot hm).elim
  · intro h i hi
    obtain ⟨r, v, hv⟩ := exists_pay ((tok_payload i).trans ha)
    have mem := (XTR.memPay hv.symm (payAt hs r)).mp hi
    have ex := evalPay (fixedTok Bool r.stage) (payAt hx r) hv.symm
    have ey := evalPay (fixedTok Bool r.stage) (payAt hy r) hv.symm
    apply payload_inj
    refine ex.trans ((pay_eq.mpr ?_).trans ey.symm)
    exact ((P751.move r h).and mem).mono fun k hk => hk.1 _ hk.2

/-- A reversible gate on the mask, fixed off it, gives an internal pure gate. -/
theorem pure (ha : U.token = g j A) (hs : payload S = pay j ss) (hp : payload p = pay j ps)
    (ok : ∀ᶠ k in base j, XTR.Local.Pres (ss k) (ps k) ∧
      ∀ x i, i ∉ ss k → ps k x i = x i) : Pure p S := by
  have packet := arrTok ha (fixedTok Bool j)
  constructor
  · intro x y
    obtain ⟨r, xs, hx⟩ := exists_pay ((tok_payload x).trans packet)
    obtain ⟨t, ys, hy⟩ := exists_pay ((tok_payload y).trans (atStage packet r))
    have a := atStage (atStage ha r) t
    have s := payAt (payAt hs r) t
    have u := payAt (x:=x) hx.symm t
    have v := payAt (payAt hp r) t
    rw [agree_iff a s (XTR.permPay v u) (XTR.permPay v hy.symm), agree_iff a s u hy.symm]
    exact eventually_congr ((P751.move t (P751.move r ok)).mono fun k hk => hk.1 _ _)
  · right
    intro x i hi
    obtain ⟨r, xs, hx⟩ := exists_pay ((tok_payload x).trans packet)
    obtain ⟨t, v, hv⟩ := exists_pay ((tok_payload i).trans (atStage ha r))
    have hn := mt (XTR.memPay hv.symm (payAt (payAt hs r) t)).mpr hi
    have u := payAt (x:=x) hx.symm t
    have e := XTR.permPay (payAt (payAt hp r) t) u
    apply payload_inj
    refine (evalPay (fixedTok Bool t.stage) e hv.symm).trans ((pay_eq.mpr ?_).trans
      (evalPay (fixedTok Bool t.stage) u hv.symm).symm)
    exact ((P751.move t (P751.move r ok)).and (Ultrafilter.eventually_not.mpr hn)).mono
      fun k hk => hk.1.2 _ _ hk.2

/-- The same packet permutation acts independently on every tape row. -/
theorem align_apply_pay (ha : U.token = g j A) (hb : R.token = g j B)
    (hp : payload p = pay j ps) {x : Tape U R} {xs : ∀ k, B k → A k → Bool}
    (hx : payload x = pay j xs) :
    payload (hpermApply (XTR.align p) x) = pay j (fun k r => ps k (xs k r)) := by
  have packet := arrTok ha (fixedTok Bool j)
  let y := hpermApply (XTR.align p) x
  obtain ⟨r, ys, hy⟩ := exists_pay ((tok_payload y).trans (arrTok hb packet))
  refine hy.symm.trans ((pay_eq.mpr ?_).trans (pay_reidx r (fun k i => ps k (xs k i))))
  suffices h : ∀ᶠ k in base r.stage, ∀ i, ys k i = ps (r k) (xs (r k) i) from
    h.mono fun _ e => funext e
  apply P751.allAt (atStage hb r)
  intro i t v hv
  have token := atStage (atStage packet r) t
  have ey := evalPay token (payAt (x:=y) hy.symm t) hv
  have ex := evalPay token (payAt (payAt hx r) t) hv
  have ep := XTR.permPay (payAt (payAt hp r) t) ex
  exact pay_eq.mp (ey.symm.trans ((congrArg payload (XTR.Reef.align_row p x i)).trans ep))

theorem align_pay (ha : U.token = g j A) (hb : R.token = g j B)
    (hp : payload p = pay j ps) :
    payload (XTR.align (R:=R) p) =
      pay j (fun k => Equiv.arrowCongr (Equiv.refl (B k)) (ps k)) := by
  have tape := arrTok hb (arrTok ha (fixedTok Bool j))
  obtain ⟨r, fs, hf⟩ := exists_pay ((tok_payload (XTR.align (R:=R) p)).trans (permTok tape))
  refine hf.symm.trans ((pay_eq.mpr ?_).trans
    (pay_reidx r (fun k => Equiv.arrowCongr (Equiv.refl (B k)) (ps k))))
  suffices h : ∀ᶠ k in base r.stage, ∀ x, fs k x =
      Equiv.arrowCongr (Equiv.refl (B (r k))) (ps (r k)) x from
    h.mono fun _ e => Equiv.ext e
  apply P751.allAt (atStage tape r)
  intro x t v hv
  have e := XTR.permPay (payAt (x:=XTR.align (R:=R) p) hf.symm t) hv
  exact pay_eq.mp (e.symm.trans (align_apply_pay (atStage (atStage ha r) t)
    (atStage (atStage hb r) t) (payAt (payAt hp r) t) hv))

end GateTransfer

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W2 W2.ScaleExt
open W3.XTR (Packet Tape Menu Pure Preserves hpermApply)
open Filter GermKit
open scoped Classical

namespace TrioLift

variable {U R : Obj.{0}} {j : Stage} {A B : Sample → Type}
  (ha : U.token = g j A) (s : ∀ k, Slots (A k))

def menu : Menu U :=
  pack (finsetTok (XTR.packetTok ha)) (fun k => (s k).menu)

def gate (p : Equiv.Perm Trio) : HPerm (Packet U) :=
  pack (XTR.packetTok ha) (fun k => (s k).gate p)

def triple : HFinset U := pack (finsetTok ha) (fun k => (s k).triple)

def pair : HFinset U := pack (finsetTok ha) (fun k => (s k).pair)

theorem menu_pay : payload (menu ha s) = pay j (fun k => (s k).menu) := payPack _ _

theorem gate_pay (p : Equiv.Perm Trio) :
    payload (gate ha s p) = pay j (fun k => (s k).gate p) := payPack _ _

theorem triple_pay : payload (triple ha s) = pay j (fun k => (s k).triple) := payPack _ _

theorem pair_pay : payload (pair ha s) = pay j (fun k => (s k).pair) := payPack _ _

theorem menu_card : HFinset.card (menu ha s) = std (Fintype.card (Equiv.Perm Trio)) := by
  rw [XTR.cardPay (XTR.packetTok ha) (menu_pay ha s)]
  simp only [Slots.menu_card, germ_const]

theorem menu_cost : XTR.locTier.Mod (hnatToReal (HFinset.card (menu ha s))) := by
  rw [menu_card, hnatToReal, hyMap_std]
  exact mod_mem (std_mem _ _)

theorem menu_reindex (r : Reidx j) :
    menu ha s = menu (atStage ha r) (fun k => s (r k)) := by
  apply payload_inj
  exact (payAt (menu_pay ha s) r).trans (menu_pay _ _).symm

/-- Move the fixed menu to a common stage after the row type is supplied. -/
theorem with_rows (R : Obj.{0}) :
    ∃ (r : Reidx j) (B : Sample → Type), R.token = g r.stage B ∧
      menu ha s = menu (atStage ha r) (fun k => s (r k)) := by
  let r := Reidx.grow (Stage.le_joint_left j (support R.token))
  obtain ⟨B, hb⟩ := support_le (d:=R.token) (j:=r.stage) (Stage.le_joint_right ..)
  exact ⟨r, B, hb.symm, menu_reindex ha s r⟩

theorem gate_mem (p : Equiv.Perm Trio) : HFinset.mem (gate ha s p) (menu ha s) :=
  (XTR.memPay (gate_pay ha s p) (menu_pay ha s)).mpr
    (Eventually.of_forall fun k => (s k).gate_mem p)

theorem pure_triple (p : Equiv.Perm Trio) : Pure (gate ha s p) (triple ha s) :=
  GateTransfer.pure ha (triple_pay ha s) (gate_pay ha s p)
    (Eventually.of_forall fun k => (s k).triple_gate p)

theorem pure_pair {p : Equiv.Perm Trio} (hp : Trio.OnPair p) : Pure (gate ha s p) (pair ha s) :=
  GateTransfer.pure ha (pair_pay ha s) (gate_pay ha s p)
    (Eventually.of_forall fun k => (s k).pair_gate hp)

theorem pure_xorLeft : Pure (gate ha s Trio.xorLeft) (pair ha s) :=
  pure_pair ha s Trio.xorLeft_pair

theorem pure_xorRight : Pure (gate ha s Trio.xorRight) (pair ha s) :=
  pure_pair ha s Trio.xorRight_pair

theorem align_pay (hb : R.token = g j B) (p : Equiv.Perm Trio) :
    payload (XTR.align (R:=R) (gate ha s p)) =
      pay j (fun k => (s k).onTape (R:=B k) p) :=
  GateTransfer.align_pay ha hb (gate_pay ha s p)

theorem align_apply_pay (hb : R.token = g j B) (p : Equiv.Perm Trio)
    {x : Tape U R} {xs : ∀ k, B k → A k → Bool} (hx : payload x = pay j xs) :
    payload (hpermApply (XTR.align (gate ha s p)) x) =
      pay j (fun k => (s k).onTape p (xs k)) :=
  XTR.permPay (align_pay ha s hb p) hx

theorem basis_pay (hb : R.token = g j B) {f g h : Trio} (ok : Trio.Independent f g h) :
    payload (XTR.align (R:=R) (gate ha s (Trio.perm ok))) =
      pay j (fun k => (s k).changeBasis (R:=B k) ok) :=
  align_pay ha s hb (Trio.perm ok)

end TrioLift

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

namespace Trio

open scoped Classical

def pairs : Finset (Trio × Trio) :=
  (points ×ˢ points).filter fun t => t.1 ≠ t.2

def bases : Finset (Trio × Trio × Trio) :=
  Finset.univ.filter fun t => Independent t.1 t.2.1 t.2.2

theorem mem_pairs {f g : Trio} : (f, g) ∈ pairs ↔ f ≠ zero ∧ g ≠ zero ∧ f ≠ g := by
  simp [pairs, mem_points, and_assoc]

theorem mem_bases {f g h : Trio} : (f, g, h) ∈ bases ↔ Independent f g h := by
  simp [bases]

variable {M : Type*} [AddCommMonoid M]

theorem sum_pairs (F : Trio → Trio → M) :
    ∑ t ∈ pairs, F t.1 t.2 = ∑ f ∈ points, ∑ g ∈ points.erase f, F f g := by
  rw [pairs, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Finset.filter_ne', Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [show f ≠ g ↔ g ≠ f from ne_comm]

theorem sum_pairs_first (F : Trio → M) :
    ∑ t ∈ pairs, F t.1 = 6 • ∑ f ∈ points, F f := by
  rw [sum_pairs (fun f _ => F f), Finset.smul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem hf, points_card]

theorem sum_pairs_swap (F : Trio → Trio → M) :
    ∑ t ∈ pairs, F t.2 t.1 = ∑ t ∈ pairs, F t.1 t.2 := by
  apply Finset.sum_bij' (fun t _ => (t.2, t.1)) (fun t _ => (t.2, t.1))
  case hi | hj =>
    intro t ht
    obtain ⟨a, b, c⟩ := mem_pairs.mp ht
    exact mem_pairs.mpr ⟨b, a, c.symm⟩
  all_goals intros; rfl

theorem pair_shear {f g : Trio} (h : (f, g) ∈ pairs) : (f, add f g) ∈ pairs := by
  obtain ⟨a, b, c⟩ := mem_pairs.mp h
  exact mem_pairs.mpr ⟨a, mt add_eq_zero.mp c, (add_ne_left b).symm⟩

theorem sum_pairs_shear (F : Trio → Trio → M) :
    ∑ t ∈ pairs, F t.1 (add t.1 t.2) = ∑ t ∈ pairs, F t.1 t.2 := by
  apply Finset.sum_bij' (fun t _ => (t.1, add t.1 t.2)) (fun t _ => (t.1, add t.1 t.2))
  · exact fun _ h => pair_shear h
  · exact fun _ h => pair_shear h
  · intros; simp only [add_cancel]
  · intros; simp only [add_cancel]
  · intros; rfl

theorem sum_bases (F : Trio → Trio → Trio → M) :
    ∑ t ∈ bases, F t.1 t.2.1 t.2.2 =
      ∑ t ∈ pairs, ∑ h ∈ completions t.1 t.2, F t.1 t.2 h := by
  have fiber : ∀ t : Trio × Trio, t ∈ pairs →
      (bases.filter fun b => (b.1, b.2.1) = t) =
        (completions t.1 t.2).image (fun h => (t.1, t.2, h)) := by
    rintro ⟨f, g⟩ ht
    obtain ⟨a, b, c⟩ := mem_pairs.mp ht
    ext ⟨u, v, w⟩
    simp only [Finset.mem_filter, mem_bases, Prod.mk.injEq, Finset.mem_image]
    grind [Independent]
  rw [← Finset.sum_fiberwise_of_maps_to (s:=bases) (t:=pairs)
    (g:=fun t => (t.1, t.2.1)) (f:=fun t => F t.1 t.2.1 t.2.2) (by
      intro t ht
      obtain ⟨a,b,c,_⟩ := mem_bases.mp ht
      exact mem_pairs.mpr ⟨a,b,c⟩)]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [fiber t ht, Finset.sum_image (by intro a _ b _ h; exact congrArg (fun z => z.2.2) h)]

theorem sum_bases_pair (F : Trio → Trio → M) :
    ∑ t ∈ bases, F t.1 t.2.1 = 4 • ∑ t ∈ pairs, F t.1 t.2 := by
  rw [sum_bases (fun f g _ => F f g), Finset.smul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨a, b, c⟩ := mem_pairs.mp ht
  rw [Finset.sum_const, completions_card a b c]

theorem sum_bases_swap (F : Trio → Trio → Trio → M) :
    ∑ t ∈ bases, F t.2.1 t.1 t.2.2 = ∑ t ∈ bases, F t.1 t.2.1 t.2.2 := by
  apply Finset.sum_bij' (fun t _ => (t.2.1, t.1, t.2.2)) (fun t _ => (t.2.1, t.1, t.2.2))
  case hi | hj => exact fun _ h => mem_bases.mpr (mem_bases.mp h).swap
  all_goals intros; rfl

theorem sum_bases_rotate (F : Trio → Trio → Trio → M) :
    ∑ t ∈ bases, F t.2.1 t.2.2 t.1 = ∑ t ∈ bases, F t.1 t.2.1 t.2.2 := by
  apply Finset.sum_bij' (fun t _ => (t.2.1, t.2.2, t.1)) (fun t _ => (t.2.2, t.1, t.2.1))
  case hi => exact fun _ h => mem_bases.mpr (mem_bases.mp h).rotate
  case hj => exact fun _ h => mem_bases.mpr (mem_bases.mp h).rotate.rotate
  all_goals intros; rfl

theorem sum_bases_first (F : Trio → M) :
    ∑ t ∈ bases, F t.1 = 24 • ∑ f ∈ points, F f := by
  rw [sum_bases_pair (fun f _ => F f), sum_pairs_first, ← mul_smul]
  norm_num

theorem sum_bases_columns (F : Trio → M) :
    ∑ t ∈ bases, (F t.1 + F t.2.1 + F t.2.2) = 72 • ∑ f ∈ points, F f := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_bases_rotate (fun _ g _ => F g), sum_bases_rotate (fun f _ _ => F f),
    sum_bases_first, ← add_smul, ← add_smul]

theorem pairs_card : pairs.card = 42 := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, points_card, Nat.cast_id] using
    sum_pairs_first (fun _ => (1 : ℕ))

theorem bases_card : bases.card = 168 := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, pairs_card, Nat.cast_id] using
    sum_bases_pair (fun _ _ => (1 : ℕ))

end Trio

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W2 W2.ScaleExt
open W3.XTR (Packet Tape Menu Pure Preserves hpermApply)
open Filter GermKit
open scoped Classical

namespace Slots

def firstThree {n : ℕ} (hn : 3 ≤ n) : Slots (Fin n) where
  a := ⟨0, by omega⟩
  b := ⟨1, by omega⟩
  c := ⟨2, by omega⟩
  ab := by simp
  ac := by simp
  bc := by simp

theorem of_card {I : Type} (h : 3 ≤ Nat.card I) : Nonempty (Slots I) := by
  have fin : Finite I := Nat.finite_of_card_ne_zero (by omega)
  let e := (Finite.equivFin I).symm
  let t := firstThree h
  exact ⟨⟨e t.a, e t.b, e t.c, e.injective.ne t.ab, e.injective.ne t.ac,
    e.injective.ne t.bc⟩⟩

end Slots

namespace TrioLift

variable {U : Obj.{0}} {j : Stage} {A : Sample → Type}

private theorem ne_at {a b : U} {x y : ∀ k, A k} (hab : a ≠ b)
    (ha : payload a = pay j x) (hb : payload b = pay j y) :
    ∀ᶠ k in base j, x k ≠ y k :=
  Ultrafilter.eventually_not.mpr fun h => hab (payload_inj (ha.trans ((pay_eq.mpr h).trans hb.symm)))

/-- Realize any three distinct internal columns at one common stage. -/
theorem realize (t : Slots U) :
    ∃ (j : Stage) (A : Sample → Type) (s : ∀ k, Slots (A k)),
      U.token = g j A ∧ payload t.a = pay j (fun k => (s k).a) ∧
      payload t.b = pay j (fun k => (s k).b) ∧ payload t.c = pay j (fun k => (s k).c) := by
  obtain ⟨j, A, ha⟩ := obj_single_tok U
  obtain ⟨r, x, hx⟩ := exists_pay ((tok_payload t.a).trans ha)
  obtain ⟨v, y, hy⟩ := exists_pay ((tok_payload t.b).trans (atStage ha r))
  have hv := atStage (atStage ha r) v
  obtain ⟨w, z, hz⟩ := exists_pay ((tok_payload t.c).trans hv)
  have ax := payAt (payAt (x:=t.a) hx.symm v) w
  have by' := payAt (x:=t.b) hy.symm w
  have ab := ne_at t.ab ax by'
  have ac := ne_at t.ac ax hz.symm
  have bc := ne_at t.bc by' hz.symm
  obtain ⟨q, _, good⟩ := reindex_of_eventually (ab.and (ac.and bc))
  let s (k : Sample) : Slots (A (r (v (w (q k))))) :=
    ⟨x (v (w (q k))), y (w (q k)), z (q k), (good k).1, (good k).2.1, (good k).2.2⟩
  exact ⟨q.stage, _, s, atStage (atStage hv w) q, payAt ax q, payAt by' q,
    payAt (x:=t.c) hz.symm q⟩

end TrioLift

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}

namespace Seven
open Trio

variable (x : Trio → Profile n)

def total : Profile n := ∑ f ∈ points, x f
def power : ℝ := ∑ f ∈ points, normSq (x f)
def spread : ℝ := ∑ p ∈ pairs, distSq (x p.1) (x p.2)

/-- A common pair measurement for the three comparisons on each oriented line. -/
def errors (s : Trio → Trio → Profile n) : ℝ :=
  ∑ p ∈ pairs, (gap 0 (x p.1) (s p.1 p.2) (x p.2) +
    gap 0 (x p.1) (s p.1 p.2) (x (Trio.add p.1 p.2)) +
    gap 0 (x (Trio.add p.1 p.2)) (s p.1 p.2) (x p.2))

def Valid : Prop := ∀ i, admissible (x i) ∧ nested (x i)
end Seven

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}

abbrev BitRows (I R : Type) := R → I → Bool

def permute {I R : Type} (q : Equiv.Perm I) : Equiv.Perm (BitRows I R) :=
  Equiv.arrowCongr (Equiv.refl R) (Equiv.arrowCongr q (Equiv.refl Bool))

/-- The real level of a single board. The normalization M includes the
number of samples, so sums in the estimates need no averaging factor. -/
structure BoardLaw {I R V : Type} (s : Slots I) (d : V → V → ℝ) (z : V)
    (X : Finset I → BitRows I R → V) (N M : ℝ) : Prop where
  card : (Nat.card I : ℝ) = N
  large : 10^12 ≤ N
  pos : 0 < M
  read (i : I) (x y : BitRows I R) (h : ∀ r, x r i = y r i) : X {i} x = X {i} y
  signal : (∑' x, d (X {s.a} x) z) = M
  upper (A : Finset I) : (∑' x, d (X A x) z) ≤ M * N^2 / 10000
  rename (i : I) (q : Equiv.Perm I) :
    (∑' x, d (X {i} x) (X {q i} (permute q x))) ≤ M / N^20
  shear (p : Equiv.Perm Trio) (hp : Trio.OnPair p) :
    (∑' x, d (X s.pair x) (X s.pair (s.onTape p x))) ≤ M / N^20
  rect (A B : Finset I) (h : Disjoint A B) :
    (∑' x, (d z (X A x) + d (X A x) (X (A ∪ B) x) +
      d (X (A ∪ B) x) (X B x) + d (X B x) z - d z (X (A ∪ B) x) -
      d (X A x) (X B x))) ≤ M / N^20

def NormalBoard {n : ℕ} {I R : Type} (s : Slots I)
    (X : Finset I → BitRows I R → Profile n) (N M : ℝ) : Prop :=
  BoardLaw s distSq 0 X N M ∧ ∀ S x, admissible (X S x) ∧ nested (X S x)

end ReefObstruction
end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

abbrev FlatCut := ℝ → P751.Std.Flat

/-- The two ends of a subquotient and the common integration window. -/
structure Surface where
  lo : P751.Std.Flat
  hi : P751.Std.Flat
  e : ℝ
  b : ℝ

namespace Surface

variable (s : Surface)

def Good : Prop := s.lo.val ≤ s.hi.val ∧ 0 < s.e ∧ 0 < s.b

def Fits (x : FlatCut) : Prop :=
  (∀ t, s.lo.val ≤ (x t).val ∧ (x t).val ≤ s.hi.val) ∧
  Antitone (fun t => (x t).val) ∧ (∀ t, t ≤ -s.b → x t = s.hi) ∧
  (∀ t, s.b < t → x t = s.lo)

def zero : FlatCut := fun t => if t ≤ 0 then s.hi else s.lo

def dim : ℝ := P751.Std.dim s.hi - P751.Std.dim s.lo

def rank (a b : P751.Std.Flat) : ℝ :=
  (finrank ℚ (a.val ⊓ b.val : P751.L) : ℝ) - P751.Std.dim s.lo

def inner (a : P751.Std.Flat) (y : FlatCut) : ℝ :=
  Mesh.integralAt s.e s.b (fun u => s.rank a (y u) - s.rank a (s.zero u))

def pair (x y : FlatCut) : ℝ :=
  Mesh.integralAt s.e s.b (fun t => s.inner (x t) y - s.inner (s.zero t) y)

def d2 (x y : FlatCut) : ℝ := s.pair x x + s.pair y y - 2 * s.pair x y

end Surface

open Conjectures.Bsd

/-- A common ordinary-real table for a family of flags on one subquotient. -/
structure Reading {G : Scale} {W : (P751.carrier G).Obj} {I : Obj.{0}}
    (X : I → R12EngineLift.Flag W) where
  s : Hy Surface
  x : I → Hy FlatCut
  coded : P751.Coded (I := I) x
  lower : hyMap Surface.lo s = W.den.z
  upper : hyMap Surface.hi s = W.num.z
  step : hyMap Surface.e s = Mesh.mesh
  bounded : G.Mod (hyMap Surface.b s)
  good : hyPred Surface.Good s
  fits (i : I) : hyPred₂ Surface.Fits s (x i)
  cut (i : I) (t : Hy ℝ) : hyMap₂ (fun f a => f a) (x i) t = ((X i).cut t).zone.z

end ReefObstruction

end

noncomputable section
namespace ReefObstruction

open scoped Classical RealInnerProductSpace
open Module

variable {n : ℕ}

open Conjectures.Bsd.ErXtrClean

namespace Surface

/-- An order-preserving presentation of the interval of rational cuts. -/
structure CutChart (s : Surface) (n : ℕ) where
  space : P751.Std.Flat → Sub n
  mono {a b : P751.Std.Flat} : a.val ≤ b.val → space a ≤ space b
  upper : space s.hi = ⊤
  lower : space s.lo = ⊥
  meet (a b : P751.Std.Flat)
      (ha : s.lo.val ≤ a.val ∧ a.val ≤ s.hi.val)
      (hb : s.lo.val ≤ b.val ∧ b.val ≤ s.hi.val) :
      (finrank ℝ (space a ⊓ space b : Sub n) : ℝ) = s.rank a b

namespace CutChart

variable {s : Surface} (c : CutChart s n)

/-- Suppress a bottom cut, whose pairing with every cut vanishes. -/
def point (U : Sub n) : Profile n :=
  if U = ⊥ then 0 else Finsupp.single U 1

theorem point_pairing (U V : Sub n) :
    pairing (point U) (point V) = (finrank ℝ (U ⊓ V : Sub n) : ℝ) := by
  by_cases hu : U = ⊥
  · subst U
    rw [bot_inf_eq, finrank_bot]
    simp [point]
  by_cases hv : V = ⊥
  · subst V
    rw [inf_bot_eq, finrank_bot]
    simp [point]
  simp [point, hu, hv, pairing_single_right, mass_single]

theorem point_apply_nonneg (U V : Sub n) : 0 ≤ point U V := by
  simp only [point]
  split
  · exact le_rfl
  · rw [Finsupp.single_apply]
    split <;> norm_num

theorem point_apply_of_ne {U V : Sub n} (h : U ≠ V) : point U V = 0 := by
  unfold point
  split
  · rfl
  · rw [Finsupp.single_apply, ite_eq_right h]

def sample (x : FlatCut) : Profile n :=
  ∑ i ∈ Mesh.ticks s.e (-s.b) s.b,
    s.e • (point (c.space (x (i * s.e))) - point (c.space (s.zero (i * s.e))))

theorem sample_zero : c.sample s.zero = 0 := by
  simp [sample]

theorem zero_off_top {V : Sub n} (h : V ≠ ⊤) (t : ℝ) :
    point (c.space (s.zero t)) V = 0 := by
  unfold Surface.zero
  split
  · rw [c.upper]
    exact point_apply_of_ne h.symm
  · simp [c.lower, point]

theorem sample_apply (x : FlatCut) {V : Sub n} (h : V ≠ ⊤) :
    c.sample x V = ∑ i ∈ Mesh.ticks s.e (-s.b) s.b, s.e * point (c.space (x (i * s.e))) V := by
  change (Finsupp.applyAddHom V) (c.sample x) = _
  rw [sample, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (s.e • (point (c.space (x (i * s.e))) - point (c.space (s.zero (i * s.e))))) V = _
  rw [Finsupp.smul_apply, Finsupp.sub_apply, c.zero_off_top h, sub_zero, smul_eq_mul]

theorem sample_admissible (h : s.Good) (x : FlatCut) : admissible (c.sample x) := by
  intro V hv
  rw [c.sample_apply x hv]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg h.2.1.le (point_apply_nonneg _ _)

theorem sample_support {x : FlatCut} {U : Sub n} (hu : U ∈ (c.sample x).support)
    (h : U ≠ ⊤) : ∃ t, c.space (x t) = U := by
  by_contra! hn
  apply (Finsupp.mem_support_iff.mp hu)
  rw [c.sample_apply x h]
  exact Finset.sum_eq_zero fun _ _ => by rw [point_apply_of_ne (hn _), mul_zero]

theorem sample_nested {x : FlatCut} (hx : s.Fits x) : nested (c.sample x) := by
  intro U hu V hv
  by_cases hU : U = ⊤
  · exact Or.inr (by rw [hU]; exact le_top)
  by_cases hV : V = ⊤
  · exact Or.inl (by rw [hV]; exact le_top)
  obtain ⟨a, rfl⟩ := c.sample_support hu hU
  obtain ⟨b, rfl⟩ := c.sample_support hv hV
  rcases le_total a b with h | h
  · exact Or.inr (c.mono (hx.2.1 h))
  · exact Or.inl (c.mono (hx.2.1 h))

theorem pairing_grid_left (x : FlatCut) (y : Profile n) :
    pairing (c.sample x) y = Mesh.integralAt s.e s.b (fun t =>
      pairing (point (c.space (x t))) y - pairing (point (c.space (s.zero t))) y) := by
  let p : Profile n →ₗ[ℝ] ℝ :=
    ⟨⟨fun z => pairing z y, fun _ _ => pairing_add_left ..⟩, fun _ _ => pairing_smul_left ..⟩
  change p (c.sample x) = _
  simp only [sample, Mesh.integralAt, map_sum, map_smul, map_sub, smul_eq_mul]
  rfl

theorem zero_between (h : s.Good) (t : ℝ) :
    s.lo.val ≤ (s.zero t).val ∧ (s.zero t).val ≤ s.hi.val := by
  unfold Surface.zero
  split
  · exact ⟨h.1, le_rfl⟩
  · exact ⟨le_rfl, h.1⟩

theorem point_grid (h : s.Good) {a : P751.Std.Flat}
    (ha : s.lo.val ≤ a.val ∧ a.val ≤ s.hi.val) {y : FlatCut} (hy : s.Fits y) :
    pairing (point (c.space a)) (c.sample y) = s.inner a y := by
  rw [pairing_comm, c.pairing_grid_left, Surface.inner]
  unfold Mesh.integralAt
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [pairing_comm _ (point (c.space a)), pairing_comm _ (point (c.space a)),
      point_pairing, point_pairing, c.meet _ _ ha (hy.1 _), c.meet _ _ ha (zero_between h _)]

theorem sample_pairing (h : s.Good) {x y : FlatCut} (hx : s.Fits x) (hy : s.Fits y) :
    pairing (c.sample x) (c.sample y) = s.pair x y := by
  rw [c.pairing_grid_left, Surface.pair]
  unfold Mesh.integralAt
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [c.point_grid h (hx.1 _) hy, c.point_grid h (zero_between h _) hy]

end CutChart

end Surface

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open scoped Classical RealInnerProductSpace
open Module

variable {n : ℕ}

open Conjectures.Bsd.ErXtrClean

namespace Surface

namespace CutChart

variable {M : Type} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]

theorem real_rank (A : Submodule ℚ M) :
    finrank ℝ (A.baseChange ℝ) = finrank ℚ A := by
  have hi : Function.Injective (A.subtype.baseChange ℝ) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ A.subtype_injective
  rw [Submodule.baseChange, LinearMap.finrank_range_of_inj hi, Module.finrank_baseChange]

/-- Scalar extension respects sums, so the dimension formula gives
the rank of the intersection without choosing compatible bases. -/
theorem real_meet_rank (A B : Submodule ℚ M) :
    finrank ℝ (A.baseChange ℝ ⊓ B.baseChange ℝ : Submodule ℝ (TensorProduct ℚ ℝ M)) =
      finrank ℚ (A ⊓ B : Submodule ℚ M) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (A.baseChange ℝ) (B.baseChange ℝ)
  rw [← Submodule.baseChange_sup, real_rank, real_rank, real_rank] at h
  exact Nat.add_left_cancel (h.trans (Submodule.finrank_sup_add_finrank_inf_eq A B).symm)

omit [FiniteDimensional ℚ M] in
theorem quotient_meet {D A B : Submodule ℚ M} (ha : D ≤ A) (hb : D ≤ B) :
    A.map D.mkQ ⊓ B.map D.mkQ = (A ⊓ B).map D.mkQ := by
  have hA : LinearMap.ker D.mkQ ≤ A := by rw [Submodule.ker_mkQ]; exact ha
  have hB : LinearMap.ker D.mkQ ≤ B := by rw [Submodule.ker_mkQ]; exact hb
  rw [← Submodule.map_comap_eq_of_surjective D.mkQ_surjective (A.map D.mkQ ⊓ B.map D.mkQ),
    Submodule.comap_inf, Submodule.comap_map_eq_self hA, Submodule.comap_map_eq_self hB]

theorem quotient_rank {D A : Submodule ℚ M} (h : D ≤ A) :
    finrank ℚ (A.map D.mkQ) + finrank ℚ D = finrank ℚ A := by
  have eq := LinearMap.finrank_range_add_finrank_ker (D.mkQ.comp A.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    Submodule.ker_mkQ] at eq
  change finrank ℚ (A.map D.mkQ) + finrank ℚ (D.submoduleOf A) = _ at eq
  rw [(Submodule.submoduleOfEquivOfLe h).finrank_eq] at eq
  exact eq

open scoped QuotientGroup

/-- Real coordinates on a fixed rational quotient. -/
theorem coordinates (D : Submodule ℚ M) :
    ∃ (n : ℕ) (f : Submodule ℚ M → Sub n), Monotone f ∧ f ⊤ = ⊤ ∧ f D = ⊥ ∧
      ∀ A B, D ≤ A → D ≤ B →
        finrank ℝ (f A ⊓ f B : Sub n) + finrank ℚ D =
          finrank ℚ (A ⊓ B : Submodule ℚ M) := by
  let n := finrank ℚ (M ⧸ D)
  let e : TensorProduct ℚ ℝ (M ⧸ D) ≃ₗ[ℝ] Eu n :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_baseChange, finrank_euclideanSpace_fin])
  let f (A : Submodule ℚ M) := ((A.map D.mkQ).baseChange ℝ).map e.toLinearMap
  refine ⟨n, f, ?_, ?_, ?_, ?_⟩
  · intro A B h
    exact Submodule.map_mono (Submodule.baseChange_mono ℝ (Submodule.map_mono h))
  · unfold f
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr D.mkQ_surjective,
      Submodule.baseChange_top, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  · unfold f
    rw [Submodule.mkQ_map_self, Submodule.baseChange_bot, Submodule.map_bot]
  · intro A B ha hb
    unfold f
    rw [← Submodule.map_inf e.toLinearMap e.injective,
      ← (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq,
      real_meet_rank, quotient_meet ha hb]
    exact quotient_rank (le_inf ha hb)

theorem exists_chart {s : Surface} (h : s.Good) : ∃ n, Nonempty (CutChart s n) := by
  let inside (a : P751.Std.Flat) := a.val.submoduleOf s.hi.val
  have mono {a b : P751.Std.Flat} (hab : a.val ≤ b.val) : inside a ≤ inside b :=
    fun _ hx => hab hx
  obtain ⟨n, f, mf, top, bot, rank⟩ := coordinates (inside s.lo)
  refine ⟨n, ⟨⟨fun a => f (inside a), fun h => mf (mono h), ?_, bot, ?_⟩⟩⟩
  · change f (s.hi.val.submoduleOf s.hi.val) = ⊤
    rw [Submodule.submoduleOf_self, top]
  · intro a b ha hb
    have eq := rank (inside a) (inside b) (mono ha.1) (mono hb.1)
    have lo : finrank ℚ (inside s.lo) = finrank ℚ s.lo.val :=
      (Submodule.submoduleOfEquivOfLe h.1).finrank_eq
    have meet : finrank ℚ (inside a ⊓ inside b : Submodule ℚ s.hi.val) =
        finrank ℚ (a.val ⊓ b.val : P751.L) :=
      (Submodule.submoduleOfEquivOfLe (inf_le_left.trans ha.2 :
        a.val ⊓ b.val ≤ s.hi.val)).finrank_eq
    rw [lo, meet] at eq
    unfold Surface.rank P751.Std.dim
    apply eq_sub_of_add_eq
    exact_mod_cast eq

end CutChart

theorem realize {s : Surface} (h : s.Good) :
    ∃ (n : ℕ) (f : FlatCut → Profile n), f s.zero = 0 ∧
      (∀ x, s.Fits x → admissible (f x) ∧ nested (f x)) ∧
      ∀ x y, s.Fits x → s.Fits y → pairing (f x) (f y) = s.pair x y := by
  obtain ⟨n, ⟨c⟩⟩ := CutChart.exists_chart h
  exact ⟨n, c.sample, c.sample_zero,
    fun x hx => ⟨c.sample_admissible h x, c.sample_nested hx⟩,
    fun _ _ hx hy => c.sample_pairing h hx hy⟩

end Surface

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open scoped Classical RealInnerProductSpace
open Module

variable {n : ℕ}

open Conjectures.Bsd.ErXtrClean

namespace Surface

theorem d2_nonneg {s : Surface} {x y : FlatCut} (h : s.Good) (hx : s.Fits x)
    (hy : s.Fits y) : 0 ≤ s.d2 x y := by
  obtain ⟨n, f, _, flags, formula⟩ := realize h
  obtain ⟨ax, nx⟩ := flags x hx
  obtain ⟨ay, ny⟩ := flags y hy
  let g : Frame n := LinearEquiv.refl ℝ _
  have expand (A B : Operator n) : sq (A - B) = sq A + sq B - 2 * dot A B := by
    unfold sq dot tr
    rw [sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, LinearMap.trace_mul_comm ℝ B A]
    ring
  have hsq := operator_sq_nonneg ((op_symmetric g (f x)).sub (op_symmetric g (f y)))
  rw [expand, op_sq g nx, op_sq g ny] at hsq
  rw [d2, ← formula x x hx hx, ← formula y y hy hy, ← formula x y hx hy]
  exact hsq.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (op_ge g ax ay)
    (by norm_num : (0 : ℝ) ≤ 2)) _)

end Surface

end ReefObstruction
end
