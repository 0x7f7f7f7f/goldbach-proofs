import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-
This file includes our grouped-test construction from the accepted HS3 proof.
Grouped tests following Hanneke and Shaeiri, arXiv 2612.44200, Lemmas 4 to 6.
The display simulation below uses injections and counts on finite fibers.
Binary pattern tails are bounded by a product of integer weights.
We take n = d / 100 and bound patterns on 100 n grouped tests.
-/

noncomputable section
open scoped Classical
namespace HsVoteLists
open Finset

-- 1. The two-to-one comparison alphabet
section

variable {A : Type} [Fintype A] [AddCommGroup A]

abbrev Tape (A : Type) := (A → A) × (A → A)
def Meet (x : Tape A) : Prop := ∃ j, x.1 j = x.2 j
abbrev Seed (A : Type) := {x : Tape A // Meet x}

instance hasSeed : Nonempty (Seed A) := ⟨⟨(fun _ => 0,fun _ => 0),0,rfl⟩⟩

def peg (s : Seed A) : A := Classical.choose s.property

theorem sameAt (s : Seed A) : s.val.1 (peg s) = s.val.2 (peg s) :=
  Classical.choose_spec s.property

theorem total_unique {v w : A → A} {j : A}
    (h : (∑ i, v i) = ∑ i, w i) (e : ∀ i, i ≠ j → v i = w i) : v = w := by
  have a : (∑ i ∈ univ.erase j, v i) = ∑ i ∈ univ.erase j, w i :=
    sum_congr rfl (fun i hi => e i (mem_erase.mp hi).1)
  rw [← add_sum_erase _ v (mem_univ j), ← add_sum_erase _ w (mem_univ j), a] at h
  funext i
  by_cases hi : i = j
  · exact hi.symm ▸ add_right_cancel h
  · exact e i hi

def stamp (v : A → A) (j : A) : A → A :=
  fun i => if i = j then j - ∑ a ∈ univ.erase j, v a else v i

theorem stamp_sum (v : A → A) (j : A) : (∑ i, stamp v j i) = j := by
  have e : ∑ i ∈ univ.erase j, stamp v j i = ∑ i ∈ univ.erase j, v i :=
    sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
  rw [← add_sum_erase _ _ (mem_univ j),e]
  simp [stamp]

theorem stamp_key {v w : A → A} {i j : A}
    (e : stamp v i = stamp w j) : i = j := by
  rw [← stamp_sum v i, e, stamp_sum]

theorem stamp_get {v w : A → A} {i j : A}
    (e : stamp v i = stamp w j) {a : A} (h : a ≠ i) : v a = w a := by
  have := stamp_key e
  subst j
  simpa only [stamp,ite_eq_right h] using congrFun e a

def amend (x : Tape A) : Seed A :=
  let j := ∑ i, x.2 i
  ⟨(x.1,fun i => if i = j then x.1 i else x.2 i),j,(ite_eq_left rfl).symm⟩

theorem two_to_one : Fintype.card (Tape A) ≤ 2 * Fintype.card (Seed A) := by
  let f : Tape A → Bool × Seed A := fun x =>
    if h : Meet x then (true,⟨x,h⟩) else (false,amend x)
  have inj : Function.Injective f := by
    intro x y e
    dsimp only [f] at e
    split at e <;> split at e
    · exact congrArg Subtype.val (Prod.mk.inj e).2
    · cases (Prod.mk.inj e).1
    · cases (Prod.mk.inj e).1
    · next hx hy =>
      have eq := congrArg Subtype.val (Prod.mk.inj e).2
      have first : x.1 = y.1 := (congrArg Prod.fst eq : (amend x).val.1 = (amend y).val.1)
      have second := congrArg Prod.snd eq
      simp only [amend] at second
      have h : (∑ i, x.2 i) = ∑ i, y.2 i := by
        by_contra hn
        have q := congrFun second (∑ i, x.2 i)
        simp only [ite_eq_right hn,first] at q
        exact hy ⟨_,q⟩
      refine Prod.ext first (total_unique (j := ∑ i, x.2 i) h ?_)
      intro i hi
      simpa only [← h,ite_eq_right hi] using congrFun second i
  simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_le_of_injective f inj

end

-- 2. Names and the three comparisons
section

variable {A : Type} [Fintype A] [AddCommGroup A] [LinearOrder A]

abbrev Name (A : Type) := A × A × Tape A

def arc (w : Tape A) (j : A) : Name A :=
  (w.2 j - w.1 j,j,(fun i => if j ≤ i then w.1 i else 0),
    (fun i => if i ≤ j then w.2 i else 0))

def shift (x : A) (s : Seed A) : Tape A := (s.val.1,fun i => s.val.2 i + x)

def assign (x : A) (s : Seed A) := arc (shift x s) (peg s)

theorem color (x : A) (s : Seed A) : (assign x s).1 = x := by
  simp only [assign,arc,shift, sameAt s,add_sub_cancel_left]

theorem resolve {x : A} {s t : Seed A} (h : shift x s = shift x t) : s = t := by
  refine Subtype.ext (Prod.ext (show (shift x s).1 = (shift x t).1 from congrArg Prod.fst h) ?_)
  funext i
  exact add_right_cancel (show s.val.2 i + x = t.val.2 i + x from
    congrFun (congrArg Prod.snd h) i)

def view (d : Fin 3) (x : A) (s : Seed A) : Tape A :=
  let w := shift x s
  if d = 0 then (w.1,stamp w.2 (peg s))
  else if d = 1 then (stamp w.1 (peg s),w.2)
  else w

theorem view_inj (d : Fin 3) (x : A) : Function.Injective (view d x) := by
  intro s t he
  apply resolve (x := x)
  dsimp only [view] at he
  split_ifs at he with h0 h1
  · obtain ⟨a,b⟩ := Prod.mk.inj he
    have h := stamp_key b
    refine Prod.ext a ?_
    funext i
    by_cases hi : i = peg s
    · subst i
      change s.val.2 (peg s)+x=t.val.2 (peg s)+x
      change s.val.1 = t.val.1 at a
      rw [← sameAt s,a,h,sameAt t]
    · exact stamp_get b hi
  · obtain ⟨a,b⟩ := Prod.mk.inj he
    have h := stamp_key a
    refine Prod.ext ?_ b
    funext i
    by_cases hi : i = peg s
    · subst i
      have be : s.val.2 (peg s) = t.val.2 (peg s) := add_right_cancel
        (show s.val.2 (peg s)+x=t.val.2 (peg s)+x from congrFun b (peg s))
      change s.val.1 (peg s)=t.val.1 (peg s)
      rw [sameAt s,be,h,sameAt t]
    · exact stamp_get a hi
  · exact he

def fault (d : Fin 3) (x : A) (s : Seed A) (e : Name A) : Prop :=
  if d = 0 then e.2.1 < peg s ∧ arc (shift x s) e.2.1 = e
  else if d = 1 then peg s < e.2.1 ∧ arc (shift x s) e.2.1 = e
  else arc (shift x s) e.2.1 ≠ e

theorem mismatch (x : A) (s : Seed A) (e : Name A) (h : assign x s ≠ e) :
    ∃ d, fault d x s e := by
  by_cases he : arc (shift x s) e.2.1 = e
  · rcases lt_trichotomy e.2.1 (peg s) with hl|hl|hl
    · exact ⟨0,by simpa [fault] using And.intro hl he⟩
    · exact (h (by unfold assign; rw [← hl]; exact he)).elim
    · exact ⟨1,by simpa [fault] using And.intro hl he⟩
  · exact ⟨2,by simpa [fault] using he⟩

theorem no_fault (x : A) (s : Seed A) (d : Fin 3) :
    ¬ fault d x s (assign x s) := by
  unfold fault
  split_ifs <;> simp [assign,arc] <;> exact ⟨rfl,rfl⟩

theorem single_fault (x : A) (s : Seed A) (e : Name A) (i j : Fin 3)
    (hi : fault i x s e) (hj : fault j x s e) : i = j := by
  unfold fault at hi hj
  split_ifs at hi hj <;> grind

end

-- 3. Order intervals on paths
section

variable {A : Type} [Fintype A] [AddCommGroup A] [LinearOrder A]

theorem arc_eq {w u : Tape A} {r : A}
    (h₁ : ∀ i, r ≤ i → w.1 i = u.1 i)
    (h₂ : ∀ i, i ≤ r → w.2 i = u.2 i) : arc w r = arc u r := by
  have eu : (fun i => if r ≤ i then w.1 i else 0) = (fun i => if r ≤ i then u.1 i else 0) := by
    funext i
    split <;> [apply h₁; rfl]
    assumption
  have ev : (fun i => if i ≤ r then w.2 i else 0) = (fun i => if i ≤ r then u.2 i else 0) := by
    funext i
    split <;> [apply h₂; rfl]
    assumption
  unfold arc
  rw [eu,ev,h₁ _ le_rfl,h₂ _ le_rfl]

theorem arc_inter {w u : Tape A} {a b : A}
    (ha : arc w a = arc u a) (hb : arc w b = arc u b)
    {r : A} (l : a ≤ r) (h : r ≤ b) : arc w r = arc u r := by
  apply arc_eq
  · intro i hi
    have g := congrArg (fun x : Name A => x.2.2.1 i) ha
    simpa only [arc, if_pos (l.trans hi)] using g
  · intro i hi
    have g := congrArg (fun x : Name A => x.2.2.2 i) hb
    simpa only [arc, if_pos (hi.trans h)] using g

theorem fault_view {d : Fin 3} {x y : A} {s t : Seed A}
    (h : view d x s = view d y t) (e : Name A) :
    fault d x s e ↔ fault d y t e := by
  unfold fault
  dsimp only [view] at h
  split_ifs at h ⊢
  · obtain ⟨a,b⟩ := Prod.mk.inj h
    rw [← stamp_key b]
    apply and_congr_right
    intro hi
    rw [arc_eq (w:=shift x s) (u:=shift y t) (r:=e.2.1)
      (fun i _ => congrFun a i) (fun i l => stamp_get b (lt_of_le_of_lt l hi).ne)]
  · obtain ⟨a,b⟩ := Prod.mk.inj h
    rw [← stamp_key a]
    apply and_congr_right
    intro hi
    rw [arc_eq (w:=shift x s) (u:=shift y t) (r:=e.2.1)
      (fun i l => stamp_get a (lt_of_lt_of_le hi l).ne') (fun i _ => congrFun b i)]
  · rw [h]

end

-- 4. Boards and their observations
section

variable {Ω I H : Type} {K k N : ℕ}

structure Board (Ω I H : Type) where
  test : Ω → I → Set H
  goal : Ω → H

def live [Fintype I] (B : Board Ω I H) (o : Ω) : Finset I :=
  univ.filter fun i => ∃ h, h ∈ B.test o i

structure Good [Fintype I] (B : Board Ω I H) (k : ℕ) : Prop where
  size : 3 * Fintype.card I + 1 = 4^k
  zero : ∀ o h, (∀ i, h ∉ B.test o i) ↔ h = B.goal o
  single : ∀ o h i j, h ∈ B.test o i → h ∈ B.test o j → i = j
  full : Function.Surjective B.goal
  count : ∀ o, 2^k ≤ (live B o).card + 1

def Know (B : Board Ω I H) (J : Finset I) (E : Finset Ω) : Prop :=
  ∀ o ∈ E, ∀ p ∈ E, (∀ i ∈ J, B.test o i = B.test p i) → B.goal o = B.goal p

def Blind [Fintype Ω] (B : Board Ω I H) (k N : ℕ) : Prop :=
  ∀ J : Finset I, J.card < k → ∀ E : Finset Ω, Know B J E → N*E.card ≤ Fintype.card Ω

def hits (B : Board Ω I H) (o : Ω) (R : Finset I) (h : H) :=
  ∃ i ∈ R, h ∈ B.test o i

def Column (B : Board Ω I H) (K : ℕ) (f : H → Bool) : Prop :=
  ∃ (o : Ω) (R : Finset I) (b : Bool), R.card ≤ K ∧
    ∀ h, f h ≠ b ↔ hits B o R h

def patterns {J : Type} [Fintype H] (f : J → H → Bool) : Finset (J → Bool) :=
  univ.image fun h j => f j h

def Small [Fintype H] (B : Board Ω I H) (K m L : ℕ) : Prop :=
  ∀ f : Fin m → H → Bool, (∀ j, Column B K (f j)) → (patterns f).card ≤ L

abbrev Place (I : Type) := I ⊕ Option (I × Fin 3)

def owner : Place I → Option I
  | .inl i => some i
  | .inr none => none
  | .inr (some p) => some p.1

abbrev Addr (K : ℕ) (Ω I A : Type) :=
  Ω × (I → Seed A) × {J : Finset I // J.card ≤ K}
abbrev Word (K : ℕ) (Ω I A Q : Type) := Addr K Ω I A → Q
abbrev Draw (K : ℕ) (Ω I A Q : Type) := Ω × (I → Seed A) × Word K Ω I A Q

variable {A : Type} [Fintype A] [AddCommGroup A] [LinearOrder A]
variable {Q : Type}

def mark (B : Board Ω I H) (enc : Set H ≃ A) (o : Ω) (s : I → Seed A) (i : I) : Name A :=
  assign (enc (B.test o i)) (s i)

theorem back (B : Board Ω I H) (enc : Set H ≃ A) (o : Ω) (s : I → Seed A) (i : I) :
    enc.symm (mark B enc o s i).1 = B.test o i := by
  simp only [mark,color,Equiv.symm_apply_apply]

def seen (B : Board Ω I H) (enc : Set H ≃ A) (p : Addr K Ω I A) (e : I × Name A) : Prop :=
  e.1 ∈ p.2.2.val ∧ mark B enc p.1 p.2.1 e.1 = e.2

def agreeAway (B : Board Ω I H) (enc : Set H ≃ A) (a z : Word K Ω I A Q)
    (e : I × Name A) : Prop :=
  ∀ p, a p ≠ z p → seen B enc p e

def Fits (B : Board Ω I H) (enc : Set H ≃ A) (a z : Word K Ω I A Q)
    (h : H) (e : I × Name A) : Prop :=
  h ∈ enc.symm e.2.1 ∧ agreeAway B enc a z e

def miss (B : Board Ω I H) (enc : Set H ≃ A) (o : Ω) (s : I → Seed A)
    (e : I × Name A) : Place I → Prop
  | .inl i => e.1 = i ∧ mark B enc o s i = e.2
  | .inr none => False
  | .inr (some (i,d)) => e.1 = i ∧ fault d (enc (B.test o i)) (s i) e.2

def errorAt (B : Board Ω I H) (enc : Set H ≃ A) (o : Ω) (s : I → Seed A)
    (a z : Word K Ω I A Q) (h : H) : Place I → Prop
  | .inl i => Fits B enc a z h (i,mark B enc o s i)
  | .inr none => a ≠ z ∧ ¬ ∃ e, Fits B enc a z h e
  | .inr (some (i,d)) => a ≠ z ∧ ∃ e, Fits B enc a z h e ∧ miss B enc o s e (.inr (some (i,d)))

def advance (K : ℕ) (Q : Type) (B : Board Ω I H) (enc : Set H ≃ A) :
    Board (Draw K Ω I A Q) (Place I) (H × Word K Ω I A Q) where
  goal x := (B.goal x.1,x.2.2)
  test x i := {g | errorAt B enc x.1 x.2.1 x.2.2 g.2 g.1 i}

end

-- 5. The unique error rule
section

variable {Ω I H : Type} {K k N : ℕ}
variable {A : Type} [Fintype A] [AddCommGroup A] [LinearOrder A]
variable {Q : Type}
variable {B : Board Ω I H} {enc : Set H ≃ A} {o : Ω} {s : I → Seed A}
variable {a z : Word K Ω I A Q} {h : H} {e f : I × Name A}


theorem fits_equal (i : I) :
    Fits B enc a a h (i,mark B enc o s i) ↔ h ∈ B.test o i := by
  simp [Fits,agreeAway,back]

theorem seen_reject {p : Addr K Ω I A} (hp : seen B enc p e)
    (he : h ∈ enc.symm e.2.1) : h ∈ B.test p.1 e.1 := by
  rwa [← back B enc p.1 p.2.1 e.1, hp.2]

theorem seen_uniq [Fintype I] (g : Good B k) {p : Addr K Ω I A}
    (he : h ∈ enc.symm e.2.1) (ef : seen B enc p e)
    (hf : h ∈ enc.symm f.2.1) (ff : seen B enc p f) : e = f := by
  have ei := g.single p.1 h e.1 f.1 (seen_reject ef he) (seen_reject ff hf)
  exact Prod.ext ei (by rw [← ef.2,← ff.2,ei])

theorem fit_uniq [Fintype I] (g : Good B k) (ne : a ≠ z)
    (he : Fits B enc a z h e) (hf : Fits B enc a z h f) : e = f := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp ne
  exact seen_uniq g he.1 (he.2 p hp) hf.1 (hf.2 p hp)

theorem miss_exists (B : Board Ω I H) (enc : Set H ≃ A) (o : Ω) (s : I → Seed A)
    (e : I × Name A) : ∃ r, miss B enc o s e r := by
  by_cases he : mark B enc o s e.1 = e.2
  · exact ⟨.inl e.1,rfl,he⟩
  · obtain ⟨d,hd⟩ := mismatch _ _ _ (show assign (enc (B.test o e.1)) (s e.1) ≠ e.2 from he)
    exact ⟨.inr (some (e.1,d)),rfl,hd⟩

theorem miss_owner {r : Place I} (hr : miss B enc o s e r) : owner r = some e.1 := by
  rcases r with i|(_|⟨i,d⟩)
  · exact congrArg some hr.1.symm
  · exact False.elim hr
  · exact congrArg some hr.1.symm

theorem miss_uniq {r t : Place I} (hr : miss B enc o s e r) (ht : miss B enc o s e t) :
    r = t := by
  rcases e with ⟨b,c⟩
  rcases r with i|(_|⟨i,d⟩) <;> rcases t with j|(_|⟨j,d'⟩) <;>
    simp only [miss] at hr ht <;> try contradiction
  all_goals
    obtain ⟨rfl,hr⟩ := hr
    obtain ⟨rfl,ht⟩ := ht
  · rfl
  · subst c; exact (no_fault _ _ _ ht).elim
  · subst c; exact (no_fault _ _ _ hr).elim
  · rw [single_fault _ _ _ _ _ hr ht]

theorem same_error (r : Place I) :
    errorAt B enc o s a a h r ↔ ∃ i, r = .inl i ∧ h ∈ B.test o i := by
  rcases r with i|(_|⟨i,d⟩) <;> simp [errorAt,fits_equal]

theorem fit_error [Fintype I] (g : Good B k) (ne : a ≠ z) (he : Fits B enc a z h e)
    (r : Place I) : errorAt B enc o s a z h r ↔ miss B enc o s e r := by
  rcases r with i|(_|⟨i,d⟩)
  · constructor
    · intro hh
      have hu := fit_uniq g ne he
        (show Fits B enc a z h (i,mark B enc o s i) from hh)
      rw [hu]; exact ⟨rfl,rfl⟩
    · intro hh
      have hu : e = (i,mark B enc o s i) := Prod.ext hh.1 hh.2.symm
      rw [hu] at he; exact he
  · exact ⟨fun hh => False.elim (hh.2 ⟨e,he⟩),fun hh => False.elim hh⟩
  · constructor
    · rintro ⟨_,f,hf,hm⟩
      rwa [fit_uniq g ne he hf]
    · exact fun hh => ⟨ne,e,he,hh⟩

theorem none_error (ne : a ≠ z) (no : ¬ ∃ e, Fits B enc a z h e)
    (r : Place I) : errorAt B enc o s a z h r ↔ r = .inr none := by
  rcases r with i|(_|⟨i,d⟩)
  · exact iff_of_false (fun hh => no ⟨_,hh⟩) (by simp)
  · exact iff_of_true ⟨ne,no⟩ rfl
  · refine iff_of_false ?_ (by simp)
    rintro ⟨_,f,hf,_⟩
    exact no ⟨f,hf⟩

theorem diff_unique [Fintype I] (g : Good B k) (ne : a ≠ z) :
    ∃! r, errorAt B enc o s a z h r := by
  by_cases hc : ∃ e, Fits B enc a z h e
  · obtain ⟨e,he⟩ := hc
    obtain ⟨r,hr⟩ := miss_exists B enc o s e
    exact ⟨r,(fit_error g ne he r).2 hr,fun t ht => miss_uniq ((fit_error g ne he t).1 ht) hr⟩
  · exact ⟨.inr none,(none_error ne hc _).2 rfl,fun t ht => (none_error ne hc t).1 ht⟩

end

-- 6. Witness words
section

variable {Ω I H : Type} {K k N : ℕ}
variable {A : Type} [Fintype A] [AddCommGroup A] [LinearOrder A]
variable {Q : Type}
variable {B : Board Ω I H} {enc : Set H ≃ A} {o : Ω} {s : I → Seed A}
variable {a z : Word K Ω I A Q} {h : H} {e f : I × Name A}


theorem force_letter {p : Addr K Ω I A} {q : Q} (hp : q ≠ a p)
    (he : h ∈ enc.symm e.2.1) (hs : seen B enc p e) :
    a ≠ Function.update a p q ∧ Fits B enc a (Function.update a p q) h e := by
  refine ⟨fun eq => hp ?_,he,?_⟩
  · exact (Function.update_self p q a).symm.trans (congrFun eq.symm p)
  · intro t ht
    by_cases heq : t = p
    · exact heq.symm ▸ hs
    · exact (ht (Function.update_of_ne heq q a).symm).elim

def nilAddr (K : ℕ) (o : Ω) (s : I → Seed A) : Addr K Ω I A :=
  (o,s,⟨∅,by simp⟩)

theorem nil_default {p : Ω} {t : I → Seed A}
    (hd : a (nilAddr K p t) ≠ z (nilAddr K p t)) :
    errorAt B enc o s a z h (.inr none) := by
  refine ⟨fun eq => hd (congrFun eq _),?_⟩
  rintro ⟨e,he⟩
  exact notMem_empty e.1 (he.2 _ hd).1

theorem stray [Nontrivial A] (x : A) (v : Seed A) :
    ∃ t : Seed A, fault 2 x v (assign x t) := by
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image (univ : Finset A) id univ_nonempty
  obtain ⟨c,hc⟩ := exists_ne (v.val.1 b)
  let t : Seed A := ⟨(fun _ => c,fun _ => c),0,rfl⟩
  refine ⟨t,?_⟩
  change arc (shift x v) (peg t) ≠ arc (shift x t) (peg t)
  intro eq
  have hu := congrArg (fun u : Name A => u.2.2.1 b) eq
  have eb : peg t ≤ b := hb _ (mem_univ _)
  exact hc (by simpa only [arc,shift,if_pos eb,t] using hu.symm)

def oneAddr (hK : 1 ≤ K) (o : Ω) (s : I → Seed A) (i : I) : Addr K Ω I A :=
  (o,s,⟨{i},by simpa using hK⟩)

theorem force_miss [Nontrivial Q] (hK : 1 ≤ K)
    (i : I) (hi : h ∈ B.test o i) (t : I → Seed A) (a : Word K Ω I A Q)
    (enc : Set H ≃ A) :
    ∃ z, a ≠ z ∧ Fits B enc a z h (i,mark B enc o t i) := by
  let p := oneAddr hK o t i
  obtain ⟨q,hq⟩ := exists_ne (a p)
  refine ⟨_,force_letter hq ?_ ?_⟩
  · simp only [back]; exact hi
  · exact ⟨mem_singleton_self _,rfl⟩

end

-- 7. Size, surjectivity and many live tests
section

variable {Ω I H : Type} {K k N : ℕ}
variable {A : Type} [Fintype A] [AddCommGroup A] [LinearOrder A]
variable {Q : Type}
variable {B : Board Ω I H} {enc : Set H ≃ A} {o : Ω} {s : I → Seed A}
variable {a z : Word K Ω I A Q} {h : H} {e f : I × Name A}


variable [Fintype I] [Nontrivial Q] [Nontrivial A]

def twice {U : Finset I} : Option (Bool × ↥U) → Place I
  | none => .inr none
  | some (false,i) => .inl i.val
  | some (true,i) => .inr (some (i.val,2))

theorem twice_inj (U : Finset I) : Function.Injective (twice (U:=U)) := by
  rintro (_|⟨(_|_),i⟩) (_|⟨(_|_),j⟩) <;> simp [twice]

theorem live_grow (g : Good B k) (hK : 1 ≤ K) (enc : Set H ≃ A)
    (x : Draw K Ω I A Q) :
    2 * (live B x.1).card + 1 ≤ (live (advance K Q B enc) x).card := by
  obtain ⟨o,s,a⟩ := x
  let X := live (advance K Q B enc) (o,s,a)
  have sub : ∀ v : Option (Bool × ↥(live B o)), twice v ∈ X := by
    rintro (_|⟨b,i⟩)
    · obtain ⟨q,hq⟩ := exists_ne (a (nilAddr K o s))
      exact mem_filter.mpr ⟨mem_univ _,(B.goal o,fun _ => q),nil_default (o:=o) (s:=s) hq.symm⟩
    · obtain ⟨h,hh⟩ := (mem_filter.mp i.property).2
      cases b
      · exact mem_filter.mpr ⟨mem_univ _,(h,a),(fits_equal (B:=B) (enc:=enc) (a:=a) (o:=o) (s:=s) _).2 hh⟩
      · obtain ⟨v,hv⟩ := stray (enc (B.test o i.val)) (s i.val)
        obtain ⟨z,hz,hf⟩ := force_miss hK i.val hh (fun _ => v) a enc
        refine mem_filter.mpr ⟨mem_univ _,(h,z),?_⟩
        exact (fit_error (o:=o) (s:=s) g hz hf (.inr (some (i.val,2)))).2 ⟨rfl,hv⟩
  have le := Fintype.card_le_of_injective (fun v => (⟨twice v,sub v⟩ : ↥X))
    (fun _ _ e => twice_inj _ (congrArg Subtype.val e))
  simpa only [Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] using le

theorem advance_good (g : Good B k) (hK : 1 ≤ K) (enc : Set H ≃ A) :
    Good (advance K Q B enc) (k+1) := by
  constructor
  · simp only [Place,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,
      Fintype.card_fin,pow_succ,← g.size]
    ring
  · rintro ⟨o,s,a⟩ ⟨h,z⟩
    change (∀ r, ¬ errorAt B enc o s a z h r) ↔ (h,z) = (B.goal o,a)
    by_cases ne : a = z
    · subst z
      simp only [same_error,Prod.mk.injEq,and_true,not_exists,not_and]
      exact ⟨fun hh => (g.zero o h).1 fun i => hh (.inl i) i rfl,
        fun hh _ i _ => (g.zero o h).2 hh i⟩
    · obtain ⟨r,hr,_⟩ := diff_unique (o:=o) (s:=s) (enc:=enc) (h:=h) g ne
      exact iff_of_false (fun hh => hh r hr) (fun eq => ne (Prod.mk.inj eq).2.symm)
  · rintro ⟨o,s,a⟩ ⟨h,z⟩ i j hi hj
    change errorAt B enc o s a z h i at hi
    change errorAt B enc o s a z h j at hj
    by_cases ne : a = z
    · subst z
      obtain ⟨i',rfl,ti⟩ := (same_error i).1 hi
      obtain ⟨j',rfl,tj⟩ := (same_error j).1 hj
      rw [g.single o h i' j' ti tj]
    · obtain ⟨r,_,hu⟩ := diff_unique (o:=o) (s:=s) (enc:=enc) (h:=h) g ne
      exact (hu i hi).trans (hu j hj).symm
  · rintro ⟨h,z⟩
    obtain ⟨o,rfl⟩ := g.full h
    exact ⟨(o,fun _ => Classical.arbitrary (Seed A),z),rfl⟩
  · intro x
    have ha := g.count x.1
    have hb := live_grow g hK enc x
    rw [pow_succ]
    omega

end

-- 8. Finite counting over the fibers of a display
section

theorem count_by_fiber {Ω W Z I H : Type} [Fintype Ω] [Fintype W] [Fintype Z]
    {B : Board Ω I H} {k N : ℕ} (hard : Blind B k (2*N))
    {J : Finset I} (hj : J.card < k) (E : Finset (Ω × W)) (c : Ω → W → Z)
    (inj : ∀ o, Function.Injective (c o)) (cost : Fintype.card Z ≤ 2 * Fintype.card W)
    (tr : ∀ x ∈ E, ∀ y ∈ E, c x.1 x.2 = c y.1 y.2 →
       (∀ i ∈ J, B.test x.1 i = B.test y.1 i) → B.goal x.1 = B.goal y.1) :
    N * E.card ≤ Fintype.card (Ω × W) := by
  let f := fun x : Ω × W => c x.1 x.2
  let T := fun z => E.filter (fun x => f x = z)
  have le (z : Z) : 2*N*(T z).card ≤ Fintype.card Ω := by
    have i : Set.InjOn Prod.fst (T z : Set (Ω × W)) := by
      rintro ⟨o,u⟩ hu ⟨p,v⟩ hv h
      change o = p at h
      subst p
      exact Prod.ext rfl (inj o (((mem_filter.mp hu).2).trans (mem_filter.mp hv).2.symm))
    rw [← card_image_of_injOn i]
    apply hard J hj
    intro o ho p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ho
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    obtain ⟨xe,xz⟩ := mem_filter.mp hx
    obtain ⟨ye,yz⟩ := mem_filter.mp hy
    exact tr x xe y ye (xz.trans yz.symm)
  have sum : E.card = ∑ z, (T z).card :=
    card_eq_sum_card_fiberwise (f:=f) (fun _ _ => mem_univ _)
  have bound : 2*N*E.card ≤ 2*Fintype.card (Ω × W) := by
    rw [sum,Finset.mul_sum]
    calc
      _ ≤ ∑ _z : Z, Fintype.card Ω := sum_le_sum (fun z _ => le z)
      _ = Fintype.card Z * Fintype.card Ω := by simp
      _ ≤ (2 * Fintype.card W) * Fintype.card Ω := Nat.mul_le_mul_right _ cost
      _ = 2 * Fintype.card (Ω × W) := by rw [Fintype.card_prod]; ring
  rw [mul_assoc] at bound
  omega

theorem omit_one {I A : Type} [Fintype I] [Fintype A] [AddCommGroup A] (i : I) :
    Fintype.card (Tape A × ({j // j ≠ i} → Seed A)) ≤ 2 * Fintype.card (I → Seed A) := by
  rw [Fintype.card_congr (Equiv.funSplitAt i (Seed A)),Fintype.card_prod,Fintype.card_prod (α:=Seed A),
    ← mul_assoc]
  exact Nat.mul_le_mul_right _ two_to_one

def oldSlots {I : Type} [Fintype I] (R : Finset (Place I)) : Finset I :=
  univ.filter fun i => some i ∈ R.image owner

theorem oldSize {I : Type} [Fintype I] (R : Finset (Place I)) :
    (oldSlots R).card ≤ R.card := by
  have h : (oldSlots R).card ≤ (R.image owner).card :=
    card_le_card_of_injOn some (fun _ h => (mem_filter.mp h).2) (fun _ _ _ _ h => Option.some.inj h)
  exact h.trans card_image_le

theorem oldMem {I : Type} [Fintype I] {R : Finset (Place I)} {r : Place I} {i : I}
    (hr : r ∈ R) (hi : owner r = some i) : i ∈ oldSlots R :=
  mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨r,hr,hi⟩⟩

end

-- 9. Hiding a coordinate left off all observations
section

variable {Ω I H : Type} {K k N : ℕ}
variable {A : Type} [Fintype A] [AddCommGroup A] [LinearOrder A]
variable {Q : Type}
variable {B : Board Ω I H} {enc : Set H ≃ A} {o : Ω} {s : I → Seed A}
variable {a z : Word K Ω I A Q} {h : H} {e f : I × Name A}


variable [Fintype Ω] [Fintype I] [Fintype Q]

theorem pair_same {p : Ω} {t : I → Seed A} {r : Place I}
    (he : ∀ i, owner r = some i → B.test o i = B.test p i ∧ s i = t i) :
    (advance K Q B enc).test (o,s,a) r = (advance K Q B enc).test (p,t,a) r := by
  ext g
  change errorAt B enc o s a g.2 g.1 r ↔ errorAt B enc p t a g.2 g.1 r
  rcases r with i|(_|⟨i,d⟩)
  · obtain ⟨hx,hy⟩ := he i rfl
    simp only [errorAt,mark,hx,hy]
  · rfl
  · obtain ⟨hx,hy⟩ := he i rfl
    simp only [errorAt,miss,hx,hy]

theorem pair_view {p : Ω} {t : I → Seed A} {i : I} {d : Fin 3}
    (he : view d (enc (B.test o i)) (s i) = view d (enc (B.test p i)) (t i)) :
    (advance K Q B enc).test (o,s,a) (.inr (some (i,d))) =
      (advance K Q B enc).test (p,t,a) (.inr (some (i,d))) := by
  ext g
  simp only [advance,Set.mem_setOf_eq,errorAt,miss,fault_view he]

theorem punc_eq (p : Addr K Ω I A) {a z : Word K Ω I A Q} {q l : Q}
    (hu : Function.update a p q = Function.update z p l)
    (he : seen B enc p e) (w : Word K Ω I A Q) :
    agreeAway B enc a w e ↔ agreeAway B enc z w e := by
  have eq (t : Addr K Ω I A) (ne : t ≠ p) : a t = z t := by
    simpa only [Function.update_of_ne ne] using congrFun hu t
  apply forall_congr'
  intro t
  by_cases ht : t = p
  · subst t; exact iff_of_true (fun _ => he) (fun _ => he)
  · rw [eq t ht]

theorem hidden_old {R : Finset (Place I)} (all : ∀ r ∈ R, ∃ i, r = .inl i)
    (hr : R.card ≤ K) (hN : N ≤ Fintype.card Q)
    {E : Finset (Draw K Ω I A Q)} (he : Know (advance K Q B enc) R E) :
    N * E.card ≤ Fintype.card (Draw K Ω I A Q) := by
  let J : {J : Finset I // J.card ≤ K} := ⟨oldSlots R,(oldSize R).trans hr⟩
  let f : Q × ↥E → Draw K Ω I A Q :=
    fun ⟨q,⟨⟨o,s,a⟩,_⟩⟩ => (o,s,Function.update a (o,s,J) q)
  have hin : Function.Injective f := by
    rintro ⟨q,⟨⟨o,s,a⟩,hx⟩⟩ ⟨l,⟨⟨p,t,z⟩,hy⟩⟩ eq
    simp only [f,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,hu⟩ := eq
    have ql : q = l := by simpa only [Function.update_self] using congrFun hu (o,s,J)
    have az : a = z := by
      have goal := he (o,s,a) hx (o,s,z) hy (by
        intro r hr'
        obtain ⟨i,rfl⟩ := all r hr'
        have hs : seen B enc (K:=K) (o,s,J) (i,mark B enc o s i) :=
          ⟨oldMem hr' rfl,rfl⟩
        ext g
        exact and_congr_right fun _ => punc_eq _ hu hs g.2)
      exact (Prod.mk.inj goal).2
    subst l; subst z; rfl
  have bound := Fintype.card_le_of_injective f hin
  rw [Fintype.card_prod,Fintype.card_coe] at bound
  exact (Nat.mul_le_mul_right _ hN).trans bound

end

-- 10. The two cases of the guessing bound
section

variable {Ω I H : Type} {K k N : ℕ}
variable {A : Type} [Fintype A] [AddCommGroup A] [LinearOrder A]
variable {Q : Type}
variable {B : Board Ω I H} {enc : Set H ≃ A} {o : Ω} {s : I → Seed A}
variable {a z : Word K Ω I A Q} {h : H} {e f : I × Name A}


variable [Fintype Ω] [Fintype I] [Fintype Q]

theorem recard {U V : Type} {f f' : Fintype U} {g g' : Fintype V}
    (h : @Fintype.card U f ≤ 2 * @Fintype.card V g) :
    @Fintype.card U f' ≤ 2 * @Fintype.card V g' := by
  rw [Subsingleton.elim f' f,Subsingleton.elim g' g]
  exact h

set_option maxHeartbeats 450000 in
theorem encode_extra (B : Board Ω I H) (enc : Set H ≃ A) (K : ℕ) (Q : Type) [Fintype Q]
    (v : Option (I × Fin 3)) (J : Finset I) :
    ∃ (Z : Type) (_ : Fintype Z) (c : Ω → (I → Seed A) → Z),
    (∀ o, Function.Injective (c o)) ∧ Fintype.card Z ≤ 2 * Fintype.card (I → Seed A) ∧
    ∀ o s p t, c o s = c p t →
      (∀ i ∈ J, B.test o i = B.test p i) →
      (∀ i ∈ J, s i = t i) ∧
      ∀ w, (advance K Q B enc).test (o,s,w) (.inr v) =
           (advance K Q B enc).test (p,t,w) (.inr v) := by
  rcases v with _|⟨i,d⟩
  · refine ⟨I → Seed A,inferInstance,fun _ s => s,fun _ => Function.injective_id,by omega,?_⟩
    rintro o s p t rfl _
    exact ⟨fun _ _ => rfl,fun _ => pair_same (by intro _ h; cases h)⟩
  · let c : Ω → (I → Seed A) → Tape A × ({j // j ≠ i} → Seed A) :=
      fun o s => (view d (enc (B.test o i)) (s i),fun j => s j)
    refine ⟨Tape A × ({j // j ≠ i} → Seed A),inferInstance,c,?_,recard (omit_one (A:=A) i),?_⟩
    · intro o s t h
      obtain ⟨hx,hy⟩ := Prod.mk.inj h
      funext j
      by_cases hji : j = i
      · subst j; exact view_inj _ _ hx
      · exact congrFun hy ⟨j,hji⟩
    · intro o s p t h ht
      obtain ⟨hx,hy⟩ := Prod.mk.inj h
      refine ⟨?_,fun w => pair_view hx⟩
      intro j hj
      by_cases hji : j = i
      · subst j; rw [ht i hj] at hx; exact view_inj _ _ hx
      · exact congrFun hy ⟨j,hji⟩

theorem advance_blind (hard : Blind B k (2*N)) (hk : k ≤ K)
    (hN : N ≤ Fintype.card Q) (enc : Set H ≃ A) :
    Blind (advance K Q B enc) (k+1) N := by
  intro R hr E he
  by_cases hv : ∃ v, Sum.inr v ∈ R
  · obtain ⟨v,hv⟩ := hv
    let J := oldSlots (R.erase (.inr v))
    have hj : J.card < k := by
      have l := oldSize (R.erase (.inr v))
      have lt := card_erase_lt_of_mem hv
      unfold J
      omega
    obtain ⟨Z,fz,c,inj,cost,hc⟩ := encode_extra B enc K Q v J
    let f := fun (o : Ω) (x : (I → Seed A) × Word K Ω I A Q) => (c o x.1,x.2)
    refine count_by_fiber hard hj E f ?_ ?_ ?_
    · intro o a b h
      exact Prod.ext (inj o (Prod.mk.inj h).1) (Prod.mk.inj h).2
    · rw [Fintype.card_prod,Fintype.card_prod (α:=I → Seed A),← mul_assoc]
      exact Nat.mul_le_mul_right _ cost
    · rintro ⟨o,s,a⟩ hx ⟨p,t,z⟩ hy eq ht
      change (c o s,a) = (c p t,z) at eq
      obtain ⟨same,rfl⟩ := Prod.mk.inj eq
      obtain ⟨hs,hv'⟩ := hc o s p t same ht
      have goal := he (o,s,a) hx (p,t,a) hy (by
        intro r hr'
        by_cases eq : r = .inr v
        · subst r; exact hv' _
        apply pair_same
        intro i hi
        have hi' : i ∈ J := oldMem (mem_erase.mpr ⟨eq,hr'⟩) hi
        exact ⟨ht i hi',hs i hi'⟩)
      exact (Prod.mk.inj goal).1
  · refine hidden_old ?_ (by omega) hN he
    rintro (i|v) h
    · exact ⟨i,rfl⟩
    · exact (hv ⟨v,h⟩).elim

end

-- 11. Restricting a group to a fixed word
section

variable {Ω I H : Type} {K k N : ℕ}
variable {A : Type} [Fintype A] [AddCommGroup A] [LinearOrder A]
variable {Q : Type}
variable {B : Board Ω I H} {enc : Set H ≃ A} {o : Ω} {s : I → Seed A}
variable {a z : Word K Ω I A Q} {h : H} {e f : I × Name A}
variable {r : Finset (Place I)} {b : Bool} {F : H × Word K Ω I A Q → Bool}


def markBit (B : Board Ω I H) (enc : Set H ≃ A) (o : Ω) (s : I → Seed A)
    (r : Finset (Place I)) (b : Bool) (e : I × Name A) : Bool :=
  if ∃ t ∈ r, miss B enc o s e t then !b else b

def defaultBit (r : Finset (Place I)) (b : Bool) : Bool :=
  if .inr none ∈ r then !b else b

def given (B : Board Ω I H) (enc : Set H ≃ A) (o : Ω) (s : I → Seed A)
    (a : Word K Ω I A Q) (r : Finset (Place I)) (b : Bool) (F : H × Word K Ω I A Q → Bool) :=
  ∀ h z, F (h,z) ≠ b ↔ ∃ t ∈ r, errorAt B enc o s a z h t

theorem bit_eq {P : Prop} [Decidable P] {u b : Bool} (h : u ≠ b ↔ P) :
    u = if P then !b else b := by
  split <;> cases u <;> cases b <;> simp_all

theorem mark_label [Fintype I] (g : Good B k) (hf : given B enc o s a r b F)
    (ne : a ≠ z) (he : Fits B enc a z h e) : F (h,z) = markBit B enc o s r b e := by
  apply bit_eq
  rw [hf h z]
  simp only [fit_error (o:=o) (s:=s) g ne he]

theorem default_label (hf : given B enc o s a r b F)
    (ne : a ≠ z) (no : ¬ ∃ e, Fits B enc a z h e) : F (h,z) = defaultBit r b := by
  apply bit_eq
  rw [hf h z]
  simp [none_error (o:=o) (s:=s) ne no]

theorem fixed_col [Fintype I] (g : Good B k) (hf : given B enc o s a r b F)
    (hr : r.card ≤ K) (z : Word K Ω I A Q) :
    Column B K (fun h => F (h,z)) := by
  by_cases ne : a = z
  · subst z
    let T := univ.filter (fun i => Sum.inl i ∈ r)
    have le : T.card ≤ r.card :=
      card_le_card_of_injOn Sum.inl (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ _ e => Sum.inl.inj e)
    refine ⟨o,T,b,le.trans hr,?_⟩
    intro h
    rw [hf]
    constructor
    · rintro ⟨v,hv,he⟩
      obtain ⟨i,rfl,hi⟩ := (same_error _).mp he
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hv⟩,hi⟩
    · rintro ⟨i,hi,hh⟩
      exact ⟨_,(mem_filter.mp hi).2,(same_error _).mpr ⟨i,rfl,hh⟩⟩
  obtain ⟨p,hp⟩ := Function.ne_iff.mp ne
  let E := fun i => (i,mark B enc p.1 p.2.1 i)
  let T := p.2.2.val.filter (fun i => agreeAway B enc a z (E i) ∧
    markBit B enc o s r b (E i) ≠ defaultBit r b)
  refine ⟨p.1,T,defaultBit r b,(card_filter_le _ _).trans p.2.2.property,?_⟩
  intro h
  change F (h,z) ≠ defaultBit r b ↔ _
  constructor
  · intro hh
    by_cases hc : ∃ e, Fits B enc a z h e
    · obtain ⟨e,he⟩ := hc
      have hseen := he.2 p hp
      have ee : E e.1 = e := Prod.ext rfl hseen.2
      rw [mark_label g hf ne he] at hh
      refine ⟨e.1,mem_filter.mpr ⟨hseen.1,?_⟩,seen_reject hseen he.1⟩
      rw [ee]
      exact ⟨he.2,hh⟩
    · exact (hh (default_label hf ne hc)).elim
  · rintro ⟨i,hi,hh⟩
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hi
    have he : Fits B enc a z h (E i) := ⟨by simp only [E,back]; exact hh,ha⟩
    rw [mark_label g hf ne he]
    exact hb

end

-- 12. Bounds on the number of values of a map
section

variable {X Y Z U : Type} {m n : ℕ}

def Few (n : ℕ) (g : X → Y) : Prop :=
  ∃ s : Finset Y, s.card ≤ n ∧ ∀ x, g x ∈ s

theorem few_mono {g : X → Y} (h : Few m g) (l : m ≤ n) : Few n g := by
  obtain ⟨s,hs,hh⟩ := h
  exact ⟨s,hs.trans l,hh⟩

theorem few_cod [Fintype Y] (g : X → Y) : Few (Fintype.card Y) g :=
  ⟨univ,by simp,fun x => mem_univ _⟩

theorem few_domain [Fintype X] (g : X → Y) : Few (Fintype.card X) g :=
  ⟨univ.image g,card_image_le.trans (by simp),fun x => mem_image_of_mem _ (mem_univ _)⟩

theorem few_image [Fintype X] {g : X → Y} (hf : Few m g) :
    (univ.image g).card ≤ m := by
  obtain ⟨s,hs,hh⟩ := hf
  exact (card_le_card (image_subset_iff.mpr (fun x _ => hh x))).trans hs

theorem few_pair {g : X → Y} {f : X → Z} (h : Few m g) (l : Few n f) :
    Few (m*n) (fun x => (g x,f x)) := by
  obtain ⟨s,hs,hh⟩ := h
  obtain ⟨t,ht,hl⟩ := l
  exact ⟨s ×ˢ t,by rw [card_product]; exact Nat.mul_le_mul hs ht,
    fun x => mem_product.mpr ⟨hh x,hl x⟩⟩

theorem few_through {g : X → Y} (h : Few m g) (f : X → Z)
    (cover : ∀ x y, g x = g y → f x = f y) : Few m f := by
  obtain ⟨s,hs,hh⟩ := h
  let t := s.filter fun a => ∃ x, g x = a
  have hf : ∀ i : ↥t, ∃ x, g x = i.val := fun i => (mem_filter.mp i.property).2
  choose r hr using hf
  refine ⟨univ.image (fun i => f (r i)),card_image_le.trans ?_,?_⟩
  · rw [card_univ,Fintype.card_coe]
    exact (card_filter_le _ _).trans hs
  · intro x
    let i : ↥t := ⟨_,mem_filter.mpr ⟨hh x,x,rfl⟩⟩
    exact mem_image.mpr ⟨i,mem_univ _,cover _ x (hr i)⟩

theorem few_menu (s : Finset Y) (f : X → U) (d : U) (g : Y → Z → U)
    (per : ∀ i, Few n (g i))
    (cov : ∀ x, f x = d ∨ ∃ i ∈ s, ∃ z, f x = g i z) :
    Few (s.card*n+1) f := by
  unfold Few at per
  choose t ht sub using per
  refine ⟨insert d (s.biUnion t),?_ ,?_⟩
  · refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact card_biUnion_le.trans ((sum_le_sum fun i _ => ht i).trans (by simp))
  · intro x
    rcases cov x with h|⟨i,hi,z,hz⟩
    · exact mem_insert.mpr (Or.inl h)
    · rw [hz]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,sub i z⟩)

theorem few_except (s : Finset X) (g : X → Y) (d : Y) (h : ∀ x, x ∉ s → g x = d) :
    Few (s.card+1) g := by
  refine ⟨insert d (s.image g),(card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _),?_⟩
  intro x
  by_cases hx : x ∈ s
  · exact mem_insert_of_mem (mem_image_of_mem _ hx)
  · exact mem_insert.mpr (Or.inl (h _ hx))

theorem few_chain {A : Type} [LinearOrder A] [Fintype Y] (f : A → Finset Y)
    (h : ∀ x y, x ≤ y → f x ⊆ f y) : Few (Fintype.card Y + 1) f := by
  let count := fun x => (⟨(f x).card,Nat.lt_succ_of_le (card_le_univ _)⟩ :
    Fin (Fintype.card Y+1))
  refine few_through (g:=count) (few_mono (few_cod count) (by simp)) _ ?_
  intro x y he
  have e : (f x).card = (f y).card := congrArg Fin.val he
  rcases le_total x y with hxy|hyx
  · exact eq_of_subset_of_card_le (h _ _ hxy) e.ge
  · exact (eq_of_subset_of_card_le (h _ _ hyx) e.le).symm

end

-- 13. Patterns along a path
section

variable {Ω I H : Type} {K k N : ℕ}
variable {A : Type} [Fintype A] [AddCommGroup A] [LinearOrder A]
variable {Q : Type}
variable {J : Type} [Fintype J]


theorem few_up {A : Type} [LinearOrder A] (p : A → J → Prop)
    (h : ∀ x y, x ≤ y → ∀ j, p x j → p y j) :
    Few (Fintype.card J+1) p := by
  let f := fun a => univ.filter (p a)
  have hf : ∀ x y, x ≤ y → f x ⊆ f y := by
    intro x y l j hj
    exact mem_filter.mpr ⟨mem_univ _,h x y l j (mem_filter.mp hj).2⟩
  refine few_through (few_chain f hf) p ?_
  intro x y eq
  funext j
  have same : j ∈ f x ↔ j ∈ f y := by rw [eq]
  exact propext (by simpa only [f,mem_filter,mem_univ,true_and] using same)

theorem few_interval {A : Type} [LinearOrder A] (p : A → J → Prop)
    (h : ∀ a x b, a ≤ x → x ≤ b → ∀ j, p a j → p b j → p x j) :
    Few ((Fintype.card J+1)^2) p := by
  let l := fun a j => ∃ t, t ≤ a ∧ p t j
  let r := fun a j => ¬ ∃ t, a ≤ t ∧ p t j
  have hl : Few (Fintype.card J+1) l := by
    apply few_up
    rintro a b e j ⟨t,ht,hp⟩
    exact ⟨t,ht.trans e,hp⟩
  have hr : Few (Fintype.card J+1) r := by
    apply few_up
    rintro a b e j ht ⟨t,ht',hp⟩
    exact ht ⟨t,e.trans ht',hp⟩
  have iff (a : A) (j : J) : p a j ↔ l a j ∧ ¬ r a j := by
    unfold l r
    rw [not_not]
    exact ⟨fun hj => ⟨⟨a,le_rfl,hj⟩,⟨a,le_rfl,hj⟩⟩,
      fun ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ => h x a y hx hy j hx' hy'⟩
  rw [sq]
  refine few_through (few_pair hl hr) p ?_
  intro x y he
  obtain ⟨hl,hr⟩ := Prod.mk.inj he
  funext j
  exact propext (by rw [iff x,iff y,hl,hr])

theorem order_code {A : Type} [LinearOrder A] (t : J → A) :
    Few ((Fintype.card J+1)^2) (fun x => ((fun j => t j ≤ x), (fun j => t j < x))) := by
  rw [sq]
  exact few_pair (few_up _ fun _ _ l _ h => h.trans l)
    (few_up _ fun _ _ l _ h => lt_of_lt_of_le h l)

theorem path_code (w : Tape A) (u : J → Tape A) :
    Few ((Fintype.card J+1)^2) (fun x => fun j => arc (u j) x = arc w x) :=
  few_interval _ fun _ _ _ a b _ h₁ h₂ => arc_inter h₁ h₂ a b

theorem path_bits (B : Board Ω I H) (enc : Set H ≃ A) (o : J → Ω) (s : J → I → Seed A)
    (i : I) (w : Tape A) :
    Few ((Fintype.card J+1)^4)
      (fun x => fun j => miss B enc (o j) (s j) (i,arc w x)) := by
  let u := fun j => shift (enc (B.test (o j) i)) (s j i)
  let t := fun j => peg (s j i)
  rw [show (Fintype.card J+1)^4 = (Fintype.card J+1)^2 * (Fintype.card J+1)^2 by ring]
  apply few_through (few_pair (path_code w u) (order_code t))
  intro x y he
  obtain ⟨ea,eo⟩ := Prod.mk.inj he
  obtain ⟨el,et⟩ := Prod.mk.inj eo
  funext j r
  have eq : (arc (u j) x = arc w x) ↔ (arc (u j) y = arc w y) := Iff.of_eq (congrFun ea j)
  have le : t j ≤ x ↔ t j ≤ y := Iff.of_eq (congrFun el j)
  have lt : t j < x ↔ t j < y := Iff.of_eq (congrFun et j)
  have rev : x < t j ↔ y < t j := by rw [← not_le,← not_le,le]
  have same (a : A) : arc (u j) (t j) = arc w a ↔
      (t j = a ∧ arc (u j) a = arc w a) := by
    constructor
    · intro he
      have h : t j = a := congrArg (fun v : Name A => v.2.1) he
      exact ⟨h,h ▸ he⟩
    · rintro ⟨h,he⟩
      rw [h]; exact he
  rcases r with b|(_|⟨b,d⟩)
  · unfold miss
    apply propext
    apply and_congr_right
    intro h
    change i = b at h
    subst b
    change arc (u j) (t j) = arc w x ↔ arc (u j) (t j) = arc w y
    have et' : t j = x ↔ t j = y := by rw [le_antisymm_iff,le_antisymm_iff,le,← not_lt,← not_lt,lt]; simp
    rw [same x,same y,et',eq]
  · rfl
  · unfold miss
    apply propext
    apply and_congr_right
    intro h
    change i = b at h
    subst b
    unfold fault
    split_ifs
    · exact and_congr rev eq
    · exact and_congr lt eq
    · exact not_congr eq

end

-- 14. Counting all possible rejection vectors
section

variable {Ω I H : Type} {K k N : ℕ}
variable {A : Type} [Fintype A] [AddCommGroup A] [LinearOrder A]
variable {Q : Type}
variable {J : Type} [Fintype J]


theorem by_place (B : Board Ω I H) (enc : Set H ≃ A) (o : J → Ω) (s : J → I → Seed A)
    (i : I) :
    Few (Fintype.card J*(Fintype.card J+1)^4+1)
      (fun e => fun j => miss B enc (o j) (s j) (i,e)) := by
  let u := fun j => shift (enc (B.test (o j) i)) (s j i)
  let out := fun _ : J => fun r : Place I => r = .inr (some (i,2))
  have hc := few_menu (univ : Finset J) (fun e => fun j => miss B enc (o j) (s j) (i,e)) out
    (fun l x j => miss B enc (o j) (s j) (i,arc (u l) x)) (fun l => path_bits B enc o s i (u l))
  rw [card_univ] at hc
  apply hc
  intro e
  by_cases h : ∃ l x, e = arc (u l) x
  · obtain ⟨l,x,rfl⟩ := h
    exact Or.inr ⟨l,mem_univ _,x,rfl⟩
  left
  funext j r
  have he (x : A) : arc (u j) x ≠ e := fun h' => h ⟨j,x,h'.symm⟩
  rcases r with l|(_|⟨l,d⟩)
  · have hh : mark B enc (o j) (s j) i ≠ e := he _
    apply propext
    exact iff_of_false (fun h => hh (by have en : i = l := h.1; rw [en]; exact h.2)) (by simp [out])
  · simp [out,miss]
  · by_cases eq : i = l
    · subst l
      have hh : arc (shift (enc (B.test (o j) i)) (s j i)) e.2.1 ≠ e := he _
      fin_cases d <;> simp [miss,out,fault,hh]
    · simp [miss,out,eq,Ne.symm eq]

def bits (B : Board Ω I H) (enc : Set H ≃ A) (o : J → Ω) (s : J → I → Seed A)
    (r : J → Finset (Place I)) (b : J → Bool) (e : I × Name A) : J → Bool :=
  fun j => markBit B enc (o j) (s j) (r j) (b j) e

def bitCap (K m : ℕ) := m*K*(m*(m+1)^4+1)+1

theorem bits_few [Fintype I] (B : Board Ω I H) (enc : Set H ≃ A)
    (o : J → Ω) (s : J → I → Seed A) (r : J → Finset (Place I)) (b : J → Bool)
    (limit : ∀ j, (r j).card ≤ K) :
    Few (bitCap K (Fintype.card J)) (bits B enc o s r b) := by
  let D := univ.biUnion (fun j => oldSlots (r j))
  have bound : D.card ≤ Fintype.card J*K := by
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum fun j _ => (oldSize (r j)).trans (limit j)).trans (by simp)
  have step (i : I) : Few (Fintype.card J*(Fintype.card J+1)^4+1)
      (fun e => bits B enc o s r b (i,e)) := by
    refine few_through (by_place B enc o s i) _ ?_
    intro e f h
    funext j
    unfold bits markBit
    have eq : miss B enc (o j) (s j) (i,e) = miss B enc (o j) (s j) (i,f) := congrFun h j
    rw [eq]
  refine few_mono (few_menu D _ b (fun i e => bits B enc o s r b (i,e)) step ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _)
  intro e
  by_cases he : e.1 ∈ D
  · exact Or.inr ⟨_,he,e.2,rfl⟩
  left
  funext j
  have notin : ¬ ∃ t ∈ r j, miss B enc (o j) (s j) e t := by
    rintro ⟨t,ht,hm⟩
    exact he (mem_biUnion.mpr ⟨j,mem_univ _,oldMem ht (miss_owner hm)⟩)
  exact if_neg notin

end

-- 15. Counting all possible sets with a shared candidate
section

variable {Ω I H : Type} {K k N : ℕ}
variable {A : Type} [Fintype A] [AddCommGroup A] [LinearOrder A]
variable {Q : Type}
variable {B : Board Ω I H} {enc : Set H ≃ A} {o : Ω} {s : I → Seed A}
variable {a z : Word K Ω I A Q} {h : H} {e f : I × Name A}
variable {J : Type} [Fintype J]


theorem different_few (B : Board Ω I H) (enc : Set H ≃ A) (a z : Word K Ω I A Q) :
    ∃ D : Finset (I × Name A), D.card ≤ K ∧ ∀ e, e ∉ D →
      (agreeAway B enc a z e ↔ a = z) := by
  by_cases ne : a = z
  · subst z
    exact ⟨∅,by simp,fun _ _ => iff_of_true (fun _ h => (h rfl).elim) rfl⟩
  obtain ⟨p,hp⟩ := Function.ne_iff.mp ne
  let D := p.2.2.val.image (fun i => (i,mark B enc p.1 p.2.1 i))
  refine ⟨D,card_image_le.trans p.2.2.property,?_⟩
  intro e he
  refine iff_of_false ?_ ne
  intro h
  have he' := h p hp
  exact he (mem_image.mpr ⟨_,he'.1,Prod.ext rfl he'.2⟩)

theorem equal_few {X : Type} (a : J → X) :
    Few (Fintype.card J+1) (fun z => fun j => a j = z) := by
  refine few_mono (few_except (univ.image a) _ (fun _ => False) ?_)
    (Nat.add_le_add_right (card_image_le.trans (by simp)) _)
  intro z hz
  funext j
  exact propext (iff_false_intro (fun eq => hz (mem_image.mpr ⟨j,mem_univ _,eq⟩)))

theorem few_comp {X Y Z : Type} {g : X → Y} {n : ℕ} (hf : Few n g) (p : Z → X) :
    Few n (fun z => g (p z)) := by
  obtain ⟨s,hs,h⟩ := hf
  exact ⟨s,hs,fun z => h _⟩

theorem agree_few (B : Board Ω I H) (enc : Set H ≃ A)
    (a : J → Word K Ω I A Q) (i : J) :
    Few (Fintype.card J*K+1) (fun e j => agreeAway B enc (a j) (a i) e) := by
  choose D small sub using fun j => different_few B enc (a j) (a i)
  have le : (univ.biUnion D).card ≤ Fintype.card J*K :=
    card_biUnion_le.trans ((sum_le_sum fun j _ => small j).trans (by simp))
  refine few_mono (few_except (univ.biUnion D) _ (fun j => a j = a i) ?_)
    (Nat.add_le_add_right le _)
  intro e he
  funext j
  exact propext (sub j e (fun hj => he (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)))

theorem agree_chain {w : Word K Ω I A Q}
    (hp : agreeAway B enc a z e) (hq : agreeAway B enc w z e) : agreeAway B enc a w e := by
  intro t ne
  by_cases ht : a t = z t
  · exact hq t (by rw [ht] at ne; exact ne.symm)
  · exact hp t ht

def cluster (B : Board Ω I H) (enc : Set H ≃ A) (a : J → Word K Ω I A Q)
    (v : Word K Ω I A Q × (I × Name A)) :=
  univ.filter (fun j => a j ≠ v.1 ∧ agreeAway B enc (a j) v.1 v.2)

def clCap (K m : ℕ) := m*((m*K+1)*(m+1))+1

theorem cluster_few (B : Board Ω I H) (enc : Set H ≃ A) (a : J → Word K Ω I A Q) :
    Few (clCap K (Fintype.card J)) (cluster B enc a) := by
  let f := fun i (v : Word K Ω I A Q × (I × Name A)) =>
    univ.filter fun j => a j ≠ v.1 ∧ agreeAway B enc (a j) (a i) v.2
  have per (i : J) : Few ((Fintype.card J*K+1)*(Fintype.card J+1)) (f i) := by
    refine few_through (few_pair (few_comp (agree_few B enc a i) Prod.snd)
      (few_comp (equal_few a) Prod.fst)) _ ?_
    intro x y he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    ext j
    have h₁ := Iff.of_eq (congrFun ha j)
    have h₂ := Iff.of_eq (congrFun hb j)
    simp only [f,mem_filter,mem_univ,true_and,ne_eq,h₁,h₂]
  have H := few_menu (univ : Finset J) (cluster B enc a) ∅ f per
  rw [card_univ] at H
  apply H
  intro v
  rcases (cluster B enc a v).eq_empty_or_nonempty with h|⟨i,hi⟩
  · exact Or.inl h
  right
  refine ⟨i,mem_univ _,v,?_⟩
  have ha := (mem_filter.mp hi).2.2
  have hb : agreeAway B enc v.1 (a i) v.2 := fun p h => ha p h.symm
  ext j
  simp only [cluster,f,mem_filter,mem_univ,true_and]
  exact and_congr_right fun _ => ⟨fun h => agree_chain h ha,fun h => agree_chain h hb⟩

end

-- 16. Integer counts of exceptional binary patterns
section

variable {J : Type} [Fintype J]


def deviations (T : Finset J) (u b : J → Bool) : Finset J :=
  T.filter fun j => u j ≠ b j

def near (T : Finset J) (b : J → Bool) (r : ℕ) :=
  univ.filter fun u => (deviations T u b).card ≤ r

theorem coin_total (T : Finset J) (b : J → Bool) :
    (∑ u : J → Bool, 2 ^ (T.filter (fun j => u j = b j)).card : ℕ) =
    3 ^ T.card * 2 ^ (Fintype.card J - T.card) := by
  let g := fun j (v : Bool) => if j ∈ T then (if v = b j then 2 else 1 : ℕ) else 1
  have ht (u : J → Bool) : 2 ^ (T.filter (fun j => u j = b j)).card = ∏ j, g j (u j) := by
    calc
      _ = ∏ _j ∈ T.filter (fun j => u j = b j), (2 : ℕ) := by simp
      _ = ∏ j ∈ T, (if u j = b j then (2 : ℕ) else 1) := prod_filter (fun j => u j = b j) (fun _ => 2)
      _ = ∏ j, g j (u j) := (prod_ite_mem_eq T (fun j => if u j = b j then (2 : ℕ) else 1)).symm
  have val (j : J) : (∑ v : Bool, g j v) = if j ∈ T then 3 else 2 := by
    cases h : b j <;> by_cases hj : j ∈ T <;> simp [g,h,hj,Fintype.univ_bool]
  rw [sum_congr rfl (fun u _ => ht u),← Fintype.prod_sum g]
  rw [← prod_mul_prod_compl T]
  have le : (∏ j ∈ T, ∑ v, g j v) = ∏ _j ∈ T, (3 : ℕ) :=
    prod_congr rfl fun j hj => (val j).trans (ite_eq_left hj)
  have ri : (∏ j ∈ Tᶜ, ∑ v, g j v) = ∏ _j ∈ Tᶜ, (2 : ℕ) :=
    prod_congr rfl fun j hj => (val j).trans (ite_eq_right (mem_compl.mp hj))
  rw [le,ri,prod_const,prod_const,card_compl]

theorem near_le (T : Finset J) (b : J → Bool) {r n : ℕ}
    (bound : 3 ^ T.card * 2 ^ (Fintype.card J-T.card) ≤ 2 ^ n * 2 ^ (T.card-r)) :
    (near T b r).card ≤ 2 ^ n := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ (T.card-r) by positivity)
  refine le_trans ?_ bound
  rw [← coin_total T b]
  let f := fun u : J → Bool => (2:ℕ) ^ (T.filter (fun j => u j = b j)).card
  calc
    _ = ∑ _u ∈ near T b r, 2 ^ (T.card-r) := by simp
    _ ≤ ∑ u ∈ near T b r, f u := by
      apply sum_le_sum
      intro u hu
      have l : (T.filter (fun j => u j ≠ b j)).card ≤ r := (mem_filter.mp hu).2
      have h := card_filter_add_card_filter_not (s:=T) (fun j => u j = b j)
      exact Nat.pow_le_pow_right (by decide) (show T.card-r ≤ (T.filter (fun j => u j = b j)).card by
        simp only [ne_eq] at l; omega)
    _ ≤ ∑ u, f u := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

theorem near_full {n : ℕ} (h : Fintype.card J = 100*n) (b : J → Bool) :
    (near univ b (36*n)).card ≤ 2 ^ (97*n) := by
  apply near_le
  rw [card_univ,h,Nat.sub_self,pow_zero,mul_one,show 100*n-36*n = 64*n by omega,
    ← pow_add,show 97*n+64*n = 161*n by omega,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (by decide) n

theorem near_part {n : ℕ} (h : Fintype.card J = 100*n) (b : J → Bool)
    (T : Finset J) (ht : T.card = 28*n) : (near T b (8*n)).card ≤ 2 ^ (97*n) := by
  apply near_le
  rw [ht,h,show 100*n-28*n = 72*n by omega,show 28*n-8*n = 20*n by omega,
    ← pow_add, show 97*n+20*n = 117*n by omega,pow_mul,pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) n

def cylinder (T : Finset J) (b : J → Bool) :=
  univ.filter fun u : J → Bool => ∀ j ∈ T, u j = b j

theorem cylinder_bound (T : Finset J) (b : J → Bool) :
    (cylinder T b).card ≤ 2 ^ (Fintype.card J-T.card) := by
  let f : ↥(cylinder T b) → (↥(Tᶜ) → Bool) := fun u j => u.val j
  have hf : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ T
    · exact ((mem_filter.mp u.property).2 j hj).trans ((mem_filter.mp v.property).2 j hj).symm
    · exact congrFun he ⟨j,mem_compl.mpr hj⟩
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,card_compl]
    using Fintype.card_le_of_injective f hf

end

-- 17. Selecting a common word outside two small sets
section

variable {J : Type} [Fintype J]


variable {P Q : Type} {n : ℕ}

def diffPos (a : J → P → Q) (z : P → Q) (p : P) : Finset J :=
  univ.filter fun j => a j p ≠ z p

def along (a : J → P → Q) (p : P) (q : Q) : Finset J :=
  univ.filter fun j => a j p = q

theorem tail_cover [Nonempty Q] (a : J → P → Q) (b : J → Bool)
    (sz : Fintype.card J = 100*n) :
    ∃ (w : P → Q) (U : Finset (J → Bool)), U.card ≤ 2*2^(97*n) ∧
      ∀ z u, (∀ p, (deviations (diffPos a z p) u b).card ≤ 8*n) →
       z = w ∨ u ∈ U := by
  by_cases pair : ∃ p q t, q ≠ t ∧ 28*n ≤ (along a p q).card ∧ 28*n ≤ (along a p t).card
  · obtain ⟨p,q,t,ne,hq,ht⟩ := pair
    obtain ⟨R,hR,sR⟩ := exists_subset_card_eq hq
    obtain ⟨S,hS,sS⟩ := exists_subset_card_eq ht
    refine ⟨fun _ => q,near R b (8*n) ∪ near S b (8*n),?_,?_⟩
    · rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add (near_part sz b _ sR) (near_part sz b _ sS))
    intro z u hu
    have part (l : Q) (T : Finset J) (sub : T ⊆ along a p l) (hl : l ≠ z p) :
        u ∈ near T b (8*n) := by
      refine mem_filter.mpr ⟨mem_univ _,(card_le_card ?_).trans (hu p)⟩
      intro j hj
      obtain ⟨h1,h2⟩ := mem_filter.mp hj
      have e := (mem_filter.mp (sub h1)).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun el => hl (e.symm.trans el)⟩,h2⟩
    right
    by_cases eq : q = z p
    · exact mem_union_right _ (part t S hS (fun h => ne (eq.trans h.symm)))
    · exact mem_union_left _ (part q R hR eq)
  have one (p : P) : ∃ q : Q, ∀ t, 28*n ≤ (along a p t).card → q = t := by
    by_cases h : ∃ t, 28*n ≤ (along a p t).card
    · obtain ⟨q,hq⟩ := h
      exact ⟨q,fun t ht => Classical.byContradiction fun ne => pair ⟨p,q,t,ne,hq,ht⟩⟩
    · exact ⟨Classical.arbitrary Q,fun t ht => (h ⟨t,ht⟩).elim⟩
  choose w hw using one
  refine ⟨w,near univ b (36*n),(near_full sz b).trans (by omega),?_⟩
  intro z u hu
  by_cases eq : z = w
  · exact Or.inl eq
  obtain ⟨p,hp⟩ := Function.ne_iff.mp eq
  have lt : (along a p (z p)).card < 28*n := lt_of_not_ge fun h => hp (hw p _ h).symm
  have sub : deviations univ u b ⊆ along a p (z p) ∪ deviations (diffPos a z p) u b := by
    intro j hj
    by_cases he : a j p = z p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,he⟩,(mem_filter.mp hj).2⟩)
  right
  exact mem_filter.mpr ⟨mem_univ _,(card_le_card sub).trans ((card_union_le _ _).trans
    (by have := hu p; omega))⟩

end

-- 18. Large sets of positions with a common candidate
section

variable {Ω I H : Type} {K k N : ℕ}
variable {A : Type} [Fintype A] [AddCommGroup A] [LinearOrder A]
variable {Q : Type}
variable {B : Board Ω I H} {enc : Set H ≃ A} {o : Ω} {s : I → Seed A}
variable {a z : Word K Ω I A Q} {h : H} {e f : I × Name A}
variable {J : Type} [Fintype J]


def coverCap (K n : ℕ) := clCap K (100*n) * bitCap K (100*n)

def loss (K n : ℕ) := 2*2^(97*n) + coverCap K n * 2^(92*n)

theorem cover_cylinders {X : Type} {c n : ℕ}
    (sz : Fintype.card J = 100*n) (T : X → Finset J) (b : X → J → Bool)
    (hf : Few c (fun x => (T x,b x))) :
    ∃ U : Finset (J → Bool), U.card ≤ c * 2^(92*n) ∧
      ∀ x, 8*n ≤ (T x).card → ∀ u : J → Bool, (∀ j ∈ T x, u j = b x j) → u ∈ U := by
  obtain ⟨D,hD,hit⟩ := hf
  let S := D.filter fun x => 8*n ≤ x.1.card
  let R := fun x : Finset J × (J → Bool) => cylinder x.1 x.2
  have hb (x) (h : x ∈ S) : (R x).card ≤ 2^(92*n) := by
    have hx := (mem_filter.mp h).2
    exact (cylinder_bound _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨S.biUnion R,?_,?_⟩
  · refine card_biUnion_le.trans ((sum_le_sum hb).trans ?_)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
    exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hD)
  · intro x hx u hu
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hit x,hx⟩,mem_filter.mpr ⟨mem_univ _,hu⟩⟩

theorem big_cover [Fintype I] {n : ℕ} (sz : Fintype.card J = 100*n) (g : Good B k)
    (o : J → Ω) (s : J → I → Seed A) (a : J → Word K Ω I A Q)
    (r : J → Finset (Place I)) (b : J → Bool) (F : J → H × Word K Ω I A Q → Bool)
    (limit : ∀ j, (r j).card ≤ K)
    (hf : ∀ j, given B enc (o j) (s j) (a j) (r j) (b j) (F j)) :
    ∃ U : Finset (J → Bool), U.card ≤ coverCap K n * 2^(92*n) ∧
      ∀ h z p, 8*n < (deviations (diffPos a z p) (fun j => F j (h,z))
        (fun j => defaultBit (r j) (b j))).card → (fun j => F j (h,z)) ∈ U := by
  let T := cluster B enc a
  let d := bits B enc o s r b
  have hc : Few (coverCap K n) (fun v => (T v,d v.2)) := by
    unfold coverCap
    rw [← sz]
    exact few_pair (cluster_few B enc a) (few_comp (bits_few B enc o s r b limit) Prod.snd)
  obtain ⟨U,hu,hit⟩ := cover_cylinders sz T (fun v => d v.2) hc
  refine ⟨U,hu,?_⟩
  intro h z p
  let u := fun j => F j (h,z)
  let D := deviations (diffPos a z p) u (fun j => defaultBit (r j) (b j))
  intro large
  change 8*n < D.card at large
  have somefit (j : J) (hj : j ∈ D) :
      a j ≠ z ∧ ∃ e, Fits B enc (a j) z h e ∧ seen B enc p e := by
    obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
    have ne : a j p ≠ z p := (mem_filter.mp hj₁).2
    have hn : a j ≠ z := fun eq => ne (congrFun eq _)
    by_cases he : ∃ e, Fits B enc (a j) z h e
    · obtain ⟨e,he⟩ := he
      exact ⟨hn,e,he,he.2 p ne⟩
    · exact (hj₂ (default_label (hf j) hn he)).elim
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) large)
  obtain ⟨_,e,he,hs⟩ := somefit j hj
  have sub : D ⊆ T (z,e) := by
    intro l hl
    obtain ⟨ne,f,hf',hs'⟩ := somefit l hl
    have eq := seen_uniq g he.1 hs hf'.1 hs'
    subst f
    exact mem_filter.mpr ⟨mem_univ _,ne,hf'.2⟩
  apply hit (z,e) (large.le.trans (card_le_card sub))
  intro l hl
  obtain ⟨_,ne,ha⟩ := mem_filter.mp hl
  exact mark_label g (hf l) ne (show Fits B enc (a l) z h e from ⟨he.1,ha⟩)

end

-- 19. The pattern recurrence
section

variable {Ω I H : Type} {K k N : ℕ}
variable {A : Type} [Fintype A] [AddCommGroup A] [LinearOrder A]
variable {Q : Type}
variable {B : Board Ω I H} {enc : Set H ≃ A} {o : Ω} {s : I → Seed A}
variable {a z : Word K Ω I A Q} {h : H} {e f : I × Name A}


theorem patterns_iff {J H : Type} [Fintype H] {f : J → H → Bool} {u : J → Bool} :
    u ∈ patterns f ↔ ∃ h, (fun j => f j h) = u := by
  simp [patterns]

theorem advance_small [Fintype Ω] [Fintype I] [Fintype H] [Fintype Q] [Nonempty Q]
    {n L : ℕ} (g : Good B k) (hs : Small B K (100*n) L) (enc : Set H ≃ A) :
    Small (advance K Q B enc) K (100*n) (L + loss K n) := by
  intro F hf
  unfold Column at hf
  choose x r b lim col using hf
  let o := fun j => (x j).1
  let s := fun j => (x j).2.1
  let a := fun j => (x j).2.2
  let d := fun j => defaultBit (r j) (b j)
  have hz (j) : given B enc (o j) (s j) (a j) (r j) (b j) (F j) := by
    intro h z
    exact col j (h,z)
  obtain ⟨U,hu,hit⟩ := big_cover (Fintype.card_fin (100*n)) g o s a r b F lim hz
  obtain ⟨w,V,hv,rest⟩ := tail_cover a d (Fintype.card_fin (100*n))
  let f := fun j h => F j (h,w)
  have hc : (patterns f).card ≤ L := hs f (fun j => fixed_col g (hz j) (lim j) w)
  have sub : patterns F ⊆ patterns f ∪ (V ∪ U) := by
    intro u hh
    obtain ⟨⟨h,z⟩,rfl⟩ := patterns_iff.mp hh
    by_cases large : ∃ p, 8*n < (deviations (diffPos a z p) (fun j => F j (h,z)) d).card
    · obtain ⟨p,hp⟩ := large
      exact mem_union_right _ (mem_union_right _ (hit h z p hp))
    · push Not at large
      rcases rest z _ large with eq|hmem
      · subst z
        exact mem_union_left _ (patterns_iff.mpr ⟨h,rfl⟩)
      · exact mem_union_right _ (mem_union_left _ hmem)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hc
    ((card_union_le _ _).trans (Nat.add_le_add hv hu))))

end

-- 20. An explicit dimension threshold
section

theorem polynomial_budget (n : ℕ) (hn : 256 ≤ n) : (100*n+1)^9 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have bump : 16 * (100*(n+1)+1) ≤ 17*(100*n+1) := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16^9 by decide)
    calc
      _ = (16*(100*(n+1)+1))^9 := (mul_pow _ _ _).symm
      _ ≤ (17*(100*n+1))^9 := Nat.pow_le_pow_left bump 9
      _ = 17^9*(100*n+1)^9 := mul_pow _ _ _
      _ ≤ (16^9*2)*2^n := Nat.mul_le_mul (by decide) ih
      _ = 16^9*2^(n+1) := by rw [pow_succ]; ring

set_option maxHeartbeats 500000 in
theorem cap_poly (K m : ℕ) (hk : 1 ≤ K) :
    clCap K m * bitCap K m ≤ K^2 * (m+1)^9 := by
  have c : clCap K m ≤ K*(m+1)^3 := by
    unfold clCap
    have aux := Nat.mul_le_mul_right m hk
    have aux' := Nat.mul_le_mul_right (m^2) hk
    nlinarith
  have b : bitCap K m ≤ K*(m+1)^6 := by
    unfold bitCap
    have id : K*(m+1)^6 =
        m*K*(m*(m+1)^4+1)+K+K*m*((2*m+1)*(m^3+4*m^2+6*m+4)+1) := by ring
    rw [id]
    omega
  exact (Nat.mul_le_mul c b).trans (by apply le_of_eq; ring)

theorem fits_budget (K n : ℕ) (hk : 1 ≤ K) (high : K ≤ 2 * 2^(2*n)) (hn : 256 ≤ n) :
    1 + K * loss K n < 2^(100*n) := by
  have cl : coverCap K n ≤ K^2*2^n :=
    (cap_poly K (100*n) hk).trans (Nat.mul_le_mul_left _ (polynomial_budget _ hn))
  have a : K * (2 * 2^(97*n)) ≤ 4 * 2^(99*n) := by
    refine (Nat.mul_le_mul_right _ high).trans ?_
    rw [show 99*n = 2*n+97*n by omega,pow_add]
    exact le_of_eq (by ring)
  have b : K * (coverCap K n * 2^(92*n)) ≤ 8 * 2^(99*n) := by
    have h := cl.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left high 2))
    refine (Nat.mul_le_mul high (Nat.mul_le_mul_right _ h)).trans ?_
    rw [show 99*n = 2*n+2*n+2*n+n+92*n by omega]
    simp only [pow_add]
    exact le_of_eq (by ring)
  have hh : 14 * 2^(99*n) ≤ 2^(100*n) := by
    have l : 14 ≤ 2^n := le_trans (show 14 ≤ 2^4 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show 100*n = n+99*n by omega,pow_add]
    exact Nat.mul_le_mul_right _ l
  unfold loss
  rw [mul_add]
  have : 0 < 2^(99*n) := by positivity
  omega

end

-- 21. The marker, two backup rows and the witness menus
section

variable {Ω I H : Type} {K k N : ℕ}
variable {A : Type} [Fintype A] [AddCommGroup A] [LinearOrder A]
variable {Q : Type}
variable {B : Board Ω I H} {enc : Set H ≃ A} {o : Ω} {s : I → Seed A}
variable {a z : Word K Ω I A Q} {h : H} {e f : I × Name A}


def Extra (B : Board Ω I H) (K : ℕ) :=
  ∃ (m : I) (U : Finset H) (V : Set H → Finset H),
    U.card ≤ 2 ∧ (∀ x, (V x).card ≤ K^3) ∧
    ∀ o, (∃ h ∈ U, h ∈ B.test o m) ∧
      ∃ T : Finset I, K^3 ≤ T.card ∧ ∀ i ∈ T, ∃ h ∈ V (B.test o m), h ∈ B.test o i

variable [Fintype I] [Nontrivial Q]

theorem recover_word (g : Good B k) (enc : Set H ≃ A) (K : ℕ) (Q : Type) [Nonempty Q] :
    ∃ decode : Set (H × Word K Ω I A Q) → Word K Ω I A Q,
      ∀ x, decode ((advance K Q B enc).test x (.inr none)) = x.2.2 := by
  let valid := fun (C : Set (H × Word K Ω I A Q)) z => ∀ h, (h,z) ∉ C
  have one (C : Set (H × Word K Ω I A Q)) :
      ∃ w, (∃ z, valid C z) → valid C w := by
    by_cases e : ∃ z, valid C z
    · obtain ⟨z,hz⟩ := e; exact ⟨z,fun _ => hz⟩
    · exact ⟨fun _ => Classical.arbitrary Q, fun h => (e h).elim⟩
  choose dec hd using one
  refine ⟨dec,?_⟩
  rintro ⟨o,s,a⟩
  let C := (advance K Q B enc).test (o,s,a) (.inr none)
  have ha : valid C a := fun _ he => he.1 rfl
  have hz := hd C ⟨a,ha⟩
  change dec C = a
  by_contra ne
  change dec C ≠ a at ne
  obtain ⟨p,hp⟩ := Function.ne_iff.mp ne.symm
  apply hz (B.goal p.1)
  refine ⟨ne.symm,?_⟩
  rintro ⟨e,he⟩
  exact (g.zero _ _).mpr rfl _ (seen_reject (he.2 p hp) he.1)

theorem backups (B : Board Ω I H) (enc : Set H ≃ A) [Nonempty Ω] :
    ∃ U : Finset (H × Word K Ω I A Q), U.card ≤ 2 ∧
      ∀ x, ∃ h ∈ U, h ∈ (advance K Q B enc).test x (.inr none) := by
  obtain ⟨q,l,ne⟩ := exists_pair_ne Q
  let o₀ := Classical.arbitrary Ω
  let s₀ := fun _ : I => Classical.arbitrary (Seed A)
  let h := fun v : Q => (B.goal o₀,fun _ : Addr K Ω I A => v)
  refine ⟨{h q,h l}, (card_insert_le _ _).trans (by simp),?_⟩
  rintro ⟨o,s,a⟩
  by_cases eq : a (nilAddr K o₀ s₀) = q
  · exact ⟨h l,by simp,nil_default (o:=o) (s:=s) (eq ▸ ne : a (nilAddr K o₀ s₀) ≠ l)⟩
  · exact ⟨h q,by simp,nil_default (o:=o) (s:=s) eq⟩

theorem rows_menu (g : Good B k) (hK : 1 ≤ K) (enc : Set H ≃ A)
    (large : K^3 < 2^k) [Nonempty Ω] (a : Word K Ω I A Q) :
    ∃ V : Finset (H × Word K Ω I A Q), V.card ≤ K^3 ∧
    ∀ o s, ∃ T : Finset (Place I), K^3 ≤ T.card ∧
      ∀ i ∈ T, ∃ h ∈ V, h ∈ (advance K Q B enc).test (o,s,a) i := by
  let p := Classical.arbitrary Ω
  let t := fun _ : I => Classical.arbitrary (Seed A)
  have many : K^3 ≤ (live B p).card := by have := g.count p; omega
  obtain ⟨E,hE,eq⟩ := exists_subset_card_eq many
  have witness (i : ↥E) : ∃ y : H × Word K Ω I A Q,
      a ≠ y.2 ∧ Fits B enc a y.2 y.1 (i.val,mark B enc p t i.val) := by
    obtain ⟨h,hh⟩ := (mem_filter.mp (hE i.property)).2
    obtain ⟨z,hz⟩ := force_miss hK _ hh t a enc
    exact ⟨(h,z),hz⟩
  choose w hw using witness
  refine ⟨univ.image w,card_image_le.trans (by simp [eq]),?_⟩
  intro o s
  choose r hr using fun i : ↥E => miss_exists B enc o s (i.val,mark B enc p t i.val)
  have inj : Function.Injective r := by
    intro i j he
    exact Subtype.ext (Option.some.inj ((miss_owner (hr i)).symm.trans
      ((congrArg owner he).trans (miss_owner (hr j)))))
  refine ⟨univ.image r,by rw [card_image_of_injective _ inj]; simp [eq],?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact ⟨w j,mem_image_of_mem _ (mem_univ _),
    (fit_error (o:=o) (s:=s) g (hw j).1 (hw j).2 (r j)).2 (hr j)⟩

theorem advance_extra [Nonempty Ω] (g : Good B k) (hK : 1 ≤ K) (large : K^3 < 2^k)
    (enc : Set H ≃ A) : Extra (advance K Q B enc) K := by
  obtain ⟨U,hu,hU⟩ := backups (K:=K) (Q:=Q) B enc
  obtain ⟨dec,hd⟩ := recover_word g enc K Q
  choose V small many using rows_menu (Q:=Q) g hK enc large
  refine ⟨.inr none,U,fun C => V (dec C),hu,fun _ => small _,?_⟩
  intro x
  refine ⟨hU x,?_⟩
  simp only [hd]
  exact many x.2.2 x.1 x.2.1

end

-- 22. Iteration
section

theorem cube_ok (k : ℕ) (hk : 256 ≤ k) : (k+1)^3 < 2^k := by
  calc
    _ < (100*k+1)^3 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ ≤ (100*k+1)^9 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := polynomial_budget _ hk

def basic : Board Unit Empty Unit where
  test _ i := nomatch i
  goal _ := ()

theorem basic_good : Good basic 0 := by
  constructor
  · simp
  · simp [basic]
  · intro o h i; cases i
  · intro h; exact ⟨(),Subsingleton.elim _ _⟩
  · simp

def Built (K n k N : ℕ) : Prop :=
    ∃ (Ω I H : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (_ : Fintype I)
      (_ : Fintype H) (B : Board Ω I H),
      Good B k ∧ Blind B k N ∧ Small B K (100*n) (1+k*loss K n) ∧ (k = K → Extra B K)

theorem up {Ω I H A Q : Type}
    [Fintype Ω] [Nonempty Ω] [Fintype I] [Fintype H]
    [Fintype A] [AddCommGroup A] [LinearOrder A] [Nontrivial A]
    [Fintype Q] [Nontrivial Q]
    {K n k N : ℕ} (hK : 257 ≤ K) (hk : k+1 ≤ K) (hn : N ≤ Fintype.card Q)
    {B : Board Ω I H} (enc : Set H ≃ A)
    (g : Good B k) (hard : Blind B k (2*N)) (small : Small B K (100*n) (1+k*loss K n)) :
    Built K n (k+1) N := by
  let C := advance K Q B enc
  refine ⟨Draw K Ω I A Q,Place I,H × Word K Ω I A Q,
    inferInstance,inferInstance,inferInstance,inferInstance,C,?_,?_,?_,?_⟩
  · exact advance_good g (by omega) enc
  · exact advance_blind hard (by omega) hn enc
  · rw [Nat.succ_mul k (loss K n),← add_assoc]
    exact advance_small g small enc
  · intro eq
    apply advance_extra g (by omega)
    rw [← eq]
    exact cube_ok k (by omega)

theorem unit_bound {J : Type} (f : J → Unit → Bool) : (patterns f).card ≤ 1 :=
  card_image_le.trans (by simp)

theorem construct (K n : ℕ) (hK : 257 ≤ K) (k N : ℕ) (hk : k ≤ K) : Built K n k N := by
  induction k generalizing N with
  | zero =>
    refine ⟨Unit,Empty,Unit,inferInstance,inferInstance,inferInstance,inferInstance,basic,
      basic_good,?_,?_,?_⟩
    · intro J hj; omega
    · intro f _
      simpa only [zero_mul,add_zero] using unit_bound f
    · omega
  | succ k ih =>
    obtain ⟨Ω,I,H,fΩ,hΩ,fI,fH,B,g,hard,small,_⟩ := ih (2*N) (by omega)
    letI : Nonempty H := ⟨B.goal (Classical.arbitrary Ω)⟩
    let A := Fin (Fintype.card (Set H))
    let enc : Set H ≃ A := Fintype.equivFin (Set H)
    letI : NeZero (Fintype.card (Set H)) := ⟨Fintype.card_pos.ne'⟩
    letI : Nontrivial A := enc.symm.nontrivial
    let Q := Fin (N+2)
    exact up (Q:=Q) hK hk (by simp [Q]) enc g hard small

end

-- 23. Sets of Boolean functions and their test lists
section

def one (Y : Type) (H : Set (Y → Bool)) (B : Finset Y) : Prop :=
  (∃! t : Y → Bool, t ∈ H ∧ ∀ y ∈ B, t y = false) ∧
  (∀ u ∈ H, ∀ y ∈ B, ∀ z ∈ B, u y = true → u z = true → y = z)

def owns (Y : Type) (B : Finset Y) (y : Y) (u : Y → Bool) : Prop :=
  u y = true ∧ ∀ z ∈ B, z ≠ y → u z = false

def dataOK (Y : Type) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)) (k : ℕ) : Prop :=
  (∀ B ∈ Bs, B.card = (4^k-1)/3 ∧ one Y H B ∧
    ∃ F ⊆ B, k ≤ F.card ∧ ∀ y ∈ F, ∃ u ∈ H, owns Y B y u) ∧
  (∀ u ∈ H, ∃ B ∈ Bs, ∀ y ∈ B, u y = false) ∧
  (∃ slot : Y → Fin (4^k), ∀ B ∈ Bs, Set.InjOn slot ↑B) ∧
  (∃ (mark : Set Y) (backup : Finset (Y → Bool)) (V : Y → Finset (Y → Bool)),
    backup.card ≤ 2 ∧ (∀ u ∈ backup, u ∈ H) ∧
    (∀ x, (V x).card ≤ k^3 ∧ ∀ u ∈ V x, u ∈ H) ∧
    ∀ B ∈ Bs, ∃ x ∈ B, x ∈ mark ∧ (∀ y ∈ B, y ∈ mark → y = x) ∧
      (∃ u ∈ backup, owns Y B x u) ∧
      ∃ D ⊆ B, k^3 ≤ D.card ∧ ∀ y ∈ D, ∃ u ∈ V x, owns Y B y u)

def groups (Y : Type) (Bs : Finset (Finset Y)) (k : ℕ) :=
  {A : Finset Y // A.Nonempty ∧ A.card ≤ k ∧ ∃ B ∈ Bs, A ⊆ B}

def lift (Y : Type) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)) (k : ℕ) :
    Set (groups Y Bs k → Bool) :=
  {g | ∃ u ∈ H, ∀ A, g A = true ↔ ∃ y ∈ A.val, u y = true}

def vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
  ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d

def hides (Y : Type) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)) (k M : ℕ) : Prop :=
  ∀ menu : Finset Y → Finset (Y → Bool), (∀ D, (menu D).card ≤ M) →
    ∃ B ∈ Bs, ∃ t ∈ H, (∀ y ∈ B, t y = false) ∧ ∀ D ⊆ B, D.card < k → t ∉ menu D

abbrev Point (I H : Type) := I × Set H

def rep {I H : Type} (h : H) : Point I H → Bool := fun y => decide (h ∈ y.2)

def concept (I H : Type) : Set (Point I H → Bool) := Set.range rep

variable {Ω I H : Type} {K k M n d : ℕ} [Fintype Ω] [Fintype I] [Fintype H]
variable {B : Board Ω I H}

def pt (B : Board Ω I H) (o : Ω) (i : I) : Point I H := (i,B.test o i)
def sample (B : Board Ω I H) (o : Ω) : Finset (Point I H) := univ.image (pt B o)
def family (B : Board Ω I H) : Finset (Finset (Point I H)) := univ.image (sample B)

theorem pt_inj (B : Board Ω I H) (o : Ω) : Function.Injective (pt B o) :=
  fun _ _ h => congrArg Prod.fst h

theorem at_pt (B : Board Ω I H) (o : Ω) (i : I) (h : H) :
    rep h (pt B o i) = true ↔ h ∈ B.test o i := by
  unfold rep pt
  exact decide_eq_true_iff

theorem by_index {o : Ω} {D : Finset (Point I H)} (sub : D ⊆ sample B o) :
    (D.image Prod.fst).image (pt B o) = D := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp (sub hy)
    exact hy
  · intro hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp (sub hx)
    exact mem_image.mpr ⟨j,mem_image_of_mem Prod.fst hx,rfl⟩

theorem ideal (g : Good B K) (o : Ω) (h : H) :
    (∀ y ∈ sample B o, rep h y = false) ↔ h = B.goal o := by
  rw [← g.zero o h]
  constructor
  · intro e i hi
    have a := e _ (mem_image_of_mem _ (mem_univ i))
    rw [(at_pt _ _ _ _).mpr hi] at a
    contradiction
  · intro he y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    simp [rep,pt,he i]

theorem represent_goal (g : Good B K) {o p : Ω}
    (e : rep (I:=I) (B.goal o) = rep (B.goal p)) : B.goal o = B.goal p := by
  apply (ideal g p _).mp
  rw [e]
  exact (ideal g p _).mpr rfl

theorem owner_pt (g : Good B K) (o : Ω) (i : I) (h : H) (err : h ∈ B.test o i) :
    owns _ (sample B o) (pt B o i) (rep h) := by
  refine ⟨(at_pt _ _ _ _).mpr err,?_⟩
  intro z hz ne
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  have hh : h ∉ B.test o j := fun hj => ne (congrArg _ (g.single _ _ _ _ hj err))
  simp [rep,pt,hh]

theorem one_sample (g : Good B K) (o : Ω) :
    one _ (concept I H) (sample B o) := by
  constructor
  · refine ⟨rep (B.goal o),⟨⟨_,rfl⟩,(ideal g o _).mpr rfl⟩,?_⟩
    rintro u ⟨⟨h,rfl⟩,hh⟩
    rw [(ideal g o _).mp hh]
  · rintro u ⟨h,rfl⟩ y hy z hz h1 h2
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact congrArg _ (g.single _ _ _ _ ((at_pt _ _ _ _).mp h1) ((at_pt _ _ _ _).mp h2))

end

-- 24. All structural conditions on the lists
section

variable {Ω I H : Type} {K k M n d : ℕ} [Fintype Ω] [Fintype I] [Fintype H]
variable {B : Board Ω I H}


omit [Fintype Ω] [Fintype H] in
theorem live_exists {o : Ω} {i : I} (hi : i ∈ live B o) : ∃ h, h ∈ B.test o i :=
  (mem_filter.mp hi).2

theorem model_data (g : Good B K) (x : Extra B K) :
    dataOK _ (concept I H) (family B) K := by
  refine ⟨?_,?_,?_,?_⟩
  · intro C hc
    obtain ⟨o,_,rfl⟩ := mem_image.mp hc
    refine ⟨?_,one_sample g o,(live B o).image (pt B o),?_,?_,?_⟩
    · unfold sample
      rw [card_image_of_injective _ (pt_inj _ _),card_univ,← g.size]
      omega
    · exact image_mono _ (subset_univ _)
    · rw [card_image_of_injective _ (pt_inj _ _)]
      have := g.count o
      have hh : K < 2^K := Nat.lt_two_pow_self
      omega
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      obtain ⟨h,he⟩ := live_exists hi
      exact ⟨rep h,⟨h,rfl⟩,owner_pt g o i h he⟩
  · rintro u ⟨h,rfl⟩
    obtain ⟨o,rfl⟩ := g.full h
    exact ⟨sample B o,mem_image_of_mem _ (mem_univ _),(ideal g o _).mpr rfl⟩
  · have sz : Fintype.card I ≤ Fintype.card (Fin (4^K)) := by
      rw [Fintype.card_fin,← g.size]; omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le sz
    refine ⟨fun y => f y.1,?_⟩
    intro C hc
    obtain ⟨o,_,rfl⟩ := mem_image.mp hc
    intro y hy z hz eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact congrArg (pt B o) (f.injective eq)
  · obtain ⟨m,U,V,hu,hv,p⟩ := x
    refine ⟨{y | y.1 = m},U.image rep,fun y => (V y.2).image rep,
      card_image_le.trans hu,?_,?_,?_⟩
    · intro u hu'
      obtain ⟨h,_,rfl⟩ := mem_image.mp hu'
      exact ⟨h,rfl⟩
    · intro y
      refine ⟨card_image_le.trans (hv _),?_⟩
      intro u hu'
      obtain ⟨h,_,rfl⟩ := mem_image.mp hu'
      exact ⟨h,rfl⟩
    · intro C hc
      obtain ⟨o,_,rfl⟩ := mem_image.mp hc
      obtain ⟨⟨h,hh,err⟩,T,ht,err'⟩ := p o
      refine ⟨pt B o m,mem_image_of_mem _ (mem_univ _),rfl,?_,
        ⟨rep h,mem_image_of_mem _ hh,owner_pt g o _ _ err⟩,
        T.image (pt B o),image_mono _ (subset_univ _),?_,?_⟩
      · intro y hy hy'
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        exact congrArg (pt B o) (show i = m from hy')
      · rw [card_image_of_injective _ (pt_inj _ _)]; exact ht
      · intro y hy
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
        obtain ⟨z,hz,hz'⟩ := err' i hi
        exact ⟨rep z,mem_image_of_mem _ hz,owner_pt g o _ _ hz'⟩

end

-- 25. The VC bound on groups of co-occurring tests
section

variable {Ω I H : Type} {K k M n d : ℕ} [Fintype Ω] [Fintype I] [Fintype H]
variable {B : Board Ω I H}


def groupLabel (x : groups (Point I H) (family B) K) (h : H) : Bool :=
  decide (∃ y ∈ x.val, rep h y = true)

theorem label_spec (x : groups (Point I H) (family B) K) (h : H) :
    groupLabel x h = true ↔ ∃ y ∈ x.val, rep h y = true := by
  unfold groupLabel
  exact decide_eq_true_iff

theorem group_col (x : groups (Point I H) (family B) K) :
    Column B K (groupLabel x) := by
  obtain ⟨C,hC,sub⟩ := x.property.2.2
  obtain ⟨o,_,rfl⟩ := mem_image.mp hC
  refine ⟨o,x.val.image Prod.fst,false,card_image_le.trans x.property.2.1,?_⟩
  intro h
  rw [ne_eq,Bool.not_eq_false,label_spec]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hy)
    exact ⟨i,mem_image_of_mem Prod.fst hy,(at_pt _ _ _ _).mp he⟩
  · rintro ⟨i,hi,he⟩
    have hmem : pt B o i ∈ x.val := by
      have h := mem_image_of_mem (pt B o) hi
      rwa [by_index sub] at h
    exact ⟨_,hmem,(at_pt _ _ _ _).mpr he⟩

theorem boolExt {u v : Bool} (e : u = true ↔ v = true) : u = v := by
  cases u <;> cases v <;> simp_all

theorem extend_bool {X J : Type} (i : J → X) (hi : Function.Injective i) (u : J → Bool) :
    ∃ f : X → Bool, ∀ j, f (i j) = u j := by
  let f := fun x => decide (∃ j, i j = x ∧ u j = true)
  refine ⟨f,fun j => boolExt ?_⟩
  unfold f
  rw [decide_eq_true_iff]
  exact ⟨fun ⟨l,hl,he⟩ => (hi hl) ▸ he,fun h => ⟨j,rfl,h⟩⟩

theorem model_vc {L m : ℕ} (small : Small B K m L) (size : L < 2^m) (md : m ≤ d) :
    vc (groups _ (family B) K) (lift _ (concept I H) (family B) K) d := by
  intro D sh
  by_contra! hd
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (↥D) by rw [Fintype.card_fin,Fintype.card_coe]; omega)
  let a := fun j => (i j).val
  have inj : Function.Injective a := fun _ _ e => i.injective (Subtype.ext e)
  let F := fun j => groupLabel (a j)
  have all : patterns F = univ := by
    apply eq_univ_of_forall
    intro u
    obtain ⟨f,hf⟩ := extend_bool a inj u
    obtain ⟨t,⟨_,⟨h,rfl⟩,ht⟩,ok⟩ := sh f
    refine patterns_iff.mpr ⟨h,?_⟩
    funext j
    change groupLabel (a j) h = u j
    rw [← hf j,← ok (a j) (i j).property]
    exact boolExt ((label_spec _ _).trans (ht _).symm)
  have low := small F (fun j => group_col (a j))
  rw [all,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at low
  exact size.not_ge low

end

-- 26. The final bound over menu entries and slot sets
section

variable {Ω I H : Type} {K k M n d : ℕ} [Fintype Ω] [Fintype I] [Fintype H]
variable {B : Board Ω I H}


def limit (K M : ℕ) := 2^(4^K)*M+1

theorem labels_same {X : Type} {menu : Finset X → Finset (X → Bool)}
    (idx : ∀ D, ↥(menu D) ↪ Fin M)
    {D E : Finset X} {x y : X → Bool} (hx : x ∈ menu D) (hy : y ∈ menu E)
    (eq : D = E) (he : idx D ⟨x,hx⟩ = idx E ⟨y,hy⟩) : x = y := by
  subst E
  exact congrArg Subtype.val ((idx D).injective he)

theorem bounded_color {Ω C : Type} [Fintype Ω] [Nonempty Ω] [Fintype C] [DecidableEq C]
    {N : ℕ} (f : Ω → C) (h : Fintype.card C < N)
    (cost : ∀ t, N*(univ.filter (fun o => f o = t)).card ≤ Fintype.card Ω) : False := by
  have eq : (univ : Finset Ω).card = ∑ t, (univ.filter fun o => f o = t).card :=
    card_eq_sum_card_fiberwise (f:=f) (fun _ _ => mem_univ _)
  rw [card_univ] at eq
  have bound := sum_le_sum (s:=univ) (fun t _ => cost t)
  rw [← Finset.mul_sum,← eq,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at bound
  exact (Nat.mul_lt_mul_of_pos_right h Fintype.card_pos).not_ge bound

theorem escape [Nonempty Ω] (g : Good B K) (hard : Blind B K (limit K M))
    (menu : Finset (Point I H) → Finset (Point I H → Bool))
    (hmenu : ∀ D, (menu D).card ≤ M) :
    ∃ o, ∀ J : Finset I, J.card < K → rep (B.goal o) ∉ menu (J.image (pt B o)) := by
  by_contra! h
  choose J hj hit using h
  let idx : ∀ D, ↥(menu D) ↪ Fin M := fun D => Classical.choice
    (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,Fintype.card_fin]; exact hmenu D))
  let D := fun o => (J o).image (pt B o)
  let f : Ω → Finset I × Fin M := fun o => (J o,idx (D o) ⟨rep (B.goal o),hit o⟩)
  have cnt : Fintype.card (Finset I × Fin M) < limit K M := by
    rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin]
    have hs := g.size
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  apply bounded_color f cnt
  rintro ⟨S,j⟩
  let E := univ.filter fun o => f o = (S,j)
  by_cases he : E.Nonempty
  · obtain ⟨x,hx⟩ := he
    have eq (o) (ho : o ∈ E) : J o = S ∧ idx (D o) ⟨rep (B.goal o),hit o⟩ = j :=
      Prod.mk.inj (mem_filter.mp ho).2
    have hs : S.card < K := by rw [← (eq x hx).1]; exact hj _
    refine hard S hs E ?_
    intro o ho p hp ht
    have same : D o = D p := by
      unfold D
      rw [(eq o ho).1,(eq p hp).1]
      apply image_congr
      intro i hi
      exact Prod.ext rfl (ht i hi)
    exact represent_goal g (labels_same idx (hit o) (hit p) same ((eq o ho).2.trans (eq p hp).2.symm))
  · change limit K M * E.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp he]
    simp

theorem model_menu [Nonempty Ω] (g : Good B K) (hard : Blind B K (limit K M)) :
    hides _ (concept I H) (family B) K M := by
  intro menu hm
  obtain ⟨o,ho⟩ := escape g hard menu hm
  refine ⟨sample B o,mem_image_of_mem _ (mem_univ _),rep (B.goal o),⟨_,rfl⟩,
    (ideal g o _).mpr rfl,?_⟩
  intro D sub hd
  have hh := ho (D.image Prod.fst) (lt_of_le_of_lt card_image_le hd)
  rwa [by_index sub] at hh

end

end HsVoteLists
end

theorem HsVoteLists.buildFamily : (
by
  classical
  let one (Y : Type) (H : Set (Y → Bool)) (B : Finset Y) : Prop :=
    (∃! t : Y → Bool, t ∈ H ∧ ∀ y ∈ B, t y = false) ∧
    (∀ u ∈ H, ∀ y ∈ B, ∀ z ∈ B, u y = true → u z = true → y = z)
  let owns (Y : Type) (B : Finset Y) (y : Y) (u : Y → Bool) : Prop :=
    u y = true ∧ ∀ z ∈ B, z ≠ y → u z = false
  let dataOK (Y : Type) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)) (k : ℕ) : Prop :=
    (∀ B ∈ Bs, B.card = (4^k-1)/3 ∧ one Y H B ∧
      ∃ F ⊆ B, k ≤ F.card ∧ ∀ y ∈ F, ∃ u ∈ H, owns Y B y u) ∧
    (∀ u ∈ H, ∃ B ∈ Bs, ∀ y ∈ B, u y = false) ∧
    (∃ slot : Y → Fin (4^k), ∀ B ∈ Bs, Set.InjOn slot ↑B) ∧
    (∃ (mark : Set Y) (backup : Finset (Y → Bool)) (V : Y → Finset (Y → Bool)),
      backup.card ≤ 2 ∧ (∀ u ∈ backup, u ∈ H) ∧
      (∀ x, (V x).card ≤ k^3 ∧ ∀ u ∈ V x, u ∈ H) ∧
      ∀ B ∈ Bs, ∃ x ∈ B, x ∈ mark ∧ (∀ y ∈ B, y ∈ mark → y = x) ∧
        (∃ u ∈ backup, owns Y B x u) ∧
        ∃ D ⊆ B, k^3 ≤ D.card ∧ ∀ y ∈ D, ∃ u ∈ V x, owns Y B y u)
  let groups (Y : Type) (Bs : Finset (Finset Y)) (k : ℕ) :=
    {A : Finset Y // A.Nonempty ∧ A.card ≤ k ∧ ∃ B ∈ Bs, A ⊆ B}
  let lift (Y : Type) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)) (k : ℕ) :
      Set (groups Y Bs k → Bool) :=
    {g | ∃ u ∈ H, ∀ A, g A = true ↔ ∃ y ∈ A.val, u y = true}
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let hides (Y : Type) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)) (k M : ℕ) : Prop :=
    ∀ menu : Finset Y → Finset (Y → Bool), (∀ D, (menu D).card ≤ M) →
      ∃ B ∈ Bs, ∃ t ∈ H, (∀ y ∈ B, t y = false) ∧ ∀ D ⊆ B, D.card < k → t ∉ menu D
  exact ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ M : ℕ, 1 ≤ M →
    let k : ℕ := 2^(d/50)
    ∃ (Y : Type) (_ : Fintype Y) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)),
      dataOK Y H Bs k ∧ vc (groups Y Bs k) (lift Y H Bs k) d ∧ hides Y H Bs k M
) := by
  classical
  refine ⟨25600,?_⟩
  intro d hd M _
  let n := d / 100
  let K := 2^(d/50)
  have hn : 256 ≤ n := by unfold n; omega
  have hk : 257 ≤ K := by
    have h : 257 ≤ 2^9 := by decide
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have high : K ≤ 2 * 2^(2*n) := by
    rw [mul_comm,← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    unfold n; omega
  obtain ⟨Ω,I,H,fΩ,hΩ,fI,fH,B,g,hard,small,extra⟩ :=
    HsVoteLists.construct K n hk K (HsVoteLists.limit K M) le_rfl
  refine ⟨HsVoteLists.Point I H,inferInstance,HsVoteLists.concept I H,HsVoteLists.family B,
    HsVoteLists.model_data g (extra rfl),?_,HsVoteLists.model_menu g hard⟩
  exact HsVoteLists.model_vc small
    (HsVoteLists.fits_budget K n (by omega) high hn) (by unfold n; omega)

open HsVoteLists Finset
open scoped Classical
noncomputable section
namespace HsVotePacking

section



def seats (d : ℕ) := 4*2^(d/100)

theorem room (a b d : ℕ) (hd : 100*(256+a+b+1) ≤ d) :
    b*d + seats d + (a*d+1)*(seats d+1) < 2^(d/50) := by
  let n := d/100
  let z : ℕ := 2^n
  let u := 100*n+1
  have hn : 256+a+b+1 ≤ n := by unfold n; omega
  have hu : 20 ≤ u := by unfold u; omega
  have h₁ : 20 * (a+b+1) ≤ u * u :=
    Nat.mul_le_mul hu (by unfold u; omega)
  have h₂ : d+1 ≤ 2*u := by unfold u n; omega
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by decide)
  have cost : 10*(a+b+1)*(d+1) < z := by
    calc
      _ ≤ 10*(a+b+1)*(2*u) := Nat.mul_le_mul_left _ h₂
      _ = (20*(a+b+1))*u := by ring
      _ ≤ (u*u)*u := Nat.mul_le_mul_right _ h₁
      _ = u^3 := by ring
      _ < u^9 := Nat.pow_lt_pow_right (by omega) (by decide)
      _ ≤ z := polynomial_budget n (by omega)
  have zz : z*z ≤ 2^(d/50) := by
    unfold z
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold n; omega)
  have hd' : b*d ≤ b*d*z := Nat.le_mul_of_pos_right _ hz
  have ha' : a*d ≤ a*d*z := Nat.le_mul_of_pos_right _ hz
  change b*d + 4*z + (a*d+1)*(4*z+1) < _
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right cost hz) zz)
  nlinarith

variable {Y : Type} [Fintype Y] {H : Set (Y → Bool)} {Bs : Finset (Finset Y)} {k r : ℕ}

abbrev Gr (Bs : Finset (Finset Y)) (k : ℕ) := groups Y Bs k

instance finiteGroups (Bs : Finset (Finset Y)) (k : ℕ) : Fintype (Gr Bs k) := by
  unfold Gr groups
  infer_instance

def scopeOf (Bs : Finset (Finset Y)) (k : ℕ) (E : Finset Y) : Finset (Gr Bs k) :=
  univ.filter (fun x => x.val ⊆ E)

theorem scope_size (Bs : Finset (Finset Y)) (k : ℕ) (E : Finset Y) :
    (scopeOf Bs k E).card ≤ 2^E.card := by
  rw [← card_powerset]
  exact card_le_card_of_injOn (fun x : Gr Bs k => x.val) (fun x h => mem_powerset.mpr (show x.val ⊆ E from (mem_filter.mp (show x ∈ scopeOf Bs k E from h)).2))
    (fun _ _ _ _ h => Subtype.ext h)

def pick (H : Set (Y → Bool)) (g : Gr Bs k → Bool) : Y → Bool :=
  if e : g ∈ lift _ H Bs k then Classical.choose e else fun _ => false

theorem pick_spec {g : Gr Bs k → Bool} (hg : g ∈ lift _ H Bs k) :
    pick H g ∈ H ∧ ∀ x, g x = true ↔ ∃ y ∈ x.val, pick H g y = true := by
  rw [pick,dif_pos hg]
  exact Classical.choose_spec hg

def prediction (Bs : Finset (Finset Y)) (k : ℕ) (u : Y → Bool) : Gr Bs k → Bool :=
  fun x => decide (∃ y ∈ x.val, u y = true)

theorem predicted (Bs : Finset (Finset Y)) (k : ℕ) {u : Y → Bool} (hu : u ∈ H) :
    prediction Bs k u ∈ lift _ H Bs k :=
  ⟨u,hu,fun _ => decide_eq_true_iff⟩

def cap (k : ℕ) := 2^(2^k) * 2^(2^k)

end

section


variable {Y : Type} [Fintype Y] {H : Set (Y → Bool)} {Bs : Finset (Finset Y)} {k r : ℕ}

def Evades (B : Finset Y)
    (R : Finset (Gr Bs k) → Finset (Gr Bs k) → Gr Bs k → Bool) : Prop :=
  ∀ D : Finset (Gr Bs k), (∀ x ∈ D, x.val ⊆ B) → (D.biUnion (fun x => x.val)).card < k →
  ∀ P ⊆ D, R D P ∈ lift _ H Bs k → ∃ y ∈ B, pick H (R D P) y = true

theorem evade (ok : dataOK Y H Bs k) (hd : hides Y H Bs k (cap k))
    (R : Finset (Gr Bs k) → Finset (Gr Bs k) → Gr Bs k → Bool) :
    ∃ B ∈ Bs, ∃ t ∈ H, (∀ y ∈ B, t y = false) ∧ Evades (H:=H) B R := by
  let menu := fun E : Finset Y =>
    let S := (scopeOf Bs k E).powerset
    if E.card < k then (S ×ˢ S).image (fun v => pick H (R v.1 v.2)) else ∅
  have small (E : Finset Y) : (menu E).card ≤ cap k := by
    dsimp only [menu]
    split
    · next he =>
      refine card_image_le.trans ?_
      rw [card_product,card_powerset]
      have h₁ := (scope_size Bs k E).trans (Nat.pow_le_pow_right (by decide) he.le)
      have h₂ := Nat.pow_le_pow_right (show 0 < 2 by decide) h₁
      exact Nat.mul_le_mul h₂ h₂
    · simp
  obtain ⟨B,hB,t,ht,hz,miss⟩ := hd menu small
  refine ⟨B,hB,t,ht,hz,?_⟩
  intro D hD hC P hP hg
  let E := D.biUnion (fun x => x.val)
  have sub : E ⊆ B := by
    intro y hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    exact hD x hx hy
  have inside : D ⊆ scopeOf Bs k E := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩⟩
  have different : pick H (R D P) ≠ t := by
    intro eq
    apply miss E sub hC
    dsimp only [menu]
    rw [ite_eq_left (show E.card < k from hC)]
    exact mem_image.mpr ⟨(D,P),mem_product.mpr ⟨mem_powerset.mpr inside,
      mem_powerset.mpr (hP.trans inside)⟩,eq⟩
  have uniq := (ok.1 B hB).2.1.1
  by_contra! no
  apply different
  exact uniq.unique ⟨(pick_spec hg).1,fun y hy => by simpa using no y hy⟩ ⟨ht,hz⟩

def tagSet (Bs : Finset (Finset Y)) (k : ℕ) (B : Finset Y) (r : ℕ) :
    Finset (Gr Bs k × Bool) :=
  (univ.filter fun x : Gr Bs k => x.val ⊆ B ∧ x.val.card ≤ r+1).image fun x => (x,false)

theorem tag_iff {B : Finset Y} {x : Gr Bs k} {b : Bool} :
    (x,b) ∈ tagSet Bs k B r ↔ x.val ⊆ B ∧ x.val.card ≤ r+1 ∧ b = false := by
  simp [tagSet,and_assoc,eq_comm]

theorem tag_correct {B : Finset Y} {t : Y → Bool} (hz : ∀ y ∈ B, t y = false)
    {x : Gr Bs k} {b : Bool} (h : (x,b) ∈ tagSet Bs k B r) : prediction Bs k t x = b := by
  obtain ⟨sub,_,rfl⟩ := tag_iff.mp h
  suffices prediction Bs k t x ≠ true by cases e : prediction Bs k t x <;> simp_all
  intro he
  obtain ⟨y,hy,ht⟩ := of_decide_eq_true he
  rw [hz _ (sub hy)] at ht
  contradiction

end

section


variable {Y : Type} [Fintype Y] {H : Set (Y → Bool)} {Bs : Finset (Finset Y)} {k r : ℕ}

theorem support_union {B : Finset Y} {D : Finset (Gr Bs k)}
    (good : ∀ x ∈ D, x.val ⊆ B ∧ x.val.card ≤ r+1) (size : D.card*(r+1) < k) :
    (∀ x ∈ D, x.val ⊆ B) ∧ (D.biUnion (fun x => x.val)).card < k := by
  refine ⟨fun x hx => (good x hx).1,lt_of_le_of_lt (card_biUnion_le.trans ?_) size⟩
  exact (sum_le_sum fun x hx => (good x hx).2).trans (by simp)

theorem small_support {V : Type} {s : Finset V} (w : V → ℝ)
    (pos : ∀ v ∈ s, 0 ≤ w v) (mass : (∑ v ∈ s, w v) = 1)
    {B : Finset Y} {pred : V → Gr Bs k → Bool}
    (hit : ∀ v ∈ s, 0 < w v → ∃ y ∈ B, ∀ x : Gr Bs k, y ∈ x.val → pred v x = true)
    (hs : ((s.filter fun v => 0 < w v).image pred).card < r) :
    ∃ A : Finset Y, A ⊆ B ∧ A.Nonempty ∧ A.card < r ∧
      ∀ x : Gr Bs k, A ⊆ x.val → (∑ v ∈ s, if pred v x = false then w v else 0) = 0 := by
  let T := (s.filter fun v => 0 < w v).image pred
  have exists_y (f : ↥T) : ∃ y ∈ B, ∀ x : Gr Bs k, y ∈ x.val → f.val x = true := by
    obtain ⟨v,hv,eq⟩ := mem_image.mp f.property
    rw [← eq]
    exact hit v (mem_filter.mp hv).1 (mem_filter.mp hv).2
  choose y hy hp using exists_y
  have ne : T.Nonempty := by
    by_contra hn
    have z : (∑ v ∈ s, w v) = 0 := by
      apply sum_eq_zero
      intro v hv
      exact le_antisymm (le_of_not_gt fun h => hn ⟨pred v,mem_image_of_mem _
        (mem_filter.mpr ⟨hv,h⟩)⟩) (pos v hv)
    exact zero_ne_one (z.symm.trans mass)
  obtain ⟨f,hf⟩ := ne
  refine ⟨univ.image y,?_,⟨_,mem_image_of_mem y (mem_univ ⟨f,hf⟩)⟩,?_,?_⟩
  · exact image_subset_iff.mpr fun i _ => hy i
  · apply lt_of_le_of_lt card_image_le
    rw [card_univ,Fintype.card_coe]; exact hs
  · intro x hx
    apply sum_eq_zero
    intro v hv
    by_cases h : 0 < w v
    · let i : ↥T := ⟨pred v,mem_image_of_mem _ (mem_filter.mpr ⟨hv,h⟩)⟩
      have he : pred v x = true := hp i x (hx (mem_image_of_mem _ (mem_univ i)))
      simp [he]
    · have he := le_antisymm (le_of_not_gt h) (pos v hv)
      simp [he]

theorem choose_hit {B : Finset Y} {g : Gr Bs k → Bool} (hg : g ∈ lift _ H Bs k)
    (h : ∃ y ∈ B, pick H g y = true) :
    ∃ y ∈ B, ∀ x : Gr Bs k, y ∈ x.val → g x = true := by
  obtain ⟨y,hy,he⟩ := h
  exact ⟨y,hy,fun x hx => ((pick_spec hg).2 x).mpr ⟨y,hx,he⟩⟩

end

section


variable {Y : Type} [Fintype Y] {H : Set (Y → Bool)} {Bs : Finset (Finset Y)} {k r : ℕ}

def Star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
  ∀ p ∈ W, ∃ h ∈ G, (∀ x b, (x,b) ∈ K → h x = b) ∧
    (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2

theorem owns_false {B : Finset Y} {i : Y} {u : Y → Bool}
    (ho : owns _ B i u) (x : Gr Bs k) (hx : x.val ⊆ B) (hi : i ∉ x.val) :
    prediction Bs k u x = false := by
  have ne : ¬ ∃ y ∈ x.val, u y = true := by
    rintro ⟨y,hy,he⟩
    have h := ho.2 y (hx hy) (by rintro rfl; exact hi hy)
    rw [h] at he
    contradiction
  exact decide_eq_false ne

theorem enlarge {B A : Finset Y} {τ : ℕ} {K : Finset (Gr Bs k × Bool)}
    (ok : dataOK Y H Bs k) (hb : B ∈ Bs) (hk : K ⊆ tagSet Bs k B r)
    (sub : A ⊆ B) (sz : A.card < r) (room : τ + r + K.card*(r+1) < k) :
    ∃ W ⊆ tagSet Bs k B r, Star (lift _ H Bs k) K W ∧ τ < W.card ∧
      ∀ p ∈ W, A ⊆ p.1.val ∧ p.2 = false := by
  obtain ⟨F,hF,nF,wit⟩ := (ok.1 _ hb).2.2
  let U := K.biUnion fun p => p.1.val
  have bound : U.card ≤ K.card*(r+1) := by
    refine card_biUnion_le.trans ?_
    have lim : ∀ p ∈ K, p.1.val.card ≤ r+1 := by
      rintro ⟨x,b⟩ hp; exact (tag_iff.mp (hk hp)).2.1
    exact (sum_le_sum lim).trans (by simp)
  let D := F \ (A ∪ U)
  have hD : τ < D.card := by
    have hh := card_le_card (show F ⊆ D ∪ (A ∪ U) from by
      intro x hx
      by_cases h : x ∈ A ∪ U
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))
    have := hh.trans (card_union_le _ _)
    have := card_union_le A U
    omega
  have hx (i : ↥D) : i.val ∈ F ∧ i.val ∉ A ∧ i.val ∉ U := by
    obtain ⟨a,b⟩ := mem_sdiff.mp i.property
    exact ⟨a,fun h => b (mem_union_left _ h),fun h => b (mem_union_right _ h)⟩
  have part (i : ↥D) : insert i.val A ⊆ B := insert_subset (hF (hx i).1) sub
  have size (i : ↥D) : (insert i.val A).card ≤ r+1 := (card_insert_le _ _).trans (by omega)
  let x : ↥D → Gr Bs k := fun i => ⟨insert i.val A,insert_nonempty _ _,
    (size i).trans (by omega),B,hb,part i⟩
  let tag := fun i => (x i,false)
  have force (i j : ↥D) (hij : i.val ∈ (x j).val) : i = j := by
    exact Subtype.ext ((mem_insert.mp hij).resolve_right (hx i).2.1)
  have inj : Function.Injective tag := by
    intro i j h
    apply force
    rw [← (Prod.mk.inj h).1]
    exact mem_insert_self _ _
  refine ⟨univ.image tag,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact tag_iff.mpr ⟨part i,size i,rfl⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨u,hu,ho⟩ := wit i.val (hx i).1
    refine ⟨prediction Bs k u,predicted _ _ hu,?_,?_,?_⟩
    · intro y b hy
      obtain ⟨hs,_,rfl⟩ := tag_iff.mp (hk hy)
      exact owns_false ho y hs fun h => (hx i).2.2 (mem_biUnion.mpr ⟨(y,false),hy,h⟩)
    · intro q hq ne
      obtain ⟨j,_,rfl⟩ := mem_image.mp hq
      exact owns_false ho (x j) (part j) fun h => ne (congrArg tag (force _ _ h).symm)
    · have h : prediction Bs k u (x i) = true :=
        decide_eq_true (show ∃ y ∈ (x i).val, u y = true from ⟨i.val,mem_insert_self _ _,ho.1⟩)
      change prediction Bs k u (x i) ≠ false
      rw [h]; decide
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]; exact hD
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ⟨subset_insert _ _,rfl⟩

end

end HsVotePacking
end

open HsVotePacking

theorem Conjectures.SampleCompression.HsExponentialVoteSupport : (
by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ G, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  exact ∀ a b : ℕ, 1 ≤ a → ∃ d₀ : ℕ, ∀ d ≥ d₀,
    ∃ (X : Type) (_ : Fintype X) (G : Set (X → Bool)), vc X G d ∧
    ∀ L : Finset (X × Bool) → X → Bool, consistent G L →
      ∃ S, real X G S ∧ (∀ p ∈ S, p.2 = false) ∧
      ∀ K ⊆ S, K.card ≤ a*d → ∀ w : Finset (X × Bool) → ℝ,
        (∀ U ∈ K.powerset, 0 ≤ w U) → (∑ U ∈ K.powerset, w U) = 1 →
        (∀ W ⊆ S, star G K W → b*d < W.card →
          ∃ p ∈ W, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0) →
        ((K.powerset.filter (fun U => 0 < w U)).image L).card ≥ 4*2^(d/100)
) := by
  classical
  dsimp only
  intro a b _
  obtain ⟨d₀,build⟩ := HsVoteLists.buildFamily
  refine ⟨max d₀ (100*(256+a+b+1)),?_⟩
  intro d hd
  let k := 2^(d/50)
  let r := seats d
  have space : b*d + r + (a*d+1)*(r+1) < k := room a b d (le_trans (le_max_right _ _) hd)
  obtain ⟨Y,fy,H,Bs,ok,vc',hd'⟩ := build d (le_trans (le_max_left _ _) hd) (cap k)
    (by unfold cap; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  refine ⟨Gr Bs k,inferInstance,lift _ H Bs k,vc',?_⟩
  intro L hL
  let R := fun (D _ : Finset (Gr Bs k)) => L (D.image fun x => (x,false))
  obtain ⟨B,hB,t,ht,hz,hard⟩ := evade (Bs:=Bs) (k:=k) (H:=H) ok hd' R
  let S := tagSet Bs k B r
  refine ⟨S,⟨prediction Bs k t,predicted Bs k ht,fun x b h => tag_correct hz h⟩,?_,?_⟩
  · rintro ⟨x,b⟩ h; exact (tag_iff.mp h).2.2
  intro K hK hsize w pos mass avg
  have wide : b*d + r + K.card*(r+1) < k :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : K.card ≤ a*d+1)) _) space
  have hit (U) (hu : U ∈ K.powerset) (_ : 0 < w U) :
      ∃ y ∈ B, ∀ x : Gr Bs k, y ∈ x.val → L U x = true := by
    have sub := mem_powerset.mp hu
    have us := sub.trans hK
    have hg := (hL U ⟨prediction Bs k t,predicted Bs k ht,
      fun x b h => tag_correct hz (us h)⟩).1
    let D := U.image Prod.fst
    have okD (x) (hx : x ∈ D) : x.val ⊆ B ∧ x.val.card ≤ r+1 := by
      obtain ⟨⟨y,c⟩,hy,he⟩ := mem_image.mp hx
      change y = x at he
      subst y
      have p := tag_iff.mp (us hy)
      exact ⟨p.1,p.2.1⟩
    have dl : D.card * (r+1) < k := by
      have dc : D.card ≤ K.card := card_image_le.trans (card_le_card sub)
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ dc) (by omega)
    obtain ⟨sub',small⟩ := support_union okD dl
    have inv : R D ∅ = L U := by
      unfold R D
      congr 1
      ext p
      constructor
      · intro hp
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
        obtain ⟨⟨y,c⟩,hy,he⟩ := mem_image.mp hx
        change y = x at he
        subst y
        have z := (tag_iff.mp (us hy)).2.2
        subst c; exact hy
      · rcases p with ⟨x,c⟩
        intro hp
        have z := (tag_iff.mp (us hp)).2.2
        subst c
        exact mem_image.mpr ⟨x,mem_image_of_mem Prod.fst hp,rfl⟩
    apply choose_hit hg
    have hh := hard D sub' small ∅ (empty_subset _)
    rw [inv] at hh
    exact hh hg
  by_contra! few
  obtain ⟨A,hA,_,ha,kill⟩ := small_support (r:=r) (pred:=L) w pos mass hit few
  obtain ⟨W,sub,star,big,all⟩ := enlarge (k:=k) (Bs:=Bs) (H:=H) ok hB hK hA ha wide
  obtain ⟨p,hp,low⟩ := avg W sub star big
  obtain ⟨hi,hz⟩ := all p hp
  rw [hz,kill _ hi] at low
  norm_num at low
