import Conjectures.Goldbach.Ogp01Holomorphic.Direct
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book002Stickelberger
import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp01Holomorphic.Local00
import Conjectures.Goldbach.Ogp01Holomorphic.Local01
import Conjectures.Goldbach.Ogp01Holomorphic.Local02
import Conjectures.Goldbach.Ogp01Holomorphic.Local03
import Conjectures.Goldbach.Ogp01Holomorphic.Local04
import Conjectures.Goldbach.Ogp01Holomorphic.Local05
import Conjectures.Goldbach.Ogp01Holomorphic.Local06
import Conjectures.Goldbach.Ogp01Holomorphic.Local07
import Conjectures.Goldbach.Ogp01Holomorphic.Local08
import Conjectures.Goldbach.Ogp01Holomorphic.Local09
import Conjectures.Goldbach.Ogp01Holomorphic.Local10
import Conjectures.Goldbach.Ogp01Holomorphic.Local11
import Conjectures.Goldbach.Ogp01Holomorphic.Local12
import Conjectures.Goldbach.Ogp01Holomorphic.Local13
import Conjectures.Goldbach.Ogp01Holomorphic.Local14
import Conjectures.Goldbach.Ogp01Holomorphic.Local15
import Conjectures.Goldbach.Ogp01Holomorphic.Local16
import Conjectures.Goldbach.Ogp01Holomorphic.Local17
import Conjectures.Goldbach.Ogp01Holomorphic.Local18
import Conjectures.Goldbach.Ogp01Holomorphic.Local19
import Conjectures.Goldbach.Ogp01Holomorphic.Local20
import Conjectures.Goldbach.Ogp01Holomorphic.Local21
import Conjectures.Goldbach.Ogp01Holomorphic.Local22
import Conjectures.Goldbach.Ogp01Holomorphic.Local23
import Conjectures.Goldbach.Ogp01Holomorphic.Local24
import Conjectures.Goldbach.Ogp01Holomorphic.Local25
import Conjectures.Goldbach.Ogp01Holomorphic.Local26
import Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Lib.ClassField.Global.ArtinReciprocity
import Lib.ClassField.Places.DecompositionCompletion
import Lib.GaloisRep.Main.LocalConditions
import Lib.General.Geometry.GaloisCovers
import Lib.General.NumberTheory.ImaginaryQuadraticField
import Lib.PadicHodge.PeriodRings.Ainf
import Mathlib
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.NumberTheory.AddCharacter.Trace
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.ComputeDegree
import New.Main
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- Binary.Order
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
def inside (s : Finset (Fin w)) : Set (system Z w).V :=
  {z | (∃ b, z = gate Z w b) ∨ ∃ i ∈ s, ∃ c, z = slot Z w i c}
theorem nil_inside : inside Z w ∅ = insert (gate Z w false) {gate Z w true} := by
  ext z
  simp only [inside,Set.mem_setOf_eq,notMem_empty,false_and,exists_false,or_false,
    Bool.exists_bool,Set.mem_insert_iff,Set.mem_singleton_iff]
theorem slot_iff {s : Finset (Fin w)} (i : Fin w) (b : Option Bool) :
    slot Z w i b ∈ inside Z w s ↔ i ∈ s := by
  constructor
  · rintro (⟨a,h⟩ | ⟨j,h,c,g⟩)
    · cases h
    cases g
    exact h
  exact fun h => Or.inr ⟨i,h,b,rfl⟩
theorem flag_new (s : Finset (Fin w)) (b : Bool) : flag Z w b ∉ inside Z w s := by
  rintro (⟨a,h⟩ | ⟨j,h,c,g⟩)
  · cases h
  cases g
theorem inside_add (s : Finset (Fin w)) (i : Fin w) :
    inside Z w (insert i s) = insert (triple Z w i).x
      (insert (triple Z w i).y (insert (triple Z w i).t (inside Z w s))) := by
  ext z
  simp only [Set.mem_insert_iff]
  constructor
  · rintro (h|⟨j,h,b,e⟩)
    · exact Or.inr (Or.inr (Or.inr (.inl h)))
    rcases mem_insert.mp h with rfl|h
    · rcases b with _|(_|_)
      · exact Or.inr (Or.inr (.inl e))
      · exact Or.inl e
      exact Or.inr (Or.inl e)
    exact Or.inr (Or.inr (Or.inr (.inr ⟨j,h,b,e⟩)))
  rintro (h|h|h|h)
  · exact Or.inr ⟨i,mem_insert_self _ _,some false,h⟩
  · exact Or.inr ⟨i,mem_insert_self _ _,some true,h⟩
  · exact Or.inr ⟨i,mem_insert_self _ _,none,h⟩
  rcases h with h|⟨j,h,c,e⟩
  · exact Or.inl h
  exact Or.inr ⟨j,mem_insert_of_mem h,c,e⟩
theorem finish :
    insert (flag Z w false) (insert (flag Z w true) (inside Z w univ)) =
      OGP.Dw.Family.other (system Z w) := by
  ext z
  simp only [Set.mem_insert_iff]
  constructor
  · rintro (rfl|rfl|⟨b,rfl⟩|⟨i,_,b,rfl⟩) <;> intro h <;> cases h
  rintro h
  rcases z with _|(_|⟨⟨⟩,b⟩)
  · exact False.elim (h rfl)
  · rename_i g
    rcases g with a|⟨i,c⟩
    · exact Or.inr (Or.inr (.inl ⟨a,rfl⟩))
    exact Or.inr (Or.inr (.inr ⟨i,mem_univ _,c,rfl⟩))
  cases b
  · exact Or.inl rfl
  exact Or.inr (Or.inl rfl)
end GLPrime.DW.Binary
end
end
-- Binary.Stage
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
variable (D : Scale p) (s : Finset (Fin w))
abbrev Hall (Z : Chart) (w : ℕ) (D : Scale p) := Space D (gate Z w true) (gate Z w false)
def solved (T : Set (system Z w).V) (x : (system Z w).Store p) :=
  ∀ z ∈ T, action Z w D z x = 0
theorem solved_add (T : Set (system Z w).V) (z : (system Z w).V) (x : (system Z w).Store p) :
    solved Z w D (insert z T) x ↔ solved Z w D T x ∧ action Z w D z x = 0 := by
  constructor
  · exact fun h => ⟨fun i k => h i (Set.mem_insert_of_mem _ k),h _ (Set.mem_insert _ _)⟩
  rintro ⟨a,b⟩ j (h|h)
  · rw [h]; exact b
  exact a _ h
structure Stage (L : Hall Z w D) : Prop where
  eq : ∀ x, x ∈ L.V ↔ solved Z w D (inside Z w s) x
  unused : ∀ z, z ≠ none → z ∉ inside Z w s → Free L z
def beginSpace := start D (off Z w true) (off Z w false) (distinct Z w)
theorem begin_stage : Stage Z w D ∅ (beginSpace Z w D) := by
  constructor
  · intro x
    rw [nil_inside,solved_add]
    have e : solved Z w D {gate Z w true} x ↔ action Z w D (gate Z w true) x = 0 := by
      simp [solved]
    rw [e]
    rfl
  intro z n h
  exact start_free _ _ _ _ n (fun e => h (.inl ⟨_,e⟩)) (fun e => h (.inl ⟨_,e⟩))
variable {Z w D s} {L : Hall Z w D}
theorem Stage.loose (a : Stage Z w D s L) {i : Fin w} (n : i ∉ s) : (triple Z w i).Loose L :=
  ⟨a.unused _ (triple Z w i).t0 (mt (slot_iff Z w i none).mp n),
    a.unused _ (triple Z w i).y0 (mt (slot_iff Z w i (some true)).mp n),
    a.unused _ (triple Z w i).x0 (mt (slot_iff Z w i (some false)).mp n)⟩
def advance (L : Hall Z w D) (i : Fin w) : Hall Z w D :=
  (triple Z w i).addTrio L Z.A (fresh Z w i true) (fresh Z w i false)
theorem Stage.more (a : Stage Z w D s L) (i : Fin w) : Stage Z w D (insert i s) (advance L i) := by
  constructor
  · intro x
    rw [advance,Trio.mem_add,a.eq,inside_add,solved_add,solved_add,solved_add,and_assoc,and_assoc]
    rfl
  intro z k h
  rw [inside_add,Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_insert_iff] at h
  exact (triple Z w i).free_add L Z.A _ _ (a.unused z k (fun e => h (.inr (.inr (.inr e)))))
    ⟨fun e => h (.inr (.inr (.inl e))),fun e => h (.inr (.inl e)),fun e => h (.inl e)⟩
end GLPrime.DW.Binary
end
end
-- Binary.Rates
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] (D : Scale p) {r t d : ℕ}
def cost (Z : Chart) (r : ℕ) := (r+1)*Z.A.natDegree + ((r+1)+(r+1)*Z.cofactor.natDegree)
def budget (Z : Chart) (r : ℕ) :=
  (2*r+1) + (2*(3*cost Z r)+1) + Z.mark.price (r+1) (r+1)
theorem cost_all : r+1 ≤ cost Z r ∧ (r+1)*Z.A.natDegree ≤ cost Z r ∧
    r+1+(r+1)*Z.cofactor.natDegree ≤ cost Z r := by unfold cost; omega
structure Rates (Z : Chart) (p : ℕ) [Fact p.Prime] [Mesh p] (r t d : ℕ) : Prop where
  run : budget Z r ≤ t
  param : r*Z.R.natDegree ≤ pitch p
  needed : required p d Z.mark (r+1) (r+1) ≤ pitch p
  enough : pitch p ≤ d*t
def Lifts (S : Set (system Z w).V) (z : (system Z w).V) (r t : ℕ) :=
  ∀ x, solved Z w D S x → tameFine D r x →
    ∃ y, solved Z w D S y ∧ tameFine D t y ∧ action Z w D z y = x
variable {Z w D}
theorem widen {x : (system Z w).Store p} {s : ℕ} (b : tameFine D s x)
    (e : s ≤ t) : tameFine D t x := by
  obtain ⟨l,b⟩ := b
  exact ⟨l,normed_monoFine D b e le_rfl⟩
structure Chain (Z : Chart) (w : ℕ) (D : Scale p) (r t : ℕ)
    (pass : Set (system Z w).V → Prop) : Prop where
  start : pass ∅
  next : ∀ S z, z ∉ S → Lifts Z w D S z r t → pass S → pass (insert z S)
theorem start_chain {pass : Set (system Z w).V → Prop} (a : Rates Z p r t d)
    (u : Live p Z.R) (h : Chain Z w D r t pass) : pass (inside Z w ∅) := by
  have b := a.run
  unfold budget at b
  rw [nil_inside,show ({gate Z w true} : Set (system Z w).V) = insert (gate Z w true) ∅ by ext z; simp]
  apply h.next _ _ (by simpa using (distinct Z w).symm)
  · intro x e g
    have f := (solved_add Z w D _ _ _).mp e
    obtain ⟨y,o,s,k⟩ := OpenPart.open_second (off Z w true) (off Z w false) (distinct Z w)
      (x:=x) (D:=D) f.2 g
    exact ⟨y,(solved_add Z w D _ _ _).mpr ⟨by simp [solved],s⟩,widen o (by omega),k⟩
  apply h.next _ _ (Set.notMem_empty _) _ h.start
  intro x _ g
  obtain ⟨y,s,k⟩ := OpenPart.open_first (off Z w true) (off Z w false) (distinct Z w)
    (x:=x) (D:=D) u a.param g
  exact ⟨y,by simp [solved],widen s (by omega),k⟩
end GLPrime.DW.Binary
end
end
-- Binary.TripleChain
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] (D : Scale p) {r t d : ℕ}
variable {Z w D} {pass : Set (system Z w).V → Prop}
variable (a : Rates Z p r t d) (h : Chain Z w D r t pass)
include a h
theorem next_triple {s : Finset (Fin w)} {L : Hall Z w D} {i : Fin w}
    (k : Stage Z w D s L) (e : i ∉ s) (f : pass (inside Z w s)) : pass (inside Z w (insert i s)) := by
  let C := triple Z w i
  have o : C.Loose L := k.loose e
  have q := a.run
  unfold budget at q
  have b := cost_all (r:=r) Z
  have nt : C.t ∉ inside Z w s := mt (slot_iff Z w i none).mp e
  have ny : C.y ∉ insert C.t (inside Z w s) :=
    fun g => (Set.mem_insert_iff.mp g).elim C.ty.symm (mt (slot_iff Z w i (some true)).mp e)
  have nx : C.x ∉ insert C.y (insert C.t (inside Z w s)) := by
    simp only [Set.mem_insert_iff]
    rintro (j|j|j)
    · exact C.yx j.symm
    · exact C.tx j.symm
    exact e ((slot_iff Z w i (some false)).mp j)
  rw [inside_add]
  apply h.next _ _ nx
  · intro x l g
    obtain ⟨l,m⟩ := (solved_add Z w D _ _ _).mp l
    obtain ⟨l,n⟩ := (solved_add Z w D _ _ _).mp l
    let X : L.V := ⟨x,(k.eq x).mpr l⟩
    obtain ⟨z,v,u,t0,y0,x0⟩ := C.lift_x L (X:=X) (A:=Z.A) (B:=Z.cofactor)
      o Z.eq b.2.1 b.2.2 n m g
    refine ⟨z,?_,widen u (by omega),x0⟩
    exact (solved_add Z w D _ _ _).mpr
      ⟨(solved_add Z w D _ _ _).mpr ⟨(k.eq _).mp v,t0⟩,y0⟩
  apply h.next _ _ ny
  · intro x l g
    obtain ⟨l,n⟩ := (solved_add Z w D _ _ _).mp l
    let X : L.V := ⟨x,(k.eq x).mpr l⟩
    obtain ⟨z,v,u,t0,y0⟩ := C.lift_y L (X:=X) (A:=Z.A) o b.1 b.2.1 n g
    exact ⟨z,(solved_add Z w D _ _ _).mpr ⟨(k.eq _).mp v,t0⟩,widen u (by omega),y0⟩
  apply h.next _ _ nt _ f
  intro x l g
  let X : L.V := ⟨x,(k.eq x).mpr l⟩
  obtain ⟨z,v,u,t0⟩ := C.lift_t L (X:=X) o g
  exact ⟨z,(k.eq _).mp v,widen u (by omega),t0⟩
end GLPrime.DW.Binary
end
end
-- Binary.Eliminate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] (D : Scale p) {r t d : ℕ}
variable {Z w D} {pass : Set (system Z w).V → Prop}
variable (a : Rates Z p r t d) (h : Chain Z w D r t pass)
include a h
theorem elimination (u : Live p Z.R) : pass (OGP.Dw.Family.other (system Z w)) := by
  have grow (s : Finset (Fin w)) : ∃ L : Hall Z w D, Stage Z w D s L ∧ pass (inside Z w s) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,begin_stage _ _ _,start_chain a u h⟩
    | @insert i s n ih =>
      obtain ⟨L,k,f⟩ := ih
      exact ⟨_,k.more i,next_triple a h k n f⟩
  obtain ⟨L,c,b⟩ := grow univ
  have z : ∀ t, Free L (flag Z w t) := fun j => c.unused _ (mark_off _ _ j) (flag_new _ _ _ j)
  have q := a.run
  unfold budget at q
  have cost : Z.mark.price (r+1) (r+1) ≤ t := by omega
  have nt := flag_new Z w univ true
  have nf : flag Z w false ∉ insert (flag Z w true) (inside Z w univ) :=
    fun g => (Set.mem_insert_iff.mp g).elim (mark_ne Z w).symm (flag_new Z w univ false)
  rw [← finish]
  apply h.next _ _ nf
  · intro x j g
    obtain ⟨e,y⟩ := (solved_add _ _ _ _ _ _).mp j
    let X : L.V := ⟨x,(c.eq x).mpr e⟩
    obtain ⟨v,k,o,r,s⟩ := Marker.second L () z (x:=X) Z.regular cost a.needed a.enough y g
    exact ⟨v,(solved_add Z w D _ _ _).mpr ⟨(c.eq _).mp k,r⟩,o,s⟩
  apply h.next _ _ nt _ b
  intro x j g
  let X : L.V := ⟨x,(c.eq x).mpr j⟩
  obtain ⟨v,k,o,s⟩ := Marker.first L () z (x:=X) Z.regular cost g
  exact ⟨v,(c.eq _).mp k,o,s⟩
end GLPrime.DW.Binary
end
end
-- Phase.Seeds
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
abbrev Single := tokens Z.B ⊕ Unit ⊕ tokens Z.A ⊕ Unit ⊕ Unit
abbrev Labels := (Unit ⊕ tokens Z.R) ⊕ pairs Z.mark.P ⊕ (Fin w × Single Z)
def gatePower : Unit ⊕ tokens Z.R → (system Z w).Addr
  | .inl _ => atom (gate Z w true) 1
  | .inr j => atom none j.1.val + atom (gate Z w false) 1 + atom (gate Z w true) 1
def markPower (k j : ℕ) : (system Z w).Addr :=
  atom none j + atom (flag Z w false) k + atom (flag Z w true) 1
def simple (i : Fin w) : Single Z → (system Z w).Addr
  | .inl j => atom none j.1.val
  | .inr (.inl _) => atom (triple Z w i).x 1
  | .inr (.inr (.inl j)) => atom none j.1.val + atom (triple Z w i).y 1
  | .inr (.inr (.inr (.inl _))) => atom (triple Z w i).t 1
  | .inr (.inr (.inr (.inr _))) =>
      atom (triple Z w i).y 1 + atom (triple Z w i).x 1 + atom (triple Z w i).t 1
def exps : Labels Z w → (system Z w).Addr
  | .inl j => gatePower Z w j
  | .inr (.inl j) => markPower Z w j.1.val j.2.1.val
  | .inr (.inr (i,j)) => simple Z w i j
theorem pieces {M : Type} [AddCommMonoid M] (F : (system Z w).Addr → M) :
    (∑ j, F (exps Z w j)) =
      (∑ j, F (gatePower Z w j)) +
        ((∑ j : pairs Z.mark.P, F (markPower Z w j.1.val j.2.1.val)) +
          ∑ i, ∑ j, F (simple Z w i j)) := by
  rw [Fintype.sum_sum_type]
  apply congrArg ((∑ j, F (gatePower Z w j)) + ·)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl
theorem base_pieces {M : Type} [AddCommGroup M] (F : (system Z w).Addr → M) :
    (∑ j, F (gatePower Z w j)) =
    F (atom (gate Z w true) 1) +
      ∑ n ∈ range (Z.R.natDegree+1), Z.R.coeff n •
        F (atom none n + atom (gate Z w false) 1 + atom (gate Z w true) 1) := by
  rw [Fintype.sum_sum_type,Fintype.sum_unique]
  exact congrArg (F (atom (gate Z w true) 1) + ·) (token_sum Z.R Z.posR (fun n =>
    F (atom none n + atom (gate Z w false) 1 + atom (gate Z w true) 1)))
theorem simple_pieces {M : Type} [AddCommGroup M] (F : (system Z w).Addr → M) (i : Fin w) :
    (∑ j, F (simple Z w i j)) =
    (∑ n ∈ range (Z.B.natDegree+1), Z.B.coeff n • F (atom none n)) +
    (F (atom (triple Z w i).x 1) +
    ((∑ n ∈ range (Z.A.natDegree+1), Z.A.coeff n • F (atom none n + atom (triple Z w i).y 1)) +
    (F (atom (triple Z w i).t 1) +
      F (atom (triple Z w i).y 1 + atom (triple Z w i).x 1 + atom (triple Z w i).t 1)))) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_unique]
  rw [← token_sum Z.B Z.posB (fun n => F (atom none n)),
    ← token_sum Z.A Z.posA (fun n => F (atom none n + atom (triple Z w i).y 1))]
  rfl
end GLPrime.DW.Binary
end
end
-- Phase.Plan
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
def heightAll := ∑ j : Labels Z w, mass (exps Z w j)
theorem load_bound (j : Labels Z w) (u : ℕ) :
    load (fun _ => u) (exps Z w j) ≤ u*heightAll Z w := by
  rw [load,← Finset.mul_sum]
  exact Nat.mul_le_mul_left u (single_le_sum (f:=fun i => mass (exps Z w i))
    (fun _ _ => Nat.zero_le _) (mem_univ j))
class Plan (Z : Chart) (w : ℕ) where
  T : Tune
  ample : T.U*(mult T.p*heightAll Z w) ≤ T.L
abbrev setup [a : Plan Z w] : Spec where
  Axis := (system Z w).V
  Seed := Labels Z w
  axF := inferInstance
  axD := inferInstance
  sdF := inferInstance
  sdD := inferInstance
  home := exps Z w
  band _ := True
  T := a.T
  cost := fun j => (load_bound Z w j _).trans ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _
    (mult_pos a.T.p))).trans a.ample)
  stable _ _ := Iff.rfl
  close := by intros; exact Iff.rfl
  anchor := none
theorem light [a : Plan Z w] : Stretch.Light (setup Z w) := by
  intro j
  change (∑ i, a.T.U * (mult a.T.p * exps Z w j i)) ≤ a.T.L
  simp only [← Nat.mul_assoc]
  apply (load_bound Z w j (a.T.U * mult a.T.p)).trans
  rw [Nat.mul_assoc]
  exact a.ample
def fee := 2*(heightAll Z w+1)
def wide (p : ℕ) [Mesh p] := pitch p / (heightAll Z w+1)
structure Fit (Z : Chart) (w : ℕ) [a : Plan Z w] (p : ℕ) [Fact p.Prime] [Mesh p] : Prop where
  char : p = a.T.p
  size : pitch p = a.T.L
  costs : Rates Z p 2 (wide Z w p) (fee Z w)
theorem fit_plan (p : ℕ) [hp : Fact p.Prime] :
    ∃ a : Plan Z w, ∃ m : Mesh p, @Fit Z w a p hp m := by
  let n := budget Z 2 * (heightAll Z w+1) + required p (fee Z w) Z.mark (2+1) (2+1) +
    mult p*heightAll Z w + 2*Z.R.natDegree
  obtain ⟨T,e,g,b⟩ := Tune.large p hp.out n
  have u : T.U*(mult T.p*heightAll Z w) ≤ T.L := by
    rw [e]
    exact (Nat.mul_le_mul_left _ (show mult p*heightAll Z w ≤ n by unfold n;omega)).trans g
  letI a : Plan Z w := ⟨T,u⟩
  letI m : Mesh p := ⟨T.L,T.Lpos⟩
  change n ≤ pitch p at b
  have t : budget Z 2 ≤ wide Z w p :=
    (Nat.le_div_iff_mul_le (by omega : 0 < heightAll Z w+1)).mpr (le_trans (by unfold n; omega) b)
  refine ⟨a,m,e.symm,rfl,t,le_trans (by unfold n;omega) b,le_trans (by unfold n;omega) b,?_⟩
  have v := Nat.le_mul_of_pos_right (heightAll Z w+1) (by unfold budget at t;omega :
    0 < wide Z w p)
  have f := Nat.mod_lt (pitch p) (by omega : 0 < heightAll Z w+1)
  have z := Nat.div_add_mod (pitch p) (heightAll Z w+1)
  rw [fee,Nat.mul_assoc]
  unfold wide at *
  omega
end GLPrime.DW.Binary
end
end
-- Phase.Coordinates
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
variable [a : Plan Z w]
def room [Mesh p] (q : Fit Z w p) : Room (setup Z w) p where
  fine := ⟨q.char,q.size⟩
  light := light Z w
  a := wide Z w p
  alo := by
    have h := q.costs.run
    unfold budget at h
    omega
  price := by
    intro j
    apply (load_bound Z w j _).trans
    have l := Nat.div_mul_le_self (pitch p) (heightAll Z w+1)
    change wide Z w p * (heightAll Z w+1) ≤ _ at l
    rw [Nat.mul_succ] at l
    have := Nat.le_mul_of_pos_left (24*pitch p) hp.out.pos
    omega
abbrev Faces := (system Z w).V → Bool
def code (b : Faces Z w) (x : (system Z w).Addr) (i : (system Z w).V) : ℤ :=
  (x i:ℤ)+(if b i then 1 else 0)
def decodeAt (b : Faces Z w) (y : (system Z w).V → ℤ) (i : (system Z w).V) : ℕ :=
  (y i - if b i then 1 else 0).toNat
theorem valid (b : Faces Z w) (x : (system Z w).Addr) :
    core (setup Z w) b (code Z w b x) := by
  refine ⟨?_,trivial⟩
  intro i
  right
  unfold code
  split <;> omega
def point (b : Faces Z w) (x : (system Z w).Addr) : Tile (setup Z w) :=
  ⟨b,code Z w b x,valid Z w b x⟩
def loc (x : Tile (setup Z w)) := decodeAt Z w x.face x.pos
theorem loc_point (b : Faces Z w) (x : (system Z w).Addr) : loc Z w (point Z w b x) = x := by
  funext i
  change ((x i:ℤ)+(if b i then 1 else 0)-(if b i then 1 else 0)).toNat = _
  omega
theorem point_loc (x : Tile (setup Z w)) : point Z w x.face (loc Z w x) = x := by
  refine R45.Key.ext ?_ ?_
  · rfl
  funext i
  have h : (if x.face i then (1:ℤ) else 0) ≤ x.pos i := (x.valid.1 i).resolve_left (by simp)
  change (decodeAt Z w x.face x.pos i:ℤ) + (if x.face i then 1 else 0) = x.pos i
  rw [decodeAt]
  omega
end GLPrime.DW.Binary
end
end
-- Phase.Size
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
variable [a : Plan Z w]
theorem point_size (b : Faces Z w) (x : (system Z w).Addr) :
    mass x ≤ DW.cost (point Z w b x) ∧
      DW.cost (point Z w b x) ≤ 2*mass x + Fintype.card (system Z w).V := by
  change mass x ≤ ∑ v, (code Z w b x v).natAbs ∧
    (∑ v, (code Z w b x v).natAbs) ≤ _
  constructor
  · unfold mass
    apply sum_le_sum
    intro i _
    unfold code
    split <;> omega
  have h : 2*mass x + Fintype.card (system Z w).V = ∑ i, (2*x i+1) := by
    rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,smul_eq_mul,mul_one]
    rfl
  rw [h]
  apply sum_le_sum
  intro i _
  unfold code
  split <;> omega
theorem loc_cost (x : Tile (setup Z w)) : mass (loc Z w x) ≤ DW.cost x := by
  have h := (point_size Z w x.face (loc Z w x)).1
  rwa [point_loc] at h
def tableAt (x : Tile (setup Z w) → ℂ_[p]) (b : Faces Z w) (j : (system Z w).Addr) :=
  x (point Z w b j)
theorem read_point (x : Tile (setup Z w) → ℂ_[p]) (b : Faces Z w) (j : (system Z w).Addr) :
    R47.read x b (code Z w b j) = tableAt Z w x b j := R47.read_valid x (valid Z w b j)
end GLPrime.DW.Binary
end
end
-- Phase.Partial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
open R47
variable {f : Family}
def part (z : f.V) (x : f.Store p) (j m : f.Addr) :=
  (m z:ℂ_[p]) * x (j+(m-atom z 1))
theorem part_miss (z : f.V) (x : f.Store p) (j m : f.Addr) (h : m z = 0) :
    part z x j m = 0 := by rw [part,h,Nat.cast_zero,zero_mul]
theorem atom_add (z : f.V) (n : ℕ) : atom z (n+1) = atom z n + atom z 1 := by
  ext i
  by_cases a : i = z <;> simp [atom,a]
theorem part_one (z : f.V) (x : f.Store p) (j : f.Addr) :
    part z x j (atom z 1) = x j := by simp [part,atom]
theorem part_end (z : f.V) (x : f.Store p) (j m : f.Addr) (h : m z = 0) :
    part z x j (m+atom z 1) = x (j+m) := by
  rw [part,Pi.add_apply,h,zero_add,show atom z 1 z = 1 by simp [atom],Nat.cast_one,
    one_mul,add_tsub_cancel_right]
theorem add_unit (z : f.V) (j : f.Addr) : j + atom z 1 = bump z j := by
  funext i
  by_cases h : i = z
  · subst i; simp [atom]
  simp [atom,h,bump_else h]
theorem add_none (j : f.Addr) (n : ℕ) :
    j + atom none n = OGP.Dw.Family.advance j n := by
  funext i
  cases i <;> simp [atom]
theorem add_axis (z : f.V) (j : f.Addr) (n : ℕ) :
    j + atom z n = Function.update j z (j z+n) := by
  funext i
  by_cases h : i = z
  · subst i; simp [atom]
  simp [atom,h,Function.update_of_ne]
theorem part_perm (z : f.V) (x : f.Store p) (j m n : f.Addr) (h : m z = 0) (k : n z = 0) :
    part z x j (m+atom z 1+n) = x (j+(m+n)) := by
  rw [add_right_comm,part_end z _ _ _ (by rw [Pi.add_apply,h,k,zero_add])]
end GLPrime.DW.Binary
end
end
-- Phase.Shift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
variable [a : Plan Z w]
open R47
variable (b : Faces Z w) (j : (system Z w).Addr) {z : (system Z w).V}
theorem shove_code (h : b z = false) (m : (system Z w).Addr) (e : 0 < m z) :
    shove (code Z w b j) m = code Z w (setAt z true b) (j+(m-atom z 1)) := by
  funext i
  by_cases s : i = z
  · subst i
    simp only [shove,code,h,set_self,Pi.add_apply,Pi.sub_apply,atom,Bool.false_eq_true,ite_true,ite_false]
    omega
  simp only [shove,code,set_else s,Pi.add_apply,Pi.sub_apply,atom,ite_eq_right s,Nat.sub_zero,
    Nat.cast_add]
  ring
theorem drop_code (h : b z = false) (e : 0 < j z) :
    code Z w b j = code Z w (setAt z true b) (Function.update j z (j z-1)) := by
  funext i
  by_cases s : i = z
  · subst i
    simp only [code,h,set_self,Function.update_self,Bool.false_eq_true,ite_true,ite_false]
    omega
  rw [code,code,set_else s,Function.update_of_ne s]
variable (D : Scale p) (x : Tile (setup Z w) → ℂ_[p])
theorem leg_part (h : b z = false) (l : Labels Z w) :
    leg (exps Z w) z D.pi l (read x (setAt z true b)) (code Z w b j) =
      D.pi * part z (tableAt Z w x (setAt z true b)) j (exps Z w l) := by
  rw [leg,part]
  by_cases e : exps Z w l z = 0
  · rw [e,Nat.cast_zero,mul_zero,zero_mul,zero_mul,mul_zero]
  rw [shove_code Z w b j h _ (Nat.pos_of_ne_zero e),read_point,mul_assoc]
theorem flat_direct (h : b z = false) :
    direct (exps Z w) z D.pi (read x (setAt z true b)) (code Z w b j) =
      down p z (tableAt Z w x (setAt z true b)) j +
        D.pi * ∑ l, part z (tableAt Z w x (setAt z true b)) j (exps Z w l) := by
  rw [direct,Finset.mul_sum]
  congr 1
  · change _ = j z • tableAt Z w x _ (Function.update j z (j z-1))
    rw [show code Z w b j z = (j z:ℤ) by simp [code,h],Int.cast_natCast]
    by_cases e : j z = 0
    · rw [e,zero_smul,Nat.cast_zero,zero_mul]
    rw [drop_code Z w b j h (Nat.pos_of_ne_zero e),read_point,← Nat.cast_smul_eq_nsmul ℂ_[p],
      smul_eq_mul]
  exact sum_congr rfl (fun l _ => leg_part Z w b j D x h l)
end GLPrime.DW.Binary
end
end
-- PhaseDiff.Disjoint
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
variable (x : (system Z w).Store p) (j : (system Z w).Addr)
theorem gate_miss {z : (system Z w).V} (n : z ≠ none) (d : ∀ b, z ≠ gate Z w b) :
    ∑ l, part z x j (gatePower Z w l) = 0 := by
  apply sum_eq_zero
  intro l _
  apply part_miss
  cases l <;> simp [gatePower,atom,n,d]
theorem mark_miss {z : (system Z w).V} (n : z ≠ none) (d : ∀ b, z ≠ flag Z w b) :
    ∑ l : pairs Z.mark.P, part z x j (markPower Z w l.1.val l.2.1.val) = 0 := by
  apply sum_eq_zero
  intro l _
  apply part_miss
  simp [markPower,atom,n,d]
theorem single_miss {z : (system Z w).V} (n : z ≠ none) (i : Fin w) (d : (triple Z w i).out z) :
    ∑ l, part z x j (simple Z w i l) = 0 := by
  apply sum_eq_zero
  intro l _
  apply part_miss
  obtain ⟨a,b,c⟩ := d
  rcases l with _|_|_|_|_ <;> simp [simple,atom,n,a,b,c]
def partialAt (z : (system Z w).V) := ∑ l, part z x j (exps Z w l)
theorem at_gate (b : Bool) : partialAt Z w x j (gate Z w b) =
    ∑ l, part (gate Z w b) x j (gatePower Z w l) := by
  rw [partialAt,pieces,mark_miss Z w x j (off _ _ _) (fun c => by intro h; cases h)]
  have h (i : Fin w) : ∑ l, part (gate Z w b) x j (simple Z w i l) = 0 :=
    single_miss Z w x j (off _ _ _) i (fresh _ _ _ _)
  simp only [h,sum_const_zero,zero_add,add_zero]
theorem at_mark (b : Bool) : partialAt Z w x j (flag Z w b) =
    ∑ l : pairs Z.mark.P, part (flag Z w b) x j (markPower Z w l.1.val l.2.1.val) := by
  rw [partialAt,pieces,gate_miss Z w x j (mark_off _ _ _) (fun c => by intro h; cases h)]
  have h (i : Fin w) : ∑ l, part (flag Z w b) x j (simple Z w i l) = 0 :=
    single_miss Z w x j (mark_off _ _ _) i (by refine ⟨?_,?_,?_⟩ <;> intro h <;> cases h)
  simp only [h,sum_const_zero,zero_add,add_zero]
theorem at_slot (i : Fin w) (b : Option Bool) : partialAt Z w x j (slot Z w i b) =
    ∑ l, part (slot Z w i b) x j (simple Z w i l) := by
  have a : slot Z w i b ≠ none := by intro h;cases h
  rw [partialAt,pieces,gate_miss Z w x j a (fun c => by intro h; cases h),
    mark_miss Z w x j a (fun c => by intro h; cases h),zero_add,zero_add]
  refine sum_eq_single i (fun k _ h => single_miss Z w x j a _ ?_) (by simp)
  refine ⟨?_,?_,?_⟩ <;> intro u <;> cases u <;> exact h rfl
end GLPrime.DW.Binary
end
end
-- PhaseDiff.Gates
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
variable (x : (system Z w).Store p) (j : (system Z w).Addr)
theorem derivative_U :
    partialAt Z w x j (gate Z w true) =
    x j + multR (system Z w) p (step p (gate Z w false) x) j := by
  rw [at_gate,base_pieces,part_one,multR,plug_base]
  congr 1
  apply sum_congr rfl
  intro n _
  have h : (atom none n + atom (gate Z w false) 1 : (system Z w).Addr) (gate Z w true) = 0 := by
    simp [atom,off,distinct]
  rw [part_end _ _ _ _ h,← add_assoc,add_none,add_unit]
  rfl
theorem derivative_V :
    partialAt Z w x j (gate Z w false) =
    multR (system Z w) p (step p (gate Z w true) x) j := by
  rw [at_gate,base_pieces,part_miss _ _ _ _ (by simp [atom,(distinct Z w).symm]),
    zero_add,multR,plug_base]
  apply sum_congr rfl
  intro n _
  rw [part_perm _ _ _ _ _ (by simp [atom,off]) (by simp [atom,(distinct Z w).symm]),
    ← add_assoc,add_none,add_unit]
  rfl
variable (D : Scale p)
def law (z : (system Z w).V) :=
  down p z x j + D.pi * partialAt Z w x j z = action Z w D z x j
theorem law_gate (b : Bool) : law Z w x j D (gate Z w b) := by
  cases b
  · rw [law,derivative_V]; rfl
  rw [law,derivative_U]
  rfl
end GLPrime.DW.Binary
end
end
-- PhaseDiff.Blocks
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
variable (x : (system Z w).Store p) (j : (system Z w).Addr)
theorem part_atom_zero {z q : (system Z w).V} (h : z ≠ q) (n : ℕ) :
    part z x j (atom q n) = 0 := part_miss _ _ _ _ (by simp [atom,h])
theorem part_pair_zero {z q g : (system Z w).V} (h : z ≠ q) (a : z ≠ g) (n : ℕ) :
    part z x j (atom q n + atom g 1) = 0 := part_miss _ _ _ _ (by simp [atom,h,a])
theorem part3 (q g z : (system Z w).V) (a : z ≠ q) (b : z ≠ g) :
    part z x j (atom q 1 + atom g 1 + atom z 1) = step p q (step p g x) j := by
  rw [part_end _ _ _ _ (by simp [atom,a,b]),← add_assoc,add_unit,add_unit]
  rfl
variable (i : Fin w)
theorem tri_sum (b : Option Bool) (z : (system Z w).V) (e : z = slot Z w i b) :
    partialAt Z w x j z = ∑ l, part z x j (simple Z w i l) := by rw [e,at_slot]
theorem derivative_T :
    partialAt Z w x j (triple Z w i).t =
      x j + step p (triple Z w i).y (step p (triple Z w i).x x) j := by
  rw [tri_sum Z w x j i none (triple Z w i).t rfl,simple_pieces]
  simp only [part_atom_zero Z w x j (triple Z w i).t0,part_atom_zero Z w x j (triple Z w i).tx,
    part_pair_zero Z w x j (triple Z w i).t0 (triple Z w i).ty,part_one,smul_zero,sum_const_zero,zero_add]
  rw [part3 Z w x j _ _ _ (triple Z w i).ty (triple Z w i).tx]
theorem derivative_X :
    partialAt Z w x j (triple Z w i).x =
      x j + step p (triple Z w i).t (step p (triple Z w i).y x) j := by
  rw [tri_sum Z w x j i (some false) (triple Z w i).x rfl,simple_pieces]
  simp only [part_atom_zero Z w x j (triple Z w i).x0,part_atom_zero Z w x j (triple Z w i).tx.symm,
    part_pair_zero Z w x j (triple Z w i).x0 (triple Z w i).yx.symm,part_one,smul_zero,sum_const_zero,zero_add]
  rw [add_right_comm _ (atom (triple Z w i).x 1),part3 Z w x j _ _ _ (triple Z w i).yx.symm (triple Z w i).tx.symm,
    step_step (triple Z w i).y (triple Z w i).t]
theorem derivative_Y :
    partialAt Z w x j (triple Z w i).y =
      plug ((system Z w).baseS p) Z.A x j +
        step p (triple Z w i).t (step p (triple Z w i).x x) j := by
  rw [tri_sum Z w x j i (some true) (triple Z w i).y rfl,simple_pieces]
  simp only [part_atom_zero Z w x j (triple Z w i).y0,part_atom_zero Z w x j (triple Z w i).yx,
    part_atom_zero Z w x j (triple Z w i).ty.symm,smul_zero,sum_const_zero,zero_add]
  rw [add_comm (atom (triple Z w i).y 1) (atom (triple Z w i).x 1),add_right_comm _ (atom (triple Z w i).y 1),
    part3 Z w x j _ _ _ (triple Z w i).yx (triple Z w i).ty.symm,step_step (triple Z w i).x (triple Z w i).t,plug_base]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [part_end _ _ _ _ (by simp [atom,(triple Z w i).y0]),add_none]
theorem law_triple (D : Scale p) (b : Option Bool) : law Z w x j D (slot Z w i b) := by
  have a := derivative_T Z w x j i
  have c := derivative_X Z w x j i
  have d := derivative_Y Z w x j i
  simp only [triple] at a c d
  rcases b with _|(_|_)
  · rw [law,a]; rfl
  · rw [law,c]; rfl
  rw [law,d]
  rfl
end GLPrime.DW.Binary
end
end
-- PhaseDiff.Tag
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
variable (x : (system Z w).Store p) (j : (system Z w).Addr)
variable {f : Family}
theorem lift_pair (i : f.I) (j : f.Addr) (l k n : ℕ) :
    j + (atom none n + atom (ax i false) k + atom (ax i true) l) =
      OGP.Dw.Family.put i (j (ax i true)+l) (j (ax i false)+k) (OGP.Dw.Family.advance j n) := by
  rw [← add_assoc,← add_assoc,add_none,add_axis (ax i false),add_axis (ax i true),
    Function.update_of_ne (show ax i true ≠ ax i false by simp [ax]),advance_ax,advance_ax,
    Function.update_comm (show ax i false ≠ ax i true by simp [ax])]
  rfl
theorem mark_at (P : Bi) (l : ℕ) :
    op (plug ((system Z w).baseS p)) P (slice () x (j (flag Z w true)+l)) (j (flag Z w false)) j =
    evaluatePoly P (fun k n =>
      x (j+(atom none n + atom (flag Z w false) k + atom (flag Z w true) l))) := by
  rw [op_base]
  congr 1
  funext k n
  exact congrArg x (lift_pair (f:=system Z w) () j l k n).symm
theorem part_flag (b : Bool) : partialAt Z w x j (flag Z w b) =
    evaluatePoly Z.mark.P (fun d n => part (flag Z w b) x j (markPower Z w d n)) := by
  rw [at_mark]
  exact pair_sum Z.mark.P Z.posM (fun d n => part (flag Z w b) x j (markPower Z w d n))
theorem derivative_H :
    partialAt Z w x j (flag Z w true) =
      op (plug ((system Z w).baseS p)) Z.mark.P (slice () x (j (flag Z w true)))
        (j (flag Z w false)) j := by
  have h := mark_at Z w x j Z.mark.P 0
  rw [add_zero] at h
  rw [part_flag,h]
  congr 1
  funext k n
  rw [markPower,part_end _ _ _ _ (by simp [atom,mark_off,mark_ne])]
  simp [show atom (flag Z w true) 0 = 0 by ext; simp [atom]]
end GLPrime.DW.Binary
end
end
-- PhaseDiff.Derivative
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
variable (x : (system Z w).Store p) (j : (system Z w).Addr)
theorem part_Y (k n : ℕ) :
    part (flag Z w false) x j (markPower Z w k n) =
      (k:ℂ_[p]) * x (j+markPower Z w (k-1) n) := by
  cases k with
  | zero =>
    rw [part_miss _ _ _ _ (by simp [markPower,atom,mark_off,(mark_ne Z w).symm]),
      Nat.cast_zero,zero_mul]
  | succ k =>
    have s : markPower Z w (k+1) n = markPower Z w k n + atom (flag Z w false) 1 := by
      rw [markPower,markPower,atom_add,← add_assoc,add_right_comm _ (atom (flag Z w false) 1)]
    have e : markPower Z w (k+1) n (flag Z w false) = k+1 := by
      simp [markPower,atom,mark_off,(mark_ne Z w).symm]
    rw [part,e,s,add_tsub_cancel_right,Nat.add_sub_cancel]
theorem derivative_flag :
    partialAt Z w x j (flag Z w false) =
      op (plug ((system Z w).baseS p)) (derivative Z.mark.P) (slice () x (j (flag Z w true)+1))
        (j (flag Z w false)) j := by
  rw [part_flag,mark_at]
  simp only [part_Y]
  rw [eval_derivative Z.mark.P (fun k n => x (j+markPower Z w (k-1) n))]
  rfl
theorem law_mark (D : Scale p) (b : Bool) : law Z w x j D (flag Z w b) := by
  rw [law]
  have r : action Z w D (flag Z w b) x =
      assemble () (onPair D () b (slice () x)) := by cases b <;> rfl
  rw [r]
  change _ = (blockOp D ((system Z w).baseS p) Z.mark.P Z.mark.odd b (OGP.Dw.Family.slice () x)) (j (flag Z w true)) (j (flag Z w false)) j
  have a := Z.regular
  cases b with
  | true =>
    rw [block_true,DU,a,if_neg (by decide),derivative_H]
    simp only [Pi.add_apply,Pi.smul_apply,OGP.Dw.Family.slice,pull_at]
    erw [down_j (f:=system Z w) () j]
    rfl
  | false =>
    rw [block_false,DY,OGP.Dw.Rows.second,derivative_flag]
    simp only [Pi.add_apply,Pi.smul_apply,Q_at,OGP.Dw.Family.slice,pull_at]
    erw [down_k (f:=system Z w) () j]
    rfl
theorem laws (D : Scale p) (z : (system Z w).V) (h : z ≠ none) : law Z w x j D z := by
  rcases z with _|(_|⟨⟨⟩,b⟩)
  · exact (h rfl).elim
  · rename_i g
    rcases g with b|⟨i,b⟩
    · exact law_gate _ _ _ _ _ b
    exact law_triple _ _ _ _ i _ b
  exact law_mark _ _ _ _ _ b
end GLPrime.DW.Binary
end
end
-- ChartTwo.Table
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
variable [a : Plan Z w]
open R47 R51
variable [Mesh p] (D : Scale p)
abbrev Surface (p : ℕ) [Mesh p] :=
  R45.ChartFine p (core (setup Z w)) (exps Z w)
def arrays (C : Surface Z w p) (x : Board (setup Z w) p) (b : Faces Z w) :
    (system Z w).Store p := tableAt Z w ((C.space D).get x) b
theorem arrays_ext (C : Surface Z w p) {x y : Board (setup Z w) p}
    (h : ∀ b, arrays Z w D C x b = arrays Z w D C y b) : x = y := by
  apply (C.space D).ext
  intro i
  have e := congrFun (h i.face) (loc Z w i)
  rw [arrays,arrays,tableAt,tableAt,point_loc] at e
  exact e
theorem arrays_zero (C : Surface Z w p) (b : Faces Z w) : arrays Z w D C 0 b = 0 := by
  funext j
  erw [arrays,tableAt,Weight.get]
  change _ * 0 = 0
  rw [mul_zero]
theorem arrays_mask (C : Surface Z w p) (x : Board (setup Z w) p)
    (B : Faces Z w → Prop) :
    R50.Marked B x ↔ ∀ b, ¬ B b → arrays Z w D C x b = 0 := by
  constructor
  · intro v b t
    funext j
    have r : x (point Z w b j) = 0 := by
      by_contra d
      exact t (v _ d)
    exact (R49.row_zero _ _ _).mpr r
  intro v y h
  by_contra e
  have q := congrFun (v y.face e) (loc Z w y)
  rw [arrays,tableAt,point_loc] at q
  exact h ((R49.row_zero _ _ _).mp q)
end GLPrime.DW.Binary
end
end
-- ChartTwo.Bounds
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
variable [a : Plan Z w]
open R47 R51
variable [Mesh p] (D : Scale p)
variable (q : Fit Z w p)
theorem fine_tame (x : Board (setup Z w) p) (b : Faces Z w) :
    tameFine D 2 (arrays Z w D (curveChart (room Z w q).fine) x b) := by
  obtain ⟨n,l⟩ := pow_unbounded_of_one_lt ‖x‖ (base_largeFine D)
  refine ⟨Fintype.card (system Z w).V + n,fun j => ?_⟩
  have k := (fineW D (room Z w q)).size x (point Z w b j)
  erw [fine_norm D (room Z w q) (point Z w b j)] at k
  apply (k.trans (mul_le_mul_of_nonneg_left l.le (pow_nonneg (base_posFine _).le _))).trans
  rw [← pow_add]
  apply pow_le_pow_right₀ (base_largeFine D).le
  have v := (point_size Z w b j).2
  omega
theorem tame_board {X : Faces Z w → (system Z w).Store p}
    (h : ∀ b, tameFine D (wide Z w p) (X b)) :
    ∃ y : Board (setup Z w) p, ∀ b, arrays Z w D (loose (room Z w q)) y b = X b := by
  choose n e using h
  let B := baseFine D^(∑ b, n b)
  let Y (v : Tile (setup Z w)) := X v.face (loc Z w v)
  have k (v : Tile (setup Z w)) :
      ‖Y v‖ ≤ ‖(wideW D (room Z w q)).val v‖ * B := by
    erw [wide_norm]
    apply (e v.face (loc Z w v)).trans
    unfold B
    rw [← pow_add]
    apply pow_le_pow_right₀ (base_largeFine D).le
    have h₀ := Nat.mul_le_mul_left (wide Z w p) (loc_cost Z w v)
    have d : n v.face ≤ ∑ b, n b := single_le_sum (f:=n) (fun _ _ => Nat.zero_le _)
      (mem_univ (α:=Faces Z w) v.face)
    change _ ≤ wide Z w p * _ + _
    omega
  let y := (wideW D (room Z w q)).build Y (B:=B) k
  refine ⟨y,fun b => ?_⟩
  change tableAt Z w ((wideW D (room Z w q)).get y) b = _
  rw [show (wideW D (room Z w q)).get y = _ from Weight.build_get _ _ k]
  funext j
  change X b (loc Z w (point Z w b j)) = _
  rw [loc_point]
end GLPrime.DW.Binary
end
end
-- ChartTwo.Differ
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
variable [a : Plan Z w]
open R47 R51
variable [Mesh p] (D : Scale p)
variable (C : Surface Z w p) {v : (system Z w).V} {S : Set (system Z w).V}
theorem diff_off (x : Board (setup Z w) p) {b : Faces Z w} (e : b v = true) :
    arrays Z w D C (R47.diffFine C D v x) b = 0 := by
  funext j
  erw [arrays,tableAt,diff_getFine]
  rw [show (point Z w b j).face v = true from e,ite_eq_left rfl]
  rfl
theorem diff_on (x : Board (setup Z w) p) {b : Faces Z w} (e : b v = false) (c : v ≠ none) :
    arrays Z w D C (R47.diffFine C D v x) b =
      action Z w D v (arrays Z w D C x (setAt v true b)) := by
  funext j
  erw [arrays,tableAt,diff_getFine]
  rw [show (point Z w b j).face v = false from e,ite_eq_right (by decide)]
  exact (flat_direct Z w b j D _ e).trans (laws Z w _ j D v c)
theorem fixed_iff (B : Faces Z w → Prop) (b : ∀ e, B e → allOn S e)
    (c : none ∉ S) (x : Board (setup Z w) p) :
    x ∈ fixed D C S B ↔
      (∀ e, ¬ B e → arrays Z w D C x e = 0) ∧ ∀ e, solved Z w D S (arrays Z w D C x e) := by
  rw [fixed,R50.stay_iff,arrays_mask]
  refine and_congr_right fun g => ⟨fun t e => ?_,fun t v k => ?_⟩
  · intro v h
    cases u : e v
    · have j : ¬ B e := fun d => Bool.false_ne_true (u.symm.trans (b e d v h))
      rw [g e j,map_zero]
    have q := diff_on Z w D C x (set_self v false e) (fun r => c (r ▸ h))
    rw [t v h,arrays_zero,set_twice,set_no u] at q
    exact q.symm
  apply arrays_ext Z w D C
  intro e
  rw [arrays_zero]
  cases d : e v
  · rw [diff_on Z w D C x d (fun r => c (r ▸ k))]
    exact t _ v k
  exact diff_off _ _ _ _ _ d
end GLPrime.DW.Binary
end
end
-- ChartTwo.Clear
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
variable [a : Plan Z w]
open R47 R51
variable [Mesh p] (D : Scale p)
variable (q : Fit Z w p) {v : (system Z w).V} {S : Set (system Z w).V}
theorem lifts_pre (e : v ∉ S) (c : none ∉ S) (d : v ≠ none)
    (l : Lifts Z w D S v 2 (wide Z w p)) : Pre D (room Z w q) S v := by
  intro y g
  let h := room Z w q
  let Y := arrays Z w D (curveChart h.fine) y
  obtain ⟨g₁,g₂⟩ := (fixed_iff Z w D (curveChart h.fine) (lowOn S v) (fun _ z => z.1) c y).mp g
  have solv (b : Faces Z w) :
      ∃ z, solved Z w D S z ∧ tameFine D (wide Z w p) z ∧ action Z w D v z = Y b ∧
        (¬lowOn S v b → z = 0) := by
    by_cases t : lowOn S v b
    · obtain ⟨z,s,u,w⟩ := l _ (g₂ b) (fine_tame Z w D q y b)
      exact ⟨z,s,u,w,fun j => False.elim (j t)⟩
    exact ⟨0,fun _ _ => map_zero _,⟨0,(raw (system Z w) D _).zero _⟩,(map_zero _).trans (g₁ b t).symm,
      fun _ => rfl⟩
  choose X a₁ a₂ a₃ a₄ using solv
  let V (b : Faces Z w) := if b v then X (setAt v false b) else 0
  have t (b) : tameFine D (wide Z w p) (V b) := by
    unfold V
    split
    · exact a₂ _
    exact ⟨0,(raw (system Z w) D _).zero _⟩
  obtain ⟨x,r⟩ := tame_board Z w D q t
  refine ⟨x,?_,?_⟩
  · apply (fixed_iff Z w D (loose h) (highOn S v) (fun _ z => z.1) c x).mpr
    constructor
    · intro b k
      rw [r]; unfold V
      split
      next u =>
        apply a₄
        intro z
        have j := ((low_add v S e _).mp z).2
        rw [set_twice,set_no u] at j
        exact k j
      rfl
    intro b
    rw [r]; unfold V
    split
    · exact a₁ _
    exact fun _ _ => map_zero _
  apply arrays_ext Z w D (loose h)
  intro b
  have r' : arrays Z w D (loose h) (relax D h y) b = Y b :=
    congrArg (fun z => tableAt Z w z b) (relaxed D h y)
  rw [r']
  cases u : b v
  · rw [diff_on Z w D (loose h) x u d,r]; unfold V; rw [set_self,ite_eq_left rfl,set_twice,set_no u,a₃]
  rw [diff_off Z w D (loose h) x u]
  exact (g₁ b (fun j => Bool.false_ne_true (j.2.symm.trans u))).symm
theorem clear (u : Live p Z.R) :
    Cleared D (room Z w q) (OGP.Dw.Family.other (system Z w)) := by
  let pass := fun S : Set (system Z w).V => none ∉ S → Cleared D (room Z w q) S
  have h : Chain Z w D 2 (wide Z w p) pass := by
    refine ⟨fun _ => cleared_empty _ _,?_⟩
    intro S v b l k g
    have s : none ∉ S := fun t => g (Set.mem_insert_of_mem _ t)
    have d : v ≠ none := fun e => g (e ▸ Set.mem_insert v S)
    exact Cleared.more _ _ (k s) b (lifts_pre Z w D q b s d l)
  exact elimination q.costs h u (fun h => h rfl)
end GLPrime.DW.Binary
end
end
-- Counting.Coordinates
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
open OGP.Dw (atS atXY atS_sum atXY_sum nroots)
open R41
open R45 (monomial monomial_atom monomial_add)
variable {F K : Type} [Field F] [Field K]
abbrev Pieces (w : ℕ) (F : Type) := F × (F × F) × (F × F) × (Fin w → F × F × F)
def cells (F : Type) : Pieces w F ≃ ((system Z w).V → F) where
  toFun z
    | none => z.1
    | some (.inl (.inl true)) => z.2.1.2
    | some (.inl (.inl false)) => z.2.1.1
    | some (.inl (.inr (i,none))) => (z.2.2.2 i).2.2
    | some (.inl (.inr (i,some true))) => (z.2.2.2 i).2.1
    | some (.inl (.inr (i,some false))) => (z.2.2.2 i).1
    | some (.inr (_,true)) => z.2.2.1.2
    | some (.inr (_,false)) => z.2.2.1.1
  invFun x := (x none,(x (gate Z w false),x (gate Z w true)),
    (x (flag Z w false),x (flag Z w true)),fun i =>
      (x (triple Z w i).x,x (triple Z w i).y,x (triple Z w i).t))
  left_inv _ := rfl
  right_inv x := by
    funext v
    rcases v with _|(_|⟨⟨⟩,_|_⟩)
    · rfl
    · rename_i g
      rcases g with (_|_)|⟨i,_|(_|_)⟩ <;> rfl
    all_goals rfl
def singlePhase (s : F) (z : F × F × F) :=
  atS s Z.B + (z.1 + (atS s Z.A * z.2.1 + (z.2.2 + z.2.1*z.1*z.2.2)))
def gatePhase (s : F) (z : F × F) := (1+atS s Z.R*z.1)*z.2
def markPhase (s : F) (z : F × F) := atXY s z.1 Z.mark.P*z.2
theorem phase_gate (x : (system Z w).V → F) :
    (∑ l, monomial (gatePower Z w l) x) = gatePhase Z (x none) (x (gate Z w false),x (gate Z w true)) := by
  rw [base_pieces Z w (fun m => monomial m x)]
  simp only [monomial_add,monomial_atom,pow_one,gatePhase,atS_sum,sum_mul,smul_mul_assoc, add_mul,one_mul]
theorem phase_mark (x : (system Z w).V → F) :
    (∑ l : pairs Z.mark.P, monomial (markPower Z w l.1.val l.2.1.val) x) =
    markPhase Z (x none) (x (flag Z w false),x (flag Z w true)) := by
  rw [pair_sum Z.mark.P Z.posM (fun k n => monomial (markPower Z w k n) x)]
  simp only [markPower,monomial_add,monomial_atom,pow_one,markPhase,atXY_sum,sum_mul,smul_mul_assoc]
theorem phase_single (x : (system Z w).V → F) (i : Fin w) :
    (∑ l, monomial (simple Z w i l) x) =
      singlePhase Z (x none) (x (triple Z w i).x,x (triple Z w i).y,x (triple Z w i).t) := by
  rw [simple_pieces Z w (fun m => monomial m x)]
  simp only [monomial_add,monomial_atom,pow_one,singlePhase,atS_sum,sum_mul,smul_mul_assoc]
theorem phase_at (z : Pieces w F) :
    R45.phase (exps Z w) (cells Z w F z) = gatePhase Z z.1 z.2.1 +
      (markPhase Z z.1 z.2.2.1 + ∑ i, singlePhase Z z.1 (z.2.2.2 i)) := by
  rw [R45.phase,pieces Z w (fun m => monomial m (cells Z w F z)),phase_gate,phase_mark]
  simp only [phase_single]
  rfl
end GLPrime.DW.Binary
end
end
-- Counting.Sum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
open OGP.Dw (atS atXY atS_sum atXY_sum nroots)
open R41
open R45 (monomial monomial_atom monomial_add)
variable {F K : Type} [Field F] [Field K]
variable [Fintype F] [DecidableEq F] (ψ : AddChar F K)
def tally (Z : Chart) (w : ℕ) (ψ : AddChar F K) :=
  ∑ x : (system Z w).V → F, ψ (R45.phase (exps Z w) x)
def gateSum (s : F) := ∑ z, ψ (gatePhase Z s z)
def markSum (s : F) := ∑ z, ψ (markPhase Z s z)
def oneSum (s : F) := ∑ z, ψ (singlePhase Z s z)
theorem tally_pieces :
    tally Z w ψ = ∑ s : F, gateSum Z ψ s * (markSum Z ψ s * (oneSum Z ψ s)^w) := by
  rw [tally,← (cells Z w F).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type,gateSum,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type,markSum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro b _
  have u : (oneSum Z ψ s)^w = ∑ z : Fin w → F × F × F, ∏ i, ψ (singlePhase Z s (z i)) := by
    have e : (oneSum Z ψ s)^w = ∏ _ : Fin w, ∑ z, ψ (singlePhase Z s z) := by
      rw [prod_const,card_univ,Fintype.card_fin,oneSum]
    rw [e,Fintype.prod_sum]
  rw [u,mul_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [phase_at,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,additive_prod]
theorem sum_linear (a : F) (h : ψ.IsPrimitive) :
    ∑ x, ψ (a*x) = if a = 0 then (Fintype.card F:K) else 0 := by
  simpa only [linear,OGP.Dw.mask,Bool.false_eq_true,ite_false,one_mul] using false_linear ψ a h
theorem mark_sum (s : F) (h : ψ.IsPrimitive) :
    markSum Z ψ s = (nroots s Z.mark.P:K) * (Fintype.card F:K) := by
  rw [markSum,Fintype.sum_prod_type]
  simpa only [sectionSum,linear,OGP.Dw.mask,Bool.false_eq_true,ite_false,one_mul,markPhase] using
    false_section ψ s Z.mark.P h
end GLPrime.DW.Binary
end
end
-- Counting.Linear
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
open OGP.Dw (atS atXY atS_sum atXY_sum nroots)
open R41
open R45 (monomial monomial_atom monomial_add)
variable {F K : Type} [Field F] [Field K]
variable [Fintype F] [DecidableEq F] (ψ : AddChar F K)
variable [CharP F 2]
omit [Fintype F] [DecidableEq F] in
theorem hyper {a : F} (n : a ≠ 0) (x : F) : 1+a*x = 0 ↔ x = a⁻¹ := by
  rw [add_comm,← eq_neg_iff_add_eq_zero,CharTwo.neg_eq]
  constructor
  · intro h
    exact mul_left_cancel₀ n (h.trans (mul_inv_cancel₀ n).symm)
  rintro rfl
  exact mul_inv_cancel₀ n
theorem gate_sum (s : F) (h : ψ.IsPrimitive) :
    gateSum Z ψ s = if atS s Z.R = 0 then 0 else (Fintype.card F:K) := by
  rw [gateSum,Fintype.sum_prod_type]
  simp only [gatePhase,sum_linear ψ _ h]
  by_cases e : atS s Z.R = 0
  · simp [e]
  simp [hyper e,e]
theorem along (a b x : F) (h : ψ.IsPrimitive) :
    (∑ y : F, ∑ t : F, ψ (b + (x + (a*y + (t+y*x*t))))) =
    if x=0 then 0 else ψ (b + (x + a*x⁻¹)) * (Fintype.card F:K) := by
  have m (y : F) :
      (∑ t : F, ψ (b + (x + (a*y + (t+y*x*t))))) =
        ψ (b + (x + a*y)) * (if 1+x*y=0 then (Fintype.card F:K) else 0) := by
    rw [← sum_linear ψ _ h,mul_sum]
    apply sum_congr rfl
    intro t _
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [m]
  by_cases n : x=0
  · simp [n]
  simp [hyper n,n,mul_ite]
def kl (ψ : AddChar F K) (a b : F) :=
  ∑ x : F, if x=0 then 0 else ψ (b + (x + a*x⁻¹))
theorem one_sum (s : F) (h : ψ.IsPrimitive) :
    oneSum Z ψ s = kl ψ (atS s Z.A) (atS s Z.B) * (Fintype.card F:K) := by
  rw [oneSum,kl,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  simp only [singlePhase,along ψ _ _ _ h,ite_mul,zero_mul]
end GLPrime.DW.Binary
end
end
-- Counting.Tally
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
open OGP.Dw (atS atXY atS_sum atXY_sum nroots)
open R41
open R45 (monomial monomial_atom monomial_add)
variable {F K : Type} [Field F] [Field K]
abbrev TraceRule := ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], F → ℤ
variable (τ : TraceRule) [Fintype F] [DecidableEq F]
def value (s : F) : ℤ :=
  if atS s Z.R = 0 then 0 else (nroots s Z.mark.P:ℤ) * (τ F s)^w
def total (F : Type) [Field F] [Fintype F] [DecidableEq F] : ℤ :=
  ∑ s : F, value Z w τ s
theorem tally_eq [CharP F 2] (ψ : AddChar F K) (h : ψ.IsPrimitive)
    (e : ∀ s : F, atS s Z.R ≠ 0 → kl ψ (atS s Z.A) (atS s Z.B) = -(τ F s:K)) :
    tally Z w ψ =
      (-1:K)^w * (Fintype.card F:K)^(w+2) * (total Z w τ F:K) := by
  rw [tally_pieces,total,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [gate_sum Z ψ s h,mark_sum Z ψ s h,one_sum Z ψ s h,value]
  by_cases b : atS s Z.R = 0
  · simp [b]
  rw [if_neg b,if_neg b,e s b,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
    ← neg_one_mul (τ F s:K),mul_pow,mul_pow,pow_add]
  ring
def Represents (Z : Chart) (τ : TraceRule) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2]
    {z : ℂ_[2]} (h : IsPrimitiveRoot z 2) (s : F), atS s Z.R ≠ 0 →
    kl (absolute h F) (atS s Z.A) (atS s Z.B) = -(τ F s:ℂ_[2])
theorem finite_eq (e : Represents Z τ) [Algebra (ZMod 2) F] [CharP F 2]
    {z : ℂ_[2]} (h : IsPrimitiveRoot z 2) :
    R45.finiteSum (fun _ => false) (exps Z w) h F =
      (-1:ℂ_[2])^w * (Fintype.card F:ℂ_[2])^(w+2) * (total Z w τ F:ℂ_[2]) := by
  rw [← tally_eq Z w τ (absolute h F) (absolute_primitive _ _) (e F h)]
  simp [R45.finiteSum,R45.allowedValue,R45.keep,tally]
open Classical in
def terms (n : ℕ) : ℤ :=
  letI := Fintype.ofFinite (GaloisField 2 n)
  (2^n:ℤ)^(w+2) * total Z w τ (GaloisField 2 n)
theorem terms_eq {n : ℕ} [Fintype (GaloisField 2 n)] [DecidableEq (GaloisField 2 n)] :
    terms Z w τ n = (2^n:ℤ)^(w+2) * total Z w τ (GaloisField 2 n) := by
  unfold terms
  congr!
end GLPrime.DW.Binary
end
end
-- Counting.Bound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
variable (Z : Chart) (w : ℕ)
variable {p : ℕ} [hp : Fact p.Prime]
open R45 (atom load)
open OGP.Dw (atS atXY atS_sum atXY_sum nroots)
open R41
open R45 (monomial monomial_atom monomial_add)
variable {F K : Type} [Field F] [Field K]
open R42 R45
theorem core_eq [Plan Z w] : core (setup Z w) = allowable (fun _ => false) := by
  funext b u
  exact propext (and_iff_left trivial)
theorem traced [Plan Z w] [Mesh 2] (D : Scale 2)
    {R : Region (system Z w).V} (b : R = allowable (fun _ => false))
    (C : ChartFine 2 R (exps Z w)) {n : ℕ} (hn : 0 < n)
    [Fintype (GaloisField 2 n)] [DecidableEq (GaloisField 2 n)] :
    Traced (parity 2 R * C.frob D ^ n)
      (finiteSum (fun _ => false) (exps Z w) (D.unity_primitiveFine C.large) (GaloisField 2 n)) := by
  subst R
  obtain ⟨L⟩ := ordinary_lift 2 n hn
  apply C.traced D n hn L _ (GaloisField.finrank 2 hn.ne')
  rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hn.ne']
theorem orient [Plan Z w] : direction (setup Z w) = (-1:ℤ)^w := by
  change -((-1:ℤ)^Fintype.card (system Z w).V) = _
  rw [size,pow_add,pow_mul,pow_succ]
  simp
theorem estimate {τ : TraceRule} (e : Represents Z τ) (u : Live 2 Z.R) :
    OGP.Dw.BoundedBelow 2 (w+1+2*(w+2)) (terms Z w τ) := by
  classical
  obtain ⟨b,m,a⟩ := fit_plan Z w 2
  letI := b
  letI := m
  let D := chooseScale 2
  let r := room Z w a
  let C := curveChart r.fine
  have c := clear Z w D a u
  rw [← size Z w]
  apply ceiling D r c (all_other _) (fun g => g rfl)
  intro n hn
  letI := Fintype.ofFinite (GaloisField 2 n)
  have t := traced Z w D (core_eq Z w) C hn
  rw [finite_eq Z w τ e,Fintype.card_eq_nat_card,GaloisField.card _ _ hn.ne',
    Nat.cast_pow,Nat.cast_ofNat] at t
  rw [terms_eq,orient,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_ofNat,← mul_assoc]
  exact t
end GLPrime.DW.Binary
end
end
-- Wild.Fourier
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Wild
open R40.PAdic R41 R44
open GLPrime.DW.Binary
variable {F K : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2]
variable [Field K] (ψ : AddChar F K)
def sqperm (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2] :=
  (FiniteField.frobeniusAlgEquiv (ZMod 2) F 2).toEquiv
theorem square (x : F) : sqperm F x = x^2 := by
  change FiniteField.frobeniusAlgEquiv (ZMod 2) F 2 x = _
  rw [FiniteField.frobeniusAlgEquiv_apply,ZMod.card]
theorem abs_square {z : K} (h : IsPrimitiveRoot z 2) (x : F) :
    absolute h F (x^2) = absolute h F x := by
  rw [← square,absolute_apply,absolute_apply]
  change z ^ (Algebra.trace (ZMod 2) F (FiniteField.frobeniusAlgEquiv (ZMod 2) F 2 x)).val = _
  rw [Algebra.trace_eq_of_algEquiv]
theorem inner (h : ψ.IsPrimitive) (s : ∀ x, ψ (x^2) = ψ x) (v b t : F) :
    ∑ y, ψ (t*(y^2 + v*y+b)) =
      (if t+(t*v)^2=0 then (Fintype.card F:K) else 0) * ψ (t*b) := by
  rw [← sum_linear ψ _ h,← (sqperm F).sum_comp (fun y => ψ ((t+(t*v)^2)*y)),sum_mul]
  apply sum_congr rfl
  intro y _
  rw [square,add_mul,← mul_pow,AddChar.map_add_eq_mul,s,
    ← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  congr 1
  ring
theorem support (t v : F) :
    t+(t*v)^2=0 ↔ t=0 ∨ t*v^2 + 1 = 0 := by
  rw [show t+(t*v)^2=t*(t*v^2+1) by ring,mul_eq_zero]
theorem outer (v b : F) :
    (∑ t, (if t+(t*v)^2=0 then (Fintype.card F:K) else 0) * ψ (t*b)) =
    (Fintype.card F:K) * (1 + if v=0 then 0 else ψ ((v^2)⁻¹*b)) := by
  by_cases e : v = 0
  · simp [e]
  have k : (v^2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ e)
  have d (t : F) : t*v^2+1=0 ↔ t=(v^2)⁻¹ := by
    rw [add_comm,mul_comm,hyper (pow_ne_zero _ e)]
  have u (t : F) : (if t+(t*v)^2=0 then (Fintype.card F:K) else 0) =
      (if t=0 then (Fintype.card F:K) else 0) + (if t=(v^2)⁻¹ then (Fintype.card F:K) else 0) := by
    simp only [support,d]
    by_cases a : t = 0
    · simp [a,k.symm]
    simp [a]
  simp only [u,add_mul,ite_mul,zero_mul,sum_add_distrib]
  simp [e,mul_add]
end GLPrime.Wild
end
end
-- Wild.Count
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Wild
open R40.PAdic R41 R44
open GLPrime.DW.Binary
variable {F K : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2]
variable [Field K] (ψ : AddChar F K)
def number (v b : F) := (univ.filter fun y : F => y^2+v*y=b).card
theorem roots [CharZero K] (h : ψ.IsPrimitive) (s : ∀ x, ψ (x^2) = ψ x) (v b : F) :
    (number v b:K) = 1 + if v=0 then 0 else ψ ((v^2)⁻¹*b) := by
  have q : (Fintype.card F:K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ q
  rw [← outer ψ]
  calc
    _ = ∑ y : F, ∑ t : F, ψ (t*(y^2+v*y+b)) := by
      have e (y : F) : ∑ t, ψ (t*(y^2+v*y+b)) =
          if y^2+v*y=b then (Fintype.card F:K) else 0 := by
        have u : y^2+v*y+b=0 ↔ y^2+v*y=b := by
          rw [← eq_neg_iff_add_eq_zero,CharTwo.neg_eq]
        simp_rw [mul_comm _ (y^2+v*y+b),sum_linear ψ _ h,u]
      simp only [e,← sum_filter,sum_const,number,nsmul_eq_mul]
      rw [mul_comm]
    _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun t _ => inner ψ h s v b t)
end GLPrime.Wild
end
end
-- Wild.Affine
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Wild
open R40.PAdic R41 R44
open GLPrime.DW.Binary
variable {F K : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2]
variable [Field K] (ψ : AddChar F K)
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson
def curve {R : Type} [CommRing R] (d e : R) : WeierstrassCurve R := ⟨1,d,e,0,0⟩
theorem on_curve (d e x y : F) :
    (curve d e).toAffine.Equation x y ↔ y^2+(x+e)*y=x^3+d*x^2 := by
  rw [equation_iff]
  simp [curve,add_mul,add_assoc]
theorem point_sum (d e : F) [(curve d e).IsElliptic] :
    traceFrob (curve d e) = (Fintype.card F:ℤ) - ∑ x : F, (number (x+e) (x^3+d*x^2):ℤ) := by
  classical
  unfold traceFrob
  rw [Nat.card_congr (pointEquivOptionQ (curve d e)),Nat.card_eq_fintype_card,
    Fintype.card_option,Fintype.card_subtype]
  have h : (univ.filter fun xy : F × F => (curve d e).toAffine.Equation xy.1 xy.2).card =
      ∑ x : F, number (x+e) (x^3+d*x^2) := by
    rw [card_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [number,card_filter]
    refine sum_congr rfl fun y _ => ?_
    simp only [on_curve]
  rw [h,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  omega
def correction (d e x : F) : K :=
  if x+e=0 then 0 else ψ (((x+e)^2)⁻¹*(x^3+d*x^2))
theorem traces [CharZero K] (h : ψ.IsPrimitive) (s : ∀ x, ψ (x^2) = ψ x) (d e : F)
    [(curve d e).IsElliptic] :
    -(traceFrob (curve d e):K) = ∑ x : F, correction ψ d e x := by
  rw [point_sum,Int.cast_sub,Int.cast_natCast,Int.cast_sum]
  simp only [Int.cast_natCast,roots ψ h s,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  unfold correction
  abel
end GLPrime.Wild
end
end
-- Wild.Kloosterman
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Wild
open R40.PAdic R41 R44
open GLPrime.DW.Binary
variable {F K : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2]
variable [Field K] (ψ : AddChar F K)
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson
omit [Algebra (ZMod 2) F] [Fintype F] [DecidableEq F] in
theorem sq_add (x y : F) : (x+y)^2 = x^2+y^2 := by
  rw [add_sq,show (2:F) = 0 from CharTwo.two_eq_zero,zero_mul,zero_mul,add_zero]
omit [Algebra (ZMod 2) F] [Fintype F] [DecidableEq F] in
theorem fraction (d e f : F) (h : f^2=d+e) {v : F} (n : v ≠ 0) :
    (v^2)⁻¹*((v+e)^3+d*(v+e)^2) =
    d+e+(v+e^2*v⁻¹) + (e*f*v⁻¹)^2 := by
  rw [pow_succ (v+e) 2,sq_add,mul_pow,mul_pow,h]
  field_simp
  ring
theorem correction_at (s : ∀ x, ψ (x^2) = ψ x) (d e f : F) (h : f^2=d+e) (v : F) :
    correction ψ d e (v+e) = if v=0 then 0 else ψ (d+e+(v+(e^2+e*f)*v⁻¹)) := by
  rw [correction,add_assoc v e e,CharTwo.add_self_eq_zero,add_zero]
  by_cases n : v = 0
  · rw [if_pos n,if_pos n]
  rw [if_neg n,if_neg n,fraction d e f h n,AddChar.map_add_eq_mul,s,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring
theorem kl_trace [CharZero K] (t : ψ.IsPrimitive) (s : ∀ x, ψ (x^2) = ψ x)
    (d e f : F) (h : f^2=d+e) [(curve d e).IsElliptic] :
    kl ψ (e^2+e*f) (d+e) = -(traceFrob (curve d e):K) := by
  rw [traces ψ t s,← Equiv.sum_comp (Equiv.addRight e) (correction ψ d e),GLPrime.DW.Binary.kl]
  exact sum_congr rfl (fun v _ => (correction_at ψ s d e f h v).symm)
end GLPrime.Wild
end
end
-- Wild.Model
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Wild
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
open GLPrime.Reduction GLPrime.DW.Binary GLPrime.Tate
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson RamanujanPeterssonGeneral
variable {F : Type} [Field F] [CharP F 2]
def D : ℤ[X] := X^4+X^2
def E : ℤ[X] := X^6+X^4
def G : ℤ[X] := X^3+X
def A : ℤ[X] := E*(E+G)
def B : ℤ[X] := X^6+X^2
def model := curve D E
abbrev fibre {R : Type} [CommRing R] (s : R) := curve (atS s D) (atS s E)
theorem monic_A : Monic A := by
  have e : Monic E := monic_X_pow_add (by compute_degree!)
  refine e.mul ?_
  unfold E G
  rw [add_assoc]
  exact monic_X_pow_add (by compute_degree!)
theorem monic_B : Monic B := monic_X_pow_add (by compute_degree!)
theorem map_model {R : Type} [CommRing R] (f : ℤ[X] →+* R) :
    model.map f = fibre (f X) := by
  have e : f = atS (f X) := by ext <;> simp [atS]
  have t (a : ℤ[X]) : atS (f X) a = f a := congrArg (· a) e.symm
  ext <;> simp [model,fibre,curve,WeierstrassCurve.map,t]
theorem phase_A (s : F) :
    atS s A = (atS s E)^2+atS s E*atS s G := by rw [A,map_mul,map_add,mul_add,sq]
theorem phase_B (s : F) : atS s B = atS s D+atS s E := by
  simp only [B,D,E,map_add,map_pow,atS_X]
  rw [add_comm (s^6) (s^4),add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,add_comm]
theorem phase_G (s : F) : (atS s G)^2 = atS s D+atS s E := by
  rw [← phase_B,G,B,map_add,map_pow,map_add,map_pow,map_pow,sq_add,← pow_mul]
theorem discr (s : F) : (fibre s).Δ = (atS s A)^2 := by
  have q (d e : F) : (curve d e).Δ = e^3 - d*e^2 - (27:F)*e^4 := by
    have b : (2:F)=0 := CharTwo.two_eq_zero
    simp only [curve,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
    linear_combination (18*d*e^3-4*d^2*e^2-8*d^3*e^2) * b
  have u : (27:F) = 1 := by
    rw [show (27:F)=13*2+1 by norm_num,show (2:F)=0 from CharTwo.two_eq_zero,mul_zero,zero_add]
  rw [fibre,q,u,one_mul,sub_eq_add_neg,sub_eq_add_neg,CharTwo.neg_eq,CharTwo.neg_eq,
    phase_A,sq_add,mul_pow,phase_G]
  ring
theorem live_A : Live 2 A := (monic_A.map _).ne_zero
end GLPrime.Wild
end
end
-- Wild.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Wild
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
open GLPrime.Reduction GLPrime.DW.Binary GLPrime.Tate
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson RamanujanPeterssonGeneral
variable {F : Type} [Field F] [CharP F 2]
def param (s : F) := (s^2)⁻¹
theorem nonzero {s : F} (h : atS s A ≠ 0) : s ≠ 0 := by
  intro e
  subst s
  simp [A,E,G,atS_X] at h
def scale {s : F} (h : s ≠ 0) : VariableChange F :=
  ⟨Units.mk0 (param s) (inv_ne_zero (pow_ne_zero _ h)),0,0,0⟩
theorem rescaled {s : F} (h : s ≠ 0) :
    scale h • five.curve (param s) = fibre s := by
  have e : five.curve (param s) = tnf (param s) (param s+1) := by
    change tnf (atS (param s) X) (atS (param s) (X-1)) = _
    rw [atS_X,map_sub,atS_X,map_one,sub_eq_add_neg,CharTwo.neg_eq]
  rw [e]
  ext <;> simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,
    variableChange_a₄,variableChange_a₆,scale,Units.val_inv_eq_inv_val,Units.val_mk0,
    fibre,curve,tnf,D,E,map_add,map_pow,atS_X,param,inv_inv] <;>
    field_simp <;> ring
theorem elliptic {s : F} (h : atS s A ≠ 0) : (fibre s).IsElliptic :=
  (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr ((discr s).symm ▸ pow_ne_zero 2 h))
theorem smooth {s : F} (h : atS s A ≠ 0) :
    (five.curve (param s)).Δ ≠ 0 := by
  have q : (fibre s).Δ ≠ 0 := by rw [discr]; exact pow_ne_zero _ h
  rw [← rescaled (nonzero h),variableChange_Δ] at q
  exact right_ne_zero_of_mul q
theorem source_order [DecidableEq F] {s : F} (h : atS s A ≠ 0) :
    OrdAt (fibre s) 5 0 0 := by
  rw [← rescaled (nonzero h),ordAt_smul]
  simp only [scale,vcX,vcY,mul_zero,add_zero,zero_mul]
  exact ⟨five.origin (smooth h),five.origin_order (smooth h)⟩
end GLPrime.Wild
end
end
-- TwoLine.Cover
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Wild
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
open GLPrime.Reduction GLPrime.DW.Binary GLPrime.Tate
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson RamanujanPeterssonGeneral
variable {F : Type} [Field F] [CharP F 2]
def cover (M : ℕ) : Poly := model.Φ (M:ℤ)
def exclude (M : ℕ) : Poly := ∏ j ∈ Ico 1 (5*M), model.ΨSq (j:ℤ)
theorem cover_monic (M : ℕ) : (cover M).Monic := by
  simpa only [C_0,zero_mul,sub_zero,cover] using model.monic_Φ_sub_C_mul_ΨSq (M:ℤ) 0
theorem cover_map {R : Type} [CommRing R] (f : ℤ[X] →+* R) (M : ℕ) :
    (cover M).map f = (fibre (f X)).Φ (M:ℤ) := by
  rw [cover,← map_model f,WeierstrassCurve.map_Φ]
theorem cover_at (M : ℕ) (s x : F) :
    atXY s x (cover M) = ((fibre s).Φ (M:ℤ)).eval x := by
  have e := cover_map (atS s) M
  rw [atS_X] at e
  rw [← e,eval_map]
  rfl
theorem exclude_at (M : ℕ) (s x : F) :
    atXY s x (exclude M) = ∏ j ∈ Ico 1 (5*M), ((fibre s).ΨSq (j:ℤ)).eval x := by
  rw [exclude,map_prod]
  apply prod_congr rfl
  intro j _
  have e := map_model (atS s)
  rw [atS_X] at e
  rw [← e,WeierstrassCurve.map_ΨSq,eval_map]
  rfl
theorem origin_two [DecidableEq F] {s : F} {a : (fibre s).toAffine.Nonsingular 0 0}
    (h : addOrderOf (Point.some 0 0 a) = 5) : 2 • Point.some 0 0 a ≠ 0 := by
  intro e
  have y := addOrderOf_dvd_of_nsmul_eq_zero e
  rw [h] at y
  omega
theorem cover_smooth (M : ℕ) (m : ¬2 ∣ M) : Smooth 2 (cover M) := by
  classical
  have u : atS (special 2 X) A ≠ 0 := by
    have e : atS (special 2 X) = special 2 := by ext <;> simp [atS]
    rw [e]
    exact (live_iff 2 A).mp live_A
  haveI := elliptic u
  have c : (M : Fr 2) ≠ 0 := by
    rw [← map_natCast (special 2),← live_iff]
    rw [Live,Polynomial.map_natCast,← C_eq_natCast,ne_eq,C_eq_zero,ZMod.natCast_eq_zero_iff]
    exact m
  obtain ⟨v,g⟩ := source_order u
  rw [Smooth,cover_map]
  simpa only [C_0,zero_mul,sub_zero] using separable_Φ_sub _ c v (origin_two g)
end GLPrime.Wild
end
end
-- TwoLine.Mark
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Wild
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
open GLPrime.Reduction GLPrime.DW.Binary GLPrime.Tate
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson RamanujanPeterssonGeneral
variable {F : Type} [Field F] [CharP F 2]
variable [DecidableEq F] {s x y : F} {M : ℕ}
theorem excluded (m : 0 < M) {o : (fibre s).toAffine.Nonsingular 0 0}
    (q : addOrderOf (Point.some 0 0 o) = 5) (v : (fibre s).toAffine.Nonsingular x y)
    (a : M • Point.some x y v = Point.some 0 0 o) :
    addOrderOf (Point.some x y v) = 5*M ↔ atXY s x (exclude M) ≠ 0 := by
  have b : (5*M) • Point.some x y v = 0 := by
    rw [mul_smul,a,← q]
    exact addOrderOf_nsmul_eq_zero _
  rw [addOrderOf_eq_iff (Nat.mul_pos (by decide) m : 0 < 5*M),and_iff_right b,
    exclude_at,prod_ne_zero_iff]
  simp only [mem_Ico,ne_eq,eval_ΨSq_eq_zero_iff_nsmul _ v]
  exact forall_congr' fun j => ⟨fun h l => h l.2 l.1,fun h l d => h ⟨d,l⟩⟩
def label (M : ℕ) (s x y : F) :=
  OrdAt (fibre s) (5*M) x y ∧ MulAt (fibre s) M x y 0 0
theorem mark_iff (m : 0 < M) (e : (M:F) ≠ 0) (u : atS s A ≠ 0) (x : F) :
    (atXY s x (cover M) = 0 ∧ atXY s x (exclude M) ≠ 0) ↔ ∃ y, label M s x y := by
  haveI := elliptic u
  obtain ⟨o,q⟩ := source_order u
  have d := eval_Φ_sub_eq_zero_iff (fibre s) e o (origin_two q) x
  rw [C_0,zero_mul,sub_zero] at d
  rw [cover_at,d]
  constructor
  · rintro ⟨⟨y,v,t⟩,w⟩
    exact ⟨y,⟨v,(excluded m q v t).mpr w⟩,v,o,t⟩
  rintro ⟨y,⟨v,t⟩,_,_,w⟩
  exact ⟨⟨y,v,w⟩,(excluded m q v w).mp t⟩
theorem trans_label (n : s ≠ 0) :
    label M s x y ↔ five.labelled M (param s) (vcX (scale n) x) (vcY (scale n) x y) := by
  rw [label,← rescaled n,ordAt_smul,mulAt_smul]
  have a : vcX (scale n) 0 = 0 := by simp [vcX,scale]
  have b : vcY (scale n) 0 0 = 0 := by simp [vcY,scale]
  rw [a,b]
  rfl
end GLPrime.Wild
end
end
-- TwoLine.Exact
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Wild
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
open GLPrime.Reduction GLPrime.DW.Binary GLPrime.Tate
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson RamanujanPeterssonGeneral
variable {F : Type} [Field F] [CharP F 2]
variable [DecidableEq F] {s x y : F} {M : ℕ}
variable [Fintype F]
theorem transfer (m : 0 < M) (e : (M:F) ≠ 0) (u : atS s A ≠ 0) :
    marked (cover M) (exclude M) s =
      marked (five.cover M) (five.exclude M) (param s) := by
  let C := scale (nonzero u)
  unfold marked
  apply card_bij (fun x _ => vcX C x)
  · intro x a
    obtain ⟨y,b⟩ := (mark_iff m e u x).mp (mem_filter.mp a).2
    exact mem_filter.mpr ⟨mem_univ _,(five.marked_iff m e (smooth u) _).mpr
      ⟨_,(trans_label (nonzero u)).mp b⟩⟩
  · intro x a x' a' h
    exact mul_left_cancel₀ (pow_ne_zero 2 C.u.ne_zero) (add_right_cancel h)
  intro x h
  obtain ⟨y,v⟩ := (five.marked_iff m e (smooth u) _).mp (mem_filter.mp h).2
  refine ⟨vcXInv C x,mem_filter.mpr ⟨mem_univ _,(mark_iff m e u _).mpr ?_⟩,vcX_vcXInv _⟩
  refine ⟨vcYInv C x y,(trans_label (nonzero u)).mpr ?_⟩
  change five.labelled _ _ (vcX C (vcXInv C x)) (vcY C (vcXInv C x) (vcYInv C x y))
  rw [vcX_vcXInv,vcY_vcYInv]
  exact v
theorem trace_match (h : atS s A ≠ 0) :
    traceFrob (fibre s) = traceFrob (five.curve (param s)) := by
  haveI := five.elliptic (smooth h)
  rw [← rescaled (nonzero h),traceFrob_variableChange]
theorem mark_eq (m : ¬2 ∣ M) (u : atS s A ≠ 0) :
    (marked (cover M) (exclude M) s:ℤ) = five.markWeight M (param s) := by
  have c : (M:F) ≠ 0 := by rwa [Ne,CharP.cast_eq_zero_iff F 2]
  have h : 0 < M := Nat.pos_of_ne_zero (fun h => m (h ▸ dvd_zero _))
  rw [transfer h c u,Route.markWeight,ite_eq_left (smooth u)]
end GLPrime.Wild
end
end
-- TwoLine.Pencil
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Wild
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
open GLPrime.Reduction GLPrime.DW.Binary GLPrime.Tate
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson RamanujanPeterssonGeneral
variable {F : Type} [Field F] [CharP F 2]
structure Good (M : ℕ) (Z : Chart) (a : ℤ) : Prop where
  first : Z.A = trans a A
  second : Z.B = trans a B
  mark : ∀ {F : Type} [Field F] [CharP F 2] [Fintype F] [DecidableEq F]
    (s : F), atS s Z.R ≠ 0 →
    atS (s+a) A ≠ 0 ∧ nroots s Z.mark.P = marked (cover M) (exclude M) (s+a)
theorem build {M : ℕ} (m : ¬2 ∣ M) : ∃ Z a, Live 2 Z.R ∧ Good M Z a := by
  obtain ⟨Q,z,r,t,H,e,j⟩ := factor (cover M) (exclude M) (cover_monic M) (cover_smooth M m)
  obtain ⟨S,hS,y⟩ := smooth_bez z r
  let R := (A * H * S)^2
  have hr : Live 2 R := by
    have t := live_mul (live_mul live_A e) hS
    unfold R
    rw [sq]
    exact live_mul t t
  have hl : 0 ≤ R.leadingCoeff := by unfold R; rw [leadingCoeff_pow]; exact sq_nonneg _
  have dy : S ∣ R := dvd_pow (dvd_mul_left _ _) (by decide)
  have da : A ∣ R := dvd_pow (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (by decide)
  obtain ⟨N,hq⟩ := (translate_outer _ z).exists
  have a₀ : 0 ≤ A.leadingCoeff := by rw [monic_A.leadingCoeff]; exact zero_le_one
  have b₀ : 0 ≤ B.leadingCoeff := by rw [monic_B.leadingCoeff]; exact zero_le_one
  obtain ⟨a,ha,hq',h₁,h₂⟩ := ((eventual_translate R hl).and ((tri_pos _ hq).and
    ((eventual_translate A a₀).and (eventual_translate B b₀)))).exists
  obtain ⟨L,G,hg⟩ := (y.scale dy).tri_diff a N
  let Y : Block (trans a R) := ⟨tri a N Q,tri_monic _ _ z,false,by simp,L,G,hg⟩
  obtain ⟨C,hC⟩ := map_dvd (trans a) da
  let Z : Chart := ⟨trans a R,trans a A,trans a B,C,hC.symm,Y,rfl,ha,h₁,h₂,hq'⟩
  refine ⟨Z,a,live_trans hr a,rfl,rfl,?_⟩
  intro F _ _ _ _ s h
  change atS s (trans a R) ≠ 0 at h
  rw [trans_at] at h
  unfold R at h
  simp only [map_mul,map_pow,ne_eq,mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),
    not_or] at h
  exact ⟨h.1.1,roots_shift_at j t a N h.1.2⟩
end GLPrime.Wild
end
end
-- TwoLine.Trace
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Wild
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
open GLPrime.Reduction GLPrime.DW.Binary GLPrime.Tate
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson RamanujanPeterssonGeneral
variable {F : Type} [Field F] [CharP F 2]
variable {M w : ℕ} {Z : Chart} {a : ℤ} (g : Good M Z a)
def rule (a : ℤ) : TraceRule := fun _ _ _ _ s => traceFrob (fibre (s+a))
include g in
theorem represents : Represents Z (rule a) := by
  intro F _ _ _ _ _ z h s u
  have t := (g.mark s u).1
  haveI := elliptic t
  rw [g.first,g.second,trans_at,trans_at,phase_A,phase_B]
  exact kl_trace _ (R41.absolute_primitive h F) (abs_square h)
    _ _ _ (phase_G _) 
variable [Fintype F] [DecidableEq F]
include g in
theorem exact_value (m : ¬2 ∣ M) (w : ℕ) (s : F) (h : atS s Z.R ≠ 0) :
    value Z w (rule a) s =
      five.markWeight M (param (s+a)) * traceFrob (five.curve (param (s+a)))^w := by
  obtain ⟨t,b⟩ := g.mark s h
  rw [value,if_neg h,b,mark_eq m t]
  unfold rule
  rw [trace_match t]
variable [Algebra (ZMod 2) F]
def permutation (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2] (a : ℤ) : F ≃ F :=
  (Equiv.addRight (a:F)).trans ((sqperm F).trans (Equiv.inv F))
theorem permute (a : ℤ) (s : F) : permutation F a s = param (s+a) := by
  change (sqperm F (s+a))⁻¹ = _
  rw [square]
  rfl
end GLPrime.Wild
end
end
-- TwoLine.Error
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Wild
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
open GLPrime.Reduction GLPrime.DW.Binary GLPrime.Tate
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson RamanujanPeterssonGeneral
variable {F : Type} [Field F] [CharP F 2]
variable {M w : ℕ} {Z : Chart} {a : ℤ} (g : Good M Z a)
variable [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
include g in
theorem count_error (m : ¬2 ∣ M) (w : ℕ) (b : Live 2 Z.R) :
    |(total Z w (rule a) F:ℝ) - (five.integral F M (·^w):ℝ)| ≤
      (Z.R.natDegree:ℝ) * ((M:ℝ)^2 * (2*Real.sqrt (Fintype.card F))^w) := by
  let u (s : F) := five.markWeight M s * traceFrob (five.curve s)^w
  have y : five.integral F M (·^w) = ∑ s : F, u (param (s+a)) := by
    have e := Equiv.sum_comp (permutation F a) u
    simp only [permute] at e
    exact e.symm
  let T := univ.filter fun s : F => atS s Z.R = 0
  let v (s : F) := (value Z w (rule a) s:ℝ) - (u (param (s+a)):ℝ)
  rw [y,total,Int.cast_sum,Int.cast_sum,← sum_sub_distrib]
  change |∑ s, v s| ≤ _
  rw [← sum_subset (show T ⊆ univ from subset_univ _) (f:=v) (by
    intro s _ t
    have h : atS s Z.R ≠ 0 := fun h => t (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold v u
    rw [exact_value g m w s h,sub_self])]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => (M:ℝ)^2 * (2*Real.sqrt (Fintype.card F))^w) ?_).trans ?_
  · intro s hs
    have z := (mem_filter.mp hs).2
    rw [show v s = -((five.markWeight M (param (s+a)):ℝ) *
      (traceFrob (five.curve (param (s+a))):ℝ)^w) by simp [v,u,value,z],abs_neg]
    exact five.each_bound M w _
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lost_count (F:=F) b) (by positivity)
include g in
theorem count_size (m : ¬2 ∣ M) (w : ℕ) :
    |(total Z w (rule a) F:ℝ)| ≤
      (Fintype.card F:ℝ) * ((M:ℝ)^2 * (2*Real.sqrt (Fintype.card F))^w) := by
  rw [total,Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro s _
  by_cases b : atS s Z.R = 0
  · rw [value,ite_eq_left b,Int.cast_zero,abs_zero]
    positivity
  rw [exact_value g m w s b,Int.cast_mul,Int.cast_pow,card_univ]
  exact five.each_bound _ _ _
end GLPrime.Wild
end
end
-- TwoLine.Compare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Wild
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
open GLPrime.Reduction GLPrime.DW.Binary GLPrime.Tate
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson RamanujanPeterssonGeneral
variable {F : Type} [Field F] [CharP F 2]
variable {M w : ℕ} {Z : Chart} {a : ℤ} (g : Good M Z a)
open R43 OGP.Spec
def counted (Z : Chart) (w : ℕ) (a : ℤ) (n : ℕ) :=
  (total Z w (rule a) (GaloisField 2 n):ℂ)
theorem stretch_terms (n : ℕ) :
    (terms Z w (rule a) n:ℂ) = stretch 2 w ^n * counted Z w a n := by
  rw [terms_eq,Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_ofNat,stretch,Nat.cast_ofNat,
    ← pow_mul,← pow_mul,mul_comm n,counted]
include g in
theorem close (m : ¬2 ∣ M) (d : Live 2 Z.R) :
    Small (radius 2 w) (fun n => counted Z w a n - five.ordinary 2 M w n) := by
  have t : 1 ≤ Real.sqrt (2:ℕ) := Real.one_le_sqrt.mpr (by norm_num)
  apply Small.of_bound (rad_pos w).le
  refine ⟨Z.R.natDegree*((M:ℝ)^2*2^w),by positivity,fun n hn => ?_⟩
  have u := count_error (F:=GaloisField 2 n) g m w d
  rw [card_eq hn,Nat.cast_pow,root_ident,← mul_assoc,← mul_assoc] at u
  dsimp only
  rw [counted,Route.ordinary,← Complex.ofReal_intCast,← Complex.ofReal_intCast,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact u.trans (by
    rw [mul_assoc (Z.R.natDegree:ℝ) ((M:ℝ)^2) (2^w)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ t (Nat.le_succ w)) n)
      (by positivity))
include g in
theorem growth (w : ℕ) (m : ¬2 ∣ M) : Growth (terms Z w (rule a)) := by
  suffices Bound ((2:ℝ)^(w+2)*2*root 2 w) (fun n => (terms Z w (rule a) n:ℂ)) from this.growth
  refine ⟨(M:ℝ)^2*2^w,by positivity,fun n hn => ?_⟩
  have u := count_size (F:=GaloisField 2 n) g m w
  rw [card_eq hn,Nat.cast_pow,root_ident,Nat.cast_ofNat] at u
  dsimp only
  rw [terms_eq,Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_ofNat,
    norm_mul,norm_pow,norm_pow,Complex.norm_ofNat,← Complex.ofReal_intCast,
    Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ ((2:ℝ)^n)^(w+2))).trans
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm n]
  exact le_of_eq (by generalize (2:ℝ)=q; ring)
theorem two_compare (m : ¬2 ∣ M) (w : ℕ) : Comparison five 2 M w := by
  obtain ⟨Z,a,d,g⟩ := build m
  intro L h x e k
  obtain ⟨c,t⟩ := h.approx (close g m d)
  let s := stretch 2 w
  have z : 0 < ‖s‖ := by rw [show s = stretch 2 w from rfl,stretch_norm]; positivity
  have q : Small (‖s‖ * radius 2 w) (fun n =>
      ps (L.map (s * ·)) n + 2 * (terms Z w (rule a) n:ℂ) - c*(s * pole 2 w)^n) := by
    refine (t.pow_mul z).congr fun n _ => ?_
    rw [ps_times,stretch_terms,mul_pow]
    unfold s
    ring
  have y : (‖s‖*radius 2 w)^2 = ((2:ℕ):ℝ)^(w+1+2*(w+2)) := by
    rw [mul_pow,rad_sq,stretch_norm,← pow_mul,← pow_add]
    congr 1
    omega
  have t := OGP.Spec.compare _ (mul_pos z (rad_pos w)).le y
    (estimate Z w (represents g) d) (growth g w m) q
    (x:=s*x) (Multiset.mem_map.mpr ⟨x,e,rfl⟩) (fun v =>
      k (mul_left_cancel₀ (norm_pos_iff.mp z) v))
  rw [norm_mul] at t
  exact le_of_mul_le_mul_left t z
end GLPrime.Wild
end
end
-- TwoLine.All
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Tate
open OGP HolShift
variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
theorem two_powers (f : Form N k χ a) (d : ¬2 ∣ N) :
    ∀ n : ℕ, wt k a (2^n) ≤ (n+1:ℝ)^2 := by
  have h : ¬2 ∣ five.d*N := fun e =>
    (Nat.prime_two.dvd_mul.mp e).elim (by change ¬2 ∣ 5; decide) d
  exact powers f (w:=k-2) (Nat.sub_add_cancel f.weight).symm five h (Wild.two_compare d _)
theorem all_good : Local.GoodPrime := by
  intro N k χ a f p h d
  rcases eq_or_lt_of_le h.two_le with e|e
  · subst p
    have z := two_powers f d 1
    rw [pow_one,Nat.cast_one,one_add_one_eq_two] at z
    exact le_of_sq_le_sq z (by norm_num)
  letI : Fact p.Prime := ⟨h⟩
  exact odd_prime f d e
theorem all_local : LocalHyp := all_good.local_bounds
end GLPrime.Tate
end
end
-- Augment.Cyclotomic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open New GLPrime.PlaceTheory
variable {q k N r s : ℕ} [NeZero q] {g : GQ} {ρ : GQ →* M₂ ℚ_[p]}
def eps (p : ℕ) [Fact p.Prime] :=
  (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom.comp
    (Units.coeHom _ |>.comp (cyclotomicChar (Γ:=GQ) Ω p))
lemma eps_cont (p : ℕ) [Fact p.Prime] : Continuous (eps p) := by
  have hc := continuous_cyclotomicChar (Γ:=GQ) (K:=ℚ) (Ω:=Ω) p
  have he : Continuous fun g : GQ => (cyclotomicChar Ω p g).val := Units.continuous_val.comp hc
  exact continuous_subtype_val.comp he
lemma eps_eq (h : ∀ i : ℕ, (Eich.cycl (p^i) g).val = (n:ZMod (p^i))) :
    eps p g = n := by
  have hu : (cyclotomicChar Ω p g).val = n := by
    apply PadicInt.ext_of_toZModPow.mp
    intro i
    rw [map_natCast]
    have hi := h i
    unfold Eich.cycl at hi
    rw [cyclotomicCharMod_prime_pow_eq] at hi
    exact hi
  change ((cyclotomicChar Ω p g).val : ℚ_[p]) = _
  rw [hu,PadicInt.coe_natCast]
lemma eps_prime [Fact n.Prime] (hg : Arithmetic n g) (hn : n ≠ p) :
    eps p g = n :=
  eps_eq (fun i => Eich.cycl_frob hg
    ((Nat.coprime_primes Fact.out hp.out).mpr hn |>.pow_right i))
end GLPrime.Fiber
end
end
-- QuotientData.Ramification
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open New GLPrime.PlaceTheory
variable {q k N r s : ℕ} [NeZero q] {g : GQ} {ρ : GQ →* M₂ ℚ_[p]}
open scoped Matrix.Norms.Elementwise
variable {γ : GQ}
open GLPrime.GalChar
variable {h : GQ}
open IsLocalRing
variable {A : ClosurePlace} [hrp : Fact r.Prime]
lemma tame (hv : A.valuation (r:Ω) < 1) (hc : r.Coprime q)
    (hg : g ∈ inertiaGroup GQ A) : Eich.cycl q g = 1 := by
  have : CharP (ResidueField A) r := by
    rw [CharP.charP_iff_prime_eq_zero hrp.out,← map_natCast (residue A),
      residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
    simpa using hv
  apply cyclotomicCharMod_eq_one_of_mem_inertiaGroup hg
  refine ((A.valuation_le_one_iff _).mpr (natCast_mem A q)).eq_or_lt.resolve_right ?_
  intro h
  have he : residue A (q:A) = 0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    simpa using h
  rw [map_natCast,CharP.cast_eq_zero_iff _ r] at he
  exact hrp.out.not_dvd_one (by simpa [hc.gcd_eq_one] using Nat.dvd_gcd (dvd_refl r) he)
end GLPrime.Fiber
end
end
-- MatrixTest.Blocks
section
noncomputable section
namespace CurveBSD.BSDSpec.Trace.Log.Mellin
open Sums Real Filter Set
open scoped Topology
def window := Icc (-3/4 : ℝ) (1/2)
lemma compact : IsCompact window := isCompact_Icc
def step (x : ℝ) := smoothTransition (4*x-1)
def cut (x : ℝ) := step (x+1) - step x
lemma cut_nonneg (x : ℝ) : 0 ≤ cut x :=
  sub_nonneg.mpr (smoothTransition.monotone (by linarith))
lemma cut_eq_zero {x : ℝ} (hx : x ∉ window) : cut x = 0 := by
  simp only [window, mem_Icc, not_and_or, not_le] at hx
  unfold cut step
  rcases hx with h|h
  · rw [smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_self]
  · rw [smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), sub_self]
lemma cut_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cut :=
  (smoothTransition.contDiff.comp (by fun_prop)).sub (smoothTransition.contDiff.comp (by fun_prop))
def X (m : ℕ) : ℝ := exp (m+1)
def u (m : ℕ) : ℝ := (m+1 : ℝ)⁻¹
lemma X_ge (m : ℕ) : 2 ≤ X m := by
  unfold X; linarith [add_one_le_exp (m+1)]
lemma one_le_X (m : ℕ) : 1 ≤ X m := (by norm_num : (1 : ℝ) ≤ 2).trans (X_ge m)
lemma X_pos (m : ℕ) : 0 < X m := exp_pos _
lemma u_pos (m : ℕ) : 0 < u m := by unfold u; positivity
lemma u_le (m : ℕ) : u m ≤ 1 := inv_le_one_of_one_le₀ (by simp)
def wt (n m : ℕ) := cut (logAt (X m) n)
variable {n : ℕ}
lemma logAt_X (m : ℕ) (hn : 2 ≤ n) :
    logAt (X m) n = log n - (m+1) := by
  rw [logAt, log_div (by positivity) (X_pos m).ne', X, log_exp]
lemma hasSum_wt (hn : 2 ≤ n) : HasSum (wt n) 1 := by
  let f (m : ℕ) := step (log n - m)
  have h₀ : f 0 = 1 := by
    have := log_le_log (by norm_num) (show (2 : ℝ) ≤ n by exact_mod_cast hn)
    exact smoothTransition.one_of_one_le (by
      push_cast
      linarith [one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num)])
  have hwt (m : ℕ) : wt n m = f m - f (m+1) := by
    rw [wt, logAt_X m hn, cut]
    simp [f, ← sub_sub]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun m => show 0 ≤ wt n m from cut_nonneg _) _).mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (log n))]
    with m hm
  have hm' : f m = 0 := smoothTransition.zero_of_nonpos (by linarith)
  simp only [hwt, Finset.sum_range_sub', hm', h₀, sub_zero]
def height (s : ℂ) : ℝ := 2 + |s.im|
lemma one_le_height (s : ℂ) : 1 ≤ height s := by unfold height; linarith [abs_nonneg s.im]
lemma height_pos (s : ℂ) : 0 < height s := by unfold height; positivity
def amp (p : ℝ × ℝ) (x : ℝ) : ℂ :=
  ↑(cut x / (1+p.1*x) * exp ((1-p.2)*x))
lemma amp_zero (p : ℝ × ℝ) {x : ℝ} (hx : x ∉ window) : amp p x = 0 := by
  simp [amp, cut_eq_zero hx]
lemma amp_joint {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 1) (x : ℝ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry amp) (p,x) := by
  by_cases hx : x ∈ window
  · have hd : 0 < 1+p.1*x := by nlinarith [hp.1,hp.2,hx.1]
    unfold amp Function.uncurry
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp
    refine (((cut_contDiff.comp contDiff_snd).contDiffAt.div (by fun_prop) hd.ne').mul (by fun_prop))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt
      (compact.isClosed.isOpen_compl.mem_nhds hx)] with z hz using amp_zero _ hz
lemma amp_smooth {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 1) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (amp p) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (amp_joint hp x).comp x (contDiffAt_const.prodMk contDiffAt_id)
lemma amp_iter {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 1) (x : ℝ) (j : ℕ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : (ℝ × ℝ) × ℝ ↦ iteratedDeriv j (amp z.1) z.2) (p,x) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using! (amp_joint hp x)
  | succ j ih =>
    simp_rw [iteratedDeriv_succ]
    apply ContDiffAt.clm_apply _ contDiffAt_const
    apply ContDiffAt.fderiv (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) _ contDiffAt_snd (by simp)
    exact ContDiffAt.comp (f := fun z ↦ (z.1.1, z.2)) ((p,x),x) ih (contDiffAt_fst.fst.prodMk contDiffAt_snd)
lemma amp_bound (a b : ℝ) (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ p ∈ (Icc 0 1 ×ˢ Icc a b), ∀ x, ‖iteratedDeriv j (amp p) x‖ ≤ C := by
  have h : IsCompact (((Icc 0 1 : Set ℝ) ×ˢ Icc a b) ×ˢ window) :=
    (isCompact_Icc.prod isCompact_Icc).prod compact
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn
    (fun z hz ↦ (amp_iter hz.1.1 z.2 j).continuousAt.continuousWithinAt)
  refine ⟨max C 1, by positivity, fun p hp x ↦ ?_⟩
  by_cases hx : x ∈ window
  · exact (hC (p,x) ⟨hp,hx⟩).trans (le_max_left ..)
  · have hf : amp p =ᶠ[𝓝 x] 0 := by
      filter_upwards [compact.isClosed.isOpen_compl.mem_nhds hx] with y hy using amp_zero p hy
    rw [hf.iteratedDeriv_eq, iteratedDeriv_const_zero, norm_zero]
    positivity
def osc (s : ℂ) (x : ℝ) : ℂ := Complex.exp (-Complex.I * s.im * x)
lemma osc_smooth (s : ℂ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (osc s) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
lemma osc_iter (s : ℂ) (j : ℕ) :
    iteratedDeriv j (osc s) = fun x ↦ (-Complex.I * s.im)^j * osc s x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    let z := -Complex.I * s.im
    have h := (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul z).cexp.const_mul (z^j)).deriv
    simpa [osc, z, pow_succ, mul_comm, mul_left_comm, mul_assoc] using h
lemma osc_bound (s : ℂ) (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (osc s) x‖ ≤ height s ^ j := by
  rw [osc_iter]
  simp [osc, Complex.norm_exp]
  exact pow_le_pow_left₀ (abs_nonneg _) (by unfold height; linarith) _
def ψ (m : ℕ) (s : ℂ) := amp (u m,s.re) * osc s
lemma ψ_smooth (m : ℕ) (s : ℂ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ m s) :=
  (amp_smooth ⟨(u_pos m).le,u_le m⟩).mul (osc_smooth s)
lemma ψ_support (m : ℕ) (s : ℂ) : Function.support (ψ m s) ⊆ window :=
  fun _ hx ↦ by_contra fun hn ↦ hx (by simp [ψ, amp_zero _ hn])
lemma ψ_bound (a b : ℝ) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (m : ℕ) (s : ℂ), s.re ∈ Icc a b →
      ∀ j ≤ k, ∀ x, ‖iteratedDeriv j (ψ m s) x‖ ≤ height s ^ j * C := by
  choose C hC hb using amp_bound a b
  let D (j : ℕ) := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * C i
  have hd (j) : 0 ≤ D j := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hC _).le
  refine ⟨max (∑ j ∈ Finset.range (k+1), D j) 1, by positivity, fun m s hs j hj x ↦ ?_⟩
  have h := Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.trans (le_max_left ..)) (pow_nonneg (height_pos s).le _))
  have hu : (u m,s.re) ∈ Icc 0 1 ×ˢ Icc a b := ⟨⟨(u_pos m).le,u_le m⟩,hs⟩
  have hle : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  unfold D
  rw [ψ, iteratedDeriv_mul ((amp_smooth hu.1).contDiffAt.of_le hle)
    ((osc_smooth s).contDiffAt.of_le hle), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have := hC i
  gcongr
  · exact hb _ _ hu x
  · exact (osc_bound ..).trans (pow_le_pow_right₀ (one_le_height s) (Nat.sub_le ..))
lemma ψ_eq (m : ℕ) (s : ℂ) (x : ℝ) :
    ψ m s x = (cut x : ℂ) / (1+u m*x) * Complex.exp ((1-s) * x) := by
  unfold ψ amp osc
  rw [Pi.mul_apply]
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  linear_combination (-(x:ℂ)) * Complex.re_add_im s
lemma ψ_identity (m : ℕ) (s : ℂ) (hn : 2 ≤ n) (c : ℂ) :
    (wt n m : ℂ) * (c * (n:ℂ)^(-s)) =
      (X m : ℂ) ^ (1-s) * u m * ((weight n : ℂ) * c * ψ m s (logAt (X m) n)) := by
  let x := logAt (X m) n
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : ((log n : ℝ) : ℂ) ≠ 0 := by
    have : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
    exact_mod_cast this.ne'
  have hu : (u m : ℂ) ≠ 0 := by exact_mod_cast (u_pos m).ne'
  have hden : (1:ℂ)+u m*x = u m*(log n : ℝ) := by
    norm_cast
    rw [show x = _ from logAt_X m hn, u]
    field_simp
    ring
  have hex : (X m : ℂ) ^ (1-s) * Complex.exp ((1-s)*x) =
      (n:ℂ) * (n:ℂ)^(-s) := by
    rw [show (n:ℂ) * (n:ℂ)^(-s) = (n:ℂ)^(1-s) by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hn0, Complex.cpow_one]]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (X_pos m).ne'),
      ← Complex.ofReal_log (X_pos m).le, ← Complex.exp_add, Complex.cpow_def_of_ne_zero hn0]
    congr 1
    have he := Complex.ofReal_log (Nat.cast_nonneg (α := ℝ) n)
    rw [Complex.ofReal_natCast] at he
    rw [show x = _ from logAt_X m hn, X, log_exp, Complex.ofReal_sub, he]
    ring
  rw [ψ_eq, wt, weight, Complex.ofReal_div, Complex.ofReal_natCast, hden]
  field_simp
  linear_combination -(cut x : ℂ) * c * hex
variable (d : ℕ → ℂ)
def block (m : ℕ) (s : ℂ) :=
  ∑ n ∈ (finite_points (X_pos m) compact).toFinset, (wt n m : ℂ) * (d n * (n:ℂ)^(-s))
lemma diff_block (m : ℕ) : Differentiable ℂ (block d m) := by
  intro s
  apply DifferentiableAt.fun_sum
  intro n hn
  have hn' : 2 ≤ n := ((Set.Finite.mem_toFinset _).mp hn).1
  apply DifferentiableAt.const_mul
  exact ((differentiableAt_id.neg).const_cpow (.inl (by
    exact_mod_cast (show n ≠ 0 by omega)))).const_mul _
lemma block_eq (m : ℕ) (s : ℂ) :
    block d m s = (X m : ℂ) ^ (1-s) * u m * test d (X m) (ψ m s) := by
  rw [test_sum _ (X_pos m) compact (ψ_support m s), Finset.mul_sum]
  exact Finset.sum_congr rfl fun n hn ↦ ψ_identity m s (((Set.Finite.mem_toFinset _).mp hn).1) _
def first (s : ℂ) := ∑' m, block d m s
variable {d}
lemma agree (hd : ∀ n, n < 2 → d n = 0) {s A : ℂ}
    (hs : HasSum (fun n ↦ d n * (n:ℂ)^(-s)) A) : first d s = A := by
  let f (n : ℕ) := d n * (n:ℂ)^(-s)
  let g (n m : ℕ) := (wt n m : ℂ) * f n
  have hrow (n) : HasSum (g n) (f n) ∧ HasSum (fun m ↦ ‖g n m‖) ‖f n‖ := by
    rcases lt_or_ge n 2 with h|h
    · simp [g,f,hd _ h,hasSum_zero]
    · constructor
      · simpa [g] using (Complex.hasSum_ofReal.mpr (hasSum_wt h)).mul_right (f n)
      · simpa only [g, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (show 0 ≤ wt n _ from cut_nonneg _), one_mul]
          using (hasSum_wt h).mul_right ‖f n‖
  have habs : Summable (Function.uncurry g) := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun n => (hrow n).2.summable,
        hs.summable.norm.congr (fun n => (hrow n).2.tsum_eq.symm)⟩
  have hb (m) : block d m s = ∑' n, g n m := by
    symm
    refine tsum_eq_sum fun n hn ↦ ?_
    rcases lt_or_ge n 2 with h|h
    · simp [g,f,hd _ h]
    · have hw : wt n m = 0 :=
        cut_eq_zero fun hw ↦ hn ((Set.Finite.mem_toFinset _).mpr ⟨h,hw⟩)
      simp [g,hw]
  rw [first, tsum_congr hb, habs.tsum_comm, tsum_congr (fun n ↦ (hrow n).1.tsum_eq)]
  exact hs.tsum_eq
end CurveBSD.BSDSpec.Trace.Log.Mellin
end
end
