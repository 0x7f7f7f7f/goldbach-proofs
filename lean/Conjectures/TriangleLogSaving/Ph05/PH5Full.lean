import Conjectures.TriangleLogSaving.Ph05.PH5AllPackets
import Conjectures.TriangleLogSaving.Ph05.PH5Coordinates
import Conjectures.TriangleLogSaving.Ph05.PH5FFFCommon
import Conjectures.TriangleLogSaving.Ph05.PH5FFFLater
import Conjectures.TriangleLogSaving.Ph05.PH5FFFPlan1F
import Conjectures.TriangleLogSaving.Ph05.PH5FFFPlan2H
import Conjectures.TriangleLogSaving.Ph05.PH5FFFPlan3H
import Conjectures.TriangleLogSaving.Ph05.PH5FFFPlan4
import Conjectures.TriangleLogSaving.Ph05.PH5FFFSheet0
import Conjectures.TriangleLogSaving.Ph05.PH5FFProof0
import Conjectures.TriangleLogSaving.Ph05.PH5FFProof1
import Conjectures.TriangleLogSaving.Ph05.PH5FFProof2
import Conjectures.TriangleLogSaving.Ph05.PH5FFProof3
import Conjectures.TriangleLogSaving.Ph05.PH5FFProof4
import Conjectures.TriangleLogSaving.Ph05.PH5Geometry
import Conjectures.TriangleLogSaving.Ph05.PH5LeafAux
import Conjectures.TriangleLogSaving.Ph05.PH5LeafData0
import Conjectures.TriangleLogSaving.Ph05.PH5LeafData2
import Conjectures.TriangleLogSaving.Ph05.PH5LeafData3
import Conjectures.TriangleLogSaving.Ph05.PH5Members
import Conjectures.TriangleLogSaving.Ph05.PH5RestTheory
import Conjectures.TriangleLogSaving.Ph05.PH5SupportScalar
import Conjectures.TriangleLogSaving.Ph05.PH5TwoDone
import Conjectures.TriangleLogSaving.Ph05.PH5TwoRecover
import Conjectures.TriangleLogSaving.Ph05.PH5TwoTypes

/- PH5SupportFF -/
section
namespace F.PH5Support.FreePair
open Finset

theorem checked : Checked := by
  intro p
  fin_cases p
  · exact sweep0
  · exact sweep1
  · exact sweep2
  · exact sweep3
  · exact sweep4

theorem geometric : Geometric := by
  intro p
  fin_cases p
  · exact geo0
  · exact geo1
  · exact geo2
  · exact geo3
  · exact geo4

theorem free {p : Fin 5} {n i j : ℕ} {t : Finset ℕ} {y : ℕ → ℝ}
    (hn : n < keyCount p) (h : Pattern p (keySet p n) {i,j} t)
    (hr : ∀ x ∈ keySet p n, x ∉ t → rowGood y (coef p x))
    (hi : i ∈ freeRows) (hj : j ∈ freeRows) (hij : i ≠ j) :
    Minor y {(i,175,175),(j,175,175)} :=
  from_checks checked geometric hn h hr hi hj hij

end F.PH5Support.FreePair
end

/- PH5LeafTables -/
section
namespace F.PH5Support.LeafCase
theorem boards (p : Fin 5) : Board p := by
  fin_cases p
  · exact board0
  · exact board1
  · exact board2
  · exact board3
  · exact board4
end F.PH5Support.LeafCase
end

/- PH5FFF -/
section
namespace F.PH5Support.Batch
open Finset

theorem FFF.all_tickets {p : Fin 5} {n e : ℕ} (hn : n < keyCount p)
    (he : e ∈ keySet p n) : FFF.Ticket p n e := by
  fin_cases p
  · exact FFF.tickets (p := 0) FFF.valid0 FFF.linked0 hn he
  · exact FFF.tickets (p := 1) FFF.valid1 FFF.linked1 hn he
  · exact FFF.tickets (p := 2) FFF.valid2 FFF.linked2 hn he
  · exact FFF.tickets (p := 3) FFF.valid3 FFF.linked3 hn he
  exact FFF.tickets (p := 4) FFF.valid4 FFF.linked4 hn he

theorem fff {p : Fin 5} {n : ℕ} {s t : Finset ℕ} {y : ℕ → ℝ}
    (hn : n < keyCount p) (h : Pattern p (keySet p n) s t) (hy : Residual s y)
    (hr : ∀ x ∈ keySet p n, x ∉ t → rowGood y (coef p x))
    (hc : ∃ (g : Family) (b : Branch), familyOk p.val g = true ∧ b ∈ g.kids ∧
      orient (keySet p n) ∈ b.choices ∧ (keySet p n).image rep = {g.a,g.b,g.c,b.fourth}) :
    ∀ i ∈ freeRows, ∀ j ∈ freeRows, ∀ k ∈ freeRows, i ≠ j → i ≠ k → j ≠ k →
      s = {i,j,k} → Minor y {(i,175,175),(j,175,175),(k,175,175)} := by
  intro i hi j hj k hk
  exact FFF.three_free hn h hy hr hc (fun _ he => FFF.all_tickets hn he) hi hj hk

end F.PH5Support.Batch
end

/- PH5Approved -/
section
namespace F.PH5Support

/-- The representative rows cover every orientation.  Depending on the size
of the support we use a scalar, a small minor, or the crossing triangle. -/
theorem approve_with_packets
    (passed : ∀ p : Fin 5, (Batch.groupList p).all (Batch.familyOk p.val) = true)
    {p : Fin 5} {i : ℕ} (h : i < keyCount p) : Reject p (keySet p i) (coef p) := by
  obtain ⟨g,hg,b,hb,ho,hr⟩ := Batch.member h
  have gp : ∃ g b, Batch.familyOk p.val g = true ∧ b ∈ g.kids ∧
      orient (keySet p i) ∈ b.choices ∧ (keySet p i).image rep = {g.a,g.b,g.c,b.fourth} :=
    ⟨g,b,List.all_eq_true.mp (passed p) g hg,hb,ho,hr⟩
  apply reject_sorted_by_size
  · intro s t hp _ _ y hy h0
    refine ⟨?_,?_,?_,?_,Batch.fff h hp hy h0 gp,?_,
      (LeafCase.boards p).cgl h hp h0,(LeafCase.boards p).fll h hp h0⟩
    · intro a ha he
      subst s
      exact Scalar.free (key_card h) (extra_available h) hp h0 ha
    · intro a ha c hc hac he
      subst s
      exact FreePair.free h hp h0 ha hc hac
    · intro a ha c hc hac he
      subst s
      exact Scalar.big (key_card h) (extra_available h) (not_both h) hp h0 ha hc hac
    · intro u a ha c hc hac he
      subst s
      exact Scalar.leaf (key_card h) (extra_available h) hp h0 ha hc hac
    · intro r j k v he
      exact Two.recover Two.primary h v
        (hp.outside3 v.2.2.2.1.ne (v.2.2.2.1.trans v.2.2.2.2).ne v.2.2.2.2.ne he)
        hy.large h0
  · intro s hp hs y hy h0
    exact (Batch.faceMinor h hp hs hy (fun x hx _ => h0 x hx) gp).elim
      (fun f => faceRest_minor h f hy h0) id

theorem approved_index {p : Fin 5} {i : ℕ} (h : i < keyCount p) :
    Reject p (keySet p i) (coef p) :=
  approve_with_packets Batch.group_cert h

end F.PH5Support
end
