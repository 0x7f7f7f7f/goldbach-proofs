import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Defs


open Finset
open scoped Classical
namespace Prism

/- Compare the concrete finite decision procedures in the statement with
   the generic crossing bridge of chan1h. -/
private theorem same_filter {α : Type} {s : Finset α} {P : α → Prop}
    {i j : DecidablePred P} : @Finset.filter α P i s = @Finset.filter α P j s := by
  rw [Subsingleton.elim i j]

private theorem same_union {α : Type} {s : Finset (Finset α)}
    {i j : DecidableEq α} : @Finset.biUnion _ _ i s id = @Finset.biUnion _ _ j s id := by
  rw [Subsingleton.elim i j]

theorem compat (m : ℕ) :
    let V : Type := Fin (m)
    let E : Type := {e : Sym2 V // ¬ e.IsDiag}
    let ends : E → Sym2 V := Subtype.val
    let Adj (e f : E) : Prop := e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Star (S : Finset E) (v : V) := S.filter (fun e => v ∈ ends e)
    let Par (S : Finset E) (e : E) := S.filter (fun f => ends f = ends e)
    let Reg (S : Finset E) (k : ℕ) : Prop :=
      ∀ e ∈ S, (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
    let ActV (S : Finset E) : Finset V := S.biUnion (fun e => (ends e).toFinset)
    let IsPM (S M : Finset E) : Prop :=
      M ⊆ S ∧ (∀ e ∈ M, ∀ f ∈ M, ¬ Adj e f) ∧ ∀ v ∈ ActV S, ∃ e ∈ M, v ∈ ends e
    let OneFacts (S : Finset E) (k : ℕ) := Finset.univ.filter (fun F : Finset (Finset E) =>
      F.card = k ∧ F.biUnion id = S ∧ (∀ M ∈ F, IsPM S M) ∧
      ∀ M ∈ F, ∀ N ∈ F, M ≠ N → Disjoint M N)
    let CrossPair {n : ℕ} (ord : Fin n ↪ V) (P : Finset E) : Prop :=
      ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
        ∃ e ∈ P, ∃ f ∈ P, ends e = s(ord a, ord c) ∧ ends f = s(ord b, ord d)
    let MatchSgn {n : ℕ} (ord : Fin n ↪ V) (M : Finset E) : ℤ :=
      (-1 : ℤ) ^ ((M.powersetCard 2).filter (CrossPair ord)).card
    let PfaffSum {n : ℕ} (ord : Fin n ↪ V) (S : Finset E) (k : ℕ) : ℤ :=
      ∑ F ∈ OneFacts S k, ∏ M ∈ F, MatchSgn ord M
    ∀ (S : Finset E) (k : ℕ) (o : Fin m ↪ V),
    (LecCross.Reg ends S k → Reg S k) ∧ PfaffSum o S k = LecCross.PF ends o S k := by
  intro V E ends Adj Star Par Reg Act PM Facts Cross MS PF S k o
  have hs (v) : Star S v = LecCross.Star ends S v := same_filter
  have hp (e) : Par S e = LecCross.Par ends S e := same_filter
  have ha : Act S = LecCross.Act ends S := by
    ext v
    simp only [Act, LecCross.vertex, mem_biUnion, Sym2.mem_toFinset]
  have pm (M) : PM S M ↔ LecCross.PM ends S M := by
    dsimp only [PM]
    rw [ha]
  have hf : Facts S k = LecCross.Facts ends S k := by
    ext F
    simp only [Facts, LecCross.Facts,mem_filter,mem_univ,true_and,pm]
    exact and_congr Iff.rfl (and_congr (iff_of_eq (congrArg (· = S) same_union)) Iff.rfl)
  constructor
  · intro h e he
    specialize h e he
    simp only [hp, hs]
    exact h
  unfold PF LecCross.PF
  rw [hf]
  refine sum_congr rfl fun F _ => prod_congr rfl fun M _ => ?_
  exact congrArg (fun s : Finset (Finset E) => (-1 : ℤ)^s.card) same_filter
end Prism
