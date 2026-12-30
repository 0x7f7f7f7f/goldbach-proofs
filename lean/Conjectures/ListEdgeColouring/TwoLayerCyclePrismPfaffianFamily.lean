import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Regular
import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Trace
import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Compat

theorem Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily : (by
  classical
  exact ∀ (p : ℕ), Nat.Prime p → Odd p →
    let V : Type := Fin (2 * p)
    let E : Type := {e : Sym2 V // ¬ e.IsDiag}
    let ends : E → Sym2 V := Subtype.val
    let adjGp (a b : V) : Prop :=
      (a.val / p = b.val / p ∧ ((a.val % p + 1) % p = b.val % p ∨ (b.val % p + 1) % p = a.val % p)) ∨
      (a.val / p ≠ b.val / p ∧ a.val % p ≠ b.val % p)
    let GpEdges : Finset E := Finset.univ.filter (fun e =>
      ∃ a b : V, e.val = s(a, b) ∧ adjGp a b)
    let Adj (e f : E) : Prop := e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper (S : Finset E) (c : E → ℕ) : Prop := ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Sol (S : Finset E) (L : E → Finset ℕ) : Prop := ∃ c, Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Exact (S : Finset E) (k : ℕ) (L : E → Finset ℕ) : Prop := ∀ e ∈ S, (L e).card = k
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
    let domIdx (i : Fin (p - 2)) : Fin p := ⟨i.val + 2, by have := i.isLt; omega⟩
    let Ω : ℤ :=
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (p - 2)))).filter
          (fun σ => Function.Injective (fun i : Fin (p - 2) =>
            ((domIdx (σ i)).val : ZMod p) - ((domIdx i).val : ZMod p))),
        (Equiv.Perm.sign σ : ℤ)
    Reg GpEdges (p + 1) ∧
    PfaffSum (Function.Embedding.refl V) GpEdges (p + 1) ≡ -2 * Ω [ZMOD (p : ℤ)] ∧
    ((-2 * Ω) ≡ (1 : ℤ) [ZMOD (p : ℤ)] → ∀ L : E → Finset ℕ, Exact GpEdges (p + 1) L → Sol GpEdges L)) := by
  classical
  intro p hp ho
  let : Fact p.Prime := ⟨hp⟩
  rw [two_mul]
  intro V E ends adj G Adj Proper Sol Exact Star Par Reg Act PM Facts Cross MS PF domIdx Ω
  obtain ⟨hr,ha,he⟩ := Prism.regular ho
  have hf : (StarterResearch.edgeEquiv p).finsetCongr G = Prism.graph p := he
  have ht : LecCross.PF ends (Function.Embedding.refl V) G (p+1) =
      LecCross.PF (Prism.en p) (Prism.ord p) (Prism.graph p) (p+1) := by
    rw [← hf]
    exact (StarterEquivTransport.PF_map (StarterResearch.finToLayers p)
      (StarterResearch.edgeEquiv p) ends (Prism.en p) (fun _ => rfl)
      (Function.Embedding.refl V) G _).symm
  have hh : LecCross.PF ends (Function.Embedding.refl V) G (p+1) ≡ -2 * Ω [ZMOD (p : ℤ)] := by
    rw [ht,← ZMod.intCast_eq_intCast_iff]
    exact Prism.trace ho
  obtain ⟨reg,eq⟩ := Prism.compat (p+p) G (p+1) (Function.Embedding.refl V)
  have hpf : PF (Function.Embedding.refl V) G (p+1) = LecCross.PF ends (Function.Embedding.refl V) G (p+1) := eq
  refine ⟨reg hr,?_,?_⟩
  · rw [hpf]
    exact hh
  intro h L hL
  have hn : LecCross.PF ends (Function.Embedding.refl V) G (p+1) ≠ 0 := by
    intro heq
    have h0 := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hh.trans h)
    rw [heq,Int.cast_zero,Int.cast_one] at h0
    exact zero_ne_one h0
  exact LecCross.paint_lists (g := ends) (fun e => e.property) ha hr hn L hL
