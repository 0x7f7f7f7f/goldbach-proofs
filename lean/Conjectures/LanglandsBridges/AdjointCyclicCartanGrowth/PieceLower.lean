import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Piece
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Serre

noncomputable section
open scoped Classical
open EIC
namespace ACG

variable {K : Type} [Field K] {d : Bool} {a : L} {v : V8 K}

private theorem piece_e_nonneg (i : I) : Nonneg (e i) := by
  intro j
  unfold e
  split <;> omega

theorem Piece.positive (hv : Piece K d a v) (hne : v ≠ 0) : Positive a := by
  induction hv with
  | zero _ => exact (hne rfl).elim
  | @add _ x y _ _ ihx ihy =>
    by_cases h : x = 0
    · exact ihy (fun hy => hne (by rw [h, hy, add_zero]))
    · exact ihx h
  | smul t _ ih =>
    exact ih (fun h => hne (by rw [h, smul_zero]))
  | one i => exact ⟨piece_e_nonneg i, rt_ne_zero (rt_e i)⟩
  | grow i _ ih =>
    have hp := ih (fun h => hne (by rw [h, lie_zero]))
    refine ⟨fun j => add_nonneg (piece_e_nonneg i j) (hp.1 j), ?_⟩
    intro h
    have he : 0 < e i i := by simp [e]
    exact (add_pos_of_pos_of_nonneg he (hp.1 i)).ne' (congrFun h i)

theorem Piece.cartan (hv : Piece K d a v) (i : I) :
    ⁅sh K i, v⁆ = ((eps d * ip (e i) a : ℤ) : K) • v := by
  induction hv with
  | zero _ => rw [lie_zero, smul_zero]
  | add _ _ ihx ihy => rw [lie_add, ihx, ihy, smul_add]
  | smul t _ ih => rw [lie_smul, ih, smul_comm]
  | one j => exact sh_sx K d i j
  | grow j _ ih =>
    rw [leibniz_lie, sh_sx K d i j, smul_lie, ih, lie_smul, ip_add_right,
      mul_add, Int.cast_add, add_smul]

private theorem piece_opposite (K : Type) [Field K] (d : Bool) (i j : I) :
    ⁅SX K (!d) i, SX K d j⁆ = if i = j then (eps (!d) : K) • sh K i else 0 := by
  simpa only [Bool.not_not] using sx_opp K (!d) i j

/-- In a bracket of length at least two, both terms of the Jacobi expansion
have the lowered degree. If the tail lowers to a Cartan generator, its bracket
with the head is a scalar multiple of the head. -/
private theorem piece_lower_grow (i j : I) (hv : Piece K d a v)
    (hl : a ≠ e i → Piece K d (a - e i) ⁅SX K (!d) i, v⁆)
    (ho : a = e i → ∃ t : K, ⁅SX K (!d) i, v⁆ = t • sh K i) :
    Piece K d (e j + a - e i) ⁅SX K (!d) i, ⁅SX K d j, v⁆⁆ := by
  rw [leibniz_lie]
  apply Piece.add
  · rw [piece_opposite]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, add_sub_cancel_left, smul_lie, hv.cartan i]
      exact Piece.smul _ (Piece.smul _ hv)
    · rw [ite_eq_right hij, zero_lie]
      exact Piece.zero _
  · by_cases ha : a = e i
    · obtain ⟨t, ht⟩ := ho ha
      rw [ha, add_sub_cancel_right, ht, lie_smul, ← lie_skew (SX K d j) (sh K i),
        sh_sx K d i j, ← neg_smul]
      exact Piece.smul _ (Piece.smul _ (Piece.one j))
    · rw [add_sub_assoc]
      exact Piece.grow j (hl ha)

private theorem piece_lower_cases (hv : Piece K d a v) (i : I) :
    (a ≠ e i → Piece K d (a - e i) ⁅SX K (!d) i, v⁆) ∧
    (a = e i → ∃ t : K, ⁅SX K (!d) i, v⁆ = t • sh K i) := by
  induction hv with
  | zero _ =>
    rw [lie_zero]
    exact ⟨fun _ => Piece.zero _, fun _ => ⟨0, (zero_smul K _).symm⟩⟩
  | add _ _ ihx ihy =>
    rw [lie_add]
    refine ⟨fun h => Piece.add (ihx.1 h) (ihy.1 h), ?_⟩
    intro h
    obtain ⟨s, hs⟩ := ihx.2 h
    obtain ⟨t, ht⟩ := ihy.2 h
    exact ⟨s + t, by rw [hs, ht, add_smul]⟩
  | smul t _ ih =>
    rw [lie_smul]
    refine ⟨fun h => Piece.smul t (ih.1 h), ?_⟩
    intro h
    obtain ⟨s, hs⟩ := ih.2 h
    exact ⟨t * s, by rw [hs, mul_smul]⟩
  | one j =>
    rw [piece_opposite]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact ⟨fun h => (h rfl).elim, fun _ => ⟨_, rfl⟩⟩
    · rw [ite_eq_right hij]
      exact ⟨fun _ => Piece.zero _, fun _ => ⟨0, (zero_smul K _).symm⟩⟩
  | grow j hv ih =>
    have hp := piece_lower_grow i j hv ih.1 ih.2
    refine ⟨fun _ => hp, ?_⟩
    intro h
    rw [h, sub_self] at hp
    refine ⟨0, ?_⟩
    rw [zero_smul]
    by_contra hne
    exact (hp.positive hne).2 rfl

theorem Piece.lower (hv : Piece K d a v) (i : I) (ha : a ≠ e i) :
    Piece K d (a - e i) ⁅SX K (!d) i, v⁆ :=
  (piece_lower_cases hv i).1 ha

theorem Piece.lower_one (hv : Piece K d a v) (i : I) (ha : a = e i) :
    ∃ t : K, ⁅SX K (!d) i, v⁆ = t • sh K i :=
  (piece_lower_cases hv i).2 ha

end ACG
