import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.BaseFan
import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Fan
import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Turn
import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Defs

noncomputable section
open Finset StarterTwoLayer StarterResearch
open scoped Classical
namespace Prism
variable {p : ℕ} [Fact p.Prime]

/- Two-layer translations adapted from dts0's StarterFixedCrossSign.
   We apply the crossing bridge of chan1h to the prism construction of Sebastian Sonntag. -/

private def rot (s : Shift p) : Equiv.Perm (V2 p) :=
  (finToLayers p).trans ((StarterTwoLayer.translate s).trans (finToLayers p).symm)

private theorem rot_apply (s : Shift p) (i : V2 p) :
    ord p (rot s i) = StarterTwoLayer.translate s (ord p i) :=
  (finToLayers p).apply_symm_apply _

private theorem rot_pow (s : Shift p) (n : ℕ) : rot s ^ n = rot (n • s) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_nsmul]
    apply Equiv.ext
    intro i
    apply (ord p).injective
    rw [rot_apply, translate_zero, Equiv.Perm.one_apply]
  | succ n ih =>
    rw [pow_succ, ih, succ_nsmul]
    apply Equiv.ext
    intro i
    apply (ord p).injective
    rw [Equiv.Perm.mul_apply, rot_apply, rot_apply, rot_apply, translate_add]

private theorem rot_sign (ho : Odd p) (s : Shift p) : (Equiv.Perm.sign (rot s) : ℤ) = 1 := by
  have h : rot s ^ p = 1 := by
    have h0 : p • s = 0 := by apply Prod.ext <;> simp [nsmul_eq_mul]
    rw [rot_pow, h0, ← zero_nsmul s, ← rot_pow, pow_zero]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (rot s)) with h'|h'
  · simp [h']
  · have hh := congrArg Equiv.Perm.sign h
    rw [map_pow, map_one, h', Odd.neg_one_pow ho] at hh
    norm_num at hh

-- Pull the vertex order back so the perfect matching stays at the original fan.
private theorem moved_sign (ho : Odd p) (s : Shift p) {M : Finset (Edge p)} (hM : perfect M) :
    LecCross.MS (en p) (ord p) (matchImage s M) =
      LecCross.σ (en p) (ord p) (rot s) M * LecCross.MS (en p) (ord p) M := by
  let o' := (rot s)⁻¹.toEmbedding.trans (ord p)
  have hop (i : V2 p) : StarterTwoLayer.translate s (o' i) = ord p i := by
    change StarterTwoLayer.translate s (ord p ((rot s)⁻¹ i)) = _
    rw [← rot_apply]
    simp
  have hm : LecCross.Move (en p) univ o' (ord p) (edgeTranslate s).toEmbedding := by
    refine ⟨map_univ_equiv _, ?_⟩
    intro e _ i j
    change e.val = s(o' i, o' j) ↔ e.val.map (StarterTwoLayer.translate s) = s(ord p i, ord p j)
    rw [← hop i, ← hop j, ← Sym2.map_mk]
    exact ((Sym2.map.injective (StarterTwoLayer.translate s).injective).eq_iff).symm
  have hpm : LecCross.PM (en p) M M := by
    refine ⟨Subset.rfl, ?_, fun v _ => (hM v).exists⟩
    intro e he f hf
    rintro ⟨hne,v,hv,hv'⟩
    exact hne (perfect_edge_unique hM he hf hv hv')
  have hact : univ.map (ord p) = LecCross.Act (en p) M := by
    rw [map_univ_equiv]
    exact (eq_univ_of_forall fun v => LecCross.vertex.mpr (hM v).exists).symm
  have he := LecCross.ms_move (fun e : Edge p => e.2) hact (rot s) hpm
  rw [rot_sign ho, one_mul] at he
  exact (hm.ms (M := M) (subset_univ _)).trans he

private def pos (b : Bool) (x : ZMod p) := (finToLayers p).symm (b,x)

private theorem at_pos (b : Bool) (x : ZMod p) : ord p (pos b x) = (b,x) :=
  (finToLayers p).apply_symm_apply _

private theorem rot_pos (s : Shift p) (b : Bool) (x : ZMod p) :
    rot s (pos b x) = pos b (x + offset s b) := by
  apply (ord p).injective
  rw [rot_apply, at_pos, at_pos]
  rfl

private theorem pos_val (b : Bool) (x : ZMod p) :
    (pos b x).val = (if b then p else 0) + x.val := by
  obtain ⟨i, rfl⟩ := (ZMod.finEquiv p).surjective x
  have hv : (ZMod.finEquiv p i).val = i.val := by
    cases p with
    | zero => exact Fin.elim0 i
    | succ p => rfl
  rw [hv]
  cases b
  · have h : pos false (ZMod.finEquiv p i) = Fin.castAdd p i := by
      apply (finToLayers p).injective
      rw [finToLayers_left]
      exact at_pos _ _
    rw [h]
    simp
  · have h : pos true (ZMod.finEquiv p i) = Fin.natAdd p i := by
      apply (finToLayers p).injective
      rw [finToLayers_right]
      exact at_pos _ _
    rw [h]
    rfl

private theorem cross_lt (x y : ZMod p) : pos false x < pos true y := by
  rw [Fin.lt_def, pos_val, pos_val]
  simpa using (x.val_lt.trans_le (Nat.le_add_right p y.val))

private theorem inv_cross (s : Shift p) (x d : ZMod p) :
    ¬ LecCross.Inv (en p) (ord p) (rot s) (crossEdge x d) := by
  have he : en p (crossEdge x d) = s(ord p (pos false x), ord p (pos true (x+d))) := by
    rw [at_pos, at_pos]
    rfl
  rw [LecCross.inv_eq _ _ _ (cross_lt _ _) he, rot_pos, rot_pos]
  exact (cross_lt _ _).not_gt

-- A rim edge reverses precisely when the second endpoint wraps around its layer.
private theorem inv_rim (s : Shift p) (b : Bool) :
    LecCross.Inv (en p) (ord p) (rot s) (rim b 0) ↔ offset s b = -1 := by
  have he : en p (rim b 0) = s(ord p (pos b 0), ord p (pos b 1)) := by
    rw [at_pos, at_pos]
    simp [en, rim]
  have hl : pos b (0 : ZMod p) < pos b 1 := by
    rw [Fin.lt_def, pos_val, pos_val, ZMod.val_zero, ZMod.val_one]
    omega
  rw [LecCross.inv_eq _ _ _ hl he, rot_pos, rot_pos, zero_add, Fin.lt_def,
    pos_val, pos_val, Nat.add_lt_add_iff_left]
  generalize offset s b = x
  rw [← add_eq_zero_iff_eq_neg, add_comm x, ← ZMod.val_eq_zero]
  have hx := x.val_lt
  rw [ZMod.val_add, ZMod.val_one]
  by_cases h : 1 + x.val < p
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have hp : 1 < p := (Fact.out : p.Prime).one_lt
    rw [show 1 + x.val = p by omega, Nat.mod_self]
    omega

private theorem rim_lr (u v : ZMod p) : rim false u ≠ rim true v := by
  intro h
  have h' : s((false,u),(false,u+1)) = s((true,v),(true,v+1)) := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp h' with h|h <;> exact Bool.false_ne_true (congrArg Prod.fst h.1)

private def turn (x : ZMod p) : ℤ := if x = -1 then -1 else 1

private theorem fan_inversions (σ : Perm p) (s : Shift p) :
    LecCross.σ (en p) (ord p) (rot s) (fan σ 0) = turn s.1 * turn s.2 := by
  let T := univ.image fun i => crossEdge (z i) (diff σ i + 0)
  have ht (b : Bool) : rim b 0 ∉ T := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    exact rim_ne_cross _ _ _ _ hi.symm
  have hf : rim false (0:ZMod p) ∉ insert (rim true 0) T :=
    fun h => (mem_insert.mp h).elim (rim_lr _ _) (ht false)
  have hT : LecCross.σ (en p) (ord p) (rot s) T = 1 := by
    rw [LecCross.σ_prod]
    apply prod_eq_one
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact ite_eq_right (inv_cross _ _ _)
  rw [LecCross.σ_prod] at hT
  rw [LecCross.σ_prod, fan, prod_insert hf, prod_insert (ht true), hT, mul_one]
  simp only [inv_rim, turn, offset, Bool.false_eq_true, ite_false, ite_true]

private theorem fan_translate (σ : Perm p) (t : ZMod p) :
    fan σ t = matchImage (0,t) (fan σ 0) := by
  change fan σ t = (fan σ 0).map (edgeTranslate (0,t)).toEmbedding
  have hr (b : Bool) : edgeTranslate (0,t) (rim b 0) = rim b (offset (0,t) b) := by
    apply Subtype.ext
    change (s((b,0),(b,0+1)) : Sym2 (Vert p)).map (StarterTwoLayer.translate (0,t)) = _
    rw [Sym2.map_mk]
    simp [rim, StarterTwoLayer.translate, add_comm]
  rw [fan, fan, map_insert, map_insert, Equiv.toEmbedding_apply, Equiv.toEmbedding_apply,
    hr, hr, map_eq_image, image_image]
  have hc (i : Index p) :
      edgeTranslate (0,t) (crossEdge (z i) (diff σ i + 0)) = crossEdge (z i) (diff σ i + t) := by
    apply Subtype.ext
    change (s((false,z i),(true,z i + (diff σ i + 0))) : Sym2 (Vert p)).map
        (StarterTwoLayer.translate (0,t)) = _
    rw [Sym2.map_mk]
    simp [crossEdge, StarterTwoLayer.translate, offset, add_assoc]
  simp only [Function.comp_def, Equiv.toEmbedding_apply, hc]
  rfl

-- Each layer contributes the same product, even when both reversals coincide.
private theorem turns_product (t : ZMod p) :
    (∏ a : ZMod p, turn a * turn (a+t)) = 1 := by
  have he : (∏ a : ZMod p, turn (a+t)) = ∏ a : ZMod p, turn a :=
    Fintype.prod_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  rw [prod_mul_distrib, he, ← prod_mul_distrib]
  apply prod_eq_one
  intro x _
  unfold turn
  split <;> norm_num

private theorem fan_product (ho : Odd p) (σ : Perm p) (t : ZMod p) (hm : perfect (fan σ 0)) :
    (∏ a : ZMod p, LecCross.MS (en p) (ord p) (matchImage (diagonal a) (fan σ t))) =
    LecCross.MS (en p) (ord p) (fan σ 0) := by
  have h (a : ZMod p) :
      LecCross.MS (en p) (ord p) (matchImage (diagonal a) (fan σ t)) =
        (turn a * turn (a+t)) * LecCross.MS (en p) (ord p) (fan σ 0) := by
    rw [fan_translate, ← matchImage_add, moved_sign ho _ hm, fan_inversions]
    simp [diagonal]
  simp_rw [h]
  rw [prod_mul_distrib, turns_product, one_mul, prod_const, card_univ, ZMod.card]
  obtain ⟨n, hn⟩ := ho
  have hs := LecCross.square_ms (en p) (ord p) (fan σ 0)
  generalize LecCross.MS (en p) (ord p) (fan σ 0) = x at hs ⊢
  rw [hn, pow_succ, pow_mul]
  rw [sq, hs, one_pow, one_mul]

private theorem diag_out (σ : Perm p) (t d : ZMod p) :
    diagonalMatching d ∉ orbit (fan σ t) := by
  intro h
  obtain ⟨a, _, ha⟩ := mem_image.mp h
  have hr : rim false a ∈ diagonalMatching d := by
    rw [← ha]
    exact (in_turn σ t a _).mpr (.inl rfl)
  obtain ⟨x, _, hx⟩ := mem_image.mp hr
  exact rim_ne_cross _ _ _ _ hx.symm

private theorem opposite_parity (ho : Odd p) :
    (-1 : ℤ)^((p-1)/2) * (-1:ℤ)^((p-2).choose 2) = -1 := by
  have h2 := (Fact.out : p.Prime).two_le
  obtain ⟨n, hn⟩ := ho
  cases n with
  | zero => omega
  | succ k =>
    rw [show (p-1)/2 = k+1 by omega, Nat.choose_two_right,
      show p-2 = 2*k+1 by omega, Nat.add_sub_cancel, mul_left_comm,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [pow_succ, pow_mul, Odd.neg_one_pow (show Odd (2*k+1) from ⟨k, rfl⟩)]
    rw [mul_right_comm, LecCross.sq_sign _ (by decide : (-1:ℤ)*(-1)=1), one_mul]

theorem signs (ho : Odd p) (σ : Perm p) (t d : ZMod p) (h : Fit σ t d) :
    HE2weight p (train σ t d) = -(Equiv.Perm.sign σ : ℤ) := by
  -- The sign computation needs no further restriction on the cross differences.
  obtain ⟨_, _, _⟩ := h
  change (∏ M ∈ train σ t d, LecCross.MS (en p) (ord p) M) = _
  rw [train, prod_insert (diag_out σ t d), fixed_cross_sign p ho, orbit, prod_image
    (orbit_inj ho σ t).injOn, fan_product ho σ t (fan_perfect ho σ 0), baseFan ho σ,
    ← mul_assoc, opposite_parity ho, neg_one_mul]

end Prism
