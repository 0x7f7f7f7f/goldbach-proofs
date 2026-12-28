import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Intersection
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Arithmetic
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Cover2
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Series
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Principal

-- Twists.Orbits.Finite
section

/-!
For a nonscalar integral matrix fixing w = X+iY, c is nonzero and
a-d = 2cX, b = -c(X²+Y²). In the closed fundamental domain this bounds
the three integer coordinates tr, c, a-d. The determinant recovers b
and the sign Y > 0 distinguishes the unique point in the upper half-plane.
-/
namespace HqqPT.Orbits
open HqqPT.Orbit UpperHalfPlane Modular Modular.HqqCM HqqTwin
open scoped MatrixGroups
noncomputable section

variable {N n m : ℕ} {A B : MatInt} {x y z : Node} {P : Node → Prop} {S : Finset Node}

theorem lower_ne (h : Fixed n x) : x.1 1 0 ≠ 0 := by
  intro hc
  exact h.2.2 (x.1 1 1) (h.2.1.eq_smul_one (by simp [rowValue, hc]))

private theorem entries (h : Fixed n x) :
    (x.1 0 0 : ℝ) - x.1 1 1 = 2 * x.1 1 0 * x.2.re ∧
    (x.1 0 1 : ℝ) = - (x.1 1 0 : ℝ) * (x.2.re^2 + x.2.im^2) := by
  have e := (div_eq_iff (denom_ne_zero_of_det_pos h.2.1.1 x.2)).mp
    (isIsogeny_iff_div_eq.mp h.2.1)
  have hi := congrArg Complex.im e
  have hr := congrArg Complex.re e
  simp [rowValue] at hi hr
  have ha : (x.1 0 0 : ℝ) - x.1 1 1 = 2 * x.1 1 0 * x.2.re := by
    apply mul_right_cancel₀ x.2.im_pos.ne'
    linear_combination hi
  exact ⟨ha, by linear_combination hr - x.2.re * ha⟩

private theorem disc (h : Fixed n x) :
    (x.1.trace : ℝ)^2 + (2 * (x.1 1 0 : ℝ) * x.2.im)^2 = 4 * (x.1.det : ℝ) := by
  obtain ⟨ha, hb⟩ := entries h
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  push_cast
  rw [hb]
  linear_combination ((x.1 0 0 : ℝ) - x.1 1 1 + 2 * x.1 1 0 * x.2.re) * ha

theorem trace_lt_det (h : Fixed n x) : x.1.trace ^ 2 < 4*x.1.det := by
  have hc : (x.1 1 0 : ℝ) ≠ 0 := by exact_mod_cast lower_ne h
  have hp : 0 < (2 * (x.1 1 0 : ℝ) * x.2.im)^2 :=
    sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) x.2.im_pos.ne')
  have ht : (x.1.trace : ℝ)^2 < 4 * (x.1.det : ℝ) := by linarith [disc h]
  exact_mod_cast ht

theorem trace_lt (h : Fixed n x) : x.1.trace ^ 2 < 4*(n:ℤ) := by
  rw [← h.1]
  exact trace_lt_det h

theorem fixed_unique (h : Fixed n x) (k : Fixed m y) (he : x.1 = y.1) : x = y := by
  have hc : (x.1 1 0 : ℝ) ≠ 0 := by exact_mod_cast lower_ne h
  obtain ⟨ha, hb⟩ := entries h
  obtain ⟨ha', hb'⟩ := entries k
  rw [← he] at ha' hb'
  have hr := mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hc) (ha.symm.trans ha')
  have hi := mul_left_cancel₀ (neg_ne_zero.mpr hc) (hb.symm.trans hb')
  rw [hr] at hi
  refine Prod.ext he (UpperHalfPlane.ext (Complex.ext hr ?_))
  change x.2.im = y.2.im
  apply mul_right_cancel₀ (add_pos x.2.im_pos y.2.im_pos).ne'
  nlinarith

private def coords (x : Node) := (x.1.trace, x.1 1 0, x.1 0 0 - x.1 1 1)

private theorem coords_inj (h : Fixed n x) (k : Fixed n y) (he : coords x = coords y) :
    x = y := by
  simp only [coords, Prod.mk.injEq, Matrix.trace_fin_two] at he
  obtain ⟨ht, hc, hu⟩ := he
  have ha : x.1 0 0 = y.1 0 0 := by omega
  have hd : x.1 1 1 = y.1 1 1 := by omega
  have e := h.1.trans k.1.symm
  rw [Matrix.det_fin_two, Matrix.det_fin_two, ← ha, ← hc, ← hd] at e
  have hb : x.1 0 1 = y.1 0 1 := mul_right_cancel₀ (lower_ne h) (by linarith)
  apply fixed_unique h k
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private def bounded (n : ℕ) (x : Node) : Prop :=
  Fixed n x ∧ |x.2.re| ≤ 1 / 2 ∧ 3 ≤ 4 * x.2.im^2

private theorem sq_box {a : ℤ} (ha : a^2 ≤ 4 * (n : ℤ)) :
    a ∈ Set.Icc (-(4 * (n : ℤ))) (4 * (n : ℤ)) := by
  constructor
  · by_contra he
    have : a ≤ -1 := by omega
    nlinarith
  · by_contra he
    have : 1 ≤ a := by omega
    nlinarith

private theorem bounded_finite (n : ℕ) : {x | bounded n x}.Finite := by
  let s := Set.Icc (-(4 * (n : ℤ))) (4 * (n : ℤ))
  have hs : s.Finite := Set.finite_Icc _ _
  refine (hs.prod (hs.prod hs)).of_injOn (f := coords) ?_ ?_
  · rintro x ⟨h, hr, hi⟩
    have ht := disc h
    rw [h.1, Int.cast_natCast] at ht
    have hc : (x.1 1 0 : ℝ)^2 ≤ 4 * n := by
      nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg (x.1 1 0 : ℝ)),
        sq_nonneg (x.1.trace : ℝ), sq_nonneg (x.1 1 0 : ℝ)]
    have hr' : (2 * x.2.re)^2 ≤ 1 := by
      obtain ⟨h₁, h₂⟩ := abs_le.mp hr
      nlinarith
    have hd : ((x.1 0 0 : ℝ) - x.1 1 1)^2 ≤ 4 * n := by
      rw [(entries h).1]
      nlinarith [mul_le_mul_of_nonneg_left hr' (sq_nonneg (x.1 1 0 : ℝ))]
    exact ⟨sq_box (trace_lt h).le, sq_box (by exact_mod_cast hc),
      sq_box (by exact_mod_cast hd)⟩
  · intro x hx y hy
    exact coords_inj hx.1 hy.1

theorem principal_of_eq {γ δ : SL(2,ℤ)} (h : reduce N γ = reduce N δ) :
    CM.red N (γ * δ⁻¹ : SL(2,ℤ)) = 1 := by
  change reduce N (γ.val * (δ⁻¹).val) = 1
  rw [map_mul, h, ← map_mul, val_mul_inv, map_one]

theorem finite_labels {α β : Type} [Finite β] (f : α → β) :
    ∃ s : Set α, s.Finite ∧ ∀ x, ∃ y ∈ s, f y = f x := by
  have hw : ∀ i : Set.range f, ∃ x, f x = i.val := fun i => i.property
  choose g hg using hw
  refine ⟨Set.range g, Set.finite_range _, fun x => ?_⟩
  let i : Set.range f := ⟨f x, x, rfl⟩
  exact ⟨g i, ⟨i, rfl⟩, hg i⟩

/-- A bounded node together with a residue class of a change of basis
suffices. The level move is the composite of the reducing matrix with
a representative for the residue of its inverse. -/
theorem fixed_complete (N n : ℕ) [NeZero N] (hn : 0 < n) :
    ∃ S : Finset Node, Complete N (Fixed n) S := by
  obtain ⟨s, hs, hrep⟩ := finite_labels fun γ : SL(2,ℤ) => reduce N γ
  let f : SL(2,ℤ) × Node → Node := fun u => move u.1 u.2
  apply transversal (similar_equiv N) (Fixed n) _ ((hs.prod (bounded_finite n)).image f)
  intro x h
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd x.2
  have hred : bounded n (move γ x) :=
    ⟨via_fixed (via_move γ x) h, hγ.2, ModularGroup.three_le_four_mul_im_sq_of_mem_fd hγ⟩
  obtain ⟨δ, hδ, e⟩ := hrep γ⁻¹
  have hp : CM.red N (δ * γ : SL(2,ℤ)) = 1 := by
    simpa only [inv_inv] using principal_of_eq (γ := δ) (δ := γ⁻¹) e
  exact ⟨move δ (move γ x), ⟨(δ, move γ x), ⟨hδ, hred⟩, rfl⟩,
    similar_move_iff.mpr ⟨δ * γ, hp, move_mul _ _ _⟩⟩

theorem pure_fixed (h : Pure n x) : Fixed n x := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro a he
  have ht := h.2.2
  rw [he, Matrix.trace_fin_two] at ht
  simp only [Matrix.smul_apply] at ht
  norm_num at ht
  have ha : a = 0 := by omega
  have hp := h.2.1.1
  rw [he, ha, zero_smul, Matrix.det_zero] at hp
  exact (lt_irrefl _ hp)

theorem pure_complete (N n : ℕ) [NeZero N] (hn : 0 < n) :
    ∃ S : Finset Node, Complete N (Pure n) S := by
  obtain ⟨S, hS⟩ := fixed_complete N n hn
  apply transversal (similar_equiv N) (Pure n) _ S.finite_toSet
  exact fun x h => (hS.2 x (pure_fixed h)).exists

/-- At the given level the trace of a stabilizer is in [-2,2] and
congruent to 2. Equality at the endpoint forces a scalar matrix. -/
theorem principal_free (hN : 32 ≤ N) {γ : SL(2,ℤ)} (hγ : CM.red N γ = 1)
    {w : ℍ} (hw : γ • w = w) : γ = 1 := by
  have hdet : γ.val.det = 1 := γ.property
  have hs (hn : ∀ a : ℤ, γ.val ≠ a • (1 : MatInt)) : γ.val.trace ^ 2 < 4 := by
    have hf : Fixed 1 (γ.val, w) :=
      ⟨by simp, isIsogeny_coe_iff.mpr hw, hn⟩
    simpa only [Nat.cast_one, mul_one] using trace_lt hf
  have ht : γ.val.trace ^ 2 ≤ 4 := by
    by_cases h : ∀ a : ℤ, γ.val ≠ a • (1 : MatInt)
    · exact (hs h).le
    push Not at h
    obtain ⟨a, ha⟩ := h
    rw [ha, Matrix.det_fin_two] at hdet
    rw [ha, Matrix.trace_fin_two]
    simp only [Matrix.smul_apply] at hdet ⊢
    norm_num [Matrix.one_apply] at hdet ⊢
    nlinarith
  have hz : reduce N (γ.val - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact hγ
  obtain ⟨X, hX⟩ := reduce_eq_zero_iff.mp hz
  have he : γ.val.trace = 2 + (N : ℤ) * X.trace := by
    rw [sub_eq_iff_eq_add.mp hX, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_fin_two (1 : MatInt)]
    simp [add_comm]
  have htr : γ.val.trace = 2 := by
    have hN' : (32 : ℤ) ≤ N := by exact_mod_cast hN
    rcases lt_trichotomy X.trace 0 with hn | hn | hn
    · have h : X.trace ≤ -1 := by omega
      have h' : γ.val.trace ≤ -30 := by nlinarith
      nlinarith
    · simp [he, hn]
    · have h : 1 ≤ X.trace := by omega
      have h' : 34 ≤ γ.val.trace := by nlinarith
      nlinarith
  have h : ¬ ∀ a : ℤ, γ.val ≠ a • (1 : MatInt) := by
    intro h
    have hh := hs h
    norm_num [htr] at hh
  push Not at h
  obtain ⟨a, ha⟩ := h
  rw [ha, Matrix.trace_fin_two] at htr
  simp only [Matrix.smul_apply] at htr
  norm_num at htr
  have : a = 1 := by omega
  exact Subtype.ext (ha.trans (by simp [this]))

theorem move_injective (hN : 32 ≤ N) {γ δ : SL(2,ℤ)} (hγ : CM.red N γ = 1)
    (hδ : CM.red N δ = 1) (he : move γ x = move δ x) : γ = δ := by
  have hw : γ • x.2 = δ • x.2 := congrArg Prod.snd he
  refine (inv_mul_eq_one.mp (principal_free hN (principal_mul (principal_inv hδ) hγ)
    (w := x.2) ?_)).symm
  rw [mul_smul, hw, inv_smul_smul]

/-- Sum over a bijection specified by a relation. Applications use the
same relation in the two directions, without a distinguished section. -/
theorem relation_sum {α β : Type} {s : Finset α} {t : Finset β}
    (R : α → β → Prop) (e : α → ℂ) (f : β → ℂ)
    (h : ∀ a ∈ s, ∃! b, b ∈ t ∧ R a b)
    (k : ∀ b ∈ t, ∃! a, a ∈ s ∧ R a b)
    (w : ∀ a ∈ s, ∀ b ∈ t, R a b → e a = f b) :
    (∑ a ∈ s, e a) = ∑ b ∈ t, f b := by
  classical
  choose g hg hv using fun a ha => (h a ha).exists
  refine Finset.sum_bij g hg ?_ ?_ (fun a ha => w a ha _ (hg a ha) (hv a ha))
  · intro a ha c hc he
    exact (k _ (hg c hc)).unique ⟨ha, he ▸ hv a ha⟩ ⟨hc, hv c hc⟩
  · intro b hb
    obtain ⟨a, ha, hr⟩ := (k b hb).exists
    exact ⟨a, ha, (h a ha).unique ⟨hg a ha, hv a ha⟩ ⟨hb, hr⟩⟩

/- The level multiplicity is the size of the image of the principal
subgroup at level N modulo L. It is independent of the determinant,
the predicate and the weight. -/
set_option maxHeartbeats 700000 in
private theorem lift_sum_aux {L : ℕ} {ι : Type} [Fintype ι]
    (hN : 32 ≤ N) (hd : N ∣ L) (g : ι → SL(2,ℤ))
    (hg : ∀ i, CM.red N (g i) = 1)
    (cover : ∀ γ : SL(2,ℤ), CM.red N γ = 1 → ∃ i, reduce L γ = reduce L (g i))
    (inj : Function.Injective (fun i => reduce L (g i)))
    {e : Node → ℂ} {T : Finset Node}
    (hS : Complete N P S) (hT : Complete L P T) (he : Descends N P e) :
    (∑ x ∈ T, e x) = (Fintype.card ι : ℂ) * ∑ x ∈ S, e x := by
  classical
  let R (d : Node × ι) (y : Node) := Similar L (move (g d.2) d.1) y
  have down (d : Node × ι) (y : Node) (h : R d y) : Similar N d.1 y :=
    similar_trans (similar_move (hg d.2) d.1) (similar_mono hd h)
  have left (d : Node × ι) (hd' : d ∈ S ×ˢ Finset.univ) :
      ∃! y, y ∈ T ∧ R d y :=
    hT.2 _ (he _ _ (hS.1 d.1 (Finset.mem_product.mp hd').1) (similar_move (hg d.2) _)).1
  have right (y : Node) (hy : y ∈ T) : ∃! d, d ∈ S ×ˢ Finset.univ ∧ R d y := by
    obtain ⟨x, hx, hyx⟩ := (hS.2 y (hT.1 _ hy)).exists
    obtain ⟨γ, hγ, rfl⟩ := similar_move_iff.mp (similar_symm hyx)
    obtain ⟨i, hi⟩ := cover γ hγ
    have hi' : R (x, i) (move γ x) := by
      refine similar_move_iff.mpr ⟨γ * (g i)⁻¹, principal_of_eq hi, ?_⟩
      change move (γ * (g i)⁻¹) (move (g i) x) = move γ x
      rw [← move_mul, inv_mul_cancel_right]
    refine ⟨(x, i), ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, hi'⟩, ?_⟩
    rintro ⟨z, j⟩ ⟨hz, hr⟩
    have hzx : Similar N z x := similar_trans (down (z, j) (move γ x) hr) hyx
    have ez : z = x := complete_eq hS (Finset.mem_product.mp hz).1 hx hzx
    subst z
    obtain ⟨δ, hδ, hmove⟩ := similar_move_iff.mp hr
    change move δ (move (g j) x) = move γ x at hmove
    rw [← move_mul] at hmove
    have hmul := move_injective hN (principal_mul (principal_mono hd hδ) (hg j)) hγ hmove
    have hmod := congrArg (fun τ : SL(2,ℤ) => reduce L τ) hmul
    change reduce L (δ.val * (g j).val) = reduce L γ at hmod
    change reduce L δ = 1 at hδ
    rw [map_mul, hδ, one_mul, hi] at hmod
    exact Prod.ext rfl (inj hmod : j = i)
  have eq := relation_sum R (fun d => e d.1) e left right
    (fun d hd' y _ hr => (he _ _ (hS.1 d.1 (Finset.mem_product.mp hd').1) (down d y hr)).2)
  rw [← eq, Finset.sum_product]
  simp [Finset.mul_sum, nsmul_eq_mul]

theorem lift_sum {L : ℕ} [NeZero L] (hN : 32 ≤ N) (hd : N ∣ L) :
    ∃ d : ℕ, 0 < d ∧ ∀ {P : Node → Prop} {e : Node → ℂ} {S T : Finset Node},
      Complete N P S → Complete L P T → Descends N P e →
      (∑ x ∈ T, e x) = (d : ℂ) * ∑ x ∈ S, e x := by
  classical
  let I : Set (MatMod L) :=
    (fun γ : SL(2,ℤ) => reduce L γ) '' {γ | CM.red N γ = 1}
  have hw : ∀ i : I, ∃ γ : SL(2,ℤ), CM.red N γ = 1 ∧ reduce L γ = i.val :=
    fun i => i.property
  choose g hg hv using hw
  let _ : Fintype I := Fintype.ofFinite _
  let _ : Nonempty I := ⟨⟨reduce L (1 : MatInt), 1, principal_one N, rfl⟩⟩
  refine ⟨Fintype.card I, Fintype.card_pos, ?_⟩
  intro P e S T hS hT he
  refine lift_sum_aux hN hd g hg ?_ ?_ hS hT he
  · intro γ hγ
    let i : I := ⟨reduce L γ, γ, hγ, rfl⟩
    exact ⟨i, (hv i).symm⟩
  · intro i j hij
    exact Subtype.ext ((hv i).symm.trans (hij.trans (hv j)))

end
end HqqPT.Orbits

end

-- Twists.Orbits.Reindex
section

/-!
Indices for an integral correspondence. The principal subgroup is
normal in SL. Thus left and right changes of bases preserve the number
of left orbits in a double coset. We diagonalize by the least positive
entry argument to compare the matrix with its adjugate. No divisibility
ordering on the two diagonal entries is needed.
-/
namespace HqqPT.Orbits
open HqqPT.Orbit UpperHalfPlane Modular Modular.HqqCM HqqTwin
open scoped MatrixGroups
noncomputable section

variable {N n m : ℕ} {A B : MatInt} {x y z : Node} {P : Node → Prop} {S : Finset Node}

variable {C : MatInt} {γ δ : SL(2,ℤ)}

theorem val_adj (γ : SL(2,ℤ)) : γ.val.adjugate = (γ⁻¹).val := by
  calc
    _ = (γ⁻¹).val * (γ.val * γ.val.adjugate) := by
      rw [← mul_assoc, val_inv_mul, one_mul]
    _ = (γ⁻¹).val := by rw [Matrix.mul_adjugate, γ.property, one_smul, mul_one]

theorem adj_twice (A : MatInt) : A.adjugate.adjugate = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

/-- Independent integral changes of row and column bases. -/
def twist (g h : SL(2,ℤ)) (A : MatInt) : MatInt := g.val * A * h.val

theorem twist_mul (g h u v : SL(2,ℤ)) (A : MatInt) :
    twist g h (twist u v A) = twist (g * u) (v * h) A := by
  simp only [twist, val_mul, mul_assoc]

theorem twist_cancel (g h : SL(2,ℤ)) (A : MatInt) :
    twist g⁻¹ h⁻¹ (twist g h A) = A := by
  rw [twist_mul, inv_mul_cancel, mul_inv_cancel]
  simp [twist]

theorem twist_adj (g h : SL(2,ℤ)) (A : MatInt) :
    (twist g h A).adjugate = twist h⁻¹ g⁻¹ A.adjugate := by
  rw [twist, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, val_adj, val_adj,
    ← mul_assoc]
  rfl

private theorem least_entry (hA : 0 < A.det) :
    ∃ g h : SL(2,ℤ), 0 < twist g h A 0 0 ∧
      ∀ u v : SL(2,ℤ), 0 < twist u v A 0 0 → twist g h A 0 0 ≤ twist u v A 0 0 := by
  classical
  let p (t : ℕ) := 0 < t ∧ ∃ g h : SL(2,ℤ), twist g h A 0 0 = (t : ℤ)
  have hp : ∃ t, p t := by
    obtain ⟨g, a, b, d, e, ha, _⟩ := exists_eq_mul_triangular hA.ne'
    refine ⟨a.toNat, by omega, g⁻¹, 1, ?_⟩
    rw [twist, e, ← mul_assoc, val_inv_mul, one_mul]
    simp [Int.toNat_of_nonneg ha.le]
  obtain ⟨ht, g, h, hg⟩ := Nat.find_spec hp
  refine ⟨g, h, by omega, ?_⟩
  intro u v hu
  have hmin := Nat.find_min' hp
    (show p (twist u v A 0 0).toNat from ⟨by omega, u, v, by omega⟩)
  omega

/- Reducing b or c modulo a is itself an allowed basis change. -/
private theorem diagonal (hA : 0 < A.det) :
    ∃ g h : SL(2,ℤ), twist g h A 0 1 = 0 ∧ twist g h A 1 0 = 0 := by
  obtain ⟨g, h, ha, hmin⟩ := least_entry hA
  let M := twist g h A
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  change 0 < a at ha
  have remainder (r : ℤ) (hr : ∃ u v : SL(2,ℤ), twist u v A 0 0 = r % a) :
      r = a * (r / a) := by
    obtain ⟨u, v, e⟩ := hr
    have hz : r % a = 0 := by
      by_contra hh
      have hp := (Int.emod_nonneg r ha.ne').lt_of_ne (Ne.symm hh)
      have hle := hmin u v (by rw [e]; exact hp)
      rw [e] at hle
      exact (Int.emod_lt_of_pos r ha).not_ge hle
    simpa only [hz, zero_add] using (Int.emod_add_mul_ediv r a).symm
  have hb : b = a * (b / a) := by
    apply remainder
    let v : SL(2,ℤ) := ⟨!![-(b / a), -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    refine ⟨g, h * v, ?_⟩
    change (g.val * A * (h.val * v.val)) 0 0 = b % a
    rw [← mul_assoc]
    change (M * v.val) 0 0 = b % a
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    change a * -(b / a) + b * 1 = b % a
    linarith [Int.emod_add_mul_ediv b a]
  have hc : c = a * (c / a) := by
    apply remainder
    let u : SL(2,ℤ) := ⟨!![-(c / a), 1; -1, 0], by simp [Matrix.det_fin_two]⟩
    refine ⟨u * g, h, ?_⟩
    change (u.val * g.val * A * h.val) 0 0 = c % a
    rw [mul_assoc u.val, mul_assoc u.val]
    change (u.val * M) 0 0 = c % a
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    change -(c / a) * a + 1 * c = c % a
    linarith [Int.emod_add_mul_ediv c a]
  let u : SL(2,ℤ) := ⟨!![1, 0; -(c / a), 1], by simp [Matrix.det_fin_two]⟩
  let v : SL(2,ℤ) := ⟨!![1, -(b / a); 0, 1], by simp [Matrix.det_fin_two]⟩
  refine ⟨u * g, h * v, ?_⟩
  rw [← twist_mul]
  change (u.val * M * v.val) 0 1 = 0 ∧ (u.val * M * v.val) 1 0 = 0
  change M 0 1 = M 0 0 * (b / a) at hb
  change M 1 0 = M 0 0 * (c / a) at hc
  constructor <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [u, v] <;> linarith

theorem adj_twist (hA : 0 < A.det) : ∃ g h : SL(2,ℤ), A.adjugate = twist g h A := by
  obtain ⟨g, h, hb, hc⟩ := diagonal hA
  let s : SL(2,ℤ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  let t : SL(2,ℤ) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
  have e : (twist g h A).adjugate = twist s t (twist g h A) := by
    let D := twist g h A
    change D 0 1 = 0 at hb
    change D 1 0 = 0 at hc
    change D.adjugate = s.val * D * t.val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [Matrix.adjugate_fin_two, s, t, hb, hc]
  rw [twist_adj] at e
  have he := congrArg (twist h g) e
  have hl : twist h g (twist h⁻¹ g⁻¹ A.adjugate) = A.adjugate := by
    simpa only [inv_inv] using twist_cancel h⁻¹ g⁻¹ A.adjugate
  rw [hl, twist_mul s t, twist_mul] at he
  exact ⟨_, _, he⟩

/-- Left equivalence and the full double coset at a principal level. -/
def LeftEq (N : ℕ) (A B : MatInt) : Prop :=
  ∃ γ : SL(2,ℤ), CM.red N γ = 1 ∧ γ.val * A = B

def Double (N : ℕ) (A B : MatInt) : Prop :=
  ∃ γ δ : SL(2,ℤ), CM.red N γ = 1 ∧ CM.red N δ = 1 ∧ twist γ δ A = B

theorem left_refl (N : ℕ) (A : MatInt) : LeftEq N A A :=
  ⟨1, principal_one _, one_mul _⟩

theorem left_symm (h : LeftEq N A B) : LeftEq N B A := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨γ⁻¹, principal_inv hγ, by rw [← mul_assoc, val_inv_mul, one_mul]⟩

theorem left_trans (h : LeftEq N A B) (k : LeftEq N B C) : LeftEq N A C := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨δ, hδ, rfl⟩ := k
  exact ⟨δ * γ, principal_mul hδ hγ, by rw [val_mul, mul_assoc]⟩

theorem double_refl (N : ℕ) (A : MatInt) : Double N A A :=
  ⟨1, 1, principal_one _, principal_one _, by simp [twist]⟩

theorem double_left (h : Double N A B) (k : LeftEq N B C) : Double N A C := by
  obtain ⟨γ, δ, hγ, hδ, rfl⟩ := h
  obtain ⟨u, hu, rfl⟩ := k
  exact ⟨u * γ, δ, principal_mul hu hγ, hδ, by simp only [twist, val_mul, mul_assoc]⟩

theorem double_adj (h : Double N A B) : Double N A.adjugate B.adjugate := by
  obtain ⟨γ, δ, hγ, hδ, rfl⟩ := h
  exact ⟨δ⁻¹, γ⁻¹, principal_inv hδ, principal_inv hγ, (twist_adj _ _ _).symm⟩

theorem left_twist (g h : SL(2,ℤ)) (k : LeftEq N A B) :
    LeftEq N (twist g h A) (twist g h B) := by
  obtain ⟨γ, hγ, rfl⟩ := k
  refine ⟨g * γ * g⁻¹, principal_conj g hγ, ?_⟩
  simp only [twist, val_mul, mul_assoc]
  rw [← mul_assoc (g⁻¹).val g.val, val_inv_mul, one_mul]

theorem double_twist (g h : SL(2,ℤ)) (k : Double N A B) :
    Double N (twist g h A) (twist g h B) := by
  obtain ⟨γ, δ, hγ, hδ, rfl⟩ := k
  have hd := principal_conj h⁻¹ hδ
  rw [inv_inv] at hd
  refine ⟨g * γ * g⁻¹, h⁻¹ * δ * h, principal_conj g hγ, hd, ?_⟩
  rw [twist_mul, twist_mul]
  simp [mul_assoc]

/-- If γ is trivial modulo N det A, the conjugate is integral and
trivial modulo N. First prove the intertwining equation, then cancel
the determinant to see that the conjugate is special linear. -/
theorem deep_conjugate (hA : 0 < A.det)
    (hγ : CM.red (N * A.det.natAbs) γ = 1) :
    ∃ δ : SL(2,ℤ), CM.red N δ = 1 ∧ δ.val * A = A * γ.val := by
  have hz : reduce (N * A.det.natAbs) (γ.val - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact hγ
  obtain ⟨X, hX⟩ := reduce_eq_zero_iff.mp hz
  rw [Nat.cast_mul, Int.natCast_natAbs, abs_of_pos hA] at hX
  let Y := A * X * A.adjugate
  let D : MatInt := (N : ℤ) • Y + 1
  have hd : D * A = A * γ.val := by
    rw [sub_eq_iff_eq_add.mp hX, mul_add, mul_one, mul_smul_comm, mul_smul]
    change ((N : ℤ) • (A * X * A.adjugate) + 1) * A = _
    rw [add_mul, one_mul, smul_mul_assoc, mul_assoc (A * X), Matrix.adjugate_mul,
      mul_smul_comm, mul_one]
  have hdet : D.det = 1 := by
    have eq := congrArg Matrix.det hd
    rw [Matrix.det_mul, Matrix.det_mul, γ.property, mul_one] at eq
    exact mul_right_cancel₀ hA.ne' (eq.trans (one_mul _).symm)
  refine ⟨⟨D, hdet⟩, ?_, hd⟩
  have hzero : reduce N (D - 1) = 0 := reduce_eq_zero_iff.mpr ⟨Y, add_sub_cancel_right _ _⟩
  rw [map_sub, map_one, sub_eq_zero] at hzero
  exact hzero

/-- Representatives are indexed by an arbitrary finite type. This lets
us transport the whole family without a cardinal arithmetic argument. -/
def Chart (N : ℕ) (A : MatInt) {ι : Type} (U : ι → MatInt) : Prop :=
  (∀ i, Double N A (U i)) ∧ ∀ B, Double N A B → ∃! i, LeftEq N (U i) B

theorem chart_exists (N : ℕ) [NeZero N] (hA : 0 < A.det) :
    ∃ s : Finset MatInt, s.Nonempty ∧ Chart N A (fun i : s => i.val) := by
  classical
  let k := N * A.det.natAbs
  have _ : NeZero k := ⟨mul_ne_zero (NeZero.ne N) (Int.natAbs_ne_zero.mpr hA.ne')⟩
  let G := {γ : SL(2,ℤ) // CM.red N γ = 1}
  obtain ⟨s, hs, hrep⟩ := finite_labels fun γ : G => reduce k γ.val.val
  let f : G → MatInt := fun γ => A * γ.val.val
  have hc : ∀ B, Double N A B → ∃ C ∈ f '' s, LeftEq N B C := by
    rintro _ ⟨γ, δ, hγ, hδ, rfl⟩
    obtain ⟨u, hu, he⟩ := hrep ⟨δ, hδ⟩
    have hdeep := principal_of_eq (N := k) (γ := u.val) (δ := δ) he
    obtain ⟨v, hv, e⟩ := deep_conjugate (N := N) hA hdeep
    have h₁ : LeftEq N (A * δ.val) (twist γ δ A) :=
      ⟨γ, hγ, (mul_assoc _ _ _).symm⟩
    refine ⟨f u, ⟨u, hu, rfl⟩, left_trans (left_symm h₁) ⟨v, hv, ?_⟩⟩
    change v.val * (A * δ.val) = A * u.val.val
    rw [← mul_assoc, e, val_mul, mul_assoc A, mul_assoc, val_inv_mul, mul_one]
  have hr : Equivalence (LeftEq N) :=
    ⟨left_refl _, fun h => left_symm h, fun h k => left_trans h k⟩
  obtain ⟨t, ht, he⟩ := transversal hr (Double N A) _ (hs.image f) hc
  obtain ⟨B, hB, _⟩ := (he A (double_refl _ _)).exists
  refine ⟨t, ⟨B, hB⟩, fun i => ht _ i.property, ?_⟩
  intro C hC
  obtain ⟨D, ⟨hD, hd⟩, hu⟩ := he C hC
  exact ⟨⟨D, hD⟩, left_symm hd, fun i hi => Subtype.ext (hu _ ⟨i.property, left_symm hi⟩)⟩

theorem chart_twist {ι : Type} {U : ι → MatInt} (g h : SL(2,ℤ)) (hc : Chart N A U) :
    Chart N (twist g h A) (fun i => twist g h (U i)) := by
  refine ⟨fun i => double_twist g h (hc.1 i), ?_⟩
  intro B hB
  have hb := double_twist g⁻¹ h⁻¹ hB
  rw [twist_cancel] at hb
  obtain ⟨i, hi, hu⟩ := hc.2 _ hb
  refine ⟨i, ?_, ?_⟩
  · have hk := left_twist g h hi
    have he : twist g h (twist g⁻¹ h⁻¹ B) = B := by
      simpa only [inv_inv] using twist_cancel g⁻¹ h⁻¹ B
    rw [he] at hk
    exact hk
  · intro j hj
    have hk := left_twist g⁻¹ h⁻¹ hj
    rw [twist_cancel] at hk
    exact hu _ hk

/-!
A correspondence edge remembers a matrix as well as its endpoints.
Two matrices between the same points need not be equal. Keeping the
left orbit of the matrix on each side makes the correspondence a
bijection after including the finite sheet indices. The reverse edge
uses the adjugate, not a choice of a rational inverse.
-/
variable {Q : Node → Prop} {e f : Node → ℂ} {T : Finset Node}

private def Carries (A : MatInt) (P Q : Node → Prop) (e f : Node → ℂ) : Prop :=
  ∀ x, P x → ∃ y, Q y ∧ Via A x y ∧ e x = f y

private theorem carries_adj (h : Carries A P Q e f)
    (k : ∀ y, Q y → ∃ x, P x ∧ Via A x y) : Carries A.adjugate Q P f e := by
  intro y hy
  obtain ⟨x, hx, hv⟩ := k y hy
  obtain ⟨z, _, hw, he⟩ := h x hx
  have hz : z = y := via_unique hw hv
  subst z
  exact ⟨x, hx, via_adj hv, he.symm⟩

private theorem carries_double (hp : Descends N P e) (hq : Descends N Q f)
    (h : Carries A P Q e f) (hb : Double N A B) : Carries B P Q e f := by
  obtain ⟨γ, δ, hγ, hδ, rfl⟩ := hb
  intro x hx
  obtain ⟨hd, ed⟩ := hp _ _ hx (similar_move hδ x)
  obtain ⟨y, hy, hv, ey⟩ := h _ hd
  obtain ⟨hg, eg⟩ := hq _ _ hy (similar_move hγ y)
  exact ⟨move γ y, hg, via_mul (via_mul (via_move γ y) hv) (via_move δ x),
    ed.trans (ey.trans eg)⟩

variable {ι : Type} {U V : ι → MatInt} {a b c : Node × ι}

private def Edge (N : ℕ) (U V : ι → MatInt) (a b : Node × ι) : Prop :=
  ∃ M : MatInt, LeftEq N (U a.2) M ∧ Via M a.1 b.1 ∧ LeftEq N (V b.2) M.adjugate

private theorem reverse (h : Edge N U V a b) : Edge N V U b a := by
  obtain ⟨M, hu, hv, hw⟩ := h
  exact ⟨M.adjugate, hw, via_adj hv, by rw [adj_twice]; exact hu⟩

private theorem edge_eq (hn : 32 ≤ N) (ht : Complete N Q T)
    (hu : Chart N A U) (hv : Chart N A.adjugate V)
    (hb : b.1 ∈ T) (hc : c.1 ∈ T) (h : Edge N U V a b) (k : Edge N U V a c) :
    b = c := by
  obtain ⟨M, hm, hmb, hmv⟩ := h
  obtain ⟨D, hd, hdc, hdv⟩ := k
  obtain ⟨γ, hγ, hmd⟩ := left_trans (left_symm hm) hd
  have hmove : move γ b.1 = c.1 := by
    apply via_unique (via_mul (via_move γ b.1) hmb)
    rw [hmd]
    exact hdc
  have he : b.1 = c.1 := complete_eq ht hb hc (similar_move_iff.mpr ⟨γ, hγ, hmove⟩)
  have hf : γ = 1 := principal_free hn hγ (w := b.1.2)
    (congrArg Prod.snd (hmove.trans he.symm))
  subst γ
  change (1 : MatInt) * M = D at hmd
  rw [one_mul] at hmd
  subst D
  have hM := double_adj (double_left (hu.1 a.2) hm)
  exact Prod.ext he ((hv.2 _ hM).unique hmv hdv)

private theorem edges [Fintype ι] (hn : 32 ≤ N) (hs : Complete N P S)
    (ht : Complete N Q T) (hp : Descends N P e) (hq : Descends N Q f)
    (hu : Chart N A U) (hv : Chart N A.adjugate V) (h : Carries A P Q e f)
    (a : Node × ι) (ha : a ∈ S ×ˢ Finset.univ) :
    ∃! b, b ∈ T ×ˢ Finset.univ ∧ Edge N U V a b := by
  have hx := hs.1 a.1 (Finset.mem_product.mp ha).1
  obtain ⟨y, hy, hxy, _⟩ := carries_double hp hq h (hu.1 a.2) a.1 hx
  obtain ⟨z, hz, hyz⟩ := (ht.2 y hy).exists
  obtain ⟨γ, hγ, hyz⟩ := similar_iff.mp hyz
  let M := γ.val * U a.2
  have hm : LeftEq N (U a.2) M := ⟨γ, hγ, rfl⟩
  have hd := double_adj (double_left (hu.1 a.2) hm)
  obtain ⟨j, hj⟩ := (hv.2 _ hd).exists
  have hlink : Edge N U V a (z, j) := ⟨M, hm, via_mul hyz hxy, hj⟩
  refine ⟨(z, j), ⟨Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩, hlink⟩, ?_⟩
  rintro b ⟨hb, hw⟩
  exact edge_eq hn ht hu hv (Finset.mem_product.mp hb).1 hz hw hlink

private theorem indexed_sum [Fintype ι] [Nonempty ι] (hn : 32 ≤ N)
    (hs : Complete N P S) (ht : Complete N Q T) (hp : Descends N P e) (hq : Descends N Q f)
    (hu : Chart N A U) (hv : Chart N A.adjugate V)
    (h : Carries A P Q e f) (k : Carries A.adjugate Q P f e) :
    (∑ x ∈ S, e x) = ∑ y ∈ T, f y := by
  have hu' : Chart N A.adjugate.adjugate U := by rw [adj_twice]; exact hu
  have left := edges hn hs ht hp hq hu hv h
  have right (b : Node × ι) (hb : b ∈ T ×ˢ Finset.univ) :
      ∃! a, a ∈ S ×ˢ Finset.univ ∧ Edge N U V a b := by
    obtain ⟨a, ⟨ha, he⟩, huniq⟩ := edges hn ht hs hq hp hv hu' k b hb
    exact ⟨a, ⟨ha, reverse he⟩, fun c hc => huniq c ⟨hc.1, reverse hc.2⟩⟩
  have weight (a : Node × ι) (ha : a ∈ S ×ˢ Finset.univ)
      (b : Node × ι) (_hb : b ∈ T ×ˢ Finset.univ) (he : Edge N U V a b) :
      e a.1 = f b.1 := by
    obtain ⟨M, hm, hw, _⟩ := he
    have hx := hs.1 a.1 (Finset.mem_product.mp ha).1
    obtain ⟨y, _, hy, ey⟩ := carries_double hp hq h (double_left (hu.1 a.2) hm) _ hx
    rw [ey, via_unique hy hw]
  have eq := relation_sum (Edge N U V) (fun a => e a.1) (fun b => f b.1) left right weight
  have hnz : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := ι)).ne'
  apply mul_left_cancel₀ hnz
  simpa [Finset.sum_product, Finset.mul_sum, nsmul_eq_mul] using eq

theorem reindex : Reindex := by
  intro N _ hn P Q e f S T hs ht hp hq A hA h k
  obtain ⟨s, hne, hu⟩ := chart_exists N hA
  obtain ⟨g, r, he⟩ := adj_twist hA
  have hv : Chart N A.adjugate (fun i : s => twist g r i.val) := by
    rw [he]
    exact chart_twist g r hu
  obtain ⟨i, hi⟩ := hne
  let _ : Nonempty s := ⟨⟨i, hi⟩⟩
  exact indexed_sum hn hs ht hp hq hu hv h (carries_adj h k)

end
end HqqPT.Orbits

end

-- Twists.Graphs.LocalTest
section

/-!
# From integral Hecke tests to fixed points

RankTheory/Kernel.md, §§1–2. The slash action and the integral triangular
representatives are from HqqDenominatorGuard.Hecke and .Lattices. The
change of level uses HqqPT.Orbits and the periodicity of the point map.
-/

namespace HqqPT.Graphs
open HqqPT.Orbit HqqPT.Theta Modular Modular.HqqCM UpperHalfPlane Finset
open scoped MatrixGroups Classical
noncomputable section

/-!
Expand a Hecke operator at the identity
sheet, retaining every determinant-one sheet B separately. The matrix
is the product of a lift of B⁻¹ and a triangular Hecke representative.
The residue of that product need not be invertible.
-/
section Hecke
open Matrix

variable {N : ℕ}

abbrev Frame (N : ℕ) := MatInt × UnitSheet N

def actor (B : UnitSheet N) : SL(2,ℤ) :=
  if h : B.val.det = 1 then (Curve.lift (N := N) ⟨B.val,h⟩)⁻¹ else 1

theorem actor_inv {B : UnitSheet N} (h : B.val.det = 1) :
    reduce N ((actor B)⁻¹).val = B.val := by
  rw [actor,dite_eq_left h,inv_inv]
  exact congrArg Subtype.val (Curve.red_lift (N := N) ⟨B.val,h⟩)

theorem actor_mul {B : UnitSheet N} (h : B.val.det = 1) :
    reduce N (actor B).val * B.val = 1 := by
  have e : (actor B).val * ((actor B)⁻¹).val = (1 : MatInt) :=
    congrArg Subtype.val (mul_inv_cancel (actor B))
  rw [← actor_inv h,← map_mul,e,map_one]

theorem actor_red {B : UnitSheet N} (h : B.val.det = 1) :
    reduce N (actor B).val = (↑B⁻¹ : MatMod N) := by
  calc
    _ = reduce N (actor B).val * (B.val * (↑B⁻¹ : MatMod N)) := by rw [Units.mul_inv,mul_one]
    _ = _ := by rw [← mul_assoc,actor_mul h,one_mul]

def matrix (t : Frame N) : MatInt := (actor t.2).val * t.1

theorem matrix_red {t : Frame N} (hb : t.2.val.det = 1) :
    reduce N (matrix t) = transport t.2 1 (reduce N t.1) := by
  rw [matrix,map_mul,actor_red hb]
  change _ = (↑t.2⁻¹ : MatMod N) * reduce N t.1 * 1
  rw [mul_one]

variable [NeZero N]

def packet (i : Key N) : Finset (Frame N) :=
  ((heckeReps i.1.val) ×ˢ (univ : Finset (UnitSheet N))).filter
    fun t => t.2.val.det = 1 ∧ transport t.2 1 (reduce N t.1) = i.2

theorem mem_packet {i : Key N} {t : Frame N} :
    t ∈ packet i ↔ t.1 ∈ heckeReps i.1.val ∧ t.2.val.det = 1 ∧ reduce N (matrix t) = i.2 := by
  simp only [packet,mem_filter,mem_product,mem_univ,and_true]
  constructor
  · exact fun h => ⟨h.1,h.2.1,(matrix_red h.2.1).trans h.2.2⟩
  · exact fun h => ⟨h.1,h.2.1,(matrix_red h.2.1).symm.trans h.2.2⟩

theorem matrix_det {i : Key N} {t : Frame N} (h : t ∈ packet i) :
    (matrix t).det = (i.1.val : ℤ) := by
  rw [matrix,det_mul,(actor t.2).property,one_mul,det_of_mem_heckeReps (mem_packet.mp h).1]

theorem matrix_pos {i : Key N} {t : Frame N} (h : t ∈ packet i) : 0 < (matrix t).det := by
  rw [matrix_det h]
  exact_mod_cast i.1.property

private theorem sheet_slash (g : positive N) {B : UnitSheet N} (hb : B.val.det = 1) :
    slash 2 (actor B).val (g.val 1) = ⇑(g.val B.val) := by
  apply slash_coe_eq_iff.mpr
  intro z
  have e := apply_smul_of_mem_forms g.prop.1 (actor B) B.val z
  rw [actor_mul hb] at e
  exact e

private theorem normalized_slash {n : ℕ} (hn : 0 < n) {A : MatInt} (h : A.det = (n : ℤ))
    (f : ℍ → ℂ) (z : ℍ) :
    (n : ℂ)⁻¹ * slash 2 A f z = speed A z * f (moebiusAct A z) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [slash,speed,h,Int.cast_natCast,zpow_ofNat,div_pow]
  field_simp

def pull (g : positive N) (i : Key N) : QSeriesFunction N :=
  kernel (fLift 1 g (singleWeight i.2)).prop.1 i.1.val 1

theorem pull_apply (g : positive N) (i : Key N) (z : ℍ) :
    pull g i z = ∑ t ∈ packet i, speed (matrix t) z * g.val 1 (moebiusAct (matrix t) z) := by
  let f := fLift 1 g (singleWeight i.2)
  change (i.1.val : ℂ)⁻¹ * heckeOperator f.prop.1 i.1.val 1 z = _
  rw [heckeOperator_apply,Finset.mul_sum,packet,sum_filter,sum_product]
  refine sum_congr rfl fun A hA => ?_
  rw [mul_one]
  change (i.1.val : ℂ)⁻¹ * slash 2 A (lifted 1 g.val (singleWeight i.2) (reduce N A)) z = _
  rw [slash,lifted_apply,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun B _ => ?_
  have hdet : (1 : UnitSheet N).val.det = 1 := det_one
  by_cases hb : B.val.det = 1
  · by_cases he : transport B 1 (reduce N A) = i.2
    · simp only [singleWeight,restrictDet,hdet,hb,he,↓reduceIte,one_mul,and_self]
      have hm : (matrix (N := N) (A,B)).det = (i.1.val : ℤ) := by
        rw [matrix,det_mul,(actor B).property,one_mul,det_of_mem_heckeReps hA]
      rw [← normalized_slash i.1.property hm]
      change _ = (i.1.val : ℂ)⁻¹ * slash 2 ((actor B).val * A) (g.val 1) z
      rw [slash_mul _ (det_pos_of_mem_heckeReps hA),sheet_slash g hb]
      rfl
    · simp [singleWeight,he]
  · simp [restrictDet,hb]

theorem relation_zero {s : Finset (Key N)} {c : Key N → ℤ}
    (h : relation (allTests N) s (fun i => (c i : ℂ))) (g : positive N) :
    (∑ i ∈ s, (c i : ℂ) • pull g i) = 0 := by
  apply QSeriesFunction.series_injective
  ext j
  simp only [map_sum,QSeriesFunction.series_smul,HahnSeries.coeff_sum,HahnSeries.coeff_smul,
    smul_eq_mul,map_zero,HahnSeries.coeff_zero]
  by_cases hj : j < 1
  · refine sum_eq_zero fun i _ => ?_
    have hz : (pull g i).series.coeff j = 0 := LaurentSeries.le_orderTop_iff.mp
      ((kernel_positive (fLift 1 g (singleWeight i.2)).prop i.1.val).2 1) _ hj
    rw [hz,mul_zero]
  · lift j to ℕ using (by omega : 0 ≤ j)
    exact h (test 1 g j) ⟨1,g,j,by omega,rfl⟩

theorem vanishing {s : Finset (Key N)} {c : Key N → ℤ}
    (h : relation (allTests N) s (fun i => (c i : ℂ))) (g : positive N) (z : ℍ) :
    (∑ i ∈ s, ∑ t ∈ packet i,
      ((c i : ℂ) * speed (matrix t) z) * g.val 1 (moebiusAct (matrix t) z)) = 0 := by
  have he := congrArg (fun f : QSeriesFunction N => f z) (relation_zero h g)
  simpa only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,map_zero,
    Pi.zero_apply,pull_apply,Finset.mul_sum,mul_assoc] using he

end Hecke

open HqqPT.Orbits HqqTwin

/-!
The packet of a key is a transversal modulo the left principal subgroup.
Uniqueness first uses triangular reduction over the integers, and only
then compares sheets. This keeps the multiplicities for singular residues.
-/
section Packets

variable {N : ℕ} [NeZero N] {i : Key N} {A : MatInt} {t : Frame N}

omit [NeZero N] in
theorem residue_of_left {A C : MatInt} (h : LeftEq N A C) :
    reduce N C = reduce N A := by
  obtain ⟨γ,hγ,rfl⟩ := h
  change reduce N γ.val = 1 at hγ
  rw [map_mul,hγ,one_mul]

private theorem frame_identify (ht : t ∈ packet i)
    {D : MatInt} (hD : D ∈ heckeReps i.1.val) (δ : SL(2,ℤ))
    (h : LeftEq N (matrix t) (δ.val * D)) :
    t = (D,sheetSL N δ⁻¹) := by
  obtain ⟨γ,hγ,he⟩ := h
  obtain ⟨hA,hB,_⟩ := mem_packet.mp ht
  unfold matrix at he
  rw [← mul_assoc,← val_mul] at he
  have h1 := eq_of_mem_heckeReps_of_mul_eq_mul hA hD he
  rw [h1] at he
  have reg : IsRegular D :=
    Matrix.isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero (det_pos_of_mem_heckeReps hD).ne').left
  have h2 : γ * actor t.2 = δ := Subtype.ext (reg.right he)
  apply Prod.ext h1
  apply Units.ext
  change t.2.val = reduce N (δ⁻¹).val
  have hg := principal_inv hγ
  change reduce N (γ⁻¹).val = 1 at hg
  rw [← h2,mul_inv_rev,val_mul,map_mul,hg,mul_one,actor_inv hB]

theorem packet_unique (i : Key N) (hA : A.det = (i.1.val : ℤ)) (hy : reduce N A = i.2) :
    ∃! t, t ∈ packet i ∧ LeftEq N (matrix t) A := by
  obtain ⟨D,hD,δ,rfl⟩ := exists_eq_mul_heckeReps i.1.property hA
  let B := sheetSL N δ⁻¹
  have hb : B.val.det = 1 := by
    change (reduce N (δ⁻¹).val).det = 1
    rw [det_reduce,(δ⁻¹).property,Int.cast_one]
  have hγ : CM.red N (δ * (actor B)⁻¹ : SL(2,ℤ)) = 1 := by
    change reduce N (δ * (actor B)⁻¹).val = 1
    rw [val_mul,map_mul,actor_inv hb]
    change reduce N δ.val * reduce N (δ⁻¹).val = 1
    rw [← map_mul,val_mul_inv,map_one]
  have he : LeftEq N (matrix (D,B)) (δ.val * D) := by
    refine ⟨_,hγ,?_⟩
    change (δ * (actor B)⁻¹).val * ((actor B).val * D) = _
    rw [← mul_assoc,← val_mul,inv_mul_cancel_right]
  refine ⟨(D,B),⟨mem_packet.mpr ⟨hD,hb,(residue_of_left he).symm.trans hy⟩,he⟩,?_⟩
  exact fun t ht => frame_identify ht.1 hD δ ht.2

/-- Index GraphLaw by the actual finite support, retaining repeated
integer matrices if they have different indices. -/
theorem graph_sum (h : GraphLaw N) {ι : Type} (s : Finset ι) (A : ι → MatInt) (c : ι → ℤ)
    (hA : ∀ i ∈ s, 0 < (A i).det) (ho : ∀ i ∈ s, OffScalar (reduce N (A i)))
    (hv : ∀ g : positive N, ∀ z : ℍ,
      (∑ i ∈ s, ((c i : ℂ) * speed (A i) z) * g.val 1 (moebiusAct (A i) z)) = 0)
    (l : APt →+ ℂ) :
    ∃ M : ℕ, 0 < M ∧ ∀ L : ℕ, 0 < L → M ∣ L →
      ∀ Z : ι → Finset ℍ, (∀ i ∈ s, Curve.Reps L (meet N (A i)) (Z i)) →
        (∑ i ∈ s, (c i : ℂ) * ∑ z ∈ Z i, (meet N (A i) z : ℂ) * l (Curve.mapPt z)) = 0 := by
  let E := (Fintype.equivFin (↥s)).symm
  have re (f : ι → ℂ) : (∑ i, f (E i).val) = ∑ i ∈ s, f i :=
    (E.sum_comp (fun i : s => f i.val)).trans (sum_coe_sort s f)
  have v : VanishingPullback N (fun i => A (E i).val) (fun i => c (E i).val) := by
    intro g z
    exact (re (fun i => ((c i : ℂ) * speed (A i) z) * g.val 1 (moebiusAct (A i) z))).trans (hv g z)
  obtain ⟨M,hm,hM⟩ := h _ _ (fun i => hA _ (E i).property) (fun i => ho _ (E i).property) v l
  refine ⟨M,hm,?_⟩
  intro L hL hd Z hz
  rw [← re]
  exact hM L hL hd (fun i => Z (E i).val) (fun i => hz _ (E i).property)

theorem packet_sum (h : GraphLaw N) (s : Finset (Key N)) (c : Key N → ℤ)
    (ho : ∀ i ∈ s, OffScalar i.2)
    (hv : relation (allTests N) s (fun i => (c i : ℂ))) (l : APt →+ ℂ) :
    ∃ M : ℕ, 0 < M ∧ ∀ L : ℕ, 0 < L → M ∣ L →
      ∀ Z : Key N → Frame N → Finset ℍ,
        (∀ i ∈ s, ∀ t ∈ packet i, Curve.Reps L (meet N (matrix t)) (Z i t)) →
        (∑ i ∈ s, (c i : ℂ) * ∑ t ∈ packet i, ∑ z ∈ Z i t,
          (meet N (matrix t) z : ℂ) * l (Curve.mapPt z)) = 0 := by
  let V : Finset (Σ _ : Key N, Frame N) := s.sigma packet
  have hpos (r) (hr : r ∈ V) : 0 < (matrix r.2).det :=
    matrix_pos (mem_sigma.mp hr).2
  have hoff (r) (hr : r ∈ V) : OffScalar (reduce N (matrix r.2)) := by
    obtain ⟨hi,ht⟩ := mem_sigma.mp hr
    rw [(mem_packet.mp ht).2.2]
    exact ho r.1 hi
  obtain ⟨M,hM,e⟩ := graph_sum h V (fun r => matrix r.2) (fun r => c r.1) hpos hoff
    (fun g z => by rw [show V = s.sigma packet from rfl,sum_sigma]; exact vanishing hv g z) l
  refine ⟨M,hM,?_⟩
  intro L hL hd Z hz
  have he := e L hL hd (fun r => Z r.1 r.2)
    (fun r hr => hz _ (mem_sigma.mp hr).1 _ (mem_sigma.mp hr).2)
  simpa only [V,sum_sigma,Finset.mul_sum] using he

end Packets

/-!
Fixed nodes on a single graph (RankTheory/Kernel.md, §2). At a level
divisible by N times the determinant, conjugation preserves the left
Γ(N)-coset. Freeness at level N then recovers the matrix from its
fixed point and its left coset.
-/
section FixedPoints

variable {N L n : ℕ} {x y : Node} {A : MatInt} {T : Finset Node}

theorem left_of_similar (hd : N * n ∣ L) (hx : Fixed n x) (h : Similar L x y) :
    LeftEq N x.1 y.1 := by
  obtain ⟨γ,hγ,rfl⟩ := similar_move_iff.mp h
  have hd' : N * x.1.det.natAbs ∣ L := by rw [hx.1,Int.natAbs_natCast]; exact hd
  obtain ⟨δ,hδ,e⟩ := deep_conjugate (N := N) hx.2.1.1 (principal_mono hd' (principal_inv hγ))
  have hg := principal_mono (dvd_trans (dvd_mul_right N n) hd) hγ
  refine ⟨γ * δ,principal_mul hg hδ,?_⟩
  change (γ * δ).val * x.1 = γ.val * x.1 * (γ⁻¹).val
  rw [val_mul,mul_assoc,e,mul_assoc]

theorem node_unique (hN : 32 ≤ N) (hx : Fixed n x) (hy : Fixed n y)
    (h : LeftEq N x.1 y.1) (he : x.2 = y.2) : x = y := by
  obtain ⟨γ,hγ,e⟩ := h
  have hf := hy.2.1.2
  rw [← he,← e,moebiusAct_coe_mul γ hx.2.1.1,hx.2.1.2] at hf
  have hg := principal_free hN hγ hf
  subst γ
  change (1 : MatInt) * x.1 = y.1 at e
  exact Prod.ext ((one_mul _).symm.trans e) he

theorem similar_of_left (hN : 32 ≤ N) (hd : N * n ∣ L)
    (hx : Fixed n x) (hy : Fixed n y) (h : LeftEq N x.1 y.1)
    (hs : Curve.SameLevel L x.2 y.2) : Similar L x y := by
  obtain ⟨γ,hγ,he⟩ := hs
  have hm := similar_move hγ x
  exact similar_move_iff.mpr ⟨γ,hγ,node_unique hN (similar_fixed hm hx) hy
    (left_trans (left_symm (left_of_similar hd hx hm)) h) he⟩

def points (N : ℕ) (T : Finset Node) (A : MatInt) : Finset ℍ :=
  (T.filter fun x => LeftEq N A x.1).image Prod.snd

theorem points_reps (hN : 32 ≤ N) (hd : N * n ∣ L) (hT : Complete L (Fixed n) T)
    (hA : 0 < A.det) (hn : A.det = (n : ℤ)) (ho : OffScalar (reduce N A)) :
    Curve.Reps L (meet N A) (points N T A) := by
  intro z hz
  have hs : Curve.SameLevel N (moebiusAct A z) z := by
    by_contra h
    exact hz (ite_eq_right h)
  obtain ⟨γ,hγ,he⟩ := hs
  let x : Node := (γ.val * A,z)
  have hl : LeftEq N A x.1 := ⟨γ,hγ,rfl⟩
  have hx : Fixed n x := by
    have e : x.1.det = A.det := by
      change (γ.val * A).det = A.det
      rw [Matrix.det_mul,γ.property,one_mul]
    refine ⟨e.trans hn,⟨by rw [e]; exact hA, (moebiusAct_coe_mul γ hA z).trans he⟩,?_⟩
    intro a ha
    apply ho a
    rw [← residue_of_left hl,ha,map_zsmul,map_one]
  obtain ⟨y,⟨hy,hxy⟩,uniq⟩ := hT.2 x hx
  have hly := left_trans hl (left_of_similar hd hx hxy)
  refine ⟨y.2,⟨mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hly⟩,rfl⟩,?_⟩,?_⟩
  · obtain ⟨δ,hδ,eq,_⟩ := hxy
    exact ⟨δ,hδ,eq⟩
  · rintro w ⟨hw,hs⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨hv,hlv⟩ := mem_filter.mp hv
    have hsv := similar_of_left hN hd hx (hT.1 v hv) (left_trans (left_symm hl) hlv) hs
    exact congrArg Prod.snd (uniq _ ⟨hv,hsv⟩)

theorem points_sum (hN : 32 ≤ N) (hT : Complete L (Fixed n) T)
    (hA : 0 < A.det) (l : APt →+ ℂ) :
    (∑ z ∈ points N T A, (meet N A z : ℂ) * l (Curve.mapPt z)) =
      ∑ x ∈ T, if LeftEq N A x.1 then l (Curve.mapPt x.2) else 0 := by
  unfold points
  rw [sum_image,← sum_filter]
  · refine sum_congr rfl fun x hx => ?_
    obtain ⟨hx,γ,hγ,he⟩ := mem_filter.mp hx
    have hs : Curve.SameLevel N (moebiusAct A x.2) x.2 :=
      ⟨γ,hγ,by rw [← moebiusAct_coe_mul γ hA,he,(hT.1 x hx).2.1.2]⟩
    rw [meet,ite_eq_left hs,Int.cast_one,one_mul]
  · intro x hx y hy he
    obtain ⟨hx,hlx⟩ := mem_filter.mp hx
    obtain ⟨hy,hly⟩ := mem_filter.mp hy
    exact node_unique hN (hT.1 _ hx) (hT.1 _ hy) (left_trans (left_symm hlx) hly) he

theorem table_sum [NeZero N] (hN : 32 ≤ N) {S : Samples} (hs : Full L S)
    (i : Key N) (l : APt →+ ℂ) :
    (∑ t ∈ packet i, ∑ z ∈ points N (S i.1) (matrix t),
      (meet N (matrix t) z : ℂ) * l (Curve.mapPt z)) = fixedTable N S l i := by
  calc
    _ = ∑ t ∈ packet i, ∑ x ∈ S i.1,
        if LeftEq N (matrix t) x.1 then l (Curve.mapPt x.2) else 0 :=
      sum_congr rfl fun t ht => points_sum hN (hs _) (matrix_pos ht) l
    _ = _ := by
      rw [sum_comm,fixedTable]
      refine sum_congr rfl fun x hx => ?_
      by_cases h : reduce N x.1 = i.2
      · rw [ite_eq_left h]
        obtain ⟨t,⟨ht,hl⟩,hu⟩ := packet_unique i ((hs i.1).1 x hx).1 h
        rw [sum_eq_single_of_mem t ht,ite_eq_left hl]
        exact fun u hu' hn => ite_eq_right fun he => hn (hu u ⟨hu',he⟩)
      · rw [ite_eq_right h]
        refine sum_eq_zero fun t ht => ite_eq_right fun hl => h ?_
        exact (residue_of_left hl).trans (mem_packet.mp ht).2.2

end FixedPoints

/-!
Use one level for the whole relation so
that the degree of the cover cancels from the fixed-point identity.
-/
section Descent

private theorem table_lifts {N L : ℕ} [NeZero N] [NeZero L] (hN : 32 ∣ N) (hd : N ∣ L)
    {S T : Samples} (hs : Full N S) (ht : Full L T) (l : HqqTwin.APt →+ ℂ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, fixedTable N T l i = (d : ℂ) * fixedTable N S l i := by
  obtain ⟨d,hp,hm⟩ := lift_sum (Nat.le_of_dvd (NeZero.pos N) hN) hd
  refine ⟨d,hp,fun i => ?_⟩
  let e (x : Node) := if reduce N x.1 = i.2 then l (Curve.mapPt x.2) else 0
  have he : Descends N (Fixed i.1.val) e := by
    intro x y hx h
    refine ⟨similar_fixed h hx,?_⟩
    have hred := similar_reduce h
    obtain ⟨γ,hγ,eq,_⟩ := h
    unfold e
    rw [hred,← eq,Curve.periodic_map hN γ hγ]
  exact hm (hs i.1) (ht i.1) he

theorem local_test {N : ℕ} [NeZero N] (hN : 32 ∣ N) (h : GraphLaw N)
    {S : Samples} (hs : Full N S) (l : HqqTwin.APt →+ ℂ) :
    LocalTest (OffScalar (N := N)) (fixedTable N S l) := by
  intro s c ho hv
  obtain ⟨M,hM,hg⟩ := packet_sum h s c ho hv l
  let L := M * (N * ∏ i ∈ s, i.1.val)
  have hL : 0 < L := Nat.mul_pos hM
    (Nat.mul_pos (NeZero.pos N) (prod_pos fun i _ => i.1.property))
  have : NeZero L := ⟨hL.ne'⟩
  have hd : N ∣ L := dvd_trans (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hn : 32 ≤ N := Nat.le_of_dvd (NeZero.pos N) hN
  choose T hT using fun n : ℕ+ => fixed_complete L n.val n.property
  have ht : Full L T := hT
  obtain ⟨d,hp,he⟩ := table_lifts hN hd hs ht l
  have hz := hg L hL (dvd_mul_right _ _)
    (fun i t => points N (T i.1) (matrix t)) (by
      intro i hi t ht'
      have hdi : N * i.1.val ∣ L := dvd_trans
        (Nat.mul_dvd_mul_left N (dvd_prod_of_mem (fun j : Key N => j.1.val) hi))
        (dvd_mul_left _ _)
      exact points_reps hn hdi (ht i.1) (matrix_pos ht') (matrix_det ht')
        (by rw [(mem_packet.mp ht').2.2]; exact ho i hi))
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne' : (d : ℂ) ≠ 0)
  rw [mul_zero,← hz,Theta.row,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [table_sum hn ht i l,he,mul_left_comm]

end Descent

end
end HqqPT.Graphs

end

-- Twists.Pic.Realization
section

/-! Realization of the two weighted CM intersection series
by a single holomorphic modular form. -/
namespace HqqPT.Pic
open Orbit Indefinite
open scoped Classical

theorem principal_law (L : ℕ) [NeZero L] (hL : 32 ∣ L) : LinearPrincipal L := by
  intro f g hf hg hf₀ hg₀ Z hZ l
  exact Curve.principal_linear hL (mem_functions.mp hf) (mem_functions.mp hg) hf₀ hg₀ Z hZ l

theorem graphs (N : ℕ) [NeZero N] (h : 32 ∣ N) : GraphLaw N :=
  graph_law h (fun _ he _ hw => Orbits.principal_free (Nat.le_of_dvd (NeZero.pos N) h) he hw)
    principal_law

theorem realization (u : ℕ) [NeZero (64*u)] (hs : Squarefree u) (hu : u % 8=5 ∨ u % 8=7)
    (S : Samples) (hS : Full (64*u) S) (l : HqqTwin.APt →+ ℂ) :
    Theta.realizes (fixedTable (64*u) S l) (Theta.both (w u)) := by
  have hd : 32 ∣ 64*u := dvd_trans (by decide : 32 ∣ 64) (dvd_mul_right ..)
  exact Theta.form_of_test descent (Graphs.local_test hd (graphs _ hd) hS l) (supported hs hu)

end HqqPT.Pic

end
