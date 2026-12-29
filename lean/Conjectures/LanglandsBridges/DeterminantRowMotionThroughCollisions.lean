import Mathlib

namespace MotionSeat

theorem clearing {F : Type} [Field F] (R : Subring F) (D : Fˣ) (hD : (D : F) ∈ R) :
    ∃ S : Subring F, R ≤ S ∧ (D : F)⁻¹ ∈ S ∧
      ∀ x : F, x ∈ S ↔ ∃ n : ℕ, (D : F)^n * x ∈ R := by
  let S := Subring.closure (insert (D : F)⁻¹ (R : Set F))
  have hle : R ≤ S := fun _ hx => Subring.subset_closure (Set.mem_insert_of_mem _ hx)
  have hi : (D : F)⁻¹ ∈ S := Subring.subset_closure (Set.mem_insert _ _)
  have hn : (D : F) ≠ 0 := D.ne_zero
  have base (x : F) (hx : x ∈ R) : ∃ n : ℕ, (D : F)^n * x ∈ R :=
    ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
  refine ⟨S, hle, hi, ?_⟩
  intro x
  constructor
  · intro hx
    refine Subring.closure_induction (p := fun a _ => ∃ n : ℕ, (D : F)^n * a ∈ R)
      ?_ (base 0 R.zero_mem) (base 1 R.one_mem) ?_ ?_ ?_ hx
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | h
      · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hn]; exact R.one_mem⟩
      · exact base a h
    · rintro a b _ _ ⟨m, hm⟩ ⟨n, hn'⟩
      refine ⟨m+n, ?_⟩
      rw [pow_add, show (D : F)^m * (D : F)^n * (a + b) =
        (D : F)^n * ((D : F)^m * a) + (D : F)^m * ((D : F)^n * b) by ring]
      exact R.add_mem (R.mul_mem (R.pow_mem hD n) hm) (R.mul_mem (R.pow_mem hD m) hn')
    · rintro a _ ⟨m, hm⟩
      exact ⟨m, by rw [mul_neg]; exact R.neg_mem hm⟩
    · rintro a b _ _ ⟨m, hm⟩ ⟨n, hn'⟩
      exact ⟨m+n, by rw [pow_add, mul_mul_mul_comm]; exact R.mul_mem hm hn'⟩
  · rintro ⟨n, hn'⟩
    have he := S.mul_mem (S.pow_mem hi n) (hle hn')
    rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hn), one_mul] at he
    exact he

end MotionSeat

namespace MotionSeat

theorem sandwich {F G I : Type} [Field F] [Group G] [Fintype I] [DecidableEq I]
    (rep : G →* Matrix I I F) (w : I → ℕ) (tor : Fˣ →* G)
    (hw : ∀ i, w i ≤ 2) (ht : ∀ b, rep (tor b) = Matrix.diagonal (fun i => (b : F)^w i))
    (S : Subring F) (d e : Fˣ) (h v : G)
    (he : (e : F) ∈ S) (hd : (d : F)⁻¹ ∈ S) (hD : (d : F) ∈ S)
    (hh : (∀ i j, rep h i j ∈ S) ∧ ∀ i j, rep h⁻¹ i j ∈ S)
    (hv : (∀ i j, rep v i j ∈ S) ∧ ∀ i j, rep v⁻¹ i j ∈ S) :
    (∀ i j, rep (h * tor (e/d) * v) i j ∈ S) ∧
    ∀ i j, (((e : F)^2) • rep (h * tor (e/d) * v)⁻¹) i j ∈ S := by
  have prod {A B : Matrix I I F} (ha : ∀ i j, A i j ∈ S) (hb : ∀ i j, B i j ∈ S) :
      ∀ i j, (A * B) i j ∈ S := by
    intro i j
    rw [Matrix.mul_apply]
    exact S.sum_mem fun l _ => S.mul_mem (ha i l) (hb l j)
  constructor
  · rw [map_mul, map_mul]
    refine prod (prod hh.1 ?_) hv.1
    intro i j
    rw [ht, Matrix.diagonal_apply, Units.val_div_eq_div_val, div_eq_mul_inv]
    split
    · exact S.pow_mem (S.mul_mem he hd) _
    · exact S.zero_mem
  · rw [mul_inv_rev, mul_inv_rev, ← map_inv, inv_div, map_mul, map_mul,
      ← Matrix.mul_smul, ← Matrix.smul_mul]
    refine prod hv.2 (prod ?_ hh.2)
    intro i j
    rw [ht, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    split
    · rw [Units.val_div_eq_div_val, div_pow, ← Nat.sub_add_cancel (hw i), pow_add,
        mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ e.ne_zero)]
      exact S.mul_mem (S.pow_mem he _) (S.pow_mem hD _)
    · rw [mul_zero]
      exact S.zero_mem

end MotionSeat

namespace MotionSeat

theorem rowFormula {F G I J : Type} [Field F] [Group G] [Fintype I] [DecidableEq I]
    (o : I) (a : J → I) (w : I → ℕ) (tor : Fˣ →* G) (rad : (J → F) → G)
    (rep : G →* Matrix I I F) (ho : w o = 0) (ha : ∀ j, w (a j) = 1)
    (ht : ∀ b, rep (tor b) = Matrix.diagonal (fun i => (b : F)^w i))
    (hr : ∀ x i, rep (rad x) i o = (if i = o then 1 else 0) ∧
      ∀ j, rep (rad x) i (a j) =
        (if i = a j then 1 else 0) + (if i = o then x j else 0))
    (p : I → F) (h : G) (b : Fˣ) (x : J → F) :
    let row := fun (g : G) (j : I) => ∑ i, p i * rep g i j
    row (h * tor b * rad x) o = row h o ∧
      ∀ j, row (h * tor b * rad x) (a j) = (b : F) * row h (a j) + row h o * x j := by
  dsimp only
  rw [map_mul, map_mul, ht]
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply]
    simp [fun k => (hr x k).1, mul_ite, Matrix.mul_diagonal, ho]
  · intro j
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply]
    simp [fun k => (hr x k).2 j, mul_add, Finset.sum_add_distrib, mul_ite,
      Matrix.mul_diagonal, ho, ha]
    ring

end MotionSeat

theorem Conjectures.LanglandsBridges.DeterminantRowMotionThroughCollisions : (by
  classical
  exact
    ∀ (F G I J B : Type) [Field F] [Group G] [Fintype I] [DecidableEq I]
      [Fintype J] [DecidableEq J] (R : Subring F) (O : B → Subring F)
      (o : I) (a : J → I) (w : I → ℕ)
      (D : Fˣ) (tor : Fˣ →* G) (rad : (J → F) → G)
      (rep : G →* Matrix I I F),
      let M := Matrix I I F
      let definedOver := fun (S : Subring F) (A : M) => ∀ i j, A i j ∈ S
      let reg := fun (S : Subring F) (g : G) =>
        definedOver S (rep g) ∧ definedOver S (rep g⁻¹)
      let bounded := fun (b : Fˣ) (g : G) =>
        definedOver R (rep g) ∧ definedOver R (((b : F)^2) • rep g⁻¹)
      let clear := fun x : F => ∃ n : ℕ, (D : F)^n * x ∈ R
      (D : F) ∈ R →
      (∀ b, R ≤ O b) →
      (∀ x, (clear x → (∀ b, x ∈ O b) → x ∈ R)) →
      w o = 0 → (∀ i, w i ≤ 2) → (∀ j, w (a j) = 1) →
      (∀ b, rep (tor b) = Matrix.diagonal (fun i => (b : F) ^ w i)) →
      rad 0 = 1 → (∀ x y, rad (x+y) = rad x * rad y) →
      (∀ b x, rad x * tor b = tor b * rad ((b : F) • x)) →
      (∀ x i, rep (rad x) i o = (if i = o then 1 else 0) ∧
        ∀ j, rep (rad x) i (a j) =
          (if i = a j then 1 else 0) + (if i = o then x j else 0)) →
      (∀ (S : Subring F) (x : J → F), ((∀ j, x j ∈ S) → reg S (rad x))) →
      ∀ (g : G) (p : I → F) (s : F) (E : Fˣ),
        let row := fun (h : G) (j : I) => ∑ i, p i * rep h i j
        let q := row g o
        let r := fun j => row g (a j)
        let move := fun (h : G) (d e : Fˣ) (t : F) =>
          h * tor (e / d) * rad (fun j => -t * row h (a j) / (d : F))
        let z := move g D E s
        bounded D g → (∀ i, p i ∈ R) → s ∈ R → (E : F) = (D : F) + s*q →
        (∀ b, ∃ (h : G) (x : J → F), reg (O b) h ∧
          (∀ j, x j ∈ O b) ∧ g = h * tor D * rad x) →
        bounded E z ∧
        (∀ b (h : G) (x : J → F), (reg (O b) h → (∀ j, x j ∈ O b) →
          g = h * tor D * rad x →
          let y := fun j => x j + s * (q*x j - r j) / (D : F)
          (∀ j, y j ∈ O b) ∧ z = h * tor E * rad y)) ∧
        row z o = q ∧ (∀ j, row z (a j) = r j) ∧
        move z E D (-s) = g ∧
        (∀ (t : F) (A : Fˣ), ((A : F) = (E : F) + t*q →
          move z E A t = move g D A (s+t)))) := by
  classical
  intro F G I J B _ _ _ _ _ _ R O o a w D tor rad rep M definedOver reg bounded clear
    hD hO hdes ho hw ha ht h0 hadd hcomm hr hreg g p s E row q r move z hg hp hs he hfac
  have rowF (h : G) (b : Fˣ) (x : J → F) :
      row (h * tor b * rad x) o = row h o ∧
      ∀ j, row (h * tor b * rad x) (a j) = (b : F) * row h (a j) + row h o * x j :=
    MotionSeat.rowFormula o a w tor rad rep ho ha ht hr p h b x
  have mult (h : G) (b c : Fˣ) (x y : J → F) :
      h * tor b * rad x * tor c * rad y =
        h * tor (b*c) * rad ((c : F) • x + y) := by
    rw [mul_assoc (h * tor b) (rad x) (tor c), hcomm, map_mul, hadd]
    simp only [mul_assoc]
  have inc (S : Subring F) (le : R ≤ S) (h : G) (hh : definedOver S (rep h))
      (j : I) : row h j ∈ S :=
    S.sum_mem fun i _ => S.mul_mem (le (hp i)) (hh i j)
  have hre (j : J) : r j ∈ R := inc R le_rfl g hg.1 (a j)
  have hq : q ∈ R := inc R le_rfl g hg.1 o
  have heR : (E : F) ∈ R := he ▸ R.add_mem hD (R.mul_mem hs hq)
  let X := fun j => -s * r j / (D : F)
  have hz : z = g * tor (E / D) * rad X := rfl
  have hlocal (b : B) (h : G) (x : J → F) (hh : reg (O b) h) (hx : ∀ j, x j ∈ O b)
      (hgh : g = h * tor D * rad x) :
      let y := fun j => x j + s * (q*x j - r j) / (D : F)
      (∀ j, y j ∈ O b) ∧ z = h * tor E * rad y := by
    intro y
    constructor
    · have hf := rowF h D x
      have ho' : q = row h o := by dsimp [q]; rw [hgh,hf.1]
      intro j
      have hr' : r j = (D : F)*row h (a j) + row h o*x j := by
        dsimp [r]; rw [hgh,hf.2 j]
      have hy : y j = x j - s * row h (a j) := by
        dsimp only [y]
        rw [ho', hr']
        field_simp
        ring
      rw [hy]
      exact (O b).sub_mem (hx j) ((O b).mul_mem (hO b hs) (inc _ (hO b) h hh.1 _))
    · rw [hz,hgh,mult,mul_div_cancel]
      congr 2
      funext j
      change ((E / D : Fˣ) : F) * x j + (-s * r j / (D : F)) =
        x j + s * (q*x j - r j) / (D : F)
      rw [Units.val_div_eq_div_val,he]
      field_simp
      ring
  have hzO (b : B) :
      definedOver (O b) (rep z) ∧ definedOver (O b) (((E : F)^2) • rep z⁻¹) := by
    obtain ⟨h,x,hh,hx,heq⟩ := hfac b
    obtain ⟨hy,hz'⟩ := hlocal b h x hh hx heq
    rw [hz']
    have hyreg := hreg (O b) _ hy
    simpa only [div_one] using
      MotionSeat.sandwich rep w tor hw ht (O b) 1 E h _ (hO b heR)
        (by simp) (by simp) hh hyreg
  obtain ⟨S,hS,hDi,hclear⟩ := MotionSeat.clearing R D hD
  have hgs : reg S g := by
    refine ⟨fun i j => hS (hg.1 i j),?_⟩
    intro i j
    apply (hclear _).mpr
    exact ⟨2,hg.2 i j⟩
  have hxs : ∀ j, X j ∈ S := by
    intro j
    dsimp only [X]
    rw [div_eq_mul_inv]
    exact S.mul_mem (hS (R.mul_mem (R.neg_mem hs) (hre j))) hDi
  have hzs := MotionSeat.sandwich rep w tor hw ht S D E g (rad X) (hS heR)
    hDi (hS hD) hgs (hreg S X hxs)
  have hbound : bounded E z := by
    constructor
    · intro i j
      exact hdes _ ((hclear _).mp (hzs.1 i j)) (fun b => (hzO b).1 i j)
    · intro i j
      exact hdes _ ((hclear _).mp (hzs.2 i j)) (fun b => (hzO b).2 i j)
  have hrz (j : J) : row z (a j) = r j := by
    rw [hz,(rowF g (E / D) X).2 j,Units.val_div_eq_div_val,he]
    change ((D : F) + s*q) / (D : F) * r j + q * (-s * r j / (D : F)) = r j
    field_simp
    ring
  have compose (t : F) (A : Fˣ) (hA : (A : F) = (E : F) + t*q) :
      move z E A t = move g D A (s+t) := by
    have htor : E / D * (A / E) = A / D := by rw [mul_comm, div_mul_div_cancel]
    change z * tor (A / E) * rad (fun j => -t * row z (a j) / (E : F)) = _
    simp only [hrz]
    rw [hz, mult, htor]
    unfold move
    congr 2
    funext j
    change ((A / E : Fˣ) : F) * (-s*r j / (D : F)) + -t*r j / (E : F) =
      -(s+t)*r j / (D : F)
    rw [Units.val_div_eq_div_val,hA]
    field_simp
    rw [he]
    ring
  refine ⟨hbound,hlocal,(rowF g (E / D) X).1,hrz,?_,compose⟩
  have hD' : (D : F) = (E : F) + -s*q := by rw [he]; ring
  rw [compose (-s) D hD']
  simp [move]
  exact h0
