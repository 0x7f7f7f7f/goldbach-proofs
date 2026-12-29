import Mathlib
import Conjectures.LanglandsBridges.NearRectangleAlternant
import Conjectures.LanglandsBridges.OrthogonalBoundedWidthWitness.Dimension
import Conjectures.LanglandsBridges.OrthogonalBoundedWidthWitness.Transfer

/- 刘济豪，liuxiv:2612.0205v1，定理 24.14(1)，第 1118 至 1120 页。
本证明用有限张量位置上的置换及双线性型的插入和收缩传递非零性。
近矩形的行长和奇偶性使用社区已核验的 NearRectangleAlternant。 -/

-- 不变型与逆型。
section
namespace OW

theorem dual_form {G I E : Type} [Group G] [Fintype I] [DecidableEq I] [Field E]
    (ρ : G →* Matrix I I E) (D : Matrix I I E) (hs : D.transpose = D)
    (hd : D.det ≠ 0) (hi : ∀ g, (ρ g).transpose * D * ρ g = D) :
    ∃ H : Matrix I I E, H.transpose = H ∧ D * H = 1 ∧
      ∀ g, ρ g * H * (ρ g).transpose = H := by
  have hu : IsUnit D.det := isUnit_iff_ne_zero.mpr hd
  refine ⟨D⁻¹, by rw [Matrix.transpose_nonsing_inv, hs], Matrix.mul_nonsing_inv D hu, ?_⟩
  intro g
  have hz : (ρ g⁻¹).transpose * D = D * ρ g := by
    have h := congrArg (fun X : Matrix I I E => X * ρ g) (hi g⁻¹)
    change (ρ g⁻¹).transpose * D * ρ g⁻¹ * ρ g = D * ρ g at h
    rw [Matrix.mul_assoc _ (ρ g⁻¹), ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one] at h
    exact h
  calc
    ρ g * D⁻¹ * (ρ g).transpose =
        D⁻¹ * (D * ρ g) * D⁻¹ * (ρ g).transpose := by
          rw [Matrix.nonsing_inv_mul_cancel_left D (ρ g) hu]
    _ = D⁻¹ * ((ρ g⁻¹).transpose * D) * D⁻¹ * (ρ g).transpose := by rw [hz]
    _ = D⁻¹ := by
      rw [← Matrix.mul_assoc _ _ D, Matrix.mul_nonsing_inv_cancel_right D _ hu,
        Matrix.mul_assoc, ← Matrix.transpose_mul, ← map_mul, mul_inv_cancel,
        map_one, Matrix.transpose_one, Matrix.mul_one]

end OW
end

-- 取整个矩形内的最低非零次数，保留空图。
section
namespace OW

def Fits {r : ℕ} (M : ℕ) (l : Fin r → ℕ) : Prop := Antitone l ∧ ∀ i, l i ≤ M

theorem minimum {r M : ℕ} (good : (Fin r → ℕ) → ℤ → Prop)
    (hf : ∀ l, Set.Finite {j : ℤ | good l j}) (h0 : ∃ j, good 0 j) :
    ∃ b : ℤ, (∀ (l : Fin r → ℕ) (j : ℤ), Fits M l → good l j → b ≤ j) ∧
      ∃ l, Fits M l ∧ good l b := by
  classical
  let s := {j : ℤ | ∃ l, Fits M l ∧ good l j}
  let g := fun t : Fin r → Fin (M + 1) => {j : ℤ | good (fun i => (t i).val) j}
  have hu : (⋃ t, g t).Finite := Set.finite_iUnion fun t => hf (fun i => (t i).val)
  have hs : s.Finite := by
    apply hu.subset
    rintro j ⟨l, hl, hj⟩
    exact Set.mem_iUnion.mpr ⟨fun i => ⟨l i, Nat.lt_succ_of_le (hl.2 i)⟩, hj⟩
  obtain ⟨j, hj⟩ := h0
  have hz : Fits M (0 : Fin r → ℕ) := ⟨fun _ _ _ => le_rfl, fun _ => Nat.zero_le _⟩
  have hn : hs.toFinset.Nonempty := ⟨j, hs.mem_toFinset.mpr ⟨0, hz, hj⟩⟩
  refine ⟨hs.toFinset.min' hn, ?_, hs.mem_toFinset.mp (hs.toFinset.min'_mem hn)⟩
  intro l a hl ha
  exact hs.toFinset.min'_le a (hs.mem_toFinset.mpr ⟨l, hl, ha⟩)

end OW
end

-- 在同一个最低次数上合并见证和维数估计。
section
open Equiv Finset
open scoped Classical
noncomputable section
namespace OW

variable {r M : ℕ} {E G : Type} [Field E] [CharZero E] [Group G]

theorem near_witness {S : Type} [Fintype S] [DecidableEq S]
    {W : Type} [AddCommGroup W] [Module E W] [Module ℚ W]
    (hr : 2 ≤ r) (hm : r < M) (ρ : G →* Matrix (Fin (2 * r)) (Fin (2 * r)) E)
    (D : Matrix (Fin (2 * r)) (Fin (2 * r)) E) (hs : D.transpose = D) (hd : D.det ≠ 0)
    (hi : ∀ g, (ρ g).transpose * D * ρ g = D)
    (t : Mat E (Fin (2 * r)) S S →ₗ[E] W)
    {a : S → Fin r} (h : Detect (⇑ρ) t M a) :
    ∃ ν : Fin r → ℕ, Fits M ν ∧ (∀ i, M ≤ ν i + (i.val + 1)) ∧
      ∃ (U : Mat E (Fin (2 * r)) S (Box ν)) (V : Mat E (Fin (2 * r)) (Box ν) S),
        Maps (⇑ρ) U ∧ Maps (⇑ρ) V ∧ t (U * Y E (Fin (2 * r)) ν * V) ≠ 0 := by
  obtain ⟨μ,hμ,hb,ht,hmin⟩ := find_shape h
  obtain ⟨ν,hν,hpart,_⟩ :=
    Conjectures.LanglandsBridges.NearRectangleAlternant r M μ hr hm hμ hb
  obtain ⟨H,hs',hDH,hH⟩ := dual_form ρ D hs hd hi
  have hc : Fintype.card (Fin (2 * r)) = Fintype.card (Fin r × Bool) := by
    simp [Nat.mul_comm]
  exact ⟨ν, ⟨hν,fun i => (hpart i).2.1⟩, fun i => (hpart i).2.2.1,
    raise_shape hμ (fun i => (hpart i).1) (fun i => (hpart i).2.2.2) hc hs hs' hDH hi hH ht hmin⟩

theorem degree_witness (hr : 2 ≤ r) (hm : r < M)
    (ρ : G →* Matrix (Fin (2 * r)) (Fin (2 * r)) E)
    (D : Matrix (Fin (2 * r)) (Fin (2 * r)) E) (hs : D.transpose = D) (hd : D.det ≠ 0)
    (hi : ∀ g, (ρ g).transpose * D * ρ g = D)
    (d : (Fin r → ℕ) → ℤ → ℕ)
    (T : ∀ (l m : Fin r → ℕ) (j : ℤ),
      Mat E (Fin (2 * r)) (Box l) (Box m) →ₗ[E] Matrix (Fin (d l j)) (Fin (d m j)) E)
    (hf : ∀ l, Set.Finite {j : ℤ | d l j ≠ 0})
    (hz : ∃ j : ℤ, d 0 j ≠ 0)
    (hid : ∀ l j, T l l j 1 = 1)
    (hmul : ∀ (l m p : Fin r → ℕ) (j : ℤ)
      (f : Mat E (Fin (2 * r)) (Box l) (Box m)) (h : Mat E (Fin (2 * r)) (Box m) (Box p)),
      Maps (⇑ρ) f → Maps (⇑ρ) h → T l p j (f * h) = T l m j f * T m p j h) :
    ∃ b : ℤ, (∀ (l : Fin r → ℕ) (j : ℤ), Fits M l → T l l j (Y E (Fin (2 * r)) l) ≠ 0 → b ≤ j) ∧
      ∃ l : Fin r → ℕ, Fits M l ∧ T l l b (Y E (Fin (2 * r)) l) ≠ 0 ∧
        (∀ i, M ≤ l i + (i.val + 1)) := by
  let I := Fin (2 * r)
  let good := fun (l : Fin r → ℕ) (j : ℤ) => T l l j (Y E I l) ≠ 0
  have hfinite (l : Fin r → ℕ) : Set.Finite {j : ℤ | good l j} := by
    apply (hf l).subset
    intro j hj
    show d l j ≠ 0
    intro hlj
    apply hj
    ext x y
    exact Fin.elim0 (Fin.cast hlj x)
  have hempty : ∃ j, good 0 j := by
    obtain ⟨j,hj⟩ := hz
    refine ⟨j,?_⟩
    unfold good
    rw [Y_empty, hid]
    let x : Fin (d 0 j) := ⟨0,Nat.pos_of_ne_zero hj⟩
    intro h
    have hx := congrArg (fun N : Matrix (Fin (d 0 j)) (Fin (d 0 j)) E => N x x) h
    simp at hx
  obtain ⟨b,hb,l,hl,hn⟩ := minimum (M := M) good hfinite hempty
  have hdet : Detect (⇑ρ) (T l l b) M (fun x : Box l => x.1) := by
    refine ⟨fun x => x.2.val,1,1,fun x => lt_of_lt_of_le x.2.isLt (hl.2 x.1),
      Maps.one,Maps.one,?_⟩
    rw [Matrix.one_mul, Matrix.mul_one]
    exact hn
  obtain ⟨ν,hν,hnear,U,V,hU,hV,hUV⟩ :=
    near_witness hr hm ρ D hs hd hi (T l l b) hdet
  refine ⟨b,hb,ν,hν,?_,hnear⟩
  intro hzero
  apply hUV
  rw [hmul l ν l b _ _ (hU.mul (Maps.young ν)) hV,
    hmul l ν ν b _ _ hU (Maps.young ν), hzero, Matrix.mul_zero, Matrix.zero_mul]

end OW
end
end

theorem Conjectures.LanglandsBridges.OrthogonalBoundedWidthWitness : (by
  classical
  exact
    ∀ r : ℕ, 2 ≤ r → ∃ C : ℕ,
    ∀ (E G : Type) [Field E] [CharZero E] [IsAlgClosed E] [Group G],
      let I := Fin (2 * r)
      let P := Fin r → ℕ
      let Box := fun l : P => Sigma (fun i : Fin r => Fin (l i))
      let Word := fun l : P => Box l → I
      let y := fun (l : P) (g : Equiv.Perm (Box l)) =>
        ∑ s : Equiv.Perm (Box l), ∑ t : Equiv.Perm (Box l),
          if (∀ b, (s b).1 = b.1) ∧ (∀ b, (t b).2.val = b.2.val) ∧ s * t = g
          then (((Equiv.Perm.sign t : ℤˣ) : ℤ) : E) else 0
      let Y := fun l : P => (Matrix.of fun i j : Word l =>
        ∑ g : Equiv.Perm (Box l), if (∀ b, i (g b) = j b) then y l g else 0)
      let dimSpecht := fun l : P => Module.finrank E
        (Submodule.span E (Set.range (fun s : Equiv.Perm (Box l) =>
          fun t : Equiv.Perm (Box l) => y l (s⁻¹ * t))))
      ∀ (ρ : G →* Matrix I I E) (B : Matrix I I E),
        B.transpose = B → B.det ≠ 0 → (∀ g, (ρ g).transpose * B * ρ g = B) →
        (∀ A : Matrix I I E,
          (∀ f : MvPolynomial (I × I) E,
            (∀ g, MvPolynomial.eval (fun i : I × I => ρ g i.1 i.2) f = 0) →
            MvPolynomial.eval (fun i : I × I => A i.1 i.2) f = 0) →
          ∃ g, ρ g = A) →
        let stable := fun U : Submodule E (I → E) =>
          ∀ g : G, ∀ v ∈ U, (ρ g).mulVec v ∈ U
        (∀ U, stable U → ∃ V, stable V ∧ IsCompl U V) →
        let act := fun (l : P) (g : G) =>
          Matrix.of fun i j : Word l => ∏ b : Box l, ρ g (i b) (j b)
        let equiv := fun (l m : P) (f : Matrix (Word l) (Word m) E) =>
          ∀ g : G, act l g * f = f * act m g
        ∀ (d : P → ℤ → ℕ)
          (T : ∀ (l m : P) (j : ℤ),
            Matrix (Word l) (Word m) E →ₗ[E] Matrix (Fin (d l j)) (Fin (d m j)) E),
          (∀ l : P, Set.Finite {j : ℤ | d l j ≠ 0}) →
          (∃ j : ℤ, d 0 j ≠ 0) →
          (∀ (l : P) (j : ℤ), T l l j 1 = 1) →
          (∀ (l m p : P) (j : ℤ) (f : Matrix (Word l) (Word m) E)
            (h : Matrix (Word m) (Word p) E),
            equiv l m f → equiv m p h →
            T l p j (f * h) = T l m j f * T m p j h) →
          ∀ M : ℕ, r < M →
            let fits := fun l : P => Antitone l ∧ ∀ i, l i ≤ M
            ∃ b : ℤ,
              (∀ (l : P) (j : ℤ), fits l → T l l j (Y l) ≠ 0 → b ≤ j) ∧
              ∃ l : P, fits l ∧ T l l b (Y l) ≠ 0 ∧
                (∀ i : Fin r, M ≤ l i + (i.val + 1)) ∧
                r ^ (∑ i, l i) ≤ dimSpecht l * ((∑ i, l i) + 1) ^ C) := by
  classical
  intro r hr
  obtain ⟨C,hC⟩ := OW.count_bound r hr
  refine ⟨C,?_⟩
  intro E G _ _ _ _ I P Box Word y Y dimSpecht ρ B hs hd hi _hclosed stable _hstable act equiv
    d T hf hz hid hmul M hM fits
  have hY (l : P) : Y l = OW.Y E I l := OW.Y_frozen E I l
  obtain ⟨b,hb,l,hl,hn,hnear⟩ := OW.degree_witness hr hM ρ B hs hd hi d T hf hz hid hmul
  refine ⟨b,?_,l,hl,?_,hnear,?_⟩
  · intro k j hk h
    rw [hY] at h
    exact hb k j hk h
  · rw [hY]
    exact hn
  · exact le_trans (hC M l hM hl.1 hl.2 hnear)
      (Nat.mul_le_mul_right _ (OW.tableau_le_dimSpecht r E l hl.1))
