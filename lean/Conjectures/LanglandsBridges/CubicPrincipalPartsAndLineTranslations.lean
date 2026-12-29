import Mathlib

namespace CubicParts

lemma complement {R I J : Type} [CommRing R] [Fintype I] [Fintype J]
    (A : Matrix I J R) (e : I ↪ J)
    (h : Function.Bijective (A.submatrix id e).mulVec) (z : J → R) :
    ∃! y : J → R, A.mulVec y = 0 ∧ ∀ j, j ∉ Set.range e → y j = z j := by
  classical
  have restrict (v : J → R) (hv : ∀ j, j ∉ Set.range e → v j = 0) :
      A.mulVec v = (A.submatrix id e).mulVec (v ∘ e) := by
    funext i
    change (∑ j : J, A i j * v j) = ∑ l : I, A i (e l) * v (e l)
    rw [← Finset.sum_subset (s₁ := Finset.univ.image e) (Finset.subset_univ _) (by
      intro j _ hj
      rw [hv j (fun ⟨l,he⟩ => hj (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,he⟩)),mul_zero])]
    exact Finset.sum_image (f := fun j => A i j * v j) e.injective.injOn
  obtain ⟨x,hx⟩ := h.2 (A.mulVec z)
  let y := Function.extend e x (fun _ => (0 : R))
  have hy (j : J) (hj : j ∉ Set.range e) : y j = 0 := by
    simp [y, show ¬∃ i, e i = j from hj]
  have e₁ : y ∘ e = x := funext (e.injective.extend_apply x (fun _ => (0 : R)))
  have e₂ : A.mulVec (z-y) = 0 := by
    rw [Matrix.mulVec_sub, restrict y hy, e₁, hx, sub_self]
  have e₃ (j : J) (hj : j ∉ Set.range e) : (z-y) j = z j := by
    rw [Pi.sub_apply, hy j hj, sub_zero]
  refine ⟨z-y, ⟨e₂,e₃⟩, ?_⟩
  rintro w ⟨hw,he⟩
  have ez (j : J) (hj : j ∉ Set.range e) : (w - (z-y)) j = 0 := by
    rw [Pi.sub_apply, he j hj, e₃ j hj, sub_self]
  have he' : (w - (z-y)) ∘ e = 0 := by
    apply h.1
    rw [← restrict _ ez, Matrix.mulVec_sub, hw, e₂, sub_self, Matrix.mulVec_zero]
  apply sub_eq_zero.mp
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    exact congrFun he' i
  · exact ez j hj

end CubicParts

set_option maxHeartbeats 1000000 in
theorem Conjectures.LanglandsBridges.CubicPrincipalPartsAndLineTranslations : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3] (g m : ℕ), 1 < g →
      let N := 81 * (g - 1)
      let I := Fin N
      let J := Fin m
      let P := MvPolynomial (J × I) k
      N ≤ m →
      ∀ (X : Type) (v : X → I → k),
        Submodule.span k (Set.range v) = ⊤ →
        let atTuple := fun (x : J → X) (p : P) =>
          MvPolynomial.eval (fun ji : J × I => v (x ji.1) ji.2) p
        (∀ p q : P,
          ((∃ x, atTuple x p ≠ 0) → (∃ x, atTuple x q ≠ 0) →
            ∃ x, atTuple x p ≠ 0 ∧ atTuple x q ≠ 0)) →
        ∃ F : P, (∃ x, atTuple x F ≠ 0) ∧
          ∀ (R : Type) [CommRing R] (π : R →+* k) (A : Matrix I J R),
            (∀ r, (π r ≠ 0 → IsUnit r)) →
            MvPolynomial.eval (fun ji : J × I => π (A ji.2 ji.1)) F ≠ 0 →
            let bd := fun z : J → R => A.mulVec z
            (∀ e : I ↪ J, Function.Bijective
              (fun z : I → R => (A.submatrix id e).mulVec z)) ∧
            (∀ (e : I ↪ J) (z : J → R), ∃! y : J → R,
              bd y = 0 ∧ ∀ j, (j ∉ Set.range e → y j = z j)) ∧
            ∀ (W : Type) [AddCommGroup W] [Module R W]
              (pp : W →ₗ[R] (J → R)), Function.Injective pp →
              (∀ z, (z ∈ LinearMap.range pp ↔ bd z = 0)) →
              ∀ z : J → R, (bd z = 0 →
                ∃! w : W, pp w = z ∧
                  ∀ (S : Type) [CommRing S] (ι : R →+* S) (t : J → Sˣ)
                    (a b u d : J → R),
                    ((∀ j, a j * u j + b j * d j = 1) →
                      ∀ j : J,
                        let s := (t j : S)
                        let h := (↑((t j)⁻¹) : S)
                        let G := fun x y l r : R =>
                          (!![ι y, -ι l * s; ι x * h, ι r] : Matrix (Fin 2) (Fin 2) S)
                        let x := a j + z j * b j
                        let r := d j - z j * u j
                        x * u j + b j * r = 1 ∧
                        G x (b j) (u j) r =
                          !![1, 0; ι (pp w j) * h, 1] * G (a j) (b j) (u j) (d j) ∧
                        (G x (b j) (u j) r).det = 1 ∧
                        (b j = 0 → x = a j) ∧
                        ∀ l r' : R, (x * l + b j * r' = 1 →
                          ∃ c : R, G x (b j) l r' =
                            G x (b j) (u j) r * !![1, ι c * s; 0, 1])))) := by
  classical
  intro k _ _ _ g m hg N I J P hN X v hv atTuple hirr
  have hcard : Module.finrank k ↥(Submodule.span k (Set.range v)) = N := by
    rw [hv, finrank_top]
    simp [I]
  have hf := Submodule.exists_fun_fin_finrank_span_eq k (Set.range v)
  rw [hcard] at hf
  obtain ⟨f,hf,_,hlin⟩ := hf
  choose x hx using hf
  have hn : 0 < N := Nat.mul_pos (by decide) (by omega)
  let x₀ := x ⟨0,hn⟩
  let M (e : I ↪ J) : Matrix I I P := Matrix.of fun i j => MvPolynomial.X (e j,i)
  have hM (e : I ↪ J) : ∃ y, atTuple y (M e).det ≠ 0 := by
    let y := Function.extend e x (fun _ => x₀)
    refine ⟨y, ?_⟩
    let ev := MvPolynomial.eval (fun ji : J × I => v (y ji.1) ji.2)
    change ev (M e).det ≠ 0
    rw [RingHom.map_det]
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.linearIndependent_col_iff_isUnit.mp
    have hc : (ev.mapMatrix (M e)).col = f := by
      funext i j
      change ev (MvPolynomial.X (e i, j)) = f i j
      dsimp only [ev]
      rw [MvPolynomial.eval_X]
      change v (y (e i)) j = f i j
      rw [show y (e i) = x i from e.injective.extend_apply x (fun _ => x₀) i, hx]
    rwa [hc]
  have hF (s : Finset (I ↪ J)) : ∃ y, atTuple y (∏ e ∈ s, (M e).det) ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => x₀, by simp [atTuple]⟩
    | @insert e s he ih =>
      obtain ⟨y,h1,h2⟩ := hirr _ _ (hM e) ih
      refine ⟨y, ?_⟩
      rw [Finset.prod_insert he]
      dsimp only [atTuple]
      rw [map_mul]
      exact mul_ne_zero h1 h2
  refine ⟨_, hF Finset.univ, ?_⟩
  intro R _ π A hπ hgood bd
  rw [map_prod,Finset.prod_ne_zero_iff] at hgood
  have hb (e : I ↪ J) : Function.Bijective (A.submatrix id e).mulVec := by
    have he := hgood e (Finset.mem_univ _)
    rw [RingHom.map_det] at he
    have hm : IsUnit (A.submatrix id e) := by
      apply (Matrix.isUnit_iff_isUnit_det _).mpr
      apply hπ
      rw [RingHom.map_det]
      convert he using 2
      ext i j
      simp [M]
    exact ⟨Matrix.mulVec_injective_of_isUnit hm, Matrix.mulVec_surjective_iff_isUnit.mpr hm⟩
  refine ⟨hb, fun e => CubicParts.complement A e (hb e), ?_⟩
  intro W _ _ pp hp hr z hz
  obtain ⟨w,hw⟩ := (hr z).mpr hz
  refine ⟨w, ⟨hw, ?_⟩, fun w' h => hp (h.1.trans hw.symm)⟩
  intro S _ ι t a b u d h j s l G x r
  have ht : s * l = 1 := Units.mul_inv (t j)
  have hx : x * u j + b j * r = 1 := by
    dsimp only [x,r]
    linear_combination h j
  refine ⟨hx, ?_, ?_, ?_, ?_⟩
  · dsimp only [G,x,r]
    rw [Matrix.mul_fin_two, hw, map_add, map_mul, map_sub, map_mul]
    ext i j'
    fin_cases i <;> fin_cases j' <;> simp <;> first | ring1 | linear_combination ι (z j) * ι (u j) * ht
  · dsimp only [G]
    rw [Matrix.det_fin_two]
    have he := congrArg ι hx
    rw [map_add, map_mul, map_mul,map_one] at he
    simp
    linear_combination he + ι (u j) * ι x * ht
  · intro hzero
    simp [x,hzero]
  · intro a' b' hab
    let c := u j * b' - a' * r
    have hc : b j * c - u j = -a' := by
      dsimp only [c]
      linear_combination u j * hab - a' * hx
    have hd : x * c + r = b' := by
      dsimp only [c]
      linear_combination b' * hx - r * hab
    refine ⟨c,?_⟩
    have hc' := congrArg ι hc
    have hd' := congrArg ι hd
    rw [map_sub,map_mul,map_neg] at hc'
    rw [map_add,map_mul] at hd'
    dsimp only [G]
    rw [Matrix.mul_fin_two]
    ext i j'
    fin_cases i <;> fin_cases j' <;> simp <;>
      first | linear_combination -s * hc' | linear_combination -hd' - ι x * ι c * ht
