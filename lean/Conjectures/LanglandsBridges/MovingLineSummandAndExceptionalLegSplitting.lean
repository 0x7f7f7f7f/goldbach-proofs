import Mathlib

lemma mlRange {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] {m d : ℕ}
    (u : (Fin m → k) →ₗ[k] V) (r : V →ₗ[k] W) (f : (Fin d → k) →ₗ[k] V)
    (δ : W →ₗ[k] (Fin d → k)) (hu : Function.Injective u) (hd : d ≤ m)
    (hf : LinearMap.range f = LinearMap.ker r) (hr : LinearMap.range r = LinearMap.ker δ)
    (hδ : LinearMap.range δ = LinearMap.ker f) (he : LinearMap.range u ≤ LinearMap.range f) :
    LinearMap.range u = LinearMap.ker r ∧ Function.Surjective r := by
  have hm : Module.finrank k (LinearMap.range u) = m := by
    rw [LinearMap.finrank_range_of_inj hu]
    simp
  have ht := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at ht
  have hle := Submodule.finrank_mono he
  have hk : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  constructor
  · rw [← hf]
    exact Submodule.eq_of_le_of_finrank_le he (by omega)
  · rw [← LinearMap.range_eq_top, hr]
    rw [hk, LinearMap.range_eq_bot] at hδ
    rw [hδ, LinearMap.ker_zero]

open CategoryTheory

lemma mlTrailingId {C : Type} [Category.{0} C] {E M R : C}
    {a : E ⟶ M} {b : M ⟶ E} (ha : a ≫ b = 𝟙 E) (f : E ⟶ R) : a ≫ b ≫ f = f := by
  rw [← Category.assoc, ha, Category.id_comp]

lemma mlTrailingZero {C : Type} [Category.{0} C] [Preadditive C] {E M R S : C}
    {a : E ⟶ M} {b : M ⟶ S} (ha : a ≫ b = 0) (f : S ⟶ R) : a ≫ b ≫ f = 0 := by
  rw [← Category.assoc, ha, Limits.zero_comp]

lemma mlOrth {C : Type} [Category.{0} C] [Preadditive C]
    {E M R : C} (a : E ⟶ R) (b : R ⟶ E) (u : M ⟶ R) (v : R ⟶ M)
    (ha : a ≫ b = 𝟙 E) (hu : u ≫ v = 𝟙 M)
    (hr : b ≫ a + v ≫ u = 𝟙 R) : a ≫ v = 0 := by
  have h := congrArg (fun y : R ⟶ R => a ≫ y ≫ v) hr
  simpa [Preadditive.comp_add, Preadditive.add_comp, mlTrailingId ha, hu] using h

set_option maxHeartbeats 400000 in

theorem Conjectures.LanglandsBridges.MovingLineSummandAndExceptionalLegSplitting : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k]
      (C D A B : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C]
      [CategoryTheory.Category.{0} D] [CategoryTheory.Category.{0} A]
      [CategoryTheory.Category.{0} B]
      (O : CategoryTheory.Functor C D) (j : CategoryTheory.Functor A B)
      (F : ℤ → CategoryTheory.Functor C A)
      (X : Type) (n : X → C → ℕ),
      let V := fun x Y => Fin (n x Y) → k
      let H := fun a b : C => Quiver.Hom a b
      let c : {a b d : C} → H a b → H b d → H a d :=
        fun {a b d} f g => CategoryTheory.CategoryStruct.comp f g
      let idC := fun a : C => CategoryTheory.CategoryStruct.id a
      ∀ (T : ∀ x : X, ∀ Y Z : C, H Y Z →+ (V x Y →ₗ[k] V x Z)),
        (∀ x Y, T x Y Y (idC Y) = LinearMap.id) →
        (∀ x Y Z W (f : H Y Z) (g : H Z W),
          T x Y W (c f g) = (T x Z W g).comp (T x Y Z f)) →
        (∀ Y Z (f : H Y Z), ((∀ x, Function.Bijective (T x Y Z f)) →
          CategoryTheory.IsIso (O.map f))) →
        (∀ Y Z (f : H Y Z), (CategoryTheory.IsIso (O.map f) →
          ∀ i, CategoryTheory.IsIso (j.map ((F i).map f)))) →
        ∀ (E M R G S P L : C)
          (a : H E R) (b : H R E) (u : H M R) (v : H R M)
          (i : H E S) (p : H S E) (l : H G S) (q : H S G)
          (g : H R P) (r : H P R) (h : H R R)
          (w : H G P) (z : H P G) (res : H P L),
          c a b = idC E → c u v = idC M → c b a + c v u = idC R →
          c i p = idC E → c l q = idC G → c p i + c q l = idC S →
          c g (c r h) = idC R → c w z = idC G →
          c (c r h) g + c z w = idC P →
          (∀ m : ℤ, ∀ Y : A, Function.Bijective
            (fun f : Quiver.Hom Y ((F m).obj S) => j.map f)) →
          (∀ x : X, ∃ (d : ℕ) (f : (Fin d → k) →ₗ[k] V x P)
            (δ : V x L →ₗ[k] (Fin d → k)),
            d ≤ n x M ∧
            LinearMap.range f = LinearMap.ker (T x P L res) ∧
            LinearMap.range (T x P L res) = LinearMap.ker δ ∧
            LinearMap.range δ = LinearMap.ker f ∧
            LinearMap.range (T x M P (c u g)) ≤ LinearMap.range f) →
          ∃ (embed : H S P) (back : H P S),
            embed = c p (c a g) + c q w ∧
            c embed back = idC S ∧
            CategoryTheory.IsIso (O.map (c embed res)) ∧
            ∀ m : ℤ,
              let α := (F m).map (c embed res)
              CategoryTheory.IsIso (j.map α) ∧
              ∃ β : Quiver.Hom ((F m).obj L) ((F m).obj S),
                CategoryTheory.CategoryStruct.comp α β =
                  CategoryTheory.CategoryStruct.id ((F m).obj S)) := by
  classical
  intro k _ _ C D A B _ _ _ _ _ O j F X n V H c idC T hid hcomp hO hj
    E M R G S P L a b u v i p l q g r h w z res ha hu hr hi hl hs hg hw hP hfull hdim
  let t : P ⟶ R := r ≫ h
  change a ≫ b = 𝟙 E at ha
  change u ≫ v = 𝟙 M at hu
  change b ≫ a + v ≫ u = 𝟙 R at hr
  change i ≫ p = 𝟙 E at hi
  change l ≫ q = 𝟙 G at hl
  change p ≫ i + q ≫ l = 𝟙 S at hs
  change g ≫ t = 𝟙 R at hg
  change w ≫ z = 𝟙 G at hw
  change t ≫ g + z ≫ w = 𝟙 P at hP
  have hub := mlOrth u v a b hu ha ((add_comm _ _).trans hr)
  have hgz := mlOrth g t w z hg hw hP
  have hwt := mlOrth w z g t hw hg ((add_comm _ _).trans hP)
  have hiq := mlOrth i p l q hi hl hs
  have hlp := mlOrth l q i p hl hi ((add_comm _ _).trans hs)
  let e : S ⟶ P := p ≫ a ≫ g + q ≫ w
  let y : P ⟶ S := t ≫ b ≫ i + z ≫ l
  let U : M ⟶ P := u ≫ g
  let Bk : P ⟶ M := t ≫ v
  have hey : e ≫ y = 𝟙 S := by
    simpa [e,y,Preadditive.comp_add, Preadditive.add_comp, mlTrailingId hg,
      mlTrailingId ha, mlTrailingZero hgz, mlTrailingZero hwt, mlTrailingId hw] using hs
  have hUb : U ≫ Bk = 𝟙 M := by
    simp [U,Bk,mlTrailingId hg,hu]
  have hUy : U ≫ y = 0 := by
    simp [U,y,Preadditive.comp_add,mlTrailingId hg,mlTrailingZero hub,mlTrailingZero hgz]
  have hsum : y ≫ e + Bk ≫ U = 𝟙 P := by
    have eq := congrArg (fun d : R ⟶ R => t ≫ d ≫ g) hr
    simp only [Preadditive.comp_add,Preadditive.add_comp,Category.assoc,Category.id_comp] at eq
    simp only [y,e,Bk,U,Preadditive.comp_add,Preadditive.add_comp,Category.assoc,
      mlTrailingId hi,mlTrailingId hl,mlTrailingZero hiq,mlTrailingZero hlp,
      Category.id_comp,Limits.zero_comp,Limits.comp_zero,add_zero,zero_add]
    rw [add_right_comm,eq,hP]
  have heO : IsIso (O.map (e ≫ res)) := by
    apply hO
    intro x
    obtain ⟨d,f,δ,hd,hf,hres,hδ,he⟩ := hdim x
    have htu : Function.LeftInverse (T x P M Bk) (T x M P U) := by
      intro j
      change ((T x P M Bk).comp (T x M P U)) j = j
      rw [← hcomp, show c U Bk = idC M from hUb, hid]
      rfl
    obtain ⟨hker,hsurj⟩ := mlRange (T x M P U) (T x P L res) f δ htu.injective hd hf hres hδ he
    have hty : Function.LeftInverse (T x P S y) (T x S P e) := by
      intro j
      change ((T x P S y).comp (T x S P e)) j = j
      rw [← hcomp, show c e y = idC S from hey, hid]
      rfl
    change Function.Bijective (T x S L (c e res))
    rw [hcomp]
    constructor
    · apply (injective_iff_map_eq_zero _).2
      intro j hj
      change (T x S P e) j ∈ LinearMap.ker (T x P L res) at hj
      rw [← hker] at hj
      obtain ⟨u,hu⟩ := hj
      rw [← hty j, ← hu]
      change ((T x P S y).comp (T x M P U)) u = 0
      rw [← hcomp, show c U y = 0 from hUy, map_zero]
      rfl
    · intro j
      obtain ⟨s,rfl⟩ := hsurj j
      refine ⟨T x P S y s,?_⟩
      have hs : T x S P e (T x P S y s) + T x M P U (T x P M Bk s) = s := by
        change (((T x S P e).comp (T x P S y)) +
          ((T x M P U).comp (T x P M Bk))) s = s
        rw [← hcomp, ← hcomp, ← map_add, show c y e + c Bk U = idC P from hsum, hid]
        rfl
      have hz : T x P L res (T x M P U (T x P M Bk s)) = 0 := by
        rw [← LinearMap.mem_ker, ← hker]
        exact ⟨_,rfl⟩
      have hz' := congrArg (T x P L res) hs
      rw [map_add,hz,add_zero] at hz'
      exact hz'
  refine ⟨e,y,rfl,hey,heO,?_⟩
  intro m α
  haveI hα : IsIso (j.map α) := hj _ _ _ heO m
  obtain ⟨β,hβ⟩ := (hfull m ((F m).obj L)).surjective (inv (j.map α))
  refine ⟨hα,β,(hfull m ((F m).obj S)).injective ?_⟩
  change j.map β = inv (j.map α) at hβ
  change j.map (α ≫ β) = j.map (𝟙 _)
  rw [Functor.map_comp,hβ,IsIso.hom_inv_id,CategoryTheory.Functor.map_id]

