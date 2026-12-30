import Mathlib

section
namespace BoundedSlope

theorem image_bound {X I : Type} [Finite I] (s : Set X) (f : I → X)
    (h : ∀ x ∈ s, x ∈ Set.range f) : s.Finite ∧ s.ncard ≤ Nat.card I := by
  have he : Set.range f = f '' Set.univ := (Set.image_univ).symm
  have hl : (Set.range f).ncard ≤ Nat.card I := by
    rw [he, ← Set.ncard_univ I]
    exact Set.ncard_image_le
  exact ⟨(Set.finite_range f).subset h, (Set.ncard_le_ncard h).trans hl⟩

theorem small_h (f : ℕ → ℕ) (t N : ℕ) (ht : ∀ i : ℕ, f i ≤ f (i+1) + t)
    (he : f N = 0) : f 0 ≤ N*t := by
  have aux (j : ℕ) : f 0 ≤ f j + j*t := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul]
      have := ht j
      omega
  simpa [he] using aux N

theorem ext_bound {E : Type} (r : E → ℕ) (deg : E → ℤ) (sub : E → E → Prop)
    (g e n B : ℕ) (he : 0 < e)
    (l y : E) (a : ℕ) (f : ℕ → ℕ)
    (hl : |deg l| ≤ (B : ℤ)) (hy : |deg y| ≤ (B : ℤ))
    (hc : ∀ z, sub z y → deg z ≤ (B : ℤ)*r z)
    (hr : r y ≤ n)
    (ha : (a : ℤ) = f 0 + deg y - (r y : ℤ) * (1 - (g : ℤ) + deg l))
    (hh : ∀ j : ℕ, f j ≤ f (j+1) + e * r y ∧
          (0 < f j → deg y ≤ deg l - (e : ℤ) * j ∨
            ∃ z, sub z y ∧ r z < r y ∧ deg y ≤ deg z + deg l - (e : ℤ) * j)) :
    a ≤ ((n+2)*B+1)*e*n + B + n*(g+B) := by
  let N := (n+2)*B+1
  obtain ⟨hl1,hl2⟩ := abs_le.mp hl
  obtain ⟨hy1,hy2⟩ := abs_le.mp hy
  have hn : (e:ℤ)*N ≥ (n+2:ℤ)*B+1 := by
    have hv : N ≤ e*N := Nat.le_mul_of_pos_left N he
    unfold N at hv ⊢
    exact_mod_cast hv
  have hf : f N = 0 := by
    by_contra h
    rcases (hh N).2 (by omega) with h1 | ⟨z,hz,hrz,h1⟩
    · nlinarith
    · have ht := hc z hz
      have hle : (r z:ℤ) ≤ n := by omega
      nlinarith
  have h0 := small_h f (e*r y) N (fun j => (hh j).1) hf
  have h1 : (f 0:ℤ) ≤ (N:ℤ)*e*n := by
    have hh' : f 0 ≤ N*e*n := h0.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hr)
    exact_mod_cast hh'
  have hw : (r y:ℤ) ≤ n := by omega
  have hv : (a:ℤ) ≤ (N:ℤ)*e*n + B + (n:ℤ)*(g+B) := by
    nlinarith
  exact_mod_cast hv

theorem family_bound {E I : Type} [Finite I] (s : Set E) (T : Set (E × E)) (ht : T.Finite)
    (ext : E → E → E → Prop)
    (hf : ∀ p ∈ T, ∃ f : I → E, ∀ x, ext p.1 x p.2 → x ∈ Set.range f)
    (hs : ∀ x ∈ s, ∃ p ∈ T, ext p.1 x p.2) :
    s.Finite ∧ s.ncard ≤ T.ncard * Nat.card I := by
  classical
  have : Finite T := ht
  have hh (p : T) : ∃ f : I → E, ∀ x, ext p.val.1 x p.val.2 → x ∈ Set.range f := hf _ p.property
  choose f h using hh
  have hcov : ∀ x ∈ s, x ∈ Set.range (fun w : T × I => f w.1 w.2) := by
    intro x hx
    obtain ⟨p,hp,he⟩ := hs x hx
    obtain ⟨w,hw⟩ := h ⟨p,hp⟩ x he
    exact ⟨(⟨p,hp⟩,w),hw⟩
  simpa only [Nat.card_prod,Nat.card_coe_set_eq] using image_bound s _ hcov

theorem enlarge {I E : Type} [Nonempty I] (M N : ℕ) (he : M ≤ N)
    (f : (Fin M → I) → E) :
    ∃ g : (Fin N → I) → E, Set.range f ⊆ Set.range g := by
  classical
  refine ⟨fun u => f (fun i => u (Fin.castLE he i)),?_⟩
  rintro _ ⟨v,rfl⟩
  let w : Fin N → I := fun j => if hj : j.val < M then v ⟨j,hj⟩ else Classical.arbitrary _
  refine ⟨w,?_⟩
  have hw : (fun i => w (Fin.castLE he i)) = v := by
    funext i
    simp [w]
  exact congrArg f hw

end BoundedSlope
end

section
namespace BoundedSlope
theorem main : (∀ (k E P : Type) [Field k] [Fintype k] [Fintype P] (g e : ℕ), 0 < e →
    let q := Fintype.card k
    (∀ (r : E → ℕ) (deg : E → ℤ) (sub : E → E → Prop)
      (ext : E → E → E → Prop) (h : E → E → ℕ → ℕ) (a : E → E → ℕ),
      (∀ x, 0 < r x ∧ sub x x) →
      (∀ x m, 1 < r x → m * (r x : ℤ) < deg x + (r x : ℤ) * (1 - (g : ℤ)) →
        ∃ l y, ext l x y ∧ m ≤ deg l) →
      (∀ l x y, ext l x y →
        r l = 1 ∧ sub l x ∧ r x = r y + 1 ∧ deg x = deg l + deg y ∧
        ∀ z, sub z y → ∃ u, sub u x ∧ r u = r z + 1 ∧ deg u = deg z + deg l) →
      (∀ b : ℤ, ∃ f : (P → Fin (g + e + 1)) → E,
        ∀ l, r l = 1 → deg l = b → l ∈ Set.range f) →
      (∀ l y, r l = 1 →
        (∃ f : (Fin (a l y) → k) → E, ∀ x, ext l x y → x ∈ Set.range f) ∧
        (a l y : ℤ) = h y l 0 + deg y - (r y : ℤ) * (1 - (g : ℤ) + deg l) ∧
        ∀ j : ℕ, h y l j ≤ h y l (j+1) + e * r y ∧
          (0 < h y l j → deg y ≤ deg l - (e : ℤ) * j ∨
            ∃ z, sub z y ∧ r z < r y ∧ deg y ≤ deg z + deg l - (e : ℤ) * j)) →
      let bounded := fun (n D : ℕ) (x : E) =>
        r x = n ∧ |deg x| ≤ (D : ℤ) ∧ ∀ z, sub z x → deg z ≤ (D : ℤ) * r z
      (∀ x z, sub z x → r z ≤ r x) →
      ∀ n D : ℕ,
        let B := 4 ^ n * (D + g + e + 1)
        let A := ((n + 2) * B + 1) * e * n + B + n * (g + B)
        let C := ((2 * B + 1) * (g + e + 1) ^ Fintype.card P * q ^ A) ^ n
        let X := {x | bounded n D x}
        X.Finite ∧ X.ncard ≤ C) ) := by
  classical
  intro k E P _ _ _ g e he q r deg sub ext h a h0 hs hE hL hA bounded _hsub n D B A C X
  let L := {l : E | r l = 1 ∧ |deg l| ≤ (B:ℤ)}
  let M := (2*B+1)*(g+e+1)^Fintype.card P
  let W := M * q^A
  have hq : 0 < q := Fintype.card_pos
  have hline : L.Finite ∧ L.ncard ≤ M := by
    choose f hf using hL
    let J := Set.Icc (-(B:ℤ)) (B:ℤ)
    let F : J × (P → Fin (g+e+1)) → E := fun v => f v.1.val v.2
    have hm : Nat.card (J × (P → Fin (g+e+1))) = M := by
      rw [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_fun,Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card,Fintype.card_fin]
      unfold J M
      rw [Set.ncard_Icc,Int.card_Icc,show ((B:ℤ)+1 - -(B:ℤ)).toNat = 2*B+1 by omega]
    rw [← hm]
    apply image_bound L F
    intro l hl
    obtain ⟨j,hj⟩ := hf (deg l) l hl.1 rfl
    exact ⟨(⟨deg l,abs_le.mp hl.2⟩,j),hj⟩
  have aux : ∀ i : ℕ, i ≤ n → ∀ R : ℕ, 4^i * (R+g+e+1) ≤ B →
      let V := {x | bounded i R x}
      V.Finite ∧ V.ncard ≤ W^i := by
    intro i
    induction i with
    | zero =>
      intro _ R _
      have he' : {x | bounded 0 R x} = ∅ := by
        ext x
        have := (h0 x).1
        simp [bounded,this.ne']
      simp [he']
    | succ i ih =>
      intro hi R hR V
      have hr : R+g+e+1 ≤ B :=
        (Nat.le_mul_of_pos_left _ (by positivity : 0 < (4:ℕ)^(i+1))).trans hR
      by_cases hzero : i = 0
      · subst i
        have hv : V ⊆ L := by
          intro x hx
          obtain ⟨hx1,hx2,_⟩ := hx
          exact ⟨hx1, hx2.trans (by omega)⟩
        refine ⟨hline.1.subset hv, (Set.ncard_le_ncard hv hline.1).trans (hline.2.trans ?_)⟩
        rw [pow_one]
        exact Nat.le_mul_of_pos_right _ (by positivity : 0 < q^A)
      let R' := 3*R+g
      let Y := {y | bounded i R' y}
      have hR' : 4^i*(R'+g+e+1) ≤ B := by
        rw [pow_succ,mul_assoc] at hR
        exact (Nat.mul_le_mul_left _ (by unfold R';omega)).trans hR
      have hy : Y.Finite ∧ Y.ncard ≤ W^i := ih (by omega) R' hR'
      have hr' : R' ≤ B := by
        have hw := Nat.le_mul_of_pos_left (R'+g+e+1) (by positivity : 0 < (4:ℕ)^i)
        omega
      have cover : ∀ x ∈ V, ∃ p ∈ L ×ˢ Y, ext p.1 x p.2 := by
        intro x hx
        obtain ⟨hrx,hdeg,hsub⟩ := hx
        obtain ⟨hx1,hx2⟩ := abs_le.mp hdeg
        have hxr : 1 < r x := by omega
        obtain ⟨l,y,hly,hl⟩ := hs x (-(R:ℤ)-g) hxr (by nlinarith)
        obtain ⟨hrl,hsl,heq,hdy,hz⟩ := hE l x y hly
        have hl' := hsub l hsl
        rw [hrl,Nat.cast_one,mul_one] at hl'
        refine ⟨(l,y),?_,hly⟩
        change l ∈ L ∧ y ∈ Y
        refine ⟨⟨hrl,abs_le.mpr ⟨by omega,by omega⟩⟩,
          ⟨by omega,abs_le.mpr ⟨by unfold R';omega,by unfold R';omega⟩,?_⟩⟩
        intro z hzy
        obtain ⟨u,hu,hur,hud⟩ := hz z hzy
        have hc := hsub u hu
        rw [hur,Nat.cast_add,Nat.cast_one,hud] at hc
        have hpos := (h0 z).1
        unfold R'
        push_cast
        nlinarith
      have hf : ∀ p ∈ L ×ˢ Y, ∃ f : (Fin A → k) → E, ∀ x, ext p.1 x p.2 → x ∈ Set.range f := by
        rintro ⟨l,y⟩ ⟨⟨hl1,hl2⟩,hy1,hy2,hy3⟩
        dsimp only at hl1 hl2 hy1 hy2 hy3 ⊢
        obtain ⟨⟨f,hf⟩,ha,hh⟩ := hA l y hl1
        have ha' : a l y ≤ A := by
          apply ext_bound r deg sub g e n B he l y _ (h y l) hl2
            (hy2.trans (by omega)) _ (by omega) ha hh
          intro z hz
          exact (hy3 z hz).trans (mul_le_mul_of_nonneg_right (by omega) (by positivity))
        obtain ⟨f',hf'⟩ := enlarge _ _ ha' f
        exact ⟨f', fun x h' => hf' (hf x h')⟩
      obtain ⟨hv,hcard⟩ := family_bound V _ (hline.1.prod hy.1) ext hf cover
      refine ⟨hv,hcard.trans ?_⟩
      rw [Set.ncard_prod,Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fin]
      calc
        _ ≤ (M * W^i) * q^A := Nat.mul_le_mul_right _ (Nat.mul_le_mul hline.2 hy.2)
        _ = _ := by rw [pow_succ]; unfold W;ring
  exact aux n le_rfl D le_rfl

end BoundedSlope
end

section
namespace SlopeEnd
open Matrix RatFunc
variable {k : Type} [Field k]

lemma invpoly (P : Polynomial k) :
    intDegree (P.aeval (RatFunc.X : RatFunc k)⁻¹) ≤ 0 := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C]
    exact (RatFunc.intDegree_C a).le
  | add a b ha hb =>
    rw [map_add]
    by_cases h : a.aeval (RatFunc.X : RatFunc k)⁻¹ + b.aeval (RatFunc.X : RatFunc k)⁻¹ = 0
    · rw [h,intDegree_zero]
    exact (intDegree_add_le h).trans (max_le ha hb)
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    by_cases h : (Polynomial.aeval (RatFunc.X : RatFunc k)⁻¹) (Polynomial.C a * Polynomial.X ^ n) = 0
    · rw [h, zero_mul,intDegree_zero]
    rw [intDegree_mul h (inv_ne_zero RatFunc.X_ne_zero),intDegree_inv,intDegree_X]
    omega

lemma xp (i : ℕ) : intDegree ((RatFunc.X : RatFunc k)^i) = i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) RatFunc.X_ne_zero,ih,intDegree_X]
    simp

lemma compare (P Q : Polynomial k) (m : ℕ) (z : RatFunc k)
    (hz : z ≠ 0) (hlt : intDegree z < m)
    (he : P.aeval RatFunc.X * RatFunc.X^m = z * Q.aeval RatFunc.X⁻¹) : P = 0 := by
  rw [aeval_X_left_eq_algebraMap] at he
  by_contra h
  have hn : algebraMap (Polynomial k) (RatFunc k) P ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).mpr h
  have hq : Q.aeval (RatFunc.X : RatFunc k)⁻¹ ≠ 0 := by
    intro hw
    rw [hw, mul_zero] at he
    exact mul_ne_zero hn (pow_ne_zero _ RatFunc.X_ne_zero) he
  have hD := congrArg intDegree he
  rw [intDegree_mul hn (pow_ne_zero _ RatFunc.X_ne_zero), intDegree_polynomial, xp,
     intDegree_mul hz hq] at hD
  have := invpoly Q
  omega

noncomputable def D (k : Type) [Field k] (m : ℕ) : Matrix (Fin 2) (Fin 2) (RatFunc k) :=
  !![RatFunc.X ^ m, 0; 0, (RatFunc.X ^ m)⁻¹]

lemma one_way (m n : ℕ) (U V : Matrix.GeneralLinearGroup (Fin 2) (Polynomial k))
    (he : U.val.map (Polynomial.aeval RatFunc.X) * D k m =
      D k n * V.val.map (Polynomial.aeval RatFunc.X⁻¹)) : m ≤ n := by
  by_contra! h
  have h₁ := congrArg (fun M => M 0 0) he
  have h₂ := congrArg (fun M => M 1 0) he
  simp [D, Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂
  have h00 := compare (U.val 0 0) (V.val 0 0) m (RatFunc.X^n)
    (pow_ne_zero _ RatFunc.X_ne_zero) (by rw [xp]; omega) (by simpa using h₁)
  have h10 := compare (U.val 1 0) (V.val 1 0) m (RatFunc.X^n)⁻¹
    (inv_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero)) (by rw [intDegree_inv,xp]; omega)
    (by simpa using h₂)
  have hdet : U.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det U.val).mp U.isUnit).ne_zero
  exact hdet (by simp [Matrix.det_fin_two,h00,h10])

theorem diagonal (k : Type) [Field k] :
    (∀ m, (D k m).det = 1) ∧
    ∀ m n : ℕ, ∀ U V : Matrix.GeneralLinearGroup (Fin 2) (Polynomial k),
      U.val.map (Polynomial.aeval RatFunc.X) * D k m =
      D k n * V.val.map (Polynomial.aeval RatFunc.X⁻¹) → m = n := by
  constructor
  · intro m
    simp [D, Matrix.det_fin_two, RatFunc.X_ne_zero]
  intro m n U V he
  refine Nat.le_antisymm (one_way _ _ _ _ he) (one_way n m U⁻¹ V⁻¹ ?_)
  have hl : U⁻¹.val.map (Polynomial.aeval RatFunc.X) * U.val.map
      (Polynomial.aeval RatFunc.X) = (1 : Matrix (Fin 2) (Fin 2) (RatFunc k)) := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one] <;> simp
  have hr : V.val.map (Polynomial.aeval RatFunc.X⁻¹) * V⁻¹.val.map
      (Polynomial.aeval RatFunc.X⁻¹) = (1 : Matrix (Fin 2) (Fin 2) (RatFunc k)) := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one] <;> simp
  have h' := congrArg (fun x => U⁻¹.val.map (Polynomial.aeval RatFunc.X) * x *
      V⁻¹.val.map (Polynomial.aeval RatFunc.X⁻¹)) he
  rw [← mul_assoc,hl,one_mul, mul_assoc (U⁻¹.val.map _) (D k n * _) _, mul_assoc (D k n), hr,
    mul_one] at h'
  exact h'.symm

theorem count {E k : Type} [Fintype k] (X : Set E) (C : ℕ)
    (hf : X.Finite) (hc : X.ncard ≤ C)
    (Y : Type) (v : Y → E) (s : ℕ) (u : Y → Fin s → k)
    (hv : ∀ y, v y ∈ X) (hinj : ∀ y z, v y = v z → u y = u z → y = z) :
    Finite Y ∧ Nat.card Y ≤ C * Fintype.card k ^ s := by
  let f : Y → X × (Fin s → k) := fun y => (⟨v y,hv y⟩, u y)
  have hi : Function.Injective f := fun y z he =>
    hinj _ _ (congrArg (fun t => t.1.val) he) (congrArg Prod.snd he)
  let _ := hf.fintype
  refine ⟨Finite.of_injective f hi, (Nat.card_le_card_of_injective f hi).trans ?_⟩
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin s → k), Fintype.card_fun,
    Fintype.card_fin, Nat.card_coe_set_eq]
  exact Nat.mul_le_mul_right _ hc

end SlopeEnd
end

theorem Conjectures.Liuxiv.BoundedSlopeCount : (∀ (k E P : Type) [Field k] [Fintype k] [Fintype P] (g e : ℕ), 0 < e →
    let q := Fintype.card k
    (∀ (r : E → ℕ) (deg : E → ℤ) (sub : E → E → Prop)
      (ext : E → E → E → Prop) (h : E → E → ℕ → ℕ) (a : E → E → ℕ),
      (∀ x, 0 < r x ∧ sub x x) →
      (∀ x m, 1 < r x → m * (r x : ℤ) < deg x + (r x : ℤ) * (1 - (g : ℤ)) →
        ∃ l y, ext l x y ∧ m ≤ deg l) →
      (∀ l x y, ext l x y →
        r l = 1 ∧ sub l x ∧ r x = r y + 1 ∧ deg x = deg l + deg y ∧
        ∀ z, sub z y → ∃ u, sub u x ∧ r u = r z + 1 ∧ deg u = deg z + deg l) →
      (∀ b : ℤ, ∃ f : (P → Fin (g + e + 1)) → E,
        ∀ l, r l = 1 → deg l = b → l ∈ Set.range f) →
      (∀ l y, r l = 1 →
        (∃ f : (Fin (a l y) → k) → E, ∀ x, ext l x y → x ∈ Set.range f) ∧
        (a l y : ℤ) = h y l 0 + deg y - (r y : ℤ) * (1 - (g : ℤ) + deg l) ∧
        ∀ j : ℕ, h y l j ≤ h y l (j+1) + e * r y ∧
          (0 < h y l j → deg y ≤ deg l - (e : ℤ) * j ∨
            ∃ z, sub z y ∧ r z < r y ∧ deg y ≤ deg z + deg l - (e : ℤ) * j)) →
      let bounded := fun (n D : ℕ) (x : E) =>
        r x = n ∧ |deg x| ≤ (D : ℤ) ∧ ∀ z, sub z x → deg z ≤ (D : ℤ) * r z
      (∀ x z, sub z x → r z ≤ r x) →
      ∀ n D : ℕ,
        let B := 4 ^ n * (D + g + e + 1)
        let A := ((n + 2) * B + 1) * e * n + B + n * (g + B)
        let C := ((2 * B + 1) * (g + e + 1) ^ Fintype.card P * q ^ A) ^ n
        let X := {x | bounded n D x}
        X.Finite ∧ X.ncard ≤ C ∧
        ∀ (Y : Type) (v : Y → E) (s : ℕ) (u : Y → Fin s → k),
          (∀ y, v y ∈ X) → (∀ y z, v y = v z → u y = u z → y = z) →
          Finite Y ∧ Nat.card Y ≤ C * q ^ s) ∧
    (let X := (RatFunc.X : RatFunc k)
     let D := fun m : ℕ => !![X ^ m, 0; 0, (X ^ m)⁻¹]
     (∀ m, (D m).det = 1) ∧
       ∀ m n : ℕ, ∀ U V : Matrix.GeneralLinearGroup (Fin 2) (Polynomial k),
         U.val.map (Polynomial.aeval X) * D m =
           D n * V.val.map (Polynomial.aeval X⁻¹) → m = n)) := by
  intro k E P _ _ _ g e he q
  refine ⟨?_, SlopeEnd.diagonal k⟩
  intro r deg sub ext h a h0 hs hE hL hA bounded hsub n D B A C X
  obtain ⟨hf,hc⟩ := BoundedSlope.main k E P g e he r deg sub ext h a h0 hs hE hL hA hsub n D
  exact ⟨hf,hc,SlopeEnd.count (k := k) X C hf hc⟩
