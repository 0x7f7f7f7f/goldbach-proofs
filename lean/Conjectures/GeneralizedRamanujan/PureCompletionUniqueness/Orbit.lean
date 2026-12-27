import Mathlib

namespace PureCompletionOrbit

open scoped Topology
open Filter NormedSpace

theorem smoNeighborhood {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [Module.Finite ℂ A]
    (S : Submodule ℂ A) (π : A →ₗ[ℂ] S) (hπ : ∀ s : S, π s.val = s)
    (Y : S →ₗ[ℂ] A) (x : S) (hs : Function.Surjective (fun y => π (Y y * x.val - x.val * Y y)))
    (R : S → Prop)
    (hr : ∀ y : S, R (π (exp (Y y) * x.val * exp (-(Y y))))) : ∀ᶠ z in 𝓝 x, R z := by
  letI : CompleteSpace A := FiniteDimensional.complete ℂ A
  letI : CompleteSpace S := FiniteDimensional.complete ℂ S
  let T := Y.toContinuousLinearMap
  let P := π.toContinuousLinearMap
  have hex : HasStrictFDerivAt exp (1 : A →L[ℂ] A) 0 := hasStrictFDerivAt_exp_zero
  have ha := (show HasStrictFDerivAt exp (1 : A →L[ℂ] A) (T 0) by simpa using hex).comp
    (0 : S) T.hasStrictFDerivAt
  have hb := (show HasStrictFDerivAt exp (1 : A →L[ℂ] A) (-T 0) by simpa using hex).comp
    (0 : S) T.hasStrictFDerivAt.neg
  have hc := P.hasStrictFDerivAt.comp (0 : S) ((ha.mul_const' x.val).mul' hb)
  have ht := hc.map_nhds_eq_of_surj (by
    rw [LinearMap.range_eq_top]
    intro t
    obtain ⟨y,hy⟩ := hs t
    refine ⟨y,?_⟩
    simp [Function.comp_def, T, P, sub_eq_add_neg, add_comm] at hy ⊢
    exact hy)
  have he : ∀ᶠ t in Filter.map (fun y : S => π (exp (Y y) * x.val * exp (-(Y y)))) (𝓝 0), R t :=
    Filter.eventually_map.mpr (Filter.Eventually.of_forall hr)
  change Filter.map (fun y : S => π (exp (Y y) * x.val * exp (-(Y y)))) (𝓝 0) = 𝓝 (π (exp (Y 0) * x.val * exp (-(Y 0)))) at ht
  rw [ht] at he
  simpa [hπ] using he

theorem smoLift {A : Type} [Ring A] [Algebra ℂ A] (S T : Submodule ℂ A)
    (n : S) (π : A →ₗ[ℂ] S) (hπ : ∀ x : S, π x.val = x)
    (hs : ∀ x : S, ∃ y ∈ T, y * n.val - n.val * y = x.val) :
    ∃ (Y : S →ₗ[ℂ] A) (L : S →ₗ[ℂ] Module.End ℂ S),
      (∀ y, Y y ∈ T) ∧ L n = LinearMap.id ∧
      ∀ (x y : S), L x y = π (Y y * x.val - x.val * Y y) := by
  let μ := LinearMap.mul ℂ A
  let B : S →ₗ[ℂ] T →ₗ[ℂ] S :=
    ((μ.flip - μ).compl₁₂ S.subtype T.subtype).compr₂ π
  have hB : Function.Surjective (B n) := by
    intro x
    obtain ⟨y, hy, h⟩ := hs x
    refine ⟨⟨y, hy⟩, ?_⟩
    change π (y * n.val - n.val * y) = x
    rw [h, hπ]
  obtain ⟨Y,hY⟩ := (B n).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hB)
  exact ⟨T.subtype.comp Y, B.compl₂ Y, fun y => (Y y).property, hY, fun _ _ => rfl⟩

theorem smoDet {A : Type} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]
    (S : Submodule ℂ A) (L : S →ₗ[ℂ] Module.End ℂ S) (n : S)
    (hn : L n = LinearMap.id) :
    ∃ q : MvPolynomial (A →ₗ[ℂ] ℂ) ℂ,
      MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l n.val) q ≠ 0 ∧
      ∀ x : S, MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l x.val) q ≠ 0 →
        Function.Bijective (L x) := by
  classical
  obtain ⟨r,hr⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have hr' (x : S) : r x.val = x := DFunLike.congr_fun hr x
  let b := Module.finBasis ℂ S
  let M := (LinearMap.toMatrix b b).toLinearMap.comp (L.comp r)
  let e (i j : Fin (Module.finrank ℂ S)) : A →ₗ[ℂ] ℂ :=
    { toFun := fun x => M x i j
      map_add' := by intro x y; rw [map_add]; rfl
      map_smul' := by intro a x; rw [map_smul]; rfl }
  let P : Matrix (Fin (Module.finrank ℂ S)) (Fin (Module.finrank ℂ S))
      (MvPolynomial (A →ₗ[ℂ] ℂ) ℂ) := Matrix.of fun i j => MvPolynomial.X (e i j)
  have evalP (x : S) :
      MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l x.val) P.det = LinearMap.det (L x) := by
    rw [RingHom.map_det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    change MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l x.val) (MvPolynomial.X (e i j)) = _
    rw [MvPolynomial.eval_X]
    change LinearMap.toMatrix b b (L (r x.val)) i j = _
    rw [hr']
  refine ⟨P.det, ?_, ?_⟩
  · rw [evalP, hn, LinearMap.det_id]
    exact one_ne_zero
  · intro x hx
    rw [evalP] at hx
    exact (Module.End.isUnit_iff _).mp
      ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))

open scoped Topology
open Filter

theorem smoLine (f : Polynomial ℂ) (hf₀ : f.eval 0 ≠ 0) (hf₁ : f.eval 1 ≠ 0)
    (P : ℂ → Prop) (hP : P 0) (hop : ∀ t, f.eval t ≠ 0 → ∀ᶠ s in 𝓝 t, P s ↔ P t) :
    P 1 := by
  have hf : f ≠ 0 := by
    intro h
    exact hf₀ (by simp [h])
  let S := {t | f.IsRoot t}ᶜ
  have hc : IsConnected S :=
    ((Polynomial.finite_setOfPred_isRoot hf).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected
  letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp hc
  have hl (t : S) : ∀ᶠ s in 𝓝 t, P s.val ↔ P t.val :=
    continuous_subtype_val.continuousAt.eventually (hop t.val t.property)
  have h : IsClopen {x : S | P x.val} := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun x hx =>
        (hl x).mono fun _ h e => hx (h.mp e)
    · exact isOpen_iff_mem_nhds.mpr fun x hx =>
        (hl x).mono fun _ h => h.mpr hx
  exact Set.eq_univ_iff_forall.mp (h.eq_univ ⟨⟨0,hf₀⟩,hP⟩) ⟨1,hf₁⟩

theorem smoRel {A W : Type} [Ring A] (J : Subgroup Aˣ) (r : W → Aˣ) (n x z : A)
    (u : Aˣ) (hu : u ∈ J) (hcr : ∀ w, Commute u (r w)) (hx : u.val * x = z * u.val) :
    (∃ g ∈ J, (∀ w, Commute g (r w)) ∧ g.val * n = z * g.val) ↔
      ∃ g ∈ J, (∀ w, Commute g (r w)) ∧ g.val * n = x * g.val := by
  have hi : (u⁻¹).val * z = x * (u⁻¹).val := by
    apply (Units.mul_right_inj u).mp
    rw [Units.mul_inv_cancel_left, ← mul_assoc, hx, Units.mul_inv_cancel_right]
  constructor
  · rintro ⟨g,hg,hc,he⟩
    refine ⟨u⁻¹ * g, J.mul_mem (J.inv_mem hu) hg, fun w => (hcr w).inv_left.mul_left (hc w), ?_⟩
    change (u⁻¹).val * g.val * n = x * ((u⁻¹).val * g.val)
    rw [mul_assoc, he, ← mul_assoc, hi, mul_assoc]
  · rintro ⟨g,hg,hc,he⟩
    refine ⟨u * g, J.mul_mem hu hg, fun w => (hcr w).mul_left (hc w), ?_⟩
    change u.val * g.val * n = z * (u.val * g.val)
    rw [mul_assoc, he, ← mul_assoc, hx, mul_assoc]

-- Differentiation argument adapted from TangentRootContainment (EDGE-Public IV C3).
open MvPolynomial in
set_option maxHeartbeats 400000 in
private theorem curveZero (A : Type) [Ring A] [Algebra ℂ A] (D : A) (R : ℂ → A)
    (h0 : R 0 = 1)
    (hd : ∀ (l : A →ₗ[ℂ] ℂ) (z : ℂ), HasDerivAt (fun t => l (R t)) (l (R z * D)) z) :
    let P := MvPolynomial (A →ₗ[ℂ] ℂ) ℂ; let ev := fun (p : P) (a : A) => MvPolynomial.eval (fun l => l a) p; ∀ G : Set A, 1 ∈ G → (∀ x ∈ G, ∀ y ∈ G, x*y ∈ G) → (∀ p : P, (∀ a ∈ G, ev p a = 0) → HasDerivAt (fun t : ℂ => ev p (1 + t • D)) 0 0) → ∀ p : P, (∀ a ∈ G, ev p a = 0) → ∀ t, ev p (R t) = 0 := by
  classical
  intro P ev G h1 hm ht
  have op (p : P) : ∃ q : P, ∀ (f : ℂ → A) (a : A) (s : ℂ), f s = a →
      (∀ l : A →ₗ[ℂ] ℂ, HasDerivAt (fun u => l (f u)) (l (a*D)) s) →
      HasDerivAt (fun u => ev p (f u)) (ev q a) s := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨0, fun f a s _ _ => ?_⟩
      simpa [ev] using hasDerivAt_const (𝕜 := ℂ) s c
    | add p q i j =>
      obtain ⟨p',i⟩ := i
      obtain ⟨q',j⟩ := j
      refine ⟨p'+q', fun f a s e h => ?_⟩
      simpa [ev] using! (i f a s e h).add (j f a s e h)
    | mul_X p l i =>
      obtain ⟨p',i⟩ := i
      refine ⟨p' * X l + p * X (l.comp (LinearMap.mulRight ℂ D)), fun f a s e h => ?_⟩
      simpa [ev,e] using! (i f a s e h).mul (h l)
  have diff (p : P) (h : ∀ a ∈ G, ev p a = 0) :
      ∃ q : P, (∀ a ∈ G, ev q a = 0) ∧ ∀ s, HasDerivAt (fun u => ev p (R u)) (ev q (R s)) s := by
    obtain ⟨q,hq⟩ := op p
    refine ⟨q, ?_, fun s => hq R (R s) s rfl ?_⟩
    · intro a ha
      let k := fun l : A →ₗ[ℂ] ℂ => l.comp (LinearMap.mulLeft ℂ a)
      have he (x : A) : ev (rename k p) x = ev p (a*x) := by
        dsimp [ev]
        rw [eval_rename]
        rfl
      have hh := ht (rename k p) (fun x hx => (he x).trans (h _ (hm _ ha x hx)))
      simp_rw [he] at hh
      refine (hq (fun u => a*(1 + u • D)) a 0 (by simp) ?_).unique hh
      intro l
      simpa [mul_add, mul_smul_comm, smul_eq_mul] using
        (((hasDerivAt_id' (𝕜 := ℂ) 0).mul_const (l (a*D))).const_add (l a))
    · exact fun l => hd l s
  have hz (n : ℕ) (p : P) (h : ∀ a ∈ G, ev p a = 0) :
      iteratedDeriv n (fun u => ev p (R u)) 0 = 0 := by
    induction n generalizing p with
    | zero => rw [iteratedDeriv_zero]; change ev p (R 0) = 0; rw [h0]; exact h 1 h1
    | succ n ih =>
      obtain ⟨q,hq,he⟩ := diff p h
      have eq : deriv (fun u => ev p (R u)) = fun u => ev q (R u) :=
        funext fun u => (he u).deriv
      rw [iteratedDeriv_succ', eq]
      exact ih q hq
  intro p h t
  obtain ⟨q,_,he⟩ := diff p h
  have hf : Differentiable ℂ (fun u => ev p (R u)) := fun u => (he u).differentiableAt
  have H := Complex.taylorSeries_eq_of_entire hf 0 t
  simpa only [hz _ p h,smul_zero,tsum_zero] using H.symm

open NormedSpace

set_option maxHeartbeats 400000 in
theorem smoExp {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [Module.Finite ℂ A]
    (J : Subgroup Aˣ) (X : A) :
    let ev := fun (p : MvPolynomial (A →ₗ[ℂ] ℂ) ℂ) (a : A) => MvPolynomial.eval (fun l => l a) p
    (∀ u : Aˣ, (∀ p, (∀ v ∈ J, ev p v.val = 0) → ev p u.val = 0) → u ∈ J) →
    (∀ p, (∀ v ∈ J, ev p v.val = 0) → HasDerivAt (fun t : ℂ => ev p (1 + t • X)) 0 0) →
    ∃ u ∈ J, u.val = exp X ∧ (u⁻¹).val = exp (-X) ∧ ∀ g : Aˣ, Commute g.val X → Commute u g := by
  classical
  intro ev hc hd
  letI : CompleteSpace A := FiniteDimensional.complete ℂ A
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let R := fun z : ℂ => exp (z • X)
  have h0 : R 0 = 1 := by simp [R]
  have hD (l : A →ₗ[ℂ] ℂ) (z : ℂ) :
      HasDerivAt (fun t => l (R t)) (l (R z * X)) z := by
    exact l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const X z)
  let u : Aˣ := ⟨exp X,exp (-X),by
    rw [← exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel, exp_zero],by
    rw [← exp_add_of_commute (Commute.refl X).neg_left, neg_add_cancel, exp_zero]⟩
  refine ⟨u,?_,rfl,rfl,?_⟩
  · let U := {x : A | ∃ v ∈ J, v.val = x}
    have ho : 1 ∈ U := ⟨1,J.one_mem,rfl⟩
    have hm : ∀ a ∈ U, ∀ b ∈ U, a*b ∈ U := by
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact ⟨a*b,J.mul_mem ha hb,rfl⟩
    apply hc
    intro p hp
    rw [show u.val = R 1 by change exp X = exp ((1 : ℂ) • X); rw [one_smul]]
    refine curveZero A X R h0 hD U ho hm
      (fun q hq => hd q (fun v h => hq _ ⟨v,h,rfl⟩)) p ?_ 1
    rintro _ ⟨v,hv,rfl⟩
    exact hp v hv
  · intro g hg
    exact Units.ext hg.exp_right.symm

open NormedSpace Filter
open scoped Topology

set_option maxHeartbeats 400000 in
theorem smoCore {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [Module.Finite ℂ A]
    (S T : Submodule ℂ A) (n : S) (R : A → Prop) (hr : R n.val)
    (hs : ∀ x : S, ∃ y ∈ T, y * n.val - n.val * y = x.val)
    (hact : ∀ (y : A), y ∈ T → ∀ x : S, (exp y * x.val * exp (-y) ∈ S) ∧
      (R (exp y * x.val * exp (-y)) ↔ R x.val))
    (hl : ∀ (p : MvPolynomial (A →ₗ[ℂ] ℂ) ℂ) (a b : A),
      ∃ f : Polynomial ℂ, ∀ t : ℂ, f.eval t =
        MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l ((1-t) • a + t • b)) p) :
    ∃ q : MvPolynomial (A →ₗ[ℂ] ℂ) ℂ,
      MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l n.val) q ≠ 0 ∧
      ∀ x : S, MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l x.val) q ≠ 0 → R x.val := by
  obtain ⟨π, hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have hπ (x : S) : π x.val = x := DFunLike.congr_fun hp x
  obtain ⟨Y,L,hY,hn,hL⟩ := smoLift S T n π hπ hs
  obtain ⟨q,hq,hbij⟩ := smoDet S L n hn
  refine ⟨q,hq,?_⟩
  intro x hx
  obtain ⟨f,hf⟩ := hl q n.val x.val
  let c : ℂ → S := fun t => (1-t) • n + t • x
  have hc : Continuous c := by unfold c; fun_prop
  have hc0 : c 0 = n := by simp [c]
  have hc1 : c 1 = x := by simp [c]
  have hfe (t : ℂ) : f.eval t = MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l (c t).val) q := hf t
  have h0 : f.eval 0 ≠ 0 := by rw [hfe,hc0]; exact hq
  have h1 : f.eval 1 ≠ 0 := by rw [hfe,hc1]; exact hx
  rw [← hc1]
  refine smoLine f h0 h1 (fun t => R (c t).val) (by rw [hc0]; exact hr) ?_
  intro t ht
  rw [hfe] at ht
  have hs' : Function.Surjective (fun y => π (Y y * (c t).val - (c t).val * Y y)) := by
    intro z
    obtain ⟨y,hy⟩ := (hbij (c t) ht).2 z
    exact ⟨y,(hL (c t) y).symm.trans hy⟩
  refine hc.continuousAt.eventually (smoNeighborhood S π hπ Y (c t) hs'
    (fun z => R z.val ↔ R (c t).val) ?_)
  intro y
  obtain ⟨hmem,he⟩ := hact _ (hY y) (c t)
  have e := congrArg (fun z : S => z.val) (hπ ⟨_,hmem⟩)
  change (π (exp (Y y) * (c t).val * exp (-Y y))).val = _ at e
  rw [e]
  exact he


end PureCompletionOrbit

