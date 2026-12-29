import Mathlib


theorem markedJoin {X : Type*} [TopologicalSpace X] (R : X → X → Prop)
    (hr : Equivalence R) (Z : Set X) (hZ : IsConnected Z) (A : Finset (Set X))
    (hc : ∀ U ∈ A, IsClosed U ∧ ∀ x ∈ U, ∀ y ∈ U, R x y)
    (hcov : ∀ x ∈ Z, ∃ U ∈ A, x ∈ U) (x : X) (hx : x ∈ Z) (y : X) (hy : y ∈ Z) :
    R x y := by
  classical
  let pieces (P : X → Prop) : Set X := ⋃₀ {U : Set X | U ∈ A ∧ ∀ z ∈ U, P z}
  have cl (P : X → Prop) : IsClosed (pieces P) := by
    have hf : {U : Set X | U ∈ A ∧ ∀ z ∈ U, P z}.Finite :=
      A.finite_toSet.subset (fun _ h => h.1)
    exact hf.isClosed_sUnion (fun U h => (hc U h.1).1)
  have det (P : X → Prop) (z : X) (hz : z ∈ pieces P) : P z := by
    obtain ⟨U,⟨_,h⟩,hzU⟩ := Set.mem_sUnion.mp hz
    exact h z hzU
  let pos := pieces (R x)
  let neg := pieces (fun z => ¬ R x z)
  have cover : Z ⊆ pos ∪ neg := by
    intro z hz
    obtain ⟨U,hU,hzU⟩ := hcov z hz
    by_cases hg : R x z
    · exact Or.inl (Set.mem_sUnion.mpr ⟨U,⟨hU,fun w hw =>
        hr.trans hg ((hc U hU).2 z hzU w hw)⟩,hzU⟩)
    · exact Or.inr (Set.mem_sUnion.mpr ⟨U,⟨hU,fun w hw h =>
        hg (hr.trans h ((hc U hU).2 w hw z hzU))⟩,hzU⟩)
  by_contra hxy
  have xp : x ∈ pos := (cover hx).resolve_right (fun h => det _ x h (hr.refl x))
  have yn : y ∈ neg := (cover hy).resolve_left (fun h => hxy (det _ y h))
  obtain ⟨z,_,hp,hn⟩ := isPreconnected_closed_iff.mp hZ.2 pos neg
    (cl _) (cl _) cover ⟨x,hx,xp⟩ ⟨y,hy,yn⟩
  exact det _ z hn (det _ z hp)



theorem markedMax {C : Type*} [TopologicalSpace C] [CompactSpace C] [ConnectedSpace C]
    (f : C → ℂ) (hf : Continuous f)
    (h : ∀ x : C, ∃ (r : ℝ) (a : ℂ → C), 0 < r ∧ a 0 = x ∧
      ContinuousOn a (Metric.ball 0 r) ∧
      (∀ t : ℝ, (0 < t → t ≤ r → IsOpen (a '' Metric.ball 0 t))) ∧
      DifferentiableOn ℂ (f ∘ a) (Metric.ball 0 r \ {0}))
    (x y : C) : f x = f y := by
  obtain ⟨c,_,hc⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set C).Nonempty from ⟨x,Set.mem_univ _⟩) hf.norm.continuousOn
  let S : Set C := {z | f z = f c}
  have hS : IsClopen S := by
    refine ⟨isClosed_eq hf continuous_const, isOpen_iff_forall_mem_open.mpr ?_⟩
    intro z hz
    change f z = f c at hz
    obtain ⟨r,a,hr,ha,ha',ho,hd⟩ := h z
    have hn := Metric.ball_mem_nhds (0 : ℂ) hr
    have hdiff : DifferentiableOn ℂ (f ∘ a) (Metric.ball 0 r) :=
      (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hn).mp
        ⟨hd,hf.continuousAt.comp (ha'.continuousAt hn)⟩
    have hm : IsMaxOn (norm ∘ (f ∘ a)) (Metric.ball 0 r) 0 := by
      apply isMaxOn_iff.mpr
      intro w _
      change ‖f (a w)‖ ≤ ‖f (a 0)‖
      rw [ha,hz]
      exact isMaxOn_iff.mp hc (a w) (Set.mem_univ _)
    have he := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) r).isPreconnected Metric.isOpen_ball hdiff
      (Metric.mem_ball_self hr) hm
    refine ⟨a '' Metric.ball 0 r, ?_, ho r hr le_rfl, ⟨0,Metric.mem_ball_self hr,ha⟩⟩
    rintro _ ⟨w,hw,rfl⟩
    have hh : f (a w) = f (a 0) := he hw
    exact hh.trans ((congrArg f ha).trans hz)
  have hs : S = Set.univ := hS.eq_univ ⟨c,rfl⟩
  have hv (z : C) : f z = f c := show z ∈ S by rw [hs]; exact Set.mem_univ z
  exact (hv x).trans (hv y).symm



theorem Conjectures.LanglandsBridges.MarkedFiberScalarConstancy : (by
  classical
  exact
    ∀ (X Y I : Type*) [TopologicalSpace X] [ConnectedSpace X]
      [TopologicalSpace Y] (π : X → Y) (dim : Set X → ℕ)
      (C : I → Type*) [∀ i, TopologicalSpace (C i)]
      [∀ i, CompactSpace (C i)] [∀ i, ConnectedSpace (C i)]
      (p : ∀ i, C i → X) (F : Y → ℂ),
      let join := Relation.ReflTransGen (fun x y : X =>
        ∃ i, x ∈ Set.range (p i) ∧ y ∈ Set.range (p i))
      Function.Surjective π → Continuous F →
      (∀ i, Continuous (π ∘ p i)) →
      (∀ Z : Set X, (IsClosed Z → ∃ A : Finset (Set X),
        (∀ U, (U ∈ A → IsClosed U ∧ IsIrreducible U ∧ U ⊆ Z ∧ dim U ≤ dim Z)) ∧
        (∀ x, (x ∈ Z → ∃ U, U ∈ A ∧ x ∈ U)))) →
      (∀ Z : Set X, (IsClosed Z → IsIrreducible Z →
        (dim Z = 0 → Z.Subsingleton) ∧
        (dim Z = 1 → ∃ i, Set.range (p i) = Z) ∧
        (2 ≤ dim Z → ∀ x y, (x ∈ Z → y ∈ Z →
          ∃ U : Set X, IsClosed U ∧ IsConnected U ∧ U ⊆ Z ∧
            dim U < dim Z ∧ x ∈ U ∧ y ∈ U)))) →
      (∀ i (x : C i), ∃ (r : ℝ) (a : ℂ → C i),
        0 < r ∧ a 0 = x ∧ ContinuousOn a (Metric.ball 0 r) ∧
        (∀ t : ℝ, (0 < t → t ≤ r → IsOpen (a '' Metric.ball 0 t))) ∧
        DifferentiableOn ℂ (F ∘ π ∘ p i ∘ a) (Metric.ball 0 r \ {0})) →
      (∀ x y, join x y) ∧
      (∀ i (x y : C i), F (π (p i x)) = F (π (p i y))) ∧
      (∃ c : ℂ, ∀ y, F y = c)) := by
  classical
  intro X Y I _ _ _ π dim C _ _ _ p F join hπ hF hp hcover hdim hloc
  have hr : Equivalence join := by
    refine ⟨fun _ => .refl, ?_, fun h k => Relation.ReflTransGen.trans h k⟩
    intro x y h
    unfold join at h ⊢
    induction h with
    | refl => exact .refl
    | tail _ hab ih =>
      obtain ⟨i, hi, hj⟩ := hab
      exact Relation.ReflTransGen.head ⟨i, hj, hi⟩ ih
  have aux (n : ℕ) : ∀ Z : Set X, dim Z ≤ n → IsClosed Z → IsConnected Z →
      ∀ x ∈ Z, ∀ y ∈ Z, join x y := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Z hn hzc hzk
      obtain ⟨A, hA, hc⟩ := hcover Z hzc
      refine markedJoin join hr Z hzk A ?_ hc
      intro U hu
      obtain ⟨huc, huir, _, hud⟩ := hA U hu
      obtain ⟨h0, h1, h2⟩ := hdim U huc huir
      refine ⟨huc, ?_⟩
      intro x hx y hy
      by_cases d0 : dim U = 0
      · have he : x = y := h0 d0 hx hy
        subst y
        exact hr.refl x
      by_cases d1 : dim U = 1
      · obtain ⟨i, hi⟩ := h1 d1
        rw [← hi] at hx hy
        exact Relation.ReflTransGen.single ⟨i, hx, hy⟩
      obtain ⟨W, hwc, hwk, _, hwd, hwx, hwy⟩ := h2 (by omega) x y hx hy
      exact ih (dim W) (by omega) W le_rfl hwc hwk x hwx y hwy
  have allj (x y : X) : join x y :=
    aux _ Set.univ le_rfl isClosed_univ isConnected_univ x (Set.mem_univ _) y (Set.mem_univ _)
  have eqp (i : I) (x y : C i) : F (π (p i x)) = F (π (p i y)) :=
    markedMax (F ∘ π ∘ p i) (hF.comp (hp i)) (hloc i) x y
  have eqj (x y : X) (h : join x y) : F (π x) = F (π y) := by
    unfold join at h
    induction h with
    | refl => rfl
    | tail _ hab ih =>
      obtain ⟨i, ⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hab
      exact ih.trans (eqp i u v)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  refine ⟨allj, eqp, F (π x), ?_⟩
  intro y
  obtain ⟨z, rfl⟩ := hπ y
  exact eqj z x (allj z x)

