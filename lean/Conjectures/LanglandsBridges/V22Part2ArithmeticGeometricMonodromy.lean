import Mathlib

namespace ArithmeticMono

variable {J G B H Q W : Type} [Group J] [Group G] [Group B] [Group H] [Group Q] [Group W]

private def fi (V W : Subgroup G) :=
  ∃ S : Finset G, ∀ x ∈ V, ∃ s ∈ S, x*s⁻¹ ∈ W

private def conn (V : Subgroup G) :=
  V ⊓ ⨅ W : {W : Subgroup G // fi V W}, W.val

private def der (V : Subgroup G) :=
  Subgroup.closure {x | ∃ b ∈ V, ∃ c ∈ V, x = b*c*b⁻¹*c⁻¹}

private def cen (V : Subgroup G) :=
  V ⊓ Subgroup.centralizer (V : Set G)

private lemma conn_le {V U : Subgroup G} (h : fi V U) : conn V ≤ U :=
  fun _ hx => Subgroup.mem_iInf.mp hx.2 ⟨U,h⟩

private lemma mono {V U : Subgroup G} (h : V ≤ U) : conn V ≤ conn U := by
  intro x hx
  refine ⟨h hx.1, Subgroup.mem_iInf.mpr ?_⟩
  rintro ⟨W, S, hS⟩
  exact conn_le (V := V) (U := W) ⟨S,fun y hy => hS y (h hy)⟩ hx

private lemma der_le (U : Subgroup G) : der U ≤ U := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨b,hb,c,hc,rfl⟩
  exact U.mul_mem (U.mul_mem (U.mul_mem hb hc) (U.inv_mem hb)) (U.inv_mem hc)

private lemma image_fi (p : G →* B) {W : Subgroup G} (h : fi ⊤ W) :
    fi p.range (W.map p) := by
  classical
  obtain ⟨S,hS⟩ := h
  refine ⟨S.image p, ?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨s,hs,hx⟩ := hS x (Subgroup.mem_top x)
  exact ⟨p s, Finset.mem_image_of_mem _ hs, x*s⁻¹, hx, by simp⟩

private lemma preimage_fi (p : G →* B) {V W : Subgroup B} (hp : p.range ≤ V)
    (h : fi V W) : fi ⊤ (W.comap p) := by
  classical
  obtain ⟨S,hS⟩ := h
  have hh : ∀ s : B, ∃ y : G, (∃ x, p x*s⁻¹ ∈ W) → p y*s⁻¹ ∈ W := by
    intro s
    by_cases he : ∃ x, p x*s⁻¹ ∈ W
    · obtain ⟨x,hx⟩ := he
      exact ⟨x, fun _ => hx⟩
    · exact ⟨1, fun hx => (he hx).elim⟩
  choose y hy using hh
  refine ⟨S.image y, ?_⟩
  intro x _
  obtain ⟨s,hs,hx⟩ := hS (p x) (hp ⟨x,rfl⟩)
  refine ⟨y s, Finset.mem_image_of_mem _ hs, Subgroup.mem_comap.mpr ?_⟩
  have hxy := W.mul_mem hx (W.inv_mem (hy s ⟨x,hx⟩))
  simpa [mul_assoc] using hxy

private lemma maps_conn {S : Subgroup J} {Z : Subgroup B} (e : J →* B)
    (he : S.map e ≤ Z) (hc : conn S = S) : S.map e ≤ conn Z := by
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨he ⟨s,hs,rfl⟩, Subgroup.mem_iInf.mpr ?_⟩
  intro W
  have hf := preimage_fi (e.comp S.subtype)
    (V := Z) (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact he) W.property
  have hv := image_fi S.subtype hf
  rw [Subgroup.range_subtype] at hv
  have h := conn_le hv
  rw [hc] at h
  obtain ⟨x,hx,rfl⟩ := h hs
  exact hx

private lemma conn_kernel {S : Subgroup J} (f : ↥S →* H)
    (hf : (Set.range f).Finite) (x : ↥S) (hx : x.val ∈ conn S) :
    f x = 1 := by
  classical
  have hrep : ∀ y : H, ∃ z : ↥S, y ∈ Set.range f → f z = y := by
    intro y
    by_cases h : y ∈ Set.range f
    · obtain ⟨z,hz⟩ := h
      exact ⟨z,fun _ => hz⟩
    · exact ⟨1,fun h' => (h h').elim⟩
  choose z hz using hrep
  have hfi : fi ⊤ f.ker := by
    refine ⟨hf.toFinset.image z, ?_⟩
    intro y _
    have hy : f y ∈ Set.range f := ⟨y,rfl⟩
    refine ⟨z (f y),Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr hy),?_⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, hz _ hy, mul_inv_cancel]
  have hm := image_fi S.subtype hfi
  rw [Subgroup.range_subtype] at hm
  obtain ⟨y,hy,he⟩ := conn_le hm hx
  have h : y = x := Subtype.ext he
  exact h ▸ (show f y = 1 from hy)

private lemma finite_image (f : J →* H) {S : Subgroup J} (hf : fi ⊤ S)
    (hs : S ≤ f.ker) : (Set.range f).Finite := by
  obtain ⟨T,hT⟩ := hf
  apply (T.finite_toSet.image f).subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨t,ht,hxt⟩ := hT x (Subgroup.mem_top x)
  have h := MonoidHom.mem_ker.mp (hs hxt)
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  exact ⟨t,ht,h.symm⟩


-- A nonempty piece embeds into its set of quotients by any chosen point.
private lemma piece {U V : Set G} (hf : V.Finite)
    (h : ∀ x ∈ U, ∀ y ∈ U, x*y⁻¹ ∈ V) : U.Finite := by
  rcases Set.eq_empty_or_nonempty U with h0 | ⟨y, hy⟩
  · simp [h0]
  exact (hf.image (fun z => z*y)).subset
    (fun x hx => ⟨x*y⁻¹, h x hx y hy, inv_mul_cancel_right x y⟩)

private lemma finite_cap {S N R : Subgroup J} (hf : fi N R)
    (hs : Set.Finite ((S ⊓ R : Subgroup J) : Set J)) :
    Set.Finite ((S ⊓ N : Subgroup J) : Set J) := by
  obtain ⟨T,hT⟩ := hf
  let V := fun t : J => {x : J | x ∈ S ∧ x*t⁻¹ ∈ R}
  have hv : ∀ t, (V t).Finite := by
    intro t
    apply piece hs
    rintro x ⟨hx,hxt⟩ y ⟨hy,hyt⟩
    exact ⟨S.mul_mem hx (S.inv_mem hy), by simpa [mul_assoc] using R.mul_mem hxt (R.inv_mem hyt)⟩
  apply (T.finite_toSet.biUnion (fun t _ => hv t)).subset
  rintro x ⟨hx,hn⟩
  obtain ⟨t,ht,hxt⟩ := hT x hn
  exact Set.mem_iUnion₂.mpr ⟨t,ht,hx,hxt⟩

private lemma abelian (P : Subgroup W) (σ : W →* J) (q : J →* Q)
    (hp : ∀ x y : W, x*y*x⁻¹*y⁻¹ ∈ P) (hmap : P.map σ ≤ q.ker)
    (h : ∀ u : Q, (∀ w, Commute u (q (σ w))) → ∀ y, Commute u y) :
    ∀ x y : Q, Commute x y := by
  have hw : ∀ z : W, ∀ y, Commute (q (σ z)) y := by
    intro z
    apply h
    intro w
    have he := MonoidHom.mem_ker.mp (hmap ⟨_,hp z w,rfl⟩)
    simp only [map_mul,map_inv,mul_inv_eq_iff_eq_mul,one_mul] at he
    exact he
  intro x
  exact h x (fun w => (hw w x).symm)

private lemma der_ker (U : Subgroup J) (q : J →* Q) (h : ∀ x y : Q, Commute x y) :
    der U ≤ q.ker := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x,_,y,_,rfl⟩
  change q (x*y*x⁻¹*y⁻¹) = 1
  simp only [map_mul,map_inv,(h (q x) (q y)).mul_inv_cancel,mul_inv_cancel]

private lemma characters {k X : Type} [Field k] {N C R : Subgroup J}
    (χ : X → J → kˣ) (hr : R ≤ C) (hn : R ≤ N) (hc : conn R = R)
    (hsep : ∀ x ∈ C, (∀ i, χ i x = 1) → x ∈ der C)
    (hm : ∀ i, ∀ x ∈ C, ∀ y ∈ C, χ i (x*y) = χ i x * χ i y)
    (ht : ∀ i, ∃ n : ℕ, 0 < n ∧ ∀ x ∈ N, x ∈ C → χ i x ^ n = 1) :
    R ≤ der C := by
  classical
  intro x hx
  apply hsep x (hr hx)
  intro i
  let f : ↥R →* kˣ :=
    { toFun := fun y => χ i y.val
      map_one' := by
        have e := hm i 1 C.one_mem 1 C.one_mem
        simpa using (mul_left_cancel (a := χ i 1)
          (show χ i 1 * χ i 1 = χ i 1 * 1 by simpa using e.symm))
      map_mul' := fun u v => hm i _ (hr u.property) _ (hr v.property) }
  obtain ⟨n,hn0,he⟩ := ht i
  have hf : (Set.range f).Finite := by
    apply (Polynomial.nthRootsFinset n (1:k)).finite_toSet.of_injOn
      (f := fun t : kˣ => (t:k))
    · rintro _ ⟨u,rfl⟩
      apply (Polynomial.mem_nthRootsFinset hn0 _).mpr
      rw [← Units.val_pow_eq_pow_val]
      change ((χ i u.val ^ n : kˣ) : k) = 1
      rw [he u.val (hn u.property) (hr u.property)]
      rfl
    · exact fun _ _ _ _ eq => Units.ext eq
  exact conn_kernel f hf ⟨x,hx⟩ (by rw [hc]; exact hx)

-- On the central subgroup the commutator with a fixed element is a homomorphism.
private lemma central {S C : Subgroup J} [S.Normal] (hs : S ≤ cen C)
    (hc : conn S = S) (q : J →* Q) (hq : ∀ x y : Q, Commute x y)
    (hf : Set.Finite ((S ⊓ q.ker : Subgroup J) : Set J)) :
    ∀ x : J, ∀ s ∈ S, Commute x s := by
  intro x s hs'
  let F := fun t : J => x*t*x⁻¹*t⁻¹
  have hF : ∀ t ∈ S, F t ∈ S :=
    fun t ht => S.mul_mem (Subgroup.Normal.conj_mem t ht x) (S.inv_mem ht)
  let f : ↥S →* J :=
    { toFun := fun t => F t.val
      map_one' := by simp [F]
      map_mul' := by
        intro a b
        have ha := S.inv_mem a.property
        have hc' : Commute (F b.val) a.val⁻¹ :=
          Subgroup.mem_centralizer_iff.mp (hs ha).2 _ (hs (hF _ b.property)).1
        change F (a.val*b.val) = F a.val * F b.val
        calc
          F (a.val*b.val) = x*a.val*x⁻¹ * (F b.val * a.val⁻¹) := by unfold F; group
          _ = F a.val * F b.val := by rw [hc'.eq]; exact (mul_assoc _ _ _).symm }
  have hr : (Set.range f).Finite := by
    apply hf.subset
    rintro _ ⟨u,rfl⟩
    refine ⟨hF _ u.property, MonoidHom.mem_ker.mpr ?_⟩
    change q (x*u.val*x⁻¹*u.val⁻¹) = 1
    simp only [map_mul,map_inv,(hq (q x) (q u.val)).mul_inv_cancel,mul_inv_cancel]
  have he : x*s*x⁻¹*s⁻¹ = 1 := conn_kernel f hr ⟨s,hs'⟩ (by rw [hc]; exact hs')
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he)

private lemma vanish {S C : Subgroup J} {U : Set B} (e : J →* B)
    (he : Function.Injective e) (hs : conn S = S)
    (hd : ∀ x ∈ C, ∃ d ∈ der C, ∃ s ∈ S, x = d*s)
    (hu : U.Finite) (h : ∀ s ∈ S, e s ∈ U) :
    C = der C := by
  apply le_antisymm _ (der_le _)
  intro x hx
  obtain ⟨d,hd',s,hs',rfl⟩ := hd x hx
  have hf : (Set.range (e.comp S.subtype)).Finite := by
    apply hu.subset
    rintro _ ⟨y,rfl⟩
    exact h _ y.property
  have he' : e s = 1 := conn_kernel _ hf ⟨s,hs'⟩ (by rw [hs]; exact hs')
  have h1 := he (he'.trans (map_one e).symm)
  simpa [h1] using hd'

omit [Group W] in
private lemma proj_center (G : Subgroup B) (b : W → B)
    (Y : Type) [Group Y] (p : B →* Y) (hp : p.ker ≤ cen G)
    (h : Set.Finite {y : Y | y ∈ G.map p ∧ ∀ w, Commute y (p (b w))}) :
    conn (G ⊓ Subgroup.centralizer (Set.range b)) ≤ cen G := by
  let Z := G ⊓ Subgroup.centralizer (Set.range b)
  have hf : (Set.range (p.comp Z.subtype)).Finite := by
    apply h.subset
    rintro _ ⟨z,rfl⟩
    refine ⟨⟨z.val,z.property.1,rfl⟩, ?_⟩
    intro w
    have he := Subgroup.mem_centralizer_iff.mp z.property.2 (b w) ⟨w,rfl⟩
    exact (show Commute z.val (b w) from he.symm).map p
  intro z hz
  exact hp (MonoidHom.mem_ker.mpr (conn_kernel _ hf ⟨z,hz.1⟩ hz))

private lemma descend (q : J →* Q) (p : J →* B)
    (hq : Function.Surjective q) (hp : Function.Surjective p)
    (hk : ∀ x ∈ q.ker, p x = 1) :
    ∃ u : Q →* B, Function.Surjective u ∧ ∀ x, u (q x) = p x := by
  let u := q.liftOfSurjective hq ⟨p, fun x hx => MonoidHom.mem_ker.mpr (hk x hx)⟩
  have hu : ∀ x, u (q x) = p x := fun x => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  refine ⟨u, ?_, hu⟩
  intro b
  obtain ⟨x,rfl⟩ := hp b
  exact ⟨q x, hu x⟩

private lemma dense_pow [TopologicalSpace W] [TopologicalSpace Q] [DiscreteTopology Q]
    (P : Subgroup W) (f : W →* Q) (z : W) (hs : Function.Surjective f)
    (hp : P ≤ f.ker) (hc : Continuous f)
    (hd : Dense {x : W | ∃ n : ℤ, x * (z^n)⁻¹ ∈ P}) :
    ∀ x : Q, ∃ n : ℤ, x = f z ^ n := by
  intro x
  obtain ⟨w, hw⟩ := hs x
  obtain ⟨y,⟨n,hy⟩,he⟩ := hd.exists_mem_open
    ((isOpen_discrete ({x} : Set Q)).preimage hc) ⟨w,hw⟩
  have hh := MonoidHom.mem_ker.mp (hp hy)
  rw [map_mul,map_inv,mul_inv_eq_one,map_zpow] at hh
  exact ⟨n,(show f y = x from he).symm.trans hh⟩

private lemma finite_determinant {k : Type} [Field k] {n : ℕ} {A C : Subgroup J}
    (hfi : fi ⊤ C) (hle : C ≤ A) (hc : C = der C)
    (t : ↥A →* Matrix (Fin n) (Fin n) k) :
    ∃ d : ℕ, 0 < d ∧ ∀ g, (t g).det ^ d = 1 := by
  let f : ↥A →* kˣ := (Matrix.detMonoidHom.comp t).toHomUnits
  have hf : C ≤ f.ker.map A.subtype := by
    conv_lhs => rw [hc]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    let a : ↥A := ⟨x,hle hx⟩
    let b : ↥A := ⟨y,hle hy⟩
    refine ⟨a*b*a⁻¹*b⁻¹, MonoidHom.mem_ker.mpr ?_, rfl⟩
    simp only [map_mul,map_inv,(Commute.all (f a) (f b)).mul_inv_cancel,mul_inv_cancel]
  have hk : C.comap A.subtype ≤ f.ker := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hf (Subgroup.mem_comap.mp hx)
    have he' : y = x := Subtype.ext he
    exact he' ▸ hy
  have hfr := finite_image f (preimage_fi A.subtype le_top hfi) hk
  have hfin : Set.Finite (f.range : Set kˣ) := hfr
  let _ := hfin.to_subtype
  refine ⟨Nat.card ↥f.range, Nat.card_pos, ?_⟩
  intro g
  let y : ↥f.range := ⟨f g, ⟨g,rfl⟩⟩
  have hy : y^Nat.card ↥f.range = 1 := pow_card_eq_one'
  have he : f g ^ Nat.card ↥f.range = 1 :=
    congrArg (fun v : ↥f.range => v.val) hy
  exact congrArg (fun v : kˣ => (v:k)) he

end ArithmeticMono

namespace ArithmeticMono
theorem average {k G : Type} [Field k] [CharZero k] [Group G] {n : ℕ}
    (r : G →* Matrix (Fin n) (Fin n) k) (L : Subgroup G)
    (hf : ∃ s : Finset G, ∀ x : G, ∃ y ∈ s, x*y⁻¹ ∈ L)
    (U : Submodule k (Fin n → k))
    (hu : ∀ g, ∀ x ∈ U, (r g).mulVec x ∈ U)
    (P : Matrix (Fin n) (Fin n) k) (hp : ∀ x, P.mulVec x ∈ U)
    (hid : ∀ x ∈ U, P.mulVec x = x) (hc : ∀ g ∈ L, Commute P (r g)) :
    ∃ V : Submodule k (Fin n → k), (∀ g, ∀ x ∈ V, (r g).mulVec x ∈ V) ∧ IsCompl U V := by
  classical
  obtain ⟨s, hs⟩ := hf
  let F := fun g : G => r (g⁻¹) * P * r g
  let t := s.image F
  have hF (x : G) : F x ∈ t := by
    obtain ⟨y, hy, hxy⟩ := hs x
    refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
    let u := x*y⁻¹
    have he : x = u*y := by simp [u]
    have hcomm := (hc u hxy).eq
    have hr : r (u⁻¹) * ((P * r u) * r y) = P * r y := by
      rw [hcomm, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    change r (y⁻¹) * P * r y = r (x⁻¹) * P * r x
    rw [he, mul_inv_rev, map_mul, map_mul]
    simp only [mul_assoc] at hr ⊢
    rw [hr]
  have hpos : (t.card : k) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨_, hF 1⟩).ne'
  let S := ∑ A ∈ t, A
  have hperm (g : G) : S * r g = r g * S := by
    let C := fun (x : G) (A : Matrix (Fin n) (Fin n) k) => r (x⁻¹) * A * r x
    have cm (x) (A) (ha : A ∈ t) : C x A ∈ t := by
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
      simpa only [C, F, mul_inv_rev, map_mul, mul_assoc] using hF (u*x)
    have cinv (x) (A) : C x⁻¹ (C x A) = A := by
      simp only [C, inv_inv, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
      rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    have ht : r (g⁻¹) * S * r g = S := by
      unfold S
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_bij' (fun A _ => C g A) (fun A _ => C g⁻¹ A) (cm g) (cm g⁻¹)
        (fun A _ => cinv _ _) (fun A _ => by simpa only [inv_inv] using cinv g⁻¹ A)
        (fun _ _ => rfl)
    calc
      S * r g = r g * (r (g⁻¹) * S * r g) := by
        rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
      _ = _ := by rw [ht]
  let D := (t.card : k)⁻¹ • S
  have hd (x) : D.mulVec x ∈ U := by
    rw [show D = (t.card : k)⁻¹ • ∑ A ∈ t, A from rfl, Matrix.smul_mulVec, Matrix.sum_mulVec]
    apply U.smul_mem
    apply U.sum_mem
    intro A ha
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    unfold F
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hu _ _ (hp _)
  have hid' (x) (hx : x ∈ U) : D.mulVec x = x := by
    have hv : ∀ A ∈ t, A.mulVec x = x := by
      intro A ha
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
      unfold F
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hid _ (hu u x hx),
        Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    unfold D S
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec, Finset.sum_congr rfl hv,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hpos]
  refine ⟨LinearMap.ker D.mulVecLin, ?_, ?_⟩
  · intro g x hx
    change D.mulVec x = 0 at hx
    change D.mulVec ((r g).mulVec x) = 0
    have he : D * r g = r g * D := by
      unfold D
      rw [smul_mul_assoc, mul_smul_comm, hperm]
    rw [Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  · have h := LinearMap.isCompl_of_proj
      (f := LinearMap.codRestrict U D.mulVecLin hd) (fun x => Subtype.ext (hid' x x.property))
    have hk : LinearMap.ker (LinearMap.codRestrict U D.mulVecLin hd) =
        LinearMap.ker D.mulVecLin := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff]
      rfl
    rwa [hk] at h
end ArithmeticMono

open ArithmeticMono in
set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.V22Part2ArithmeticGeometricMonodromy : (by
  classical
  exact
    ∀ (W J B Q Δ H k X : Type) [Group W] [Group J] [Group B] [Group Q]
      [Group Δ] [Group H] [Field k] [CharZero k]
      (P : Subgroup W) (σ : W →* J) (e : J →* B) (G : Subgroup B)
      (q : J →* Q) (δ : J →* Δ) (ab : B →* H) (χ : X → J → kˣ),
      let fi := fun {A : Type} [Group A] (U V : Subgroup A) =>
        ∃ s : Finset A, ∀ x ∈ U, ∃ y ∈ s, x*y⁻¹ ∈ V
      let conn := fun {A : Type} [Group A] (U : Subgroup A) =>
        U ⊓ ⨅ V : {V : Subgroup A // fi U V}, V.val
      let cen := fun {A : Type} [Group A] (U : Subgroup A) =>
        U ⊓ Subgroup.centralizer (U : Set A)
      let der := fun U : Subgroup J =>
        Subgroup.closure {x | ∃ a ∈ U, ∃ b ∈ U, x = a*b*a⁻¹*b⁻¹}
      let C := conn (⊤ : Subgroup J)
      let D := der C
      let S := conn (cen C)
      let N := q.ker
      let R := conn N
      let Z := G ⊓ Subgroup.centralizer (Set.range fun w => e (σ w))
      Function.Injective e → Function.Surjective q → Function.Surjective δ →
      (∀ x y : W, x*y*x⁻¹*y⁻¹ ∈ P) → P.map σ ≤ N →
      (∀ u : Q, (∀ w, Commute u (q (σ w))) → ∀ y, Commute u y) →
      C.Normal → S.Normal → S.map e ≤ G → conn S = S → conn D = D →
      R ≤ C → conn R = R → fi N R → fi ⊤ C → Set.Finite ((S ⊓ D : Subgroup J) : Set J) →
      (∀ x ∈ C, ∃ d ∈ D, ∃ s ∈ S, x = d*s) →
      (∀ x ∈ C, (∀ i, χ i x = 1) → x ∈ D) →
      (∀ i, ∀ x ∈ C, ∀ y ∈ C, χ i (x*y) = χ i x * χ i y) →
      (∀ i, ∃ n : ℕ, 0 < n ∧ ∀ w ∈ P, σ w ∈ C → χ i (σ w)^n = 1) →
      (∀ i (n : ℕ), 0 < n → (∀ w ∈ P, σ w ∈ C → χ i (σ w)^n = 1) →
        ∀ x ∈ N, x ∈ C → χ i x ^ n = 1) →
      Set.Finite ((cen G ⊓ ab.ker : Subgroup B) : Set B) →
      (Set.Finite (Set.range (fun w => ab (e (σ w)))) →
        Set.Finite (Set.range fun x => ab (e x))) →
      R = D ∧ (∀ x y : Q, Commute x y) ∧ (∀ x : J, ∀ s ∈ S, Commute x s) ∧
      (Set.Finite (Z : Set B) → C = D) ∧
      (conn Z ≤ cen G → Set.Finite (Set.range (fun w => ab (e (σ w)))) → C = D) ∧
      (∀ (Y : Type) [Group Y] (p : B →* Y), p.ker ≤ cen G →
        Set.Finite {y : Y | y ∈ G.map p ∧ ∀ w, Commute y (p (e (σ w)))} →
        conn Z ≤ cen G) ∧
      (C = D → R = C ∧ Set.Finite (Set.univ : Set Q) ∧
        ∀ (Y : Type) [Group Y] (p : Δ →* Y), Function.Surjective p →
          (∀ x ∈ N, p (δ x) = 1) →
          (∀ x, ∃ w, x * (σ w)⁻¹ ∈ C) →
          ∃ u : Q →* Y, Function.Surjective u ∧ (∀ x, u (q x) = p (δ x)) ∧
          ∀ (z : W) [TopologicalSpace W] [TopologicalSpace Q] [DiscreteTopology Q],
            Continuous (q.comp σ) → Dense {x : W | ∃ n : ℤ, x * (z^n)⁻¹ ∈ P} →
            (∀ x : Q, ∃ n : ℤ, x = q (σ z) ^ n) ∧
            ∀ x : Y, ∃ n : ℤ, x = p (δ (σ z)) ^ n) ∧
      (C = D →
        ∀ (W₁ : Subgroup W) (A : Subgroup J) (j : ↥W₁ →* ↥A)
          (V : Type) (fr : V → ↥W₁) (p : ℕ)
          [TopologicalSpace ↥W₁] [TopologicalSpace k] (m : ℕ)
          (r : ↥A →* Matrix (Fin m) (Fin m) k),
          let Mat := fun n => Matrix (Fin n) (Fin n) k
          let inv := fun {L : Type} {n : ℕ} (b : L → Mat n)
              (U : Submodule k (Fin n → k)) =>
            ∀ g, ∀ x ∈ U, (b g).mulVec x ∈ U
          let irr := fun {n : ℕ} (b : ↥W₁ → Mat n) =>
            ∀ U, inv b U → U = ⊥ ∨ U = ⊤
          let fd := fun {n : ℕ} (b : ↥W₁ → Mat n) =>
            ∃ d : ℕ, 0 < d ∧ ∀ g, (b g).det ^ d = 1
          let pure := fun x : k => IsAlgebraic ℚ x ∧ (∀ i : k →+* ℂ, ‖i x‖ = 1) ∧
            ∃ n : ℕ, IsIntegral ℤ ((p:k)^n * x) ∧ IsIntegral ℤ ((p:k)^n * x⁻¹)
          fi ⊤ A → (∀ g, (j g).val = σ g.val) →
          (∀ U, inv (fun g => r (j g)) U → inv r U) →
          (∀ U : Submodule k (Fin m → k), inv r U →
            ∃ P : Mat m, (∀ x, P.mulVec x ∈ U) ∧ (∀ x ∈ U, P.mulVec x = x) ∧
              ∀ g : ↥A, g.val ∈ C → Commute P (r g)) →
          (∀ n (b : ↥W₁ →* Mat n), (∀ i l, Continuous fun g => b g i l) →
            irr b → fd b → ∀ v x, (b (fr v)).charpoly.eval x = 0 → pure x) →
          (∀ U, inv (fun g => r (j g)) U →
            ∃ L, inv (fun g => r (j g)) L ∧ IsCompl U L) ∧
          ∀ n (t : ↥A →* Mat n) (i : Matrix (Fin m) (Fin n) k),
            Function.Injective i.mulVec → (∀ g, i * t g = r g * i) →
            (∀ a b, Continuous fun g => t (j g) a b) →
            irr (fun g => t (j g)) → fd (fun g => t (j g)) ∧
            ∀ v x, (t (j (fr v))).charpoly.eval x = 0 → pure x)) := by
  classical
  intro W J B Q Δ H k X _ _ _ _ _ _ _ _ P σ e G q δ ab χ
    fi conn cen der C D S N R Z he hq hδ hp hN hcen _ hsn hsg hsc hdc
    hrc hrr hfr hfc hsd hdecomp hsep hmul htor hext hfin hab
  have hQQ := abelian P σ q hp hN hcen
  have hdn : D ≤ N := der_ker C q hQQ
  have hdr : D ≤ R := by
    have h := mono hdn
    change conn D ≤ R at h
    rwa [hdc] at h
  have hrd : R ≤ D := by
    apply characters χ hrc (show R ≤ N from inf_le_left) hrr hsep hmul
    intro i
    obtain ⟨n,hn,h⟩ := htor i
    exact ⟨n,hn,hext i n hn h⟩
  have heq := le_antisymm hrd hdr
  have hsr : Set.Finite ((S ⊓ R : Subgroup J) : Set J) := by rw [heq]; exact hsd
  have hcent : ∀ x : J, ∀ s ∈ S, Commute x s :=
    central (C := C) (S := S) inf_le_left hsc q hQQ (finite_cap hfr hsr)
  have hsz : S.map e ≤ Z := by
    rintro _ ⟨s,hs,rfl⟩
    refine ⟨hsg ⟨s,hs,rfl⟩, Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨w,rfl⟩
    exact ((hcent (σ w) s hs).map e).eq
  refine ⟨heq, hQQ, hcent, ?_, ?_, proj_center G (fun w => e (σ w)), ?_, ?_⟩
  · intro hz
    exact vanish e he hsc hdecomp hz (fun s hs => hsz ⟨s,hs,rfl⟩)
  · intro hz hf
    have hz' := maps_conn e hsz hsc
    have hefin : (Set.range ((ab.comp e).comp S.subtype)).Finite := by
      apply (hab hf).subset
      rintro _ ⟨s,rfl⟩
      exact ⟨s.val,rfl⟩
    apply vanish e he hsc hdecomp hfin
    intro s hs
    exact ⟨hz (hz' ⟨s,hs,rfl⟩), MonoidHom.mem_ker.mpr
      (conn_kernel _ hefin ⟨s,hs⟩ (hsc.ge hs))⟩
  · intro hc
    have hcn := hc.le.trans hdn
    refine ⟨heq.trans hc.symm, ?_, ?_⟩
    · apply (finite_image q hfc hcn).subset
      exact fun y _ => hq y
    intro Y _ p hpy hpk hsur
    obtain ⟨u,hu,heu⟩ := descend q (p.comp δ) hq (hpy.comp hδ) hpk
    refine ⟨u,hu,heu,?_⟩
    intro z _ _ _ hcont hdense
    have hsur' : Function.Surjective (q.comp σ) := by
      intro y
      obtain ⟨x,rfl⟩ := hq y
      obtain ⟨w,hw⟩ := hsur x
      have h := MonoidHom.mem_ker.mp (hcn hw)
      rw [map_mul,map_inv,mul_inv_eq_one] at h
      exact ⟨w,h.symm⟩
    have hpow := dense_pow P (q.comp σ) z hsur'
      (fun x hx => hN ⟨x,hx,rfl⟩) hcont hdense
    refine ⟨hpow, ?_⟩
    intro y
    obtain ⟨x,rfl⟩ := hu y
    obtain ⟨n,hn⟩ := hpow x
    refine ⟨n, ?_⟩
    rw [hn,map_zpow,MonoidHom.comp_apply,heu]
    rfl
  intro hc W₁ A j V fr p _ _ m r Mat inv irr fd pure hf _ hinv hproj hpure
  constructor
  · intro U hu
    have hU := hinv U hu
    obtain ⟨P',hm,hi,hcomm⟩ := hproj U hU
    obtain ⟨T,hT⟩ := preimage_fi A.subtype le_top hfc
    obtain ⟨L,hL,hcompl⟩ := average r (C.comap A.subtype)
      ⟨T,fun x => hT x (Subgroup.mem_top x)⟩ U hU P' hm hi hcomm
    exact ⟨L,fun g => hL (j g), hcompl⟩
  · intro n t i _ _ ht hi
    obtain ⟨d,hd,h⟩ := finite_determinant hfc (conn_le hf) hc t
    have hf' : fd (fun g => t (j g)) := ⟨d,hd,fun g => h (j g)⟩
    exact ⟨hf', hpure n (t.comp j) ht hi hf'⟩
