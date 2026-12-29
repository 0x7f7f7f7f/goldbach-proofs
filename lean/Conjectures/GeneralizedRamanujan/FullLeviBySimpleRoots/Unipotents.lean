import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Curves

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {T : TorusChart r G} {a : Weight r} {P Q : Mat n K[X]}
variable {Y : Mat n K} {g : GroupMatrices n K[X]}

theorem aeval_scalar (x : K) (p : K[X]) : aeval x p = p.eval x := by
  rw [aeval_def]
  exact eval₂_at_apply (RingHom.id K) (r := x) (p := p)

theorem polynomial_ext [Infinite K] {p q : K[X]}
    (h : ∀ x : K, aeval x p = aeval x q) : p = q := by
  apply Polynomial.funext
  intro x
  rw [← aeval_scalar,← aeval_scalar,h]

theorem mat_ext [Infinite K] (h : ∀ x : K, polyVal x P = polyVal x Q) : P = Q := by
  apply Matrix.ext
  intro i j
  exact polynomial_ext (fun x => congrArg (fun M : Mat n K => M i j) (h x))

theorem plug_ext [Infinite K] {g h : GroupMatrices n K[X]}
    (e : ∀ x : K, plug x g = plug x h) : g = h :=
  Units.ext (mat_ext (fun x => congrArg Units.val (e x)))

theorem poly_point [Infinite K] (e : ∀ x : K, plug x g ∈ H) : Point H g := by
  intro p hp
  apply polynomial_ext
  intro x
  rw [map_zero,MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval]
  have he : (fun i => aeval x (vec g i)) = vec (plug x g) :=
    funext fun i => (vec_map (aeval x).toRingHom g i).symm
  rw [he]
  exact hp ⟨_,e x⟩

theorem map_plug {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (x : R) (g : GroupMatrices n K[X]) :
    Matrix.GeneralLinearGroup.map f.toRingHom (plug x g) = plug (f x) g :=
  Units.ext (map_polyVal f x g.val)

theorem plug_resize {R : Type} [CommRing R] [Algebra K R] (x : R)
    (g : GroupMatrices n K[X]) (u : K) :
    plug x (resize g u) = plug (algebraMap K R u * x) g :=
  Units.ext (eval_subVar g.val u x)

theorem eqv_of_action [Infinite K] (e : ∀ (t : SplitPoints r K) (x : K),
    T.t t * plug x g * (T.t t)⁻¹ = plug (ev a t * x) g) : equivariant T a g.val := by
  intro R _ _ u t
  have he : extGL K[X] (T.t t) * g * (extGL K[X] (T.t t))⁻¹ = resize g (ev a t) := by
    apply plug_ext
    intro x
    have hc : plug x (extGL K[X] (T.t t)) = T.t t :=
      (map_extGL (aeval x) (T.t t)).trans (extGL_self _)
    rw [map_mul,map_mul,map_inv,hc,plug_resize]
    exact e t x
  have h := congrArg (plug u) he
  rw [map_mul,map_mul,map_inv,plug_resize,show plug u (extGL K[X] (T.t t)) =
    extGL R (T.t t) from map_extGL (aeval u) (T.t t)] at h
  exact congrArg Units.val h

theorem first_coefficient {g : GroupMatrices n K[X]} (h : polyVal (0 : K) g.val = 1) :
    ∃ Y : Mat n K, polyVal (tau K 2) g.val = 1 + dilation (topCoeff K 0) Y := by
  have h1 : tau K 1 = 0 := by simpa using tau_pow K 1
  have hd : (down K (jetI K) 0).toRingHom.mapMatrix (polyVal (tau K 2) g.val) =
      polyVal (tau K 1) (1 : Mat n K[X]) := by
    rw [map_polyVal,down_tau,h1,polyVal_zero _ _ h,map_one]
  obtain ⟨Y,hy⟩ := layer_extract hd
  rw [map_one] at hy
  exact ⟨Y,hy⟩

theorem Curve.weight (h : Curve T H a Y g) : FL.weight T a Y := by
  have h1 : (plug (tau K 2) g).val =
      polyVal (tau K 2) (1 : Mat n K[X]) + dilation (topCoeff K 0) Y := by
    rw [plug_val,map_one,h.one,topCoeff,pow_one]
  intro t
  have e := leading_error (eqv_one T a) h1 t
  rw [plug_conj _ _ h.eqv,map_plug,stretch_tau,sub_self,show ((0+1 : ℕ) • a) = a from one_smul ℕ a] at e
  exact sub_eq_zero.mp (dilation_inj (i := 0) (e.symm.trans (dilation_eq_zero _).symm))

theorem Curve.tangent (h : Curve T H a Y g) : Y ∈ FL.tangent H :=
  (mem_tangent_iff _ _).mpr ⟨_,h.mem.map (aeval (tau K 2)),h.one⟩

theorem curve_ne [Infinite K] (h : Curve T H a Y g)
    (e : ∃ p : MvPolynomial (Fin n × Fin n) K,
      ∀ x : K, MvPolynomial.eval (fun b => (plug x g).val b.1 b.2) p = x) :
    Y ≠ 0 := by
  obtain ⟨p,hp⟩ := e
  let f := fun b : Fin n × Fin n => g.val b.1 b.2
  have he : MvPolynomial.aeval (R := K) f p = X := by
    apply polynomial_ext
    intro x
    rw [aeval_X,MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval]
    exact hp x
  have loop (t : Jet K 2) : MvPolynomial.aeval (R := K)
      (fun b : Fin n × Fin n => polyVal t g.val b.1 b.2) p = t := by
    have h := congrArg (aeval t) he
    rw [MvPolynomial.comp_aeval_apply,aeval_X] at h
    exact h
  rintro rfl
  have h1 := h.one
  rw [dilation_eq_zero,add_zero] at h1
  have hz := polyVal_zero _ (Jet K 2) h.zero
  have heq : tau K 2 = 0 := by
    have h2 := loop (tau K 2)
    have h3 := loop 0
    rw [h1] at h2
    rw [hz] at h3
    exact h2.symm.trans h3
  exact top_ne K 0 (by rw [topCoeff,pow_one,heq])

theorem from_rootMap [IsAlgClosed K] {u : K → MatGroup n K} (hu : RootMap T H a u) :
    ∃ (Y : Mat n K) (g : GroupMatrices n K[X]),
      Y ∈ tangent H ∧ Y ≠ 0 ∧ weight T a Y ∧ Curve T H a Y g ∧ ∀ x : K, plug x g = u x := by
  obtain ⟨_,h0,ha,hm,hp,hr,hw⟩ := hu
  choose P he using hp
  let p : Mat n K[X] := Matrix.of P
  have hP (x : K) : polyVal x p = (u x).val := by
    apply Matrix.ext
    intro i j
    exact (aeval_scalar x (P i j)).trans (he _ _ x).symm
  let q := subVar p (-1)
  have hi : p*q = 1 := by
    apply mat_ext
    intro x
    have h : u x * u (-x) = 1 := by rw [←ha,add_neg_cancel,h0]
    rw [map_mul,show q = _ from rfl,eval_subVar,map_neg,map_one,neg_one_mul,hP,hP,map_one]
    exact congrArg Units.val h
  let g : GroupMatrices n K[X] := Units.mkOfMulEqOne p q hi
  have hg (x : K) : plug x g = u x := Units.ext (hP x)
  have hzero : polyVal (0 : K) g.val = 1 := by rw [← plug_val,hg,h0];rfl
  obtain ⟨Y,hY⟩ := first_coefficient (g := g) hzero
  rw [topCoeff,pow_one] at hY
  have hg' : Curve T H a Y g := by
    refine ⟨poly_point (fun x => by rw [hg];exact hm x),eqv_of_action ?_,
      eqv_of_action ?_,hzero,hY⟩
    · intro t x; rw [hg,hg]; exact hw t x
    · intro t x
      rw [map_inv,map_inv,hg,hg,show u (ev a t * x) =
        T.t t * u x * (T.t t)⁻¹ from (hw t x).symm,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
  refine ⟨Y,g,hg'.tangent,curve_ne hg' ?_,hg'.weight,hg',hg⟩
  simpa only [hg] using hr

theorem positive_occurs [IsAlgClosed K] (h : Positive T H a) : occurs T H a := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨Y,_,hy,hn,hw,_⟩ := from_rootMap hu
  exact ⟨Y,hy,hn,hw⟩

end
end FL
end

section
namespace FL
noncomputable section
open ST
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {s : Set (Weight r)} {U V : Mat n K}

def supported (T : TorusChart r G) (s : Set (Weight r)) : Submodule K (Mat n K) :=
  Submodule.span K {X | ∃ a ∈ s, weight T a X}

def additive (s : Set (Weight r)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a+b ∈ s

def ray (a : Weight r) : Set (Weight r) := {b | ∃ i : ℕ, 0 < i ∧ b = i • a}

theorem ray_add (a : Weight r) : additive (ray a) := by
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  exact ⟨i+j,by omega,(add_smul _ _ _).symm⟩

theorem self_ray (a : Weight r) : a ∈ ray a := ⟨1,by omega,(one_smul ℕ a).symm⟩

theorem ray_zero (ha : a ≠ 0) : 0 ∉ ray a := by
  rintro ⟨i,hi,he⟩
  have q : (0:ℕ) • a = i • a := by rw [zero_smul,he.symm]
  exact hi.ne (IsAddTorsionFree.nsmul_left_injective ha q)

theorem additive.nsmul (hs : additive s) (ha : a ∈ s) (i : ℕ) (hi : 0 < i) : i • a ∈ s := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hz : i = 0
    · subst i; simpa using ha
    rw [succ_nsmul]
    exact hs _ (ih (by omega)) _ ha

theorem weight.supported (hw : weight T a U) (ha : a ∈ s) : U ∈ FL.supported T s :=
  Submodule.subset_span ⟨a,ha,hw⟩

theorem supported_mono (T : TorusChart r G) {s t : Set (Weight r)} (h : s ⊆ t) :
    supported T s ≤ supported T t := by
  apply Submodule.span_mono
  rintro X ⟨a,ha,hw⟩
  exact ⟨a,h ha,hw⟩

theorem support_product {p q : Set (Weight r)}
    (h : ∀ a ∈ s, ∀ b ∈ p, a+b ∈ q) (hu : U ∈ supported T s)
    (hv : V ∈ supported T p) : U*V ∈ supported T q := by
  induction hu using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨a,ha,hx⟩ := hx
    induction hv using Submodule.span_induction with
    | mem Y hy =>
      obtain ⟨b,hb,hy⟩ := hy
      exact (weight_mul hx hy).supported (h _ ha _ hb)
    | zero => simp
    | add Y Z _ _ hY hZ =>
      rw [mul_add]
      exact (supported T q).add_mem hY hZ
    | smul c Y _ hY =>
      rw [Matrix.mul_smul]
      exact (supported T q).smul_mem c hY
  | zero => simp
  | add X Y _ _ hX hY =>
    rw [add_mul]
    exact (supported T q).add_mem hX hY
  | smul c X _ hX =>
    rw [Matrix.smul_mul]
    exact (supported T q).smul_mem c hX

theorem additive.mul_mem (hs : additive s) (hu : U ∈ supported T s)
    (hv : V ∈ supported T s) : U*V ∈ supported T s := support_product hs hu hv

theorem support_conj (hu : U ∈ supported T s) (t : SplitPoints r K) :
    (T.t t).val * U * ((T.t t)⁻¹).val ∈ supported T s := by
  induction hu using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨a,ha,hw⟩ := hx
    rw [hw t]
    exact (supported T s).smul_mem _ (hw.supported ha)
  | zero => simp
  | add X Y _ _ hX hY =>
    rw [mul_add,add_mul]
    exact (supported T s).add_mem hX hY
  | smul c X _ hX =>
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact (supported T s).smul_mem c hX

theorem support_conj_sub {x : MatGroup n K} (h : x.val-1 ∈ supported T s)
    (t : SplitPoints r K) : (T.t t * x * (T.t t)⁻¹).val - 1 ∈ supported T s := by
  have he := support_conj h t
  rw [Units.val_mul,Units.val_mul]
  rwa [mul_sub,mul_one,sub_mul,show (T.t t).val * ((T.t t)⁻¹).val = 1 from
    (T.t t).val_inv] at he

theorem support_sub_mul (hs : additive s) (hu : U-1 ∈ supported T s)
    (hv : V-1 ∈ supported T s) : U*V-1 ∈ supported T s := by
  have h := (supported T s).add_mem (hs.mul_mem hu hv) ((supported T s).add_mem hu hv)
  rw [sub_mul,mul_sub,mul_one,one_mul] at h
  convert h using 1
  abel

def flow (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (s : Set (Weight r))
    (hs : additive s) : Subgroup (MatGroup n K) where
  carrier := {x | x ∈ H ∧ x.val - 1 ∈ supported T s ∧ (x⁻¹).val - 1 ∈ supported T s}
  one_mem' := by
    refine ⟨H.one_mem,?_,?_⟩ <;> simp
  inv_mem' := by
    rintro x ⟨hx,hx',hx''⟩
    exact ⟨H.inv_mem hx,hx'',by rwa [inv_inv]⟩
  mul_mem' := by
    rintro x y ⟨hx,hx',hx''⟩ ⟨hy,hy',hy''⟩
    exact ⟨H.mul_mem hx hy,support_sub_mul hs hx' hy',
      by rw [mul_inv_rev];exact support_sub_mul hs hy'' hx''⟩

def stream (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r) :
    Subgroup (MatGroup n K) := flow T H (ray a) (ray_add a)

theorem flow_le (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (s : Set (Weight r))
    (hs : additive s) : flow T H s hs ≤ H := fun _ h => h.1

theorem stream_le (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r) :
    stream T H a ≤ H := flow_le _ _ _ _

theorem flow_stable (h : stable T H) (hs : additive s) : stable T (flow T H s hs) := by
  intro t x hx
  refine ⟨h t x hx.1,support_conj_sub hx.2.1 t,?_⟩
  rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
  exact support_conj_sub hx.2.2 t

theorem stream_stable (h : stable T H) (a : Weight r) : stable T (stream T H a) :=
  flow_stable h _

end
end FL
end

section
namespace FL
noncomputable section
open ST
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {s : Set (Weight r)} {U V : Mat n K}

theorem entry_support (h : U ∈ supported T s) (i j : Fin n) :
    (fun t => ((T.t t).val * U * ((T.t t)⁻¹).val) i j) ∈
      Submodule.span K ((fun (a : Weight r) (t : SplitPoints r K) => ev a t) '' s) := by
  let L := Submodule.span K ((fun (a : Weight r) (t : SplitPoints r K) => ev a t) '' s)
  induction h using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨a,ha,hw⟩ := hx
    have he : (fun t => ((T.t t).val * X * ((T.t t)⁻¹).val) i j) =
        X i j • (fun t : SplitPoints r K => ev a t) := by
      funext t
      rw [hw t,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
    rw [he]
    exact L.smul_mem _ (Submodule.subset_span ⟨a,ha,rfl⟩)
  | zero =>
    simp only [mul_zero,zero_mul,Matrix.zero_apply]
    exact L.zero_mem
  | add X Y _ _ hX hY =>
    simp only [mul_add,add_mul,Matrix.add_apply]
    exact L.add_mem hX hY
  | smul c X _ hX =>
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply]
    exact L.smul_mem c hX

theorem unit_weight (T : TorusChart r G) : weight T 0 1 := by
  intro t
  rw [mul_one,show (T.t t).val * ((T.t t)⁻¹).val = 1 from (T.t t).val_inv]
  simp [ev,wtEval]

theorem chain_step (h : U ∈ supported T s) (P Q : Mat n K) (hn : P * (U * Q) ≠ 0) :
    ∃ a ∈ s, ∃ Y : Mat n K, weight T a Y ∧ P * (Y * Q) ≠ 0 := by
  by_contra! hbad
  apply hn
  clear hn
  induction h using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨a,ha,hw⟩ := hx
    exact hbad a ha X hw
  | zero => simp
  | add X Y _ _ hX hY => rw [add_mul,mul_add,hX,hY,add_zero]
  | smul c X _ hX => rw [Matrix.smul_mul,Matrix.mul_smul,hX,smul_zero]

variable [IsAlgClosed K]

theorem support_of_weight (h : U ∈ supported T s) (hw : weight T a U) (hu : U ≠ 0) :
    a ∈ s := by
  obtain ⟨i,j,hij⟩ : ∃ i j, U i j ≠ 0 := by
    by_contra! he
    exact hu (Matrix.ext he)
  by_contra hn
  have lin : LinearIndependent K (fun (b : Weight r) (t : SplitPoints r K) => ev b t) :=
    PI.CQ.char_independent
  apply lin.notMem_span_image hn
  let L := Submodule.span K ((fun (a : Weight r) (t : SplitPoints r K) => ev a t) '' s)
  have he := L.smul_mem (U i j)⁻¹ (entry_support h i j)
  convert he using 1
  funext t
  rw [Pi.smul_apply, hw t, Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_left_comm,inv_mul_cancel₀ hij,mul_one]

def spectrum (T : TorusChart r G) := {a : Weight r | ∃ X : Mat n K, X ≠ 0 ∧ weight T a X}

omit [IsAlgClosed K] in
theorem nonzero_chain (hs : additive s) (hz : 0 ∉ s) (hu : U ∈ supported T s)
    (m : ℕ) (hw : weight T a V) (hn : U^m * V ≠ 0) :
    ∃ d : Finset (Weight r), m ≤ d.card ∧
      (∀ b ∈ d, b ∈ spectrum T) ∧ (∀ b ∈ d, b-a ∈ s) := by
  classical
  induction m generalizing a V with
  | zero => exact ⟨∅,Nat.zero_le _,by simp,by simp⟩
  | succ m ih =>
    rw [pow_succ,mul_assoc] at hn
    obtain ⟨b,hb,X,hX,hne⟩ := chain_step hu _ _ hn
    have hY := weight_mul hX hw
    obtain ⟨d,hd,hf,hd'⟩ := ih hY hne
    have hn' : b+a ∉ d := by
      intro h
      apply hz
      simpa using hd' _ h
    refine ⟨insert (b+a) d,by rw [Finset.card_insert_of_notMem hn'];omega,?_,?_⟩
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl|hc
      · exact ⟨X*V,fun he => hne (by rw [he,mul_zero]),hY⟩
      · exact hf c hc
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl|hc
      · simpa using hb
      · rw [show c-a = c-(b+a)+b by abel]
        exact hs _ (hd' _ hc) _ hb

theorem support_nil (hs : additive s) (hz : 0 ∉ s) (hu : U ∈ supported T s) :
    IsNilpotent U := by
  classical
  let d := (finite_weights T).toFinset
  refine ⟨d.card+1,?_⟩
  by_contra he
  obtain ⟨e,he',hsub,_⟩ := nonzero_chain hs hz hu _ (unit_weight T)
    (show U^(d.card+1) * 1 ≠ 0 by rwa [mul_one])
  have hh : e ⊆ d := fun b hb => (Set.Finite.mem_toFinset _).mpr (hsub b hb)
  exact (Nat.not_succ_le_self _ (he'.trans (Finset.card_le_card hh)))

theorem support_inverse (hs : additive s) (hz : 0 ∉ s) {x : MatGroup n K}
    (hx : x.val - 1 ∈ supported T s) : (x⁻¹).val-1 ∈ supported T s := by
  let D := x.val - 1
  have h0 : D * (x⁻¹).val = 1 - (x⁻¹).val := by
    rw [show D = _ from rfl,sub_mul,one_mul,show x.val*(x⁻¹).val = 1 from x.val_inv]
  obtain ⟨m,hm⟩ := support_nil hs hz hx
  have aux (m : ℕ) (hm : D^m = 0) : D * (x⁻¹).val ∈ supported T s := by
    suffices h : D^m * (D * (x⁻¹).val) ∈ supported T s → D * (x⁻¹).val ∈ supported T s by
      exact h (by rw [hm,zero_mul];exact (supported T s).zero_mem)
    clear hm
    induction m with
    | zero => simp
    | succ m ih =>
      intro h
      apply ih
      have hp : D^(m+1) ∈ supported T s := by
        clear ih h
        induction m with
        | zero => rw [pow_one]; exact hx
        | succ j ih => rw [pow_succ]; exact hs.mul_mem ih hx
      have he : D^m * (D * (x⁻¹).val) =
          D^(m+1) - D^(m+1) * (D * (x⁻¹).val) := by
        rw [← mul_assoc,← pow_succ,h0,mul_sub,mul_one,sub_sub_cancel]
      rw [he]
      exact (supported T s).sub_mem hp h
  have h := aux m hm
  rw [h0] at h
  simpa using (supported T s).neg_mem h

theorem mem_flow_iff (hs : additive s) (hz : 0 ∉ s) (x : MatGroup n K) :
    x ∈ flow T H s hs ↔ x ∈ H ∧ x.val - 1 ∈ supported T s :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,support_inverse hs hz h.2⟩⟩

theorem flow_unipotent (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (s : Set (Weight r))
    (hs : additive s) (hz : 0 ∉ s) : AllUnipotent (flow T H s hs) :=
  fun _ hx => support_nil hs hz hx.2.1

end
end FL
end

section
namespace FL
noncomputable section
open ST
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {s : Set (Weight r)} {U : Mat n K}

def obs (b : Bool) (ℓ : Mat n K →ₗ[K] K) : Reg n K :=
  ∑ i, ∑ j, (MvPolynomial.X (b,i,j) - MvPolynomial.C ((1 : Mat n K) i j)) *
    MvPolynomial.C (ℓ (Matrix.single i j 1))

theorem lin_formula (ℓ : Mat n K →ₗ[K] K) (Y : Mat n K) :
    (∑ i, ∑ j, Y i j * ℓ (Matrix.single i j 1)) = ℓ Y := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single Y]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := ℓ.map_smul (Y i j) (Matrix.single i j 1)
  rw [Matrix.smul_single,smul_eq_mul,mul_one,smul_eq_mul] at h
  exact h.symm

theorem eval_obs (b : Bool) (ℓ : Mat n K →ₗ[K] K) (x : MatGroup n K) :
    MvPolynomial.eval (entriesInv x) (obs b ℓ) =
      ℓ ((if b then x.val else (x⁻¹).val) - 1) := by
  simp only [obs,map_sum,map_sub,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,entriesInv]
  cases b
  · exact (lin_formula ℓ ((x⁻¹).val-1)).trans (ℓ.map_sub _ _)
  · exact (lin_formula ℓ (x.val-1)).trans (ℓ.map_sub _ _)

theorem eval_tangent_obs (ℓ : Mat n K →ₗ[K] K) {g : GroupMatrices n (Jet K 2)}
    (h : g.val = 1 + dilation (tau K 2) U) :
    MvPolynomial.aeval (vec g) (obs true ℓ) =
      tau K 2 * algebraMap K (Jet K 2) (ℓ U) := by
  rw [← lin_formula ℓ U]
  simp only [obs,map_sum,map_sub,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_C,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : vec g (true,i,j) = algebraMap K (Jet K 2) ((1 : Mat n K) i j) +
      tau K 2 * algebraMap K (Jet K 2) (U i j) := by
    change g.val i j = _
    rw [h,Matrix.add_apply]
    have h1 := congrArg (fun M : Mat n (Jet K 2) => M i j)
      (map_one (algebraMap K (Jet K 2)).mapMatrix)
    change algebraMap K (Jet K 2) ((1 : Mat n K) i j) = _ at h1
    rw [h1]
    rfl
  rw [e,add_sub_cancel_left,mul_assoc]

theorem obs_closed (S : Submodule K (Mat n K)) (b : Bool)
    (h : ∀ x ∈ H, (if b then x.val else (x⁻¹).val) - 1 ∈ S)
    (x : MatGroup n K)
    (hx : ∀ p : Reg n K, (∀ y ∈ H, MvPolynomial.eval (entriesInv y) p = 0) →
      MvPolynomial.eval (entriesInv x) p = 0) :
    (if b then x.val else (x⁻¹).val) - 1 ∈ S := by
  by_contra he
  obtain ⟨ℓ,hℓ,hl⟩ := Submodule.exists_le_ker_of_notMem he
  apply hℓ
  rw [← eval_obs]
  exact hx _ fun y hy => (eval_obs b ℓ y).trans (LinearMap.mem_ker.mp (hl (h y hy)))

theorem tangent_supported (S : Submodule K (Mat n K)) (h : ∀ x ∈ H, x.val - 1 ∈ S) :
    tangent H ≤ S := by
  intro Y hY
  obtain ⟨g,hg,e⟩ := (mem_tangent_iff H Y).mp hY
  by_contra he
  obtain ⟨ℓ,hℓ,hl⟩ := Submodule.exists_le_ker_of_notMem he
  have hv (y : H) : MvPolynomial.eval (PI.coord y.val) (obs true ℓ) = 0 :=
    (eval_obs true ℓ _).trans (LinearMap.mem_ker.mp (hl (h _ y.property)))
  have eq := hg _ hv
  rw [eval_tangent_obs (U := Y) ℓ e] at eq
  apply hℓ
  apply top_cancel (i := 0)
  rw [topCoeff,pow_one,map_zero,mul_zero]
  exact eq

theorem flow_closed (T : TorusChart r G) (hc : ZClosed H) (hs : additive s) :
    ZClosed (flow T H s hs) := by
  intro x hx
  refine ⟨hc _ (fun p h => hx p fun g hg => h g hg.1),?_,?_⟩
  · exact obs_closed (H := flow T H s hs) _ true (fun _ hg => hg.2.1) x hx
  · exact obs_closed (H := flow T H s hs) _ false (fun _ hg => hg.2.2) x hx

theorem stream_closed (T : TorusChart r G) (hc : ZClosed H) (a : Weight r) :
    ZClosed (stream T H a) := flow_closed T hc _

theorem tangent_flow_le (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (hs : additive s) :
    tangent (flow T H s hs) ≤ supported T s :=
  tangent_supported _ fun _ hg => hg.2.1

theorem occurs_flow_mem [IsAlgClosed K] {hs : additive s} (h : occurs T (flow T H s hs) a) :
    a ∈ s := by
  obtain ⟨X,hx,hn,hw⟩ := h
  exact support_of_weight (tangent_flow_le T H hs hx) hw hn

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {s : Set (Weight r)} {Y : Mat n K}
    {P : Mat n K[X]} {g : GroupMatrices n K[X]}

theorem coeff_resize (z : K) (p : K[X]) (i : ℕ) :
    (aeval (C z * X) p).coeff i = z^i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,hp,hq,mul_add]
  | monomial d c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,aeval_X_pow,mul_pow]
    change (C c * (C z ^ d * X^d)).coeff i = _
    rw [← map_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst i; exact mul_comm _ _
    · rw [mul_zero]

def cmat (P : Mat n K[X]) (k : ℕ) : Mat n K :=
  Matrix.of fun i j => (P i j).coeff k

theorem cmat_weight (hp : equivariant T a P) (d : ℕ) :
    weight T (d • a) (cmat P d) := by
  intro t
  have h := hp (X : K[X]) t
  have he : polyVal (X : K[X]) P = P := by
    ext i j
    rw [polyVal_apply,aeval_X_left]
    rfl
  rw [he] at h
  apply Matrix.ext
  intro i j
  have e := congrArg (fun M : Mat n K[X] => (M i j).coeff d) h
  change (((extGL K[X] (T.t t)).val * P * ((extGL K[X] (T.t t))⁻¹).val) i j).coeff d =
    (aeval (C (ev a t) * X) (P i j)).coeff d at e
  rw [show (extGL K[X] (T.t t))⁻¹ = extGL K[X] (T.t t)⁻¹ from (map_inv _ _).symm,
      extVal, extVal, coeff_resize] at e
  simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
    ev_nsmul,cmat, Matrix.of_apply,finsetSum_coeff,algebraMap_eq,coeff_mul_C,coeff_C_mul] at e ⊢
  exact e

theorem cmat_sum (P : Mat n K[X]) :
    ∃ d : ℕ, ∀ z : K, polyVal z P = ∑ i ∈ Finset.range (d+1), z^i • cmat P i := by
  let d := Finset.univ.sup (fun b : Fin n × Fin n => (P b.1 b.2).natDegree)
  refine ⟨d,fun z => ?_⟩
  apply Matrix.ext
  intro i j
  have h : (P i j).natDegree ≤ d :=
    Finset.le_sup (f := fun b : Fin n × Fin n => (P b.1 b.2).natDegree) (Finset.mem_univ (i,j))
  rw [polyVal_apply, Matrix.sum_apply]
  calc
    _ = aeval z (∑ k ∈ Finset.range (d+1), C ((P i j).coeff k)*X^k) :=
      congrArg _ (as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le h))
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul,aeval_C,aeval_X_pow,Matrix.smul_apply,smul_eq_mul,mul_comm]
      rfl

theorem cmat_zero (P : Mat n K[X]) : cmat P 0 = polyVal (0 : K) P := by
  apply Matrix.ext
  intro i j
  rw [polyVal_apply,aeval_scalar,← coeff_zero_eq_eval_zero]
  rfl

theorem poly_in_support (hs : additive s) (ha : a ∈ s)
    (h : equivariant T a P) (he : polyVal (0 : K) P = 1) (z : K) :
    polyVal z P - 1 ∈ supported T s := by
  obtain ⟨d,hd⟩ := cmat_sum P
  rw [hd,Finset.sum_range_succ',pow_zero,one_smul,cmat_zero,he,add_sub_cancel_right]
  apply (supported T s).sum_mem
  intro i _
  exact (supported T s).smul_mem _ ((cmat_weight h _).supported (hs.nsmul ha _ (Nat.succ_pos _)))

theorem Curve.plug_flow (h : Curve T H a Y g) (hc : ZClosed H)
    (hs : additive s) (ha : a ∈ s) (z : K) : plug z g ∈ flow T H s hs := by
  have hq : polyVal (0 : K) (g⁻¹).val = 1 := by rw [← plug_val,map_inv,h.actual_zero,inv_one];rfl
  exact ⟨h.point hc z,poly_in_support hs ha h.eqv h.zero z,
    by rw [← map_inv];exact poly_in_support hs ha h.eqvinv hq z⟩

theorem Curve.plug_stream (h : Curve T H a Y g) (hc : ZClosed H)
    (z : K) : plug z g ∈ stream T H a := h.plug_flow hc (ray_add _) (self_ray _) z

theorem Curve.in_flow [Infinite K] (h : Curve T H a Y g) (hc : ZClosed H)
    (hs : additive s) (ha : a ∈ s) : Curve T (flow T H s hs) a Y g :=
  ⟨poly_point (h.plug_flow hc hs ha),h.eqv,h.eqvinv,h.zero,h.one⟩

theorem Curve.in_stream [Infinite K] (h : Curve T H a Y g) (hc : ZClosed H) :
    Curve T (stream T H a) a Y g := h.in_flow hc _ (self_ray a)

theorem tangent_flow [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (hs : additive s) (ha : a ∈ s) (hne : a ≠ 0)
    (hY : Y ∈ tangent H) (hw : weight T a Y) : Y ∈ tangent (flow T H s hs) := by
  obtain ⟨g,hg⟩ := curve T H hi hc ht hne hY hw
  exact (hg.in_flow hc hs ha).tangent

theorem tangent_stream [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (ht : stable T H) (hne : a ≠ 0)
    (hY : Y ∈ tangent H) (hw : weight T a Y) : Y ∈ tangent (stream T H a) :=
  tangent_flow hi hc ht (ray_add a) (self_ray a) hne hY hw

theorem root_in_flow [IsAlgClosed K] (hc : ZClosed H)
    {u : K → MatGroup n K} (h : RootMap T H a u)
    (hs : additive s) (ha : a ∈ s) (z : K) : u z ∈ flow T H s hs := by
  obtain ⟨Y,g,_,_,_,hg,he⟩ := from_rootMap h
  rw [← he]
  exact hg.plug_flow hc hs ha z

theorem root_in_stream [IsAlgClosed K] (hc : ZClosed H)
    {u : K → MatGroup n K} (h : RootMap T H a u) (z : K) : u z ∈ stream T H a :=
  root_in_flow hc h (ray_add a) (self_ray a) z

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open scoped Classical
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {s : Set (Weight r)} {Y : Mat n K}

def towards (T : TorusChart r G) (b : Weight r) (Y : Mat n K) (z : K) : Mat n K :=
  if h : z = 0 then 0 else
    let t := coEval b (Units.mk0 z h)
    (T.t t).val * Y * ((T.t t)⁻¹).val

theorem towards_zero (T : TorusChart r G) (b : Weight r) (Y : Mat n K) :
    towards T b Y 0 = 0 := by simp [towards]

theorem towards_one (T : TorusChart r G) (b : Weight r) (Y : Mat n K) :
    towards T b Y 1 = Y := by
  have h : coEval b (1 : Kˣ) = 1 := by funext i; simp [coEval]
  simp [towards,h]

theorem towards_weight (hw : weight T a Y) (h : 0 < pairing a b) (z : K) :
    towards T b Y z = z^(pairing a b).toNat • Y := by
  by_cases hz : z = 0
  · rw [hz,towards_zero,zero_pow (by omega),zero_smul]
  · rw [towards,dite_eq_right hz]
    dsimp only
    rw [hw _,ev,eval_pair,← Int.toNat_of_nonneg h.le,zpow_natCast,Units.val_pow_eq_pow_val]
    rfl

theorem towards_poly (hb : ∀ a ∈ s, 0 < pairing a b) (h : Y ∈ supported T s) :
    ∃ P : Mat n K[X], ∀ z : K, polyVal z P = towards T b Y z := by
  induction h using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨a,ha,hw⟩ := hx
    refine ⟨dilation (Polynomial.X ^ (pairing a b).toNat : Polynomial K) X, fun z => ?_⟩
    rw [polyVal_top,towards_weight hw (hb _ ha)]
    ext i j
    rfl
  | zero => exact ⟨0,fun z => by simp [towards]⟩
  | add U V _ _ hu hv =>
    obtain ⟨p,hp⟩ := hu
    obtain ⟨q,hq⟩ := hv
    refine ⟨p+q,fun z => ?_⟩
    rw [map_add,hp,hq]
    by_cases hz : z = 0 <;> simp [towards,hz,mul_add,add_mul]
  | smul c U _ hu =>
    obtain ⟨p,hp⟩ := hu
    refine ⟨C c • p,fun z => ?_⟩
    have he : polyVal z (C c • p) = c • polyVal z p := by
      apply Matrix.ext
      intro i j
      rw [polyVal_apply,Matrix.smul_apply,smul_eq_mul,map_mul,aeval_C,Matrix.smul_apply,
        polyVal_apply]
      rfl
    rw [he,hp]
    by_cases hz : z = 0 <;> simp [towards,hz]

def path (T : TorusChart r G) (b : Weight r) (x : MatGroup n K) (z : K) : MatGroup n K :=
  if h : z = 0 then 1 else
    let t := coEval b (Units.mk0 z h)
    T.t t * x * (T.t t)⁻¹

theorem path_val (T : TorusChart r G) (b : Weight r) (x : MatGroup n K) (z : K) :
    (path T b x z).val = 1 + towards T b (x.val-1) z := by
  by_cases hz : z = 0
  · subst z;rw [towards_zero,add_zero];simp [path]
  rw [path,dite_eq_right hz,towards,dite_eq_right hz]
  dsimp only
  let u := T.t (coEval b (Units.mk0 z hz))
  rw [mul_sub,mul_one,sub_mul,show u.val*(u⁻¹).val = 1 from u.val_inv]
  rw [add_sub_cancel]
  rfl

theorem path_inv (T : TorusChart r G) (b : Weight r) (x : MatGroup n K) (z : K) :
    (path T b x z)⁻¹ = path T b x⁻¹ z := by
  by_cases hz : z = 0
  · simp [path,hz]
  rw [path,dite_eq_right hz,path,dite_eq_right hz]
  dsimp only
  group

theorem path_zero (T : TorusChart r G) (b : Weight r) (x : MatGroup n K) :
    path T b x 0 = 1 := by simp [path]

theorem path_one (T : TorusChart r G) (b : Weight r) (x : MatGroup n K) :
    path T b x 1 = x := by
  apply Units.ext
  rw [path_val,towards_one,add_sub_cancel]

theorem path_mem {hs : additive s} (ht : stable T H) (b : Weight r)
    {x : MatGroup n K} (hx : x ∈ flow T H s hs) (z : K) :
    path T b x z ∈ flow T H s hs := by
  rw [path]
  split
  · exact (flow T H s hs).one_mem
  exact flow_stable ht hs _ x hx

theorem path_poly [Infinite K] {hs : additive s}
    (hb : ∀ a ∈ s, 0 < pairing a b)
    {x : MatGroup n K} (hx : x ∈ flow T H s hs) :
    ∃ g : GroupMatrices n K[X], ∀ z : K, plug z g = path T b x z := by
  obtain ⟨P,hP⟩ := towards_poly hb hx.2.1
  obtain ⟨Q,hQ⟩ := towards_poly hb hx.2.2
  have h1 (z : K) : polyVal z (1+P) = (path T b x z).val := by
    rw [map_add,map_one,hP,path_val]
  have h2 (z : K) : polyVal z (1+Q) = ((path T b x z)⁻¹).val := by
    rw [map_add,map_one,hQ,path_inv,path_val]
  have einv : (1+P)*(1+Q) = 1 := by
    apply mat_ext
    intro z
    rw [map_mul,h1,h2,map_one]
    exact (path T b x z).val_inv
  exact ⟨Units.mkOfMulEqOne _ _ einv,fun z => Units.ext (h1 z)⟩

theorem irr_paths [Infinite K]
    (hall : ∀ x ∈ H, ∃ g : GroupMatrices n K[X],
      plug (0 : K) g = 1 ∧ plug (1 : K) g = x ∧ ∀ z : K, plug z g ∈ H) : ZIrreducible H := by
  rintro p q ⟨x,hx,px⟩ ⟨y,hy,qy⟩
  obtain ⟨g,h0,h1,he⟩ := hall _ (H.mul_mem (H.inv_mem hx) hy)
  let v := extGL K[X] x * g
  have h (z : K) : plug z v = x * plug z g := by
    rw [show v = _ from rfl,map_mul,show plug z (extGL K[X] x) = x from
      (map_extGL (aeval z) x).trans (extGL_self _)]
  let L : Reg n K →ₐ[K] K[X] := MvPolynomial.aeval (vec v)
  have ev (z : K) (m : Reg n K) :
      aeval z (L m) = MvPolynomial.eval (entriesInv (plug z v)) m := by
    unfold L
    rw [MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval]
    have e : (fun i => aeval z (vec v i)) = vec (plug z v) :=
      funext fun i => (vec_map (aeval z).toRingHom v i).symm
    rw [e]
    rfl
  have hp : L p ≠ 0 := by
    intro hz
    apply px
    simpa only [hz,map_zero,h,h0,mul_one] using (ev 0 p).symm
  have hq : L q ≠ 0 := by
    intro hz
    apply qy
    simpa only [hz,map_zero,h,h1,mul_inv_cancel_left] using (ev 1 q).symm
  obtain ⟨z,hz⟩ : ∃ z : K, aeval z (L p * L q) ≠ 0 := by
    by_contra! h'
    exact mul_ne_zero hp hq (polynomial_ext fun z => by rw [h',map_zero])
  rw [map_mul,ev,ev] at hz
  exact ⟨_,by rw [h];exact H.mul_mem hx (he z),(mul_ne_zero_iff.mp hz).1,
    (mul_ne_zero_iff.mp hz).2⟩

theorem flow_irred [Infinite K] (ht : stable T H) (hs : additive s) (b : Weight r)
    (hb : ∀ a ∈ s, 0 < pairing a b) : ZIrreducible (flow T H s hs) := by
  apply irr_paths
  intro x hx
  obtain ⟨g,hg⟩ := path_poly hb hx
  exact ⟨g,(hg _).trans (path_zero _ _ _),(hg _).trans (path_one _ _ _),
    fun z => (hg z).symm ▸ path_mem ht b hx z⟩

theorem ray_direction (ha : a ≠ 0) : ∀ w ∈ ray a, 0 < pairing w a := by
  have pos : 0 < pairing a a := by
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,
      mul_self_pos.mpr hi⟩
  rintro _ ⟨i,hi,rfl⟩
  have he : pairing (i • a) a = (i:ℤ) * pairing a a := by
    simp only [pairing,Pi.smul_apply,nsmul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [he]
  exact mul_pos (by exact_mod_cast hi) pos

theorem stream_irred [Infinite K] (ht : stable T H) (ha : a ≠ 0) :
    ZIrreducible (stream T H a) := flow_irred ht _ a (ray_direction ha)

end
end FL
end
