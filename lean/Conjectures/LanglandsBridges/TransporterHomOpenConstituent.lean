import Mathlib

set_option maxHeartbeats 400000 in
private theorem trans75Bij : (by
  classical
  exact
    ∀ (k X Y R J Γ D : Type*) [Field k] [CharZero k] [CommRing R] [Algebra k R]
      [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
      [Fintype D] (n : J → ℕ) (l₀ : J) (c : ∀ l, Fin (n l) → Fin (n l) → R)
      (t u : Γ → Matrix (Fin (n l₀)) (Fin (n l₀)) k)
      (val : D → R →ₐ[k] k)
      (B : Submodule k (X →ₗ[k] Y)) (act : R →ₐ[k] Module.End k B)
      (K : ∀ l, Submodule k X → Set (Fin (n l) → X))
      (I : ∀ l, Submodule k Y → Set (Fin (n l) → Y)),
      let eqn := fun γ a b =>
        (∑ i, t γ i b • c l₀ a i) - ∑ i, u γ a i • c l₀ i b
      let mat := fun (z : D) (l : J) =>
        (Matrix.of (fun a b => val z (c l a b)) : Matrix (Fin (n l)) (Fin (n l)) k)
      let deg := fun (z : D) (f : B) => ∀ l a b,
        act (c l a b) f = mat z l a b • f
      let H := fun l (f : B) (x : Fin (n l) → X) (a : Fin (n l)) =>
        ∑ b, (act (c l a b) f).val (x b)
      Submodule.span k {r : R | ∃ l a b, r = c l a b} = ⊤ →
      (∀ z w, z ≠ w → ∃ r, val z r ≠ val w r) →
      (∀ z l, IsUnit (mat z l)) →
      (∀ r, (∀ z, val z r = 0) ↔
        r ∈ Ideal.span {x : R | ∃ γ a b, x = eqn γ a b}) →
      (∀ γ a b f, act (eqn γ a b) f = 0) →
      (∀ (f : B) l,
        K l (LinearMap.ker f.val) = {x | H l f x = 0} ∧
        I l (LinearMap.range f.val) = Set.range (H l f)) →
      (∀ f : B, (∀ l, K l (LinearMap.ker f.val) =
        {x | ∀ b, f.val (x b) = 0}) →
          LinearMap.ker f.val = ⊥ ∨ LinearMap.ker f.val = ⊤) →
      (∀ f : B, (∀ l, I l (LinearMap.range f.val) =
        {y | ∀ a, y a ∈ LinearMap.range f.val}) →
          LinearMap.range f.val = ⊥ ∨ LinearMap.range f.val = ⊤) →
      (∀ z f, deg z f → f ≠ 0 → Function.Bijective f.val)) := by
  classical
  intro k X Y R J Γ D _ _ _ _ _ _ _ _ _ n l₀ c t u val B act K I eqn mat deg H
    _ _ hunit _ _ hKI hK hI z f hdeg hf
  have hf' : f.val ≠ 0 := fun h => hf (Subtype.ext h)
  have evalH (l : J) (x : Fin (n l) → X) (a : Fin (n l)) :
      H l f x a = ∑ b, mat z l a b • f.val (x b) := by
    apply Finset.sum_congr rfl
    intro b _
    rw [hdeg l a b]
    rfl
  have inverse (l : J) (P Q : Matrix (Fin (n l)) (Fin (n l)) k) (h : P * Q = 1)
      (y : Fin (n l) → Y) (a : Fin (n l)) :
      (∑ b, P a b • (∑ i, Q b i • y i)) = y a := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, h]
    simp [Matrix.one_apply]
  constructor
  · apply LinearMap.ker_eq_bot.mp
    refine (hK f ?_).resolve_right (mt LinearMap.ker_eq_top.mp hf')
    intro l
    rw [(hKI f l).1]
    ext x
    constructor
    · intro hx b
      change H l f x = 0 at hx
      obtain ⟨P, hP⟩ := (hunit z l).exists_left_inv
      have hz := inverse l P (mat z l) hP (fun i => f.val (x i)) b
      simp only [← evalH, hx, Pi.zero_apply, smul_zero, Finset.sum_const_zero] at hz
      exact hz.symm
    · intro hx
      change ∀ b, f.val (x b) = 0 at hx
      change H l f x = 0
      funext a
      simp [evalH, hx]
  · apply LinearMap.range_eq_top.mp
    refine (hI f ?_).resolve_left (mt LinearMap.range_eq_bot.mp hf')
    intro l
    rw [(hKI f l).2]
    ext y
    constructor
    · rintro ⟨x, rfl⟩ a
      rw [evalH]
      exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
    · intro hy
      change ∀ a, y a ∈ LinearMap.range f.val at hy
      obtain ⟨Q, hQ⟩ := (hunit z l).exists_right_inv
      have hm (b : Fin (n l)) : ∃ x, f.val x = ∑ i, Q b i • y i :=
        LinearMap.mem_range.mp (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hy i))
      choose x hx using hm
      refine ⟨x, ?_⟩
      funext a
      simp only [evalH, hx]
      exact inverse l _ _ hQ y a

private theorem trans75Dec : (by
  classical
  exact
    ∀ (k X Y R J Γ D : Type*) [Field k] [CharZero k] [CommRing R] [Algebra k R]
      [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
      [Fintype D] (n : J → ℕ) (l₀ : J) (c : ∀ l, Fin (n l) → Fin (n l) → R)
      (t u : Γ → Matrix (Fin (n l₀)) (Fin (n l₀)) k)
      (val : D → R →ₐ[k] k)
      (B : Submodule k (X →ₗ[k] Y)) (act : R →ₐ[k] Module.End k B)
      (K : ∀ l, Submodule k X → Set (Fin (n l) → X))
      (I : ∀ l, Submodule k Y → Set (Fin (n l) → Y)),
      let eqn := fun γ a b =>
        (∑ i, t γ i b • c l₀ a i) - ∑ i, u γ a i • c l₀ i b
      let mat := fun (z : D) (l : J) =>
        (Matrix.of (fun a b => val z (c l a b)) : Matrix (Fin (n l)) (Fin (n l)) k)
      let deg := fun (z : D) (f : B) => ∀ l a b,
        act (c l a b) f = mat z l a b • f
      let H := fun l (f : B) (x : Fin (n l) → X) (a : Fin (n l)) =>
        ∑ b, (act (c l a b) f).val (x b)
      Submodule.span k {r : R | ∃ l a b, r = c l a b} = ⊤ →
      (∀ z w, z ≠ w → ∃ r, val z r ≠ val w r) →
      (∀ z l, IsUnit (mat z l)) →
      (∀ r, (∀ z, val z r = 0) ↔
        r ∈ Ideal.span {x : R | ∃ γ a b, x = eqn γ a b}) →
      (∀ γ a b f, act (eqn γ a b) f = 0) →
      (∀ (f : B) l,
        K l (LinearMap.ker f.val) = {x | H l f x = 0} ∧
        I l (LinearMap.range f.val) = Set.range (H l f)) →
      (∀ f : B, (∀ l, K l (LinearMap.ker f.val) =
        {x | ∀ b, f.val (x b) = 0}) →
          LinearMap.ker f.val = ⊥ ∨ LinearMap.ker f.val = ⊤) →
      (∀ f : B, (∀ l, I l (LinearMap.range f.val) =
        {y | ∀ a, y a ∈ LinearMap.range f.val}) →
          LinearMap.range f.val = ⊥ ∨ LinearMap.range f.val = ⊤) →
      ∀ F : Submodule k B,
        (∀ l a b f, f ∈ F → act (c l a b) f ∈ F) →
        (∀ f ∈ F, ∃! v : D → B, (∀ z, v z ∈ F ∧ deg z (v z)) ∧ ∑ z, v z = f)) := by
  classical
  intro k X Y R J Γ D _ _ _ _ _ _ _ _ _ n l₀ c t u val B act K I
  intro eqn mat deg H hspan hsep _ hvan heqn _ _ _ F hF f hf
  have hinter (z : D) : ∃ r : R, ∀ w, val w r = if w = z then 1 else 0 := by
    have aux (w : D) : ∃ a : R, val z a = 1 ∧ (w ≠ z → val w a = 0) := by
      by_cases hw : w = z
      · exact ⟨1, map_one _, fun h => (h hw).elim⟩
      obtain ⟨b, hb⟩ := hsep z w (Ne.symm hw)
      refine ⟨(val z b - val w b)⁻¹ • (b - algebraMap k R (val w b)), ?_, ?_⟩
      · rw [map_smul, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
          smul_eq_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hb)]
      · intro _
        rw [map_smul, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
          sub_self, smul_zero]
    choose a ha hb using aux
    refine ⟨∏ w, a w, fun w => ?_⟩
    rw [map_prod]
    by_cases hw : w = z
    · subst w
      simp [ha]
    · rw [if_neg hw]
      exact Finset.prod_eq_zero (Finset.mem_univ w) (hb w hw)
  choose p hp using hinter
  have hker : Ideal.span {x : R | ∃ γ a b, x = eqn γ a b} ≤
      RingHom.ker act.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨γ, a, b, rfl⟩
    change act (eqn γ a b) = 0
    exact LinearMap.ext (heqn γ a b)
  have hequal (r s : R) (h : ∀ z, val z r = val z s) : act r = act s := by
    have h0 := hker ((hvan (r - s)).mp (fun z => by rw [map_sub, h z, sub_self]))
    change act (r - s) = 0 at h0
    rwa [map_sub, sub_eq_zero] at h0
  have hfull (r : R) : act r f ∈ F ∧
      ∀ z (g : B), deg z g → act r g = val z r • g := by
    have hr : r ∈ Submodule.span k {x : R | ∃ l a b, x = c l a b} := by
      rw [hspan]; trivial
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨l, a, b, rfl⟩ := hr
      exact ⟨hF l a b f hf, fun _ _ hg => hg l a b⟩
    | zero => simp
    | add r s _ _ hu hv =>
      refine ⟨?_, fun z g hg => ?_⟩
      · rw [map_add, LinearMap.add_apply]
        exact F.add_mem hu.1 hv.1
      · rw [map_add, LinearMap.add_apply, hu.2 z g hg, hv.2 z g hg, map_add, add_smul]
    | smul a r _ hu =>
      refine ⟨?_, fun z g hg => ?_⟩
      · rw [map_smul, LinearMap.smul_apply]
        exact F.smul_mem a hu.1
      · rw [map_smul, LinearMap.smul_apply, hu.2 z g hg, map_smul, smul_assoc]
  refine ⟨fun z => act (p z) f, ⟨fun z => ⟨(hfull _).1, ?_⟩, ?_⟩, ?_⟩
  · intro l a b
    let r := c l a b
    have hx : act (r * p z) = act (val z r • p z) := by
      apply hequal
      intro w
      rw [map_mul, map_smul, hp]
      by_cases hw : w = z <;> simp [hw]
    change act r (act (p z) f) = val z r • act (p z) f
    rw [← Module.End.mul_apply, ← map_mul, hx, map_smul, LinearMap.smul_apply]
  · have hx : act (∑ z, p z) = act 1 := by
      apply hequal
      intro w
      simp [map_sum, hp]
    rw [map_sum, map_one] at hx
    simpa only [LinearMap.sum_apply, Module.End.one_apply] using
      LinearMap.congr_fun hx f
  · rintro v ⟨hv, he⟩
    funext z
    change v z = act (p z) f
    rw [← he, map_sum]
    simp_rw [fun w => (hfull (p z)).2 w (v w) (hv w).2, hp]
    simp [ite_smul]

private theorem trans75Graph {k A W : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup W] [Module k W] (e p : A)
    (res : A →ₐ[k] Module.End k W) (g : Module.End k W)
    (he : e * e = e) (hr : ∀ a : A, ∃ h : A, a * h * a = a) (hg : g ≠ 0)
    (hge : g * res e = g) (heg : res e * g = 0)
    (hp : LinearMap.range (res p) = LinearMap.range (res e + g)) :
    ∃ a, res ((1 - e) * a * e) = g := by
  obtain ⟨h,hh⟩ := hr (e*p)
  have eh : res e * res e = res e := by rw [← map_mul,he]
  have hproj : res e * (res e + g) = res e := by
    rw [mul_add,eh,heg,add_zero]
  have hfix : (res e + g) * res e = res e + g := by
    rw [add_mul,eh,hge]
  have hgraph (x : W) : (res e + g) (res e (res p x)) = res p x := by
    have hx : res p x ∈ LinearMap.range (res e + g) := by
      rw [← hp]
      exact LinearMap.mem_range_self _ _
    obtain ⟨y,hy⟩ := hx
    rw [← hy]
    change (res e + g) ((res e * (res e + g)) y) = _
    rw [hproj]
    exact DFunLike.congr_fun hfix y
  have heq : res e * res p * res h * (res e * res p) = res e * res p := by
    simpa only [map_mul] using congrArg res hh
  have hsur (x : W) : (res e * res p * res h) (res e x) = res e x := by
    have hx : (res e + g) x ∈ LinearMap.range (res p) := by
      rw [hp]
      exact LinearMap.mem_range_self _ _
    obtain ⟨y,hy⟩ := hx
    have hy' : (res e * res p) y = res e x := by
      rw [Module.End.mul_apply,hy]
      exact DFunLike.congr_fun hproj x
    rw [← hy']
    exact DFunLike.congr_fun heq y
  have hfull : res p * res h * res e = res e + g := by
    apply LinearMap.ext
    intro x
    change res p (res h (res e x)) = _
    rw [← hgraph (res h (res e x))]
    change (res e + g) ((res e * res p * res h) (res e x)) = _
    rw [hsur]
    exact DFunLike.congr_fun hfix x
  refine ⟨p*h,?_⟩
  rw [map_mul,map_mul,map_sub,map_one,map_mul,mul_assoc,hfull,sub_mul,one_mul,hproj, add_sub_cancel_left]

theorem Conjectures.LanglandsBridges.TransporterHomOpenConstituent : (by
  classical
  exact
    ∀ (k X Y R J Γ D : Type*) [Field k] [CharZero k] [CommRing R] [Algebra k R]
      [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
      [Fintype D] (n : J → ℕ) (l₀ : J) (c : ∀ l, Fin (n l) → Fin (n l) → R)
      (t u : Γ → Matrix (Fin (n l₀)) (Fin (n l₀)) k)
      (val : D → R →ₐ[k] k)
      (B : Submodule k (X →ₗ[k] Y)) (act : R →ₐ[k] Module.End k B)
      (K : ∀ l, Submodule k X → Set (Fin (n l) → X))
      (I : ∀ l, Submodule k Y → Set (Fin (n l) → Y)),
      let eqn := fun γ a b =>
        (∑ i, t γ i b • c l₀ a i) - ∑ i, u γ a i • c l₀ i b
      let mat := fun (z : D) (l : J) =>
        (Matrix.of (fun a b => val z (c l a b)) : Matrix (Fin (n l)) (Fin (n l)) k)
      let deg := fun (z : D) (f : B) => ∀ l a b,
        act (c l a b) f = mat z l a b • f
      let H := fun l (f : B) (x : Fin (n l) → X) (a : Fin (n l)) =>
        ∑ b, (act (c l a b) f).val (x b)
      Submodule.span k {r : R | ∃ l a b, r = c l a b} = ⊤ →
      (∀ z w, z ≠ w → ∃ r, val z r ≠ val w r) →
      (∀ z l, IsUnit (mat z l)) →
      (∀ r, (∀ z, val z r = 0) ↔
        r ∈ Ideal.span {x : R | ∃ γ a b, x = eqn γ a b}) →
      (∀ γ a b f, act (eqn γ a b) f = 0) →
      (∀ (f : B) l,
        K l (LinearMap.ker f.val) = {x | H l f x = 0} ∧
        I l (LinearMap.range f.val) = Set.range (H l f)) →
      (∀ f : B, (∀ l, K l (LinearMap.ker f.val) =
        {x | ∀ b, f.val (x b) = 0}) →
          LinearMap.ker f.val = ⊥ ∨ LinearMap.ker f.val = ⊤) →
      (∀ f : B, (∀ l, I l (LinearMap.range f.val) =
        {y | ∀ a, y a ∈ LinearMap.range f.val}) →
          LinearMap.range f.val = ⊥ ∨ LinearMap.range f.val = ⊤) →
      (∀ z f, deg z f → f ≠ 0 → Function.Bijective f.val) ∧
      ∀ F : Submodule k B,
        (∀ l a b f, f ∈ F → act (c l a b) f ∈ F) →
        (∀ f ∈ F, ∃! v : D → B, (∀ z, v z ∈ F ∧ deg z (v z)) ∧ ∑ z, v z = f) ∧
        (∀ (A W : Type*) [Ring A] [Algebra k A] [AddCommGroup W] [Module k W]
          (e p : A) (res : A →ₐ[k] Module.End k W)
          (corner : A →ₗ[k] B) (g : Module.End k W),
          e * e = e →
          (∀ a : A, ∃ h : A, a * h * a = a) →
          (∀ a, corner a ∈ F ∧ (corner a = 0 ↔ (1 - e) * a * e = 0)) →
          g ≠ 0 → g * res e = g → res e * g = 0 →
          LinearMap.range (res p) = LinearMap.range (res e + g) →
          (∃ a, res ((1 - e) * a * e) = g) ∧
          ∃ z f, f ∈ F ∧ deg z f ∧ f ≠ 0 ∧ Function.Bijective f.val) ∧
        (∀ (U : Submodule k X) (V : Submodule k Y)
          (G : Submodule k (Y →ₗ[k] X)),
          (∀ (f : B), f ∈ F → Function.Bijective f.val →
            ∃ g ∈ G, Function.LeftInverse g f.val ∧ Function.RightInverse g f.val) →
          (∀ (f : B), f ∈ F → ∀ x ∈ U, f.val x ∈ V) →
          (∀ g ∈ G, ∀ y ∈ V, g y ∈ U) →
          F ≠ ⊥ → (U = ⊤ ↔ V = ⊤))) := by
  classical
  intro k X Y R J Γ D _ _ _ _ _ _ _ _ _ n l₀ c t u val B act K I eqn mat deg H
    hspan hsep hunit hzero hann hcomp hker hrange
  have bij := trans75Bij k X Y R J Γ D n l₀ c t u val B act K I
    hspan hsep hunit hzero hann hcomp hker hrange
  refine ⟨bij,?_⟩
  intro F hF
  have dec := trans75Dec k X Y R J Γ D n l₀ c t u val B act K I
    hspan hsep hunit hzero hann hcomp hker hrange F hF
  have extract (hne : F ≠ ⊥) :
      ∃ z f, f ∈ F ∧ deg z f ∧ f ≠ 0 ∧ Function.Bijective f.val := by
    obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨v,⟨hv,hvs⟩,_⟩ := dec f hf
    have hvn : ∃ z, v z ≠ 0 := by
      by_contra! hz
      apply hn
      rw [← hvs]
      exact Finset.sum_eq_zero (fun z _ => hz z)
    obtain ⟨z,hz⟩ := hvn
    exact ⟨z,v z,(hv z).1,(hv z).2,hz,bij z (v z) (hv z).2 hz⟩
  refine ⟨dec,?_,?_⟩
  · intro A W _ _ _ _ e p res corner g he hr hcorner hg hge heg hp
    have graph := trans75Graph e p res g he hr hg hge heg hp
    refine ⟨graph,extract ?_⟩
    intro hbot
    obtain ⟨a,ha⟩ := graph
    have hc := (hcorner a).1
    rw [hbot,Submodule.mem_bot] at hc
    apply hg
    rw [← ha,(hcorner a).2.mp hc,map_zero]
  · intro U V G hinv hUV hVU hne
    obtain ⟨z,f,hf,_,_,hb⟩ := extract hne
    obtain ⟨g,hg,hl,hr⟩ := hinv f hf hb
    constructor
    · intro hu
      apply top_unique
      intro y _
      rw [← hr y]
      exact hUV f hf (g y) (by rw [hu]; trivial)
    · intro hv
      apply top_unique
      intro x _
      rw [← hl x]
      exact hVU g hg (f.val x) (by rw [hv]; trivial)

