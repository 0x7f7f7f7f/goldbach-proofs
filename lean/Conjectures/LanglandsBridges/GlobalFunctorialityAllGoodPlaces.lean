import Mathlib

theorem auxSmoothSimpleImage : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
      (s : V) (J : Subgroup G) (n : I → ℕ) (g : ∀ i, Fin (n i) → G)
      (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
      let U := Submodule.span ℂ (Set.range (fun a => ρ a s))
      s ≠ 0 → (∀ j ∈ J, ρ j s = s) →
      (∀ i, ∑ l, w i l • ρ (g i l) s = c i • s) →
      (∀ x ∈ U, IsLocallyConstant (fun a => ρ a x)) →
      (∀ x ∈ U, ∀ a, ρ a x ∈ U) →
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ G W) (q : U →ₗ[ℂ] W) (v : W),
        Function.Surjective q ∧
        (∀ a (x y : U), y.val = ρ a x.val → q y = π a (q x)) ∧
        (∃ x : U, x.val = s ∧ q x = v) ∧ v ≠ 0 ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        (∀ j ∈ J, π j v = v) ∧
        ∀ i, ∑ l, w i l • π (g i l) v = c i • v) := by
  intro G V I _ _ _ _ _ ρ s J n g w c U hs hsJ hc hlc hst
  classical
  let σ : Representation ℂ G U := ρ.subrepresentation U fun a x hx => hst x hx a
  have hsU : s ∈ U := Submodule.subset_span ⟨1, by simp⟩
  let s' : U := ⟨s, hsU⟩
  let Inv : Submodule ℂ U → Prop := fun N => ∀ a, N ≤ N.comap (σ a)
  have hgen : ∀ N : Submodule ℂ U, Inv N → s' ∈ N → N = ⊤ := by
    intro N hN hsN
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have key : ∀ y ∈ U, ∃ z : U, z.val = y ∧ z ∈ N := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        exact ⟨σ a s', rfl, hN a hsN⟩
      | zero => exact ⟨0, rfl, N.zero_mem⟩
      | add a b _ _ ha hb =>
        obtain ⟨z1, rfl, h1⟩ := ha
        obtain ⟨z2, rfl, h2⟩ := hb
        exact ⟨z1 + z2, rfl, N.add_mem h1 h2⟩
      | smul t a _ ha =>
        obtain ⟨z, rfl, h⟩ := ha
        exact ⟨t • z, rfl, N.smul_mem t h⟩
    obtain ⟨z, hz, hzN⟩ := key x hx
    rwa [show (⟨x, hx⟩ : U) = z from Subtype.ext hz.symm]
  let C : Set (Submodule ℂ U) := {N | Inv N ∧ s' ∉ N}
  obtain ⟨N, _, hNmax⟩ := zorn_le_nonempty₀ C (fun ch hch hchain y hy => by
    refine ⟨sSup ch, ⟨fun a => ?_, fun h => ?_⟩, fun z hz => le_sSup hz⟩
    · rw [← Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap]
      refine sSup_le fun z hz x hx => ?_
      exact (le_sSup hz : z ≤ sSup ch) ((hch hz).1 a hx)
    · obtain ⟨z, hz, hzs⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).1 h
      exact (hch hz).2 hzs) ⊥ ⟨fun a => bot_le, fun h => hs (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h))⟩
  obtain ⟨hNi, hNs⟩ := hNmax.prop
  let π := σ.quotient N hNi
  let q : U →ₗ[ℂ] U ⧸ N := N.mkQ
  have hq : ∀ a (x : U), π a (q x) = q (σ a x) := fun _ _ => rfl
  refine ⟨U ⧸ N, inferInstance, inferInstance, π, q, q s', N.mkQ_surjective, ?_, ⟨s', rfl, rfl⟩,
    fun h => hNs ((Submodule.Quotient.mk_eq_zero N).1 h), ?_, ?_, ?_, ?_⟩
  · intro a x y hy
    rw [hq, show y = σ a x from Subtype.ext hy]
  · intro x
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    have := (hlc y.val y.2).comp (fun z : V => if h : z ∈ U then q ⟨z, h⟩ else 0)
    convert this using 1
    funext a
    change q (σ a y) = if h : ρ a y.val ∈ U then q ⟨ρ a y.val, h⟩ else 0
    rw [dif_pos (hst y.val y.2 a)]; rfl
  · intro x hx
    let M : Submodule ℂ (U ⧸ N) := Submodule.span ℂ (Set.range fun a => π a x)
    have hMi : Inv (M.comap q) := by
      intro a y hy
      change q (σ a y) ∈ M
      rw [← hq]
      have : M ≤ M.comap (π a) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨b, rfl⟩
        exact Submodule.subset_span ⟨a * b, by simp only; rw [map_mul]; rfl⟩
      exact this hy
    have hle : N ≤ M.comap q := fun y hy => by
      change q y ∈ M
      rw [show q y = 0 from (Submodule.Quotient.mk_eq_zero N).2 hy]
      exact M.zero_mem
    have hsM : s' ∈ M.comap q := by
      by_contra hn
      have e := hNmax.eq_of_ge ⟨hMi, hn⟩ hle
      obtain ⟨y, rfl⟩ := N.mkQ_surjective x
      apply hx
      have hy : y ∈ M.comap q := Submodule.subset_span ⟨1, by simp; rfl⟩
      exact (Submodule.Quotient.mk_eq_zero N).2 (e ▸ hy : y ∈ N)
    have htop := hgen _ hMi hsM
    rw [eq_top_iff]
    intro z _
    obtain ⟨y, rfl⟩ := N.mkQ_surjective z
    exact (show y ∈ M.comap q from htop ▸ Submodule.mem_top)
  · intro j hj
    rw [hq]; congr 1; exact Subtype.ext (hsJ j hj)
  · intro i
    have e1 : (∑ l, w i l • π (g i l) (q s')) = q (∑ l, w i l • σ (g i l) s') := by
      rw [map_sum]; rfl
    rw [e1, ← map_smul]
    congr 1
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact hc i

theorem auxCompactRestrictionLift : (by
  classical
  exact
    ∀ (K V W : Type) [Group K] [TopologicalSpace K] [CompactSpace K]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ K V) (τ : Representation ℂ K W)
      (R : V →ₗ[ℂ] W) (L : Submodule ℂ V) (v : V),
      v ∈ L → (∀ k x, x ∈ L → ρ k x ∈ L) →
      IsLocallyConstant (fun k => ρ k v) →
      (∀ k x, R (ρ k x) = τ k (R x)) → (∀ k, τ k (R v) = R v) →
      ∃ u ∈ L, R u = R v ∧ (∀ k, ρ k u = u) ∧
        u ∈ Submodule.span ℂ (Set.range (fun k => ρ k v))) := by
  intro K V W _ _ _ _ _ _ _ ρ τ R L v hv hL hlc hR hτ
  classical
  have hfin := hlc.range_finite
  let O := hfin.toFinset
  have hO : ∀ x, x ∈ O ↔ ∃ k, ρ k v = x := fun x => hfin.mem_toFinset
  have hmul : ∀ (g h : K) (x : V), ρ (g * h) x = ρ g (ρ h x) := by
    intro g h x; rw [map_mul]; rfl
  have hne : O.Nonempty := ⟨v, (hO v).2 ⟨1, by simp⟩⟩
  have hc : (O.card : ℂ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  let u := (O.card : ℂ)⁻¹ • ∑ x ∈ O, x
  refine ⟨u, L.smul_mem _ (L.sum_mem fun x hx => ?_), ?_, fun k => ?_,
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x hx => Submodule.subset_span ((hO x).1 hx))⟩
  · obtain ⟨k, rfl⟩ := (hO x).1 hx; exact hL k v hv
  · have : ∀ x ∈ O, R x = R v := fun x hx => by
      obtain ⟨k, rfl⟩ := (hO x).1 hx; rw [hR, hτ]
    simp only [u, map_smul, map_sum]
    rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  · simp only [u, map_smul, map_sum]
    congr 1
    refine Finset.sum_nbij' (ρ k) (ρ k⁻¹) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => ?_)
      (fun x _ => ?_) (fun _ _ => rfl)
    · obtain ⟨g, rfl⟩ := (hO x).1 hx; exact (hO _).2 ⟨k * g, hmul _ _ _⟩
    · obtain ⟨g, rfl⟩ := (hO x).1 hx; exact (hO _).2 ⟨k⁻¹ * g, hmul _ _ _⟩
    · rw [← hmul]; simp
    · rw [← hmul]; simp


theorem Conjectures.LanglandsBridges.GlobalFunctorialityAllGoodPlaces : (by
  classical
  exact
    ∀ (G A U : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [AddCommGroup A] [Module ℂ A] (ρ : Representation ℂ G A)
      (K : Subgroup G) (J : U → Type) (n : ∀ v, J v → ℕ)
      (g : ∀ v i, Fin (n v i) → G) (w : ∀ v i, Fin (n v i) → ℂ)
      (S T : U → Type) (s : ∀ v, S v) (r : ∀ v, S v → T v)
      (ev : ∀ v, J v → T v → ℂ),
      let occurs := fun (W : Type) [AddCommGroup W] [Module ℂ W]
          (π : Representation ℂ G W) =>
        (∃ B : Submodule ℂ A, (∀ a, ∀ x ∈ B, ρ a x ∈ B) ∧
          ∃ q : B →ₗ[ℂ] W, Function.Surjective q ∧
            ∀ a (x y : B), y.val = ρ a x.val → q y = π a (q x)) ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        ∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
          ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ a ∈ L, π a x = x)
      let satisfiesTest := fun (W : Type) [AddCommGroup W] [Module ℂ W]
          (π : Representation ℂ G W) (x : W) (v : U) (i : J v) =>
        ∑ j, w v i j • π (g v i j) x = ev v i (r v (s v)) • x
      Iff (∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
          (π : Representation ℂ G W), occurs W π ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        ∃ x : W, x ≠ 0 ∧ (∀ a ∈ K, π a x = x) ∧ ∀ v i, satisfiesTest W π x v i)
      (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
          (τ : Representation ℂ G V), occurs V τ ∧
        ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧
          ∀ F : Finset (Σ v, J v), ∃ x ∈ E, x ≠ 0 ∧ (∀ a ∈ K, τ a x = x) ∧
            ∀ t ∈ F, satisfiesTest V τ x t.1 t.2)) := by
  classical
  intro G A U _ _ _ _ _ ρ K J n g w S T s r ev occurs test
  constructor
  · rintro ⟨V,i,j,τ,h,_,x,hx,hK,ht⟩
    exact ⟨V,i,j,τ,h,ℂ ∙ x,inferInstance,fun F => ⟨x,Submodule.mem_span_singleton_self x,hx,hK,fun t _ => ht _ _⟩⟩
  rintro ⟨V,i,j,τ,⟨⟨B,hB,p,hp,he⟩,hl,hd⟩,E,hE,hF⟩
  let H (t : Σ v, J v) : Module.End ℂ V :=
    (∑ l, w t.1 t.2 l • τ (g t.1 t.2 l)) - ev t.1 t.2 (r t.1 (s t.1)) • 1
  let D (F : Finset (Σ v, J v)) := E ⊓ ⨅ t ∈ F, LinearMap.ker (H t)
  have hD (F) (x : V) : x ∈ D F ↔ x ∈ E ∧ ∀ t ∈ F, test V τ x t.1 t.2 := by
    simp [D,H,test,Submodule.mem_iInf,sub_eq_zero,LinearMap.sum_apply]
  have hfd (F) : FiniteDimensional ℂ (D F) := Submodule.finiteDimensional_of_le (show D F ≤ E from inf_le_left)
  obtain ⟨_,hmem,hm⟩ := wellFounded_lt.has_min (Set.range (fun F => Module.finrank ℂ (D F))) (Set.range_nonempty _)
  obtain ⟨F,rfl⟩ := hmem
  obtain ⟨x,hx,hne,hK,ht⟩ := hF F
  have hall (t : Σ v, J v) : test V τ x t.1 t.2 := by
    have le : D (insert t F) ≤ D F := by
      intro y hy
      rw [hD] at hy ⊢
      exact ⟨hy.1, fun u hu => hy.2 u (Finset.mem_insert_of_mem hu)⟩
    have eq := Submodule.eq_of_le_of_finrank_le le (le_of_not_gt (hm _ ⟨insert t F,rfl⟩))
    exact ((hD _ x).mp (eq.symm ▸ (hD F x).mpr ⟨hx,ht⟩)).2 t (by simp)
  let C := Submodule.span ℂ (Set.range fun a => τ a x)
  have hc (y) (hy : y ∈ C) (a) : τ a y ∈ C := by
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨b,rfl⟩ := hz; exact Submodule.subset_span ⟨a*b,by dsimp;rw [map_mul];rfl⟩
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add]; exact C.add_mem h1 h2
    | smul _ _ _ h => rw [map_smul]; exact C.smul_mem _ h
  obtain ⟨W,iW,jW,π,q,v,hq,hqeq,_,hv,hlw,hs,hkv,htv⟩ :=
    auxSmoothSimpleImage G V (Σ v, J v) τ x K (fun t => n t.1 t.2)
      (fun t => g t.1 t.2) (fun t => w t.1 t.2) (fun t => ev t.1 t.2 (r t.1 (s t.1)))
      hne hK hall (fun y _ => hl y) hc
  refine ⟨W,iW,jW,π,⟨?_,hlw,?_⟩,hs,v,hv,hkv,fun a b => htv ⟨a,b⟩⟩
  · let N := C.comap p
    let M := N.map B.subtype
    have hM (a) (z) (hz : z ∈ M) : ρ a z ∈ M := by
      obtain ⟨y,hy,rfl⟩ := hz
      let t : B := ⟨ρ a y,hB a y y.property⟩
      refine ⟨t,?_,rfl⟩
      change p t ∈ C
      rw [he a y t rfl]
      exact hc _ hy _
    let f : M →ₗ[ℂ] B := M.inclusion (by rintro _ ⟨y,_,rfl⟩; exact y.property)
    let u := (p.comp f).codRestrict C (by
      rintro ⟨_,y,hy,rfl⟩
      exact hy)
    refine ⟨M,hM,q.comp u,?_,?_⟩
    · intro z
      obtain ⟨y,rfl⟩ := hq z
      obtain ⟨t,ht⟩ := hp y
      have ht' : t ∈ N := show p t ∈ C from ht.symm ▸ y.property
      let a : M := ⟨t,⟨t,ht',rfl⟩⟩
      exact ⟨a,congrArg q (show u a = y from Subtype.ext ht)⟩
    · intro a y z hz
      exact hqeq a (u y) (u z) (he a (f y) (f z) hz)
  · intro L ho hcomp
    obtain ⟨D,hfdD,hD'⟩ := hd L ho hcomp
    let P := D.comap C.subtype
    haveI : FiniteDimensional ℂ P := FiniteDimensional.of_injective
      ((C.subtype.comp P.subtype).codRestrict D (fun x => x.property))
      (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun d : D => d.val) h)))
    refine ⟨P.map q,inferInstance,?_⟩
    intro z
    constructor
    · rintro ⟨y,hy,rfl⟩ a ha
      exact (hqeq a y y (((hD' y).mp hy a ha).symm)).symm
    · intro hz
      obtain ⟨y,rfl⟩ := hq z
      letI : CompactSpace L := isCompact_iff_compactSpace.mp hcomp
      let σ : Representation ℂ G C := τ.subrepresentation C (fun a z h => hc z h a)
      have lc : IsLocallyConstant (fun a : L => σ a y) := by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro a
        filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp ((hl y).comp_continuous (continuous_subtype_val : Continuous (fun l : L => l.val))) a] with b hb
        exact Subtype.ext hb
      obtain ⟨t,_,ht,hfix,_⟩ := auxCompactRestrictionLift L C W
        (σ.comp L.subtype) (π.comp L.subtype) q ⊤ y trivial (by simp) lc
        (fun a z => hqeq a z (σ a z) rfl) (fun a => hz a a.property)
      exact ⟨t,(hD' t).mpr (fun a ha => congrArg Subtype.val (hfix ⟨a,ha⟩)),ht⟩
