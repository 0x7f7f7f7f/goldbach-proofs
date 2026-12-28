import Conjectures.EdgePublic.HcDeepProPLayersAndBothBigCellOrders.Average
import Conjectures.EdgePublic.HcDeepProPLayersAndBothBigCellOrders.Cover
import Conjectures.EdgePublic.HcDeepProPLayersAndBothBigCellOrders.Layer
import Conjectures.EdgePublic.HcDeepProPLayersAndBothBigCellOrders.Pro
import Conjectures.EdgePublic.HcDeepProPLayersAndBothBigCellOrders.Top

theorem Conjectures.EdgePublic.HcDeepProPLayersAndBothBigCellOrders : (by
  classical
  exact (∀ (F G : Type) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
      [T2Space F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (v : AddValuation F (WithTop ℝ)) (n d p e : ℕ) [Fact p.Prime]
      (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ)
      (b : Fin n → ℚ) (mu : Fin n → (Fin d → ℝ) →ₗ[ℝ] ℝ)
      (N I : Subgroup G) [MulAction N (Fin d → ℝ)]
      (C : Set (Fin d → ℝ)) (ord : (Fin d → ℚ) → Fin n → Fin n)
      (Up Levi Down : (Fin n → Fin n) → Subgroup G),
    let X := Fin d → ℝ
    let Mat := Matrix (Fin n) (Fin n) F
    let r := fun g : G => (↑(ρ g):Mat)
    let w := fun (x : X) (M : Mat) => Finset.univ.inf
      (fun ij : Fin n × Fin n => v (M ij.1 ij.2)+
        (((b ij.1:ℝ)+mu ij.1 x-((b ij.2:ℝ)+mu ij.2 x):ℝ):WithTop ℝ))
    let small := fun (m : ℕ) (x : X) => {g : G | (m:WithTop ℝ)<w x (r g-1)}
    0 < e → (0:WithTop ℝ)<v (p:F) →
    (∀ a : F, a≠0 → ∃ z : ℤ, v a=((z:ℝ)/(e:ℝ):WithTop ℝ)) →
    (∀ t : ℝ, IsOpen {a : F | (t:WithTop ℝ)<v a} ∧
      IsCompact {a : F | (t:WithTop ℝ)≤v a}) →
    (∀ O : Set F, IsOpen O → 0 ∈ O → ∃ t : ℝ, {a | (t:WithTop ℝ)<v a} ⊆ O) →
    Topology.IsClosedEmbedding (fun g : G => (r g,r g⁻¹)) →
    IsCompact C → 0 ∈ C →
    (∀ x : X, ∃ a : N, ∃ y ∈ C, x=a • y) →
    (∀ a : N, ∀ x g, w (a • x) (r a.val*(r g-1)*r a.val⁻¹)=w x (r g-1)) →
    (∀ a ∈ I, ∀ x ∈ C, ∀ g, w x (r a*(r g-1)*r a⁻¹)=w x (r g-1)) →
    (∀ q i j, (ord q i<ord q j ↔ mu i (fun k => (q k:ℝ))< mu j (fun k => (q k:ℝ))) ∧
      (ord q i=ord q j ↔ mu i (fun k => (q k:ℝ))=mu j (fun k => (q k:ℝ)))) →
    (∀ o g, (g ∈ Up o ↔ (∀ i j, o i≤o j → r g i j=if i=j then 1 else 0)) ∧
      (g ∈ Levi o ↔ (∀ i j, o i≠o j → r g i j=0)) ∧
      (g ∈ Down o ↔ (∀ i j, o j≤o i → r g i j=if i=j then 1 else 0))) →
    (∀ o ∈ Set.range ord,
      IsOpen {g : G | ∃ u ∈ Up o, ∃ l ∈ Levi o, ∃ z ∈ Down o, g=u*l*z} ∧
      IsOpen {g : G | ∃ z ∈ Down o, ∃ l ∈ Levi o, ∃ u ∈ Up o, g=z*l*u}) →
    (∀ a : N, ∀ o ∈ Set.range ord, ∃ o' ∈ Set.range ord,
      (∀ g, g ∈ Up o ↔ a.val*g*a.val⁻¹ ∈ Up o') ∧
      (∀ g, g ∈ Levi o ↔ a.val*g*a.val⁻¹ ∈ Levi o') ∧
      (∀ g, g ∈ Down o ↔ a.val*g*a.val⁻¹ ∈ Down o')) →
    ∀ K : Subgroup G, IsOpen (K : Set G) →
    ∃ m : ℕ, 0 < m ∧ ∃ J : X → Subgroup G,
      (∀ x, (J x:Set G)=small m x ∧ IsOpen (J x:Set G) ∧ IsCompact (J x:Set G)) ∧
      (∀ x ∈ C, J x ≤ K) ∧
      (∀ x, ∀ (Q : Type) [Group Q] [Fintype Q] [TopologicalSpace Q]
        [DiscreteTopology Q] (f : J x →* Q), Continuous f → IsPGroup p f.range) ∧
      (∀ a : N, ∀ x g, g ∈ J x ↔ a.val*g*a.val⁻¹ ∈ J (a • x)) ∧
      (∀ a ∈ I, ∀ x ∈ C, ∀ g, g ∈ J x ↔ a*g*a⁻¹ ∈ J x) ∧
      (∀ x q g, g ∈ J x →
        (∃ u ∈ J x, ∃ l ∈ J x, ∃ z ∈ J x,
          u ∈ Up (ord q) ∧ l ∈ Levi (ord q) ∧ z ∈ Down (ord q) ∧ g=u*l*z) ∧
        (∃ z ∈ J x, ∃ l ∈ J x, ∃ u ∈ J x,
          z ∈ Down (ord q) ∧ l ∈ Levi (ord q) ∧ u ∈ Up (ord q) ∧ g=z*l*u)) ∧
      (∀ x q, ∀ u ∈ Up (ord q), ∀ l ∈ Levi (ord q), ∀ z ∈ Down (ord q),
        u*l*z ∈ J x ↔ u ∈ J x ∧ l ∈ J x ∧ z ∈ J x) ∧
      (∀ x q, ∀ z ∈ Down (ord q), ∀ l ∈ Levi (ord q), ∀ u ∈ Up (ord q),
        z*l*u ∈ J x ↔ z ∈ J x ∧ l ∈ J x ∧ u ∈ J x) ∧
      (∀ x (A B : Mat), (m:WithTop ℝ)<w x A → (m:WithTop ℝ)<w x B →
        ((2*m:ℕ):WithTop ℝ)<w x (A*B)) ∧
      (∀ x (A : Matˣ), (m:WithTop ℝ)<w x ((A:Mat)-1) →
        (m:WithTop ℝ)<w x ((↑A⁻¹:Mat)-1) ∧
        ((2*m:ℕ):WithTop ℝ)<w x ((↑A⁻¹:Mat)-1+((A:Mat)-1))) ∧
      ∃ avg : X → MeasureTheory.Measure G,
        (∀ x, MeasureTheory.IsProbabilityMeasure (avg x) ∧
          avg x (J x:Set G)ᶜ=0 ∧
          (∀ a ∈ J x, (avg x).map (fun g => a*g)=avg x) ∧
          (avg x).map (fun g => g⁻¹)=avg x) ∧
        (∀ a : N, ∀ x, (avg x).map (fun g => a.val*g*a.val⁻¹)=avg (a • x)) ∧
        ∀ a ∈ I, ∀ x ∈ C, (avg x).map (fun g => a*g*a⁻¹)=avg x)) := by
  classical
  intro F G _ _ _ _ _ _ _ _ _ _ v n d p e _ ρ b mu N I _ C ord Up Levi Down X Mat r w small
    _ hp _ hv ho hr hc _ hcover hN hI _ htri hopen hmove K hK
  have ha := Deep.algebra F G v n d p e ρ b mu N I C ord Up Levi Down
  have ht := Deep.top F G v n d p e ρ b mu N I C ord Up Levi Down hv ho hr ha.2.2.1
  let O := ↥(Set.range ord)
  let U : O → Subgroup G := fun o => Up o.val
  let L : O → Subgroup G := fun o => Levi o.val
  let D : O → Subgroup G := fun o => Down o.val
  let cell (o : O) := {g : G | ∃ u ∈ U o, ∃ l ∈ L o, ∃ z ∈ D o, g=u*l*z} ∩
                       {g : G | ∃ z ∈ D o, ∃ l ∈ L o, ∃ u ∈ U o, g=z*l*u}
  have hc' (o : O) : IsOpen (cell o) :=
    (hopen _ o.property).1.inter (hopen _ o.property).2
  let V := (K : Set G) ∩ ⋂ o, cell o
  have hv' : IsOpen V := hK.inter (isOpen_iInter_of_finite hc')
  have h1 : 1 ∈ V := by
    refine ⟨K.one_mem,Set.mem_iInter.mpr fun o => ?_⟩
    exact ⟨⟨1,(U o).one_mem,1,(L o).one_mem,1,(D o).one_mem,by simp⟩,
      ⟨1,(D o).one_mem,1,(L o).one_mem,1,(U o).one_mem,by simp⟩⟩
  obtain ⟨m,hm,hvK⟩ := ht.1 C hc V hv' h1
  obtain ⟨J,hJ,hn,hi,hup,hdn,hmul,hinv⟩ :=
    Deep.layer F G v n d p e ρ b mu N I C ord Up Levi Down hN hI htri m hm
  have ht' := ht.2 m hm J hJ
  have hsub (x) (hx : x ∈ C) (g) (hg : g ∈ J x) : g ∈ V :=
    hvK x hx (by rwa [← hJ])
  have hmem (x) (hx : x ∈ C) (o : O) (g) (hg : g ∈ J x) : g ∈ cell o :=
    Set.mem_iInter.mp (hsub x hx g hg).2 o
  have hf (a : N) (o : O) : ∃ o' : O,
      (∀ g, g ∈ U o ↔ a.val*g*a.val⁻¹ ∈ U o') ∧
      (∀ g, g ∈ L o ↔ a.val*g*a.val⁻¹ ∈ L o') ∧
      (∀ g, g ∈ D o ↔ a.val*g*a.val⁻¹ ∈ D o') := by
    obtain ⟨w, hw, he⟩ := hmove a o.val o.property
    exact ⟨⟨w,hw⟩,he⟩
  have pr := Deep.pro F G v n d p e ρ b mu N I C ord Up Levi Down hp ⟨ha.1,ha.2.1⟩ ht.1 m hm J hJ
  refine ⟨m,hm,J,fun x => ⟨hJ x,ht' x⟩,fun x hx g hg => (hsub x hx g hg).1,pr,hn,hi,
    ?_,hup,hdn,hmul,hinv,Deep.average G X N I C J ht' hn hi⟩
  have fwd := Deep.decompose N C J U L D hcover hn hf
    (fun x hx o g hg => (hmem x hx o g hg).1) (fun x o => by
      obtain ⟨_,q,rfl⟩ := o
      exact hup x q)
  have rev := Deep.decompose N C J D L U hcover hn (fun a o => by
      obtain ⟨t,hu,hl,hd⟩ := hf a o
      exact ⟨t,hd,hl,hu⟩)
    (fun x hx o g hg => (hmem x hx o g hg).2) (fun x o => by
      obtain ⟨_,q,rfl⟩ := o
      exact hdn x q)
  intro x q g hg
  exact ⟨fwd x ⟨ord q,q,rfl⟩ g hg,rev x ⟨ord q,q,rfl⟩ g hg⟩
