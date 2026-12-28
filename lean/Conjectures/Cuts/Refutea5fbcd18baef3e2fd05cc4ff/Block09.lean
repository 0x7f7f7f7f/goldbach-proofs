import Conjectures.Cuts.Refutea5fbcd18baef3e2fd05cc4ff.Block08

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Obinna Okechukwu, Universality of double-critical graphs,
   https://github.com/obinnaokechukwu/math-results
   25bef282fb194241d77b24c1fa26aa758fcf7e1e,
   results/double-critical-conjecture, Apache-2.0.
   Changes include regrouping, library compatibility, proof adjustments
   and the bridge to the chromatic splitting statement. -/

-- DoubleCritical.ExactOptimalPalette
section
namespace DoubleCritical.PhaseData

open scoped BigOperators

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h k : ℕ}

structure ExactOptimalPalette (H : D.Conditions p s q h)
    (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k)) where
  phase : P
  palette : (B ⊕ (D.special phase)) ≃ Fin k
  ordinary : ∀ b : B,
    D.classVertices C (palette (Sum.inl b)) ⊆ D.bin phase b ∧
    H.witness phase b ⊆ D.classVertices C (palette (Sum.inl b))
  special : ∀ x : (D.special phase),C ⟨x.val,by simp⟩=palette (Sum.inr x)

variable (H : D.Conditions p s q h)

omit [Fintype P] in

theorem exact_optimal_palette
    (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k))
    (hs : s=9*p) (hk : k=p+s) : Nonempty (D.ExactOptimalPalette H C) := by
  classical
  obtain ⟨π,hm,hsp,hrep,_⟩ := D.optimal_phase_no_spare H C hs hk
  let f : B→Fin k := fun b=>Classical.choose (D.exact_optimal_bin_class H C π hm hsp hrep b)
  have hf (b : B) : D.classVertices C (f b)⊆D.bin π b ∧
      H.witness π b⊆D.classVertices C (f b) :=
    Classical.choose_spec (D.exact_optimal_bin_class H C π hm hsp hrep b)
  have hq : 0<q := by have hh:=H.largeParameters.2; omega
  have hnonempty (b : B) : (H.witness π b).Nonempty := by
    apply Finset.card_pos.mp
    rw [H.witnessCard]
    exact hq
  let g (x : (D.special π)) : Fin k := C ⟨x.val,by simp⟩
  have hg (x : (D.special π)) : x.val∈D.classVertices C (g x) :=
    (D.mem_classVertices_iff C (g x) x.val).mpr ⟨by simp,rfl⟩
  have hfinj : Function.Injective f := by
    intro b c he
    by_contra hbc
    obtain ⟨x,hx⟩ := hnonempty b
    have hxb : x∈D.bin π b := H.witnessSubset π b hx
    have hxc : x∈D.bin π c := (hf c).1 (he ▸ (hf b).2 hx)
    exact Finset.disjoint_left.mp (D.binsDisjoint π b c hbc) hxb hxc
  have hginj : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    by_contra hxy
    have ha : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Adj
      ⟨x.val,by simp⟩ ⟨y.val,by simp⟩ := D.special_clique π x.property y.property hxy
    exact C.valid ha he
  have hsep (b : B) (x : (D.special π)) : f b ≠ g x := by
    intro he
    have hx : x.val∈D.bin π b := (hf b).1 (he.symm ▸ hg x)
    exact Finset.disjoint_left.mp (D.specialBinDisjoint π b) x.property hx
  let e : (B ⊕ (D.special π)) → Fin k := Sum.elim f g
  have hinj : Function.Injective e := by
    intro x y he
    cases x with
    | inl b =>
      cases y with
      | inl c => exact congrArg Sum.inl (hfinj he)
      | inr z => exact False.elim (hsep b z he)
    | inr z =>
      cases y with
      | inl b => exact False.elim (hsep b z he.symm)
      | inr t => exact congrArg Sum.inr (hginj he)
  have hcard : Fintype.card (B ⊕ (D.special π))=Fintype.card (Fin k) := by
    rw [Fintype.card_sum,Fintype.card_coe,H.binCount,H.specialCard,Fintype.card_fin,hk]
    exact Nat.add_comm _ _
  let pal := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨hinj,hcard⟩)
  exact ⟨⟨π,pal,hf,fun x=>rfl⟩⟩

end DoubleCritical.PhaseData
end

-- DoubleCritical.Lemma51DeterministicFacts
section
namespace DoubleCritical.SpecialForms

open IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)


variable (ω : PhaseSamples A)
variable (H : (sampleGraph A hc hroom hd G hclique ω).Conditions (3^(d-1)) (9*3^(d-1)) q h)

theorem lemma51_intact_palette
    (C₀ : ((sampleGraph A hc hroom hd G hclique ω)).graph.Coloring (Fin ((3^(d-1))+9*(3^(d-1))))) :
    ∃ π : (Phases (Block E m) d),∃ pal : ((BinName (3^(d-1))) ⊕ (((sampleGraph A hc hroom hd G hclique ω)).special π)) ≃ Fin ((3^(d-1))+9*(3^(d-1))),
      (∀ b x,C₀ x=pal (Sum.inl b) → x∈((sampleGraph A hc hroom hd G hclique ω)).bin π b) ∧
      (∀ b x,x∈H.witness π b → C₀ x=pal (Sum.inl b)) ∧
      ∀ x : (((sampleGraph A hc hroom hd G hclique ω)).special π),C₀ x.val=pal (Sum.inr x) := by
  let C₁ : (deleteVertices ((sampleGraph A hc hroom hd G hclique ω)).graph ((∅ : Finset (Vertices (Block E m) d)) : Set (Vertices (Block E m) d))).Coloring (Fin ((3^(d-1))+9*(3^(d-1)))) :=
    SimpleGraph.Coloring.mk (fun x=>C₀ x.val) (by
      intro x y ha he
      change (sampleGraph A hc hroom hd G hclique ω).graph.Adj x.val y.val at ha
      exact C₀.valid ha he)
  obtain ⟨pal⟩ := ((sampleGraph A hc hroom hd G hclique ω)).exact_optimal_palette H C₁ rfl rfl
  refine ⟨pal.phase,pal.palette,?_,?_,?_⟩
  · intro b x hx
    exact (pal.ordinary b).1
      ((((sampleGraph A hc hroom hd G hclique ω)).mem_classVertices_iff C₁ _ x).mpr ⟨by simp,hx⟩)
  · intro b x hx
    obtain ⟨_,he⟩ := (((sampleGraph A hc hroom hd G hclique ω)).mem_classVertices_iff C₁ _ x).mp ((pal.ordinary b).2 hx)
    exact he
  · intro x
    exact pal.special x

variable (T : (sampleGraph A hc hroom hd G hclique ω).Types H)

structure Lemma51SampleFacts : Prop where
  binOverlap : ∀ (π ρ : Phases (Block E m) d) (b c : BinName (3^(d-1))),π≠ρ → ((((sampleGraph A hc hroom hd G hclique ω)).bin π b)∩(((sampleGraph A hc hroom hd G hclique ω)).bin ρ c)).card≤32
  witnessCount : ∀ (π : Phases (Block E m) d) (b : BinName (3^(d-1))),(H.witness π b).card=q
  witnessInBin : ∀ (π : Phases (Block E m) d) (b : BinName (3^(d-1))),H.witness π b⊆((sampleGraph A hc hroom hd G hclique ω)).bin π b
  witnessAdjacent : ∀ (π : Phases (Block E m) d) (b : BinName (3^(d-1))) (x y : Vertices (Block E m) d),x∈H.witness π b → y∈((sampleGraph A hc hroom hd G hclique ω)).special π → ((sampleGraph A hc hroom hd G hclique ω)).graph.Adj x y
  witnessBothTypes : ∀ (π : Phases (Block E m) d) (b : BinName (3^(d-1))) (i : Bool),
    2≤((H.witness π b).filter (fun x=>T.blockType (((sampleGraph A hc hroom hd G hclique ω)).block x)=i)).card
  chromatic : chi ((sampleGraph A hc hroom hd G hclique ω)).graph=(3^(d-1))+9*(3^(d-1))
  optimal : ∀ C₀ : ((sampleGraph A hc hroom hd G hclique ω)).graph.Coloring (Fin ((3^(d-1))+9*(3^(d-1)))),
    ∃ π : (Phases (Block E m) d),∃ pal : ((BinName (3^(d-1))) ⊕ (((sampleGraph A hc hroom hd G hclique ω)).special π)) ≃ Fin ((3^(d-1))+9*(3^(d-1))),
      (∀ b x,C₀ x=pal (Sum.inl b) → x∈((sampleGraph A hc hroom hd G hclique ω)).bin π b) ∧
      (∀ b x,x∈H.witness π b → C₀ x=pal (Sum.inl b)) ∧
      ∀ x : (((sampleGraph A hc hroom hd G hclique ω)).special π),C₀ x.val=pal (Sum.inr x)
  loss : ∀ X : Finset (Vertices (Block E m) d),X.card≤h →
    loss ((sampleGraph A hc hroom hd G hclique ω)).graph (X : Set (Vertices (Block E m) d))=((sampleGraph A hc hroom hd G hclique ω)).recognitionCount X
  exactMarkedLoss : ∀ (X : Finset (TernaryWord d)),X⊆M →
    DoubleCritical.loss ((sampleGraph A hc hroom hd G hclique ω)).graph ((X.map (tag b₀)) : Set (Vertices (Block E m) d))=faceLoss C X

theorem lemma51_sample_facts
    (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C) (hM : M.card≤h) :
    Lemma51SampleFacts hc hroom A hd G hclique ω H T := by
  let phaseNonempty : Nonempty (Phases (Block E m) d) := by
    obtain ⟨π,_⟩ := T.eachVertexSpecial (b₀,fun _=>0)
    exact ⟨π⟩
  refine ⟨H.crossBinIntersection,H.witnessCard,H.witnessSubset,H.witnessSpecial,
    T.witnessesBoth,((sampleGraph A hc hroom hd G hclique ω)).chi_exact H rfl,
    lemma51_intact_palette hc hroom A hd G hclique ω H,
    ((sampleGraph A hc hroom hd G hclique ω)).loss_exact H rfl,?_⟩
  intro X hX
  have hcard : (X.map (tag b₀)).card≤h := by
    rw [Finset.card_map]
    exact (Finset.card_le_card hX).trans hM
  rw [((sampleGraph A hc hroom hd G hclique ω)).loss_exact H rfl (X.map (tag b₀)) hcard]
  exact A.toPhaseData_recognitionCount G hclique
    (packedBijections A (permutedPalettes hc hroom ω.1) (chosenBijections A hc hroom hd ω))
    hhered X hX

end DoubleCritical.SpecialForms
end

-- DoubleCritical.Lemma51ActualSampleFacts
section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

theorem lemma51_actual_general_sample_facts
    (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d)
    (hq : q=qGeneral d) (hmin : 1≤h) (hM : M.card≤h)
    (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C) :
    ∃ ω : PhaseSamples A,
      ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions (3^(d-1)) (9*3^(d-1)) q h,
      ∃ T : (sampleGraph A hc hroom hd G hclique ω).Types H,
      ∃ _S : (sampleGraph A hc hroom hd G hclique ω).Separators H,
        H.witness=sampleWitnesses A hc hroom hd ω ∧ T.blockType=ω.2.2 ∧
        Lemma51SampleFacts hc hroom A hd G hclique ω H T := by
  obtain ⟨ω,H,T,S,hW,hT⟩ := sample_with_actual_general_conditions_exact_realization
    hc hroom A hd G hclique cert hD hm hq hmin hM
  exact ⟨ω,H,T,S,hW,hT,lemma51_sample_facts hc hroom A hd G hclique ω H T hhered hM⟩

theorem lemma51_actual_small96_sample_facts
    (hD : Fintype.card E=DoubleCritical.ExplicitConstants.D96)
    (hm : m=DoubleCritical.ExplicitConstants.M96) (hd96 : d=96)
    (hq : q=DoubleCritical.ExplicitConstants.q96) (hh : h=3) (hM : M.card≤h)
    (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C) :
    ∃ ω : PhaseSamples A,
      ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions (3^(d-1)) (9*3^(d-1)) q h,
      ∃ T : (sampleGraph A hc hroom hd G hclique ω).Types H,
      ∃ _S : (sampleGraph A hc hroom hd G hclique ω).Separators H,
        H.witness=sampleWitnesses A hc hroom hd ω ∧ T.blockType=ω.2.2 ∧
        Lemma51SampleFacts hc hroom A hd G hclique ω H T := by
  obtain ⟨ω,H,T,S,hW,hT⟩ := sample_with_actual_small96_conditions_exact_realization
    hc hroom A hd G hclique hD hm hd96 hq hh hM
  exact ⟨ω,H,T,S,hW,hT,lemma51_sample_facts hc hroom A hd G hclique ω H T hhered hM⟩

end DoubleCritical.SpecialForms
end

-- DoubleCritical.Lemma51MarkedTransport
section
namespace DoubleCritical.SpecialForms

open IncidencePlane
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α]
variable {E : Type v} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ} {b₀ : Block E m}
variable (K : Finset (Finset α)) (G₀ : SimpleGraph α)
variable (i : α ↪ TernaryWord d)
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (A : SpecialSetCertificate b₀ ((Finset.univ : Finset α).map i)
  (K.map (markFaceEmbedding i)) h) (hd : 1≤d)
variable (hclique : ∀ S∈K.map (markFaceEmbedding i),∀ x∈S,∀ y∈S,x≠y → (G₀.map i).Adj x y)
variable (ω : PhaseSamples A)

omit [DecidableEq α] in

theorem lemma51_sample_marked_image :
    (sampleGraph A hc hroom hd (G₀.map i) hclique ω).marks=(Finset.univ : Finset α).map (i.trans (tag b₀)) := by
  change ((Finset.univ : Finset α).map i).map (tag b₀) = _
  exact Finset.map_map i (tag b₀) _

omit [DecidableEq α] in

theorem lemma51_sample_marked_adjacency (x y : α) :
    (sampleGraph A hc hroom hd (G₀.map i) hclique ω).graph.Adj ((i.trans (tag b₀)) x) ((i.trans (tag b₀)) y) ↔ G₀.Adj x y := by
  have hx : (i.trans (tag b₀)) x∈(sampleGraph A hc hroom hd (G₀.map i) hclique ω).marks := by
    change (tag b₀) (i x)∈((Finset.univ : Finset α).map i).map (tag b₀)
    exact Finset.mem_map.mpr ⟨i x,Finset.mem_map.mpr ⟨x,Finset.mem_univ x,rfl⟩,rfl⟩
  have hy : (i.trans (tag b₀)) y∈(sampleGraph A hc hroom hd (G₀.map i) hclique ω).marks := by
    change (tag b₀) (i y)∈((Finset.univ : Finset α).map i).map (tag b₀)
    exact Finset.mem_map.mpr ⟨i y,Finset.mem_map.mpr ⟨y,Finset.mem_univ y,rfl⟩,rfl⟩
  rw [(sampleGraph A hc hroom hd (G₀.map i) hclique ω).adj_marked_iff hx hy]
  change (G₀.map i).Adj (i x) (i y) ↔ G₀.Adj x y
  exact mark_graph_adj i G₀ x y

theorem lemma51_sample_marked_recognition
    (hhered : ∀ X∈K,∀ Y,Y⊆X → Y∈K) (X : Finset α) :
    (sampleGraph A hc hroom hd (G₀.map i) hclique ω).recognitionCount (X.map (i.trans (tag b₀)))=faceLoss K X := by
  rw [← Finset.map_map i (tag b₀) X]
  have hX : X.map i⊆(Finset.univ : Finset α).map i :=
    Finset.map_subset_map.mpr (Finset.subset_univ X)
  have hK := mark_faces_hereditary i K hhered
  have hcount := A.toPhaseData_recognitionCount (G₀.map i) hclique
    (packedBijections A (permutedPalettes hc hroom ω.1)
      (chosenBijections A hc hroom hd ω)) hK (X.map i) hX
  have hface : faceLoss (K.map (markFaceEmbedding i)) (X.map i)=faceLoss K X :=
    mark_faces_loss i K X
  exact hcount.trans hface

theorem lemma51_sample_marked_loss
    (HH : (sampleGraph A hc hroom hd (G₀.map i) hclique ω).Conditions (3^(d-1)) (9*3^(d-1)) q h)
    (TT : (sampleGraph A hc hroom hd (G₀.map i) hclique ω).Types HH)
    (hhered : ∀ X∈K,∀ Y,Y⊆X → Y∈K)
    (hh : Fintype.card α≤h) (X : Finset α) :
    loss (sampleGraph A hc hroom hd (G₀.map i) hclique ω).graph ((X.map (i.trans (tag b₀))) : Set (Vertices (Block E m) d))=faceLoss K X := by
  let phaseNonempty : Nonempty (Phases (Block E m) d) := by
    obtain ⟨π,_⟩ := TT.eachVertexSpecial (b₀,fun _=>0)
    exact ⟨π⟩
  have hX : (X.map (i.trans (tag b₀))).card≤h := by
    rw [Finset.card_map]
    exact (Finset.card_le_univ X).trans hh
  rw [(sampleGraph A hc hroom hd (G₀.map i) hclique ω).loss_exact HH rfl _ hX]
  exact lemma51_sample_marked_recognition K G₀ i hc hroom A hd hclique ω hhered X

end DoubleCritical.SpecialForms
end

-- DoubleCritical.Lemma51FullRealization
section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants

universe u

theorem lemma51_marked_realization
    {α : Type u} [Fintype α] [DecidableEq α]
    (K : Finset (Finset α)) (G₀ : SimpleGraph α)
    (hempty : ∅∈K) (hsingle : ∀ x : α, ({x} : Finset α)∈K)
    (hhered : ∀ X∈K,∀ Y,Y⊆X → Y∈K)
    (hKclique : ∀ X∈K,∀ x∈X,∀ y∈X,x≠y → G₀.Adj x y) :
    ∃ d : ℕ,
      10*max 3 (Fintype.card α)+K.card+10≤d ∧
      GeneralNumericCertificate d (max 3 (Fintype.card α)) ∧
      (∀ e : ℕ,10*max 3 (Fintype.card α)+K.card+10≤e →
        GeneralNumericCertificate e (max 3 (Fintype.card α)) → d≤e) ∧
      let _fieldF : Fintype (Lemma51Field d) := lemma51FieldFintype d
      let _fieldDec : DecidableEq (Lemma51Field d) := Classical.decEq _
      ∃ i : α ↪ TernaryWord d,
      ∃ b₀ : Block (Lemma51Field d) (MGeneral d),
      ∃ A : SpecialSetCertificate b₀ ((Finset.univ : Finset α).map i)
        (K.map (markFaceEmbedding i)) (max 3 (Fintype.card α)),
      ∃ hc : Fintype.card (Lemma51Field d)=2*lemma51Half d,
      ∃ hroom : (6*d+3)*3*qGeneral d≤lemma51Half d,
      ∃ hd : 1≤d,
      ∃ hclique : ∀ X∈K.map (markFaceEmbedding i),∀ x∈X,∀ y∈X,x≠y → (G₀.map i).Adj x y,
      ∃ ω : PhaseSamples A,
      let D := sampleGraph A hc hroom hd (G₀.map i) hclique ω
      ∃ H : D.Conditions (3^(d-1)) (9*3^(d-1)) (qGeneral d) (max 3 (Fintype.card α)),
      ∃ T : D.Types H,
      ∃ _S : D.Separators H,
        H.witness=sampleWitnesses A hc hroom hd ω ∧ T.blockType=ω.2.2 ∧
        Lemma51SampleFacts hc hroom A hd (G₀.map i) hclique ω H T ∧
        D.marks=(Finset.univ : Finset α).map (i.trans (tag b₀)) ∧
        (∀ x y : α, D.graph.Adj ((i.trans (tag b₀)) x) ((i.trans (tag b₀)) y) ↔ G₀.Adj x y) ∧
        (∀ X : Finset α, D.recognitionCount (X.map (i.trans (tag b₀)))=faceLoss K X) ∧
        (∀ X : Finset α, loss D.graph ((X.map (i.trans (tag b₀))) :
          Set (Vertices (Block (Lemma51Field d) (MGeneral d)) d))=faceLoss K X) ∧
        Fintype.card (Lemma51Field d)=DGeneral d ∧
        Fintype.card (Block (Lemma51Field d) (MGeneral d))=mGeneral d ∧
        Fintype.card (Phases (Block (Lemma51Field d) (MGeneral d)) d)=PGeneral d ∧
        Fintype.card (Vertices (Block (Lemma51Field d) (MGeneral d)) d)=nGeneral d := by
  obtain ⟨d,hd,cert,hmin,i,b₀,⟨A⟩⟩ := lemma51_marked_special_geometry K hempty hsingle
  refine ⟨d,hd,cert,hmin,?_⟩
  let fieldF : Fintype (Lemma51Field d) := lemma51FieldFintype d
  let fieldDec : DecidableEq (Lemma51Field d) := Classical.decEq _
  have hd1 : 1≤d := by omega
  have hD : Fintype.card (Lemma51Field d)=DGeneral d := lemma51_field_card hd1
  have hc := hD.trans (lemma51_field_half hd1)
  have hroom : (6*d+3)*3*qGeneral d≤lemma51Half d := by
    simpa only [fGeneral] using lemma51_field_room hd1
  have hclique := mark_faces_clique i K G₀ hKclique
  have hh : Fintype.card α≤ max 3 (Fintype.card α) := le_max_right _ _
  have hM : ((Finset.univ : Finset α).map i).card≤ max 3 (Fintype.card α) := by
    rw [Finset.card_map,Finset.card_univ]
    exact hh
  have hpos : 1≤ max 3 (Fintype.card α) := by omega
  obtain ⟨ω,H,T,S,hW,hT,hfacts⟩ := lemma51_actual_general_sample_facts
    hc hroom A hd1 (G₀.map i) hclique cert hD rfl rfl hpos hM
    (mark_faces_hereditary i K hhered)
  have hblocks : Fintype.card (Block (Lemma51Field d) (MGeneral d))=mGeneral d := by
    rw [block_card,hD]
    unfold mGeneral
    ac_rfl
  have hphases : Fintype.card (Phases (Block (Lemma51Field d) (MGeneral d)) d)=PGeneral d :=
    actual_general_phase_count (d:=d) hD rfl
  have hvertices : Fintype.card (Vertices (Block (Lemma51Field d) (MGeneral d)) d)=nGeneral d := by
    change Fintype.card (Block (Lemma51Field d) (MGeneral d) × TernaryWord d)=nGeneral d
    rw [Fintype.card_prod,hblocks,ternary_word_card hd1]
    unfold nGeneral pGeneral
    ac_rfl
  exact ⟨i,b₀,A,hc,hroom,hd1,hclique,ω,H,T,S,hW,hT,hfacts,
    lemma51_sample_marked_image K G₀ i hc hroom A hd1 hclique ω,
    lemma51_sample_marked_adjacency K G₀ i hc hroom A hd1 hclique ω,
    lemma51_sample_marked_recognition K G₀ i hc hroom A hd1 hclique ω hhered,
    lemma51_sample_marked_loss K G₀ i hc hroom A hd1 hclique ω H T hhered hh,hD,hblocks,hphases,hvertices⟩

theorem lemma51_unmarked_realization96 :
    let _fieldF : Fintype (Lemma51Field 96) := lemma51FieldFintype 96
    let _fieldDec : DecidableEq (Lemma51Field 96) := Classical.decEq _
    ∃ b₀ : Block (Lemma51Field 96) (MGeneral 96),
    ∃ A : SpecialSetCertificate b₀ (∅ : Finset (TernaryWord 96))
      ({∅} : Finset (Finset (TernaryWord 96))) 3,
    ∃ hc : Fintype.card (Lemma51Field 96)=2*lemma51Half 96,
    ∃ hroom : (6*96+3)*3*qGeneral 96≤lemma51Half 96,
    ∃ hd : 1≤96,
    ∃ hclique : ∀ X∈({∅} : Finset (Finset (TernaryWord 96))),
      ∀ x∈X,∀ y∈X,x≠y → (⊥ : SimpleGraph (TernaryWord 96)).Adj x y,
    ∃ ω : PhaseSamples A,
    let D := sampleGraph A hc hroom hd (⊥ : SimpleGraph (TernaryWord 96)) hclique ω
    ∃ H : D.Conditions (3^(96-1)) (9*3^(96-1)) (qGeneral 96) 3,
    ∃ T : D.Types H,
    ∃ _S : D.Separators H,
      H.witness=sampleWitnesses A hc hroom hd ω ∧ T.blockType=ω.2.2 ∧
      Lemma51SampleFacts hc hroom A hd (⊥ : SimpleGraph (TernaryWord 96)) hclique ω H T ∧
      D.marks=∅ ∧ Fintype.card (Lemma51Field 96)=D96 ∧
      Fintype.card (Block (Lemma51Field 96) (MGeneral 96))=m96 ∧
      Fintype.card (Phases (Block (Lemma51Field 96) (MGeneral 96)) 96)=P96 ∧
      Fintype.card (Vertices (Block (Lemma51Field 96) (MGeneral 96)) 96)=n96 := by
  let fieldF : Fintype (Lemma51Field 96) := lemma51FieldFintype 96
  let fieldDec : DecidableEq (Lemma51Field 96) := Classical.decEq _
  obtain ⟨b₀,⟨A⟩⟩ := lemma51_unmarked_special_geometry96
  have hd : 1≤96 := by decide
  have hDg : Fintype.card (Lemma51Field 96)=DGeneral 96 := lemma51_field_card hd
  obtain ⟨_hp,_hs,_hf,hq,hM,hD,_hh,hm,hP,hn⟩ := lemma51_parameters96
  have hc := hDg.trans (lemma51_field_half hd)
  have hroom : (6*96+3)*3*qGeneral 96≤lemma51Half 96 := by
    simpa only [fGeneral] using lemma51_field_room hd
  have hclique : ∀ X∈({∅} : Finset (Finset (TernaryWord 96))),
      ∀ x∈X,∀ y∈X,x≠y → (⊥ : SimpleGraph (TernaryWord 96)).Adj x y := by
    intro X hX x hx
    have he : X=∅ := Finset.mem_singleton.mp hX
    exact (Finset.notMem_empty x (he ▸ hx)).elim
  have hhered : ∀ X∈({∅} : Finset (Finset (TernaryWord 96))),∀ Y,Y⊆X →
      Y∈({∅} : Finset (Finset (TernaryWord 96))) := by
    intro X hX Y hY
    have he : X=∅ := Finset.mem_singleton.mp hX
    exact Finset.mem_singleton.mpr (Finset.subset_empty.mp (he ▸ hY))
  obtain ⟨ω,H,T,S,hW,hT,hfacts⟩ := lemma51_actual_small96_sample_facts
    hc hroom A hd (⊥ : SimpleGraph (TernaryWord 96)) hclique
    (hDg.trans hD) hM rfl hq rfl (by simp) hhered
  have hblocks : Fintype.card (Block (Lemma51Field 96) (MGeneral 96))=mGeneral 96 := by
    rw [block_card,hDg]
    unfold mGeneral
    ac_rfl
  have hphases : Fintype.card (Phases (Block (Lemma51Field 96) (MGeneral 96)) 96)=PGeneral 96 :=
    actual_general_phase_count (d:=96) hDg rfl
  have vertexCount (d' : ℕ) (B : Type) [Fintype B] (hd' : 1≤d')
      (hb : Fintype.card B=mGeneral d') :
      Fintype.card (B × TernaryWord d')=nGeneral d' := by
    rw [Fintype.card_prod,hb,ternary_word_card hd']
    unfold nGeneral pGeneral
    ac_rfl
  have hvertices : Fintype.card (Vertices (Block (Lemma51Field 96) (MGeneral 96)) 96)=nGeneral 96 :=
    vertexCount 96 (Block (Lemma51Field 96) (MGeneral 96)) hd hblocks
  refine ⟨b₀,A,hc,hroom,hd,hclique,ω,H,T,S,hW,hT,hfacts,?_,hDg.trans hD,
    hblocks.trans hm,hphases.trans hP,hvertices.trans hn⟩
  change (∅ : Finset (TernaryWord 96)).map (tag b₀)=∅
  exact Finset.map_empty _

end DoubleCritical.SpecialForms
end

-- DoubleCritical.PhaseFixed96OuterInputs
section
namespace DoubleCritical.PhaseData

open DoubleCritical.ProductIsolation DoubleCritical.ExplicitConstants

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable [Fintype B] [DecidableEq B] [Nonempty P] [Nontrivial K]

theorem phase_fixed96_edge_inputs
    (D : PhaseData V P B K) (H : D.Conditions p96 s96 q96 3)
    (T : D.Types H) (S : D.Separators H)
    (hV : Fintype.card V=n96) (hP : Fintype.card P=P96)
    (hroot : Function.Surjective D.root) :
    let J := copyJoin (I:=Fin R96) D.graph
    let Q := LossOneEdges J
    ∃ (X : Q→Set (Fin R96×V)) (Nbit : Bool→Set (Fin R96×V))
      (Aline : Q→Type) (_ : ∀ t,Fintype (Aline t))
      (NX : ∀ t,Aline t→Set (Fin R96×V)),
      chi J=R96*t96 ∧ (∀ x,¬J.IsUniversal x) ∧
      IsExtension J Nbit ∧ (∀ t,IsExtension J (NX t)) ∧
      (∀ t,chi (deleteVertices (extensionGraph J (NX t))
        (joinVertexSet (X t) (∅ : Set (Aline t))))=chi (deleteVertices J (X t))) ∧
      Fintype.card Q≤(R96*n96)^2+8 ∧
      (∀ x y,J.Adj x y → loss J {x,y}=1 → ∃ t,X t={x,y}) := by
  classical
  dsimp only
  let J := copyJoin (I:=Fin R96) D.graph
  let Q := LossOneEdges J
  let X : Q→Set (Fin R96×V) := fun t => {t.val.1,t.val.2}
  let β := D.vertexType H T
  have hbit := D.bitProperty_of_phase_conditions H T S (show s96=9*p96 from rfl)
  let i₀ : Fin R96 := ⟨0,by decide⟩
  let j₀ : Fin R96 := ⟨1,by decide⟩
  have hij : j₀≠i₀ := by
    intro he
    have hn : (1:ℕ)=0 := congrArg Fin.val he
    omega
  have each (e : Q) :
      ∃ (A : Type) (_ : Fintype A) (N : A→Set (Fin R96×V)),
        IsExtension J N ∧
        chi (deleteVertices (extensionGraph J N)
          (joinVertexSet (X e) (∅ : Set A)))=chi (deleteVertices J (X e)) := by
    obtain ⟨i,x,y,hx,hy,ha,hl⟩ := outer_loss_one_edge_same_factor hbit.1 e
    let Y : Finset V := {x,y}
    have hYset : (Y : Set V)={x,y} := by
      ext v
      simp [Y]
    have hYcard : Y.card≤3 := by
      simp [Y,D.graph.ne_of_adj ha]
    have hdef : loss D.graph (Y : Set V) < chi (D.graph.induce (Y : Set V)) := by
      rw [hYset,hl,D.chi_induced_edge x y ha]
      decide
    obtain ⟨_,_,ρ,hReq,hL,hO⟩ := D.lemma52_contextual H T S
      (show s96=9*p96 from rfl) Y hYcard hdef
    have hL' : Fintype.card (D.Labels ρ Y)≤n96+3 := by
      simpa only [hV] using hL
    have hO' : Fintype.card (D.ObstructionIndices ρ Y)≤4*P96+12 := by
      rw [hP] at hO
      omega
    obtain ⟨A,enum,N,hN,hcost⟩ := appendixA_constructed_local_extension D.graph β hbit i
      (Y : Set V) (D.indexedObstruction ρ Y) (D.allowedSet ρ Y)
      hReq hL' hO' (by simp)
    have ht : X e=(fun v : V => (i,v)) '' (Y : Set V) := by
      change {e.val.1,e.val.2} = _
      rw [hx,hy,hYset]
      ext v
      simp
    rw [ht]
    exact ⟨A,enum,N,hN,hcost⟩
  choose Aline enum NX hNX hcost using each
  have hJ : chi J=R96*t96 := by
    change chi (copyJoin (I:=Fin R96) D.graph)=R96*t96
    have ht : p96+s96=t96 := by
      unfold s96 t96
      omega
    rw [chi_copyJoin,Fintype.card_fin,D.chi_exact H (show s96=9*p96 from rfl),ht]
  have hb : Fintype.card Q≤(R96*n96)^2 := by
    calc
      Fintype.card Q ≤ Fintype.card ((Fin R96×V)×(Fin R96×V)) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = (R96*n96)^2 := by simp only [Fintype.card_prod,Fintype.card_fin,hV,pow_two]
  refine ⟨X,commonBitNeighborhood D.graph i₀ β,Aline,enum,NX,hJ,
    copyJoin_no_universal D.graph (D.phase_no_universal H hroot (by decide)),
    commonBitExtension D.graph β hbit i₀ j₀ hij,hNX,hcost,?_,?_⟩
  · change Fintype.card Q≤(R96*n96)^2+8
    exact hb.trans (Nat.le_add_right _ _)
  · intro x y ha hl
    exact ⟨⟨(x,y),ha,hl⟩,rfl⟩

end DoubleCritical.PhaseData

namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ProductIsolation DoubleCritical.ExplicitConstants
open DoubleCritical.ExplicitGrowth

theorem explicit96_edge_outer_inputs :
    ∃ (V : Type) (_ : Fintype V) (J : SimpleGraph V)
      (Q : Type) (enumQ : Fintype Q) (X : Q→Set V) (Nbit : Bool→Set V)
      (Aline : Q→Type) (_ : ∀ t,Fintype (Aline t)) (NX : ∀ t,Aline t→Set V),
      chi J=R96*t96 ∧ (∀ x,¬J.IsUniversal x) ∧
      IsExtension J Nbit ∧ (∀ t,IsExtension J (NX t)) ∧
      (∀ t,chi (deleteVertices (extensionGraph J (NX t))
        (joinVertexSet (X t) (∅ : Set (Aline t))))=chi (deleteVertices J (X t))) ∧
      @Fintype.card Q enumQ≤(R96*n96)^2+8 ∧
      (∀ x y,J.Adj x y → loss J {x,y}=1 → ∃ t,X t={x,y}) := by
  let fieldF : Fintype (Lemma51Field 96) := lemma51FieldFintype 96
  let fieldDec : DecidableEq (Lemma51Field 96) := Classical.decEq _
  obtain ⟨b₀,A,hc,hroom,hd,hclique,ω,H,T,S,_,_,_,_,_,hm,hP,hV⟩ :=
    lemma51_unmarked_realization96
  let D := sampleGraph A hc hroom hd (⊥ : SimpleGraph (TernaryWord 96)) hclique ω
  let H96 : D.Conditions p96 s96 q96 3 := H
  let T96 : D.Types H96 := T
  let S96 : D.Separators H96 := S
  let phaseNonempty : Nonempty (Phases (Block (Lemma51Field 96) (MGeneral 96)) 96) := by
    obtain ⟨π,_⟩ := T96.eachVertexSpecial (b₀,fun _=>0)
    exact ⟨π⟩
  let blockNontrivial : Nontrivial (Block (Lemma51Field 96) (MGeneral 96)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [hm]
      decide)
  have hroot : Function.Surjective D.root := by
    intro b
    obtain ⟨π,hπ⟩ := T96.eachVertexSpecial (b,fun _=>0)
    exact ⟨π,(D.specialRoot π _ hπ).symm⟩
  obtain ⟨X,Nbit,Aline,enum,NX,hJ,hno,hbit,hNX,hcost,hbound,hlist⟩ :=
    D.phase_fixed96_edge_inputs H96 T96 S96 hV hP hroot
  exact ⟨Fin R96 × Vertices (Block (Lemma51Field 96) (MGeneral 96)) 96,
    inferInstance,copyJoin (I:=Fin R96) D.graph,
    LossOneEdges (copyJoin (I:=Fin R96) D.graph),inferInstance,
    X,Nbit,Aline,enum,NX,hJ,hno,hbit,hNX,hcost,hbound,hlist⟩

end DoubleCritical.SpecialForms
end

-- DoubleCritical.CubeCells
section
namespace DoubleCritical.Cube

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Cell (n : ℕ) := Fin n → Option Bool

def Matches {n : ℕ} (C : Cell n) (x : Word n) : Prop :=
  ∀ i b, C i = some b → x i = b

def Disjoint {n : ℕ} (C D : Cell n) : Prop :=
  ¬ ∃ x : Word n, Matches C x ∧ Matches D x

def fixedConflict {n : ℕ} (C D : Cell n) : Prop :=
  ∃ i b c, C i = some b ∧ D i = some c ∧ b ≠ c

theorem matches_exists {n : ℕ} (C : Cell n) : ∃ x, Matches C x := by
  refine ⟨fun i => (C i).getD false, ?_⟩
  intro i b h
  simp [h]

theorem common_word_of_no_conflict {n : ℕ} (C D : Cell n)
    (h : ¬ fixedConflict C D) :
    ∃ x : Word n, Matches C x ∧ Matches D x := by
  let x : Word n := fun i => (C i).getD ((D i).getD false)
  refine ⟨x, ?_, ?_⟩
  · intro i b hb
    simp [x, hb]
  · intro i c hc
    cases he : C i with
    | none => simp [x, he, hc]
    | some b =>
      have hbc : b = c := by
        by_contra hn
        exact h ⟨i, b, c, he, hc, hn⟩
      simp [x, he, hbc]

theorem disjoint_iff_conflict {n : ℕ} (C D : Cell n) :
    Disjoint C D ↔ fixedConflict C D := by
  constructor
  · intro h
    by_contra hc
    exact h (common_word_of_no_conflict C D hc)
  · rintro ⟨i, b, c, hb, hc, hne⟩ ⟨x, hx, hy⟩
    exact hne ((hx i b hb).symm.trans (hy i c hc))

def point {n : ℕ} (x : Word n) : Cell n := fun i => some (x i)

def line {n : ℕ} (i : Fin n) (x : Word n) : Cell n :=
  fun j => if j = i then none else some (x j)

theorem matches_point_iff {n : ℕ} (x y : Word n) :
    Matches (point x) y ↔ y = x := by
  constructor
  · intro h
    funext i
    exact h i (x i) rfl
  · rintro rfl i b hb
    exact Option.some.inj hb

theorem matches_line_iff {n : ℕ} (i : Fin n) (x y : Word n) :
    Matches (line i x) y ↔ ∀ j, j ≠ i → y j = x j := by
  constructor
  · intro h j hj
    exact h j (x j) (by simp [line, hj])
  · intro h j b hb
    by_cases he : j = i
    · simp [line, he] at hb
    · exact (h j he).trans (Option.some.inj (by simpa [line, he] using hb))

theorem line_matches_self {n : ℕ} (i : Fin n) (x : Word n) :
    Matches (line i x) x :=
  (matches_line_iff i x x).mpr (fun _ _ => rfl)

theorem line_eq_of_matches {n : ℕ} (i : Fin n) (x y : Word n)
    (h : Matches (line i x) y) : line i x = line i y := by
  funext j
  by_cases hj : j = i
  · simp [line, hj]
  · simp [line, hj, (matches_line_iff i x y).mp h j hj]

def lineWord {n : ℕ} (i : Fin n) (x : Word n) (b : Bool) : Word n :=
  fun j => if j = i then b else x j

theorem lineWord_matches {n : ℕ} (i : Fin n) (x : Word n) (b : Bool) :
    Matches (line i x) (lineWord i x b) :=
  (matches_line_iff i x _).mpr (fun j hj => by simp [lineWord, hj])

theorem matches_lineWord {n : ℕ} (i : Fin n) (x y : Word n)
    (h : Matches (line i x) y) : y = lineWord i x (y i) := by
  funext j
  by_cases hj : j = i
  · simp [lineWord, hj]
  · simpa [lineWord, hj] using (matches_line_iff i x y).mp h j hj

theorem lineWord_injective {n : ℕ} (i : Fin n) (x : Word n) :
    Function.Injective (lineWord i x) := by
  intro b c h
  have hi := congrFun h i
  simpa [lineWord] using hi

theorem intersecting_line_eq_one_of_two {n : ℕ} (i j : Fin n)
    (x y : Word n) (h : ¬ Disjoint (line i x) (line j y)) :
    line i x = line i (lineWord j y false) ∨
    line i x = line i (lineWord j y true) := by
  classical
  obtain ⟨z, hz, hw⟩ : ∃ z, Matches (line i x) z ∧ Matches (line j y) z :=
    Classical.not_not.mp h
  have he := matches_lineWord j y z hw
  cases hb : z j with
  | false =>
    left
    exact (line_eq_of_matches i x z hz).trans (congrArg (line i) (by simpa [hb] using he))
  | true =>
    right
    exact (line_eq_of_matches i x z hz).trans (congrArg (line i) (by simpa [hb] using he))

end DoubleCritical.Cube
end

-- DoubleCritical.CubeSchedule
section
namespace DoubleCritical.Cube

abbrev FixedWord {n : ℕ} (i : Fin n) := {j : Fin n // j ≠ i} → Bool

def restrictWord {n : ℕ} (i : Fin n) (x : Word n) : FixedWord i :=
  fun j => x j.val

def extendWord {n : ℕ} (i : Fin n) (x : FixedWord i) : Word n :=
  fun j => if h : j = i then false else x ⟨j, h⟩

theorem restrict_extend {n : ℕ} (i : Fin n) (x : FixedWord i) :
    restrictWord i (extendWord i x) = x := by
  funext j
  simp [restrictWord, extendWord, j.property]

theorem eq_restrict_of_line_eq {n : ℕ} (i : Fin n) (x y : Word n)
    (h : line i x = line i y) : restrictWord i x = restrictWord i y := by
  funext j
  have h' := congrFun h j.val
  simpa [line, restrictWord, j.property] using h'

theorem fixedWord_card {n : ℕ} (i : Fin n) :
    Fintype.card (FixedWord i) = 2 ^ (n - 1) := by
  classical
  let e : {j : Fin n // j = i} ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨i, rfl⟩
    left_inv := fun j => Subtype.ext j.property.symm
    right_inv := fun _ => rfl }
  have h : Fintype.card {j : Fin n // j = i} = 1 := by
    simp
  have h' := Fintype.card_subtype_compl (fun j : Fin n => j = i)
  rw [h, Fintype.card_fin] at h'
  rw [Fintype.card_fun, h']
  simp

abbrev LineSpec (n : ℕ) := Fin n × Word n

noncomputable def badPair {n : ℕ} (i : Fin n) (s : LineSpec n) : Finset (FixedWord i) := by
  classical
  exact {restrictWord i (lineWord s.1 s.2 false), restrictWord i (lineWord s.1 s.2 true)}

noncomputable def badChoices {n : ℕ} (i : Fin n) : List (LineSpec n) → Finset (FixedWord i)
  | [] => ∅
  | s :: ss => by
    classical
    exact badPair i s ∪ badChoices i ss

theorem badChoices_card_le {n : ℕ} (i : Fin n) (ss : List (LineSpec n)) :
    (badChoices i ss).card ≤ 2 * ss.length := by
  classical
  induction ss with
  | nil => simp [badChoices]
  | cons s ss ih =>
    have hb : (badPair i s).card ≤ 2 := Finset.card_le_two
    have hu := Finset.card_union_le (badPair i s) (badChoices i ss)
    simp only [badChoices, List.length_cons]
    omega

theorem mem_badChoices {n : ℕ} (i : Fin n) (ss : List (LineSpec n))
    (s : LineSpec n) (h : s ∈ ss) {x : FixedWord i} (hx : x ∈ badPair i s) :
    x ∈ badChoices i ss := by
  classical
  induction ss with
  | nil => simp at h
  | cons a ss ih =>
    rw [List.mem_cons] at h
    rcases h with h | h
    · subst s
      exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (ih h)

theorem intersects_mem_badPair {n : ℕ} (i : Fin n) (x : FixedWord i)
    (s : LineSpec n)
    (h : ¬ Disjoint (line i (extendWord i x)) (line s.1 s.2)) :
    x ∈ badPair i s := by
  classical
  obtain h | h := intersecting_line_eq_one_of_two i s.1 (extendWord i x) s.2 h
  · have he := eq_restrict_of_line_eq i _ _ h
    rw [restrict_extend] at he
    simp [badPair, he]
  · have he := eq_restrict_of_line_eq i _ _ h
    rw [restrict_extend] at he
    simp [badPair, he]

theorem exists_fresh_line {n : ℕ} (i : Fin n) (ss : List (LineSpec n))
    (h : 2 * ss.length < 2 ^ (n - 1)) :
    ∃ x : Word n, ∀ s ∈ ss, Disjoint (line i x) (line s.1 s.2) := by
  classical
  have hc : (badChoices i ss).card < (Finset.univ : Finset (FixedWord i)).card := by
    rw [Finset.card_univ, fixedWord_card i]
    exact (badChoices_card_le i ss).trans_lt h
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨extendWord i x, ?_⟩
  intro s hs
  by_contra hn
  exact hx (mem_badChoices i ss s hs (intersects_mem_badPair i x s hn))

end DoubleCritical.Cube
end

-- DoubleCritical.CubePartition
section
namespace DoubleCritical.Cube

def lineDisjoint {n : ℕ} (s t : LineSpec n) : Prop :=
  Disjoint (line s.1 s.2) (line t.1 t.2)

theorem lineDisjoint_symm {n : ℕ} {s t : LineSpec n} :
    lineDisjoint s t → lineDisjoint t s := by
  rintro h ⟨x, hx, hy⟩
  exact h ⟨x, hy, hx⟩

theorem reserve_lines_aux {n : ℕ} (dirs : List (Fin n)) (old : List (LineSpec n))
    (hbound : 2 * (old.length + dirs.length) < 2 ^ (n - 1)) :
    ∃ new : List (LineSpec n),
      List.Forall₂ (fun i s => s.1 = i) dirs new ∧
      new.Pairwise lineDisjoint ∧
      ∀ s ∈ new, ∀ t ∈ old, lineDisjoint s t := by
  induction dirs generalizing old with
  | nil => exact ⟨[], List.Forall₂.nil, List.Pairwise.nil, by simp⟩
  | cons i dirs ih =>
    have hb : 2 * old.length < 2 ^ (n - 1) := by
      simp only [List.length_cons] at hbound
      omega
    obtain ⟨x, hx⟩ := exists_fresh_line i old hb
    let s : LineSpec n := (i, x)
    have hn : 2 * ((s :: old).length + dirs.length) < 2 ^ (n - 1) := by
      simp only [List.length_cons] at *
      omega
    obtain ⟨rest, hrest, hpair, hold⟩ := ih (s :: old) hn
    refine ⟨s :: rest, List.Forall₂.cons rfl hrest, ?_, ?_⟩
    · apply List.Pairwise.cons
      · intro t ht
        exact lineDisjoint_symm (hold t ht s (by simp))
      · exact hpair
    · intro t ht r hr
      rcases List.mem_cons.mp ht with he | hm
      · subst t
        exact hx r hr
      · exact hold t hm r (List.mem_cons_of_mem _ hr)

theorem reserve_lines {n : ℕ} (dirs : List (Fin n))
    (hbound : 2 * dirs.length < 2 ^ (n - 1)) :
    ∃ reserved : List (LineSpec n),
      List.Forall₂ (fun i s => s.1 = i) dirs reserved ∧
      reserved.Pairwise lineDisjoint := by
  obtain ⟨rs, hd, hp, _⟩ := reserve_lines_aux dirs [] (by simpa using hbound)
  exact ⟨rs, hd, hp⟩

def pointOutside {n : ℕ} (rs : List (LineSpec n)) (x : Word n) : Prop :=
  ∀ s ∈ rs, ¬ Matches (line s.1 s.2) x

theorem line_or_point {n : ℕ} (rs : List (LineSpec n)) (x : Word n) :
    (∃ s ∈ rs, Matches (line s.1 s.2) x) ∨ pointOutside rs x := by
  classical
  by_cases h : ∃ s ∈ rs, Matches (line s.1 s.2) x
  · exact Or.inl h
  · exact Or.inr (fun s hs hm => h ⟨s, hs, hm⟩)

theorem outside_point_disjoint_line {n : ℕ} (rs : List (LineSpec n))
    (x : Word n) (hx : pointOutside rs x) (s : LineSpec n) (hs : s ∈ rs) :
    Disjoint (point x) (line s.1 s.2) := by
  rintro ⟨y, hy, hz⟩
  have he := (matches_point_iff x y).mp hy
  subst y
  exact hx s hs hz

theorem distinct_points_disjoint {n : ℕ} {x y : Word n} (h : x ≠ y) :
    Disjoint (point x) (point y) := by
  rintro ⟨z, hx, hy⟩
  exact h (((matches_point_iff x z).mp hx).symm.trans ((matches_point_iff y z).mp hy))

end DoubleCritical.Cube
end

-- DoubleCritical.SimultaneousBlocking
section
namespace DoubleCritical.Cube

open ProductIsolation

universe u v w
variable {V : Type u} [Fintype V]
variable {C : Type v} [Fintype C] [DecidableEq C]
variable {A : C→Type w} [∀ c,Fintype (A c)]
variable {n : ℕ}
variable (J : SimpleGraph V) (Nbit : Bool→Set V)

structure CellExtensions (J : SimpleGraph V) (Nbit : Bool→Set V) (n : ℕ) (A : C→Type w) where
  cell : C→Cell n
  cover : ∀ x : Word n,∃ c,Matches (cell c) x
  disjoint : ∀ c e,c≠e → Disjoint (cell c) (cell e)
  varyingAtMostOne : ∀ c i j,cell c i=none → cell c j=none → i=j
  nonempty : ∀ c,Nonempty (A c)
  lineNeighborhood : ∀ c,A c→Set V
  lineExtension : ∀ c i,cell c i=none → IsExtension J (lineNeighborhood c)
  pointSingleton : ∀ c,(∀ i,cell c i≠none) → Subsingleton (A c)

namespace CellExtensions

variable {J Nbit}
variable (D : CellExtensions J Nbit n A)

def localNeighborhood (a : Σ c,A c) (i : Fin n) : Set V :=
    match D.cell a.1 i with
    | some b=>Nbit b
    | none=>D.lineNeighborhood a.1 a.2

def simultaneousNeighborhood (a : Σ c,A c) : Set (Fin n×V) :=
    {z | z.2∈D.localNeighborhood a z.1}

def simultaneousGraph : SimpleGraph ((Fin n×V)⊕(Σ c,A c)) :=
    extensionGraph (copyJoin (I:=Fin n) J) D.simultaneousNeighborhood

noncomputable def localPaletteColoring
    (K : (copyJoin (I:=Fin n) J).Coloring (Fin (chi (copyJoin (I:=Fin n) J)))) (i : Fin n) :
    J.Coloring (copyPalette K i) :=
    SimpleGraph.Coloring.mk (fun v=>⟨K (i,v),Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩)
      (fun hadj he=>K.valid (Or.inr hadj) (congrArg Subtype.val he))

noncomputable def localOptimum
    (K : (copyJoin (I:=Fin n) J).Coloring (Fin (chi (copyJoin (I:=Fin n) J)))) (i : Fin n) :
    J.Coloring (Fin (chi J)) :=
    J.recolorOfEquiv (Fintype.equivFinOfCardEq
      (by rw [Fintype.card_coe,optimal_copy_palette K i])) (localPaletteColoring K i)

omit [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in
theorem all_local_blocked_implies_global (D : CellExtensions J Nbit n A)
    (K : (copyJoin (I:=Fin n) J).Coloring (Fin (chi (copyJoin (I:=Fin n) J)))) (a : Σ c,A c)
    (hlocal : ∀ i,Blocked (localOptimum K i) (fun _ : Unit=>D.localNeighborhood a i) ()) :
    Blocked K D.simultaneousNeighborhood a := by
  classical
  intro k
  obtain ⟨⟨i,v⟩,hv⟩ := optimal_surjective (copyJoin (I:=Fin n) J) K k
  let e : copyPalette K i≃Fin (chi J) := Fintype.equivFinOfCardEq
      (by rw [Fintype.card_coe,optimal_copy_palette K i])
  obtain ⟨w,hw,hcol⟩ := hlocal i (localOptimum K i v)
  have he : localPaletteColoring K i w=localPaletteColoring K i v := e.injective hcol
  exact ⟨(i,w),hw,(congrArg Subtype.val he).trans hv⟩

omit [DecidableEq C] in
theorem simultaneous_extra_color (D : CellExtensions J Nbit n A)
    (hbit : IsExtension J Nbit) :
    chi D.simultaneousGraph=chi (copyJoin (I:=Fin n) J)+1 := by
  classical
  apply extension_chi_eq_of_blocking (copyJoin (I:=Fin n) J) D.simultaneousNeighborhood
  intro K
  have hbitBlocked : ∀ i : Fin n,∃ b,Blocked (localOptimum K i) Nbit b :=
    fun i=>exists_blocked_of_extra_color J Nbit hbit.2.2.2.1 (localOptimum K i)
  choose word hword using hbitBlocked
  obtain ⟨c,hc⟩ := D.cover word
  by_cases hline : ∃ i,D.cell c i=none
  · obtain ⟨j,hj⟩ := hline
    obtain ⟨a,ha⟩ := exists_blocked_of_extra_color J (D.lineNeighborhood c)
      (D.lineExtension c j hj).2.2.2.1 (localOptimum K j)
    refine ⟨⟨c,a⟩,all_local_blocked_implies_global D K ⟨c,a⟩ ?_⟩
    intro i
    cases hi : D.cell c i with
    | none =>
      have he := D.varyingAtMostOne c i j hi hj
      subst i
      simpa [localNeighborhood,hj,Blocked] using ha
    | some b =>
      have he : word i=b := hc i b hi
      simpa [localNeighborhood,hi,Blocked,he] using hword i
  · obtain ⟨a⟩ := D.nonempty c
    refine ⟨⟨c,a⟩,all_local_blocked_implies_global D K ⟨c,a⟩ ?_⟩
    intro i
    cases hi : D.cell c i with
    | none => exact (hline ⟨i,hi⟩).elim
    | some b =>
      have he : word i=b := hc i b hi
      simpa [localNeighborhood,hi,Blocked,he] using hword i

end CellExtensions

end DoubleCritical.Cube
end

-- DoubleCritical.SimultaneousColorAssembly
section
namespace DoubleCritical.Cube.CellExtensions

open ProductIsolation
open scoped BigOperators

universe u v w r
variable {V : Type u} [Fintype V]
variable {C : Type v} [Fintype C] [DecidableEq C]
variable {A : C→Type w} [∀ c,Fintype (A c)]
variable {n : ℕ}
variable {J : SimpleGraph V} {Nbit : Bool→Set V}
variable (D : CellExtensions J Nbit n A)

def removedOld (Y : Fin n→Set V) : Set (Fin n×V) := {z | z.2∈Y z.1}

def removedAll (Y : Fin n→Set V) (Z : Set (Σ c,A c)) : Set ((Fin n×V)⊕(Σ c,A c)) :=
    joinVertexSet (removedOld Y) Z

def available {Y : Fin n→Set V} {K : Fin n→Type r}
    (old : ∀ i,(deleteVertices J (Y i)).Coloring (K i))
    (a : Σ c,A c) (i : Fin n) (k : K i) : Prop :=
    ∀ z : ((Y i)ᶜ : Set V),z.val∈D.localNeighborhood a i → old i z≠k

omit [Fintype V] [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in
theorem assemble_coloring {Y : Fin n→Set V} {Z : Set (Σ c,A c)} {K : Fin n→Type r}
    (old : ∀ i,(deleteVertices J (Y i)).Coloring (K i))
    (hnew : ∀ a : (Zᶜ : Set (Σ c,A c)),∃ i,∃ k : K i,D.available old a.val i k) :
    Nonempty ((deleteVertices D.simultaneousGraph (removedAll Y Z)).Coloring (Σ i,K i)) := by
  classical
  choose pick color hcolor using hnew
  let col : ((removedAll Y Z)ᶜ : Set ((Fin n×V)⊕(Σ c,A c)))→(Σ i,K i) :=
    fun x=>match x with
      | ⟨Sum.inl (i,v),hv⟩=>⟨i,old i ⟨v,hv⟩⟩
      | ⟨Sum.inr a,ha⟩=>⟨pick ⟨a,ha⟩,color ⟨a,ha⟩⟩
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  rintro ⟨x|a,hx⟩ ⟨y|b,hy⟩ hadj he
  · rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    change (⟨i,old i ⟨x,hx⟩⟩ : Σ k,K k)=⟨j,old j ⟨y,hy⟩⟩ at he
    have hij := (Sigma.mk.inj_iff.mp he).1
    subst j
    rcases hadj with h | h
    · exact h rfl
    · exact (old i).valid (show (deleteVertices J (Y i)).Adj ⟨x,hx⟩ ⟨y,hy⟩ from h) (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  · rcases x with ⟨i,x⟩
    let b₀ : (Zᶜ : Set (Σ c,A c)) := ⟨b,hy⟩
    change (⟨i,old i ⟨x,hx⟩⟩ : Σ k,K k)=⟨pick b₀,color b₀⟩ at he
    have hi : i=pick b₀ := (Sigma.mk.inj_iff.mp he).1
    subst i
    exact hcolor b₀ ⟨x,hx⟩ hadj (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  · rcases y with ⟨i,y⟩
    let a₀ : (Zᶜ : Set (Σ c,A c)) := ⟨a,hx⟩
    change (⟨pick a₀,color a₀⟩ : Σ k,K k)=⟨i,old i ⟨y,hy⟩⟩ at he
    have hi : i=pick a₀ := (Sigma.mk.inj_iff.mp he).1.symm
    subst i
    exact hcolor a₀ ⟨y,hy⟩ hadj (eq_of_heq (Sigma.mk.inj_iff.mp he).2).symm
  · exact hadj

omit [DecidableEq C] in
theorem assemble_optimal_palette_bound {Y : Fin n→Set V} {Z : Set (Σ c,A c)}
    (old : ∀ i,(deleteVertices J (Y i)).Coloring (Fin (chi (deleteVertices J (Y i)))))
    (hnew : ∀ a : (Zᶜ : Set (Σ c,A c)),∃ i,∃ k : Fin (chi (deleteVertices J (Y i))),
      D.available old a.val i k) :
    chi (deleteVertices D.simultaneousGraph (removedAll Y Z))≤
      ∑ i : Fin n,chi (deleteVertices J (Y i)) := by
  classical
  obtain ⟨col⟩ := D.assemble_coloring old hnew
  simpa [Fintype.card_sigma,Fintype.card_fin] using
    chi_le_of_coloring (deleteVertices D.simultaneousGraph (removedAll Y Z)) col

omit [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in

theorem unblocked_available {c : C} (K : J.Coloring (Fin (chi J))) (N : A c→Set V) (a : A c)
    (h : ¬Blocked K N a) :
    ∃ k : Fin (chi J),∀ v : V,v∈N a → K v≠k := by
  classical
  by_contra hn
  apply h
  intro k
  by_contra hm
  apply hn
  exact ⟨k,fun v hv he=>hm ⟨v,hv,he⟩⟩

end DoubleCritical.Cube.CellExtensions
end

-- DoubleCritical.LocalExtensionColorings
section
namespace DoubleCritical

universe u v
variable {V : Type u} {A : Type v}
variable (J : SimpleGraph V) (N : A→Set V)

theorem target_local_availability [Finite V] [Finite A] (X : Set V)
    (h : chi (deleteVertices (extensionGraph J N) (joinVertexSet X (∅:Set A)))=chi (deleteVertices J X)) :
    ∃ C : (deleteVertices J X).Coloring (Fin (chi (deleteVertices J X))),
      ∀ a : A,∃ k : Fin (chi (deleteVertices J X)),∀ z : (Xᶜ : Set V),
        z.val∈N a → C z≠k := by
  classical
  have : Finite (V ⊕ A) := by
    have := Fintype.ofFinite V
    have := Fintype.ofFinite A
    infer_instance
  have hc : (deleteVertices (extensionGraph J N) (joinVertexSet X (∅:Set A))).Colorable (chi (deleteVertices J X)) := by
    rw [← h]
    exact colorable_chi _
  obtain ⟨D⟩ := hc
  let old (z : (Xᶜ : Set V)) : ((joinVertexSet X (∅:Set A))ᶜ : Set (V⊕A)) := ⟨Sum.inl z.val,z.property⟩
  let new (a : A) : ((joinVertexSet X (∅:Set A))ᶜ : Set (V⊕A)) := ⟨Sum.inr a,by simp [joinVertexSet]⟩
  let C : (deleteVertices J X).Coloring (Fin (chi (deleteVertices J X))) :=
    SimpleGraph.Coloring.mk (fun z=>D (old z)) (fun he=>D.valid he)
  refine ⟨C,?_⟩
  intro a
  exact ⟨D (new a),fun z hz=>D.valid hz⟩

theorem endpoint_local_availability [Finite V] [Finite A] (he : IsExtension J N) (a : A) (z : V) (hz : z∈N a) :
    ∃ C : (deleteVertices J {z}).Coloring (Fin (chi (deleteVertices J {z}))),
      ∀ b : A,b≠a → ∃ k : Fin (chi (deleteVertices J {z})),∀ w : ({z}ᶜ : Set V),
        w.val∈N b → C w≠k := by
  classical
  have : Finite (V ⊕ A) := by
    have := Fintype.ofFinite V
    have := Fintype.ofFinite A
    infer_instance
  have hp := he.2.2.2.2 a z hz
  have hj := he.2.2.1.2 z
  have hx := he.2.2.2.1
  have hq : chi (deleteVertices (extensionGraph J N) {Sum.inr a,Sum.inl z})=
      chi (deleteVertices J {z}) := by omega
  have hc : (deleteVertices (extensionGraph J N) {Sum.inr a,Sum.inl z}).Colorable
      (chi (deleteVertices J {z})) := by rw [← hq]; exact colorable_chi _
  obtain ⟨D⟩ := hc
  let C : (deleteVertices J {z}).Coloring (Fin (chi (deleteVertices J {z}))) :=
    SimpleGraph.Coloring.mk (fun v=>D (extensionOldRetained a z v)) (fun he=>D.valid he)
  refine ⟨C,?_⟩
  intro b hb
  exact ⟨D (extensionNewRetained a z b hb),fun v hv=>D.valid hv⟩

theorem intact_local_availability [Finite V] [Finite A] (he : IsExtension J N) (a : A) :
    ∃ C : J.Coloring (Fin (chi J)),∀ b : A,b≠a→∃ k : Fin (chi J),∀ z : V,z∈N b→C z≠k := by
  classical
  obtain ⟨C,_,hfree⟩ := exists_optimal_blocking_only J N he a
  refine ⟨C,?_⟩
  intro b hb
  by_contra hn
  apply hfree b hb
  intro k
  by_contra hk
  apply hn
  exact ⟨k,fun z hz hcol=>hk ⟨z,hz,hcol⟩⟩

noncomputable def emptyDeletionRelabel [Finite V] :
    Fin (chi J)≃Fin (chi (deleteVertices J ∅)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fin,chi_delete_empty])

noncomputable def emptyDeletionOptimum [Finite V] (C : J.Coloring (Fin (chi J))) :
    (deleteVertices J ∅).Coloring (Fin (chi (deleteVertices J ∅))) :=
    (deleteVertices J ∅).recolorOfEquiv (emptyDeletionRelabel J)
      (SimpleGraph.Coloring.mk (fun x=>C x.val) (fun h he=>C.valid h he))

theorem empty_deletion_available [Finite V] (C : J.Coloring (Fin (chi J))) (a : A)
    (k : Fin (chi J)) (hk : ∀ z,z∈N a→C z≠k) :
    ∀ z : ((∅:Set V)ᶜ : Set V),z.val∈N a →
      emptyDeletionOptimum J C z≠emptyDeletionRelabel J k := by
  intro z hz he
  exact hk z.val hz ((emptyDeletionRelabel J).injective he)

end DoubleCritical
end

-- DoubleCritical.SimultaneousTarget
section
namespace DoubleCritical.Cube.CellExtensions

open ProductIsolation
open scoped BigOperators

universe u v w
variable {V : Type u} [Fintype V]
variable {C : Type v} [Fintype C] [DecidableEq C]
variable {A : C→Type w} [∀ c,Fintype (A c)]
variable {n : ℕ}
variable {J : SimpleGraph V} {Nbit : Bool→Set V}
variable (D : CellExtensions J Nbit n A)

def targetDeletedSet (j : Fin n) (X : Set V) : Fin n→Set V :=
    fun i=>if i=j then X else ∅

def targetServedAt (c : C) (j i : Fin n) (a : Σ e,A e) : Prop :=
    (i=j ∧ a.1=c) ∨ ∃ b b',D.cell c i=some b ∧ D.cell a.1 i=some b' ∧ b≠b'

omit [Fintype V] [Fintype C] [(c : C) → Fintype (A c)] in
theorem target_every_vertex_served (c : C) (j : Fin n) (a : Σ e,A e) :
    ∃ i,D.targetServedAt c j i a := by
  classical
  by_cases he:a.1=c
  · exact ⟨j,Or.inl ⟨rfl,he⟩⟩
  · obtain ⟨i,b,b',hi,hi',hn⟩ := (disjoint_iff_conflict _ _).mp (D.disjoint c a.1 (fun h => he h.symm))
    exact ⟨i,Or.inr ⟨b,b',hi,hi',hn⟩⟩

omit [Fintype C] [DecidableEq C] in
theorem target_local_choices (hbit : IsExtension J Nbit)
    (c : C) (j : Fin n) (hj : D.cell c j=none) (X : Set V)
    (hcost : chi (deleteVertices (extensionGraph J (D.lineNeighborhood c)) (joinVertexSet X (∅:Set (A c))))=
      chi (deleteVertices J X)) :
    ∀ i : Fin n,∃ K : (deleteVertices J (targetDeletedSet j X i)).Coloring
      (Fin (chi (deleteVertices J (targetDeletedSet j X i)))),
      ∀ a : Σ e,A e,D.targetServedAt c j i a →
        ∃ k : Fin (chi (deleteVertices J (targetDeletedSet j X i))),
          ∀ z : ((targetDeletedSet j X i)ᶜ : Set V),z.val∈D.localNeighborhood a i → K z≠k := by
  classical
  intro i
  by_cases hij:i=j
  · subst i
    rw [show targetDeletedSet j X j = X from by unfold targetDeletedSet; exact ite_eq_left rfl]
    obtain ⟨K,hK⟩ := target_local_availability J (D.lineNeighborhood c) X hcost
    refine ⟨K,?_⟩
    rintro ⟨e,a⟩ (⟨_,he⟩|⟨b,b',hb,_,_⟩)
    · change e=c at he
      subst e
      obtain ⟨k,hk⟩ := hK a
      exact ⟨k,by simpa [localNeighborhood,hj] using hk⟩
    · rw [hj] at hb
      cases hb
  · rw [show targetDeletedSet j X i = ∅ from by unfold targetDeletedSet; exact ite_eq_right hij]
    cases hi : D.cell c i with
    | none => exact (hij (D.varyingAtMostOne c i j hi hj)).elim
    | some bit =>
      obtain ⟨K,hK⟩ := intact_local_availability J Nbit hbit bit
      refine ⟨emptyDeletionOptimum J K,?_⟩
      intro a ha
      rcases ha with ⟨he,_⟩|⟨b,b',hb,hb',hne⟩
      · exact (hij he).elim
      · have heb : b=bit := Option.some.inj (hb.symm.trans hi)
        subst b
        obtain ⟨k,hk⟩ := hK b' hne.symm
        refine ⟨emptyDeletionRelabel J k,?_⟩
        intro z hz
        have hz' : z.val∈Nbit b' := by simpa [localNeighborhood,hb'] using hz
        exact empty_deletion_available J Nbit K b' k hk z hz'

theorem target_palette_sum (j : Fin n) (X : Set V) :
    (∑ i : Fin n,chi (deleteVertices J (targetDeletedSet j X i)))=
      (n-1)*chi J+chi (deleteVertices J X) := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  congr 1
  · calc
      (∑ i∈Finset.univ.erase j,chi (deleteVertices J (targetDeletedSet j X i)))=
        ∑ _i∈Finset.univ.erase j,chi J := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [targetDeletedSet,ite_eq_right (Finset.mem_erase.mp hi).1,chi_delete_empty]
      _=(n-1)*chi J := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  · rw [targetDeletedSet,ite_eq_left (show j=j from rfl)]

theorem simultaneous_target_chi_le (hbit : IsExtension J Nbit)
    (c : C) (j : Fin n) (hj : D.cell c j=none) (X : Set V)
    (hcost : chi (deleteVertices (extensionGraph J (D.lineNeighborhood c)) (joinVertexSet X (∅:Set (A c))))=
      chi (deleteVertices J X)) :
    chi (deleteVertices D.simultaneousGraph (removedAll (targetDeletedSet j X) ∅))≤
      (n-1)*chi J+chi (deleteVertices J X) := by
  classical
  choose old hav using D.target_local_choices hbit c j hj X hcost
  have hnew : ∀ a : ((∅:Set (Σ e,A e))ᶜ : Set (Σ e,A e)),∃ i,∃ k : Fin (chi (deleteVertices J (targetDeletedSet j X i))),
      D.available old a.val i k := by
    intro a
    obtain ⟨i,hi⟩ := D.target_every_vertex_served c j a.val
    obtain ⟨k,hk⟩ := hav i a.val hi
    exact ⟨i,k,hk⟩
  have h := D.assemble_optimal_palette_bound old hnew
  rw [target_palette_sum j X] at h
  exact h

end DoubleCritical.Cube.CellExtensions
end

-- DoubleCritical.SimultaneousIncident
section
namespace DoubleCritical.Cube.CellExtensions

open ProductIsolation
open scoped BigOperators

universe u v w
variable {V : Type u} [Fintype V]
variable {C : Type v} [Fintype C] [DecidableEq C]
variable {A : C→Type w} [∀ c,Fintype (A c)]
variable {n : ℕ}
variable {J : SimpleGraph V} {Nbit : Bool→Set V}
variable (D : CellExtensions J Nbit n A)

def incidentServedAt (a : Σ c,A c) (i : Fin n) (b : Σ c,A c) : Prop :=
    (a.1=b.1 ∧ D.cell a.1 i=none) ∨
      ∃ x y,D.cell a.1 i=some x ∧ D.cell b.1 i=some y ∧ x≠y

omit [Fintype V] [Fintype C] [(c : C) → Fintype (A c)] in
theorem incident_every_survivor_served (a b : Σ c,A c) (hne : b≠a) :
    ∃ i,D.incidentServedAt a i b := by
  classical
  by_cases hc:b.1=a.1
  · by_cases hv : ∃ i,D.cell a.1 i=none
    · obtain ⟨i,hi⟩ := hv
      exact ⟨i,Or.inl ⟨hc.symm,hi⟩⟩
    · rcases a with ⟨c,a⟩
      rcases b with ⟨e,b⟩
      change e=c at hc
      subst e
      have hs : Subsingleton (A c) := D.pointSingleton c (fun i hi=>hv ⟨i,hi⟩)
      let _ := hs
      exact (hne (congrArg (Sigma.mk c) (Subsingleton.elim b a))).elim
  · obtain ⟨i,x,y,hx,hy,hxy⟩ := (disjoint_iff_conflict _ _).mp (D.disjoint a.1 b.1 (fun h => hc h.symm))
    exact ⟨i,Or.inr ⟨x,y,hx,hy,hxy⟩⟩

omit [Fintype C] [DecidableEq C] in
theorem incident_local_choices (hbit : IsExtension J Nbit) (a : Σ c,A c) (j : Fin n) (z : V)
    (hz : z∈D.localNeighborhood a j) :
    ∀ i : Fin n,∃ K : (deleteVertices J (targetDeletedSet j {z} i)).Coloring
      (Fin (chi (deleteVertices J (targetDeletedSet j {z} i)))),
      ∀ b : Σ c,A c,b≠a → D.incidentServedAt a i b →
        ∃ k : Fin (chi (deleteVertices J (targetDeletedSet j {z} i))),
          ∀ y : ((targetDeletedSet j {z} i)ᶜ : Set V),y.val∈D.localNeighborhood b i → K y≠k := by
  classical
  rcases a with ⟨c,a⟩
  intro i
  by_cases hij:i=j
  · subst i
    rw [show targetDeletedSet j {z} j = ({z}:Set V) from by unfold targetDeletedSet; exact ite_eq_left rfl]
    cases hj : D.cell c j with
    | none =>
      have hz' : z∈D.lineNeighborhood c a := by simpa [localNeighborhood,hj] using hz
      obtain ⟨K,hK⟩ := endpoint_local_availability J (D.lineNeighborhood c) (D.lineExtension c j hj) a z hz'
      refine ⟨K,?_⟩
      rintro ⟨e,b⟩ hn (⟨he,_⟩|⟨x,_,hx,_,_⟩)
      · have he' : c=e := he
        subst e
        have hba : b≠a := fun he=>hn (congrArg (Sigma.mk c) he)
        obtain ⟨k,hk⟩ := hK b hba
        exact ⟨k,by simpa [localNeighborhood,hj] using hk⟩
      · rw [hj] at hx
        cases hx
    | some bit =>
      have hz' : z∈Nbit bit := by simpa [localNeighborhood,hj] using hz
      obtain ⟨K,hK⟩ := endpoint_local_availability J Nbit hbit bit z hz'
      refine ⟨K,?_⟩
      intro b _ hb
      rcases hb with ⟨_,hn⟩|⟨x,y,hx,hy,hxy⟩
      · rw [hj] at hn
        cases hn
      · have he : x=bit := Option.some.inj (hx.symm.trans hj)
        subst x
        obtain ⟨k,hk⟩ := hK y hxy.symm
        exact ⟨k,by simpa [localNeighborhood,hy] using hk⟩
  · rw [show targetDeletedSet j {z} i = (∅:Set V) from by unfold targetDeletedSet; exact ite_eq_right hij]
    cases hi : D.cell c i with
    | none =>
      obtain ⟨K,hK⟩ := intact_local_availability J (D.lineNeighborhood c) (D.lineExtension c i hi) a
      refine ⟨emptyDeletionOptimum J K,?_⟩
      rintro ⟨e,b⟩ hn (⟨he,_⟩|⟨x,_,hx,_,_⟩)
      · have he' : c=e := he
        subst e
        have hba : b≠a := fun he=>hn (congrArg (Sigma.mk c) he)
        obtain ⟨k,hk⟩ := hK b hba
        refine ⟨emptyDeletionRelabel J k,?_⟩
        intro y hy
        exact empty_deletion_available J (D.lineNeighborhood c) K b k hk y
          (by simpa [localNeighborhood,hi] using hy)
      · rw [hi] at hx
        cases hx
    | some bit =>
      obtain ⟨K,hK⟩ := intact_local_availability J Nbit hbit bit
      refine ⟨emptyDeletionOptimum J K,?_⟩
      intro b _ hb
      rcases hb with ⟨_,hn⟩|⟨x,y,hx,hy,hxy⟩
      · rw [hi] at hn
        cases hn
      · have he : x=bit := Option.some.inj (hx.symm.trans hi)
        subst x
        obtain ⟨k,hk⟩ := hK y hxy.symm
        refine ⟨emptyDeletionRelabel J k,?_⟩
        intro v hv
        exact empty_deletion_available J Nbit K y k hk v (by simpa [localNeighborhood,hy] using hv)

omit [Fintype V] [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in
theorem incident_removed_set (a : Σ c,A c) (j : Fin n) (z : V) :
    removedAll (targetDeletedSet j ({z}:Set V)) ({a}:Set (Σ c,A c)) =
      ({Sum.inr a,Sum.inl (j,z)}:Set ((Fin n×V)⊕(Σ c,A c))) := by
  classical
  ext v
  rcases v with ⟨i,x⟩|b
  · by_cases hi:i=j
    · subst i
      simp [removedAll,removedOld,targetDeletedSet,joinVertexSet]
    · simp [removedAll,removedOld,targetDeletedSet,joinVertexSet,hi]
  · simp [removedAll,removedOld,targetDeletedSet,joinVertexSet]

theorem simultaneous_incident_loss_two (hbit : IsExtension J Nbit)
    (a : Σ c,A c) (j : Fin n) (z : V) (hz : z∈D.localNeighborhood a j) :
    chi (deleteVertices D.simultaneousGraph {Sum.inr a,Sum.inl (j,z)})+2=chi D.simultaneousGraph := by
  classical
  choose old hav using D.incident_local_choices hbit a j z hz
  have hnew : ∀ b : (({a}:Set (Σ c,A c))ᶜ : Set (Σ c,A c)),∃ i,∃ k : Fin (chi (deleteVertices J (targetDeletedSet j {z} i))),
      D.available old b.val i k := by
    intro b
    have hne : b.val≠a := fun he =>
      (show b.val ∉ ({a}:Set (Σ c,A c)) from b.property) (Set.mem_singleton_iff.mpr he)
    obtain ⟨i,hi⟩ := D.incident_every_survivor_served a b.val hne
    obtain ⟨k,hk⟩ := hav i b.val hne hi
    exact ⟨i,k,hk⟩
  have h := D.assemble_optimal_palette_bound old hnew
  rw [target_palette_sum j {z},incident_removed_set a j z] at h
  have hcrit := hbit.2.2.1.2 z
  have hmass : n*chi J=(n-1)*chi J+chi J := by
    have hn : (n-1)+1=n := Nat.sub_add_cancel (show 1≤n by have := j.isLt; omega)
    calc
      n*chi J = ((n-1)+1)*chi J := congrArg (fun k : ℕ => k*chi J) hn.symm
      _ = (n-1)*chi J+chi J := by rw [Nat.add_mul,Nat.one_mul]
  have hchi := D.simultaneous_extra_color hbit
  rw [chi_copyJoin,Fintype.card_fin] at hchi
  have hlo := chi_delete_pair_bound D.simultaneousGraph
    (Sum.inr a) (Sum.inl (j,z))
  omega

end DoubleCritical.Cube.CellExtensions
end

-- DoubleCritical.SimultaneousOldPalettes
section
abbrev dcPalDisjoint {α : Type*} (a b : Finset α) : Prop := Disjoint a b
namespace DoubleCritical.Cube

open ProductIsolation
open scoped BigOperators

universe u v w
variable {V : Type u} [Fintype V]
variable {C : Type v} [Fintype C] [DecidableEq C]
variable {A : C→Type w} [∀ c,Fintype (A c)]
variable {n : ℕ}
variable (J : SimpleGraph V) (Y : Fin n→Set V)

noncomputable def retainedCopyColoring
    {K : Type*} (Kold : (deleteVertices (copyJoin (I:=Fin n) J) (CellExtensions.removedOld Y)).Coloring K)
    (i : Fin n) : (deleteVertices J (Y i)).Coloring K :=
    SimpleGraph.Coloring.mk (fun v=>Kold ⟨(i,v.val),v.property⟩)
      (fun {v w} h he=>Kold.valid (v:=⟨(i,v.val),v.property⟩) (w:=⟨(i,w.val),w.property⟩) (Or.inr (show J.Adj v.val w.val from h)) he)

noncomputable def retainedCopyPalette {K : Type*} [DecidableEq K]
    (Kold : (deleteVertices (copyJoin (I:=Fin n) J) (CellExtensions.removedOld Y)).Coloring K)
    (i : Fin n) : Finset K := by
  classical
  let _ := Fintype.ofFinite ↥((Y i)ᶜ : Set V)
  exact Finset.univ.image (retainedCopyColoring J Y Kold i)

theorem retained_palettes_disjoint {K : Type*} [DecidableEq K]
    (Kold : (deleteVertices (copyJoin (I:=Fin n) J) (CellExtensions.removedOld Y)).Coloring K)
    {i j : Fin n} (hne : i≠j) :
    dcPalDisjoint (retainedCopyPalette J Y Kold i) (retainedCopyPalette J Y Kold j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro a hi hj
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hi
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hj
  exact Kold.valid (v:=⟨(i,x.val),x.property⟩) (w:=⟨(j,y.val),y.property⟩) (Or.inl hne) (hx.trans hy.symm)

noncomputable def retainedOldColoring :
    (deleteVertices (copyJoin (I:=Fin n) J) (CellExtensions.removedOld Y)).Coloring
      (Σ i : Fin n,Fin (chi (deleteVertices J (Y i)))) := by
  classical
  let K : ∀ i : Fin n,(deleteVertices J (Y i)).Coloring (Fin (chi (deleteVertices J (Y i)))) :=
    fun i=>Classical.choice (colorable_chi (deleteVertices J (Y i)))
  refine SimpleGraph.Coloring.mk (fun x=>⟨x.val.1,K x.val.1 ⟨x.val.2,x.property⟩⟩) ?_
  rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩ hadj he
  have hij : i=j := congrArg (fun q : Σ k : Fin n,Fin (chi (deleteVertices J (Y k))) => q.1) he
  subst j
  rcases hadj with hn | ha
  · exact hn rfl
  · exact (K i).valid (v:=⟨x,hx⟩) (w:=⟨y,hy⟩) (show J.Adj x y from ha) (eq_of_heq (Sigma.mk.inj_iff.mp he).2)

theorem chi_retained_old_exact :
    chi (deleteVertices (copyJoin (I:=Fin n) J) (CellExtensions.removedOld Y))=
      ∑ i : Fin n,chi (deleteVertices J (Y i)) := by
  classical
  apply le_antisymm
  · simpa [Fintype.card_sigma,Fintype.card_fin] using
      chi_le_of_coloring _ (retainedOldColoring J Y)
  · obtain ⟨K⟩ := colorable_chi (deleteVertices (copyJoin (I:=Fin n) J) (CellExtensions.removedOld Y))
    have hloc i : chi (deleteVertices J (Y i))≤(retainedCopyPalette J Y K i).card := by
      let _ := Fintype.ofFinite ↥((Y i)ᶜ : Set V)
      exact chi_le_used_palette _ (retainedCopyColoring J Y K i)
    have hpair : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (retainedCopyPalette J Y K) := by
      intro i _ j _ hne
      exact retained_palettes_disjoint J Y K hne
    have hsumAux (s : Finset (Fin n)) :
        (∑ i ∈ s,chi (deleteVertices J (Y i))) ≤ ∑ i ∈ s,(retainedCopyPalette J Y K i).card := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi]
        exact Nat.add_le_add (hloc i) ih
    have hsum := hsumAux Finset.univ
    have hu := Finset.card_biUnion (s:=(Finset.univ:Finset (Fin n))) hpair
    have hcard := Finset.card_le_univ ((Finset.univ:Finset (Fin n)).biUnion (retainedCopyPalette J Y K))
    rw [hu,Fintype.card_fin] at hcard
    exact hsum.trans hcard

namespace CellExtensions

variable {J} {Nbit : Bool→Set V} (D : CellExtensions J Nbit n A)

omit [DecidableEq C] in
theorem simultaneous_old_deletion_lower (Y : Fin n→Set V) :
    (∑ i : Fin n,chi (deleteVertices J (Y i)))≤
      chi (deleteVertices D.simultaneousGraph (removedAll Y ∅)) := by
  rw [← chi_retained_old_exact J Y]
  apply chi_le_of_hom
  exact ⟨fun x=>⟨Sum.inl x.val,x.property⟩,fun h=>h⟩

omit [DecidableEq C] in
theorem simultaneous_old_deletion_upper (Y : Fin n→Set V) :
    chi (deleteVertices D.simultaneousGraph (removedAll Y ∅))≤
      (∑ i : Fin n,chi (deleteVertices J (Y i)))+1 := by
  classical
  let K := (Σ i : Fin n,Fin (chi (deleteVertices J (Y i))))⊕Fin 1
  let old : (deleteVertices (copyJoin (I:=Fin n) J) (removedOld Y)).Coloring K :=
    SimpleGraph.Coloring.mk (fun x=>Sum.inl (retainedOldColoring J Y x))
      (fun h he=>(retainedOldColoring J Y).valid h (Sum.inl.inj he))
  obtain ⟨col⟩ := ProductIsolation.extend_after_deletion (removedOld Y) (∅:Set (Σ c,A c))
    old (fun _=>Sum.inr 0) (fun _ v _ he=>by
      change Sum.inl (retainedOldColoring J Y v) = Sum.inr (0:Fin 1) at he
      cases he)
  simpa [K,Fintype.card_sigma,Fintype.card_fin,Fintype.card_sum] using
    chi_le_of_coloring (deleteVertices D.simultaneousGraph (removedAll Y ∅)) col

theorem simultaneous_target_exact (hbit : IsExtension J Nbit)
    (c : C) (j : Fin n) (hj : D.cell c j=none) (X : Set V)
    (hcost : chi (deleteVertices (extensionGraph J (D.lineNeighborhood c)) (joinVertexSet X (∅:Set (A c))))=
      chi (deleteVertices J X)) :
    chi (deleteVertices D.simultaneousGraph (removedAll (targetDeletedSet j X) ∅))=
      (n-1)*chi J+chi (deleteVertices J X) := by
  apply le_antisymm (D.simultaneous_target_chi_le hbit c j hj X hcost)
  have hlo:=D.simultaneous_old_deletion_lower (targetDeletedSet j X)
  rwa [target_palette_sum] at hlo

end CellExtensions
end DoubleCritical.Cube
end

-- DoubleCritical.SimultaneousCriticality
section
namespace DoubleCritical.Cube.CellExtensions

open ProductIsolation
open scoped BigOperators

universe u v w
variable {V : Type u} [Fintype V]
variable {C : Type v} [Fintype C] [DecidableEq C]
variable {A : C→Type w} [∀ c,Fintype (A c)]
variable {n : ℕ}
variable {J : SimpleGraph V} {Nbit : Bool→Set V}
variable (D : CellExtensions J Nbit n A)

omit [Fintype V] in
theorem singleton_removed_old (j : Fin n) (z : V) :
    removedOld (targetDeletedSet j ({z}:Set V))=({(j,z)}:Set (Fin n×V)) := by
  classical
  ext ⟨i,x⟩
  by_cases hi:i=j
  · subst i; simp [removedOld,targetDeletedSet]
  · simp [removedOld,targetDeletedSet,hi]

omit [Fintype V] [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in
theorem pair_same_removed_all (j : Fin n) (x y : V) :
    removedAll (targetDeletedSet j ({x,y}:Set V)) ∅=
      ({Sum.inl (j,x),Sum.inl (j,y)}:Set ((Fin n×V)⊕(Σ c,A c))) := by
  classical
  ext z
  rcases z with ⟨i,u⟩|a
  · by_cases hi:i=j
    · subst i; simp [removedAll,removedOld,joinVertexSet,targetDeletedSet]
    · simp [removedAll,removedOld,joinVertexSet,targetDeletedSet,hi]
  · simp [removedAll,joinVertexSet]

def crossDeletedSet (i j : Fin n) (x y : V) : Fin n→Set V :=
    fun k=>if k=i then {x} else if k=j then {y} else ∅

omit [Fintype V] [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in
theorem pair_cross_removed_all (i j : Fin n) (hne : i≠j) (x y : V) :
    removedAll (crossDeletedSet i j x y) ∅=
      ({Sum.inl (i,x),Sum.inl (j,y)}:Set ((Fin n×V)⊕(Σ c,A c))) := by
  classical
  ext z
  rcases z with ⟨k,u⟩|a
  · by_cases hi:k=i
    · subst k; simp [removedAll,removedOld,joinVertexSet,crossDeletedSet,hne]
    · by_cases hj:k=j
      · subst k; simp [removedAll,removedOld,joinVertexSet,crossDeletedSet,hi]
      · simp [removedAll,removedOld,joinVertexSet,crossDeletedSet,hi,hj]
  · simp [removedAll,joinVertexSet]

theorem cross_palette_sum (hvc : VertexCritical J) (i j : Fin n) (hne : i≠j) (x y : V) :
    (∑ k : Fin n,chi (deleteVertices J (crossDeletedSet i j x y k)))+2=n*chi J := by
  classical
  let f (k : Fin n) := chi (deleteVertices J (crossDeletedSet i j x y k))
  let g (k : Fin n) : ℕ := if k=i ∨ k=j then 1 else 0
  have hfg (k : Fin n) : f k+g k=chi J := by
    by_cases hi:k=i
    · subst k
      simp only [f]
      rw [show crossDeletedSet i j x y i = {x} from by unfold crossDeletedSet; exact ite_eq_left rfl]
      simpa [g] using hvc.2 x
    · by_cases hj:k=j
      · subst k
        simp only [f]
        rw [show crossDeletedSet i j x y j = {y} from by unfold crossDeletedSet; rw [ite_eq_right hi]; exact ite_eq_left rfl]
        simpa [g] using hvc.2 y
      · simp only [f]
        rw [show crossDeletedSet i j x y k = ∅ from by unfold crossDeletedSet; rw [ite_eq_right hi]; exact ite_eq_right hj]
        simpa [g,hi,hj] using chi_delete_empty J
  have hg : (∑ k : Fin n,g k)=2 := by
    unfold g
    rw [← Finset.sum_filter,←Finset.card_eq_sum_ones]
    have he : (Finset.univ.filter (fun k : Fin n=>k=i∨k=j))={i,j} := by ext k; simp
    rw [he,Finset.card_pair hne]
  calc
    _=(∑ k : Fin n,f k)+(∑ k : Fin n,g k) := by rw [hg]
    _=∑ k : Fin n,(f k+g k) := by rw [Finset.sum_add_distrib]
    _=∑ _ : Fin n,chi J := Finset.sum_congr rfl (fun k _=>hfg k)
    _=n*chi J := by simp

omit [Fintype V] [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in
theorem simultaneous_neighbor_exists (hbit : IsExtension J Nbit) (hn : 2≤n) (a : Σ c,A c) :
    (D.simultaneousNeighborhood a).Nonempty := by
  classical
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hne : i≠j := by intro he; exact Nat.zero_ne_one (congrArg Fin.val he)
  cases hi : D.cell a.1 i with
  | some b =>
    obtain ⟨z,hz⟩ := hbit.2.1 b
    exact ⟨(i,z),by simpa [simultaneousNeighborhood,localNeighborhood,hi] using hz⟩
  | none =>
    cases hj : D.cell a.1 j with
    | none => exact (hne (D.varyingAtMostOne a.1 i j hi hj)).elim
    | some b =>
      obtain ⟨z,hz⟩ := hbit.2.1 b
      exact ⟨(j,z),by simpa [simultaneousNeighborhood,localNeighborhood,hj] using hz⟩

omit [Fintype V] [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in
theorem simultaneous_connected (hbit : IsExtension J Nbit) (hn : 2≤n) :
    D.simultaneousGraph.Connected := by
  obtain ⟨v⟩ := hbit.2.2.1.1
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hne : i≠j := by intro he; exact Nat.zero_ne_one (congrArg Fin.val he)
  let anchor : ((Fin n×V)⊕(Σ c,A c)) := Sum.inl (i,v)
  have old_reachable (k : Fin n) (x : V) : D.simultaneousGraph.Reachable anchor (Sum.inl (k,x)) := by
    by_cases hk:i=k
    · subst k
      have h1 : D.simultaneousGraph.Adj anchor (Sum.inl (j,v)) := Or.inl hne
      have h2 : D.simultaneousGraph.Adj (Sum.inl (j,v)) (Sum.inl (i,x)) := Or.inl hne.symm
      exact h1.reachable.trans h2.reachable
    · exact (show D.simultaneousGraph.Adj anchor (Sum.inl (k,x)) from Or.inl hk).reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨anchor,?_⟩
  intro z
  rcases z with ⟨k,x⟩|a
  · exact old_reachable k x
  · obtain ⟨⟨k,x⟩,hx⟩ := D.simultaneous_neighbor_exists hbit hn a
    exact (old_reachable k x).trans (show D.simultaneousGraph.Adj (Sum.inl (k,x)) (Sum.inr a) from hx).reachable

theorem simultaneous_old_vertex_critical (hvc : VertexCritical J) (hn : 2≤n) :
    VertexCritical (copyJoin (I:=Fin n) J) := by
  obtain ⟨v⟩ := hvc.1
  refine ⟨⟨(⟨0,by omega⟩,v)⟩,?_⟩
  rintro ⟨j,z⟩
  rw [← singleton_removed_old j z,chi_retained_old_exact,target_palette_sum,chi_copyJoin,Fintype.card_fin]
  have h := hvc.2 z
  have hm : n*chi J=(n-1)*chi J+chi J := by
    have hn1 : (n-1)+1=n := Nat.sub_add_cancel (show 1≤n by omega)
    calc
      n*chi J = ((n-1)+1)*chi J := congrArg (fun k : ℕ => k*chi J) hn1.symm
      _ = (n-1)*chi J+chi J := by rw [Nat.add_mul,Nat.one_mul]
  omega

theorem simultaneous_isExtension (hbit : IsExtension J Nbit) (hn : 2≤n) :
    IsExtension (copyJoin (I:=Fin n) J) D.simultaneousNeighborhood := by
  classical
  obtain ⟨c,_⟩ := D.cover (fun _=>false)
  obtain ⟨a⟩ := D.nonempty c
  refine ⟨⟨⟨c,a⟩⟩,D.simultaneous_neighbor_exists hbit hn,
    simultaneous_old_vertex_critical hbit.2.2.1 hn,D.simultaneous_extra_color hbit,?_⟩
  rintro b ⟨j,z⟩ hz
  exact D.simultaneous_incident_loss_two hbit b j z hz

theorem simultaneous_doubleCritical (hbit : IsExtension J Nbit) (hn : 2≤n)
    (htarget : ∀ j : Fin n,∀ x y : V,J.Adj x y → loss J {x,y}=1 →
      ∃ c : C,D.cell c j=none ∧
        chi (deleteVertices (extensionGraph J (D.lineNeighborhood c))
          (joinVertexSet {x,y} (∅:Set (A c))))=chi (deleteVertices J {x,y})) :
    IsDoubleCritical D.simultaneousGraph := by
  classical
  have hvc := hbit.2.2.1
  have hchi := D.simultaneous_extra_color hbit
  rw [chi_copyJoin,Fintype.card_fin] at hchi
  refine ⟨D.simultaneous_connected hbit hn,?_⟩
  rintro (⟨i,x⟩|a) (⟨j,y⟩|b) hadj
  · have hlower := chi_delete_pair_bound D.simultaneousGraph (Sum.inl (i,x)) (Sum.inl (j,y))
    by_cases he:i=j
    · subst j
      have hj : J.Adj x y := hadj.resolve_left (fun h=>h rfl)
      have hx := hvc.2 x
      have hsub : ({x,y}ᶜ:Set V)⊆{x}ᶜ := by
        intro v hv hxv
        have he : v=x := Set.mem_singleton_iff.mp hxv
        exact hv (by simp [he])
      have hmon := chi_induce_mono J hsub
      have hbound := chi_delete_pair_bound J x y
      have hmass : n*chi J=(n-1)*chi J+chi J := by
        have hn1 : (n-1)+1=n := Nat.sub_add_cancel (show 1≤n by omega)
        calc
          n*chi J = ((n-1)+1)*chi J := congrArg (fun k : ℕ => k*chi J) hn1.symm
          _ = (n-1)*chi J+chi J := by rw [Nat.add_mul,Nat.one_mul]
      by_cases h2 : chi (deleteVertices J {x,y})+2=chi J
      · have hu := D.simultaneous_old_deletion_upper (targetDeletedSet i ({x,y}:Set V))
        rw [target_palette_sum,pair_same_removed_all i x y] at hu
        omega
      · have h1 : loss J {x,y}=1 := by
          change chi (deleteVertices J {x,y})≤chi (deleteVertices J {x}) at hmon
          unfold loss
          omega
        obtain ⟨c,hc,hcost⟩ := htarget i x y hj h1
        have hu := D.simultaneous_target_chi_le hbit c i hc {x,y} hcost
        rw [pair_same_removed_all i x y] at hu
        have hsum := loss_add_deleted_chi J ({x,y}:Set V)
        omega
    · have hu := D.simultaneous_old_deletion_upper (crossDeletedSet i j x y)
      rw [pair_cross_removed_all i j he x y] at hu
      have hs := cross_palette_sum (J:=J) hvc i j he x y
      omega
  · have h := D.simultaneous_incident_loss_two hbit b i x hadj
    have he : ({Sum.inl (i,x),Sum.inr b}:Set ((Fin n×V)⊕(Σ c,A c)))=
      {Sum.inr b,Sum.inl (i,x)} := by ext z; simp [or_comm]
    rwa [he]
  · exact D.simultaneous_incident_loss_two hbit a j y hadj
  · exact False.elim hadj

end DoubleCritical.Cube.CellExtensions
end

-- DoubleCritical.SimultaneousSchedule
section
namespace DoubleCritical.Cube

universe u v w
variable {n : ℕ}
variable {I : Type u} [Fintype I] [DecidableEq I]
variable (dir : I→Fin n)

theorem reserve_finite_requests
    (hbound : 2*Fintype.card I<2^(n-1)) :
    ∃ f : I→Word n,∀ s t,s≠t → Disjoint (line (dir s) (f s)) (line (dir t) (f t)) := by
  classical
  have aux (S : Finset I) (hS : 2*S.card<2^(n-1)) :
      ∃ f : I→Word n,∀ s∈S,∀ t∈S,s≠t → Disjoint (line (dir s) (f s)) (line (dir t) (f t)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ _=>false,by simp⟩
    | @insert i S hi ih =>
      have hs : 2*S.card<2^(n-1) := by rw [Finset.card_insert_of_notMem hi] at hS; omega
      obtain ⟨f,hf⟩ := ih hs
      let old : List (LineSpec n) := S.toList.map (fun t=>(dir t,f t))
      have hold : 2*old.length<2^(n-1) := by simpa [old] using hs
      obtain ⟨x,hx⟩ := exists_fresh_line (dir i) old hold
      let g : I→Word n := fun t=>if t=i then x else f t
      have hgi : g i = x := by unfold g; exact ite_eq_left rfl
      have hgOld (t : I) (hti : t≠i) : g t = f t := by unfold g; exact ite_eq_right hti
      refine ⟨g,?_⟩
      intro s hss t htt hne
      rcases Finset.mem_insert.mp hss with hsi|hs
      · subst s
        rcases Finset.mem_insert.mp htt with hti|ht
        · exact (hne hti.symm).elim
        · have hti : t≠i := fun he=>hi (he ▸ ht)
          have hmem : (dir t,f t)∈old := List.mem_map.mpr ⟨t,Finset.mem_toList.mpr ht,rfl⟩
          rw [hgi,hgOld t hti]
          exact hx (dir t,f t) hmem
      · rcases Finset.mem_insert.mp htt with hti|ht
        · subst t
          have hsi : s≠i := fun he=>hi (he ▸ hs)
          have hmem : (dir s,f s)∈old := List.mem_map.mpr ⟨s,Finset.mem_toList.mpr hs,rfl⟩
          rw [hgOld s hsi,hgi]
          exact lineDisjoint_symm (s:=(dir i,x)) (t:=(dir s,f s)) (hx (dir s,f s) hmem)
        · have hsi : s≠i := fun he=>hi (he ▸ hs)
          have hti : t≠i := fun he=>hi (he ▸ ht)
          rw [hgOld s hsi,hgOld t hti]
          exact hf s hs t ht hne
  obtain ⟨f,hf⟩ := aux Finset.univ (by simpa using hbound)
  exact ⟨f,fun s t hne=>hf s (Finset.mem_univ _) t (Finset.mem_univ _) hne⟩

variable {Q : Type u} [Fintype Q] [DecidableEq Q]

structure TargetSchedule (Q : Type u) (n : ℕ) where
  lineWord : Fin n×Q→Word n
  linesDisjoint : ∀ a b,a≠b → Disjoint (line a.1 (lineWord a)) (line b.1 (lineWord b))

theorem target_schedule_exists (n : ℕ) (hbound : 2*n*Fintype.card Q<2^(n-1)) :
    Nonempty (TargetSchedule Q n) := by
  have hc : 2*Fintype.card (Fin n×Q)<2^(n-1) := by
    rw [Fintype.card_prod,Fintype.card_fin,← Nat.mul_assoc]; exact hbound
  obtain ⟨f,hf⟩ := reserve_finite_requests (n:=n) (dir:=Prod.fst) hc
  exact ⟨⟨f,hf⟩⟩

namespace TargetSchedule

variable (S : TargetSchedule Q n)

def outside (x : Word n) : Prop := ∀ a,¬Matches (line a.1 (S.lineWord a)) x

abbrev CellIndex (S : TargetSchedule Q n) := (Fin n×Q)⊕{x : Word n // S.outside x}

noncomputable instance : Fintype (CellIndex S) := by
  classical
  unfold CellIndex
  have : Fintype (Word n) := by unfold Word; infer_instance
  have : Fintype {x : Word n // S.outside x} := Fintype.ofFinite _
  exact Fintype.ofFinite _
noncomputable instance : DecidableEq (CellIndex S) := Classical.decEq _

def scheduledCell (c : CellIndex S) : Cell n :=
    match c with
    | Sum.inl a=>line a.1 (S.lineWord a)
    | Sum.inr x=>point x.val

omit [DecidableEq Q] in
theorem scheduled_cover (x : Word n) : ∃ c : CellIndex S,Matches (S.scheduledCell c) x := by
  classical
  by_cases he : ∃ a,Matches (line a.1 (S.lineWord a)) x
  · obtain ⟨a,ha⟩ := he; exact ⟨Sum.inl a,ha⟩
  · exact ⟨Sum.inr ⟨x,fun a h=>he ⟨a,h⟩⟩,(matches_point_iff x x).mpr rfl⟩

omit [Fintype Q] [DecidableEq Q] in
theorem scheduled_disjoint (c e : CellIndex S) (hne : c≠e) :
    Disjoint (S.scheduledCell c) (S.scheduledCell e) := by
  rcases c with a|x <;> rcases e with b|y
  · exact S.linesDisjoint a b (fun he=>hne (congrArg Sum.inl he))
  · rintro ⟨z,hz,hy⟩
    have he := (matches_point_iff y.val z).mp hy
    exact y.property a (he ▸ hz)
  · rintro ⟨z,hx,hz⟩
    have he := (matches_point_iff x.val z).mp hx
    exact x.property b (he ▸ hz)
  · rintro ⟨z,hx,hy⟩
    have he : x=y := Subtype.ext (((matches_point_iff x.val z).mp hx).symm.trans ((matches_point_iff y.val z).mp hy))
    exact hne (congrArg Sum.inr he)

omit [Fintype Q] [DecidableEq Q] in
theorem scheduled_vary_one (c : CellIndex S) (i j : Fin n)
    (hi : S.scheduledCell c i=none) (hj : S.scheduledCell c j=none) : i=j := by
  cases c with
  | inl a =>
    change line a.1 (S.lineWord a) i=none at hi
    change line a.1 (S.lineWord a) j=none at hj
    by_cases hii:i=a.1
    · by_cases hjj:j=a.1
      · exact hii.trans hjj.symm
      · simp [line,hjj] at hj
    · simp [line,hii] at hi
  | inr x =>
    change some (x.val i)=none at hi
    cases hi

variable {V : Type v} [Fintype V]
variable {Aline : Q→Type w} [∀ q,Fintype (Aline q)]
variable (J : SimpleGraph V) (Nbit : Bool→Set V)
variable (NX : ∀ q,Aline q→Set V)

def scheduledAdded (Aline : Q→Type w) (c : CellIndex S) : Type w :=
    match c with
    | Sum.inl a=>Aline a.2
    | Sum.inr _=>PUnit.{w+1}

noncomputable instance (c : CellIndex S) : Fintype (S.scheduledAdded Aline c) := by
  cases c <;> unfold scheduledAdded <;> infer_instance

def scheduledNeighborhood : ∀ c : CellIndex S,S.scheduledAdded Aline c→Set V
    | Sum.inl b,a=>NX b.2 a
    | Sum.inr _,_=>∅

noncomputable def builtData (hX : ∀ q,IsExtension J (NX q)) :
    CellExtensions J Nbit n (S.scheduledAdded Aline) where
  cell:=S.scheduledCell
  cover:=S.scheduled_cover
  disjoint:=S.scheduled_disjoint
  varyingAtMostOne:=S.scheduled_vary_one
  nonempty:=by
    intro c; cases c with
    | inl a => exact (hX a.2).1
    | inr x => change Nonempty PUnit.{w+1}; exact inferInstance
  lineNeighborhood:=S.scheduledNeighborhood NX
  lineExtension:=by
    intro c i hi
    cases c with
    | inl a=>exact hX a.2
    | inr x=>cases hi
  pointSingleton:=by
    intro c hfixed
    cases c with
    | inl a=>exact (hfixed a.1 (by simp [scheduledCell,line])).elim
    | inr x=>change Subsingleton PUnit.{w+1}; exact inferInstance

variable {J Nbit NX}

omit [Fintype V] [(q : Q) → Fintype (Aline q)] [DecidableEq Q] in
theorem target_line_variation (hX : ∀ q,IsExtension J (NX q)) (i : Fin n) (q : Q) :
    (S.builtData J Nbit NX hX).cell (Sum.inl (i,q)) i=none := by
  simp [builtData,scheduledCell,line]

end TargetSchedule
end DoubleCritical.Cube
end

-- DoubleCritical.SimultaneousExtensionTheorem
section
namespace DoubleCritical.Cube

open scoped BigOperators
open ProductIsolation

universe u v w
variable {Q : Type u} [Fintype Q] [DecidableEq Q]
variable {V : Type v} [Fintype V]
variable {Aline : Q→Type w} [∀ q,Fintype (Aline q)]
variable (J : SimpleGraph V) (X : Q→Set V) (Nbit : Bool→Set V)
variable (NX : ∀ q,Aline q→Set V) (n : ℕ)

theorem simultaneous_extension_theorem (hbit : IsExtension J Nbit)
    (hX : ∀ q,IsExtension J (NX q))
    (hcost : ∀ q,chi (deleteVertices (extensionGraph J (NX q)) (joinVertexSet (X q) (∅:Set (Aline q))))=
      chi (deleteVertices J (X q)))
    (hn : 2≤n) (hbound : 2*n*Fintype.card Q<2^(n-1)) :
    ∃ S : TargetSchedule Q n,
      let D := S.builtData J Nbit NX hX
      IsExtension (copyJoin (I:=Fin n) J) D.simultaneousNeighborhood ∧
      chi D.simultaneousGraph=n*chi J+1 ∧
      (∀ i q,loss D.simultaneousGraph
        (CellExtensions.removedAll (CellExtensions.targetDeletedSet i (X q)) ∅)=loss J (X q)+1) ∧
      ((∀ x y : V,J.Adj x y → loss J {x,y}=1 → ∃ q,X q={x,y}) →
        IsDoubleCritical D.simultaneousGraph) := by
  classical
  obtain ⟨S⟩ := target_schedule_exists (Q:=Q) n hbound
  let D := S.builtData J Nbit NX hX
  have he := D.simultaneous_isExtension hbit hn
  have hchi := D.simultaneous_extra_color hbit
  rw [chi_copyJoin,Fintype.card_fin] at hchi
  refine ⟨S,he,hchi,?_,?_⟩
  · intro i q
    have hc : D.cell (Sum.inl (i,q)) i=none := S.target_line_variation hX i q
    have hx : chi (deleteVertices (extensionGraph J (D.lineNeighborhood (Sum.inl (i,q))))
        (joinVertexSet (X q) (∅:Set (Aline q))))=chi (deleteVertices J (X q)) := hcost q
    have htarget := D.simultaneous_target_exact hbit (Sum.inl (i,q)) i hc (X q) hx
    have hsum := loss_add_deleted_chi D.simultaneousGraph (CellExtensions.removedAll (CellExtensions.targetDeletedSet i (X q)) ∅)
    have hlocal := loss_add_deleted_chi J (X q)
    have hnT : n*chi J=(n-1)*chi J+chi J := by
      have hn1 : (n-1)+1=n := Nat.sub_add_cancel (show 1≤n by omega)
      calc
        n*chi J = ((n-1)+1)*chi J := congrArg (fun k : ℕ => k*chi J) hn1.symm
        _ = (n-1)*chi J+chi J := by rw [Nat.add_mul,Nat.one_mul]
    change loss D.simultaneousGraph (CellExtensions.removedAll (CellExtensions.targetDeletedSet i (X q)) ∅)=loss J (X q)+1
    rw [hchi,htarget,hnT] at hsum
    omega
  · intro hlist
    apply D.simultaneous_doubleCritical hbit hn
    intro i x y ha hl
    obtain ⟨q,hq⟩ := hlist x y ha hl
    refine ⟨Sum.inl (i,q),S.target_line_variation hX i q,?_⟩
    have hx := hcost q
    rw [hq] at hx
    exact hx

end DoubleCritical.Cube
end

-- DoubleCritical.ExplicitBaseHeadline
section
namespace DoubleCritical.Cube.TargetSchedule

open DoubleCritical

universe u v w
variable {Q : Type u} [Fintype Q] [DecidableEq Q]
variable {V : Type v} [Fintype V] [DecidableEq V]
variable {Aline : Q→Type w} [∀ q,Fintype (Aline q)]
variable {n : ℕ} (S : TargetSchedule Q n)

noncomputable def cellWords (c : CellIndex S) : Finset (Word n) := by
  classical
  exact Finset.univ.filter (Matches (S.scheduledCell c))

omit [Fintype Q] [DecidableEq Q] in
theorem cellWords_card_bound (c : CellIndex S) : (S.cellWords c).card≤2 := by
  classical
  cases c with
  | inl a =>
    let T := Finset.univ.image (DoubleCritical.Cube.lineWord a.1 (S.lineWord a))
    have hs : S.cellWords (Sum.inl a)⊆T := by
      intro x hx
      have hm : Matches (line a.1 (S.lineWord a)) x := (Finset.mem_filter.mp hx).2
      exact Finset.mem_image.mpr ⟨x a.1,Finset.mem_univ _,(matches_lineWord a.1 (S.lineWord a) x hm).symm⟩
    have ht : T.card=2 := by
      rw [show T=Finset.univ.image (DoubleCritical.Cube.lineWord a.1 (S.lineWord a)) from rfl,
        Finset.card_image_of_injective _ (lineWord_injective a.1 (S.lineWord a)),Finset.card_univ,Fintype.card_bool]
    exact (Finset.card_le_card hs).trans ht.le
  | inr a =>
    have hs : S.cellWords (Sum.inr a)⊆{a.val} := by
      intro x hx
      exact Finset.mem_singleton.mpr ((matches_point_iff a.val x).mp (Finset.mem_filter.mp hx).2)
    exact (Finset.card_le_card hs).trans (by simp)

omit [DecidableEq Q] in
theorem cellWords_cover (x : Word n) : ∃ c : CellIndex S,x∈S.cellWords c := by
  classical
  obtain ⟨c,hc⟩ := S.scheduled_cover x
  exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩

omit [Fintype V] [DecidableEq V] [(q : Q) → Fintype (Aline q)] [DecidableEq Q] in
theorem scheduled_added_has_other (hn : 2≤n)
    (J : SimpleGraph V) (Nbit : Bool→Set V) (NX : ∀ q,Aline q→Set V)
    (hX : ∀ q,IsExtension J (NX q)) (a : Σ c,S.scheduledAdded Aline c) :
    ∃ b : Σ c,S.scheduledAdded Aline c,a≠b := by
  classical
  have hword : 2<Fintype.card (Word n) := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact (by decide : 2<2^2).trans_le (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨c,hc⟩ := nontrivial_cells_of_cover S.cellWords S.cellWords_card_bound S.cellWords_cover hword a.1
  obtain ⟨b⟩ := (S.builtData J Nbit NX hX).nonempty c
  exact ⟨⟨c,b⟩,fun he=>hc (congrArg Sigma.fst he)⟩

end DoubleCritical.Cube.TargetSchedule

namespace DoubleCritical

open DoubleCritical.Cube ProductIsolation ExplicitConstants

universe u v w
variable {Q : Type u} [Fintype Q] [DecidableEq Q]
variable {V : Type v} [Fintype V] [DecidableEq V]
variable {Aline : Q→Type w} [∀ q,Fintype (Aline q)]

omit [DecidableEq V] in
theorem headline_of_exact_outer_inputs (J : SimpleGraph V)
    (X : Q→Set V) (Nbit : Bool→Set V) (NX : ∀ q,Aline q→Set V)
    (hJ : chi J=R96*t96)
    (hno : ∀ x : V,¬J.IsUniversal x)
    (hbit : IsExtension J Nbit)
    (hX : ∀ q,IsExtension J (NX q))
    (hcost : ∀ q,chi (deleteVertices (extensionGraph J (NX q)) (joinVertexSet (X q) (∅:Set (Aline q))))=
      chi (deleteVertices J (X q)))
    (hcount : Fintype.card Q≤(R96*n96)^2+8)
    (hlist : ∀ x y : V,J.Adj x y → loss J {x,y}=1 → ∃ q,X q={x,y}) :
    MainCounterexampleClaim := by
  classical
  have hw : 2≤w96 := by decide
  have hb : 2*w96*Fintype.card Q<2^(w96-1) := appendixA_line_budget _ hcount
  obtain ⟨S,hExt,hχ,_,hDC⟩ := simultaneous_extension_theorem J X Nbit NX w96 hbit hX hcost hw hb
  let D := S.builtData J Nbit NX hX
  have hbase : chi D.simultaneousGraph=kStar := by
    change chi D.simultaneousGraph=w96*chi J+1 at hχ
    rw [hχ,hJ,← Nat.mul_assoc]
    exact exact_k_star.1
  have hnoNew : ∀ a : Σ c,S.scheduledAdded Aline c,∃ b,a≠b :=
    S.scheduled_added_has_other hw J Nbit NX hX
  have hnoAll : ∀ v,¬D.simultaneousGraph.IsUniversal v :=
    stable_extension_no_universal (copyJoin J) D.simultaneousNeighborhood
      (copyJoin_no_universal J hno) hnoNew
  exact headline_of_explicit_base D.simultaneousGraph (hDC hlist) hbase hnoAll

end DoubleCritical
end

-- DoubleCritical.Explicit96MainCounterexample
section
namespace DoubleCritical

theorem explicit96_main_counterexample : MainCounterexampleClaim := by
  classical
  obtain ⟨V,enumV,J,Q,enumQ,X,Nbit,Aline,enumA,NX,
    hJ,hno,hbit,hX,hcost,hcount,hlist⟩ := SpecialForms.explicit96_edge_outer_inputs
  let _ : Fintype V := enumV
  let _ : Fintype Q := enumQ
  let _ : ∀ q,Fintype (Aline q) := enumA
  exact headline_of_exact_outer_inputs J X Nbit NX hJ hno hbit hX hcost hcount hlist

end DoubleCritical
end

