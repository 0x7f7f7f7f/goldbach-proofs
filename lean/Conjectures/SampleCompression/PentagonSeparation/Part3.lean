import Conjectures.SampleCompression.PentagonSeparation.Part2
import Mathlib.Combinatorics.SetFamily.DualVC
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

-- Sample compression project, local proof sources, adapted for v4.36.

-- SampleCompressionPairOverlap
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

def pairSeedCost (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pairSeedCost r n + 1 + n*r

theorem pairSeedCost_seven (r : ℕ) : pairSeedCost r 7 = 7+21*r := by
  simp [pairSeedCost]
  ring

noncomputable def pairOverlap (g f : X → Bool) (S : Sample X) : Sample X :=
  by classical exact deviations g S ∩ deviations f S

theorem proper_subseed_pair_overlap {H : Set (X → Bool)} {S K0 : Sample X}
    (A : Sample X → X → Bool) (hK0 : K0⊆S)
    (hA : ∀ K⊆S, A K∈H ∧ Fits (A K) K)
    {r : ℕ} (hover : ∀ g∈H, ∀ f∈H, g≠f → Fits g K0 → Fits f K0 →
      (pairOverlap g f S).card≤r) :
    ∃ K : Sample X, K⊆S ∧ K.card≤K0.card+7+21*r ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S := by
  classical
  let L (T : Sample X) : Finset (X → Bool) := {A T}
  let E (g : X → Bool) := deviations g S
  let Invar (K : Sample X) (P : Finset (X → Bool)) : Prop :=
    (∀ g∈P, g∈H ∧ Fits g K0 ∧ ¬ Fits g K) ∧
    (∀ g∈P, ∀ f∈P, g≠f → E g ∩ E f ⊆ K) ∧
    (∀ p∈S, (P.filter (fun g => g p.1≠p.2)).card≤2)
  have memA (K : Sample X) : A K ∈ subseedPool L K :=
    mem_subseedPool_iff.mpr ⟨K,Finset.Subset.rfl,Finset.mem_singleton_self _⟩
  have fresh {K : Sample X} {P : Finset (X → Bool)}
      (hKS : K⊆S) (hP : Invar K P) : A K∉P :=
    fun hg => (hP.1 _ hg).2.2 (hA K hKS).2
  have countExtend {K : Sample X} {P : Finset (X → Bool)}
      (hKS : K⊆S) (hP : Invar K P) :
      ∀ p∈S, ((insert (A K) P).filter (fun g => g p.1≠p.2)).card≤2 := by
    intro p hp
    by_cases hbad : A K p.1≠p.2
    · have hOne : (P.filter (fun g => g p.1≠p.2)).card≤1 := by
        apply Finset.card_le_one.mpr
        intro g hg f hf
        by_contra hne
        obtain ⟨hgP,hgp⟩ := Finset.mem_filter.mp hg
        obtain ⟨hfP,hfp⟩ := Finset.mem_filter.mp hf
        have hpm : p ∈ E g ∩ E f := Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨hp,Ne.symm hgp⟩,
           Finset.mem_filter.mpr ⟨hp,Ne.symm hfp⟩⟩
        exact hbad ((hA K hKS).2 p.1 p.2 (hP.2.1 _ hgP _ hfP hne hpm))
      rw [Finset.filter_insert,ite_eq_left hbad]
      exact (Finset.card_insert_le _ _).trans (by omega)
    · rw [Finset.filter_insert,ite_eq_right hbad]
      exact hP.2.2 p hp
  have build : ∀ n : ℕ, ∃ K : Sample X, K0⊆K ∧ K⊆S ∧
      K.card≤K0.card+pairSeedCost r n ∧
      ((∃ g∈subseedPool L K, Fits g S) ∨
        ∃ P : Finset (X → Bool), P.card=n ∧ P⊆subseedPool L K ∧ Invar K P) := by
    intro n
    induction n with
    | zero =>
      refine ⟨K0,Finset.Subset.rfl,hK0,by simp [pairSeedCost],Or.inr
        ⟨∅,by simp,Finset.empty_subset _,?_⟩⟩
      simp [Invar]
    | succ n ih =>
      obtain ⟨K,h0K,hKS,hKc,hh⟩ := ih
      rcases hh with hex | ⟨P,hPc,hPsub,hP⟩
      · exact ⟨K,h0K,hKS,hKc.trans (by simp [pairSeedCost]; omega),Or.inl hex⟩
      · by_cases hfit : Fits (A K) S
        · exact ⟨K,h0K,hKS,hKc.trans (by simp [pairSeedCost]; omega),
            Or.inl ⟨A K,memA K,hfit⟩⟩
        have hf := hA K hKS
        have hfit0 : Fits (A K) K0 := fun x y hp => hf.2 x y (h0K hp)
        have hnew := fresh hKS hP
        simp only [Fits,not_forall] at hfit
        obtain ⟨x,b,hpS,hbad⟩ := hfit
        let B := P.biUnion (fun g => E g ∩ E (A K))
        let J := insert (x,b) (K ∪ B)
        have hBcard : B.card≤n*r := by
          calc
            _ ≤ ∑ g∈P, (E g ∩ E (A K)).card := Finset.card_biUnion_le
            _ ≤ ∑ _g∈P, r := by
              apply Finset.sum_le_sum
              intro g hg
              have hgH := hP.1 g hg
              exact hover g hgH.1 (A K) hf.1 (fun he => hnew (he ▸ hg)) hgH.2.1 hfit0
            _ = n*r := by simp [hPc]
        have hBS : B⊆S := by
          intro p hp
          obtain ⟨g,_,hpg⟩ := Finset.mem_biUnion.mp hp
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hpg).1).1
        have hKJ : K⊆J := fun p hp => Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
        have hBJ : B⊆J := fun p hp => Finset.mem_insert_of_mem (Finset.mem_union_right _ hp)
        have hJS : J⊆S := Finset.insert_subset_iff.mpr ⟨hpS,Finset.union_subset hKS hBS⟩
        have hJc : J.card≤K0.card+pairSeedCost r (n+1) := by
          calc
            _ ≤ (K∪B).card+1 := Finset.card_insert_le _ _
            _ ≤ K.card+B.card+1 := by have hh := Finset.card_union_le K B; omega
            _ ≤ _ := by simp [pairSeedCost]; omega
        refine ⟨J,h0K.trans hKJ,hJS,hJc,Or.inr
          ⟨insert (A K) P,by rw [Finset.card_insert_of_notMem hnew,hPc],?_,?_⟩⟩
        · intro g hg
          rcases Finset.mem_insert.mp hg with rfl | hg
          · exact subseedPool_mono L hKJ (memA K)
          · exact subseedPool_mono L hKJ (hPsub hg)
        · refine ⟨?_,?_,countExtend hKS hP⟩
          · intro g hg
            rcases Finset.mem_insert.mp hg with rfl | hg
            · exact ⟨hf.1,hfit0,fun h => hbad (h x b (Finset.mem_insert_self _ _))⟩
            · obtain ⟨hgH,hgf0,hgf⟩ := hP.1 _ hg
              exact ⟨hgH,hgf0,fun hh => hgf (fun x y hp => hh x y (hKJ hp))⟩
          · intro g hg f hfm hne p hpm
            rcases Finset.mem_insert.mp hg with rfl | hg
            · rcases Finset.mem_insert.mp hfm with rfl | hfm
              · exact (hne rfl).elim
              · exact hBJ (Finset.mem_biUnion.mpr ⟨f,hfm,by rw [Finset.inter_comm]; exact hpm⟩)
            · rcases Finset.mem_insert.mp hfm with rfl | hfm
              · exact hBJ (Finset.mem_biUnion.mpr ⟨g,hg,hpm⟩)
              · exact hKJ (hP.2.1 _ hg _ hfm hne hpm)
  obtain ⟨K,_,hKS,hKc,hh⟩ := build 7
  refine ⟨K,hKS,by rw [pairSeedCost_seven] at hKc; omega,?_⟩
  rcases hh with ⟨g,hg,hfit⟩ | ⟨P,hPc,hPsub,hP⟩
  · exact weakLaw_of_fitting_row hg hfit
  let Q := insert (A K) P
  have hQc : Q.card=8 := by
    dsimp [Q]
    rw [Finset.card_insert_of_notMem (fresh hKS hP),hPc]
  have hQsub : Q⊆subseedPool L K := Finset.insert_subset_iff.mpr ⟨memA K,hPsub⟩
  refine weakLaw_of_subpool hQsub (Finset.card_pos.mp (by omega)) ?_
  intro p hp
  have hbad := countExtend hKS hP p hp
  have hsum : (Q.filter (fun g => g p.1=p.2)).card +
      (Q.filter (fun g => g p.1≠p.2)).card=Q.card :=
    Finset.card_filter_add_card_filter_not (s := Q) (fun g => g p.1=p.2)
  change (Q.filter (fun g => g p.1≠p.2)).card≤2 at hbad
  omega

end SampleCompression.SeedResearch

-- SampleCompressionLineLikeLearner
namespace SampleCompression.SeedResearch
open SampleCompression.DimensionHalving
universe u
variable {X : Type u}

def PairSupportBound (H : Set (X → Bool)) (r : ℕ) : Prop :=
  ∀ g∈H, ∀ f∈H, g≠f → ∀ B : Finset X,
    (∀ x∈B, g x=true ∧ f x=true) → B.card≤r

theorem pairSupport_vc {H : Set (X → Bool)} {r : ℕ} (hb : PairSupportBound H r) :
    VCAtMost H (r+1) := by
  classical
  intro A hA
  by_contra hbad
  have hpos : 0<A.card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨g,hg,hgt⟩ := hA (fun _ => true)
  obtain ⟨f,hf,hft⟩ := hA (fun y => decide (y≠x))
  have hne : g≠f := by
    intro he
    have h1 := hgt x hx
    have h2 := hft x hx
    rw [he] at h1
    simp at h2
    rw [h1] at h2
    contradiction
  have hc := hb g hg f hf hne (A.erase x) (by
    intro y hy
    obtain ⟨hyx,hyA⟩ := Finset.mem_erase.mp hy
    exact ⟨hgt y hyA,(hft y hyA).trans (decide_eq_true hyx)⟩)
  rw [Finset.card_erase_of_mem hx] at hc
  omega

theorem proper_subseed_pairSupport {H : Set (X → Bool)} {S : Sample X}
    {r : ℕ} (hb : PairSupportBound H r) (hs : Realizable H S)
    (A : Sample X → X → Bool) (hA : ∀ K⊆S, A K∈H ∧ Fits (A K) K) :
    ∃ K : Sample X, K⊆S ∧ K.card≤7+21*r ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hs
  let P := positives S
  have hP : P⊆S := Finset.filter_subset _ _
  have hinj : Set.InjOn Prod.fst (↑S : Set (X × Bool)) := by
    intro p hp q hq he
    apply Prod.ext he
    have h1 := htfit p.1 p.2 hp
    have h2 := htfit q.1 q.2 hq
    exact h1.symm.trans (he.symm ▸ h2)
  by_cases hPc : P.card≤r
  · have hover : ∀ g∈H, ∀ f∈H, g≠f → Fits g P → Fits f P →
        (pairOverlap g f S).card≤r-P.card := by
      intro g hg f hf hne hgP hfP
      let E := pairOverlap g f S
      have hES : E⊆S := by
        intro p hp
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1
      have hPE : P ∪ E ⊆ S := Finset.union_subset hP hES
      have hdis : Disjoint P E := by
        apply Finset.disjoint_left.mpr
        intro p hp he
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2 (hgP p.1 p.2 hp).symm
      have htrue : ∀ x∈(P ∪ E).image Prod.fst, g x=true ∧ f x=true := by
        intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        rcases Finset.mem_union.mp hp with hp | hp
        · have hptrue := (Finset.mem_filter.mp hp).2
          exact ⟨(hgP p.1 p.2 hp).trans hptrue,(hfP p.1 p.2 hp).trans hptrue⟩
        · have ⟨hge,hfe⟩ := Finset.mem_inter.mp hp
          have hgb := (Finset.mem_filter.mp hge).2
          have hfb := (Finset.mem_filter.mp hfe).2
          have hpfalse : p.2=false := by
            cases he : p.2
            · rfl
            · have hpP : p∈P := Finset.mem_filter.mpr ⟨hES hp,he⟩
              exact (hgb (hgP p.1 p.2 hpP).symm).elim
          rw [hpfalse] at hgb hfb
          cases hg' : g p.1 <;> cases hf' : f p.1 <;> simp_all
      have hc := hb g hg f hf hne ((P ∪ E).image Prod.fst) htrue
      rw [Finset.card_image_of_injOn (hinj.mono hPE),Finset.card_union_of_disjoint hdis] at hc
      change E.card≤r-P.card
      omega
    obtain ⟨K,hKS,hKc,hlaw⟩ := proper_subseed_pair_overlap A hP hA hover
    exact ⟨K,hKS,hKc.trans (by omega),hlaw⟩
  · obtain ⟨K,hKP,hKc⟩ := Finset.exists_subset_card_eq (show r+1≤P.card by omega)
    have hKS := hKP.trans hP
    have h := hA K hKS
    have heq : A K=target := by
      by_contra hne
      have hc := hb (A K) h.1 target ht hne (K.image Prod.fst) (by
        intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        have hpt := (Finset.mem_filter.mp (hKP hp)).2
        exact ⟨(h.2 p.1 p.2 hp).trans hpt,(htfit p.1 p.2 (hKS hp)).trans hpt⟩)
      rw [Finset.card_image_of_injOn (hinj.mono hKS),hKc] at hc
      omega
    refine ⟨K,hKS,by omega,weakLaw_of_fitting_row (g:=A K) ?_ ?_⟩
    · exact mem_subseedPool_iff.mpr ⟨K,Finset.Subset.rfl,Finset.mem_singleton_self _⟩
    · rw [heq]
      exact htfit

theorem lineLike_proper_subseed {H : Set (X → Bool)} {S : Sample X}
    (hb : PairSupportBound H 1) (hs : Realizable H S)
    (A : Sample X → X → Bool) (hA : ∀ K⊆S, A K∈H ∧ Fits (A K) K) :
    VCAtMost H 2 ∧ ∃ K : Sample X, K⊆S ∧ K.card≤28 ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S :=
  ⟨pairSupport_vc hb,proper_subseed_pairSupport hb hs A hA⟩

end SampleCompression.SeedResearch

-- SampleCompressionProperEnsemble
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

theorem weakLaw_of_indexed_ensemble {C : Finset (X → Bool)} {S : Sample X}
    {n : ℕ} (hn : 0<n) (g : Fin n → X → Bool) (hmem : ∀ i, g i∈C)
    (hgood : ∀ p∈S, 3*n≤4*(Finset.univ.filter (fun i => g i p.1=p.2)).card) :
    WeakLaw C S := by
  classical
  let w (f : X → Bool) := (Finset.univ.filter (fun i => g i=f)).card
  have htotal : (∑ f∈C,w f)=n := by
    have hh := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n)) C g
    change (∑ f∈C,w f) = (Finset.univ.filter (fun i => g i∈C)).card at hh
    rw [hh]
    have he : Finset.univ.filter (fun i => g i∈C) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun i _ => hmem i)
    rw [he,Finset.card_univ,Fintype.card_fin]
  refine ⟨w,by rw [htotal]; exact hn,?_⟩
  intro p hp
  have he : (∑ f∈C.filter (fun f => f p.1=p.2),w f) =
      (Finset.univ.filter (fun i => g i p.1=p.2)).card := by
    have hh := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n))
      (C.filter (fun f => f p.1=p.2)) g
    change (∑ f∈C.filter (fun f => f p.1=p.2),w f) = _ at hh
    rw [hh]
    congr 1
    ext i
    simp [hmem i]
  rw [htotal,he]
  exact hgood p hp

theorem common_seed_of_ensemble {S : Sample X} (A : Sample X → X → Bool)
    {n s : ℕ} (hn : 0<n) (T : Fin n → Sample X)
    (hT : ∀ i, T i⊆S ∧ (T i).card≤s)
    (hgood : ∀ p∈S, 3*n≤4*(Finset.univ.filter (fun i => A (T i) p.1=p.2)).card) :
    ∃ K : Sample X, K⊆S ∧ K.card≤n*s ∧
      WeakLaw (subseedPool (fun U => {A U}) K) S := by
  classical
  let K := Finset.univ.biUnion T
  have hKS : K⊆S := by
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact (hT i).1 hi
  have hKc : K.card≤n*s := by
    calc
      _ ≤ ∑ i : Fin n, (T i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin n, s := Finset.sum_le_sum (fun i _ => (hT i).2)
      _ = _ := by simp
  refine ⟨K,hKS,hKc,weakLaw_of_indexed_ensemble hn (fun i => A (T i)) ?_ hgood⟩
  intro i
  apply mem_subseedPool_iff.mpr
  exact ⟨T i,fun p hp => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩,Finset.mem_singleton_self _⟩

noncomputable def lossRows [DecidableEq X] (C : Finset (X → Bool)) (S : Sample X) : Finset (Sample X) :=
  by classical exact C.image (fun g => deviations g S)

theorem lossRows_shatter_card [DecidableEq X] {H : Set (X → Bool)} {S : Sample X}
    {C : Finset (X → Bool)} {d : ℕ} (hd : VCAtMost H d) (hs : Realizable H S)
    (hC : ∀ g∈C, g∈H) (B : Sample X)
    (hB : (lossRows C S).Shatters B) : B.card≤d := by
  classical
  obtain ⟨target,_,htfit⟩ := hs
  obtain ⟨E,hE,hBE⟩ := hB.exists_superset
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hE
  have hBS : B⊆S := hBE.trans (Finset.filter_subset _ _)
  have hinj : Set.InjOn Prod.fst (↑B : Set (X × Bool)) := by
    intro p hp q hq he
    apply Prod.ext he
    have h1 := htfit p.1 p.2 (hBS hp)
    have h2 := htfit q.1 q.2 (hBS hq)
    exact h1.symm.trans (he.symm ▸ h2)
  have hsh : Shatters H (B.image Prod.fst) := by
    intro b
    let U := B.filter (fun p => p.2≠b p.1)
    obtain ⟨D,hD,hDU⟩ := hB (Finset.filter_subset _ _ : U⊆B)
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hD
    change B ∩ deviations f S = U at hDU
    refine ⟨f,hC f hf,?_⟩
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    have hiff : p.2≠f p.1 ↔ p.2≠b p.1 := by
      constructor
      · intro hfwrong
        have hh : p ∈ B ∩ deviations f S := Finset.mem_inter.mpr
          ⟨hp,Finset.mem_filter.mpr ⟨hBS hp,hfwrong⟩⟩
        rw [hDU] at hh
        exact (Finset.mem_filter.mp hh).2
      · intro hbwrong
        have hh : p ∈ U := Finset.mem_filter.mpr ⟨hp,hbwrong⟩
        rw [← hDU] at hh
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hh).2).2
    cases h1 : p.2 <;> cases h2 : f p.1 <;> cases h3 : b p.1 <;> simp_all
  have hh := hd _ hsh
  rwa [Finset.card_image_of_injOn hinj] at hh

theorem lossRows_vc [DecidableEq X] {H : Set (X → Bool)} {S : Sample X} {C : Finset (X → Bool)}
    {d : ℕ} (hd : VCAtMost H d) (hs : Realizable H S) (hC : ∀ g∈C, g∈H) :
    (lossRows C S).vcDim≤d := by
  classical
  unfold Finset.vcDim
  apply Finset.sup_le
  intro B hB
  exact lossRows_shatter_card hd hs hC B (Finset.mem_shatterer.mp hB)

theorem lossRows_dual_vc [DecidableEq X] {H : Set (X → Bool)} {S : Sample X} {C : Finset (X → Bool)}
    {d : ℕ} (hd : VCAtMost H d) (hs : Realizable H S) (hC : ∀ g∈C, g∈H) :
    ((lossRows C S).dualFamily S).vcDim≤2^(d+1)-1 := by
  classical
  exact Finset.vcDim_dualFamily_le _ _ (lossRows_vc hd hs hC)

end SampleCompression.SeedResearch

-- SampleCompressionWeightedTraceTests
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

noncomputable def listCorrect (g : X → Bool) (L : List (X × Bool)) : ℕ :=
  by classical exact (L.filter (fun p => g p.1 = p.2)).length

noncomputable def listWeight (g : X → Bool) (L : List (X × Bool)) : ℕ :=
  2^(listCorrect g L)

noncomputable def listTotal (C : Finset (X → Bool)) (L : List (X × Bool)) : ℕ :=
  ∑ g ∈ C, listWeight g L

lemma listWeight_cons (g : X → Bool) (L : List (X × Bool)) (p : X × Bool) :
    listWeight g (p::L) = listWeight g L +
      (if g p.1 = p.2 then listWeight g L else 0) := by
  classical
  by_cases h : g p.1 = p.2
  · have he : listCorrect g (p::L) = listCorrect g L+1 := by
      simp [listCorrect,h]
    rw [listWeight,he,Nat.pow_succ,ite_eq_left h,listWeight]
    omega
  · have he : listCorrect g (p::L) = listCorrect g L := by
      simp [listCorrect,h]
    simp [listWeight,he,h]

lemma listTotal_cons (C : Finset (X → Bool)) (L : List (X × Bool)) (p : X × Bool) :
    listTotal C (p::L) = listTotal C L +
      ∑ g ∈ C.filter (fun g => g p.1 = p.2), listWeight g L := by
  classical
  unfold listTotal
  simp only [listWeight_cons,Finset.sum_add_distrib,Finset.sum_filter]

lemma listTotal_pos {C : Finset (X → Bool)} (hC : C.Nonempty) (L : List (X×Bool)) :
    0 < listTotal C L := by
  classical
  obtain ⟨g,hg⟩ := hC
  have hp : 0 < listWeight g L := Nat.pow_pos (by decide)
  have hle : listWeight g L ≤ listTotal C L :=
    Finset.single_le_sum (f := fun g => listWeight g L) (fun _ _ => Nat.zero_le _) hg
  exact hp.trans_le hle

lemma dual_weight_budget {n c M W : ℕ} (hc : 7*n ≤ 8*c)
    (hw : 2^c ≤ W) (hW : 4^n*W ≤ 7^n*M) : 2^n ≤ M^16 := by
  have h1 : 2^(2*n+c) ≤ 7^n*M := by
    rw [Nat.pow_add,Nat.pow_mul]
    exact (Nat.mul_le_mul_left _ hw).trans hW
  have h2 := Nat.pow_le_pow_left h1 8
  have h3 : 2^(23*n) ≤ (7^8)^n*M^8 := by
    calc
      2^(23*n) ≤ 2^((2*n+c)*8) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^(2*n+c))^8 := by rw [Nat.pow_mul]
      _ ≤ (7^n*M)^8 := h2
      _ = (7^8)^n*M^8 := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm n 8,Nat.pow_mul]
  have h4 := Nat.pow_le_pow_left h3 2
  have h5 : (2*(7^8)^2)^n ≤ ((2^23)^2)^n :=
    Nat.pow_le_pow_left (by norm_num) _
  have h6 : 2^n * (7^8)^(n*2) ≤ (7^8)^(n*2)*M^16 := by
    calc
      2^n * (7^8)^(n*2) = (2*(7^8)^2)^n := by rw [Nat.mul_pow,← Nat.pow_mul (7^8) 2 n,Nat.mul_comm 2 n]
      _ ≤ ((2^23)^2)^n := h5
      _ = (2^(23*n))^2 := by
        rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul]
        congr 1
        omega
      _ ≤ ((7^8)^n*M^8)^2 := h4
      _ = (7^8)^(n*2)*M^16 := by rw [Nat.mul_pow,← Nat.pow_mul (7^8) n 2,← Nat.pow_mul M 8 2]
  rw [Nat.mul_comm (2^n)] at h6
  exact Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos (by decide))

theorem weakLaw_failure_short_list {C : Finset (X → Bool)} {S : Sample X} {t : ℕ}
    (hC : C.Nonempty) (hc : C.card ≤ 2^t) (hn : ¬ WeakLaw C S) :
    ∃ L : List (X×Bool), L.length = 16*(t+1) ∧ (∀ p ∈ L, p ∈ S) ∧
      ∀ g ∈ C, 8*listCorrect g L < 7*L.length := by
  classical
  have step (L : List (X×Bool)) : ∃ p ∈ S, 4*listTotal C (p::L) ≤ 7*listTotal C L := by
    have hbad : ∃ p ∈ S, 4*(∑ g ∈ C.filter (fun g => g p.1 = p.2), listWeight g L) <
        3*listTotal C L := by
      by_contra h
      push Not at h
      exact hn ⟨fun g => listWeight g L,listTotal_pos hC L, h⟩
    obtain ⟨p,hp,hb⟩ := hbad
    refine ⟨p,hp,?_⟩
    rw [listTotal_cons]
    omega
  have build (n : ℕ) : ∃ L : List (X×Bool), L.length = n ∧ (∀ p ∈ L, p ∈ S) ∧
      4^n*listTotal C L ≤ 7^n*C.card := by
    induction n with
    | zero => exact ⟨[],rfl,by simp,by simp [listTotal,listWeight,listCorrect]⟩
    | succ n ih =>
      obtain ⟨L,hL,hLS,hW⟩ := ih
      obtain ⟨p,hp,hstep⟩ := step L
      refine ⟨p::L,by simp [hL],?_ ,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hp
        · exact hLS z hz
      · calc
          4^(n+1)*listTotal C (p::L) = 4^n*(4*listTotal C (p::L)) := by rw [Nat.pow_succ,Nat.mul_assoc]
          _ ≤ 4^n*(7*listTotal C L) := Nat.mul_le_mul_left _ hstep
          _ = 7*(4^n*listTotal C L) := by ring
          _ ≤ 7*(7^n*C.card) := Nat.mul_le_mul_left _ hW
          _ = 7^(n+1)*C.card := by rw [Nat.pow_succ]; ring
  let n := 16*(t+1)
  obtain ⟨L,hL,hLS,hW⟩ := build n
  refine ⟨L,hL,hLS,?_⟩
  intro g hg
  by_contra hh
  have hgc : 7*n ≤ 8*listCorrect g L := by omega
  have hw : 2^(listCorrect g L) ≤ listTotal C L :=
    Finset.single_le_sum (f := fun g => listWeight g L) (fun _ _ => Nat.zero_le _) hg
  have hb := dual_weight_budget hgc hw hW
  have hpow : 2^n ≤ 2^(16*t) := calc
    _ ≤ C.card^16 := hb
    _ ≤ (2^t)^16 := Nat.pow_le_pow_left hc 16
    _ = _ := by rw [← Nat.pow_mul,Nat.mul_comm t 16]
  have hlen := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  dsimp [n] at hlen
  omega

theorem weakLaw_of_bounded_weighted_tests {C : Finset (X → Bool)} {S : Sample X} {t : ℕ}
    (hc : C.card ≤ 2^t)
    (h : ∀ L : List (X×Bool), L.length ≤ 16*(t+1) → (∀ p ∈ L, p ∈ S) →
      ∃ g ∈ C, 7*L.length ≤ 8*listCorrect g L) :
    WeakLaw C S := by
  classical
  have hC : C.Nonempty := by
    obtain ⟨g,hg,_⟩ := h [] (by simp) (by simp)
    exact ⟨g,hg⟩
  by_contra hn
  obtain ⟨L,hL,hLS,hbad⟩ := weakLaw_failure_short_list hC hc hn
  obtain ⟨g,hg,hgc⟩ := h L hL.le hLS
  exact (not_lt_of_ge hgc) (hbad g hg)

def FiniteWeightedTraceTests : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d →
      ∃ pool : Sample X → Finset (X → Bool), IsTraceSystem H pool ∧
        ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ A*d ∧
          ∀ L : List (X×Bool), L.length ≤ 16*(A*d+1) → (∀ p ∈ L, p ∈ S) →
            ∃ g ∈ pool K, 7*L.length ≤ 8*listCorrect g L

theorem selectable_trace_of_weighted_tests (h : FiniteWeightedTraceTests.{u}) :
    FiniteSelectableWeakTrace.{u} := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A,?_⟩
  intro X hX H d hpos hd
  obtain ⟨pool,hpool,hcover⟩ := hA X hX H d hpos hd
  refine ⟨pool,hpool,?_⟩
  intro S hS
  obtain ⟨K,hK,hKc,htest⟩ := hcover S hS
  have hc := (trace_system_card hpool K).trans (Nat.pow_le_pow_right (by decide) hKc)
  exact ⟨K,hK,hKc,weakLaw_of_bounded_weighted_tests hc htest⟩

theorem linear_of_weighted_trace_tests (h : FiniteWeightedTraceTests.{u}) :
    LinearSampleCompression.{u} :=
  linear_of_finite_selectable_trace (selectable_trace_of_weighted_tests h)

end SampleCompression.SeedResearch

-- SampleCompressionStrongLaw
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

def StrongLaw (C : Finset (X → Bool)) (S : Sample X) : Prop :=
  ∃ w : (X → Bool) → ℕ, 0 < ∑ g∈C,w g ∧
    ∀ p∈S, 7*(∑ g∈C,w g) ≤ 8*(∑ g∈C.filter (fun g => g p.1=p.2),w g)

lemma strong_weight_budget {n c M W : ℕ} (hc : 15*n≤16*c)
    (hw : 2^c≤W) (hW : 8^n*W≤15^n*M) : 2^n≤M^64 := by
  have h1 : 2^(3*n+c)≤15^n*M := by
    rw [Nat.pow_add,Nat.pow_mul]
    exact (Nat.mul_le_mul_left _ hw).trans hW
  have h2 := Nat.pow_le_pow_left h1 16
  have h3 : 2^(63*n)≤(15^16)^n*M^16 := by
    calc
      _ ≤ 2^((3*n+c)*16) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^(3*n+c))^16 := by rw [Nat.pow_mul]
      _ ≤ (15^n*M)^16 := h2
      _ = (15^16)^n*M^16 := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm n 16,Nat.pow_mul]
  have h4 := Nat.pow_le_pow_left h3 4
  have h5 : (2*(15^16)^4)^n≤((2^63)^4)^n :=
    Nat.pow_le_pow_left (by norm_num) _
  have h6 : 2^n*(15^16)^(n*4)≤(15^16)^(n*4)*M^64 := by
    calc
      2^n*(15^16)^(n*4) = (2*(15^16)^4)^n := by
        rw [Nat.mul_pow]
        congr 1
        calc
          (15^16)^(n*4) = (15^16)^(4*n) := by rw [Nat.mul_comm n 4]
          _ = ((15^16)^4)^n := Nat.pow_mul _ _ _
      _ ≤ ((2^63)^4)^n := h5
      _ = (2^(63*n))^4 := by
        rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul]
        congr 1
        omega
      _ ≤ ((15^16)^n*M^16)^4 := h4
      _ = (15^16)^(n*4)*M^64 := by
        rw [Nat.mul_pow,← Nat.pow_mul (15^16) n 4,← Nat.pow_mul M 16 4]
  rw [Nat.mul_comm (2^n)] at h6
  exact Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos (by decide))

theorem strongLaw_of_weighted_tests {C : Finset (X → Bool)} {S : Sample X}
    {t : ℕ} (hc : C.card≤2^t)
    (h : ∀ L : List (X × Bool), (∀ p∈L, p∈S) →
      ∃ g∈C, 15*L.length≤16*listCorrect g L) : StrongLaw C S := by
  classical
  obtain ⟨g,hg,_⟩ := h [] (by simp)
  have hC : C.Nonempty := ⟨g,hg⟩
  by_contra hn
  have step (L : List (X × Bool)) : ∃ p∈S, 8*listTotal C (p::L)≤15*listTotal C L := by
    have hbad : ∃ p∈S, 8*(∑ g∈C.filter (fun g => g p.1=p.2),listWeight g L)<7*listTotal C L := by
      by_contra hneg
      push Not at hneg
      exact hn ⟨fun g => listWeight g L,listTotal_pos hC L,hneg⟩
    obtain ⟨p,hp,hb⟩ := hbad
    refine ⟨p,hp,?_⟩
    rw [listTotal_cons]
    omega
  have build (n : ℕ) : ∃ L : List (X × Bool), L.length=n ∧
      (∀ p∈L, p∈S) ∧ 8^n*listTotal C L≤15^n*C.card := by
    induction n with
    | zero => exact ⟨[],rfl,by simp,by simp [listTotal,listWeight,listCorrect]⟩
    | succ n ih =>
      obtain ⟨L,hL,hLS,hW⟩ := ih
      obtain ⟨p,hp,hstep⟩ := step L
      refine ⟨p::L,by simp [hL],?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hp
        · exact hLS z hz
      · calc
          8^(n+1)*listTotal C (p::L) = 8^n*(8*listTotal C (p::L)) := by rw [Nat.pow_succ,Nat.mul_assoc]
          _ ≤ 8^n*(15*listTotal C L) := Nat.mul_le_mul_left _ hstep
          _ = 15*(8^n*listTotal C L) := by ring
          _ ≤ 15*(15^n*C.card) := Nat.mul_le_mul_left _ hW
          _ = 15^(n+1)*C.card := by rw [Nat.pow_succ]; ring
  let n := 64*(t+1)
  obtain ⟨L,hL,hLS,hW⟩ := build n
  obtain ⟨f,hf,hgood⟩ := h L hLS
  rw [hL] at hgood
  have hw : 2^(listCorrect f L)≤listTotal C L :=
    Finset.single_le_sum (f := fun g => listWeight g L) (fun _ _ => Nat.zero_le _) hf
  have hpow : 2^n≤2^(64*t) := calc
    _ ≤ C.card^64 := strong_weight_budget hgood hw hW
    _ ≤ (2^t)^64 := Nat.pow_le_pow_left hc 64
    _ = _ := by rw [← Nat.pow_mul,Nat.mul_comm t 64]
  have hlen := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpow
  dsimp [n] at hlen
  omega

theorem weakLaw_of_concentrated_strongLaw {C F P : Finset (X → Bool)} {S : Sample X}
    (w : (X → Bool) → ℕ) (hw : 0<∑ g∈C,w g)
    (hstrong : ∀ p∈S, 7*(∑ g∈C,w g)≤8*(∑ g∈C.filter (fun g => g p.1=p.2),w g))
    (hFC : F⊆C) (hFP : F⊆P)
    (hhalf : (∑ g∈C,w g)≤2*(∑ g∈F,w g)) : WeakLaw P S := by
  classical
  let v (g : X → Bool) := if g∈F then w g else 0
  have hsum (D : Finset (X → Bool)) : (∑ g∈D,v g)=∑ g∈D∩F,w g := by
    simp [v]
  have htotal : (∑ g∈P,v g)=∑ g∈F,w g := by rw [hsum,Finset.inter_eq_right.mpr hFP]
  refine ⟨v,by rw [htotal]; omega,?_⟩
  intro p hp
  have hbadC : 8*(∑ g∈C.filter (fun g => g p.1≠p.2),w g)≤∑ g∈C,w g := by
    have hh := Finset.sum_filter_add_sum_filter_not C (fun g => g p.1=p.2) w
    have hh' : (∑ g∈C.filter (fun g => g p.1=p.2),w g)+
        (∑ g∈C.filter (fun g => g p.1≠p.2),w g)=∑ g∈C,w g := hh
    have hs := hstrong p hp
    omega
  have hbadF : (∑ g∈F.filter (fun g => g p.1≠p.2),w g)≤
      ∑ g∈C.filter (fun g => g p.1≠p.2),w g :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hFC) (fun _ _ _ => Nat.zero_le _)
  have hgoodF : 3*(∑ g∈F,w g)≤4*(∑ g∈F.filter (fun g => g p.1=p.2),w g) := by
    have hh : (∑ g∈F.filter (fun g => g p.1=p.2),w g)+
        (∑ g∈F.filter (fun g => g p.1≠p.2),w g)=∑ g∈F,w g :=
      Finset.sum_filter_add_sum_filter_not F (fun g => g p.1=p.2) w
    omega
  rw [htotal,hsum]
  have he : P.filter (fun g => g p.1=p.2) ∩ F = F.filter (fun g => g p.1=p.2) := by
    ext g
    simp only [Finset.mem_inter,Finset.mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hFP h.1,h.2⟩,h.1⟩⟩
  rw [he]
  exact hgoodF

theorem common_seed_of_concentration {S : Sample X} (A : Sample X → X → Bool)
    {C F : Finset (X → Bool)} {m s : ℕ} (hFC : F⊆C) (hm : F.card≤m)
    (htrain : ∀ g∈F, ∃ T⊆S, T.card≤s ∧ A T=g)
    (w : (X → Bool) → ℕ) (hw : 0<∑ g∈C,w g)
    (hstrong : ∀ p∈S, 7*(∑ g∈C,w g)≤8*(∑ g∈C.filter (fun g => g p.1=p.2),w g))
    (hhalf : (∑ g∈C,w g)≤2*(∑ g∈F,w g)) :
    ∃ K : Sample X, K⊆S ∧ K.card≤m*s ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S := by
  classical
  let T (g : ↑F) := Classical.choose (htrain g.val g.property)
  have hT (g : ↑F) : T g⊆S ∧ (T g).card≤s ∧ A (T g)=g.val :=
    Classical.choose_spec (htrain g.val g.property)
  let K := F.attach.biUnion T
  have hKS : K⊆S := by
    intro p hp
    obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hp
    exact (hT g).1 hg
  have hKc : K.card≤m*s := by
    calc
      _ ≤ ∑ g∈F.attach,(T g).card := Finset.card_biUnion_le
      _ ≤ ∑ _g∈F.attach,s := Finset.sum_le_sum (fun g _ => (hT g).2.1)
      _ = F.card*s := by simp
      _ ≤ m*s := Nat.mul_le_mul_right _ hm
  have hFP : F⊆subseedPool (fun U => {A U}) K := by
    intro f hf
    let g : ↑F := ⟨f,hf⟩
    apply mem_subseedPool_iff.mpr
    refine ⟨T g,fun p hp => Finset.mem_biUnion.mpr ⟨g,Finset.mem_attach _ _,hp⟩,?_⟩
    exact Finset.mem_singleton.mpr (hT g).2.2.symm
  exact ⟨K,hKS,hKc,weakLaw_of_concentrated_strongLaw w hw hstrong hFC hFP hhalf⟩

end SampleCompression.SeedResearch

-- SampleCompressionSmallPool
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

theorem weakLaw_small_pool_iff {C : Finset (X → Bool)} {S : Sample X}
    (hc : C.card ≤ 4) :
    WeakLaw C S ↔
      (∃ g ∈ C, Fits g S) ∨
      (C.card = 4 ∧ ∀ p ∈ S, (C.filter (fun g => g p.1 ≠ p.2)).card ≤ 1) := by
  classical
  constructor
  · intro h
    by_cases hfit : ∃ g ∈ C, Fits g S
    · exact Or.inl hfit
    · right
      obtain ⟨w,hw,hwp⟩ := h
      let W := ∑ g ∈ C, w g
      have hW : 0 < W := hw
      have badBound (p : X × Bool) (hp : p ∈ S) :
          4*(∑ g ∈ C.filter (fun g => g p.1 ≠ p.2), w g) ≤ W := by
        have hs : (∑ g ∈ C.filter (fun g => g p.1 = p.2), w g) +
            (∑ g ∈ C.filter (fun g => g p.1 ≠ p.2), w g) = W :=
          Finset.sum_filter_add_sum_filter_not C (fun g => g p.1 = p.2) w
        have hh : 3*W ≤ 4*(∑ g ∈ C.filter (fun g => g p.1 = p.2), w g) := hwp p hp
        omega
      have hrow (g : X → Bool) (hg : g ∈ C) : 4*w g ≤ W := by
        have hnot : ¬ Fits g S := fun h => hfit ⟨g,hg,h⟩
        simp only [Fits,not_forall] at hnot
        obtain ⟨x,y,hp,hbad⟩ := hnot
        have hm : g ∈ C.filter (fun a => a x ≠ y) := Finset.mem_filter.mpr ⟨hg,hbad⟩
        have hs : w g ≤ ∑ a ∈ C.filter (fun a => a x ≠ y), w a :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
        exact (Nat.mul_le_mul_left 4 hs).trans (badBound (x,y) hp)
      have hsum : 4*W ≤ C.card*W := by
        calc
          4*W = ∑ g ∈ C, 4*w g := by rw [Finset.mul_sum]
          _ ≤ ∑ _g ∈ C, W := Finset.sum_le_sum hrow
          _ = _ := by simp
      have hcard : C.card = 4 := by
        have hle : 4 ≤ C.card := Nat.le_of_mul_le_mul_right hsum hW
        omega
      have hEqual (g : X → Bool) (hg : g ∈ C) : 4*w g = W := by
        by_contra hn
        have hlt : 4*w g < W := lt_of_le_of_ne (hrow g hg) hn
        have hs : (∑ g ∈ C, 4*w g) < ∑ _g ∈ C, W :=
          Finset.sum_lt_sum hrow ⟨g,hg,hlt⟩
        rw [← Finset.mul_sum] at hs
        have he : (∑ _g ∈ C, W) = 4*W := by simp [hcard]
        rw [he] at hs
        exact (lt_irrefl _ hs)
      refine ⟨hcard,?_⟩
      intro p hp
      let B := C.filter (fun g => g p.1 ≠ p.2)
      have hs : B.card*W ≤ W := calc
        B.card*W = ∑ _g ∈ B, W := by simp
        _ = ∑ g ∈ B, 4*w g := by
          apply Finset.sum_congr rfl
          intro g hg
          exact (hEqual g (Finset.mem_filter.mp hg).1).symm
        _ = 4*(∑ g ∈ B,w g) := by rw [Finset.mul_sum]
        _ ≤ W := badBound p hp
      exact Nat.le_of_mul_le_mul_right (by simpa using hs) hW
  · intro h
    rcases h with ⟨g,hg,hfit⟩ | ⟨hcard,hbad⟩
    · exact weakLaw_of_fitting_row hg hfit
    · have hne : C.Nonempty := Finset.card_pos.mp (by omega)
      apply weakLaw_of_subpool (P := C) Finset.Subset.rfl hne
      intro p hp
      have hs : (C.filter (fun g => g p.1 = p.2)).card+
          (C.filter (fun g => g p.1 ≠ p.2)).card = C.card :=
        Finset.card_filter_add_card_filter_not (s := C) (fun g => g p.1 = p.2)
      have hb := hbad p hp
      omega

theorem weakLaw_two_pool_iff {C : Finset (X → Bool)} {S : Sample X}
    (hc : C.card ≤ 2) : WeakLaw C S ↔ ∃ g ∈ C, Fits g S := by
  rw [weakLaw_small_pool_iff (hc.trans (by decide))]
  constructor
  · rintro (h | ⟨hc4,_⟩)
    · exact h
    · omega
  · exact Or.inl

theorem singleton_key_weak_iff {H : Set (X → Bool)}
    {pool : Sample X → Finset (X → Bool)} (hpool : IsTraceSystem H pool)
    {K S : Sample X} (hK : K.card ≤ 1) :
    WeakLaw (pool K) S ↔ ∃ g ∈ pool K, Fits g S := by
  apply weakLaw_two_pool_iff
  exact (trace_system_card hpool K).trans ((Nat.pow_le_pow_right (by decide) hK).trans_eq (by decide))

theorem two_key_weak_iff {H : Set (X → Bool)}
    {pool : Sample X → Finset (X → Bool)} (hpool : IsTraceSystem H pool)
    {K S : Sample X} (hK : K.card ≤ 2) :
    WeakLaw (pool K) S ↔
      (∃ g ∈ pool K, Fits g S) ∨
      ((pool K).card = 4 ∧ ∀ p ∈ S, ((pool K).filter (fun g => g p.1 ≠ p.2)).card ≤ 1) := by
  apply weakLaw_small_pool_iff
  exact (trace_system_card hpool K).trans ((Nat.pow_le_pow_right (by decide) hK).trans_eq (by decide))

end SampleCompression.SeedResearch

-- SampleCompressionSmallBudgetObstruction
namespace SampleCompression.SeedResearch.SmallObstruction

def rowBits (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 3 | 1 => 4 | 2 => 9 | 3 => 10 | 4 => 12 | _ => 15

def hardRow (i : Fin 6) (x : Fin 4) : Bool := (rowBits i).testBit x.val
def hardClass : Set (Fin 4 → Bool) := Set.range hardRow

def hardSample (m y : Nat) : Sample (Fin 4) :=
  Finset.univ.filter fun p => m.testBit p.1.val = true ∧ p.2 = y.testBit p.1.val

def hardFitCode (i : Fin 6) (m y : Nat) : Bool :=
  (List.finRange 4).all fun x => (!m.testBit x.val) || (hardRow i x == y.testBit x.val)

lemma hardFit_iff (i : Fin 6) (m y : Nat) :
    Fits (hardRow i) (hardSample m y) ↔ hardFitCode i m y = true := by
  classical
  unfold hardFitCode
  constructor
  · intro hf
    apply List.all_eq_true.mpr
    intro x hx
    cases hm : m.testBit x.val
    · simp
    · have hmem : (x,y.testBit x.val) ∈ hardSample m y := by simp [hardSample,hm]
      have hh := hf x _ hmem
      simp [hh]
  · intro hb x b hp
    obtain ⟨_,hm,hy⟩ := Finset.mem_filter.mp hp
    have h := List.all_eq_true.mp hb x (by simp)
    simp [hm] at h
    exact h.trans hy.symm

def hardKeys : List (Option (Fin 4 × Bool)) :=
  none :: (List.finRange 4).flatMap (fun x => [some (x,false),some (x,true)])

def keySample : Option (Fin 4 × Bool) → Sample (Fin 4)
  | none => ∅
  | some p => {p}

def keyAllowed (k : Option (Fin 4 × Bool)) (m y : Nat) : Bool :=
  match k with
  | none => true
  | some p => m.testBit p.1.val && (p.2 == y.testBit p.1.val)

def rowTrace (k : Option (Fin 4 × Bool)) (i : Fin 6) : Bool :=
  match k with
  | none => false
  | some p => hardRow i p.1

structure SmallAtom where
  key : Option (Fin 4 × Bool)
  trace : Bool
  row : Fin 6
  deriving DecidableEq, Repr

def hardClause (m y : Nat) : List SmallAtom :=
  (hardKeys.filter fun k => keyAllowed k m y).flatMap fun k =>
    ((List.finRange 6).filter fun i => hardFitCode i m y).map
      fun i => ⟨k,rowTrace k i,i⟩

def hardHolds (pool : Sample (Fin 4) → Finset (Fin 4 → Bool)) (a : SmallAtom) : Prop :=
  rowTrace a.key a.row = a.trace ∧ hardRow a.row ∈ pool (keySample a.key)

lemma hardRow_inj : Function.Injective hardRow := by
  decide

lemma same_cell_unique (pool : Sample (Fin 4) → Finset (Fin 4 → Bool))
    (hpool : IsTraceSystem hardClass pool) {a b : SmallAtom}
    (ha : hardHolds pool a) (hb : hardHolds pool b)
    (hk : a.key = b.key) (ht : a.trace = b.trace) : a.row = b.row := by
  classical
  have htrace : rowTrace a.key a.row = rowTrace a.key b.row := by
    rw [ha.1,ht,hk,hb.1]
  have he : correctPoints (hardRow a.row) (keySample a.key) =
      correctPoints (hardRow b.row) (keySample a.key) := by
    apply trace_agree_of_point_agree
    intro p hp
    cases hh : a.key with
    | none => simp [hh,keySample] at hp
    | some q =>
      have hpq : p=q := by simpa [hh,keySample] using hp
      subst p
      simpa [hh,rowTrace] using htrace
  exact hardRow_inj ((hpool (keySample a.key)).2.2 ha.2 (hk ▸ hb.2) he)

lemma hardKeys_complete (k : Option (Fin 4 × Bool)) : k ∈ hardKeys := by
  cases k with
  | none => simp [hardKeys]
  | some p =>
    obtain ⟨x,b⟩ := p
    cases b <;> simp [hardKeys,List.mem_flatMap]

lemma small_key_of_subset {K : Sample (Fin 4)} {m y : Nat}
    (hK : K ⊆ hardSample m y) (hk : K.card ≤ 1) :
    ∃ k, keySample k = K ∧ keyAllowed k m y = true := by
  classical
  by_cases h0 : K.Nonempty
  · obtain ⟨p,hp⟩ := h0
    have he : K = {p} := by
      ext q
      constructor
      · intro hq
        exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hk q hq p hp)
      · intro hq
        exact (Finset.mem_singleton.mp hq).symm ▸ hp
    obtain ⟨_,hm,hy⟩ := Finset.mem_filter.mp (hK hp)
    exact ⟨some p,he.symm,by simp [keyAllowed,hm,hy]⟩
  · exact ⟨none,(Finset.not_nonempty_iff_eq_empty.mp h0).symm,rfl⟩

lemma hardClause_sound (pool : Sample (Fin 4) → Finset (Fin 4 → Bool))
    (hpool : IsTraceSystem hardClass pool)
    (hcover : ∀ S, Realizable hardClass S → ∃ K : Sample (Fin 4),
      K ⊆ S ∧ K.card ≤ 1 ∧ WeakLaw (pool K) S)
    (m y : Nat) (hreal : (List.finRange 6).any (fun i => hardFitCode i m y) = true) :
    ∃ a ∈ hardClause m y, hardHolds pool a := by
  classical
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hreal
  have hS : Realizable hardClass (hardSample m y) :=
    ⟨hardRow i,⟨i,rfl⟩,(hardFit_iff i m y).mpr hi⟩
  obtain ⟨K,hK,hKc,hlaw⟩ := hcover _ hS
  obtain ⟨g,hg,hfit⟩ := (singleton_key_weak_iff hpool hKc).mp hlaw
  obtain ⟨j,rfl⟩ := (hpool K).1 hg
  obtain ⟨k,hk,hka⟩ := small_key_of_subset hK hKc
  let a : SmallAtom := ⟨k,rowTrace k j,j⟩
  have hcode := (hardFit_iff j m y).mp hfit
  refine ⟨a,?_,⟨rfl,?_⟩⟩
  · unfold hardClause
    apply List.mem_flatMap.mpr
    refine ⟨k,List.mem_filter.mpr ⟨hardKeys_complete k,hka⟩,?_⟩
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨by simp,hcode⟩,rfl⟩
  · rw [hk]
    exact hg

def atomViable (path : List SmallAtom) (a : SmallAtom) : Bool :=
  path.all fun b => decide (a.key ≠ b.key ∨ a.trace ≠ b.trace ∨ a.row = b.row)

inductive ProofTree where
  | node (m y : Nat) (children : List (SmallAtom × ProofTree))

def verifyTree : Nat → List SmallAtom → ProofTree → Bool
  | 0, _, _ => false
  | n+1, path, .node m y children =>
    ((List.finRange 6).any (fun i => hardFitCode i m y)) &&
    decide ((children.map Prod.fst).toFinset =
      ((hardClause m y).filter (atomViable path)).toFinset) &&
    children.all (fun a => verifyTree n (a.1::path) a.2)

lemma atomViable_of_holds {pool : Sample (Fin 4) → Finset (Fin 4 → Bool)}
    (hpool : IsTraceSystem hardClass pool) {path : List SmallAtom}
    (hpath : ∀ b ∈ path, hardHolds pool b) {a : SmallAtom}
    (ha : hardHolds pool a) : atomViable path a = true := by
  apply List.all_eq_true.mpr
  intro b hb
  apply decide_eq_true
  by_cases hk : a.key = b.key
  · by_cases ht : a.trace = b.trace
    · exact Or.inr (Or.inr (same_cell_unique pool hpool ha (hpath b hb) hk ht))
    · exact Or.inr (Or.inl ht)
  · exact Or.inl hk

theorem verifyTree_sound (pool : Sample (Fin 4) → Finset (Fin 4 → Bool))
    (hpool : IsTraceSystem hardClass pool)
    (hcover : ∀ S, Realizable hardClass S → ∃ K : Sample (Fin 4),
      K ⊆ S ∧ K.card ≤ 1 ∧ WeakLaw (pool K) S) :
    ∀ n path t, (∀ a ∈ path, hardHolds pool a) → verifyTree n path t = true → False := by
  classical
  intro n
  induction n with
  | zero => intros; simp [verifyTree] at *
  | succ n ih =>
    intro path t hpath hcheck
    cases t with
    | node m y ch =>
      simp only [verifyTree,Bool.and_eq_true,decide_eq_true_eq] at hcheck
      obtain ⟨⟨hreal,hbranches⟩,hcheck⟩ := hcheck
      obtain ⟨a,ha,hholds⟩ := hardClause_sound pool hpool hcover m y hreal
      have hv := atomViable_of_holds hpool hpath hholds
      have ham : a ∈ ((hardClause m y).filter (atomViable path)).toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ha,hv⟩)
      rw [← hbranches] at ham
      obtain ⟨b,hb,he⟩ := List.mem_map.mp (List.mem_toFinset.mp ham)
      have hbcheck := List.all_eq_true.mp hcheck b hb
      apply ih (b.1::path) b.2
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact he.symm ▸ hholds
        · exact hpath z hz
      · exact hbcheck

def hardTree : ProofTree :=
  .node 3 1 [((SmallAtom.mk none false 2), .node 3 2 [((SmallAtom.mk (some (0, false)) false 3), .node 9 0 [((SmallAtom.mk (some (3, false)) false 1), .node 9 1 [((SmallAtom.mk (some (0, true)) true 0), .node 5 5 [((SmallAtom.mk (some (2, true)) true 5), .node 5 4 [])])])]), ((SmallAtom.mk (some (1, true)) true 3), .node 6 6 [((SmallAtom.mk (some (2, true)) true 5), .node 10 2 [((SmallAtom.mk (some (3, false)) false 0), .node 12 4 [])])])]), ((SmallAtom.mk (some (0, true)) true 2), .node 5 5 [((SmallAtom.mk none false 5), .node 9 1 [((SmallAtom.mk (some (3, false)) false 0), .node 9 0 [((SmallAtom.mk (some (0, false)) false 1), .node 3 2 [((SmallAtom.mk (some (1, true)) true 3), .node 5 0 [((SmallAtom.mk (some (2, false)) false 3), .node 7 3 [])])])])]), ((SmallAtom.mk (some (2, true)) true 5), .node 9 1 [((SmallAtom.mk none false 0), .node 12 4 [((SmallAtom.mk (some (3, false)) false 1), .node 3 2 [((SmallAtom.mk (some (0, false)) false 3), .node 5 4 []), ((SmallAtom.mk (some (1, true)) true 3), .node 11 11 [((SmallAtom.mk (some (3, true)) true 5), .node 13 12 [((SmallAtom.mk (some (0, false)) false 4), .node 5 0 [((SmallAtom.mk (some (2, false)) false 3), .node 6 0 [((SmallAtom.mk (some (1, false)) false 2), .node 6 4 [])])])])])])]), ((SmallAtom.mk (some (3, false)) false 0), .node 12 4 [((SmallAtom.mk none false 1), .node 3 2 [((SmallAtom.mk (some (0, false)) false 3), .node 13 12 [((SmallAtom.mk (some (3, true)) true 4), .node 11 11 [((SmallAtom.mk (some (1, true)) true 5), .node 7 3 [((SmallAtom.mk (some (2, false)) false 0), .node 12 8 [])])])]), ((SmallAtom.mk (some (1, true)) true 3), .node 3 3 [])])])])]), ((SmallAtom.mk (some (1, false)) false 2), .node 10 0 [((SmallAtom.mk none false 1), .node 3 2 [((SmallAtom.mk (some (0, false)) false 3), .node 11 8 [((SmallAtom.mk (some (3, true)) true 4), .node 5 5 [((SmallAtom.mk (some (0, true)) true 5), .node 9 1 [((SmallAtom.mk (some (3, false)) false 0), .node 13 9 [((SmallAtom.mk (some (2, false)) false 2), .node 7 3 [((SmallAtom.mk (some (1, true)) true 0), .node 10 10 [])])])]), ((SmallAtom.mk (some (2, true)) true 5), .node 9 1 [((SmallAtom.mk (some (0, true)) true 0), .node 9 9 []), ((SmallAtom.mk (some (3, false)) false 0), .node 9 9 [((SmallAtom.mk (some (0, true)) true 2), .node 11 11 [((SmallAtom.mk (some (1, true)) true 5), .node 7 3 [((SmallAtom.mk (some (2, false)) false 0), .node 12 8 [])])]), ((SmallAtom.mk (some (0, true)) true 5), .node 13 9 [((SmallAtom.mk (some (2, false)) false 2), .node 7 3 [((SmallAtom.mk (some (1, true)) true 0), .node 10 10 [])])])])])])]), ((SmallAtom.mk (some (1, true)) true 3), .node 6 6 [((SmallAtom.mk (some (2, true)) true 5), .node 10 2 [((SmallAtom.mk (some (3, false)) false 0), .node 14 12 [((SmallAtom.mk (some (3, true)) true 4), .node 11 11 [((SmallAtom.mk (some (0, true)) true 5), .node 7 3 [((SmallAtom.mk (some (2, false)) false 0), .node 12 8 [])])])])])])]), ((SmallAtom.mk (some (3, false)) false 1), .node 9 1 [((SmallAtom.mk none false 0), .node 3 0 [((SmallAtom.mk (some (0, false)) false 1), .node 3 2 [((SmallAtom.mk (some (1, true)) true 3), .node 5 0 [((SmallAtom.mk (some (2, false)) false 3), .node 6 6 [((SmallAtom.mk (some (2, true)) true 5), .node 6 4 [])])])]), ((SmallAtom.mk (some (0, false)) false 4), .node 3 2 [((SmallAtom.mk (some (1, true)) true 3), .node 5 0 [((SmallAtom.mk (some (2, false)) false 3), .node 6 6 [((SmallAtom.mk (some (2, true)) true 5), .node 6 4 [])])])])]), ((SmallAtom.mk (some (0, true)) true 0), .node 5 5 [((SmallAtom.mk none false 5), .node 10 2 [((SmallAtom.mk (some (1, true)) true 0), .node 3 2 [((SmallAtom.mk (some (0, false)) false 3), .node 3 0 [])])]), ((SmallAtom.mk (some (2, true)) true 5), .node 6 4 [((SmallAtom.mk none false 1), .node 10 2 [((SmallAtom.mk (some (1, true)) true 0), .node 3 2 [((SmallAtom.mk (some (0, false)) false 3), .node 11 8 [((SmallAtom.mk (some (3, true)) true 4), .node 9 9 [])])])]), ((SmallAtom.mk none false 4), .node 10 2 [((SmallAtom.mk (some (1, true)) true 0), .node 3 2 [((SmallAtom.mk (some (0, false)) false 3), .node 11 11 [((SmallAtom.mk (some (3, true)) true 5), .node 12 0 [((SmallAtom.mk (some (2, false)) false 0), .node 12 8 [])])])])])])])])])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem hardTree_verified : verifyTree 20 [] hardTree = true := by
  decide

theorem hardClass_no_one_seed : ¬ SelectableWeakTrace hardClass 1 := by
  rintro ⟨pool,hpool,hcover⟩
  exact verifyTree_sound pool hpool hcover 20 [] hardTree (by simp) hardTree_verified

theorem shatter_card_lower {X : Type} {C : Finset (X → Bool)} {A : Finset X}
    (hA : Shatters (↑C : Set (X → Bool)) A) : 2^A.card ≤ C.card := by
  classical
  have hloc (b : A → Bool) : ∃ g ∈ C, ∀ x : A, g x.val = b x := by
    obtain ⟨g,hg,hfit⟩ := hA (fun x => if hx : x ∈ A then b ⟨x,hx⟩ else false)
    exact ⟨g,hg,fun x => by simpa only [dite_eq_left x.property] using hfit x x.property⟩
  choose f hf hfit using hloc
  have hinj : Function.Injective f := by
    intro a b he
    funext x
    exact (hfit a x).symm.trans ((congrArg (fun g => g x.val) he).trans (hfit b x))
  have hcard : Fintype.card (A → Bool) ≤ C.card := by
    simpa only [Finset.card_univ] using
      (Finset.card_le_card_of_injOn f (s := (Finset.univ : Finset (A → Bool)))
        (fun g _ => hf g) hinj.injOn)
  simpa using hcard

theorem hardClass_vc_two : VCAtMost hardClass 2 := by
  classical
  let C := Finset.univ.image hardRow
  have he : (↑C : Set (Fin 4 → Bool)) = hardClass := by ext g; simp [C,hardClass]
  have hC : C.card ≤ 6 := Finset.card_image_le.trans_eq (by decide)
  intro A hA
  have hpow := shatter_card_lower (he.symm ▸ hA)
  have hle : 2^A.card ≤ 6 := hpow.trans hC
  by_contra hn
  have hcontra : 2^3 ≤ 2^A.card := Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ A.card)
  omega

end SampleCompression.SeedResearch.SmallObstruction

-- SampleCompressionMassObstruction
namespace SampleCompression.SeedResearch
abbrev MassIndex (n : ℕ) := Fin n × Bool
abbrev MassPoint (n s : ℕ) := {W : Finset (MassIndex n) // W.card≤s}

def massFlip {n : ℕ} (i : MassIndex n) : MassIndex n := (i.1,!i.2)
theorem massFlip_involutive {n : ℕ} (i : MassIndex n) : massFlip (massFlip i)=i := by
  rcases i with ⟨i,b⟩
  cases b <;> rfl
theorem massFlip_ne {n : ℕ} (i : MassIndex n) : massFlip i≠i := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [massFlip]

def massRow {n s : ℕ} (i : MassIndex n) (x : MassPoint n s) : Bool :=
  decide (i∈x.val)

def massClass (n s : ℕ) : Set (MassPoint n s → Bool) :=
  Set.range (fun j : Option (MassIndex n) => match j with
    | none => fun _ => false
    | some i => massRow i)

def massNeg (n s : ℕ) : Sample (MassPoint n s) :=
  Finset.univ.image (fun x => (x,false))

def massSingleton {n s : ℕ} (hs : 0<s) (i : MassIndex n) : MassPoint n s :=
  ⟨{i},by simp; omega⟩

theorem massClass_vc {n s d : ℕ} (hd : 2*n+1≤2^d) : VCAtMost (massClass n s) d := by
  classical
  let C := Finset.univ.image (fun j : Option (MassIndex n) => match j with
    | none => fun _ : MassPoint n s => false
    | some i => massRow i)
  have he : (↑C : Set (MassPoint n s → Bool))=massClass n s := by ext g; simp [C,massClass]
  have hc : C.card≤2*n+1 := Finset.card_image_le.trans_eq (by simp [Nat.mul_comm])
  intro B hB
  have hp := SmallObstruction.shatter_card_lower (he.symm ▸ hB)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hp.trans (hc.trans hd))

lemma massUnused_exists {n s r : ℕ} (hr : r*s<2*n)
    (T : Sample (MassPoint n s)) (hT : T.card≤r) :
    ∃ i : MassIndex n, ∀ p∈T, i∉p.1.val := by
  classical
  let U := T.biUnion (fun p => p.1.val)
  have hc : U.card≤r*s := by
    calc
      _ ≤ ∑ p∈T,p.1.val.card := Finset.card_biUnion_le
      _ ≤ ∑ _p∈T,s := Finset.sum_le_sum (fun p _ => p.1.property)
      _ = T.card*s := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hT
  have hex : ∃ i : MassIndex n, i∉U := by
    by_contra hn
    push Not at hn
    have hh := Finset.card_le_card (show Finset.univ⊆U from fun i _ => hn i)
    simp at hh
    omega
  obtain ⟨i,hi⟩ := hex
  exact ⟨i,fun p hp hm => hi (Finset.mem_biUnion.mpr ⟨p,hp,hm⟩)⟩

noncomputable def massLearner {n s r : ℕ} (hs : 0<s) (hr : r*s<2*n)
    (T : Sample (MassPoint n s)) : MassPoint n s → Bool := by
  classical
  exact if h : T⊆massNeg n s ∧ T.card≤r then
    if h1 : ∃ j : MassIndex n, T={(massSingleton hs j,false)} then
      massRow (massFlip (Classical.choose h1))
    else massRow (Classical.choose (massUnused_exists hr T h.2))
  else if hreal : Realizable (massClass n s) T then Classical.choose hreal
    else fun _ => false

theorem massLearner_small {n s r : ℕ} (hs : 0<s) (hr : r*s<2*n)
    (T : Sample (MassPoint n s)) (hneg : T⊆massNeg n s) (hT : T.card≤r) :
    ∃ i : MassIndex n, massLearner hs hr T=massRow i ∧ Fits (massRow i) T := by
  classical
  unfold massLearner
  rw [dite_eq_left (And.intro hneg hT)]
  split
  · rename_i h1
    let j := Classical.choose h1
    have he : T={(massSingleton hs j,false)} := Classical.choose_spec h1
    refine ⟨massFlip j,rfl,?_⟩
    intro x b hp
    rw [he] at hp
    have hp' := Finset.mem_singleton.mp hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp'
    simp [massRow,massSingleton,massFlip_ne j]
  · let i := Classical.choose (massUnused_exists hr T hT)
    have hu := Classical.choose_spec (massUnused_exists hr T hT)
    refine ⟨i,rfl,?_⟩
    intro x b hp
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp (hneg hp)
    have hb : b=false := (Prod.mk.inj he).2.symm
    have hnot : i∉x.val := hu (x,b) hp
    simp [massRow,hnot,hb]

theorem massLearner_proper {n s r : ℕ} (hs : 0<s) (hr : r*s<2*n)
    (T : Sample (MassPoint n s)) (hreal : Realizable (massClass n s) T) :
    massLearner hs hr T ∈ massClass n s ∧ Fits (massLearner hs hr T) T := by
  by_cases h : T⊆massNeg n s ∧ T.card≤r
  · obtain ⟨i,he,hf⟩ := massLearner_small hs hr T h.1 h.2
    rw [he]
    exact ⟨⟨some i,rfl⟩,hf⟩
  · unfold massLearner
    rw [dite_eq_right h,dite_eq_left hreal]
    exact Classical.choose_spec hreal

theorem massLearner_reachable {n s r : ℕ} (hs : 0<s) (hr : r*s<2*n) (hr0 : 0<r)
    (i : MassIndex n) :
    ∃ T : Sample (MassPoint n s), T⊆massNeg n s ∧ T.card=1 ∧
      massLearner hs hr T=massRow i := by
  classical
  let T : Sample (MassPoint n s) := {(massSingleton hs (massFlip i),false)}
  have hT : T⊆massNeg n s := by
    apply Finset.singleton_subset_iff.mpr
    exact Finset.mem_image.mpr ⟨massSingleton hs (massFlip i),Finset.mem_univ _,rfl⟩
  have hc : T.card=1 := by simp [T]
  have h1 : ∃ j : MassIndex n, T={(massSingleton hs j,false)} := ⟨massFlip i,rfl⟩
  refine ⟨T,hT,hc,?_⟩
  unfold massLearner
  rw [dite_eq_left (show T⊆massNeg n s ∧ T.card≤r from ⟨hT,by omega⟩),dite_eq_left h1]
  have he := Classical.choose_spec h1
  have hj : Classical.choose h1 = massFlip i := by
    have hEq : massSingleton hs (massFlip i)=massSingleton hs (Classical.choose h1) := by
      have hh : (massSingleton hs (massFlip i),false) = (massSingleton hs (Classical.choose h1),false) :=
        Finset.singleton_inj.mp he
      exact (Prod.mk.inj hh).1
    exact (Finset.singleton_inj.mp (congrArg Subtype.val hEq)).symm
  rw [hj,massFlip_involutive]

theorem massRows_strong {n s : ℕ} (hs : 0<s) (hn : 0<n) (hlarge : 8*s≤2*n) :
    StrongLaw (Finset.univ.image (@massRow n s)) (massNeg n s) := by
  classical
  let C := Finset.univ.image (@massRow n s)
  have hinj : Function.Injective (@massRow n s) := by
    intro i j he
    by_contra hne
    have h := congrArg (fun f : MassPoint n s → Bool => f (massSingleton hs i)) he
    simp [massRow,massSingleton,Ne.symm hne] at h
  have hc : C.card=2*n := by
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm]
  refine ⟨fun _ => 1,by simp [C,hc]; omega,?_⟩
  intro p hp
  have hb : p.2=false := by
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp hp
    exact (Prod.mk.inj he).2.symm
  have hsub : C.filter (fun g => g p.1≠p.2) ⊆ p.1.val.image (@massRow n s) := by
    intro g hg
    obtain ⟨hgC,hbad⟩ := Finset.mem_filter.mp hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hgC
    exact Finset.mem_image.mpr ⟨i,by simpa [massRow,hb] using hbad,rfl⟩
  have hbad : (C.filter (fun g => g p.1≠p.2)).card≤s :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans p.1.property)
  have hsum : (C.filter (fun g => g p.1=p.2)).card +
      (C.filter (fun g => g p.1≠p.2)).card=C.card :=
    Finset.card_filter_add_card_filter_not (s := C) (fun g => g p.1=p.2)
  change 7*(∑ g∈C, (1:ℕ))≤8*(∑ g∈C.filter (fun g => g p.1=p.2),(1:ℕ))
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one]
  omega

theorem no_small_mass_ensemble {n s r : ℕ} (hs : 0<s) (hr : r*s<2*n)
    {F : Finset (MassPoint n s → Bool)} (hF : F.card≤s)
    (htrain : ∀ g∈F, ∃ T⊆massNeg n s, T.card≤r ∧ massLearner hs hr T=g) :
    ¬ WeakOn F (massNeg n s) := by
  classical
  have hrow (g : ↑F) : ∃ i : MassIndex n, g.val=massRow i := by
    obtain ⟨T,hT,hTc,hg⟩ := htrain g.val g.property
    obtain ⟨i,he,_⟩ := massLearner_small hs hr T hT hTc
    exact ⟨i,hg.symm.trans he⟩
  let idx (g : ↑F) := Classical.choose (hrow g)
  let W := F.attach.image idx
  have hW : W.card≤s := Finset.card_image_le.trans (by simpa using hF)
  let x : MassPoint n s := ⟨W,hW⟩
  have hp : (x,false)∈massNeg n s := Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  apply no_weakOn_of_two_errors hp hp
  intro g hg
  left
  let a : ↑F := ⟨g,hg⟩
  have he : g=massRow (idx a) := Classical.choose_spec (hrow a)
  have hmem : idx a∈W := Finset.mem_image.mpr ⟨a,Finset.mem_attach _ _,rfl⟩
  rw [he]
  simp [massRow,x,hmem]

theorem mass_support_barrier {n s r d : ℕ}
    (hn : 0<n) (hs : 0<s) (hr0 : 0<r) (hr : r*s<2*n)
    (hlarge : 8*s≤2*n) (hd : 2*n+1≤2^d) :
    ∃ A : Sample (MassPoint n s) → MassPoint n s → Bool,
      VCAtMost (massClass n s) d ∧
      (∀ T, Realizable (massClass n s) T → A T∈massClass n s ∧ Fits (A T) T) ∧
      StrongLaw (Finset.univ.image (@massRow n s)) (massNeg n s) ∧
      (∀ g∈Finset.univ.image (@massRow n s), ∃ T⊆massNeg n s, T.card=1 ∧ A T=g) ∧
      ∀ F : Finset (MassPoint n s → Bool), F.card≤s →
        (∀ g∈F, ∃ T⊆massNeg n s, T.card≤r ∧ A T=g) →
        ¬ WeakOn F (massNeg n s) := by
  classical
  refine ⟨massLearner hs hr,massClass_vc hd,massLearner_proper hs hr,
    massRows_strong hs hn hlarge,?_,?_⟩
  · intro g hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    exact massLearner_reachable hs hr hr0 i
  · intro F hF htrain
    exact no_small_mass_ensemble hs hr hF htrain

theorem exponential_mass_support_barrier (k : ℕ) (hk : 2≤k) :
    let n := 2^(2*k)
    let s := 2^k
    let d := 2*k+2
    ∃ A : Sample (MassPoint n s) → MassPoint n s → Bool,
      VCAtMost (massClass n s) d ∧
      (∀ T, Realizable (massClass n s) T → A T∈massClass n s ∧ Fits (A T) T) ∧
      StrongLaw (Finset.univ.image (@massRow n s)) (massNeg n s) ∧
      (∀ g∈Finset.univ.image (@massRow n s), ∃ T⊆massNeg n s, T.card=1 ∧ A T=g) ∧
      ∀ F : Finset (MassPoint n s → Bool), F.card≤s →
        (∀ g∈F, ∃ T⊆massNeg n s, T.card≤s ∧ A T=g) →
        ¬ WeakOn F (massNeg n s) := by
  classical
  dsimp only
  have hn : 0<2^(2*k) := Nat.pow_pos (by decide)
  have hs : 0<2^k := Nat.pow_pos (by decide)
  have hss : (2^k)*(2^k)=2^(2*k) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hs4 : (4:ℕ)≤2^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
  have hr : (2^k)*(2^k)<2*(2^(2*k)) := by rw [hss]; omega
  have hlarge : 8*(2^k)≤2*(2^(2*k)) := by
    have hh := Nat.mul_le_mul_right (2^k) hs4
    rw [hss] at hh
    omega
  have hd : 2*(2^(2*k))+1≤2^(2*k+2) := by rw [Nat.pow_add]; omega
  exact mass_support_barrier hn hs hs hr hlarge hd

end SampleCompression.SeedResearch

-- SampleCompressionPriorLaw
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial SampleCompression.SideInformation
universe u v
variable {X : Type u}

theorem finite_variational_three {α : Type v} (C : Finset α)
    (p q : α → ℝ) (a : α → ℕ)
    (hp : ∀ g∈C, 0≤p g) (hq : ∀ g∈C, 0≤q g)
    (hp1 : ∑ g∈C,p g = 1) (hq1 : ∑ g∈C,q g = 1)
    (hsupp : ∀ g∈C, 0<q g → 0<p g) :
    Real.log 3*(∑ g∈C,q g * (a g : ℝ)) -
      (∑ g∈C,q g * Real.log (q g / p g)) ≤
        Real.log (∑ g∈C,p g * (3:ℝ)^(a g)) := by
  classical
  let Z := ∑ g∈C,p g * (3:ℝ)^(a g)
  have hZ1 : 1≤Z := by
    rw [← hp1]
    apply Finset.sum_le_sum
    intro g hg
    have hh : 1≤(3:ℝ)^(a g) := one_le_pow₀ (by norm_num)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (hp g hg)
  have hZ : 0<Z := by linarith
  have hpoint (g : α) (hg : g∈C) :
      q g * (Real.log 3*(a g : ℝ)-Real.log (q g/p g)-Real.log Z) ≤
        p g*(3:ℝ)^(a g)/Z-q g := by
    by_cases hpos : 0<q g
    · have hp' := hsupp g hg hpos
      have hpow : 0<(3:ℝ)^(a g) := by positivity
      have hratio : 0<(p g*(3:ℝ)^(a g))/(q g*Z) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hratio
      calc
        _ = q g * Real.log ((p g*(3:ℝ)^(a g))/(q g*Z)) := by
          rw [Real.log_div (mul_ne_zero hp'.ne' hpow.ne') (mul_ne_zero hpos.ne' hZ.ne'),
            Real.log_mul hp'.ne' hpow.ne',Real.log_mul hpos.ne' hZ.ne',
            Real.log_pow,Real.log_div hpos.ne' hp'.ne']
          ring
        _ ≤ q g * ((p g*(3:ℝ)^(a g))/(q g*Z)-1) :=
          mul_le_mul_of_nonneg_left hlog hpos.le
        _ = _ := by field_simp
    · have hzero : q g=0 := le_antisymm (le_of_not_gt hpos) (hq g hg)
      rw [hzero]
      simp only [zero_mul,sub_zero]
      exact div_nonneg (mul_nonneg (hp g hg) (by positivity)) hZ.le
  have hsum := Finset.sum_le_sum (s := C) (fun g hg => hpoint g hg)
  have hleft :
      (∑ g∈C,q g * (Real.log 3*(a g : ℝ)-Real.log (q g/p g)-Real.log Z)) =
        Real.log 3*(∑ g∈C,q g*(a g : ℝ)) -
          (∑ g∈C,q g*Real.log (q g/p g)) - Real.log Z := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hq1,one_mul]
    rw [Finset.mul_sum]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    ring
  have hright : (∑ g∈C,(p g*(3:ℝ)^(a g)/Z-q g))=0 := by
    rw [Finset.sum_sub_distrib,hq1]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    change Z*Z⁻¹-1=0
    rw [← div_eq_mul_inv,div_self hZ.ne',sub_self]
  rw [hleft,hright] at hsum
  exact sub_nonpos.mp hsum

noncomputable def priorWeight (p : (X → Bool) → ℝ) (g : X → Bool) (T : Sample X) : ℝ :=
  p g * (3:ℝ)^(correctPoints g T).card

noncomputable def priorTotal (C : Finset (X → Bool)) (p : (X → Bool) → ℝ) (T : Sample X) : ℝ :=
  ∑ g∈C,priorWeight p g T

noncomputable def priorVotes (C : Finset (X → Bool)) (p : (X → Bool) → ℝ)
    (T : Sample X) (x : X) (b : Bool) : ℝ :=
  by classical exact ∑ g∈C.filter (fun g => g x=b),priorWeight p g T

noncomputable def priorMajority (C : Finset (X → Bool)) (p : (X → Bool) → ℝ)
    (T : Sample X) (x : X) : Bool :=
  by classical exact decide (priorVotes C p T x false≤priorVotes C p T x true)

lemma priorVotes_sum (C : Finset (X → Bool)) (p : (X → Bool) → ℝ)
    (T : Sample X) (x : X) :
    priorVotes C p T x false + priorVotes C p T x true = priorTotal C p T := by
  classical
  have he : C.filter (fun g => ¬ g x=false)=C.filter (fun g => g x=true) := by
    ext g
    cases h : g x <;> simp [h]
  have h := Finset.sum_filter_add_sum_filter_not C (fun g => g x=false) (fun g => priorWeight p g T)
  rw [he] at h
  exact h

lemma priorTotal_insert (C : Finset (X → Bool)) (p : (X → Bool) → ℝ) (T : Sample X)
    (x : X) (b : Bool) [DecidableEq (X × Bool)] (hn : (x,b)∉T) :
    priorTotal C p (insert (x,b) T)=priorTotal C p T+2*priorVotes C p T x b := by
  classical
  have he (g : X → Bool) : priorWeight p g (insert (x,b) T) =
      priorWeight p g T+(if g x=b then 2*priorWeight p g T else 0) := by
    by_cases h : g x=b
    · have hc : correctPoints g (insert (x,b) T)=insert (x,b) (correctPoints g T) := by
        unfold correctPoints
        rw [Finset.filter_insert,ite_eq_left h]
      have hnot : (x,b)∉correctPoints g T := fun hp => hn (Finset.mem_filter.mp hp).1
      rw [priorWeight,hc,Finset.card_insert_of_notMem hnot,pow_succ,
        ite_eq_left h,priorWeight]
      ring
    · have hc : correctPoints g (insert (x,b) T)=correctPoints g T := by
        unfold correctPoints
        rw [Finset.filter_insert,ite_eq_right h]
      simp [priorWeight,hc,h]
  unfold priorTotal priorVotes
  simp only [he,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : g x=b <;> simp [h]

lemma prior_mistake (C : Finset (X → Bool)) (p : (X → Bool) → ℝ) (T : Sample X)
    (x : X) (b : Bool) [DecidableEq (X × Bool)] (hn : (x,b)∉T)
    (hm : priorMajority C p T x≠b) :
    priorTotal C p (insert (x,b) T)≤2*priorTotal C p T := by
  rw [priorTotal_insert C p T x b hn]
  have hsum := priorVotes_sum C p T x
  cases b <;> simp [priorMajority] at hm <;> linarith

lemma prior_extend [DecidableEq X] (C : Finset (X → Bool)) (p : (X → Bool) → ℝ)
    (S : Sample X) (n : ℕ) (T : Sample X) (hTS : T⊆S) (hn : S.card-T.card≤n)
    (hW : priorTotal C p T≤(2:ℝ)^T.card) :
    ∃ U : Sample X, U⊆S ∧ Fits (priorMajority C p U) (S \ U) ∧
      priorTotal C p U≤(2:ℝ)^U.card := by
  classical
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases hf : Fits (priorMajority C p T) (S \ T)
    · exact ⟨T,hTS,hf,hW⟩
    · simp only [Fits,not_forall] at hf
      obtain ⟨x,b,hp,he⟩ := hf
      obtain ⟨hpS,hpT⟩ := Finset.mem_sdiff.mp hp
      let T' := insert (x,b) T
      have hT' : T'⊆S := Finset.insert_subset_iff.mpr ⟨hpS,hTS⟩
      have hcard : T'.card=T.card+1 := Finset.card_insert_of_notMem hpT
      have hlt : S.card-T'.card<n := by
        have hh := Finset.card_le_card hT'
        omega
      have hmist := prior_mistake C p T x b hpT he
      have hW' : priorTotal C p T'≤(2:ℝ)^T'.card := calc
        _ ≤ 2*priorTotal C p T := hmist
        _ ≤ 2*(2:ℝ)^T.card := mul_le_mul_of_nonneg_left hW (by norm_num)
        _ = _ := by rw [hcard,pow_succ,mul_comm]
      exact ih _ hlt T' hT' le_rfl hW'

def PriorWeakLaw (C : Finset (X → Bool)) (S : Sample X) (p : (X → Bool) → ℝ)
    (B : ℕ) : Prop :=
  (∀ g∈C,0≤p g) ∧ (∑ g∈C,p g)=1 ∧
    ∃ q : (X → Bool) → ℝ, (∀ g∈C,0≤q g) ∧ (∑ g∈C,q g)=1 ∧
      (∀ g∈C,0<q g → 0<p g) ∧
      (∀ z∈S, 3≤4*(∑ g∈C.filter (fun g => g z.1=z.2),q g)) ∧
      (∑ g∈C,q g*Real.log (q g/p g))≤(B:ℝ)*Real.log 2

lemma prior_count_expectation {C : Finset (X → Bool)} {S T : Sample X}
    (q : (X → Bool) → ℝ) (hTS : T⊆S)
    (hgood : ∀ z∈S,3≤4*(∑ g∈C.filter (fun g => g z.1=z.2),q g)) :
    3*(T.card:ℝ)≤4*(∑ g∈C,q g*((correctPoints g T).card:ℝ)) := by
  classical
  have he : (∑ z∈T, ∑ g∈C.filter (fun g => g z.1=z.2),q g) =
      ∑ g∈C,q g*((correctPoints g T).card:ℝ) := by
    calc
      _ = ∑ z∈T,∑ g∈C,if g z.1=z.2 then q g else 0 := by simp only [Finset.sum_filter]
      _ = ∑ g∈C,∑ z∈T,if g z.1=z.2 then q g else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        rw [← Finset.sum_filter]
        simp [correctPoints,mul_comm]
  calc
    _ = ∑ _z∈T,(3:ℝ) := by simp [mul_comm]
    _ ≤ ∑ z∈T,4*(∑ g∈C.filter (fun g => g z.1=z.2),q g) :=
      Finset.sum_le_sum (fun z hz => hgood z (hTS hz))
    _ = _ := by rw [← Finset.mul_sum,he]

theorem prior_count_bound {C : Finset (X → Bool)} {S T : Sample X}
    {p : (X → Bool) → ℝ} {B : ℕ} (h : PriorWeakLaw C S p B)
    (hTS : T⊆S) (hW : priorTotal C p T≤(2:ℝ)^T.card) : T.card≤6*B := by
  classical
  obtain ⟨hp,hp1,q,hq,hq1,hsupp,hgood,hkl⟩ := h
  have hZ : 0<priorTotal C p T := by
    have h1 : 1≤priorTotal C p T := by
      unfold priorTotal priorWeight
      rw [← hp1]
      apply Finset.sum_le_sum
      intro g hg
      have hh : 1≤(3:ℝ)^(correctPoints g T).card := one_le_pow₀ (by norm_num)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (hp g hg)
    linarith
  have hv := finite_variational_three C p q (fun g => (correctPoints g T).card) hp hq hp1 hq1 hsupp
  change _≤Real.log (priorTotal C p T) at hv
  have hl := Real.log_le_log hZ hW
  rw [Real.log_pow] at hl
  have he := prior_count_expectation q hTS hgood
  have hl3 : 0≤Real.log 3 := Real.log_nonneg (by norm_num)
  have he' := mul_le_mul_of_nonneg_left he hl3
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hratio := Real.log_lt_log (show 0<(2:ℝ)^14 by positivity) (show (2:ℝ)^14 < 3^9 by norm_num)
  rw [Real.log_pow,Real.log_pow] at hratio
  norm_num at hratio
  have hgap : Real.log 2 / 6 ≤ (3/4:ℝ)*Real.log 3-Real.log 2 := by linarith
  have hgm := mul_le_mul_of_nonneg_left hgap (show 0≤(T.card:ℝ) by positivity)
  have hcost : (T.card:ℝ)*(Real.log 2/6)≤(B:ℝ)*Real.log 2 := by nlinarith
  have hcast : (T.card:ℝ)≤6*(B:ℝ) := by
    by_contra hh
    push Not at hh
    have hh' := mul_lt_mul_of_pos_right hh hlog2
    nlinarith
  exact_mod_cast hcast

theorem prior_pool_key {H : Set (X → Bool)} {S : Sample X} {C : Finset (X → Bool)}
    {p : (X → Bool) → ℝ} {B : ℕ} (hS : Realizable H S) (h : PriorWeakLaw C S p B) :
    ∃ U : Sample X,U⊆S ∧ U.card≤6*B ∧ Fits (writeKey (priorMajority C p U) U) S := by
  classical
  have hW : priorTotal C p (∅ : Sample X)≤(2:ℝ)^(∅ : Sample X).card := by
    simp [priorTotal,priorWeight,correctPoints,h.2.1]
  obtain ⟨U,hU,hfit,hW⟩ := prior_extend C p S S.card ∅ (Finset.empty_subset _) (by simp) hW
  exact ⟨U,hU,prior_count_bound h hU hW,override_fits hS hU hfit⟩

def PriorSeedPool (H : Set (X → Bool)) (r B : ℕ) : Prop :=
  ∃ (pool : Sample X → Finset (X → Bool)) (p : Sample X → (X → Bool) → ℝ),
    ∀ S, Realizable H S → ∃ K : Sample X,K⊆S ∧ K.card≤r ∧ PriorWeakLaw (pool K) S (p K) B

theorem two_part_of_prior_pool {H : Set (X → Bool)} {r B : ℕ}
    (h : PriorSeedPool H r B) : TwoPartCompressible H (r+6*B) := by
  classical
  obtain ⟨pool,p,hpool⟩ := h
  let dec (Q : Sample X × Sample X) := writeKey (priorMajority (pool Q.1) (p Q.1) Q.2) Q.2
  have pick : ∀ S, Realizable H S → ∃ Q : Sample X × Sample X,
      Q.1⊆S ∧ Q.2⊆S ∧ Q.1.card+Q.2.card≤r+6*B ∧ Fits (dec Q) S := by
    intro S hs
    obtain ⟨K,hK,hKr,hlaw⟩ := hpool S hs
    obtain ⟨U,hU,hUc,hfit⟩ := prior_pool_key hs hlaw
    exact ⟨(K,U),hK,hU,Nat.add_le_add hKr hUc,hfit⟩
  refine ⟨fun S => if hs : Realizable H S then Classical.choose (pick S hs) else (∅,∅),dec,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

theorem compressible_of_prior_pool {H : Set (X → Bool)} {r B : ℕ}
    (h : PriorSeedPool H r B) : Compressible H (15*(r+6*B)+3) := by
  have hc := eliminate_all SampleCompression.FiniteTransport.bit_elimination
    (twoPart_side (two_part_of_prior_pool h))
  exact compressible_mono hc (by omega)

def FinitePriorConstruction : Prop :=
  ∃ a b : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0<d → VCAtMost H d → PriorSeedPool H (a*d) (b*d)

theorem linear_of_finite_prior (h : FinitePriorConstruction.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨a,b,hab⟩ := h
  apply SampleCompression.Compactness.linear_iff_finite.mpr
  refine ⟨15*a+90*b+3,?_⟩
  intro X hX H d hd
  by_cases hz : d=0
  · subst d
    simpa using compress_zero hd
  have hp := Nat.pos_of_ne_zero hz
  apply compressible_mono (compressible_of_prior_pool (hab X hX H d hp hd))
  calc
    15*(a*d+6*(b*d))+3 ≤ 15*(a*d+6*(b*d))+3*d := by omega
    _ = (15*a+90*b+3)*d := by ring

theorem finite_prior_of_linear (h : LinearSampleCompression.{u}) : FinitePriorConstruction.{u} := by
  classical
  obtain ⟨a,ha⟩ := h
  refine ⟨a,0,?_⟩
  intro X hX H d hp hd
  obtain ⟨enc,dec,hok⟩ := ha X H d hd
  refine ⟨fun K => {dec K},fun _ _ => 1,?_⟩
  intro S hs
  obtain ⟨hsub,hcard,hfit⟩ := hok S hs
  refine ⟨enc S,hsub,hcard,?_,by simp,fun _ => 1,?_,by simp,?_,?_,?_⟩
  · intro g hg
    norm_num
  · intro g hg
    norm_num
  · intro g hg hh
    norm_num
  · intro z hz
    have he : ({dec (enc S)} : Finset (X → Bool)).filter (fun g => g z.1=z.2) = {dec (enc S)} := by
      apply Finset.filter_eq_self.mpr
      intro g hg
      rw [Finset.mem_singleton.mp hg]
      exact hfit z.1 z.2 hz
    rw [he]
    norm_num
  · simp

theorem finite_prior_iff_linear : FinitePriorConstruction.{u} ↔ LinearSampleCompression.{u} :=
  ⟨linear_of_finite_prior,finite_prior_of_linear⟩

end SampleCompression.SeedResearch

-- SampleCompressionPriorMenu
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

theorem priorWeakLaw_of_domination {C : Finset (X → Bool)} {S : Sample X}
    (p q : (X → Bool) → ℝ) {B : ℕ}
    (hp : ∀ g∈C,0≤p g) (hp1 : ∑ g∈C,p g=1)
    (hq : ∀ g∈C,0≤q g) (hq1 : ∑ g∈C,q g=1)
    (hgood : ∀ z∈S,3≤4*(∑ g∈C.filter (fun g => g z.1=z.2),q g))
    (hdom : ∀ g∈C,q g≤(2:ℝ)^B*p g) :
    PriorWeakLaw C S p B := by
  classical
  have hsupp (g : X → Bool) (hg : g∈C) (hpos : 0<q g) : 0<p g := by
    by_contra hn
    push Not at hn
    have hz := le_antisymm hn (hp g hg)
    have hd := hdom g hg
    rw [hz,mul_zero] at hd
    linarith
  refine ⟨hp,hp1,q,hq,hq1,hsupp,hgood,?_⟩
  have hkl (g : X → Bool) (hg : g∈C) :
      q g*Real.log (q g/p g)≤q g*((B:ℝ)*Real.log 2) := by
    by_cases hpos : 0<q g
    · have hp' := hsupp g hg hpos
      have hratio : q g/p g≤(2:ℝ)^B := (div_le_iff₀ hp').mpr (hdom g hg)
      have hh := Real.log_le_log (div_pos hpos hp') hratio
      rw [Real.log_pow] at hh
      exact mul_le_mul_of_nonneg_left hh (hq g hg)
    · have hz := le_antisymm (le_of_not_gt hpos) (hq g hg)
      simp [hz]
  calc
    _ ≤ ∑ g∈C,q g*((B:ℝ)*Real.log 2) := Finset.sum_le_sum (fun g hg => hkl g hg)
    _ = _ := by rw [← Finset.sum_mul,hq1,one_mul]

theorem priorWeakLaw_of_menu {C : Finset (X → Bool)} {S : Sample X}
    {m B : ℕ} (hm : 0<m) (hB : m≤2^B)
    (laws : Fin m → (X → Bool) → ℝ)
    (hn : ∀ i g, g∈C → 0≤laws i g)
    (ht : ∀ i, ∑ g∈C,laws i g=1)
    (i : Fin m)
    (hgood : ∀ z∈S,3≤4*(∑ g∈C.filter (fun g => g z.1=z.2),laws i g)) :
    PriorWeakLaw C S (fun g => (∑ j : Fin m,laws j g)/(m:ℝ)) B := by
  classical
  let p (g : X → Bool) := (∑ j : Fin m,laws j g)/(m:ℝ)
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hp : ∀ g∈C,0≤p g := by
    intro g hg
    exact div_nonneg (Finset.sum_nonneg fun j _ => hn j g hg) hm'.le
  have hp1 : ∑ g∈C,p g=1 := by
    unfold p
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [← div_eq_mul_inv,div_self hm'.ne']
  apply priorWeakLaw_of_domination p (laws i) hp hp1 (hn i) (ht i) hgood
  intro g hg
  have hsingle : laws i g≤∑ j : Fin m,laws j g :=
    Finset.single_le_sum (fun j _ => hn j g hg) (Finset.mem_univ i)
  have hmul : (m:ℝ)*p g=(∑ j : Fin m,laws j g) := by
    dsimp [p]
    field_simp
  have hB' : (m:ℝ)≤(2:ℝ)^B := by exact_mod_cast hB
  exact hsingle.trans (by rw [← hmul]; exact mul_le_mul_of_nonneg_right hB' (hp g hg))

theorem priorWeakLaw_uniform_zero {C : Finset (X → Bool)} {S : Sample X}
    (hc : 0<C.card)
    (hgood : ∀ z∈S,3*C.card≤4*(C.filter (fun g => g z.1=z.2)).card) :
    PriorWeakLaw C S (fun _ => 1/(C.card:ℝ)) 0 := by
  classical
  let p (_ : X → Bool) := 1/(C.card:ℝ)
  have hcard : 0<(C.card:ℝ) := by exact_mod_cast hc
  have hp : ∀ g∈C,0≤p g := fun _ _ => div_nonneg (by norm_num) hcard.le
  have hp1 : ∑ g∈C,p g=1 := by
    simp only [p,Finset.sum_const,nsmul_eq_mul]
    field_simp
  apply priorWeakLaw_of_domination p p hp hp1 hp hp1
  · intro z hz
    have hh : 3*(C.card:ℝ)≤4*((C.filter (fun g => g z.1=z.2)).card:ℝ) := by
      exact_mod_cast hgood z hz
    simp only [p,Finset.sum_const,nsmul_eq_mul]
    have he : (C.card:ℝ) * (4*(((C.filter (fun g => g z.1=z.2)).card:ℝ)*(1/(C.card:ℝ)))) =
        4*((C.filter (fun g => g z.1=z.2)).card:ℝ) := by field_simp
    by_contra hbad
    push Not at hbad
    have hlt := mul_lt_mul_of_pos_left hbad hcard
    rw [he] at hlt
    linarith
  · intro g _
    simp

theorem massRows_prior_zero {n s : ℕ} (hs : 0<s) (hn : 0<n) (hlarge : 8*s≤2*n) :
    let C := Finset.univ.image (@massRow n s)
    PriorWeakLaw C (massNeg n s) (fun _ => 1/(C.card:ℝ)) 0 := by
  classical
  dsimp only
  let C := Finset.univ.image (@massRow n s)
  have hinj : Function.Injective (@massRow n s) := by
    intro i j he
    by_contra hne
    have h := congrArg (fun f : MassPoint n s → Bool => f (massSingleton hs i)) he
    simp [massRow,massSingleton,Ne.symm hne] at h
  have hc : C.card=2*n := by
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm]
  apply priorWeakLaw_uniform_zero (show 0<C.card by omega)
  intro p hp
  have hb : p.2=false := by
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp hp
    exact (Prod.mk.inj he).2.symm
  have hsub : C.filter (fun g => g p.1≠p.2)⊆p.1.val.image (@massRow n s) := by
    intro g hg
    obtain ⟨hgC,hbad⟩ := Finset.mem_filter.mp hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hgC
    exact Finset.mem_image.mpr ⟨i,by simpa [massRow,hb] using hbad,rfl⟩
  have hbad : (C.filter (fun g => g p.1≠p.2)).card≤s :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans p.1.property)
  have hsum : (C.filter (fun g => g p.1=p.2)).card+
      (C.filter (fun g => g p.1≠p.2)).card=C.card :=
    Finset.card_filter_add_card_filter_not (s := C) (fun g => g p.1=p.2)
  change 3*C.card≤4*(C.filter (fun g => g p.1=p.2)).card
  omega

theorem massRows_prior_predicts {n s : ℕ} (hs : 0<s) (hn : 0<n) (hlarge : 8*s≤2*n) :
    let C := Finset.univ.image (@massRow n s)
    let p : (MassPoint n s → Bool) → ℝ := fun _ => 1/(C.card:ℝ)
    Fits (priorMajority C p ∅) (massNeg n s) := by
  classical
  dsimp only
  have hS : Realizable (massClass n s) (massNeg n s) := by
    refine ⟨fun _ => false,⟨none,rfl⟩,?_⟩
    intro x b hp
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hp
    exact (Prod.mk.inj he).2
  obtain ⟨U,hU,hUc,hfit⟩ := prior_pool_key hS (massRows_prior_zero hs hn hlarge)
  have hzero : U.card=0 := by omega
  have hEmpty := Finset.card_eq_zero.mp hzero
  subst U
  intro x b hp
  simpa [writeKey] using hfit x b hp

theorem prior_good_mass_lower {C : Finset (X → Bool)} {S : Sample X}
    {p : (X → Bool) → ℝ} {B : ℕ} (h : PriorWeakLaw C S p B)
    (z : X × Bool) (hz : z∈S) :
    1 < (3:ℝ)^(B+2)*(∑ g∈C.filter (fun g => g z.1=z.2),p g) := by
  classical
  obtain ⟨hp,hp1,q,hq,hq1,hsupp,hgood,hkl⟩ := h
  by_contra hbad
  push Not at hbad
  let a (g : X → Bool) : ℕ := if g z.1=z.2 then B+2 else 0
  have hscore : (∑ g∈C,q g*(a g:ℝ)) =
      (B+2:ℝ)*(∑ g∈C.filter (fun g => g z.1=z.2),q g) := by
    rw [Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g _
    by_cases he : g z.1=z.2 <;> simp [a,he,mul_comm]
  have hZ : (∑ g∈C,p g*(3:ℝ)^(a g))≤2 := by
    have hsum :
        (∑ g∈C,p g*(3:ℝ)^(a g)) =
          (∑ g∈C,p g) + ((3:ℝ)^(B+2)-1)*(∑ g∈C.filter (fun g => g z.1=z.2),p g) := by
      rw [Finset.mul_sum,Finset.sum_filter,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      by_cases he : g z.1=z.2
      · simp [a,he]
        ring
      · simp [a,he]
    have hpos : 0≤∑ g∈C.filter (fun g => g z.1=z.2),p g :=
      Finset.sum_nonneg (fun g hg => hp g (Finset.mem_filter.mp hg).1)
    rw [hsum,hp1]
    nlinarith
  have hZpos : 0<∑ g∈C,p g*(3:ℝ)^(a g) := by
    have hZ1 : 1≤∑ g∈C,p g*(3:ℝ)^(a g) := by
      rw [← hp1]
      apply Finset.sum_le_sum
      intro g hg
      have he : 1≤(3:ℝ)^(a g) := one_le_pow₀ (by norm_num)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he (hp g hg)
    linarith
  have hv := finite_variational_three C p q a hp hq hp1 hq1 hsupp
  rw [hscore] at hv
  have hlog := Real.log_le_log hZpos hZ
  have hqg := hgood z hz
  have hbase : (3/4:ℝ)≤∑ g∈C.filter (fun g => g z.1=z.2),q g := by linarith
  have hs : (3/4:ℝ)*(B+2:ℝ)≤(B+2:ℝ)*(∑ g∈C.filter (fun g => g z.1=z.2),q g) := by
    have hh := mul_le_mul_of_nonneg_right hbase (show 0≤(B:ℝ)+2 by positivity)
    simpa only [mul_comm] using hh
  have hl3 : 0≤Real.log 3 := Real.log_nonneg (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hs hl3
  have hratio := Real.log_lt_log (show 0<(2:ℝ)^4 by positivity) (show (2:ℝ)^4<3^3 by norm_num)
  rw [Real.log_pow,Real.log_pow] at hratio
  norm_num at hratio
  have hgap : Real.log 2 < (3/4:ℝ)*Real.log 3 := by linarith
  have h0 : 0<(B+2:ℝ) := by positivity
  have hg := mul_lt_mul_of_pos_right hgap h0
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

end SampleCompression.SeedResearch

-- SampleCompressionPriorityGap
namespace SampleCompression.SeedResearch.SmallObstruction

def specialRows : Finset (Fin 6) := {0,2,3,5}
def privateMask (i : Fin 6) : Nat :=
  match i.val with | 0 => 7 | 2 => 13 | 3 => 14 | 5 => 11 | _ => 0
def privateLabels (i : Fin 6) : Nat := rowBits i &&& privateMask i
def privateSample (i : Fin 6) : Sample (Fin 4) := hardSample (privateMask i) (privateLabels i)

def privateNeighbor (x : Fin 4) : Fin 6 :=
  match x.val with | 0 => 3 | 1 => 2 | 2 => 5 | _ => 0

theorem privateSample_data :
    ∀ i : Fin 6, i ∈ specialRows →
      (privateSample i).card = 3 ∧
      hardFitCode i (privateMask i) (privateLabels i) = true ∧
      (∀ j : Fin 6, hardFitCode j (privateMask i) (privateLabels i) = true → j=i) ∧
      (∀ p : Fin 4×Bool, p ∈ privateSample i →
        ∃ j : Fin 6, j ∈ specialRows ∧ j ≠ i ∧
          ∀ q : Fin 4×Bool, q ∈ privateSample i → q ≠ p →
            hardRow i q.1 = hardRow j q.1) := by
  have h1 : ∀ i : Fin 6, i ∈ specialRows → (privateSample i).card = 3 ∧
      hardFitCode i (privateMask i) (privateLabels i) = true := by decide
  have h2 : ∀ i j : Fin 6, i ∈ specialRows →
      hardFitCode j (privateMask i) (privateLabels i) = true → j = i := by decide
  have h3 : ∀ (i : Fin 6) (p : Fin 4×Bool), i ∈ specialRows → p ∈ privateSample i →
      privateNeighbor p.1 ∈ specialRows ∧ privateNeighbor p.1 ≠ i := by decide
  have h4 : ∀ (i : Fin 6) (p q : Fin 4×Bool), i ∈ specialRows →
      p ∈ privateSample i → q ∈ privateSample i → q ≠ p →
      hardRow i q.1 = hardRow (privateNeighbor p.1) q.1 := by decide
  intro i hi
  refine ⟨(h1 i hi).1,(h1 i hi).2,fun j hj => h2 i j hi hj,?_⟩
  intro p hp
  exact ⟨privateNeighbor p.1,(h3 i p hi hp).1,(h3 i p hi hp).2,fun q hq hn => h4 i p q hi hp hq hn⟩

lemma small_sample_weak_fits {X : Type} {C : Finset (X→Bool)} {S : Sample X}
    (hc : C.card ≤ 4) (hs : S.card ≤ 3) (h : WeakLaw C S) :
    ∃ f ∈ C, Fits f S := by
  classical
  rcases (weakLaw_small_pool_iff hc).mp h with hf | ⟨hC,hbad⟩
  · exact hf
  · by_contra hn
    have hwrong (g : X→Bool) (hg : g ∈ C) : ∃ p ∈ S, g p.1 ≠ p.2 := by
      have hh : ¬ Fits g S := fun hfit => hn ⟨g,hg,hfit⟩
      simp only [Fits,not_forall] at hh
      obtain ⟨x,y,hp,he⟩ := hh
      exact ⟨(x,y),hp,he⟩
    choose witness hw hne using hwrong
    let pick (g : ↥C) := witness g.val g.property
    have hinj : Function.Injective pick := by
      intro a b he
      apply Subtype.ext
      have ha : a.val ∈ C.filter (fun g => g (pick a).1 ≠ (pick a).2) :=
        Finset.mem_filter.mpr ⟨a.property,hne a.val a.property⟩
      have hb : b.val ∈ C.filter (fun g => g (pick a).1 ≠ (pick a).2) := by
        rw [he]
        exact Finset.mem_filter.mpr ⟨b.property,hne b.val b.property⟩
      exact Finset.card_le_one.mp (hbad (pick a) (hw a.val a.property)) _ ha _ hb
    have hle : C.attach.card ≤ S.card :=
      Finset.card_le_card_of_injOn pick (fun a _ => hw a.val a.property) hinj.injOn
    rw [Finset.card_attach,hC] at hle
    omega

def GlobalFirst (pool : Sample (Fin 4) → Finset (Fin 4→Bool)) (rank : Fin 6 → Nat) : Prop :=
  Function.Injective rank ∧
    ∀ K i j, hardRow i ∈ pool K →
      correctPoints (hardRow i) K = correctPoints (hardRow j) K → rank i ≤ rank j

theorem hardClass_global_first_no_two
    {pool : Sample (Fin 4) → Finset (Fin 4→Bool)}
    (hpool : IsTraceSystem hardClass pool) {rank : Fin 6→Nat}
    (hfirst : GlobalFirst pool rank) :
    ¬ (∀ S, Realizable hardClass S → ∃ K : Sample (Fin 4), K ⊆ S ∧
        K.card ≤ 2 ∧ WeakLaw (pool K) S) := by
  classical
  intro hcover
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image specialRows rank (by simp [specialRows])
  obtain ⟨hSc,hfit,huniq,hneighbors⟩ := privateSample_data i hi
  let S := privateSample i
  have hS : Realizable hardClass S :=
    ⟨hardRow i,⟨i,rfl⟩,(hardFit_iff _ _ _).mpr hfit⟩
  obtain ⟨K,hK,hKc,hlaw⟩ := hcover S hS
  have hPc : (pool K).card ≤ 4 :=
    (trace_system_card hpool K).trans ((Nat.pow_le_pow_right (by decide) hKc).trans_eq (by decide))
  obtain ⟨f,hf,hfS⟩ := small_sample_weak_fits hPc (by simpa [S] using hSc.le) hlaw
  obtain ⟨j,rfl⟩ := (hpool K).1 hf
  have hji := huniq j ((hardFit_iff _ _ _).mp hfS)
  subst j
  have hn : ¬ S ⊆ K := by
    intro h
    have hc := Finset.card_le_card h
    change S.card = 3 at hSc
    omega
  obtain ⟨p,hp,hpn⟩ := Finset.not_subset.mp hn
  obtain ⟨j,hj,hjne,hja⟩ := hneighbors p hp
  have he : correctPoints (hardRow i) K = correctPoints (hardRow j) K :=
    trace_agree_of_point_agree fun q hq => hja q (hK hq) (fun e => hpn (e ▸ hq))
  have hle := hfirst.2 K i j hf he
  exact hjne (hfirst.1 (le_antisymm (hmax j hj) hle))

def sampleMask (S : Sample (Fin 4)) : Nat :=
  (List.finRange 4).foldl (fun m x =>
    m + if (x,false) ∈ S ∨ (x,true) ∈ S then 2^x.val else 0) 0

def tableRows (S : Sample (Fin 4)) : List (Fin 6) :=
  match sampleMask S with
  | 0 => [5]
  | 1 => [0,4]
  | 2 => [0,1]
  | 3 => [0,1,2,3]
  | 4 => [0,1]
  | 5 => [0,1,3,5]
  | 6 => [0,1,2,5]
  | 8 => [0,2]
  | 9 => [0,1,2,3]
  | 10 => [0,1,2,3]
  | 12 => [0,1,2,4]
  | _ => []

def agreesTable (K : Sample (Fin 4)) (i j : Fin 6) : Bool :=
  (List.finRange 4).all fun x =>
    (!decide ((x,false) ∈ K ∨ (x,true) ∈ K)) || (hardRow i x == hardRow j x)

def fitsTable (S : Sample (Fin 4)) (i : Fin 6) : Bool :=
  (List.finRange 4).all fun x =>
    ((!decide ((x,false) ∈ S)) || (hardRow i x == false)) &&
    ((!decide ((x,true) ∈ S)) || (hardRow i x == true))

lemma agreesTable_iff (K : Sample (Fin 4)) (i j : Fin 6) :
    agreesTable K i j = true ↔ correctPoints (hardRow i) K = correctPoints (hardRow j) K := by
  classical
  unfold agreesTable
  constructor
  · intro he
    apply trace_agree_of_point_agree
    rintro ⟨x,b⟩ hp
    have h := List.all_eq_true.mp he x (by simp)
    have hm : (x,false) ∈ K ∨ (x,true) ∈ K := by cases b <;> simp_all
    simpa [hm] using h
  · intro he
    apply List.all_eq_true.mpr
    intro x hx
    by_cases hm : (x,false) ∈ K ∨ (x,true) ∈ K
    · rcases hm with h | h
      · have hh := trace_eq_label he h
        simp [hh]
      · have hh := trace_eq_label he h
        simp [hh]
    · simp [hm]

lemma fitsTable_iff (S : Sample (Fin 4)) (i : Fin 6) :
    fitsTable S i = true ↔ Fits (hardRow i) S := by
  classical
  unfold fitsTable
  constructor
  · intro h x b hp
    have hh := List.all_eq_true.mp h x (by simp)
    simp only [Bool.and_eq_true] at hh
    cases b
    · simpa [hp] using hh.1
    · simpa [hp] using hh.2
  · intro h
    apply List.all_eq_true.mpr
    intro x _
    simp only [Bool.and_eq_true]
    constructor
    · by_cases hx : (x,false) ∈ S
      · simp [h x false hx]
      · simp [hx]
    · by_cases hx : (x,true) ∈ S
      · simp [h x true hx]
      · simp [hx]

def validTable (K : Sample (Fin 4)) : Bool :=
  ((List.finRange 6).all fun i => (tableRows K).any fun j => agreesTable K j i) &&
  ((tableRows K).all fun i => (tableRows K).all fun j =>
    (!agreesTable K i j) || (i==j))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem validTable_all : ∀ K : Sample (Fin 4), K.card ≤ 2 → validTable K = true := by
  decide

def tableKeys : List (Sample (Fin 4)) :=
  (List.range 16).flatMap fun m =>
    if m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
       m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 12 then
      (List.range 16).map (hardSample m)
    else []

def coverCheck (S : Sample (Fin 4)) : Bool :=
  (!(List.finRange 6).any (fitsTable S)) ||
  tableKeys.any fun K => decide (K ⊆ S ∧ K.card ≤ 2) && (tableRows K).any (fitsTable S)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem coverCheck_all : ∀ S : Sample (Fin 4), coverCheck S = true := by
  decide

noncomputable def tablePool (K : Sample (Fin 4)) : Finset (Fin 4→Bool) :=
  by classical exact if K.card ≤ 2 then (tableRows K).toFinset.image hardRow else tracePool hardClass K

theorem tablePool_is_system : IsTraceSystem hardClass tablePool := by
  classical
  intro K
  by_cases hK : K.card ≤ 2
  · have he : tablePool K = (tableRows K).toFinset.image hardRow := by simp [tablePool,hK]
    rw [he]
    have hv := validTable_all K hK
    unfold validTable at hv
    simp only [Bool.and_eq_true] at hv
    obtain ⟨hc,hu⟩ := hv
    refine ⟨?_,?_,?_⟩
    · intro g hg
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      exact ⟨i,rfl⟩
    · rintro g ⟨i,rfl⟩
      have h := List.all_eq_true.mp hc i (by simp)
      obtain ⟨j,hj,hagree⟩ := List.any_eq_true.mp h
      exact ⟨hardRow j,Finset.mem_image.mpr ⟨j,List.mem_toFinset.mpr hj,rfl⟩,
        (agreesTable_iff K j i).mp hagree⟩
    · intro f hf g hg heq
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
      have h1 := List.all_eq_true.mp hu i (List.mem_toFinset.mp hi)
      have h2 := List.all_eq_true.mp h1 j (List.mem_toFinset.mp hj)
      have ha := (agreesTable_iff K i j).mpr heq
      simp [ha] at h2
      exact congrArg hardRow h2
  · simpa [tablePool,hK] using tracePool_is_system hardClass K

theorem hardClass_has_two_seed : SelectableWeakTrace hardClass 2 := by
  classical
  refine ⟨tablePool,tablePool_is_system,?_⟩
  rintro S ⟨g,⟨i,rfl⟩,hfit⟩
  have hreal : (List.finRange 6).any (fitsTable S) = true :=
    List.any_eq_true.mpr ⟨i,by simp,(fitsTable_iff S i).mpr hfit⟩
  have h := coverCheck_all S
  unfold coverCheck at h
  rw [hreal] at h
  simp only [Bool.not_true,Bool.false_or] at h
  obtain ⟨K,hKt,hKcode⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hKcode
  obtain ⟨hK,hfitK⟩ := hKcode
  obtain ⟨hKS,hKc⟩ := of_decide_eq_true hK
  obtain ⟨j,hj,hjf⟩ := List.any_eq_true.mp hfitK
  have he : tablePool K = (tableRows K).toFinset.image hardRow := by simp [tablePool,hKc]
  exact ⟨K,hKS,hKc,weakLaw_of_fitting_row
    (by rw [he]; exact Finset.mem_image.mpr ⟨j,List.mem_toFinset.mpr hj,rfl⟩)
    ((fitsTable_iff S j).mp hjf)⟩

end SampleCompression.SeedResearch.SmallObstruction

-- SampleCompressionListGap
namespace SampleCompression.SeedResearch.SmallObstruction

def oneListRows (K : Sample (Fin 4)) : Finset (Fin 6) :=
  if (0,false) ∈ K then {0,1,3}
  else if (0,true) ∈ K then {3,5}
  else if (1,false) ∈ K then {0,1}
  else if (1,true) ∈ K then {1,3,5}
  else if (2,false) ∈ K then {0,1}
  else if (2,true) ∈ K then {0,1}
  else if (3,false) ∈ K then {0,2}
  else if (3,true) ∈ K then {0,2}
  else {2,4}

def listBucket (K : Sample (Fin 4)) (i : Fin 6) : Finset (Fin 6) :=
  (oneListRows K).filter (fun j => agreesTable K j i = true)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem listBucket_valid : ∀ (K : Sample (Fin 4)) (i : Fin 6), K.card≤1 →
    (listBucket K i).Nonempty ∧ (listBucket K i).card≤2 := by decide

def listCoverCheck (S : Sample (Fin 4)) : Bool :=
  (!(List.finRange 6).any (fitsTable S)) ||
    hardKeys.any (fun k => decide (keySample k ⊆ S ∧ (keySample k).card≤1) &&
      (List.finRange 6).any (fun i => decide (i ∈ oneListRows (keySample k)) && fitsTable S i))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem listCoverCheck_all : ∀ S : Sample (Fin 4), listCoverCheck S=true := by decide

noncomputable def hardListPool (K : Sample (Fin 4)) : Finset (Fin 4 → Bool) :=
  by classical exact if K.card≤1 then (oneListRows K).image hardRow else tracePool hardClass K

noncomputable def hardTraceLists (K T : Sample (Fin 4)) : Finset (Fin 4 → Bool) :=
  by classical exact (hardListPool K).filter (fun g => correctPoints g K=T)

theorem hardListPool_proper (K : Sample (Fin 4)) :
    (↑(hardListPool K) : Set (Fin 4 → Bool)) ⊆ hardClass := by
  classical
  intro g hg
  change g ∈ hardListPool K at hg
  unfold hardListPool at hg
  split at hg
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨i,rfl⟩
  · exact tracePool_subset hardClass K hg

theorem hardTraceLists_system : IsTraceList hardClass hardTraceLists 1 := by
  classical
  intro K
  have hproper := hardListPool_proper K
  constructor
  · intro T _
    constructor
    · by_cases hk : K.card≤1
      · by_cases hn : (hardTraceLists K T).Nonempty
        · obtain ⟨g,hg⟩ := hn
          obtain ⟨i,rfl⟩ := hproper (Finset.mem_filter.mp hg).1
          have hiT := (Finset.mem_filter.mp hg).2
          have hsub : hardTraceLists K T ⊆ (listBucket K i).image hardRow := by
            intro f hf
            obtain ⟨hfP,hfT⟩ := Finset.mem_filter.mp hf
            unfold hardListPool at hfP
            rw [ite_eq_left hk] at hfP
            obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hfP
            exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
              ⟨hj,(agreesTable_iff K j i).mpr (hfT.trans hiT.symm)⟩,rfl⟩
          exact (Finset.card_le_card hsub).trans
            (Finset.card_image_le.trans (listBucket_valid K i hk).2)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
          decide
      · have hn : (hardTraceLists K T).card≤1 := by
          apply Finset.card_le_one.mpr
          intro f hf g hg
          obtain ⟨hfP,hfT⟩ := Finset.mem_filter.mp hf
          obtain ⟨hgP,hgT⟩ := Finset.mem_filter.mp hg
          unfold hardListPool at hfP hgP
          rw [ite_eq_right hk] at hfP hgP
          exact ((tracePool_is_system hardClass) K).2.2 hfP hgP (hfT.trans hgT.symm)
        exact hn.trans (by decide)
    · intro g hg
      obtain ⟨hgP,hgT⟩ := Finset.mem_filter.mp hg
      exact ⟨hproper hgP,hgT⟩
  · rintro g ⟨i,rfl⟩
    by_cases hk : K.card≤1
    · obtain ⟨j,hj⟩ := (listBucket_valid K i hk).1
      obtain ⟨hjP,hjT⟩ := Finset.mem_filter.mp hj
      refine ⟨hardRow j,Finset.mem_filter.mpr ⟨?_,(agreesTable_iff K j i).mp hjT⟩⟩
      unfold hardListPool
      rw [ite_eq_left hk]
      exact Finset.mem_image.mpr ⟨j,hjP,rfl⟩
    · obtain ⟨f,hf,hfT⟩ := tracePool_has_representative K (show hardRow i ∈ hardClass from ⟨i,rfl⟩)
      refine ⟨f,Finset.mem_filter.mpr ⟨?_,hfT⟩⟩
      unfold hardListPool
      rwa [ite_eq_right hk]

theorem hardClass_list_exact_one : ∀ S, Realizable hardClass S →
    ∃ K : Sample (Fin 4), K ⊆ S ∧ K.card≤1 ∧
      ∃ g ∈ subseedPool (hardTraceLists K) K, Fits g S := by
  classical
  rintro S ⟨g,⟨i,rfl⟩,hfit⟩
  have hreal : (List.finRange 6).any (fitsTable S)=true :=
    List.any_eq_true.mpr ⟨i,by simp,(fitsTable_iff S i).mpr hfit⟩
  have hc := listCoverCheck_all S
  unfold listCoverCheck at hc
  rw [hreal] at hc
  simp only [Bool.not_true,Bool.false_or] at hc
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true] at hk
  obtain ⟨hkey,hrow⟩ := hk
  obtain ⟨hKS,hKc⟩ := of_decide_eq_true hkey
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hrow
  simp only [Bool.and_eq_true] at hj
  obtain ⟨hjP,hjS⟩ := hj
  refine ⟨keySample k,hKS,hKc,hardRow j,?_,(fitsTable_iff S j).mp hjS⟩
  apply mem_subseedPool_iff.mpr
  refine ⟨correctPoints (hardRow j) (keySample k),Finset.filter_subset _ _,?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨?_,rfl⟩
  unfold hardListPool
  rw [ite_eq_left hKc]
  exact Finset.mem_image.mpr ⟨j,of_decide_eq_true hjP,rfl⟩

theorem hardClass_list_strict_gap :
    ¬ SelectableWeakTrace hardClass 1 ∧
      IsTraceList hardClass hardTraceLists 1 ∧
      ∀ S, Realizable hardClass S → ∃ K : Sample (Fin 4), K⊆S ∧ K.card≤1 ∧
        WeakLaw (subseedPool (hardTraceLists K) K) S := by
  refine ⟨hardClass_no_one_seed,hardTraceLists_system,?_⟩
  intro S hs
  obtain ⟨K,hKS,hKc,g,hg,hfit⟩ := hardClass_list_exact_one S hs
  exact ⟨K,hKS,hKc,weakLaw_of_fitting_row hg hfit⟩

end SampleCompression.SeedResearch.SmallObstruction

-- SampleCompressionFreePriorGap
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

noncomputable def indexedPrior {n : ℕ} (g : Fin n → X → Bool) (f : X → Bool) : ℝ :=
  by classical exact ((Finset.univ.filter (fun i => g i=f)).card:ℝ)/(n:ℝ)

theorem indexedPrior_zero_law {C : Finset (X → Bool)} {S : Sample X}
    {n : ℕ} (hn : 0<n) (g : Fin n → X → Bool) (hmem : ∀ i, g i∈C)
    (hgood : ∀ p∈S, 3*n≤4*(Finset.univ.filter (fun i => g i p.1=p.2)).card) :
    PriorWeakLaw C S (indexedPrior g) 0 := by
  classical
  let w (f : X → Bool) := (Finset.univ.filter (fun i => g i=f)).card
  let p := indexedPrior g
  have htotal : (∑ f∈C,w f)=n := by
    have hh := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n)) C g
    change (∑ f∈C,w f) = (Finset.univ.filter (fun i => g i∈C)).card at hh
    rw [hh]
    have he : Finset.univ.filter (fun i => g i∈C) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun i _ => hmem i)
    rw [he,Finset.card_univ,Fintype.card_fin]
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hp : ∀ f∈C,0≤p f := by
    intro f hf
    exact div_nonneg (by positivity : 0≤(w f:ℝ)) hn'.le
  have hp1 : ∑ f∈C,p f=1 := by
    change (∑ f∈C,(w f:ℝ)/(n:ℝ))=1
    simp only [div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum,htotal]
    rw [← div_eq_mul_inv,div_self hn'.ne']
  apply priorWeakLaw_of_domination p p hp hp1 hp hp1
  · intro z hz
    have he : (∑ f∈C.filter (fun f => f z.1=z.2),w f) =
        (Finset.univ.filter (fun i => g i z.1=z.2)).card := by
      have hh := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n))
        (C.filter (fun f => f z.1=z.2)) g
      change (∑ f∈C.filter (fun f => f z.1=z.2),w f) = _ at hh
      rw [hh]
      congr 1
      ext i
      simp [hmem i]
    change 3≤4*(∑ f∈C.filter (fun f => f z.1=z.2),(w f:ℝ)/(n:ℝ))
    simp only [div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum,he]
    rw [← div_eq_mul_inv,← mul_div_assoc]
    apply (le_div_iff₀ hn').mpr
    exact_mod_cast hgood z hz
  · intro f _
    simp

theorem compressible_of_prior_pool_zero {H : Set (X → Bool)} {r : ℕ}
    (h : PriorSeedPool H r 0) : Compressible H r := by
  classical
  obtain ⟨pool,p,hpool⟩ := h
  have pick : ∀ S, Realizable H S → ∃ K : Sample X, K⊆S ∧ K.card≤r ∧
      Fits (priorMajority (pool K) (p K) ∅) S := by
    intro S hs
    obtain ⟨K,hK,hKr,hlaw⟩ := hpool S hs
    obtain ⟨U,_,hUc,hfit⟩ := prior_pool_key hs hlaw
    have hEmpty : U=∅ := Finset.card_eq_zero.mp (by omega)
    subst U
    refine ⟨K,hK,hKr,?_⟩
    intro x b hx
    simpa [writeKey] using hfit x b hx
  refine ⟨fun S => if hs : Realizable H S then Classical.choose (pick S hs) else ∅,
    fun K => priorMajority (pool K) (p K) ∅,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

end SampleCompression.SeedResearch

namespace SampleCompression.SeedResearch.SmallObstruction

def freePriorIndices (K : Sample (Fin 4)) : Fin 4 → Fin 6 :=
  if (0,false)∈K then ![1,3,3,3]
  else if (0,true)∈K then ![2,2,2,5]
  else if (1,false)∈K then ![2,2,2,2]
  else if (1,true)∈K then ![0,2,3,5]
  else if (2,false)∈K then ![3,3,3,4]
  else if (2,true)∈K then ![0,5,5,5]
  else if (3,false)∈K then ![0,0,0,3]
  else if (3,true)∈K then ![4,4,4,4]
  else ![1,1,1,1]

def freePriorFit (K S : Sample (Fin 4)) : Bool :=
  (List.finRange 4).all (fun x =>
    ((!decide ((x,false)∈S)) ||
      decide (3≤(Finset.univ.filter (fun j : Fin 4 => hardRow (freePriorIndices K j) x=false)).card)) &&
    ((!decide ((x,true)∈S)) ||
      decide (3≤(Finset.univ.filter (fun j : Fin 4 => hardRow (freePriorIndices K j) x=true)).card)))

def freePriorCoverCheck (S : Sample (Fin 4)) : Bool :=
  (!(List.finRange 6).any (fitsTable S)) ||
    hardKeys.any (fun k => decide (keySample k⊆S ∧ (keySample k).card≤1) &&
      freePriorFit (keySample k) S)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem freePriorCoverCheck_all : ∀ S : Sample (Fin 4), freePriorCoverCheck S=true := by decide

theorem freePriorFit_sound {K S : Sample (Fin 4)} (h : freePriorFit K S=true) :
    ∀ z∈S, 3*4≤4*(Finset.univ.filter (fun j : Fin 4 =>
      hardRow (freePriorIndices K j) z.1=z.2)).card := by
  classical
  intro z hz
  rcases z with ⟨x,b⟩
  have hh := List.all_eq_true.mp h x (by simp)
  simp only [Bool.and_eq_true] at hh
  cases b
  · have h1 := hh.1
    simp [hz] at h1
    change 3*4≤4*(Finset.univ.filter (fun j : Fin 4 => hardRow (freePriorIndices K j) x=false)).card
    omega
  · have h1 := hh.2
    simp [hz] at h1
    change 3*4≤4*(Finset.univ.filter (fun j : Fin 4 => hardRow (freePriorIndices K j) x=true)).card
    omega

noncomputable def hardFreeRows : Finset (Fin 4 → Bool) :=
  by classical exact Finset.univ.image hardRow

theorem hardClass_prior_one_zero : PriorSeedPool hardClass 1 0 := by
  classical
  refine ⟨fun _ => hardFreeRows,fun K => indexedPrior (fun j => hardRow (freePriorIndices K j)),?_⟩
  rintro S ⟨g,⟨i,rfl⟩,hfit⟩
  have hreal : (List.finRange 6).any (fitsTable S)=true :=
    List.any_eq_true.mpr ⟨i,by simp,(fitsTable_iff S i).mpr hfit⟩
  have hc := freePriorCoverCheck_all S
  unfold freePriorCoverCheck at hc
  rw [hreal] at hc
  simp only [Bool.not_true,Bool.false_or] at hc
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true] at hk
  obtain ⟨hKS,hKc⟩ := of_decide_eq_true hk.1
  refine ⟨keySample k,hKS,hKc,indexedPrior_zero_law (by decide)
    (fun j => hardRow (freePriorIndices (keySample k) j)) ?_ (freePriorFit_sound hk.2)⟩
  intro j
  exact Finset.mem_image.mpr ⟨freePriorIndices (keySample k) j,Finset.mem_univ _,rfl⟩

theorem hardClass_compress_one : Compressible hardClass 1 :=
  compressible_of_prior_pool_zero hardClass_prior_one_zero

theorem hardClass_prior_strict_gap : ¬ SelectableWeakTrace hardClass 1 ∧
    PriorSeedPool hardClass 1 0 ∧ Compressible hardClass 1 :=
  ⟨hardClass_no_one_seed,hardClass_prior_one_zero,hardClass_compress_one⟩

end SampleCompression.SeedResearch.SmallObstruction

-- SampleCompressionPriorUnion
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

theorem priorWeakLaw_dominated_extension {C D : Finset (X → Bool)} {S : Sample X}
    {p p' : (X → Bool) → ℝ} {B L : ℕ} (h : PriorWeakLaw C S p B)
    (hCD : C⊆D)
    (hp' : ∀ g∈D,0≤p' g) (hp'1 : ∑ g∈D,p' g=1)
    (hdom : ∀ g∈C,p g≤(2:ℝ)^L*p' g) :
    PriorWeakLaw D S p' (B+L) := by
  classical
  obtain ⟨hp,hp1,q,hq,hq1,hsupp,hgood,hkl⟩ := h
  let q' (g : X → Bool) := if g∈C then q g else 0
  have hq' : ∀ g∈D,0≤q' g := by
    intro g hg
    by_cases hgc : g∈C <;> simp [q',hgc,hq]
  have hsum (F : Finset (X → Bool)) : (∑ g∈F,q' g)=∑ g∈F∩C,q g := by
    simp [q']
  have htotal : (∑ g∈D,q' g)=1 := by rw [hsum,Finset.inter_eq_right.mpr hCD,hq1]
  have hsupp' : ∀ g∈D,0<q' g → 0<p' g := by
    intro g hg hpos
    have hgc : g∈C := by by_contra hn; simp [q',hn] at hpos
    have hqpos : 0<q g := by simpa [q',hgc] using hpos
    have hpp := hsupp g hgc hqpos
    by_contra hn
    push Not at hn
    have hz := le_antisymm hn (hp' g hg)
    have hh := hdom g hgc
    rw [hz,mul_zero] at hh
    linarith
  refine ⟨hp',hp'1,q',hq',htotal,hsupp',?_,?_⟩
  · intro z hz
    rw [hsum]
    have he : D.filter (fun g => g z.1=z.2) ∩ C = C.filter (fun g => g z.1=z.2) := by
      ext g
      simp only [Finset.mem_inter,Finset.mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hCD h.1,h.2⟩,h.1⟩⟩
    rw [he]
    exact hgood z hz
  · let term (g : X → Bool) := q g*Real.log (q g/p g)+q g*((L:ℝ)*Real.log 2)
    have hpt (g : X → Bool) (hg : g∈D) :
        q' g*Real.log (q' g/p' g) ≤ (if g∈C then term g else 0) := by
      by_cases hgc : g∈C
      · simp only [q',hgc,ite_true,term]
        by_cases hpos : 0<q g
        · have hp0 := hsupp g hgc hpos
          have hp0' := hsupp' g hg (by simpa [q',hgc] using hpos)
          have hlog := Real.log_le_log hp0 (hdom g hgc)
          rw [Real.log_mul (pow_ne_zero _ (by norm_num : (2:ℝ)≠0)) hp0'.ne',Real.log_pow] at hlog
          rw [Real.log_div hpos.ne' hp0'.ne',Real.log_div hpos.ne' hp0.ne']
          have hh := mul_le_mul_of_nonneg_left hlog (hq g hgc)
          nlinarith
        · have hz := le_antisymm (le_of_not_gt hpos) (hq g hgc)
          simp [hz]
      · simp [q',hgc]
    calc
      _ ≤ ∑ g∈D,if g∈C then term g else 0 := Finset.sum_le_sum (fun g hg => hpt g hg)
      _ = ∑ g∈C,term g := by
        rw [← Finset.sum_filter]
        have he : D.filter (fun g => g∈C)=C := by
          ext g
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2,fun h => ⟨hCD h,h⟩⟩
        rw [he]
      _ = (∑ g∈C,q g*Real.log (q g/p g))+(L:ℝ)*Real.log 2 := by
        simp only [term,Finset.sum_add_distrib,← Finset.sum_mul,hq1,one_mul]
      _ ≤ _ := by push_cast; linarith

def NormalPrior (C : Finset (X → Bool)) (p : (X → Bool) → ℝ) : Prop :=
  (∀ g∈C,0≤p g) ∧ (∑ g∈C,p g)=1

theorem normal_prior_seed_pool {H : Set (X → Bool)} {r B : ℕ} (h : PriorSeedPool H r B) :
    ∃ (pool : Sample X → Finset (X → Bool)) (p : Sample X → (X → Bool) → ℝ),
      (∀ K, NormalPrior (pool K) (p K)) ∧
      ∀ S, Realizable H S → ∃ K : Sample X,K⊆S ∧ K.card≤r ∧ PriorWeakLaw (pool K) S (p K) B := by
  classical
  obtain ⟨pool,p,hpool⟩ := h
  let pool' (K : Sample X) := if NormalPrior (pool K) (p K) then pool K else {fun _ : X => false}
  let p' (K : Sample X) := if NormalPrior (pool K) (p K) then p K else fun _ => 1
  refine ⟨pool',p',?_,?_⟩
  · intro K
    by_cases hK : NormalPrior (pool K) (p K)
    · simpa only [pool',p',ite_eq_left hK] using hK
    · simp only [pool',p',ite_eq_right hK]
      exact ⟨fun _ _ => by norm_num,by simp⟩
  · intro S hs
    obtain ⟨K,hKS,hKc,hlaw⟩ := hpool S hs
    have hK : NormalPrior (pool K) (p K) := ⟨hlaw.1,hlaw.2.1⟩
    exact ⟨K,hKS,hKc,by simpa only [pool',p',ite_eq_left hK] using hlaw⟩

theorem prior_seed_pool_iUnion {m r B L : ℕ} (hm : 0<m) (hL : m≤2^L)
    (H : Fin m → Set (X → Bool)) (h : ∀ i,PriorSeedPool (H i) r B) :
    PriorSeedPool (⋃ i,H i) r (B+L) := by
  classical
  choose pool p hnorm hcover using fun i => normal_prior_seed_pool (h i)
  let C (K : Sample X) := Finset.univ.biUnion (fun i => pool i K)
  let mass (i : Fin m) (K : Sample X) (g : X → Bool) :=
    if g∈pool i K then p i K g else 0
  let prior (K : Sample X) (g : X → Bool) := (∑ i : Fin m,mass i K g)/(m:ℝ)
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hsub (i : Fin m) (K : Sample X) : pool i K⊆C K :=
    fun g hg => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩
  have hmass (i : Fin m) (K : Sample X) (g : X → Bool) : 0≤mass i K g := by
    by_cases hg : g∈pool i K
    · simpa only [mass,ite_eq_left hg] using (hnorm i K).1 g hg
    · simp [mass,hg]
  have hprior (K : Sample X) (g : X → Bool) : 0≤prior K g :=
    div_nonneg (Finset.sum_nonneg (fun i _ => hmass i K g)) hm'.le
  have hmass1 (i : Fin m) (K : Sample X) : ∑ g∈C K,mass i K g=1 := by
    unfold mass
    rw [← Finset.sum_filter]
    have he : (C K).filter (fun g => g∈pool i K)=pool i K := by
      ext g
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨hsub i K h,h⟩⟩
    rw [he]
    exact (hnorm i K).2
  have hprior1 (K : Sample X) : ∑ g∈C K,prior K g=1 := by
    unfold prior
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [hmass1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [← div_eq_mul_inv,div_self hm'.ne']
  refine ⟨C,prior,?_⟩
  intro S hs
  obtain ⟨target,ht,hfit⟩ := hs
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
  obtain ⟨K,hKS,hKc,hlaw⟩ := hcover i S ⟨target,hi,hfit⟩
  refine ⟨K,hKS,hKc,priorWeakLaw_dominated_extension hlaw (hsub i K)
    (fun g _ => hprior K g) (hprior1 K) ?_⟩
  intro g hg
  have hsingle : mass i K g≤∑ j : Fin m,mass j K g :=
    Finset.single_le_sum (fun j _ => hmass j K g) (Finset.mem_univ i)
  have hmul : (m:ℝ)*prior K g=(∑ j : Fin m,mass j K g) := by
    dsimp [prior]
    field_simp
  have hL' : (m:ℝ)≤(2:ℝ)^L := by exact_mod_cast hL
  have hle : mass i K g≤(2:ℝ)^L*prior K g := calc
    _ ≤ ∑ j : Fin m,mass j K g := hsingle
    _ = (m:ℝ)*prior K g := hmul.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hL' (hprior K g)
  simpa only [mass,ite_eq_left hg] using hle

def FinitePriorDecomposition : Prop :=
  ∃ a b c : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0<d → VCAtMost H d →
    ∃ m : ℕ, 0<m ∧ m≤2^(c*d) ∧ ∃ F : Fin m → Set (X → Bool),
      H=(⋃ i,F i) ∧ ∀ i,PriorSeedPool (F i) (a*d) (b*d)

theorem finite_prior_of_decomposition (h : FinitePriorDecomposition.{u}) :
    FinitePriorConstruction.{u} := by
  obtain ⟨a,b,c,habc⟩ := h
  refine ⟨a,b+c,?_⟩
  intro X hX H d hd hvc
  obtain ⟨m,hm,hmc,F,hF,hp⟩ := habc X hX H d hd hvc
  rw [hF,Nat.add_mul]
  exact prior_seed_pool_iUnion hm hmc F hp

theorem linear_of_prior_decomposition (h : FinitePriorDecomposition.{u}) :
    LinearSampleCompression.{u} :=
  linear_of_finite_prior (finite_prior_of_decomposition h)

end SampleCompression.SeedResearch

-- SampleCompressionXorFactors
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial SampleCompression.SideInformation
universe u
variable {X : Type u}

def boolZ (b : Bool) : ZMod 2 := if b then 1 else 0
def zBool (z : ZMod 2) : Bool := decide (z=1)

theorem boolZ_zBool (z : ZMod 2) : boolZ (zBool z)=z := by
  revert z
  decide

theorem zBool_boolZ (b : Bool) : zBool (boolZ b)=b := by
  cases b <;> decide

theorem zmod_two_values (z : ZMod 2) : z=0 ∨ z=1 := by
  revert z
  decide

def XorClass (H : Set (X → Bool)) (k : ℕ) : Set (X → Bool) :=
  {f | ∃ h : Fin k → X → Bool, (∀ i,h i∈H) ∧
    ∀ x, f x=zBool (∑ i, boolZ (h i x))}

noncomputable def keyDelta (dec : Sample X → X → Bool) (x : X) (p : X × Bool) : ZMod 2 :=
  boolZ (dec {p} x)-boolZ (dec ∅ x)

theorem single_key_delta (dec : Sample X → X → Bool) (x : X)
    (T : Sample X) (hc : T.card≤1) :
    boolZ (dec T x)=boolZ (dec ∅ x)+∑ p∈T,keyDelta dec x p := by
  classical
  by_cases hz : T=∅
  · simp [hz]
  · have h1 : T.card=1 := by
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
      omega
    obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp h1
    simp [keyDelta]

theorem parity_fold_keys [DecidableEq X] {k : ℕ} (E : Fin k → Sample X)
    (T : Sample X) (hET : ∀ i,E i⊆T) (c : X × Bool → ZMod 2) :
    (∑ i,∑ p∈E i,c p) =
      ∑ p∈T.filter (fun p => ((Finset.univ.filter (fun i => p∈E i)).card:ZMod 2)=1),c p := by
  classical
  calc
    _ = ∑ i,∑ p∈T,if p∈E i then c p else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      have he : T.filter (fun p => p∈E i)=E i := by
        ext p
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2,fun h => ⟨hET i h,h⟩⟩
      rw [he]
    _ = ∑ p∈T,∑ i,if p∈E i then c p else 0 := Finset.sum_comm
    _ = ∑ p∈T,((Finset.univ.filter (fun i => p∈E i)).card:ZMod 2)*c p := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      rcases zmod_two_values ((Finset.univ.filter (fun i => p∈E i)).card:ZMod 2) with hz | hz
      · simp [hz]
      · simp [hz]

theorem xor_two_part {H : Set (X → Bool)} (k : ℕ) (hc : Compressible H 1) :
    TwoPartCompressible (XorClass H k) k := by
  classical
  obtain ⟨enc,dec,hok⟩ := hc
  let out (Q : Sample X × Sample X) (x : X) : Bool :=
    zBool ((k:ZMod 2)*boolZ (dec ∅ x) +
      (∑ z∈Q.1,keyDelta dec x (z.1,false)) +
      (∑ z∈Q.2,keyDelta dec x (z.1,true)))
  have pick : ∀ S,Realizable (XorClass H k) S → ∃ Q : Sample X × Sample X,
      Q.1⊆S ∧ Q.2⊆S ∧ Q.1.card+Q.2.card≤k ∧ Fits (out Q) S := by
    intro S hs
    obtain ⟨f,⟨h,hh,hf⟩,hfit⟩ := hs
    let latent (i : Fin k) : Sample X := S.image (fun p => (p.1,h i p.1))
    have hlatent (i : Fin k) : Realizable H (latent i) := by
      refine ⟨h i,hh i,?_⟩
      intro x b hp
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hp
      exact (congrArg (fun v : X × Bool => h i v.1) he).symm.trans (Prod.mk.inj he).2
    let E (i : Fin k) := enc (latent i)
    have hE (i : Fin k) := hok (latent i) (hlatent i)
    let T := Finset.univ.biUnion E
    have hET (i : Fin k) : E i⊆T := fun p hp => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩
    have hTc : T.card≤k := by
      calc
        _ ≤ ∑ i : Fin k,(E i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k,1 := Finset.sum_le_sum (fun i _ => (hE i).2.1)
        _ = _ := by simp
    let P := T.filter (fun p => ((Finset.univ.filter (fun i => p∈E i)).card:ZMod 2)=1)
    have hP : P⊆T := Finset.filter_subset _ _
    have hPS (p : X × Bool) (hp : p∈P) : ∃ z∈S,z.1=p.1 := by
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (hP hp)
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp ((hE i).1 hi)
      exact ⟨z,hz,(Prod.mk.inj he).1⟩
    have hinj : Set.InjOn Prod.fst (↑S : Set (X × Bool)) := by
      intro p hp q hq he
      apply Prod.ext he
      exact (hfit p.1 p.2 hp).symm.trans (he.symm ▸ hfit q.1 q.2 hq)
    let mark (b : Bool) : Sample X := S.filter (fun z => (z.1,b)∈P)
    have hmark (b : Bool) : mark b⊆S := Finset.filter_subset _ _
    have himage (b : Bool) : (mark b).image (fun z => (z.1,b)) =
        P.filter (fun p => p.2=b) := by
      ext p
      constructor
      · intro hp
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2,rfl⟩
      · intro hp
        obtain ⟨hpP,hpb⟩ := Finset.mem_filter.mp hp
        obtain ⟨z,hz,he⟩ := hPS p hpP
        have hzp : (z.1,b)=p := Prod.ext he hpb.symm
        exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hzp.symm ▸ hpP⟩,hzp⟩
    have hmarkinj (b : Bool) : Set.InjOn (fun z : X × Bool => (z.1,b)) (↑(mark b) : Set (X × Bool)) := by
      intro p hp q hq he
      have he' : (p.1,b) = (q.1,b) := he
      have hfst : p.1=q.1 := (Prod.mk.inj he').1
      exact hinj (hmark b hp) (hmark b hq) hfst
    have hmarkcard (b : Bool) : (mark b).card=(P.filter (fun p => p.2=b)).card := by
      rw [← himage b,Finset.card_image_of_injOn (hmarkinj b)]
    have hfilter : P.filter (fun p => ¬ p.2=false)=P.filter (fun p => p.2=true) := by
      ext p
      cases p.2 <;> simp_all
    have hmc : (mark false).card+(mark true).card≤k := by
      rw [hmarkcard false,hmarkcard true,← hfilter,Finset.card_filter_add_card_filter_not]
      exact (Finset.card_le_card hP).trans hTc
    refine ⟨(mark false,mark true),hmark false,hmark true,hmc,?_⟩
    intro x y hxy
    have hcorrect (i : Fin k) : dec (E i) x=h i x :=
      (hE i).2.2 x (h i x) (Finset.mem_image.mpr ⟨(x,y),hxy,rfl⟩)
    have hdelta : (∑ i, boolZ (h i x)) =
        (k:ZMod 2)*boolZ (dec ∅ x)+(∑ p∈P,keyDelta dec x p) := by
      calc
        _ = ∑ i, boolZ (dec (E i) x) := by simp only [hcorrect]
        _ = ∑ i, (boolZ (dec ∅ x)+∑ p∈E i,keyDelta dec x p) := by
          apply Finset.sum_congr rfl
          intro i _
          exact single_key_delta dec x (E i) (hE i).2.1
        _ = (k:ZMod 2)*boolZ (dec ∅ x)+(∑ i,∑ p∈E i,keyDelta dec x p) := by
          simp [Finset.sum_add_distrib,nsmul_eq_mul]
        _ = _ := by rw [parity_fold_keys E T hET]
    have hmarks (b : Bool) : (∑ z∈mark b,keyDelta dec x (z.1,b)) =
        ∑ p∈P.filter (fun p => p.2=b),keyDelta dec x p := by
      rw [← himage b,Finset.sum_image (hmarkinj b)]
    have hsum : (∑ z∈mark false,keyDelta dec x (z.1,false))+
        (∑ z∈mark true,keyDelta dec x (z.1,true)) =
        ∑ p∈P,keyDelta dec x p := by
      rw [hmarks false,hmarks true,← hfilter,Finset.sum_filter_add_sum_filter_not]
    have he : out (mark false,mark true) x=f x := by
      unfold out
      rw [add_assoc,hsum,← hdelta,← hf x]
    exact he.trans (hfit x y hxy)
  refine ⟨fun S => if hs : Realizable (XorClass H k) S then Classical.choose (pick S hs) else (∅,∅),out,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

theorem xor_repeated_compressible {H : Set (X → Bool)} (k : ℕ)
    (hc : Compressible H 1) : Compressible (XorClass H k) (15*k+3) := by
  have h := eliminate_all SampleCompression.FiniteTransport.bit_elimination
    (twoPart_side (xor_two_part k hc))
  exact compressible_mono h (by omega)

theorem xor_vc_one_compressible {H : Set (X → Bool)} (k : ℕ) (hd : VCAtMost H 1) :
    Compressible (XorClass H k) (15*k+3) :=
  xor_repeated_compressible k (SampleCompression.VCOne.compress_one hd)

end SampleCompression.SeedResearch
