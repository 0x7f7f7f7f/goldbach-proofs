import Conjectures.SampleCompression.PentagonSeparation.Part3
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.SetFamily.Shatter

-- Sample compression project, local proof sources, adapted for v4.36.

-- SampleCompressionBooleanComposition
namespace SampleCompression.SeedResearch
open SampleCompression.SideInformation
universe u
variable {X : Type u}

local instance markedTypeNonempty (U : Sample X) (m : ℕ) :
    Nonempty ((Fin m × Bool) → ↑U.powerset) :=
  ⟨fun _ => ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩⟩

def BooleanComposition {m : ℕ} (H : Fin m → Set (X → Bool))
    (op : (Fin m → Bool) → Bool) : Set (X → Bool) :=
  {f | ∃ h : Fin m → X → Bool, (∀ i,h i∈H i) ∧ ∀ x,f x=op (fun i => h i x)}

noncomputable def markedRank (U : Sample X) (m k : ℕ) (hU : U.card≤k) :
    ((Fin m × Bool) → ↑U.powerset) ↪ Fin (2^(2*m*k)) := by
  classical
  have he : Fintype.card ((Fin m × Bool) → ↑U.powerset) ≤ 2^(2*m*k) := by
    rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Fintype.card_coe,Finset.card_powerset,← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      U.card*(m*2) = (2*m)*U.card := by ring
      _ ≤ (2*m)*k := Nat.mul_le_mul_left _ hU
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb he)

theorem boolean_composition_side {m : ℕ} (H : Fin m → Set (X → Bool))
    (op : (Fin m → Bool) → Bool) (r : Fin m → ℕ)
    (hc : ∀ i,Compressible (H i) (r i)) :
    SideCompressible (BooleanComposition H op) (∑ i,r i) (2*m*(∑ i,r i)) := by
  classical
  choose enc dec hok using hc
  let k := ∑ i,r i
  let out (U : Sample X) (Q : ((Fin m × Bool) → ↑U.powerset)) (x : X) : Bool :=
    op (fun i => dec i (((Q (i,false)).val.image (fun z => (z.1,false))) ∪
      ((Q (i,true)).val.image (fun z => (z.1,true)))) x)
  have pick : ∀ S,Realizable (BooleanComposition H op) S →
      ∃ (U : Sample X) (Q : ((Fin m × Bool) → ↑U.powerset)), U⊆S ∧ U.card≤k ∧ Fits (out U Q) S := by
    intro S hs
    obtain ⟨f,⟨h,hh,hf⟩,hfit⟩ := hs
    let latent (i : Fin m) : Sample X := S.image (fun p => (p.1,h i p.1))
    have hlatent (i : Fin m) : Realizable (H i) (latent i) := by
      refine ⟨h i,hh i,?_⟩
      intro x b hp
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hp
      exact (congrArg (fun v : X × Bool => h i v.1) he).symm.trans (Prod.mk.inj he).2
    let E (i : Fin m) := enc i (latent i)
    have hE (i : Fin m) := hok i (latent i) (hlatent i)
    let T := Finset.univ.biUnion E
    have hET (i : Fin m) : E i⊆T := fun p hp => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩
    have hTc : T.card≤k := by
      calc
        _ ≤ ∑ i : Fin m,(E i).card := Finset.card_biUnion_le
        _ ≤ ∑ i : Fin m,r i := Finset.sum_le_sum (fun i _ => (hE i).2.1)
        _ = _ := rfl
    let U := S.filter (fun p => p.1∈T.image Prod.fst)
    have hUS : U⊆S := Finset.filter_subset _ _
    have hinj : Set.InjOn Prod.fst (↑S : Set (X × Bool)) := by
      intro p hp q hq he
      apply Prod.ext he
      exact (hfit p.1 p.2 hp).symm.trans (he.symm ▸ hfit q.1 q.2 hq)
    have hUc : U.card≤k := by
      rw [← Finset.card_image_of_injOn (hinj.mono hUS)]
      have hsub : U.image Prod.fst⊆T.image Prod.fst := by
        intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hp).2
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hTc)
    let mark (i : Fin m) (b : Bool) := U.filter (fun z => (z.1,b)∈E i)
    let Q : ((Fin m × Bool) → ↑U.powerset) := fun ib => ⟨mark ib.1 ib.2,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    have himage (i : Fin m) (b : Bool) : (mark i b).image (fun z => (z.1,b)) =
        (E i).filter (fun p => p.2=b) := by
      ext p
      constructor
      · intro hp
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2,rfl⟩
      · intro hp
        obtain ⟨hpE,hpb⟩ := Finset.mem_filter.mp hp
        obtain ⟨z,hz,he⟩ := Finset.mem_image.mp ((hE i).1 hpE)
        have hzp : (z.1,b)=p := Prod.ext (Prod.mk.inj he).1 hpb.symm
        have hzU : z∈U := Finset.mem_filter.mpr ⟨hz,
          Finset.mem_image.mpr ⟨p,hET i hpE,(Prod.mk.inj he).1.symm⟩⟩
        exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hzU,hzp.symm ▸ hpE⟩,hzp⟩
    have hrec (i : Fin m) : ((Q (i,false)).val.image (fun z => (z.1,false))) ∪
        ((Q (i,true)).val.image (fun z => (z.1,true))) = E i := by
      change (mark i false).image (fun z => (z.1,false)) ∪
        (mark i true).image (fun z => (z.1,true)) = E i
      rw [himage i false,himage i true]
      ext p
      cases hb : p.2 <;> simp [hb]
    refine ⟨U,Q,hUS,hUc,?_⟩
    intro x y hxy
    have hcorrect (i : Fin m) : dec i (E i) x=h i x :=
      (hE i).2.2 x (h i x) (Finset.mem_image.mpr ⟨(x,y),hxy,rfl⟩)
    have he : out U Q x=f x := by
      unfold out
      simp only [hrec,hcorrect]
      exact (hf x).symm
    exact he.trans (hfit x y hxy)
  let code (S : Sample X) : Sample X × Fin (2^(2*m*k)) :=
    if hs : Realizable (BooleanComposition H op) S then
      let U := Classical.choose (pick S hs)
      let hU := Classical.choose_spec (pick S hs)
      let Q := Classical.choose hU
      let hu := (Classical.choose_spec hU).2.1
      (U,markedRank U m k hu Q)
    else (∅,⟨0,Nat.pow_pos (by decide)⟩)
  let read (V : Sample X × Fin (2^(2*m*k))) : X → Bool :=
    if hV : V.1.card≤k then out V.1 (Function.invFun (markedRank V.1 m k hV) V.2)
    else fun _ => false
  refine ⟨code,read,?_⟩
  intro S hs
  let U := Classical.choose (pick S hs)
  let Q : ((Fin m × Bool) → ↑U.powerset) := Classical.choose (Classical.choose_spec (pick S hs))
  have hQ : U⊆S ∧ U.card≤k ∧ Fits (out U Q) S :=
    Classical.choose_spec (Classical.choose_spec (pick S hs))
  have he : code S=(U,markedRank U m k hQ.2.1 Q) := by
    simp only [code,dite_eq_left hs,U,Q]
  rw [he]
  refine ⟨hQ.1,hQ.2.1,?_⟩
  dsimp only [read]
  rw [dite_eq_left hQ.2.1,Function.leftInverse_invFun (markedRank U m k hQ.2.1).injective Q]
  exact hQ.2.2

theorem boolean_composition_compressible {m : ℕ} (H : Fin m → Set (X → Bool))
    (op : (Fin m → Bool) → Bool) (r : Fin m → ℕ)
    (hc : ∀ i,Compressible (H i) (r i)) :
    Compressible (BooleanComposition H op) ((9+6*m)*(∑ i,r i)+3) := by
  have hh := eliminate_all SampleCompression.FiniteTransport.bit_elimination
    (boolean_composition_side H op r hc)
  exact compressible_mono hh (by ring_nf; omega)

end SampleCompression.SeedResearch

-- SampleCompressionMeetCover
namespace SampleCompression.SeedResearch
open SampleCompression.SideInformation
universe u
variable {X : Type u}

def MeetClosed (H : Set (X → Bool)) : Prop :=
  ∀ g∈H,∀ f∈H,(fun x => g x && f x)∈H

def ContainsAll (g : X → Bool) (P : Finset X) : Prop :=
  ∀ x∈P,g x=true

def Generates (H : Set (X → Bool)) (K P : Finset X) : Prop :=
  K⊆P ∧ ∀ g∈H,ContainsAll g K → ContainsAll g P

theorem generated_by_shattered {H : Set (X → Bool)} (hH : MeetClosed H)
    {P : Finset X} (hP : ∃ g∈H, ContainsAll g P) :
    ∃ K : Finset X, Generates H K P ∧ Shatters H K := by
  classical
  let F := P.powerset.filter (fun K => Generates H K P)
  have hF : F.Nonempty := ⟨P,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,Finset.Subset.rfl,fun _ _ hg => hg⟩⟩
  obtain ⟨K,hKF,hmin⟩ := Finset.exists_min_image F Finset.card hF
  have hgen := (Finset.mem_filter.mp hKF).2
  refine ⟨K,hgen,?_⟩
  obtain ⟨target,ht,htP⟩ := hP
  have htK : ContainsAll target K := fun x hx => htP x (hgen.1 hx)
  have witness (x : X) (hx : x∈K) :
      ∃ g∈H,ContainsAll g (K.erase x) ∧ g x=false := by
    by_contra hn
    push Not at hn
    have hall (g : X → Bool) (hg : g∈H) (hfit : ContainsAll g (K.erase x)) : g x=true := by
      have hh := hn g hg hfit
      cases he : g x <;> simp_all
    have hsub : K.erase x⊆P := (Finset.erase_subset _ _).trans hgen.1
    have hsmall : Generates H (K.erase x) P := by
      refine ⟨hsub,?_⟩
      intro g hg hfit
      apply hgen.2 g hg
      intro y hy
      by_cases he : y=x
      · subst y
        exact hall g hg hfit
      · exact hfit y (Finset.mem_erase.mpr ⟨he,hy⟩)
    have hmem : K.erase x∈F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,hsmall⟩
    have hc := hmin (K.erase x) hmem
    rw [Finset.card_erase_of_mem hx] at hc
    have hpos := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  have combine (N : Finset X) (hNK : N⊆K) :
      ∃ g∈H,(∀ x∈K,x∉N → g x=true) ∧ ∀ x∈N,g x=false := by
    induction N using Finset.induction_on with
    | empty =>
      exact ⟨target,ht,fun x hx _ => htK x hx,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨hAK,hsK⟩ := Finset.insert_subset_iff.mp hNK
      obtain ⟨g,hg,hgtrue,hgfalse⟩ := ih hsK
      obtain ⟨f,hf,hftrue,hffalse⟩ := witness a hAK
      refine ⟨fun x => g x && f x,hH g hg f hf,?_,?_⟩
      · intro x hx hnot
        have hxa : x≠a := fun he => hnot (he ▸ Finset.mem_insert_self _ _)
        have hns : x∉s := fun hs => hnot (Finset.mem_insert_of_mem hs)
        simp [hgtrue x hx hns,hftrue x (Finset.mem_erase.mpr ⟨hxa,hx⟩)]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [hffalse]
        · simp [hgfalse x hx]
  intro b
  let N := K.filter (fun x => b x=false)
  obtain ⟨g,hg,hgt,hgf⟩ := combine N (Finset.filter_subset _ _)
  refine ⟨g,hg,?_⟩
  intro x hx
  cases he : b x
  · exact hgf x (Finset.mem_filter.mpr ⟨hx,he⟩)
  · exact hgt x hx (fun h => Bool.false_ne_true ((Finset.mem_filter.mp h).2.symm.trans he))

noncomputable def meetDecoder (H : Set (X → Bool)) (U : Sample X) (x : X) : Bool :=
  by classical exact decide (∀ g∈H,(∀ p∈U,g p.1=true) → g x=true)

theorem meetClosed_compressible {H : Set (X → Bool)} {d : ℕ}
    (hH : MeetClosed H) (hd : VCAtMost H d) : Compressible H d := by
  classical
  have pick : ∀ S,Realizable H S → ∃ U : Sample X,U⊆S ∧ U.card≤d ∧ Fits (meetDecoder H U) S := by
    intro S hs
    obtain ⟨target,ht,hfit⟩ := hs
    let P := (S.filter (fun p => p.2=true)).image Prod.fst
    have htP : ContainsAll target P := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hpS,hpb⟩ := Finset.mem_filter.mp hp
      exact (hfit p.1 p.2 hpS).trans hpb
    obtain ⟨K,hgen,hsh⟩ := generated_by_shattered hH ⟨target,ht,htP⟩
    let U := K.image (fun x => (x,true))
    have hUS : U⊆S := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp (hgen.1 hx)
      obtain ⟨hzS,hzb⟩ := Finset.mem_filter.mp hz
      have he' : z=(x,true) := Prod.ext he hzb
      rw [← he']
      exact hzS
    have hUc : U.card≤d := Finset.card_image_le.trans (hd K hsh)
    refine ⟨U,hUS,hUc,?_⟩
    intro x b hp
    cases b
    · unfold meetDecoder
      apply decide_eq_false
      intro h
      have htU : ∀ p∈U,target p.1=true := by
        intro p hpU
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hpU
        exact htP z (hgen.1 hz)
      exact Bool.false_ne_true ((hfit x false hp).symm.trans (h target ht htU))
    · unfold meetDecoder
      apply decide_eq_true
      intro g hg hgu
      have hgK : ContainsAll g K := fun z hz => hgu (z,true) (Finset.mem_image.mpr ⟨z,hz,rfl⟩)
      have hxP : x∈P := Finset.mem_image.mpr ⟨(x,true),Finset.mem_filter.mpr ⟨hp,rfl⟩,rfl⟩
      exact hgen.2 g hg hgK x hxP
  refine ⟨fun S => if hs : Realizable H S then Classical.choose (pick S hs) else ∅,meetDecoder H,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

def SignedMeet (b g f : X → Bool) : X → Bool :=
  fun x => if b x then g x || f x else g x && f x

def SignedMeetClosed (H : Set (X → Bool)) (b : X → Bool) : Prop :=
  ∀ g∈H,∀ f∈H,SignedMeet b g f∈H

def flipLabels (b g : X → Bool) : X → Bool := fun x => xor (b x) (g x)

noncomputable def flipSample (b : X → Bool) (S : Sample X) : Sample X :=
  by classical exact S.image (fun p => (p.1,xor (b p.1) p.2))

def flipClass (b : X → Bool) (H : Set (X → Bool)) : Set (X → Bool) :=
  Set.range (fun g : ↑H => flipLabels b g.val)

theorem flipLabels_involutive (b g : X → Bool) : flipLabels b (flipLabels b g)=g := by
  funext x
  unfold flipLabels
  cases b x <;> cases g x <;> rfl

theorem flipSample_involutive (b : X → Bool) (S : Sample X) : flipSample b (flipSample b S)=S := by
  classical
  unfold flipSample
  rw [Finset.image_image]
  have he : (fun p : X×Bool => (p.1,xor (b p.1) (xor (b p.1) p.2)))=id := by
    funext p
    rcases p with ⟨x,y⟩
    cases b x <;> cases y <;> rfl
  change Finset.image (fun p : X×Bool => (p.1,xor (b p.1) (xor (b p.1) p.2))) S=S
  rw [he,Finset.image_id]

theorem flipClass_vc {H : Set (X → Bool)} {d : ℕ} (b : X → Bool)
    (hd : VCAtMost H d) : VCAtMost (flipClass b H) d := by
  intro A hA
  apply hd A
  intro g
  obtain ⟨f,⟨a,rfl⟩,hfit⟩ := hA (flipLabels b g)
  refine ⟨a.val,a.property,?_⟩
  intro x hx
  have he : flipLabels b (flipLabels b a.val) x = flipLabels b (flipLabels b g) x :=
    congrArg (xor (b x)) (hfit x hx)
  simpa only [flipLabels_involutive] using he

theorem flip_meetClosed {H : Set (X → Bool)} {b : X → Bool}
    (hc : SignedMeetClosed H b) : MeetClosed (flipClass b H) := by
  rintro _ ⟨g,rfl⟩ _ ⟨f,rfl⟩
  refine ⟨⟨SignedMeet b g.val f.val,hc _ g.property _ f.property⟩,?_⟩
  funext x
  change xor (b x) (SignedMeet b g.val f.val x) = (xor (b x) (g.val x) && xor (b x) (f.val x))
  unfold SignedMeet
  cases hb : b x <;> cases hg : g.val x <;> cases hf : f.val x <;> simp_all

theorem compressible_of_flipped {H : Set (X → Bool)} {r : ℕ} (b : X → Bool)
    (hc : Compressible (flipClass b H) r) : Compressible H r := by
  classical
  obtain ⟨enc,dec,hok⟩ := hc
  refine ⟨fun S => flipSample b (enc (flipSample b S)),
    fun U => flipLabels b (dec (flipSample b U)),?_⟩
  intro S hs
  obtain ⟨g,hg,hfit⟩ := hs
  have hreal : Realizable (flipClass b H) (flipSample b S) := by
    refine ⟨flipLabels b g,⟨⟨g,hg⟩,rfl⟩,?_⟩
    intro x y hp
    obtain ⟨p,hpS,he⟩ := Finset.mem_image.mp hp
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    change xor (b x) (g x)=y
    rw [← hx,hfit p.1 p.2 hpS,hy]
  obtain ⟨hsub,hcard,hf⟩ := hok (flipSample b S) hreal
  have hsub' : flipSample b (enc (flipSample b S))⊆S := by
    have he : flipSample b (enc (flipSample b S))⊆flipSample b (flipSample b S) :=
      Finset.image_mono _ hsub
    rwa [flipSample_involutive] at he
  have hcard' : (flipSample b (enc (flipSample b S))).card≤r :=
    Finset.card_image_le.trans hcard
  refine ⟨hsub',hcard',?_⟩
  intro x y hxy
  change flipLabels b (dec (flipSample b (flipSample b (enc (flipSample b S))))) x=y
  rw [flipSample_involutive]
  have hm : (x,xor (b x) y)∈flipSample b S := Finset.mem_image.mpr ⟨(x,y),hxy,rfl⟩
  have he := hf x _ hm
  unfold flipLabels
  rw [he]
  cases b x <;> cases y <;> rfl

theorem signedMeetClosed_compressible {H : Set (X → Bool)} {d : ℕ} (b : X → Bool)
    (hH : SignedMeetClosed H b) (hd : VCAtMost H d) : Compressible H d :=
  compressible_of_flipped b (meetClosed_compressible (flip_meetClosed hH) (flipClass_vc b hd))

theorem priorSeedPool_mono_class {H G : Set (X → Bool)} {r B : ℕ}
    (hHG : H⊆G) (h : PriorSeedPool G r B) : PriorSeedPool H r B := by
  obtain ⟨pool,p,hpool⟩ := h
  refine ⟨pool,p,?_⟩
  intro S hs
  obtain ⟨g,hg,hfit⟩ := hs
  exact hpool S ⟨g,hHG hg,hfit⟩

theorem priorSeedPool_of_compressible {H : Set (X → Bool)} {r : ℕ}
    (h : Compressible H r) : PriorSeedPool H r 0 := by
  classical
  obtain ⟨enc,dec,hok⟩ := h
  refine ⟨fun U => {dec U},fun _ _ => 1,?_⟩
  intro S hs
  obtain ⟨hsub,hcard,hfit⟩ := hok S hs
  refine ⟨enc S,hsub,hcard,?_,by simp,fun _ => 1,?_,by simp,?_,?_,?_⟩
  · intro g hg; norm_num
  · intro g hg; norm_num
  · intro g hg hh; norm_num
  · intro z hz
    have he : ({dec (enc S)} : Finset (X → Bool)).filter (fun g => g z.1=z.2) = {dec (enc S)} := by
      apply Finset.filter_eq_self.mpr
      intro g hg
      rw [Finset.mem_singleton.mp hg]
      exact hfit z.1 z.2 hz
    rw [he]
    norm_num
  · simp

theorem prior_of_ambient_signedMeet_cover {H : Set (X → Bool)}
    {m r L : ℕ} (hm : 0<m) (hL : m≤2^L) (G : Fin m → Set (X → Bool))
    (b : Fin m → X → Bool) (hcover : H⊆⋃ i,G i)
    (hclosed : ∀ i,SignedMeetClosed (G i) (b i)) (hvc : ∀ i,VCAtMost (G i) r) :
    PriorSeedPool H r L := by
  have h := prior_seed_pool_iUnion (B:=0) hm hL G
    (fun i => priorSeedPool_of_compressible (signedMeetClosed_compressible (b i) (hclosed i) (hvc i)))
  exact priorSeedPool_mono_class hcover (by simpa using h)

end SampleCompression.SeedResearch

-- SampleCompressionStrictMeetObstruction
namespace SampleCompression.SeedResearch
open SampleCompression.DimensionHalving

def oneHotRow {d n : ℕ} (a : Fin d → Fin n) (x : Fin d × Fin n) : Bool :=
  decide (x.2=a x.1)

def OneHotClass (d n : ℕ) : Set (Fin d × Fin n → Bool) :=
  Set.range (@oneHotRow d n)

theorem oneHot_vc (d n : ℕ) : VCAtMost (OneHotClass d n) d := by
  classical
  intro B hB
  obtain ⟨g,⟨a,rfl⟩,hfit⟩ := hB (fun _ => true)
  have hinj : Set.InjOn Prod.fst (↑B : Set (Fin d × Fin n)) := by
    intro x hx y hy he
    apply Prod.ext he
    have h1 : x.2=a x.1 := by simpa [oneHotRow] using hfit x hx
    have h2 : y.2=a y.1 := by simpa [oneHotRow] using hfit y hy
    exact h1.trans ((congrArg a he).trans h2.symm)
  have hc : (B.image Prod.fst).card≤d := by simpa using Finset.card_le_univ (B.image Prod.fst)
  rwa [Finset.card_image_of_injOn hinj] at hc

theorem oneHot_smallSupport (d n : ℕ) :
    OneHotClass d n ⊆ SmallSupport (Fin d × Fin n) d := by
  classical
  rintro g ⟨a,rfl⟩ B hB
  have hinj : Set.InjOn Prod.fst (↑B : Set (Fin d × Fin n)) := by
    intro x hx y hy he
    apply Prod.ext he
    have h1 : x.2=a x.1 := by simpa [oneHotRow] using hB x hx
    have h2 : y.2=a y.1 := by simpa [oneHotRow] using hB y hy
    exact h1.trans ((congrArg a he).trans h2.symm)
  have hc : (B.image Prod.fst).card≤d := by simpa using Finset.card_le_univ (B.image Prod.fst)
  rwa [Finset.card_image_of_injOn hinj] at hc

theorem oneHot_shatters (d n : ℕ) (hn : 2≤n) :
    let o : Fin n := ⟨0,by omega⟩
    let A := (Finset.univ : Finset (Fin d)).image (fun i => (i,o))
    A.card=d ∧ Shatters (OneHotClass d n) A := by
  classical
  dsimp only
  let o : Fin n := ⟨0,by omega⟩
  let t : Fin n := ⟨1,by omega⟩
  constructor
  · rw [Finset.card_image_of_injective _ (fun i j he => congrArg Prod.fst he),
      Finset.card_univ,Fintype.card_fin]
  · intro b
    let a (i : Fin d) := if b (i,o) then o else t
    refine ⟨oneHotRow a,⟨a,rfl⟩,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    change oneHotRow a (i,o)=b (i,o)
    have hne : o≠t := fun h => by have h' := congrArg Fin.val h; contradiction
    cases h : b (i,o) <;> simp [oneHotRow,a,h,hne]

theorem oneHot_same_sign_location {d n : ℕ} {F : Set (Fin d × Fin n → Bool)}
    {b : Fin d × Fin n → Bool} (hsub : F⊆OneHotClass d n) (hc : SignedMeetClosed F b)
    {a c : Fin d → Fin n} (ha : oneHotRow a∈F) (hc' : oneHotRow c∈F)
    (i : Fin d) (hs : b (i,a i)=b (i,c i)) : a i=c i := by
  classical
  by_contra hne
  obtain ⟨w,hw⟩ := hsub (hc _ ha _ hc')
  have hval (j : Fin n) : oneHotRow w (i,j)=
      SignedMeet b (oneHotRow a) (oneHotRow c) (i,j) := congrFun hw _
  cases hA : b (i,a i)
  · have hC : b (i,c i)=false := hs.symm.trans hA
    have hwa : a i≠w i := by
      intro he
      have h := hval (a i)
      rw [he] at hA hne
      simp [oneHotRow,SignedMeet,hA,hne,he] at h
    have hwc : c i≠w i := by
      intro he
      have h := hval (c i)
      rw [he] at hC hne
      simp [oneHotRow,SignedMeet,hC,Ne.symm hne,he] at h
    have h := hval (w i)
    simp [oneHotRow,SignedMeet,Ne.symm hwa,Ne.symm hwc] at h
  · have hC : b (i,c i)=true := hs.symm.trans hA
    have ha' : a i=w i := by simpa [oneHotRow,SignedMeet,hA] using hval (a i)
    have hc'' : c i=w i := by simpa [oneHotRow,SignedMeet,hC] using hval (c i)
    exact hne (ha'.trans hc''.symm)

theorem oneHot_piece_card {d n : ℕ} {F : Set (Fin d × Fin n → Bool)}
    {b : Fin d × Fin n → Bool} (hsub : F⊆OneHotClass d n) (hc : SignedMeetClosed F b) :
    (by classical exact ((Finset.univ : Finset (Fin d → Fin n)).filter (fun a => oneHotRow a∈F)).card)≤2^d := by
  classical
  let A := (Finset.univ : Finset (Fin d → Fin n)).filter (fun a => oneHotRow a∈F)
  let code (a : Fin d → Fin n) : Fin d → Bool := fun i => b (i,a i)
  have hinj : Set.InjOn code (↑A : Set (Fin d → Fin n)) := by
    intro a ha c hc' he
    funext i
    exact oneHot_same_sign_location hsub hc (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hc').2 i (congrFun he i)
  have h := Finset.card_le_card_of_injOn code
    (s:=A) (t:=(Finset.univ : Finset (Fin d → Bool))) (fun _ _ => Finset.mem_univ _) hinj
  simpa using h

theorem strict_oneHot_cover_lower {d n m : ℕ} (F : Fin m → Set (Fin d × Fin n → Bool))
    (b : Fin m → Fin d × Fin n → Bool)
    (hsub : ∀ i,F i⊆OneHotClass d n)
    (hc : ∀ i,SignedMeetClosed (F i) (b i))
    (hcover : OneHotClass d n⊆⋃ i,F i) :
    n^d≤m*2^d := by
  classical
  let A (i : Fin m) := (Finset.univ : Finset (Fin d → Fin n)).filter (fun a => oneHotRow a∈F i)
  have hsub' : (Finset.univ : Finset (Fin d → Fin n))⊆Finset.univ.biUnion A := by
    intro a _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcover ⟨a,rfl⟩)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  calc
    n^d = (Finset.univ : Finset (Fin d → Fin n)).card := by simp
    _ ≤ (Finset.univ.biUnion A).card := Finset.card_le_card hsub'
    _ ≤ ∑ i,(A i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m,2^d := Finset.sum_le_sum (fun i _ => oneHot_piece_card (hsub i) (hc i))
    _ = _ := by simp

theorem strict_cover_unbounded_vc_one (M : ℕ) :
    let n := 2*M+2
    VCAtMost (OneHotClass 1 n) 1 ∧
    ¬ ∃ m : ℕ,m≤M ∧ ∃ (F : Fin m → Set (Fin 1 × Fin n → Bool))
      (b : Fin m → Fin 1 × Fin n → Bool),
      (∀ i,F i⊆OneHotClass 1 n) ∧ (∀ i,SignedMeetClosed (F i) (b i)) ∧
      OneHotClass 1 n⊆⋃ i,F i := by
  dsimp only
  refine ⟨oneHot_vc _ _,?_⟩
  rintro ⟨m,hm,F,b,hsub,hc,hcover⟩
  have hh := strict_oneHot_cover_lower F b hsub hc hcover
  norm_num at hh
  omega

theorem smallSupport_meetClosed (X : Type) (d : ℕ) : MeetClosed (SmallSupport X d) := by
  intro g hg f hf B hB
  apply hg B
  intro x hx
  have hh := hB x hx
  simp only [Bool.and_eq_true] at hh
  exact hh.1

theorem oneHot_ambient_zero_prior (d n : ℕ) :
    PriorSeedPool (OneHotClass d n) d 0 :=
  priorSeedPool_mono_class (oneHot_smallSupport d n)
    (priorSeedPool_of_compressible
      (meetClosed_compressible (smallSupport_meetClosed _ _) (smallSupport_vc d)))

end SampleCompression.SeedResearch

-- SampleCompressionAmbientObstruction
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

theorem topStar_shatters {G : Set (X → Bool)} (hc : MeetClosed G)
    (A : Finset X) (htop : ∃ g∈G, ∀ x∈A,g x=true)
    (hspoke : ∀ x∈A, ∃ g∈G, g x=false ∧ ∀ y∈A,y≠x → g y=true) :
    Shatters G A := by
  classical
  obtain ⟨g,hg,hgA⟩ := htop
  have combine (N : Finset X) (hNA : N⊆A) :
      ∃ f∈G,(∀ x∈A,x∉N → f x=true) ∧ ∀ x∈N,f x=false := by
    induction N using Finset.induction_on with
    | empty => exact ⟨g,hg,fun x hx _ => hgA x hx,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨haA,hsA⟩ := Finset.insert_subset_iff.mp hNA
      obtain ⟨f,hf,hft,hff⟩ := ih hsA
      obtain ⟨p,hp,hpa,hpt⟩ := hspoke a haA
      refine ⟨fun x => f x && p x,hc f hf p hp,?_,?_⟩
      · intro x hx hnot
        have hxa : x≠a := fun he => hnot (he ▸ Finset.mem_insert_self _ _)
        have hns : x∉s := fun hs => hnot (Finset.mem_insert_of_mem hs)
        simp [hft x hx hns,hpt x hx hxa]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [hpa]
        · simp [hff x hx]
  intro b
  let N := A.filter (fun x => b x=false)
  obtain ⟨f,hf,hft,hff⟩ := combine N (Finset.filter_subset _ _)
  refine ⟨f,hf,?_⟩
  intro x hx
  cases he : b x
  · exact hff x (Finset.mem_filter.mpr ⟨hx,he⟩)
  · exact hft x hx (fun h => Bool.false_ne_true ((Finset.mem_filter.mp h).2.symm.trans he))

theorem signed_indexed_star_lower {G : Set (X → Bool)} {b : X → Bool} {k r : ℕ}
    (hc : SignedMeetClosed G b) (hr : VCAtMost G r)
    (a : Fin k → X) (g : X → Bool) (w : Fin k → X → Bool)
    (hg : g∈G) (hw : ∀ i,w i∈G)
    (ht : ∀ j,flipLabels b g (a j)=true)
    (hs : ∀ i j,flipLabels b (w i) (a j)=decide (i≠j)) : k≤r := by
  classical
  have hinj : Function.Injective a := by
    intro i j e
    by_contra hne
    have h1 := hs i i
    have h2 := hs i j
    rw [e] at h1
    simp [hne] at h1 h2
    exact Bool.false_ne_true (h1.symm.trans h2)
  let A := Finset.univ.image a
  have hA : A.card=k := by rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
  have htop : ∃ f∈flipClass b G,∀ x∈A,f x=true := by
    refine ⟨flipLabels b g,⟨⟨g,hg⟩,rfl⟩,?_⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact ht j
  have hspoke : ∀ x∈A,∃ f∈flipClass b G,f x=false ∧ ∀ y∈A,y≠x → f y=true := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨flipLabels b (w i),⟨⟨w i,hw i⟩,rfl⟩,by simpa using hs i i,?_⟩
    intro y hy hne
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    have hij : i≠j := fun e => hne (congrArg a e.symm)
    simpa [hij] using hs i j
  have hh := flipClass_vc b hr A (topStar_shatters (flip_meetClosed hc) A htop hspoke)
  rwa [hA] at hh

abbrev IncDomain (n k : ℕ) := {s : Finset (Fin n) // s.card≤k}

def incRow {n k : ℕ} (i : Fin n) (s : IncDomain n k) : Bool := decide (i∈s.val)

def IncidenceClass (n k : ℕ) : Set (IncDomain n k → Bool) := Set.range (@incRow n k)

theorem incidence_vc {n k d : ℕ} (hk : k<2^d) :
    VCAtMost (IncidenceClass n k) d := by
  classical
  intro A hA
  by_contra hnot
  have hlt : d<A.card := Nat.lt_of_not_ge hnot
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<A.card)
  let T := A.erase a
  let lab (v : ↑T → Bool) (x : IncDomain n k) : Bool :=
    if hx : x∈T then v ⟨x,hx⟩ else true
  have pick (v : ↑T → Bool) : ∃ i : Fin n, i∈a.val ∧ ∀ x∈A,incRow i x=lab v x := by
    obtain ⟨g,⟨i,rfl⟩,hfit⟩ := hA (lab v)
    refine ⟨i,?_,hfit⟩
    have he := hfit a ha
    simpa [incRow,lab,T] using he
  choose i hi hfit using pick
  let f (v : ↑T → Bool) : ↑a.val := ⟨i v,hi v⟩
  have hf : Function.Injective f := by
    intro v w he
    have he' : i v=i w := congrArg Subtype.val he
    funext x
    have hv := hfit v x.val (Finset.mem_of_mem_erase x.property)
    have hw := hfit w x.val (Finset.mem_of_mem_erase x.property)
    have hvw : lab v x.val=lab w x.val := hv.symm.trans (he' ▸ hw)
    simpa [lab,x.property] using hvw
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe] at hcard
  have hT : d≤T.card := by dsimp [T]; rw [Finset.card_erase_of_mem ha]; omega
  have hpow := Nat.pow_le_pow_right (by decide : 0<2) hT
  exact (Nat.not_le_of_lt hk) (hpow.trans (hcard.trans a.property))

theorem incidence_piece_star {n k r : ℕ} (hk : 0<k)
    {G : Set (IncDomain n k → Bool)} {b : IncDomain n k → Bool}
    (hc : SignedMeetClosed G b) (hr : VCAtMost G r)
    (S : Finset (Fin n)) (hS : ∀ i∈S,incRow i∈G)
    (hbig : k*(k+1)+1≤S.card) : k≤r := by
  classical
  have hcard : Fintype.card (Option (Fin k × Fin (k+1)))≤Fintype.card ↑S := by
    simpa [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using hbig
  let e : Option (Fin k × Fin (k+1)) ↪ ↑S :=
    (Fintype.equivFin _).toEmbedding.trans ((Fin.castLEEmb hcard).trans (Fintype.equivFin _).symm.toEmbedding)
  let idx (z : Option (Fin k × Fin (k+1))) : Fin n := (e z).val
  have he : Function.Injective idx := fun _ _ h => e.injective (Subtype.ext h)
  have hidx (z : Option (Fin k × Fin (k+1))) : incRow (idx z)∈G := hS _ (e z).property
  let grp (i : Fin k) (j : Fin (k+1)) : Fin n := idx (some (i,j))
  have hg (i : Fin k) : Function.Injective (grp i) := by
    intro a c h
    have hh := he h
    exact (Prod.mk.inj (Option.some.inj hh)).2
  let col (i : Fin k) (j : Fin (k+1)) : IncDomain n k :=
    ⟨(Finset.univ.erase j).image (grp i),by
      rw [Finset.card_image_of_injective _ (hg i),Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,Fintype.card_fin]
      omega⟩
  have hm (i : Fin k) (j t : Fin (k+1)) : grp i t∈(col i j).val ↔ t≠j := by
    simp [col,Finset.mem_image, hg i |>.eq_iff]
  have hout (i : Fin k) (j : Fin (k+1)) : idx none∉(col i j).val := by
    intro h
    obtain ⟨t,_,hh⟩ := Finset.mem_image.mp h
    have hh' := he hh
    contradiction
  have hother (i l : Fin k) (j t : Fin (k+1)) (hne : i≠l) :
      grp i t∉(col l j).val := by
    intro h
    obtain ⟨z,_,hh⟩ := Finset.mem_image.mp h
    exact hne (Prod.mk.inj (Option.some.inj (he hh))).1.symm
  by_cases hpos : ∃ i : Fin k,∀ j,b (col i j)=false
  · obtain ⟨i,hi⟩ := hpos
    let a (j : Fin k) := col i j.castSucc
    let g : IncDomain n k → Bool := incRow (grp i (Fin.last k))
    let w (j : Fin k) : IncDomain n k → Bool := incRow (grp i j.castSucc)
    apply signed_indexed_star_lower hc hr a g w (hidx _) (fun j => hidx _)
    · intro j
      have hne : Fin.last k≠j.castSucc := fun h => by have hh := congrArg Fin.val h; simp at hh; omega
      simp [flipLabels,a,g,incRow,hi,hm,hne]
    · intro j l
      have heq : j.castSucc≠l.castSucc ↔ j≠l := by simp
      simp [flipLabels,a,w,incRow,hi,hm,heq]
  · push Not at hpos
    choose j hj using hpos
    have hz (i : Fin k) : ∃ t : Fin (k+1),t≠j i := by
      by_cases h : (0 : Fin (k+1))=j i
      · refine ⟨⟨1,by omega⟩,?_⟩
        intro heq
        have hh := congrArg Fin.val (heq.trans h.symm)
        simp at hh
      · exact ⟨0,h⟩
    choose t ht using hz
    let a (i : Fin k) := col i (j i)
    let g : IncDomain n k → Bool := incRow (idx none)
    let w (i : Fin k) : IncDomain n k → Bool := incRow (grp i (t i))
    apply signed_indexed_star_lower hc hr a g w (hidx _) (fun i => hidx _)
    · intro i
      simp [flipLabels,a,g,incRow,hj,hout]
    · intro i l
      by_cases h : i=l
      · subst l
        simp [flipLabels,a,w,incRow,hj,hm,ht]
      · simp [flipLabels,a,w,incRow,hj,hother _ _ _ _ h,h]

theorem ambient_incidence_cover_lower {n k r m : ℕ} (hk : 0<k) (hr : r<k)
    (G : Fin m → Set (IncDomain n k → Bool)) (b : Fin m → IncDomain n k → Bool)
    (hclosed : ∀ i,SignedMeetClosed (G i) (b i)) (hvc : ∀ i,VCAtMost (G i) r)
    (hcover : IncidenceClass n k⊆⋃ i,G i) :
    n≤m*(k*(k+1)) := by
  classical
  let S (i : Fin m) := (Finset.univ : Finset (Fin n)).filter (fun j => incRow j∈G i)
  have hS (i : Fin m) : (S i).card≤k*(k+1) := by
    by_contra h
    have hh := incidence_piece_star hk (hclosed i) (hvc i) (S i)
      (fun j hj => (Finset.mem_filter.mp hj).2) (by omega)
    omega
  have hsub : (Finset.univ : Finset (Fin n))⊆Finset.univ.biUnion S := by
    intro j _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcover ⟨j,rfl⟩)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  calc
    n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (Finset.univ.biUnion S).card := Finset.card_le_card hsub
    _ ≤ ∑ i,(S i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m,k*(k+1) := Finset.sum_le_sum (fun i _ => hS i)
    _ = _ := by simp

theorem incidence_shatters {n k d : ℕ} (hn : 2^d≤n) (hk : 2^d-1≤k) :
    ∃ A : Finset (IncDomain n k),A.card=d ∧ Shatters (IncidenceClass n k) A := by
  classical
  have hcard : Fintype.card (Fin d → Bool)≤Fintype.card (Fin n) := by
    simpa [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hn
  let e : (Fin d → Bool) ↪ Fin n :=
    (Fintype.equivFin _).toEmbedding.trans ((Fin.castLEEmb hcard).trans (Fintype.equivFin _).symm.toEmbedding)
  let zero : Fin d → Bool := fun _ => false
  let col (i : Fin d) : IncDomain n k :=
    ⟨((Finset.univ : Finset (Fin d → Bool)).filter (fun v => v i=true)).image e,by
      have hsub : (Finset.univ : Finset (Fin d → Bool)).filter (fun v => v i=true)⊆
          Finset.univ.erase zero := by
        intro v hv
        refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
        intro he
        have ht := (Finset.mem_filter.mp hv).2
        rw [he] at ht
        contradiction
      apply Finset.card_image_le.trans
      apply (Finset.card_le_card hsub).trans
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fun,
        Fintype.card_fin,Fintype.card_bool]
      exact hk⟩
  have hm (v : Fin d → Bool) (i : Fin d) : e v∈(col i).val ↔ v i=true := by
    simp [col,e.injective.eq_iff]
  have hcol : Function.Injective col := by
    intro i j he
    by_contra hne
    let v (l : Fin d) := decide (l=i)
    have hi : e v∈(col i).val := (hm v i).mpr (by simp [v])
    have hj : v j=true := (hm v j).mp (he ▸ hi)
    simp [v,Ne.symm hne] at hj
  let A := Finset.univ.image col
  refine ⟨A,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hcol,Finset.card_univ,Fintype.card_fin]
  · intro b
    let v (i : Fin d) := b (col i)
    refine ⟨incRow (e v),⟨e v,rfl⟩,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    change decide (e v∈(col i).val)=v i
    cases hv : v i
    · have hn : ¬ e v∈(col i).val := fun h => Bool.false_ne_true (hv.symm.trans ((hm v i).mp h))
      simp [hn]
    · have hh := (hm v i).mpr hv
      simp [hh]

theorem no_linear_ambient_signedMeet_cover (C : ℕ) :
    ∃ d : ℕ, 0<d ∧ ∀ M : ℕ, ∃ n k : ℕ, k≤2^d ∧ VCAtMost (IncidenceClass n k) d ∧
      ¬ ∃ m : ℕ,m≤M ∧ ∃ (G : Fin m → Set (IncDomain n k → Bool))
        (b : Fin m → IncDomain n k → Bool),
        (∀ i,SignedMeetClosed (G i) (b i)) ∧ (∀ i,VCAtMost (G i) (C*d)) ∧
        IncidenceClass n k⊆⋃ i,G i := by
  let a := 2*C+2
  let d := a+a
  let k := 2^d-1
  have hbase (t : ℕ) : t+1≤2^t := by
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ]; omega
  have hpow : (a+1)*(a+1)≤2^d := by
    dsimp [d]
    rw [pow_add]
    exact Nat.mul_le_mul (hbase a) (hbase a)
  have hpol : C*d+1<(a+1)*(a+1) := by
    dsimp [d,a]
    nlinarith
  have hgt : C*d<k := by dsimp [k]; omega
  have hk : k<2^d := by dsimp [k]; have := hbase d; omega
  refine ⟨d,by dsimp [d,a]; omega,fun M => ⟨M*(k*(k+1))+1,k,hk.le,incidence_vc hk,?_⟩⟩
  rintro ⟨m,hm,G,b,hclosed,hvc,hcover⟩
  have hh := ambient_incidence_cover_lower (by omega : 0<k) hgt G b hclosed hvc hcover
  have hmul := Nat.mul_le_mul_right (k*(k+1)) hm
  omega

end SampleCompression.SeedResearch

-- SampleCompressionOneSidedFibers
namespace SampleCompression.SeedResearch
open SampleCompression.SideInformation
universe u
variable {X : Type u}

def OneSidedSmallFibers (H : Set (X → Bool)) (base : X → Bool) (t : ℕ) : Prop :=
  ∀ x,∃ C : Finset (X → Bool),C.card≤2^t ∧ ∀ h∈H,h x≠base x → h∈C

theorem small_pool_of_one_sided_fibers {H : Set (X → Bool)} {base : X → Bool} {t : ℕ}
    (hfib : OneSidedSmallFibers H base t) : SmallSeedPool H 1 t := by
  classical
  choose C hcard hc using hfib
  let pool (K : Sample X) := if h : K.Nonempty then C (Classical.choose h).1 else {base}
  refine ⟨pool,?_,?_⟩
  · intro K _
    by_cases h : K.Nonempty
    · simpa only [pool,dite_eq_left h] using hcard (Classical.choose h).1
    · simp only [pool,dite_eq_right h,Finset.card_singleton]
      exact Nat.one_le_pow _ _ (by decide)
  · intro S hs
    by_cases hb : Fits base S
    · refine ⟨∅,Finset.empty_subset _,by simp,base,?_,hb⟩
      simp [pool]
    · obtain ⟨g,hg,hfit⟩ := hs
      simp only [Fits,not_forall] at hb
      obtain ⟨x,y,hxy,hne⟩ := hb
      let K : Sample X := {(x,y)}
      have hK : K.Nonempty := ⟨(x,y),by simp [K]⟩
      have he : Classical.choose hK=(x,y) := Finset.mem_singleton.mp (Classical.choose_spec hK)
      have hgc : g∈C x := hc x g hg (fun heq => hne (heq.symm.trans (hfit x y hxy)))
      refine ⟨K,Finset.singleton_subset_iff.mpr hxy,by simp [K],g,?_,hfit⟩
      simpa only [pool,dite_eq_left hK,he] using hgc

theorem compressible_of_one_sided_fibers {H : Set (X → Bool)} {base : X → Bool} {t : ℕ}
    (hfib : OneSidedSmallFibers H base t) : Compressible H (3*t+12) := by
  have h := eliminate_all SampleCompression.FiniteTransport.bit_elimination
    (side_of_small_pool (small_pool_of_one_sided_fibers hfib))
  exact compressible_mono h (by omega)

theorem incidence_one_sided_fibers {n k t : ℕ} (hk : k≤2^t) :
    OneSidedSmallFibers (IncidenceClass n k) (fun _ => false) t := by
  classical
  intro x
  refine ⟨x.val.image incRow,Finset.card_image_le.trans (x.property.trans hk),?_⟩
  rintro _ ⟨i,rfl⟩ hne
  have hi : i∈x.val := by simpa [incRow] using hne
  exact Finset.mem_image.mpr ⟨i,hi,rfl⟩

theorem incidence_small_seed_pool {n k t : ℕ} (hk : k≤2^t) :
    SmallSeedPool (IncidenceClass n k) 1 t :=
  small_pool_of_one_sided_fibers (incidence_one_sided_fibers hk)

theorem incidence_compressible {n k d : ℕ} (hk : k≤2^d) (hd : 0<d) :
    Compressible (IncidenceClass n k) (15*d) := by
  have h := compressible_of_one_sided_fibers (incidence_one_sided_fibers (n:=n) hk)
  exact compressible_mono h (by omega)

theorem incidence_linear_separation (C : ℕ) :
    ∃ d : ℕ, ∀ M : ℕ, ∃ n k : ℕ,
      VCAtMost (IncidenceClass n k) d ∧ Compressible (IncidenceClass n k) (15*d) ∧
      ¬ ∃ m : ℕ,m≤M ∧ ∃ (G : Fin m → Set (IncDomain n k → Bool))
        (b : Fin m → IncDomain n k → Bool),
        (∀ i,SignedMeetClosed (G i) (b i)) ∧ (∀ i,VCAtMost (G i) (C*d)) ∧
        IncidenceClass n k⊆⋃ i,G i := by
  obtain ⟨d,hd,h⟩ := no_linear_ambient_signedMeet_cover C
  refine ⟨d,fun M => ?_⟩
  obtain ⟨n,k,hk,hvc,hn⟩ := h M
  exact ⟨n,k,hvc,incidence_compressible hk hd,hn⟩

end SampleCompression.SeedResearch

-- SampleCompressionAdaptiveFiber
namespace SampleCompression.SeedResearch
open SampleCompression.SideInformation
universe u
variable {X : Type u}

def DisagreementFiber (H : Set (X → Bool)) (base : X → Bool) (x : X) :
    Set (X → Bool) := {g | g∈H ∧ g x≠base x}

theorem adaptive_fiber_small_pool {H : Set (X → Bool)} {base : X → Bool}
    {r t L : ℕ} (hL : 2*(r+1)+1≤2^L)
    (hfib : ∀ x,SmallSeedPool (DisagreementFiber H base x) r t) :
    SmallSeedPool H (r+1) (t+L) := by
  classical
  choose P hPc hfit using hfib
  let Q (x : X) (K : Sample X) := if K.card≤r then P x K else ∅
  have hQ (x : X) (K : Sample X) : (Q x K).card≤2^t := by
    by_cases h : K.card≤r
    · simpa only [Q,ite_eq_left h] using hPc x K h
    · simp [Q,h]
  let add (U : Sample X) (z : X×Bool) := Q z.1 U ∪ Q z.1 (U.erase z)
  let pool (U : Sample X) := insert base (U.biUnion (add U))
  have hadd (U : Sample X) (z : X×Bool) : (add U z).card≤2^t+2^t :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (hQ _ _) (hQ _ _))
  refine ⟨pool,?_,?_⟩
  · intro U hU
    calc
      (pool U).card ≤ (U.biUnion (add U)).card+1 := Finset.card_insert_le _ _
      _ ≤ (∑ z∈U,(add U z).card)+1 := Nat.add_le_add_right Finset.card_biUnion_le _
      _ ≤ (∑ _z∈U,(2^t+2^t))+1 :=
        Nat.add_le_add_right (Finset.sum_le_sum (fun z _ => hadd U z)) _
      _ = U.card*(2^t+2^t)+1 := by simp
      _ ≤ (r+1)*(2^t+2^t)+1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hU) _
      _ ≤ (2*(r+1)+1)*2^t := by
        have hp : 1≤2^t := Nat.one_le_pow _ _ (by decide)
        calc
          _ ≤ (r+1)*(2^t+2^t)+2^t := Nat.add_le_add_left hp _
          _ = _ := by ring
      _ ≤ 2^L*2^t := Nat.mul_le_mul_right _ hL
      _ = 2^(t+L) := by rw [pow_add]; ring
  · intro S hs
    by_cases hb : Fits base S
    · exact ⟨∅,Finset.empty_subset _,by simp,base,Finset.mem_insert_self _ _,hb⟩
    · obtain ⟨g,hg,hgS⟩ := hs
      simp only [Fits,not_forall] at hb
      obtain ⟨x,y,hxy,hne⟩ := hb
      have hgf : g∈DisagreementFiber H base x :=
        ⟨hg,fun he => hne (he.symm.trans (hgS x y hxy))⟩
      obtain ⟨K,hKS,hKr,f,hf,hfS⟩ := hfit x S ⟨g,hgf,hgS⟩
      let z : X×Bool := (x,y)
      let U := insert z K
      have hzU : z∈U := Finset.mem_insert_self _ _
      have hUS : U⊆S := Finset.insert_subset_iff.mpr ⟨hxy,hKS⟩
      have hUr : U.card≤r+1 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hKr 1)
      have hQK : f∈Q x K := by simpa only [Q,ite_eq_left hKr] using hf
      have hin : f∈add U z := by
        by_cases hz : z∈K
        · have he : U=K := Finset.insert_eq_of_mem hz
          apply Finset.mem_union_left
          simpa only [he,z] using hQK
        · have he : U.erase z=K := by
            ext p
            simp only [U,Finset.mem_erase,Finset.mem_insert]
            constructor
            · rintro ⟨hne',he'|hp⟩
              · exact (hne' he').elim
              · exact hp
            · intro hp
              exact ⟨fun e => hz (e ▸ hp),Or.inr hp⟩
          apply Finset.mem_union_right
          simpa only [he,z] using hQK
      exact ⟨U,hUS,hUr,f,Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨z,hzU,hin⟩),hfS⟩

theorem adaptive_fiber_compressible {H : Set (X → Bool)} {base : X → Bool}
    {r t L : ℕ} (hL : 2*(r+1)+1≤2^L)
    (hfib : ∀ x,SmallSeedPool (DisagreementFiber H base x) r t) :
    Compressible H (9*(r+1)+3*(t+L)+3) :=
  eliminate_all SampleCompression.FiniteTransport.bit_elimination
    (side_of_small_pool (adaptive_fiber_small_pool hL hfib))

theorem small_pool_of_compressible {H : Set (X → Bool)} {r : ℕ}
    (h : Compressible H r) : SmallSeedPool H r 0 := by
  classical
  obtain ⟨enc,dec,hok⟩ := h
  refine ⟨fun K => {dec K},by simp,?_⟩
  intro S hs
  obtain ⟨hKS,hKr,hfit⟩ := hok S hs
  exact ⟨enc S,hKS,hKr,dec _,Finset.mem_singleton_self _,hfit⟩

theorem adaptive_fiber_of_local_compression {H : Set (X → Bool)} {base : X → Bool}
    {r L : ℕ} (hL : 2*(r+1)+1≤2^L)
    (hfib : ∀ x,Compressible (DisagreementFiber H base x) r) :
    Compressible H (9*(r+1)+3*L+3) := by
  simpa using adaptive_fiber_compressible (t:=0) hL
    (fun x => small_pool_of_compressible (hfib x))

def KeyedLocalCover (H : Set (X → Bool)) (F : Sample X → Set (X → Bool)) (a : ℕ) : Prop :=
  ∀ S,Realizable H S → ∃ K : Sample X,K⊆S ∧ K.card≤a ∧ Realizable (F K) S

theorem keyed_cover_small_pool {H : Set (X → Bool)} {F : Sample X → Set (X → Bool)}
    {a r t : ℕ} (hcover : KeyedLocalCover H F a)
    (hfam : ∀ K,SmallSeedPool (F K) r t) : SmallSeedPool H (a+r) (t+2*(a+r)) := by
  classical
  choose P hPc hfit using hfam
  let Q (K V : Sample X) := if V.card≤r then P K V else ∅
  have hQ (K V : Sample X) : (Q K V).card≤2^t := by
    by_cases h : V.card≤r
    · simpa only [Q,ite_eq_left h] using hPc K V h
    · simp [Q,h]
  let R (U K : Sample X) := U.powerset.biUnion (Q K)
  let pool (U : Sample X) := U.powerset.biUnion (R U)
  have hR (U K : Sample X) : (R U K).card≤2^U.card*2^t := by
    calc
      _ ≤ ∑ V∈U.powerset,(Q K V).card := Finset.card_biUnion_le
      _ ≤ ∑ _V∈U.powerset,2^t := Finset.sum_le_sum (fun V _ => hQ K V)
      _ = _ := by simp [Finset.card_powerset]
  refine ⟨pool,?_,?_⟩
  · intro U hU
    have hp : 2^U.card≤2^(a+r) := Nat.pow_le_pow_right (by decide) hU
    calc
      _ ≤ ∑ K∈U.powerset,(R U K).card := Finset.card_biUnion_le
      _ ≤ ∑ _K∈U.powerset,2^U.card*2^t := Finset.sum_le_sum (fun K _ => hR U K)
      _ = 2^U.card*(2^U.card*2^t) := by simp [Finset.card_powerset]
      _ ≤ 2^(a+r)*(2^(a+r)*2^t) := Nat.mul_le_mul hp (Nat.mul_le_mul_right _ hp)
      _ = 2^(t+2*(a+r)) := by
        rw [show t+2*(a+r)=t+(a+r)+(a+r) by omega]
        simp only [pow_add]
        ring
  · intro S hs
    obtain ⟨K,hKS,hKa,hreal⟩ := hcover S hs
    obtain ⟨V,hVS,hVr,g,hg,hgS⟩ := hfit K S hreal
    let U := K∪V
    have hUS : U⊆S := Finset.union_subset hKS hVS
    have hUc : U.card≤a+r := (Finset.card_union_le _ _).trans (Nat.add_le_add hKa hVr)
    have hK : K∈U.powerset := Finset.mem_powerset.mpr Finset.subset_union_left
    have hV : V∈U.powerset := Finset.mem_powerset.mpr Finset.subset_union_right
    have hQmem : g∈Q K V := by simpa only [Q,ite_eq_left hVr] using hg
    have hRmem : g∈R U K := Finset.mem_biUnion.mpr ⟨V,hV,hQmem⟩
    exact ⟨U,hUS,hUc,g,Finset.mem_biUnion.mpr ⟨K,hK,hRmem⟩,hgS⟩

theorem keyed_cover_compressible {H : Set (X → Bool)} {F : Sample X → Set (X → Bool)}
    {a r t : ℕ} (hcover : KeyedLocalCover H F a)
    (hfam : ∀ K,SmallSeedPool (F K) r t) :
    Compressible H (15*(a+r)+3*t+3) := by
  have h := eliminate_all SampleCompression.FiniteTransport.bit_elimination
    (side_of_small_pool (keyed_cover_small_pool hcover hfam))
  exact compressible_mono h (by omega)

theorem keyed_cover_of_local_compression {H : Set (X → Bool)} {F : Sample X → Set (X → Bool)}
    {a r : ℕ} (hcover : KeyedLocalCover H F a) (hfam : ∀ K,Compressible (F K) r) :
    Compressible H (15*(a+r)+3) := by
  simpa using keyed_cover_compressible (t:=0) hcover
    (fun K => small_pool_of_compressible (hfam K))

end SampleCompression.SeedResearch

-- SampleCompressionFiberDimensionObstruction
namespace SampleCompression.SeedResearch

abbrev SelectorDomain (d : ℕ) := Option (Bool×Fin d)

def selectorRow {d : ℕ} (a : Bool) (v : Fin d → Bool) : SelectorDomain d → Bool
  | none => a
  | some (b,i) => if b=a then v i else false

def SelectorClass (d : ℕ) : Set (SelectorDomain d → Bool) :=
  {g | ∃ a v,g=selectorRow a v}

theorem selectorClass_vc (d : ℕ) (hd : 0<d) : VCAtMost (SelectorClass d) d := by
  classical
  intro A hA
  by_cases hn : none∈A
  · have hsub : A⊆{none} := by
      intro x hx
      cases x with
      | none => simp
      | some p =>
        rcases p with ⟨b,i⟩
        let lab (x : SelectorDomain d) : Bool := if x=none then !b else true
        obtain ⟨g,⟨a,v,rfl⟩,hfit⟩ := hA lab
        have ha : a=!b := by simpa [selectorRow,lab] using hfit none hn
        have hne : b≠a := by rw [ha]; cases b <;> decide
        have hh := hfit (some (b,i)) hx
        simp [selectorRow,lab,hne] at hh
    have hcard := Finset.card_le_card hsub
    have hcard' : A.card≤1 := by simpa using hcard
    omega
  · obtain ⟨g,⟨a,v,rfl⟩,hfit⟩ := hA (fun _ => true)
    let B := Finset.univ.image (fun i : Fin d => (some (a,i) : SelectorDomain d))
    have hsub : A⊆B := by
      intro x hx
      cases x with
      | none => exact (hn hx).elim
      | some p =>
        rcases p with ⟨b,i⟩
        have he : b=a := by
          by_contra hne
          have hh := hfit (some (b,i)) hx
          simp [selectorRow,hne] at hh
        subst b
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem selectorFiber_shatters (d : ℕ) (base : SelectorDomain d → Bool) :
    ∃ A : Finset (SelectorDomain d),A.card=d ∧
      Shatters (DisagreementFiber (SelectorClass d) base none) A := by
  classical
  let a := !base none
  let c (i : Fin d) : SelectorDomain d := some (a,i)
  let A := Finset.univ.image c
  refine ⟨A,?_,?_⟩
  · have hc : Function.Injective c := by
      intro i j he
      exact (Prod.mk.inj (Option.some.inj he)).2
    rw [Finset.card_image_of_injective _ hc,Finset.card_univ,Fintype.card_fin]
  · intro b
    let v (i : Fin d) := b (c i)
    refine ⟨selectorRow a v,⟨⟨a,v,rfl⟩,?_⟩,?_⟩
    · change a≠base none
      dsimp [a]
      cases base none <;> decide
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      change selectorRow a v (some (a,i))=v i
      simp [selectorRow]

theorem no_uniform_fiber_vc_drop (d : ℕ) (hd : 0<d) :
    VCAtMost (SelectorClass d) d ∧
      ∀ base : SelectorDomain d → Bool,
        ¬ VCAtMost (DisagreementFiber (SelectorClass d) base none) (d-1) := by
  refine ⟨selectorClass_vc d hd,?_⟩
  intro base h
  obtain ⟨A,he,hsh⟩ := selectorFiber_shatters d base
  have hh := h A hsh
  omega

end SampleCompression.SeedResearch

-- SampleCompressionSubquadraticBudget
namespace SampleCompression.SeedResearch
open SampleCompression.SideInformation
universe u
variable {X : Type u}

def SubquadraticBudget (d l : ℕ) : ℕ := d*(d/l+1)

theorem square_le_pow_two (l : ℕ) (hl : 4≤l) : l^2≤2^l := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases h : 4≤l
    · have hh := ih h
      have ht : 4*l≤l*l := Nat.mul_le_mul_right l h
      have hsmall : 2*l+1≤l^2 := by rw [pow_two]; omega
      calc
        (l+1)^2 ≤ 2*l^2 := by nlinarith only [hsmall]
        _ ≤ 2*2^l := Nat.mul_le_mul_left _ hh
        _ = 2^(l+1) := by rw [pow_succ]; ring
    · have he : l=3 := by omega
      subst l
      decide

theorem log_square_le_dimension {d l : ℕ} (hl : 4≤l) (hd : 2^l≤d) : l^2≤d :=
  (square_le_pow_two l hl).trans hd

theorem constant_slack_terminal_budget {d l A : ℕ}
    (hl : 0<l) (hsq : l^2≤d) (hA : 0<A) :
    ∃ J D : ℕ, 0<D ∧ (J:ℝ)/D≤1/(A:ℝ) ∧
      (A:ℝ)*d < (J:ℝ)*((l:ℝ)/A) ∧
      J*(A*D*l)+A*D*l*l≤(2*A^6+A^4)*SubquadraticBudget d l := by
  let n := d/l+1
  let J := A^2*n
  let D := A*J
  have hn : 0<n := Nat.succ_pos _
  have hJ : 0<J := Nat.mul_pos (Nat.pow_pos hA) hn
  have hD : 0<D := Nat.mul_pos hA hJ
  have hdiv := Nat.div_add_mod d l
  have hmod := Nat.mod_lt d hl
  have he : n*l=l*(d/l)+l := by dsimp [n]; ring
  have hnl : d<n*l := by rw [he]; omega
  have hnl' : n*l≤d+l := by rw [he]; omega
  have hld : l≤d := (by simpa [pow_two] using Nat.mul_le_mul_left l (show 1≤l by omega) : l≤l^2).trans hsq
  have hnl2 : n*l≤2*d := by omega
  have hround : n^2*l≤2*d*n := by
    calc
      n^2*l = (n*l)*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n hnl2
  have hfinish : n*l*l≤d*n := by
    calc
      n*l*l = l^2*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n hsq
  have ha : 0<(A:ℝ) := by exact_mod_cast hA
  have hj : 0<(J:ℝ) := by exact_mod_cast hJ
  refine ⟨J,D,hD,?_,?_,?_⟩
  · have he : (D:ℝ)=(A:ℝ)*J := by dsimp [D]; push_cast; rfl
    rw [he]
    apply le_of_eq
    field_simp [ha.ne',hj.ne']
  · have he : (J:ℝ)*((l:ℝ)/A)=(A:ℝ)*((n:ℝ)*l) := by
      dsimp [J]
      push_cast
      field_simp [ha.ne']
    rw [he]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hnl) ha
  · calc
      _ = A^6*(n^2*l)+A^4*(n*l*l) := by dsimp [D,J]; ring
      _ ≤ A^6*(2*d*n)+A^4*(d*n) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hround) (Nat.mul_le_mul_left _ hfinish)
      _ = (2*A^6+A^4)*SubquadraticBudget d l := by dsimp [SubquadraticBudget,n]; ring

theorem compressible_of_subquadratic_prior {H : Set (X → Bool)} {d l A r B : ℕ}
    (hl : 0<l) (hsq : l^2≤d)
    (hr : r≤A*SubquadraticBudget d l) (hB : B≤A*d*l)
    (hp : PriorSeedPool H r B) :
    Compressible H (105*A*SubquadraticBudget d l+3) := by
  have hld : l≤d/l := (Nat.le_div_iff_mul_le hl).mpr (by simpa [pow_two] using hsq)
  have hb : B≤A*SubquadraticBudget d l := by
    apply hB.trans
    unfold SubquadraticBudget
    calc
      A*d*l ≤ A*d*(d/l+1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  apply compressible_mono (compressible_of_prior_pool hp)
  calc
    _ ≤ 15*(A*SubquadraticBudget d l+6*(A*SubquadraticBudget d l))+3 := by omega
    _ = _ := by ring

end SampleCompression.SeedResearch

-- SampleCompressionEntropySlackObstruction
namespace SampleCompression.SeedResearch
universe u
open scoped BigOperators

noncomputable def rowEntropy {I : Type u} [Fintype I] (p : I → ℝ) : ℝ :=
  ∑ i, -p i * Real.log (p i)

theorem neg_mul_log_le_one {x : ℝ} (hx : 0≤x) : -x*Real.log x≤1 := by
  rcases hx.eq_or_lt with he | hp
  · simp [← he]
  · have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hh
    have h := mul_le_mul_of_nonneg_left hh hp.le
    rw [mul_sub,mul_inv_cancel₀ hp.ne',mul_one] at h
    linarith

theorem partial_entropy_le {I : Type u} [Fintype I] [Nonempty I]
    (p : I → ℝ) (hp : ∀ i,0≤p i) :
    rowEntropy p ≤ -(∑ i,p i)*Real.log (∑ i,p i)+(∑ i,p i)*Real.log (Fintype.card I) := by
  classical
  let s := ∑ i,p i
  let N : ℝ := Fintype.card I
  have hN : 0<N := by dsimp [N]; exact_mod_cast (show 0<Fintype.card I from Fintype.card_pos)
  have hs : 0≤s := Finset.sum_nonneg (fun i _ => hp i)
  change rowEntropy p≤-s*Real.log s+s*Real.log N
  rcases hs.eq_or_lt with he | hs'
  · have hz (i : I) : p i=0 := by
      have h := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => hp j) (Finset.mem_univ i)
      exact le_antisymm (h.trans_eq he.symm) (hp i)
    simp [rowEntropy,hz,← he]
  · let q := s/N
    have hq : 0<q := div_pos hs' hN
    have hpt (i : I) : -p i*Real.log (p i)≤q-p i-p i*Real.log q := by
      rcases (hp i).eq_or_lt with he | hi
      · simp [← he,hq.le]
      · have hh := Real.log_le_sub_one_of_pos (div_pos hq hi)
        rw [Real.log_div hq.ne' hi.ne'] at hh
        have h := mul_le_mul_of_nonneg_left hh hi.le
        have hc : p i*(q/p i-1)=q-p i := by field_simp [hi.ne']
        rw [hc] at h
        linarith
    calc
      _ ≤ ∑ i,(q-p i-p i*Real.log q) := Finset.sum_le_sum (fun i _ => hpt i)
      _ = -s*Real.log q := by
        rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul]
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        change N*q-s-s*Real.log q = _
        have h : N*q=s := by dsimp [q]; field_simp
        rw [h]
        ring
      _ = _ := by dsimp [q]; rw [Real.log_div hs'.ne' hN.ne']; ring

theorem switch_mass_entropy_upper {I : Type u} [Fintype I] [Nonempty I]
    (p : Option I → ℝ) (hp : ∀ i,0≤p i)
    {δ : ℝ} (hδ : ∑ i : I,p (some i)≤δ) :
    rowEntropy p≤2+δ*Real.log (Fintype.card I) := by
  classical
  let s := ∑ i : I,p (some i)
  have hlog : 0≤Real.log (Fintype.card I : ℝ) := Real.log_nonneg (by
    exact_mod_cast Fintype.card_pos)
  have hs : 0≤s := Finset.sum_nonneg (fun i _ => hp (some i))
  have hb := neg_mul_log_le_one (hp none)
  have ha := neg_mul_log_le_one hs
  have hi := partial_entropy_le (fun i : I => p (some i)) (fun i => hp (some i))
  have hmm := mul_le_mul_of_nonneg_right hδ hlog
  unfold rowEntropy at *
  rw [Fintype.sum_option]
  linarith

noncomputable def switchUniform {I : Type u} [Fintype I] (δ : ℝ) : Option I → ℝ
  | none => 1-δ
  | some _ => δ/(Fintype.card I : ℝ)

theorem switchUniform_law {I : Type u} [Fintype I] [Nonempty I]
    {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1) :
    (∀ i,0≤switchUniform (I:=I) δ i) ∧ (∑ i,switchUniform (I:=I) δ i)=1 ∧
      (∑ i : I,switchUniform δ (some i))=δ := by
  classical
  have hN : 0<(Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : (∑ i : I,switchUniform δ (some i))=δ := by
    simp only [switchUniform,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
  refine ⟨?_,?_,hs⟩
  · intro i
    cases i with
    | none => exact sub_nonneg.mpr hδ'
    | some i => exact div_nonneg hδ hN.le
  · rw [Fintype.sum_option,hs]
    simp [switchUniform]

theorem switchUniform_entropy_lower {I : Type u} [Fintype I] [Nonempty I]
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    δ*Real.log (Fintype.card I)≤rowEntropy (switchUniform (I:=I) δ) := by
  classical
  let N : ℝ := Fintype.card I
  have hN : 0<N := by dsimp [N]; exact_mod_cast (show 0<Fintype.card I from Fintype.card_pos)
  have hbase : 0≤-(1-δ)*Real.log (1-δ) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
  have hactive : 0≤-δ*Real.log δ :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.log_nonpos hδ.le hδ'.le)
  unfold rowEntropy
  rw [Fintype.sum_option]
  simp only [switchUniform,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change δ*Real.log N≤-(1-δ)*Real.log (1-δ)+N*(-(δ/N)*Real.log (δ/N))
  rw [Real.log_div hδ.ne' hN.ne']
  have he : N*(-(δ/N)*(Real.log δ-Real.log N))=-δ*Real.log δ+δ*Real.log N := by
    field_simp
    ring
  rw [he]
  linarith

abbrev SwitchDomain (d n : ℕ) := Option (Fin d×Fin n)
abbrev SwitchIndex (d n : ℕ) := Option (Fin d→Fin n)

def switchRow {d n : ℕ} (i : SwitchIndex d n) (x : SwitchDomain d n) : Bool :=
  match i,x with
  | none,_ => false
  | some _,none => true
  | some f,some (j,k) => decide (f j=k)

def SwitchClass (d n : ℕ) : Set (SwitchDomain d n → Bool) := Set.range (@switchRow d n)

theorem switchClass_vc (d n : ℕ) (hd : 0<d) : VCAtMost (SwitchClass d n) d := by
  classical
  intro A hA
  by_cases hgate : none∈A
  · have hsub : A⊆{none} := by
      intro x hx
      cases x with
      | none => simp
      | some p =>
        let lab (x : SwitchDomain d n) : Bool := if x=none then false else true
        obtain ⟨g,⟨i,rfl⟩,hfit⟩ := hA lab
        cases i with
        | none => have hh := hfit (some p) hx; simp [switchRow,lab] at hh
        | some f => have hh := hfit none hgate; simp [switchRow,lab] at hh
    have hcard : A.card≤1 := by simpa using Finset.card_le_card hsub
    omega
  · obtain ⟨g,⟨i,rfl⟩,hfit⟩ := hA (fun _ => true)
    cases i with
    | none =>
      have hzero : A=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by
        have hh := hfit x hx
        simp [switchRow] at hh)
      simp [hzero]
    | some f =>
      let B := Finset.univ.image (fun j : Fin d => (some (j,f j) : SwitchDomain d n))
      have hsub : A⊆B := by
        intro x hx
        cases x with
        | none => exact (hgate hx).elim
        | some p =>
          rcases p with ⟨j,k⟩
          have he : f j=k := by simpa [switchRow] using hfit (some (j,k)) hx
          exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw [he]⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem switchRow_injective (d n : ℕ) : Function.Injective (@switchRow d n) := by
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b => have hh := congrFun h none; simp [switchRow] at hh
  | some a =>
    cases j with
    | none => have hh := congrFun h none; simp [switchRow] at hh
    | some b =>
      congr
      funext k
      have hh := congrFun h (some (k,a k))
      have hb : b k=a k := by simpa [switchRow] using hh
      exact hb.symm

noncomputable def switchError {d n : ℕ} (p : SwitchIndex d n → ℝ) (x : SwitchDomain d n) :=
  ∑ i,if switchRow i x then p i else 0

theorem switch_error_gate {d n : ℕ} (p : SwitchIndex d n → ℝ) :
    switchError p none = ∑ i : Fin d→Fin n,p (some i) := by
  classical
  rw [switchError,Fintype.sum_option]
  simp [switchRow]

theorem switch_error_le_mass {d n : ℕ} (p : SwitchIndex d n → ℝ)
    (hp : ∀ i,0≤p i) (x : SwitchDomain d n) :
    switchError p x≤∑ i : Fin d→Fin n,p (some i) := by
  classical
  have h0 : switchRow (none : SwitchIndex d n) x=false := rfl
  rw [switchError,Fintype.sum_option,h0]
  simp only [Bool.false_eq_true,ite_false,zero_add]
  apply Finset.sum_le_sum
  intro i _
  split <;> simp [hp]

theorem switched_product_entropy_upper {d n : ℕ} (hn : 0<n)
    (p : SwitchIndex d n → ℝ) (hp : ∀ i,0≤p i) {δ : ℝ}
    (hδ : switchError p none≤δ) :
    rowEntropy p≤2+δ*d*Real.log n := by
  classical
  let _ : Nonempty (Fin d→Fin n) := ⟨fun _ => ⟨0,hn⟩⟩
  have hm := switch_mass_entropy_upper p hp (switch_error_gate p ▸ hδ)
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at hm
  linarith

theorem switched_product_entropy_witness {d n : ℕ} (hn : 0<n) {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) :
    ∃ p : SwitchIndex d n → ℝ,(∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧
      (∀ x,switchError p x≤δ) ∧ δ*d*Real.log n≤rowEntropy p := by
  classical
  let _ : Nonempty (Fin d→Fin n) := ⟨fun _ => ⟨0,hn⟩⟩
  let p := switchUniform (I:=Fin d→Fin n) δ
  obtain ⟨hp,ht,hm⟩ := switchUniform_law (I:=Fin d→Fin n) hδ.le hδ'.le
  refine ⟨p,hp,ht,fun x => (switch_error_le_mass p hp x).trans_eq hm,?_⟩
  have hh := switchUniform_entropy_lower (I:=Fin d→Fin n) hδ hδ'
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at hh
  linarith

theorem switched_slack_gap {d : ℕ} (hd : 1<d) :
    (∀ p : SwitchIndex d d → ℝ,(∀ i,0≤p i) →
      switchError p none≤1/Real.log d → rowEntropy p≤2+d) ∧
    ∃ p : SwitchIndex d d → ℝ,(∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧
      (∀ x,switchError p x≤1/64) ∧ (d:ℝ)*Real.log d/64≤rowEntropy p := by
  have hn : 0<d := by omega
  have hlog : 0<Real.log (d:ℝ) := Real.log_pos (by exact_mod_cast hd)
  refine ⟨?_,?_⟩
  · intro p hp h
    have hbound := switched_product_entropy_upper hn p hp h
    have he : 1/Real.log (d:ℝ)*d*Real.log d=d := by field_simp
    rw [he] at hbound
    exact hbound
  · obtain ⟨p,hp,ht,he,hh⟩ := switched_product_entropy_witness (d:=d) (n:=d) hn
      (δ:=(1:ℝ)/64) (by norm_num) (by norm_num)
    exact ⟨p,hp,ht,he,by linarith⟩

theorem switch_gate_fixed_entropy_zero {d n : ℕ} (p : SwitchIndex d n → ℝ)
    (hp : ∀ i,0≤p i) (ht : (∑ i,p i)=1) (hgate : switchError p none=0) :
    rowEntropy p=0 := by
  classical
  rw [switch_error_gate] at hgate
  have hz (i : Fin d→Fin n) : p (some i)=0 := by
    have hh := Finset.single_le_sum
      (fun j (_ : j∈Finset.univ) => hp (some j)) (Finset.mem_univ i)
    rw [hgate] at hh
    exact le_antisymm hh (hp (some i))
  rw [Fintype.sum_option,hgate,add_zero] at ht
  rw [rowEntropy,Fintype.sum_option,ht]
  simp [hz]

end SampleCompression.SeedResearch

-- SampleCompressionCommonPrice
namespace SampleCompression.SeedResearch
universe u v
open scoped BigOperators

noncomputable def meanCost {I : Type u} [Fintype I] (p c : I → ℝ) : ℝ :=
  ∑ i,p i*c i

theorem meanCost_le_add {I : Type u} [Fintype I] {p c c' : I → ℝ} {η : ℝ}
    (hp : ∀ i,0≤p i) (hp1 : (∑ i,p i)=1) (hc : ∀ i,c i≤c' i+η) :
    meanCost p c≤meanCost p c'+η := by
  unfold meanCost
  calc
    _ ≤ ∑ i,p i*(c' i+η) := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hc i) (hp i))
    _ = _ := by simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp1,one_mul]

theorem approximate_price_transfer {I : Type u} [Fintype I]
    {p q c c' : I → ℝ} {η : ℝ}
    (hp : ∀ i,0≤p i) (hp1 : (∑ i,p i)=1)
    (hq : ∀ i,0≤q i) (hq1 : (∑ i,q i)=1)
    (happrox : ∀ i,|c i-c' i|≤η) (heq : meanCost p c'=meanCost q c') :
    meanCost p c-meanCost q c≤2*η := by
  have h₁ := meanCost_le_add (c:=c) (c':=c') (η:=η) hp hp1 (fun i => by linarith only [(abs_le.mp (happrox i)).2])
  have h₂ := meanCost_le_add (c:=c') (c':=c) (η:=η) hq hq1 (fun i => by linarith only [(abs_le.mp (happrox i)).1])
  linarith

noncomputable def priceCost {I : Type u} {X : Type v} [Fintype X]
    (price : X → ℝ) (err : I → X → ℝ) (i : I) : ℝ := ∑ x,price x*err i x

noncomputable def columnMean {I : Type u} {X : Type v} [Fintype I]
    (p : I → ℝ) (err : I → X → ℝ) (x : X) : ℝ := ∑ i,p i*err i x

theorem mean_price_exchange {I : Type u} {X : Type v} [Fintype I] [Fintype X]
    (p : I → ℝ) (price : X → ℝ) (err : I → X → ℝ) :
    meanCost p (priceCost price err)=∑ x,price x*columnMean p err x := by
  classical
  unfold meanCost priceCost columnMean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sparse_price_mean_eq {I : Type u} {X : Type v} [Fintype I] [Fintype X]
    {p q : I → ℝ} (μ : X → ℝ) (err : I → X → ℝ)
    (hmatch : ∀ x,μ x≠0 → columnMean p err x=columnMean q err x) :
    meanCost p (priceCost μ err)=meanCost q (priceCost μ err) := by
  rw [mean_price_exchange,mean_price_exchange]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : μ x=0
  · simp [h]
  · rw [hmatch x h]

theorem common_price_cap_transfer {I : Type u} {X : Type v} [Fintype I] [Fintype X]
    {p q : I → ℝ} (price μ : X → ℝ) (err : I → X → ℝ) {E Ent η : ℝ}
    (hp : ∀ i,0≤p i) (hp1 : (∑ i,p i)=1)
    (hq : ∀ i,0≤q i) (hq1 : (∑ i,q i)=1)
    (happrox : ∀ i,|priceCost price err i-priceCost μ err i|≤η)
    (hmatch : ∀ x,μ x≠0 → columnMean p err x=columnMean q err x)
    (hcap : Ent≤E+meanCost p (priceCost price err)-meanCost q (priceCost price err)) :
    Ent≤E+2*η := by
  have hh := approximate_price_transfer hp hp1 hq hq1 happrox (sparse_price_mean_eq μ err hmatch)
  linarith

theorem common_price_mass_lower {I : Type u} {X : Type v} [Fintype I] [Fintype X]
    (price : X → ℝ) (a : I → X → ℝ) {k gap : ℝ}
    (hprice : ∀ x,0≤price x)
    (hcol : ∀ x,(∑ i,a i x)≤k)
    (hrow : ∀ i,gap≤∑ x,price x*a i x) :
    (Fintype.card I:ℝ)*gap≤k*(∑ x,price x) := by
  classical
  calc
    _ = ∑ _i : I,gap := by simp
    _ ≤ ∑ i : I,∑ x,price x*a i x := Finset.sum_le_sum (fun i _ => hrow i)
    _ = ∑ x,price x*(∑ i,a i x) := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ x,price x*k := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hcol x) (hprice x))
    _ = _ := by rw [← Finset.sum_mul,mul_comm]

end SampleCompression.SeedResearch

-- SampleCompressionMultiGateObstruction
namespace SampleCompression.SeedResearch

abbrev MultiGateDomain (m k d n : ℕ) := IncDomain m k ⊕ (Fin m × (Fin d × Fin n))
abbrev MultiGateIndex (m d n : ℕ) := Option (Fin m × (Fin d → Fin n))

def multiGateRow {m k d n : ℕ} (i : MultiGateIndex m d n) (x : MultiGateDomain m k d n) : Bool :=
  match i,x with
  | none,_ => false
  | some (b,_),Sum.inl G => decide (b∈G.val)
  | some (b,f),Sum.inr (c,j,t) => decide (b=c) && decide (f j=t)

def MultiGateClass (m k d n : ℕ) : Set (MultiGateDomain m k d n → Bool) :=
  Set.range (@multiGateRow m k d n)

theorem multigate_class_vc {m k d n : ℕ} (hk : k<2^d) :
    VCAtMost (MultiGateClass m k d n) d := by
  classical
  intro A hA
  by_cases hex : ∃ p : Fin m × (Fin d × Fin n),Sum.inr p∈A
  · obtain ⟨⟨i,j,t⟩,hx⟩ := hex
    obtain ⟨g,⟨o,rfl⟩,hfit⟩ := hA (fun _ => true)
    cases o with
    | none => have hh := hfit (Sum.inr (i,j,t)) hx; simp [multiGateRow] at hh
    | some o =>
      rcases o with ⟨b,f⟩
      have hb : b=i := by
        have hh := hfit (Sum.inr (i,j,t)) hx
        simp [multiGateRow] at hh
        exact hh.1
      have hgate (G : IncDomain m k) : Sum.inl G∉A := by
        intro hG
        let lab (x : MultiGateDomain m k d n) :=
          if x=Sum.inl G then !(decide (b∈G.val)) else true
        obtain ⟨g,⟨u,rfl⟩,hf⟩ := hA lab
        cases u with
        | none => have hh := hf (Sum.inr (i,j,t)) hx; simp [multiGateRow,lab] at hh
        | some u =>
          rcases u with ⟨c,v⟩
          have hc : c=i := by
            have hh := hf (Sum.inr (i,j,t)) hx
            simp [multiGateRow,lab] at hh
            exact hh.1
          have hh := hf (Sum.inl G) hG
          rw [hc,← hb] at hh
          by_cases hm : b∈G.val <;> simp [multiGateRow,lab,hm] at hh
      let B := Finset.univ.image (fun l : Fin d => (Sum.inr (b,l,f l) : MultiGateDomain m k d n))
      have hsub : A⊆B := by
        intro x hmem
        cases x with
        | inl G => exact (hgate G hmem).elim
        | inr p =>
          rcases p with ⟨c,l,v⟩
          have hh := hfit (Sum.inr (c,l,v)) hmem
          simp [multiGateRow] at hh
          exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,by rw [hh.1,hh.2]⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · have hgate (x : MultiGateDomain m k d n) (hx : x∈A) :
        ∃ G : IncDomain m k,x=Sum.inl G := by
      cases x with
      | inl G => exact ⟨G,rfl⟩
      | inr p => exact (hex ⟨p,hx⟩).elim
    by_contra hn
    have hlt : d<A.card := Nat.lt_of_not_ge hn
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<A.card)
    obtain ⟨G,rfl⟩ := hgate a ha
    let T := A.erase (Sum.inl G)
    let lab (v : ↑T → Bool) (x : MultiGateDomain m k d n) : Bool :=
      if hx : x∈T then v ⟨x,hx⟩ else true
    have pick (v : ↑T → Bool) :
        ∃ i : Fin m,i∈G.val ∧ ∀ x∈A,∀ B : IncDomain m k,x=Sum.inl B →
          incRow i B=lab v x := by
      obtain ⟨g,⟨o,rfl⟩,hf⟩ := hA (lab v)
      cases o with
      | none => have hh := hf (Sum.inl G) ha; simp [multiGateRow,lab,T] at hh
      | some p =>
        rcases p with ⟨i,f⟩
        have hi : i∈G.val := by simpa [multiGateRow,lab,T] using hf (Sum.inl G) ha
        refine ⟨i,hi,?_⟩
        intro x hx B he
        subst x
        exact hf (Sum.inl B) hx
    choose i hi hf using pick
    let f (v : ↑T → Bool) : ↑G.val := ⟨i v,hi v⟩
    have hInj : Function.Injective f := by
      intro v w he
      have hEq : i v=i w := congrArg Subtype.val he
      funext x
      have hxA := Finset.mem_of_mem_erase x.property
      obtain ⟨B,hB⟩ := hgate x.val hxA
      have hv := hf v x.val hxA B hB
      have hw := hf w x.val hxA B hB
      have hh : lab v x.val=lab w x.val := hv.symm.trans (hEq ▸ hw)
      simpa [lab,x.property] using hh
    have hcard := Fintype.card_le_of_injective f hInj
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe] at hcard
    have hT : d≤T.card := by dsimp [T]; rw [Finset.card_erase_of_mem ha]; omega
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) hT
    exact (Nat.not_le_of_lt hk) (hpow.trans (hcard.trans G.property))

def columnBranches {m k d n : ℕ} (x : MultiGateDomain m k d n) : Finset (Fin m) :=
  match x with
  | Sum.inl G => G.val
  | Sum.inr (b,_,_) => {b}

theorem columnBranches_card {m k d n : ℕ} (hk : 0<k) (x : MultiGateDomain m k d n) :
    (columnBranches x).card≤k := by
  cases x with
  | inl G => exact G.property
  | inr p => simpa [columnBranches] using (show 1≤k by omega)

theorem branch_off_support {m k d n : ℕ} (b : Fin m) (f : Fin d→Fin n)
    (x : MultiGateDomain m k d n) (h : b∉columnBranches x) :
    multiGateRow (some (b,f)) x=false := by
  cases x with
  | inl G => simpa [columnBranches,multiGateRow] using h
  | inr p => rcases p with ⟨c,j,t⟩; simp [columnBranches] at h; simp [multiGateRow,h]

theorem multigate_uncovered_branch {m k d n : ℕ} (hk : 0<k)
    (P : Finset (MultiGateDomain m k d n)) (hP : P.card*k<m) :
    ∃ b : Fin m,∀ x∈P,b∉columnBranches x := by
  classical
  let W := P.biUnion columnBranches
  have hW : W.card≤P.card*k := by
    calc
      _ ≤ ∑ x∈P,(columnBranches x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x∈P,k := Finset.sum_le_sum (fun x _ => columnBranches_card hk x)
      _ = _ := by simp
  have hex : ∃ b : Fin m,b∉W := by
    by_contra! hn
    have h : (Finset.univ : Finset (Fin m))⊆W := fun x _ => hn x
    have hh := Finset.card_le_card h
    rw [Finset.card_univ,Fintype.card_fin] at hh
    omega
  obtain ⟨b,hb⟩ := hex
  exact ⟨b,fun x hx hxb => hb (Finset.mem_biUnion.mpr ⟨x,hx,hxb⟩)⟩

noncomputable def branchCharge {m k d n : ℕ} (b : Fin m)
    (x : MultiGateDomain m k d n) : ℝ :=
  match x with
  | Sum.inl G => if b∈G.val then 1 else 0
  | Sum.inr (c,_,_) => if b=c then 1/(n:ℝ) else 0

theorem branchCharge_sum {m k d n : ℕ} (hk : 0<k) (hn : 0<n)
    (x : MultiGateDomain m k d n) : (∑ b : Fin m,branchCharge b x)≤(k:ℝ) := by
  classical
  cases x with
  | inl G =>
    simp only [branchCharge]
    rw [← Finset.sum_filter]
    simpa using (show (G.val.card:ℝ)≤k by exact_mod_cast G.property)
  | inr p =>
    rcases p with ⟨c,j,t⟩
    simp only [branchCharge,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have hh : 1≤(n:ℝ) := by exact_mod_cast hn
    have hh' : 1≤(k:ℝ) := by exact_mod_cast hk
    exact (div_le_one (by positivity)).mpr hh |>.trans hh'

theorem multigate_common_price_lower {m k d n : ℕ} (hk : 0<k) (hn : 0<n)
    (price : MultiGateDomain m k d n → ℝ) {gap : ℝ}
    (hprice : ∀ x,0≤price x)
    (hrow : ∀ b : Fin m,gap≤∑ x,price x*branchCharge b x) :
    (m:ℝ)*gap≤(k:ℝ)*(∑ x,price x) := by
  simpa only [Fintype.card_fin] using
    common_price_mass_lower price branchCharge hprice (branchCharge_sum hk hn) hrow

theorem multigate_small_seed_pool {m k d n : ℕ} (hk : 0<k) (hk' : k≤2^d) :
    SmallSeedPool (MultiGateClass m k d n) (d+1) (d+(d+1)) := by
  classical
  let B (U : Sample (MultiGateDomain m k d n)) :=
    U.biUnion (fun z => columnBranches z.1)
  let dec (U : Sample (MultiGateDomain m k d n)) (b : Fin m)
      (x : MultiGateDomain m k d n) : Bool :=
    match x with
    | Sum.inl G => decide (b∈G.val)
    | Sum.inr p => decide ((Sum.inr p,true)∈U)
  let pool (U : Sample (MultiGateDomain m k d n)) :=
    insert (fun _ => false) ((B U).image (dec U))
  refine ⟨pool,?_,?_⟩
  · intro U hU
    have hB : (B U).card≤U.card*k := by
      calc
        _ ≤ ∑ z∈U,(columnBranches z.1).card := Finset.card_biUnion_le
        _ ≤ ∑ _z∈U,k := Finset.sum_le_sum (fun z _ => columnBranches_card hk z.1)
        _ = _ := by simp
    have hp (l : ℕ) : l+1≤2^l := by
      induction l with
      | zero => decide
      | succ l ih => rw [pow_succ]; omega
    calc
      _ ≤ ((B U).image (dec U)).card+1 := Finset.card_insert_le _ _
      _ ≤ U.card*k+1 := Nat.add_le_add_right (Finset.card_image_le.trans hB) _
      _ ≤ (d+1)*2^d+1 := Nat.add_le_add_right (Nat.mul_le_mul hU hk') _
      _ ≤ (d+2)*2^d := by
        calc
          _ ≤ (d+1)*2^d+2^d := Nat.add_le_add_left (by have hh := hp d; omega) _
          _ = _ := by ring
      _ ≤ 2^(d+1)*2^d := Nat.mul_le_mul_right _ (hp (d+1))
      _ = 2^(d+(d+1)) := by rw [pow_add]; ring
  · intro S hs
    by_cases hzero : Fits (fun _ => false) S
    · exact ⟨∅,Finset.empty_subset _,by simp,fun _ => false,Finset.mem_insert_self _ _,hzero⟩
    · simp only [Fits,not_forall] at hzero
      obtain ⟨x,y,hxy,hne⟩ := hzero
      have hy : y=true := by cases y <;> simp_all
      subst y
      obtain ⟨g,⟨o,rfl⟩,hfit⟩ := hs
      cases o with
      | none => have hh := hfit x true hxy; simp [multiGateRow] at hh
      | some v =>
        rcases v with ⟨b,f⟩
        let K := S.filter (fun z => z.2=true ∧ ∃ p,z.1=Sum.inr p)
        let T := (Finset.univ : Finset (Fin d)).image
          (fun j => ((Sum.inr (b,j,f j) : MultiGateDomain m k d n),true))
        have hKT : K⊆T := by
          intro z hz
          obtain ⟨hzS,hzb,p,hzp⟩ := Finset.mem_filter.mp hz
          rcases p with ⟨c,j,t⟩
          have he : z=(Sum.inr (c,j,t),true) := Prod.ext hzp hzb
          rw [he] at hzS ⊢
          have hh := hfit (Sum.inr (c,j,t)) true hzS
          simp [multiGateRow] at hh
          exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw [hh.1,hh.2]⟩
        have hKc : K.card≤d := (Finset.card_le_card hKT).trans (Finset.card_image_le.trans (by simp))
        let U := insert (x,true) K
        have hUS : U⊆S := Finset.insert_subset_iff.mpr ⟨hxy,Finset.filter_subset _ _⟩
        have hUc : U.card≤d+1 := (Finset.card_insert_le _ _).trans (by omega)
        have hb : b∈columnBranches x := by
          cases x with
          | inl G => simpa [multiGateRow,columnBranches] using hfit (Sum.inl G) true hxy
          | inr p =>
            rcases p with ⟨c,j,t⟩
            have hh := hfit (Sum.inr (c,j,t)) true hxy
            simp [multiGateRow] at hh
            simpa [columnBranches] using hh.1
        have hBU : b∈B U := Finset.mem_biUnion.mpr ⟨(x,true),Finset.mem_insert_self _ _,hb⟩
        refine ⟨U,hUS,hUc,dec U b,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b,hBU,rfl⟩),?_⟩
        intro y t hyS
        cases y with
        | inl G => exact hfit (Sum.inl G) t hyS
        | inr p =>
          cases t with
          | false =>
            have hnot : (Sum.inr p,true)∉U := by
              intro he
              have h1 := hfit (Sum.inr p) false hyS
              have h2 := hfit (Sum.inr p) true (hUS he)
              exact Bool.false_ne_true (h1.symm.trans h2)
            simp [dec,hnot]
          | true =>
            have hmem : (Sum.inr p,true)∈K := Finset.mem_filter.mpr ⟨hyS,rfl,p,rfl⟩
            have hh : (Sum.inr p,true)∈U := Finset.mem_insert_of_mem hmem
            simp [dec,hh]

theorem multigate_linear_compressible {m k d n : ℕ} (hd : 0<d) (hk : 0<k) (hk' : k≤2^d) :
    Compressible (MultiGateClass m k d n) (30*d) := by
  have h := SampleCompression.SideInformation.eliminate_all
    SampleCompression.FiniteTransport.bit_elimination
    (side_of_small_pool (multigate_small_seed_pool (m:=m) (n:=n) hk hk'))
  exact SampleCompression.SideInformation.compressible_mono h (by omega)

end SampleCompression.SeedResearch

-- SampleCompressionLinearLower
namespace SampleCompression.SeedResearch
open SampleCompression.SideInformation
open scoped BigOperators

theorem weighted_powerset_sum {α : Type*} [DecidableEq α] (U : Finset α) :
    ∑ K∈U.powerset,4^(U.card-K.card) = 5^U.card := by
  classical
  have h := Finset.prod_add (fun _ : α => (1:ℕ)) (fun _ : α => 4) U
  simp only [show (1:ℕ)+4=5 by decide,Finset.prod_const,one_pow,one_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro K hK
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hK)]

theorem full_cube_weighted_count {d k b : ℕ} (hk : k≤2*d)
    (h : SideCompressible (Set.univ : Set (Fin d→Bool)) k b) :
    32^d≤25^d*4^(k+b) := by
  classical
  obtain ⟨enc,dec,hok⟩ := h
  let S (f : Fin d→Bool) : Sample (Fin d) := Finset.univ.image (fun x => (x,f x))
  have hmem (f : Fin d→Bool) (x : Fin d) : (x,f x)∈S f :=
    Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  have hreal (f : Fin d→Bool) : Realizable (Set.univ : Set (Fin d→Bool)) (S f) := by
    refine ⟨f,Set.mem_univ _,?_⟩
    intro x y hy
    obtain ⟨z,_,he⟩ := Finset.mem_image.mp hy
    have hh := Prod.mk.inj he
    exact (congrArg f hh.1).symm.trans hh.2
  let F := (Finset.univ : Finset (Fin d→Bool))
  let M (f : Fin d→Bool) := enc (S f)
  have finj : Function.Injective M := by
    intro f g he
    funext x
    have h₁ := (hok (S f) (hreal f)).2.2 x (f x) (hmem f x)
    have h₂ := (hok (S g) (hreal g)).2.2 x (g x) (hmem g x)
    change dec (M f) x=f x at h₁
    change dec (M g) x=g x at h₂
    rw [he] at h₁
    exact h₁.symm.trans h₂
  let U := (Finset.univ : Finset (Fin d×Bool))
  have hU : U.card=2*d := by simp [U,Fintype.card_prod,Nat.mul_comm]
  let All := U.powerset.product (Finset.univ : Finset (Fin (2^b)))
  let W (P : Sample (Fin d) × Fin (2^b)) : ℕ := 4^(2*d-P.1.card)
  have hsub : F.image M⊆All := by
    intro P hp
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),Finset.mem_univ _⟩
  have hlo : 2^d*4^(2*d-k)≤∑ P∈F.image M,W P := by
    calc
      _ = ∑ _f∈F,4^(2*d-k) := by simp [F]
      _ ≤ ∑ f∈F,W (M f) := Finset.sum_le_sum (fun f _ => by
        have hc := (hok (S f) (hreal f)).2.1
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hc _))
      _ = _ := by rw [Finset.sum_image finj.injOn]
  have htotal : ∑ P∈All,W P=2^b*5^(2*d) := by
    unfold All W
    rw [Finset.product_eq_sprod,Finset.sum_product]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← Finset.mul_sum,← hU,weighted_powerset_sum]
    simp
  have hcount := hlo.trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun P _ _ => Nat.zero_le (W P))).trans_eq htotal)
  have hmul := Nat.mul_le_mul_right (4^k) hcount
  have hleft : (2^d*4^(2*d-k))*4^k=32^d := by
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hk,pow_mul,← mul_pow]
    norm_num
  have hright : (2^b*5^(2*d))*4^k≤25^d*4^(k+b) := by
    have hb : 2^b≤4^b := Nat.pow_le_pow_left (by decide) _
    calc
      _ ≤ (4^b*5^(2*d))*4^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
      _ = _ := by rw [pow_mul,pow_add]; norm_num; ring
  exact hleft ▸ hmul.trans hright

theorem weighted_count_linear_lower {d budget : ℕ}
    (h : 32^d≤25^d*4^budget) : d≤6*budget := by
  by_contra hn
  have hd : 0<d := by omega
  have hq : 6*budget≤d := by omega
  have hh : (32^6)^d≤(25^6*4)^d := by
    calc
      _ = (32^d)^6 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 6 d]
      _ ≤ (25^d*4^budget)^6 := Nat.pow_le_pow_left h _
      _ = (25^6)^d*4^(6*budget) := by
        have h25 : ((25:ℕ)^d)^6 = (25^6)^d := by rw [← pow_mul,← pow_mul,Nat.mul_comm d 6]
        have h4 : (4^budget:ℕ)^6=4^(6*budget) := by rw [← pow_mul,Nat.mul_comm budget 6]
        rw [mul_pow,h25,h4]
      _ ≤ (25^6)^d*4^d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hq)
      _ = _ := by rw [mul_pow]
  have hh' : (25^6*4:ℕ)^d<(32^6:ℕ)^d := Nat.pow_lt_pow_left (by decide) (by omega)
  exact (not_lt_of_ge hh) hh'

theorem full_cube_side_linear_lower {d k b : ℕ}
    (h : SideCompressible (Set.univ : Set (Fin d→Bool)) k b) :
    d≤6*(k+b) := by
  by_cases hk : k≤2*d
  · exact weighted_count_linear_lower (full_cube_weighted_count hk h)
  · omega

theorem full_cube_linear_lower {d k : ℕ}
    (h : Compressible (Set.univ : Set (Fin d→Bool)) k) : d≤6*k := by
  simpa using full_cube_side_linear_lower
    (SampleCompression.DimensionHalving.side_of_compressible h)

theorem full_cube_vc (d : ℕ) : VCAtMost (Set.univ : Set (Fin d→Bool)) d := by
  intro A _
  simpa using Finset.card_le_univ A

theorem full_cube_shatters (d : ℕ) :
    Shatters (Set.univ : Set (Fin d→Bool)) Finset.univ := by
  intro b
  exact ⟨b,Set.mem_univ _,fun _ _ => rfl⟩

theorem no_universal_sublinear_budget (f : ℕ→ℕ)
    (hsmall : ∃ N : ℕ,∀ d≥N,12*f d≤d) :
    ¬ ∀ d,Compressible (Set.univ : Set (Fin d→Bool)) (f d) := by
  intro h
  obtain ⟨N,hN⟩ := hsmall
  let d := N+1
  have hlow := full_cube_linear_lower (h d)
  have hhigh := hN d (by dsimp [d]; omega)
  have hd : 0<d := by dsimp [d]; omega
  omega

end SampleCompression.SeedResearch

-- SampleCompressionProbeCount
namespace SampleCompression.SeedResearch.Probe
open scoped Classical
variable {I X : Type} {q : ℕ}

def width (m : ℕ) := Nat.log 2 m + 1

theorem width_le (m : ℕ) : m ≤ 2 ^ width m :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le

lemma factorial_sq (m : ℕ) : m^m ≤ m.factorial ^ 2 := by
  have h := Finset.prod_range_reflect (fun i : ℕ => i+1) m
  rw [Finset.prod_range_add_one_eq_factorial] at h
  have e := congrArg (fun a => m.factorial * a) h
  change m.factorial * _ = _ at e
  rw [pow_two,← e,Nat.factorial_eq_prod_range_add_one,← Finset.prod_mul_distrib]
  calc
    m^m = ∏ _i ∈ Finset.range m, m := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have e : i+(m-1-i)+1 = m := by omega
      nlinarith [Nat.zero_le (i*(m-1-i))]

lemma weighted (T : Finset X) (A : Finset (Finset X))
    (hsub : ∀ S ∈ A, S ⊆ T) {d : ℕ} (hd : ∀ S ∈ A.shatterer, S.card ≤ d) :
    A.card * 4^T.card ≤ 5^T.card * 4^d := by
  have sub : A.shatterer ⊆ T.powerset := by
    intro S hs
    obtain ⟨U,hu,h⟩ := (Finset.mem_shatterer.mp hs).exists_superset
    exact Finset.mem_powerset.mpr (h.trans (hsub U hu))
  calc
    _ ≤ A.shatterer.card * 4^T.card := Nat.mul_le_mul_right _ A.card_le_card_shatterer
    _ = ∑ _S ∈ A.shatterer, 4^T.card := by simp
    _ ≤ ∑ S ∈ A.shatterer, 4^(T.card-S.card) * 4^d := by
      apply Finset.sum_le_sum
      intro S hs
      rw [← pow_add]
      have := hd S hs
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ S ∈ T.powerset, 4^(T.card-S.card) * 4^d :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    _ = _ := by rw [← Finset.sum_mul,weighted_powerset_sum]

lemma cost_arith {m N d : ℕ} (hl : N ≤ m * width m)
    (hc : m.factorial * 4^N ≤ 5^N * 4^d) : m * width m ≤ 3*m+12*d := by
  let M := m * width m
  have h : m.factorial * 4^M ≤ 5^M * 4^d := by
    have hw := Nat.mul_le_mul hc (Nat.pow_le_pow_left (by decide : 4 ≤ 5) (M-N))
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hl,mul_right_comm (5^N),← pow_add,
      Nat.add_sub_of_le hl] at hw
    exact hw
  have low : 2^M ≤ m.factorial^2 * 2^m := by
    by_cases hm : m = 0
    · simp [M,hm]
    unfold M width
    rw [mul_comm m, pow_mul, pow_succ, mul_pow]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.pow_log_le_self _ hm) m).trans
      (factorial_sq m))
  have big : 32^M ≤ 25^M * 2^(m+4*d) := by
    calc
      _ = 2^M * (4^M)^2 := by rw [← pow_mul,mul_comm M 2, pow_mul 4 2 M,← mul_pow]; rfl
      _ ≤ (m.factorial^2 * 2^m) * (4^M)^2 := Nat.mul_le_mul_right _ low
      _ = (m.factorial * 4^M)^2 * 2^m := by ring
      _ ≤ (5^M * 4^d)^2 * 2^m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
      _ = _ := by
        have swap (x n : ℕ) : (x^n)^2 = (x^2)^n := by rw [← pow_mul,← pow_mul,mul_comm]
        rw [mul_pow,swap 5 M,swap 4 d,pow_add 2 m,pow_mul 2 4 d]
        rw [mul_assoc,mul_comm ((4^2)^d)]
        rfl
  by_contra! hn
  have pos : 0 < M := by unfold M; omega
  have hle : (m+4*d)*3 ≤ M := by unfold M; omega
  have bad : (32^3)^M ≤ (25^3*2)^M := by
    calc
      _ = (32^M)^3 := by rw [← pow_mul,← pow_mul,mul_comm]
      _ ≤ (25^M * 2^(m+4*d))^3 := Nat.pow_le_pow_left big _
      _ = (25^3)^M * 2^((m+4*d)*3) := by
        rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm M 3]
      _ ≤ (25^3)^M * 2^M := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle)
      _ = _ := by rw [mul_pow]
  exact (Nat.pow_lt_pow_left (by decide : 25^3*2 < 32^3) pos.ne').not_ge bad

theorem large_trace {T : Finset X} {A : Finset (Finset X)} {m : ℕ}
    (hsub : ∀ S ∈ A, S ⊆ T) (ht : T.card ≤ m * width m) (ha : m.factorial ≤ A.card) :
    ∃ S, A.Shatters S ∧ m * width m ≤ 3*m+12*S.card := by
  have hp := (Nat.factorial_pos m).trans_le ha
  have hn : A.shatterer.Nonempty :=
    Finset.card_pos.mp (hp.trans_le A.card_le_card_shatterer)
  obtain ⟨S,hs,hm⟩ := Finset.exists_max_image _ Finset.card hn
  exact ⟨S,Finset.mem_shatterer.mp hs,cost_arith ht
    ((Nat.mul_le_mul_right _ ha).trans (weighted T A hsub hm))⟩

end SampleCompression.SeedResearch.Probe

-- SampleCompressionProbePermutation
namespace SampleCompression.SeedResearch.Probe
open scoped Classical
variable {I X : Type} {q : ℕ} {g : (I → Fin q) → X → Bool} {E : X → Finset I}
variable {U V : Finset I} {T W : Finset X}

def Forces (g : (I → Fin q) → X → Bool) (U : Finset I) (T : Finset X) : Prop :=
  ∀ b : X → Bool, ∃ v : I → Fin q, ∀ w : I → Fin q,
    (∀ i ∈ U, w i = v i) → ∀ x ∈ T, g w x = b x

lemma Forces.bound {H : Set (X → Bool)} {d : ℕ} (h : Forces g U T)
    (hg : ∀ v, g v ∈ H) (hd : VCAtMost H d) : T.card ≤ d := by
  apply hd
  intro b
  obtain ⟨v,hv⟩ := h b
  exact ⟨g v,hg v,hv v (fun _ _ => rfl)⟩

lemma Forces.join (h : Forces g U T) (k : Forces g V W) (dis : Disjoint U V) :
    Forces g (U ∪ V) (T ∪ W) ∧ (T ∪ W).card = T.card + W.card := by
  have combine (a b : X → Bool) :
      ∃ v : I → Fin q, ∀ w : I → Fin q, (∀ i ∈ U ∪ V, w i = v i) →
      (∀ x ∈ T, g w x = a x) ∧ (∀ x ∈ W, g w x = b x) := by
    obtain ⟨v,hv⟩ := h a
    obtain ⟨u,hu⟩ := k b
    refine ⟨fun i => if i ∈ U then v i else u i,fun w hw => ⟨hv w ?_,hu w ?_⟩⟩
    · exact fun i hi => (hw i (Finset.mem_union_left _ hi)).trans (ite_eq_left hi)
    exact fun i hi => (hw i (Finset.mem_union_right _ hi)).trans
      (ite_eq_right (Finset.disjoint_left.mp dis.symm hi))
  constructor
  · intro b
    obtain ⟨v,hv⟩ := combine b b
    exact ⟨v,fun w hw x hx => (Finset.mem_union.mp hx).elim
      ((hv w hw).1 x) ((hv w hw).2 x)⟩
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro x hx hw
  obtain ⟨v,hv⟩ := combine (fun _ => false) (fun _ => true)
  obtain ⟨h1,h2⟩ := hv v (fun _ _ => rfl)
  exact Bool.false_ne_true ((h1 x hx).symm.trans (h2 x hw))

def Hit (p : I → Option (Fin q)) (v : I → Fin q) (i : I) := p i = some (v i)

def Rich (E : X → Finset I) (g : (I → Fin q) → X → Bool) : Prop :=
  ∀ x (p : I → Option (Fin q)), (∀ i, p i ≠ none → i ∈ E x) →
    ∃ z c, ∀ v, (∀ i j, Hit p v i → Hit p v j → i = j) →
      (g v z ≠ c ↔ ∃ i, Hit p v i)

lemma unique_bool {a b c : Bool} (h : a ≠ c ↔ b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma one (hr : Rich E g) (hq : 2 ≤ q) {i : I} {x : X} (hi : i ∈ E x) :
    ∃ z, Forces g {i} {z} := by
  let a : Fin q := ⟨0,by omega⟩
  let b : Fin q := ⟨1,by omega⟩
  let p (j : I) := if j = i then some a else none
  obtain ⟨z,c,hz⟩ := hr x p (by
    intro j hj
    by_cases e : j = i
    · exact e ▸ hi
    simp [p,e] at hj)
  have hit (w : I → Fin q) (j) : Hit p w j ↔ j = i ∧ a = w j := by
    by_cases e : j = i <;> simp [p,Hit,e]
  refine ⟨z,fun r => ⟨fun _ => if r z ≠ c then a else b,?_⟩⟩
  intro w hw y hy
  obtain rfl := Finset.mem_singleton.mp hy
  apply unique_bool (c := c)
  rw [hz w (fun j l hj hl => ((hit w j).mp hj).1.trans ((hit w l).mp hl).1.symm)]
  simp only [hit,exists_eq_left,hw i (Finset.mem_singleton_self _)]
  have ne : a ≠ b := by simp [a,b]
  split <;> simp_all only [ne_eq,not_false_eq_true]

theorem all_coords (hr : Rich E g) (hq : 2 ≤ q) (U : Finset I)
    (hu : ∀ i ∈ U, ∃ x, i ∈ E x) : ∃ T, Forces g U T ∧ T.card = U.card := by
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨∅,fun _ => ⟨fun _ => ⟨0,by omega⟩,by simp⟩,rfl⟩
  | @insert i U hi ih =>
    obtain ⟨x,hx⟩ := hu i (Finset.mem_insert_self _ _)
    obtain ⟨z,hz⟩ := one hr hq hx
    obtain ⟨T,ht,hc⟩ := ih (fun j hj => hu _ (Finset.mem_insert_of_mem hj))
    obtain ⟨hf,he⟩ := hz.join ht (by simp [hi])
    exact ⟨{z} ∪ T,by simpa using hf,by rw [he,hc]; simp [hi,add_comm]⟩

theorem permutation_group (hr : Rich E g) (hq : 2 ≤ q)
    (B : Finset I) {x : X} (hB : B ⊆ E x) (hc : B.card ≤ q) :
    ∃ W, Forces g B W ∧ B.card * width B.card ≤ 3*B.card + 12*W.card := by
  let L := width B.card
  let a : ↥B ↪ Fin q := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by rw [Fintype.card_coe]; exact hc))
  have hL : Fintype.card ↥B ≤ Fintype.card (Fin L → Bool) := by
    simpa [Fintype.card_fun,L] using width_le B.card
  let code : ↥B ↪ (Fin L → Bool) :=
    ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hL)).trans
      (Fintype.equivFin _).symm.toEmbedding
  let p (r : ↥B × Fin L) (i : I) :=
    if h : i ∈ B then if code ⟨i,h⟩ r.2 then some (a r.1) else none else none
  have hp (r) (i) (hi : p r i ≠ none) : i ∈ E x := by
    by_cases h : i ∈ B
    · exact hB h
    simp [p,h] at hi
  choose z c hz using fun r => hr x (p r) (hp r)
  let v (e : Equiv.Perm ↥B) (i : I) : Fin q :=
    if h : i ∈ B then a (e ⟨i,h⟩) else ⟨0,by omega⟩
  have read (e : Equiv.Perm ↥B) (w : I → Fin q) (hw : ∀ i ∈ B, w i = v e i)
      (r : ↥B × Fin L) : g w (z r) ≠ c r ↔ code (e.symm r.1) r.2 = true := by
    have hit (i) : Hit (p r) w i ↔
        i = (e.symm r.1).val ∧ code (e.symm r.1) r.2 = true := by
      by_cases h : i ∈ B
      · rw [Hit,hw i h]
        simp only [p,v,dite_eq_left h]
        let u : ↥B := ⟨i,h⟩
        by_cases eq : u = e.symm r.1
        · have ei : e u = r.1 := by rw [eq,Equiv.apply_symm_apply]
          change (if code u _ then _ else _) = some (a (e u)) ↔
            u.val = _ ∧ _
          rw [ei,eq]
          simp
        have ne : i ≠ (e.symm r.1).val := fun h => eq (Subtype.ext h)
        have ne' : r.1 ≠ e u := by
          intro he
          apply eq
          rw [he,Equiv.symm_apply_apply]
        have ne'' : a r.1 ≠ a (e ⟨i,h⟩) := fun he => ne' (a.injective he)
        split <;> simp [ne,ne'']
      have ne : i ≠ (e.symm r.1).val := fun he => h (he.symm ▸ (e.symm r.1).property)
      simp [Hit,p,h,ne]
    rw [hz r w (fun i j h1 h2 => ((hit i).mp h1).1.trans ((hit j).mp h2).1.symm)]
    simp only [hit,exists_eq_left]
  let T := Finset.univ.image z
  let tr (e : Equiv.Perm ↥B) := T.filter fun x => g (v e) x = true
  have mem (e : Equiv.Perm ↥B) (r) : z r ∈ tr e ↔ g (v e) (z r) = true :=
    (Finset.mem_filter.trans (and_iff_right (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩)))
  have inj : Function.Injective tr := by
    intro e f he
    have h : e.symm = f.symm := by
      ext j
      apply congrArg Subtype.val
      apply code.injective
      funext k
      let r := (j,k)
      have eq : g (v e) (z r) = g (v f) (z r) :=
        Bool.eq_iff_iff.mpr (by rw [← mem,← mem,he])
      exact Bool.eq_iff_iff.mpr (by
        rw [← read e (v e) (fun _ _ => rfl) r,← read f (v f) (fun _ _ => rfl) r,eq])
    exact congrArg Equiv.symm h
  let A := Finset.univ.image tr
  have sub : ∀ S ∈ A, S ⊆ T := by
    intro S hs
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hs
    exact Finset.filter_subset _ _
  have ht : T.card ≤ B.card * width B.card :=
    Finset.card_image_le.trans (by simp [Fintype.card_prod,L])
  have ha : B.card.factorial ≤ A.card := by
    unfold A
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,
      Fintype.card_perm,Fintype.card_coe]
  obtain ⟨W,hW,hcost⟩ := large_trace sub ht ha
  obtain ⟨Y,hy,hwy⟩ := hW.exists_superset
  have hwt : W ⊆ T := hwy.trans (sub _ hy)
  refine ⟨W,fun b => ?_,hcost⟩
  obtain ⟨F,hF,hf⟩ := hW (Finset.filter_subset (fun x => b x = true) W)
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hF
  refine ⟨v e,fun w hw x hx => ?_⟩
  obtain ⟨r,_,hr'⟩ := Finset.mem_image.mp (hwt hx)
  subst x
  have eq : g w (z r) = g (v e) (z r) :=
    unique_bool ((read e w hw r).trans (read e (v e) (fun _ _ => rfl) r).symm)
  rw [eq]
  apply Bool.eq_iff_iff.mpr
  have hh := Finset.ext_iff.mp hf (z r)
  simpa [hx,mem] using hh

end SampleCompression.SeedResearch.Probe

-- SampleCompressionProbeBudget
namespace SampleCompression.SeedResearch.Probe
open scoped Classical
variable {I X : Type} {q : ℕ} {g : (I → Fin q) → X → Bool} {E : X → Finset I}
variable {K : Finset X} {U B : Finset I}

noncomputable def degree (E : X → Finset I) (K : Finset X) (i : I) :=
  (K.filter fun x => i ∈ E x).card

noncomputable def size (E : X → Finset I) (U : Finset I) (x : X) :=
  (U.filter fun i => i ∈ E x).card

def price (n : ℕ) : ℚ := 2 - 2/(n+1 : ℚ)

noncomputable def potential (E : X → Finset I) (K : Finset X) (U : Finset I) :=
  ∑ x ∈ K, price (size E U x)

lemma price_drop {n b m : ℕ} (hb : b ≤ n) (hn : n ≤ m) (hm : 0 < m) :
    (b : ℚ) / (m:ℚ)^2 ≤ price n - price (n-b) := by
  have hb' : (b : ℚ) ≤ n := by exact_mod_cast hb
  have hn' : (n : ℚ) ≤ m := by exact_mod_cast hn
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  unfold price
  rw [Nat.cast_sub hb]
  have hp : 0 < (n : ℚ)-b+1 := by linarith
  have hmp : 0 < (m : ℚ) := by linarith
  by_cases bz : b = 0
  · simp [bz]
  have hb1 : (1 : ℚ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have h : ((n : ℚ)+1)*(n-b+1) ≤ (2*m)*m :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℚ) b)]

lemma price_mono {a b : ℕ} (h : a ≤ b) : price a ≤ price b := by
  unfold price
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

lemma split_size (E : X → Finset I) (h : B ⊆ U) (x : X) :
    size E (U \ B) x + size E B x = size E U x := by
  have hh := Finset.sum_sdiff (f := fun i => if i ∈ E x then (1:ℕ) else 0) h
  simpa only [Finset.sum_boole,Nat.cast_id,size] using hh

lemma pot_mono (E : X → Finset I) (K : Finset X) (h : B ⊆ U) :
    potential E K (U \ B) ≤ potential E K U := by
  apply Finset.sum_le_sum
  intro x _
  exact price_mono (by have := split_size E h x; omega)

lemma pot_bound (E : X → Finset I) (K : Finset X) (U : Finset I) :
    potential E K U ≤ 2*K.card := by
  have h : ∀ x ∈ K, price (size E U x) ≤ 2 := by
    intro x _
    unfold price
    exact sub_le_self _ (by positivity)
  simpa [potential,mul_comm] using Finset.sum_le_sum h

lemma sum_degree (E : X → Finset I) (K : Finset X) (B : Finset I) :
    ∑ i ∈ B, (degree E K i : ℚ) = ∑ x ∈ K, (size E B x : ℚ) := by
  have h := Finset.sum_comm (s := B) (t := K) (f := fun i x =>
    if i ∈ E x then (1:ℚ) else 0)
  simpa only [Finset.sum_boole,degree,size] using h

lemma pay (h : B ⊆ U) (hp : 0 < B.card) (hmax : ∀ x ∈ K, size E U x ≤ B.card) :
    ∑ i ∈ B, (degree E K i : ℚ)/(B.card:ℚ)^2 ≤
      potential E K U - potential E K (U \ B) := by
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul,sum_degree,Finset.sum_mul,potential,potential,← Finset.sum_sub_distrib]
  simp only [← div_eq_mul_inv]
  apply Finset.sum_le_sum
  intro x hx
  have eq := split_size E h x
  have he : size E (U \ B) x = size E U x - size E B x := by omega
  rw [he]
  exact price_drop (by omega) (hmax x hx) hp

def Affordable (E : X → Finset I) (K : Finset X) (r : ℕ) (A : I → ℕ) : Prop :=
  ∀ i m, 0 < m → (Nat.clog 2 (A i) : ℚ) ≤
    (2*width m+1)*r+1+2*((degree E K i : ℚ)/(m:ℚ)^2)

def Capped (q r : ℕ) (A : I → ℕ) : Prop :=
  ∀ i, Nat.clog 2 (A i) ≤ (2*width q+1)*r+1

variable {r : ℕ}

lemma block_cost {A : I → ℕ} (h : B ⊆ U) (hp : 0 < B.card)
    (hmax : (∀ x ∈ K, size E U x ≤ B.card) ∨
      (B.card = q ∧ 2 ≤ q ∧ Capped q r A))
    (ha : Affordable E K r A) :
    ∑ i ∈ B, (Nat.clog 2 (A i) : ℚ) ≤
      ((2*width B.card+1)*r+1)*(B.card:ℚ) +
      2*(potential E K U - potential E K (U \ B)) := by
  have base : (∑ _i ∈ B, (((2:ℚ)*width B.card+1)*r+1)) =
      ((2*width B.card+1)*r+1)*(B.card:ℚ) := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rcases hmax with hm|⟨eq,_,hcap⟩
  · have hh := Finset.sum_le_sum (s := B) (fun i _ => ha i _ hp)
    rw [Finset.sum_add_distrib,base,← Finset.mul_sum] at hh
    exact hh.trans (by gcongr; exact pay h hp hm)
  have ht : ∀ i ∈ B, (Nat.clog 2 (A i) : ℚ) ≤ (2*width B.card+1)*r+1 := by
    intro i _
    rw [eq]
    exact_mod_cast hcap i
  exact (Finset.sum_le_sum ht).trans (by rw [base]; linarith [pot_mono E K h])

theorem allocation (hr : Rich E g) (hq : 2 ≤ q) (A : I → ℕ)
    (ha : Affordable E K r A)
    (hc : ∀ x ∈ K, q < (E x).card → Capped q r A)
    (U : Finset I) (hu : ∀ i ∈ U, ∃ x ∈ K, i ∈ E x) :
    ∃ T, Forces g U T ∧
      ∑ i ∈ U, (Nat.clog 2 (A i) : ℚ) ≤ (7*r+1)*U.card+24*r*T.card+2*potential E K U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases emp : U.Nonempty
    · obtain ⟨i,hi⟩ := emp
      obtain ⟨x,hx,hix⟩ := hu i hi
      obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image K (size E U) ⟨x,hx⟩
      have pos : 0 < size E U z :=
        (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hix⟩⟩).trans_le (hmax x hx)
      obtain ⟨B,hB,eq⟩ := Finset.exists_subset_card_eq (s := U.filter fun i => i ∈ E z)
        (min_le_left (size E U z) q)
      have sub : B ⊆ U := fun _ hb => (Finset.mem_filter.mp (hB hb)).1
      have edge : B ⊆ E z := fun _ hb => (Finset.mem_filter.mp (hB hb)).2
      have hp : 0 < B.card := by omega
      have step : U \ B ⊂ U := by
        refine ⟨Finset.sdiff_subset,fun he => ?_⟩
        obtain ⟨j,hj⟩ := Finset.card_pos.mp hp
        exact (Finset.mem_sdiff.mp (he (sub hj))).2 hj
      obtain ⟨T,ht,hcost⟩ := ih _ step (fun j hj => hu j (Finset.mem_sdiff.mp hj).1)
      obtain ⟨W,hw,hb⟩ := permutation_group hr hq B edge (by omega)
      obtain ⟨hf,hd⟩ := ht.join hw Finset.disjoint_sdiff.symm
      rw [Finset.sdiff_union_of_subset sub] at hf
      have localCost := block_cost (A := A) (q := q) (K := K) (E := E) sub hp (by
        by_cases he : size E U z ≤ q
        · exact Or.inl (fun y hy => (hmax y hy).trans (by omega))
        have e : size E U z ≤ (E z).card :=
          Finset.card_le_card (fun _ hy => (Finset.mem_filter.mp hy).2)
        exact Or.inr ⟨by omega,hq,hc z hz (by omega)⟩) ha
      have bound : (B.card:ℚ)*width B.card ≤ 3*B.card+12*W.card := by exact_mod_cast hb
      have card : ((U \ B).card:ℚ) + B.card = U.card := by
        exact_mod_cast (show (U \ B).card + B.card = U.card by
          rw [Finset.card_sdiff_of_subset sub,Nat.sub_add_cancel (Finset.card_le_card sub)])
      refine ⟨T ∪ W,hf,?_⟩
      rw [← Finset.sum_sdiff sub,hd,Nat.cast_add]
      have nn : (0:ℚ) ≤ r := by positivity
      linarith only [hcost,localCost,congrArg (fun z : ℚ => (7*r+1)*z) card,
        mul_le_mul_of_nonneg_left bound nn]
    rw [Finset.not_nonempty_iff_eq_empty.mp emp]
    exact ⟨∅,fun _ => ⟨fun _ => ⟨0,by omega⟩,by simp⟩,by simp [potential,price,size]⟩

theorem budget {H : Set (X → Bool)} {d : ℕ} (hd : VCAtMost H d)
    (hr : Rich E g) (hq : 2 ≤ q) (hg : ∀ v, g v ∈ H) (A : I → ℕ)
    (ha : Affordable E K r A)
    (hc : ∀ x ∈ K, q < (E x).card → Capped q r A)
    (U : Finset I) (hu : ∀ i ∈ U, ∃ x ∈ K, i ∈ E x) :
    ∑ i ∈ U, Nat.clog 2 (A i) ≤ (31*r+1)*d+4*K.card := by
  obtain ⟨T,ht,hcost⟩ := allocation hr hq A ha hc U hu
  obtain ⟨V,hv,hv'⟩ := all_coords hr hq U (fun i hi => by
    obtain ⟨x,_,hx⟩ := hu i hi
    exact ⟨x,hx⟩)
  have h1 : (T.card:ℚ) ≤ d := by exact_mod_cast ht.bound hg hd
  have h2 : (U.card:ℚ) ≤ d := by rw [← hv']; exact_mod_cast hv.bound hg hd
  have h3 : ∑ i ∈ U, (Nat.clog 2 (A i) : ℚ) ≤ (31*r+1)*d+4*K.card := by
    linarith [pot_bound E K U,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℚ) r),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℚ) r)]
  exact_mod_cast h3

end SampleCompression.SeedResearch.Probe

-- SampleCompressionProbeAlphabet
namespace SampleCompression.SeedResearch.Probe
open scoped Classical
variable {I X Y : Type} {E : X → Finset I} {q r m n : ℕ}

lemma chunk (hm : 0 < m) : (2*m+1)^m ≤ 2*(2*m)^m := by
  have step (j : ℕ) (hj : j ≤ m) :
      (2*m+1)^j * (2*m-j) ≤ (2*m)^j * (2*m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have he : (2*m+1)*(2*m-(j+1)) ≤ (2*m-j)*(2*m) := by
        have h : 2*m-j = 2*m-(j+1)+1 := by omega
        rw [h]
        nlinarith [show 2*m-(j+1) ≤ 2*m by omega]
      rw [pow_succ,pow_succ,mul_assoc ((2*m+1)^j)]
      exact (Nat.mul_le_mul_left _ he).trans (by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (ih (by omega)))
  have h := step m le_rfl
  rw [show 2*m-m = m by omega] at h
  exact Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc,mul_comm,mul_left_comm] using h) hm

lemma chunks (hm : 0 < m) (n : ℕ) :
    (2*m+1)^n ≤ 2^(n/m+1) * (2*m)^n := by
  let j := n/m+1
  have hnm : n ≤ m*j := by
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)).le
  have h : (2*m+1)^(m*j) ≤ 2^j*(2*m)^(m*j) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (chunk hm) _
  apply Nat.le_of_mul_le_mul_right (c := (2*m)^(m*j-n)) _ (by positivity)
  rw [mul_assoc (2^(n/m+1)),← pow_add,Nat.add_sub_of_le hnm]
  apply le_trans _ h
  exact (Nat.mul_le_mul_left ((2*m+1)^n)
    (Nat.pow_le_pow_left (Nat.le_succ (2*m)) (m*j-n))).trans_eq
      (by rw [← pow_add,Nat.add_sub_of_le hnm])

lemma small_count (S : Finset Y) (A : Finset (Finset Y))
    (ha : ∀ T ∈ A, T ⊆ S ∧ T.card ≤ r) (hm : 0 < m) :
    A.card ≤ (2*m)^r * 2^(S.card/m+1) := by
  have sub : A ⊆ S.powerset := fun t ht => Finset.mem_powerset.mpr (ha t ht).1
  have sum : ∑ T ∈ S.powerset, (2*m)^(S.card-T.card) = (2*m+1)^S.card := by
    have h := Finset.prod_add (fun _ : Y => (1:ℕ)) (fun _ => 2*m) S
    simp only [Finset.prod_const,one_pow,one_mul] at h
    rw [add_comm (2*m),h]
    apply Finset.sum_congr rfl
    intro T ht
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ht)]
  apply Nat.le_of_mul_le_mul_right (c := (2*m)^S.card) _ (by positivity)
  calc
    _ = ∑ _T ∈ A, (2*m)^S.card := by simp
    _ ≤ ∑ T ∈ A, (2*m)^r*(2*m)^(S.card-T.card) := by
      apply Finset.sum_le_sum
      intro T ht
      rw [← pow_add]
      have := (ha T ht).2
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ ∑ T ∈ S.powerset, (2*m)^r*(2*m)^(S.card-T.card) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    _ ≤ _ := by
      rw [← Finset.mul_sum,sum,mul_assoc]
      exact Nat.mul_le_mul_left _ (chunks hm S.card)

lemma small_rate {S : Finset Y} {A : Finset (Finset Y)}
    (ha : ∀ T ∈ A, T ⊆ S ∧ T.card ≤ r) (hs : S.card = n*2)
    {a : ℕ} (hle : a ≤ A.card) (hm : 0 < m) :
    (Nat.clog 2 a : ℚ) ≤ (2*width m+1)*r+1+2*((n:ℚ)/(m:ℚ)^2) := by
  have b : Nat.clog 2 a ≤ (2*width m+1)*r+1 + (n*2)/(m^2) := by
    apply Nat.clog_le_of_le_pow
    apply hle.trans
    apply (small_count S A ha (show 0 < m^2 by positivity)).trans
    rw [hs,add_assoc ((2*width m+1)*r),add_comm 1,pow_add 2 ((2*width m+1)*r),
      pow_mul 2 (2*width m+1) r]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_left
    rw [pow_succ 2 (2*width m),mul_comm 2 (width m),pow_mul 2 (width m) 2,mul_comm 2 (m^2)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (width_le m) _)
  have b' : (Nat.clog 2 a : ℚ) ≤ (2*width m+1)*r+1 + (((n*2)/(m^2):ℕ):ℚ) :=
    by exact_mod_cast b
  apply b'.trans
  apply add_le_add_right
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm (2:ℚ)]
  exact_mod_cast Nat.div_mul_le_self (n*2) (m^2)

end SampleCompression.SeedResearch.Probe
