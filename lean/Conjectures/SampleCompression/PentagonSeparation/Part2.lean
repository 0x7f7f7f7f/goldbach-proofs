import Conjectures.SampleCompression.PentagonSeparation.Part1
import Mathlib.Tactic.Linarith

-- Sample compression project, local proof sources, adapted for v4.36.

-- SampleCompressionDimensionHalving
namespace SampleCompression.DimensionHalving

universe u
variable {X : Type u}
open SampleCompression.SideInformation

def ReduceBySeed (H : Set (X → Bool)) (r q : ℕ) : Prop :=
  ∃ pool : Sample X → Set (X → Bool),
    (∀ K, VCAtMost (pool K) q) ∧
    (∀ S, Realizable H S →
      ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧ Realizable (pool K) S)

def UniformHalving : Prop :=
  ∃ A : ℕ, ∀ (X : Type u) (H : Set (X → Bool)) (d : ℕ),
    1 < d → VCAtMost H d → ReduceBySeed H (A*d) (d/2)

def LinearWithBits : Prop :=
  ∃ C : ℕ, ∀ (X : Type u) (H : Set (X → Bool)) (d : ℕ), VCAtMost H d →
    ∃ k b : ℕ, k+b ≤ C*d ∧ SideCompressible H k b

noncomputable def markedRank (U : Sample X) (k b : ℕ) (hU : U.card ≤ k) :
    ((↥U.powerset × ↥U.powerset) × Fin (2^b)) ↪ Fin (2^(2*k+b)) := by
  classical
  have he : Fintype.card ((↥U.powerset × ↥U.powerset) × Fin (2^b)) ≤ 2^(2*k+b) := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Finset.card_powerset,
      Fintype.card_fin,← Nat.pow_add,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb he)

local instance markNonempty (U : Sample X) (b : ℕ) :
    Nonempty ((↥U.powerset × ↥U.powerset) × Fin (2^b)) :=
  ⟨((⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩,
     ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩),⟨0,Nat.pow_pos (by decide)⟩)⟩

theorem side_of_compressible {H : Set (X → Bool)} {k : ℕ}
    (h : Compressible H k) : SideCompressible H k 0 := by
  obtain ⟨enc,dec,hok⟩ := h
  exact ⟨fun S => (enc S,⟨0,by decide⟩),fun U => dec U.1,hok⟩

theorem side_mono {H : Set (X → Bool)} {k b l c : ℕ}
    (h : SideCompressible H k b) (hk : k ≤ l) (hb : b ≤ c) :
    SideCompressible H l c := by
  classical
  obtain ⟨enc,dec,hok⟩ := h
  let emb : Fin (2^b) ↪ Fin (2^c) := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) hb)
  let read (U : Sample X × Fin (2^c)) : X → Bool :=
    if h : U.2.val < 2^b then dec (U.1,⟨U.2.val,h⟩) else fun _ => false
  refine ⟨fun S => ((enc S).1,emb (enc S).2),read,?_⟩
  intro S hs
  obtain ⟨hsub,hcard,hfit⟩ := hok S hs
  refine ⟨hsub,hcard.trans hk,?_⟩
  have hh : (emb (enc S).2).val < 2^b := (enc S).2.isLt
  have he : (⟨(emb (enc S).2).val,hh⟩ : Fin (2^b)) = (enc S).2 := Fin.ext rfl
  change Fits (read ((enc S).1,emb (enc S).2)) S
  simp only [read,dite_eq_left hh,he]
  exact hfit

theorem compose_side {H : Set (X → Bool)} {r k b : ℕ}
    (pool : Sample X → Set (X → Bool))
    (hseed : ∀ S, Realizable H S →
      ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧ Realizable (pool K) S)
    (hpool : ∀ K, SideCompressible (pool K) k b) :
    SideCompressible H (r+k) (2*(r+k)+b) := by
  classical
  choose enc dec hok using hpool
  let seed (S : Sample X) : Sample X :=
    if hS : Realizable H S then Classical.choose (hseed S hS) else ∅
  let make (S : Sample X) : Sample X × Fin (2^(2*(r+k)+b)) :=
    let K := seed S
    let Q := enc K S
    let U := K ∪ Q.1
    if hU : U.card ≤ r+k then
      (U,markedRank U (r+k) b hU
        ((⟨K,Finset.mem_powerset.mpr Finset.subset_union_left⟩,
          ⟨Q.1,Finset.mem_powerset.mpr Finset.subset_union_right⟩),Q.2))
    else (∅,⟨0,Nat.pow_pos (by decide)⟩)
  let read (Z : Sample X × Fin (2^(2*(r+k)+b))) : X → Bool :=
    if hU : Z.1.card ≤ r+k then
      let P := Function.invFun (markedRank Z.1 (r+k) b hU) Z.2
      dec P.1.1.val (P.1.2.val,P.2)
    else fun _ => false
  refine ⟨make,read,?_⟩
  intro S hS
  let K := seed S
  let Q := enc K S
  let U := K ∪ Q.1
  have hK : K ⊆ S ∧ K.card ≤ r ∧ Realizable (pool K) S := by
    simpa only [K,seed,dite_eq_left hS] using Classical.choose_spec (hseed S hS)
  obtain ⟨hqsub,hqcard,hqfit⟩ := hok K S hK.2.2
  have hU : U.card ≤ r+k :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hK.2.1 hqcard)
  let p : (↥U.powerset × ↥U.powerset) × Fin (2^b) :=
    ((⟨K,Finset.mem_powerset.mpr Finset.subset_union_left⟩,
      ⟨Q.1,Finset.mem_powerset.mpr Finset.subset_union_right⟩),Q.2)
  have hm : make S = (U,markedRank U (r+k) b hU p) := by
    simp [make,K,Q,U,p,hU]
  have hread : read (make S) = dec K Q := by
    rw [hm]
    dsimp only [read]
    rw [dite_eq_left hU]
    rw [Function.leftInverse_invFun (markedRank U (r+k) b hU).injective p]
  rw [hm]
  refine ⟨Finset.union_subset hK.1 hqsub,hU,?_⟩
  rw [← hm,hread]
  exact hqfit

theorem linearBits_of_halving (hh : UniformHalving.{u}) : LinearWithBits.{u} := by
  obtain ⟨A,hA⟩ := hh
  let a := A+1
  refine ⟨10*a,?_⟩
  intro X H d hd
  have main : ∀ (d : ℕ) (G : Set (X → Bool)), VCAtMost G d →
      SideCompressible G (2*a*d) (8*a*d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro G hg
      by_cases hz : d=0
      · subst d
        simpa only [Nat.mul_zero] using side_of_compressible (compress_zero hg)
      by_cases hone : d=1
      · subst d
        have h1 : 1 ≤ 2*a*1 := by dsimp [a]; omega
        exact side_mono (side_of_compressible (VCOne.compress_one hg)) h1 (Nat.zero_le _)
      have htwo : 1 < d := by omega
      have hlt : d/2 < d := by omega
      obtain ⟨pool,hvc,hseed⟩ := hA X G d htwo hg
      have hpool : ∀ K, SideCompressible (pool K) (2*a*(d/2)) (8*a*(d/2)) :=
        fun K => ih (d/2) hlt (pool K) (hvc K)
      have hs := compose_side pool hseed hpool
      have hhalf : 2*(d/2) ≤ d := by omega
      have ha : A ≤ a := by simp [a]
      have hr : A*d ≤ a*d := Nat.mul_le_mul_right d ha
      have hk : 2*a*(d/2) ≤ a*d := calc
        2*a*(d/2) = a*(2*(d/2)) := by ring
        _ ≤ a*d := Nat.mul_le_mul_left a hhalf
      have hsum : A*d+2*a*(d/2) ≤ 2*a*d := calc
        _ ≤ a*d+a*d := Nat.add_le_add hr hk
        _ = _ := by ring
      have hb : 8*a*(d/2) ≤ 4*a*d := calc
        8*a*(d/2) = (4*a)*(2*(d/2)) := by ring
        _ ≤ (4*a)*d := Nat.mul_le_mul_left (4*a) hhalf
      have hmark : 2*(A*d+2*a*(d/2)) ≤ 4*a*d := calc
        _ ≤ 2*(2*a*d) := Nat.mul_le_mul_left 2 hsum
        _ = _ := by ring
      have hbits : 2*(A*d+2*a*(d/2))+8*a*(d/2) ≤ 8*a*d := calc
        _ ≤ 4*a*d+4*a*d := Nat.add_le_add hmark hb
        _ = _ := by ring
      exact side_mono hs hsum hbits
  exact ⟨2*a*d,8*a*d,by calc
      2*a*d+8*a*d = 10*a*d := by ring
      _ ≤ _ := le_rfl,main d H hd⟩

theorem linear_of_halving (hh : UniformHalving.{u}) (hbits : BitElimination.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨C,hC⟩ := linearBits_of_halving hh
  refine ⟨9*C+3,?_⟩
  intro X H d hd
  by_cases hz : d=0
  · subst d
    simpa only [Nat.mul_zero] using compress_zero hd
  obtain ⟨k,b,hkb,h⟩ := hC X H d hd
  apply compressible_mono (eliminate_all hbits h)
  have h₁ : 9*k+3*b+3 ≤ 9*(C*d)+3 := by omega
  calc
    9*k+3*b+3 ≤ 9*(C*d)+3 := h₁
    _ ≤ 9*(C*d)+3*d := by omega
    _ = (9*C+3)*d := by ring

def SmallSupport (X : Type u) (d : ℕ) : Set (X → Bool) :=
  {f | ∀ A : Finset X, (∀ x ∈ A, f x = true) → A.card ≤ d}

def Conditioned (H : Set (X → Bool)) (K : Sample X) : Set (X → Bool) :=
  {f | f ∈ H ∧ Fits f K}

theorem smallSupport_vc (d : ℕ) : VCAtMost (SmallSupport X d) d := by
  intro A hA
  obtain ⟨f,hf,hfit⟩ := hA (fun _ => true)
  exact hf A hfit

noncomputable def positives (S : Sample X) : Sample X :=
  by classical exact S.filter fun p => p.2 = true

noncomputable def positiveDecoder (K : Sample X) (x : X) : Bool :=
  by classical exact decide ((x,true) ∈ K)

lemma support_positive_card {d : ℕ} {S : Sample X} {g : X → Bool}
    (hg : g ∈ SmallSupport X d) (hfit : Fits g S) :
    (positives S).card ≤ d := by
  classical
  let K := positives S
  have hinj : Set.InjOn Prod.fst (↑K : Set (X × Bool)) := by
    intro p hp q hq he
    have hp' : p.2 = true := (Finset.mem_filter.mp hp).2
    have hq' : q.2 = true := (Finset.mem_filter.mp hq).2
    exact Prod.ext he (hp'.trans hq'.symm)
  have hcard : (K.image Prod.fst).card = K.card := Finset.card_image_of_injOn hinj
  have hone : ∀ x ∈ K.image Prod.fst, g x = true := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpS,hptrue⟩ := Finset.mem_filter.mp hp
    exact (hfit p.1 p.2 hpS).trans hptrue
  have hle := hg (K.image Prod.fst) hone
  rwa [hcard] at hle

lemma positiveDecoder_fits {H : Set (X → Bool)} {S : Sample X}
    (hr : Realizable H S) : Fits (positiveDecoder (positives S)) S := by
  classical
  obtain ⟨g,_,hfit⟩ := hr
  intro x y hy
  cases y
  · have hn : (x,true) ∉ positives S := by
      intro hp
      have he : false = true :=
        (hfit x false hy).symm.trans (hfit x true (Finset.mem_filter.mp hp).1)
      contradiction
    simp [positiveDecoder,hn]
  · have hp : (x,true) ∈ positives S := Finset.mem_filter.mpr ⟨hy,rfl⟩
    simp [positiveDecoder,hp]

lemma singleton_vc_zero (h : X → Bool) : VCAtMost ({h} : Set (X → Bool)) 0 := by
  classical
  intro A hA
  by_contra hn
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨g,hg,hfit⟩ := hA (fun x => !h x)
  have he := Set.mem_singleton_iff.mp hg
  subst g
  have hh : h x = !(h x) := hfit x hx
  cases hv : h x <;> simp [hv] at hh

theorem support_reduces_to_zero (d : ℕ) :
    ReduceBySeed (SmallSupport X d) d 0 := by
  refine ⟨fun K => {positiveDecoder K},fun K => singleton_vc_zero _,?_⟩
  intro S hS
  obtain ⟨g,hg,hfit⟩ := hS
  refine ⟨positives S, ?_,support_positive_card hg hfit,?_⟩
  · classical
    exact Finset.filter_subset _ _
  · exact ⟨positiveDecoder (positives S),rfl,positiveDecoder_fits (H := SmallSupport X d) ⟨g,hg,hfit⟩⟩

theorem support_conditioning_obstruction [Fintype X] (r : ℕ)
    (hn : r+2 ≤ Fintype.card X) :
    ∃ S : Sample X, Realizable (SmallSupport X 2) S ∧
      ∀ K : Sample X, K ⊆ S → K.card ≤ r →
        ¬ VCAtMost (Conditioned (SmallSupport X 2) K) 1 := by
  classical
  let e : X ↪ (X × Bool) := ⟨fun x => (x,false),fun x y h => congrArg Prod.fst h⟩
  let S : Sample X := Finset.univ.map e
  have hS : ∀ p ∈ S, p.2 = false := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hp
    rfl
  have hz : (fun _ : X => false) ∈ SmallSupport X 2 := by
    intro A h
    have ha : A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have hh := h x hx
      contradiction
    simp [ha]
  refine ⟨S,⟨fun _ => false,hz,fun x y hxy => (hS (x,y) hxy).symm⟩,?_⟩
  intro K hKS hk hvc
  let P : Finset X := K.image Prod.fst
  have hp : P.card ≤ r := Finset.card_image_le.trans hk
  have hcard : 2 ≤ ((Finset.univ : Finset X) \ P).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P),Finset.card_univ]
    omega
  obtain ⟨B,hB,hBcard⟩ := Finset.exists_subset_card_eq hcard
  have hsh : Shatters (Conditioned (SmallSupport X 2) K) B := by
    intro b
    let f (x : X) := if x ∈ B then b x else false
    have hf : f ∈ SmallSupport X 2 := by
      intro A hA
      have hAB : A ⊆ B := by
        intro x hx
        by_contra hnot
        have he := hA x hx
        simp [f,hnot] at he
      exact (Finset.card_le_card hAB).trans_eq hBcard
    have hfit : Fits f K := by
      intro x y hxy
      have hxP : x ∈ P := Finset.mem_image.mpr ⟨(x,y),hxy,rfl⟩
      have hnot : x ∉ B := fun hxB => (Finset.mem_sdiff.mp (hB hxB)).2 hxP
      simp only [f,ite_eq_right hnot]
      exact (hS (x,y) (hKS hxy)).symm
    exact ⟨f,⟨hf,hfit⟩,fun x hx => by simp [f,hx]⟩
  have hle := hvc B hsh
  omega

theorem raw_conditioning_cannot_halve (r : ℕ) :
    ∃ (X : Type) (H : Set (X → Bool)) (S : Sample X),
      VCAtMost H 2 ∧ Realizable H S ∧
      ∀ K : Sample X, K ⊆ S → K.card ≤ r → ¬ VCAtMost (Conditioned H K) 1 := by
  obtain ⟨S,hS,hbad⟩ := support_conditioning_obstruction (X := Fin (r+2)) r (by simp)
  exact ⟨Fin (r+2),SmallSupport _ 2,S,smallSupport_vc 2,hS,hbad⟩

end SampleCompression.DimensionHalving

-- SampleCompressionSmallSupportWeakTrace
namespace SampleCompression.SeedResearch
open SampleCompression.DimensionHalving
universe u
variable {X : Type u}

lemma trace_eq_label {K : Sample X} {p : X × Bool} {f g : X → Bool}
    (he : correctPoints f K = correctPoints g K) (hp : p ∈ K) : f p.1 = g p.1 := by
  by_cases hg : g p.1 = p.2
  · have hm : p ∈ correctPoints g K := Finset.mem_filter.mpr ⟨hp,hg⟩
    rw [← he] at hm
    exact (Finset.mem_filter.mp hm).2.trans hg.symm
  · have hf := trace_mistake_transfer he hp hg
    exact SampleCompression.VCOne.bool_other _ _ _ hf hg

lemma saturated_support_unique [DecidableEq X] {d : ℕ} {W : Finset X} {g : X → Bool}
    (hg : g ∈ SmallSupport X d) (hW : W.card = d)
    (htrue : ∀ x ∈ W, g x = true) : ∀ x, g x = decide (x ∈ W) := by
  classical
  intro x
  by_cases hx : x ∈ W
  · simp [hx,htrue x hx]
  · have hn : g x ≠ true := by
      intro ht
      have hfit : ∀ y ∈ insert x W, g y = true := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ht
        · exact htrue y hy
      have hc := hg (insert x W) hfit
      rw [Finset.card_insert_of_notMem hx,hW] at hc
      omega
    cases h : g x <;> simp_all

theorem smallSupport_weak_trace (d : ℕ) {pool : Sample X → Finset (X → Bool)}
    (hpool : IsTraceSystem (SmallSupport X d) pool) {S : Sample X}
    (hS : Realizable (SmallSupport X d) S) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ 4*d ∧ WeakLaw (pool K) S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hS
  let P := positives S
  let N := S.filter (fun p => p.2 = false)
  have hP : P ⊆ S := Finset.filter_subset _ _
  have hN : N ⊆ S := Finset.filter_subset _ _
  have hPc : P.card ≤ d := support_positive_card ht htfit
  have hPN : Disjoint P N := by
    apply Finset.disjoint_left.mpr
    intro p hp hn
    have hh := (Finset.mem_filter.mp hp).2
    have hh' := (Finset.mem_filter.mp hn).2
    rw [hh] at hh'
    contradiction
  have hSN : P ∪ N = S := by
    ext p
    simp only [Finset.mem_union,P,N,positives,Finset.mem_filter]
    cases p.2 <;> simp
  let m := d-P.card
  have hsum : P.card+m = d := by dsimp [m]; omega
  have hinj : Set.InjOn Prod.fst (↑S : Set (X × Bool)) := by
    intro p hp q hq he
    apply Prod.ext he
    have hh := htfit p.1 p.2 hp
    have hh' := htfit q.1 q.2 hq
    exact hh.symm.trans (he.symm ▸ hh')
  have make (B : Sample X) (hB : B ⊆ N) (hBc : B.card = m)
      (K : Sample X) (hBK : P ∪ B ⊆ K) :
      ∃ f ∈ pool K, ∀ x, f x = decide (x ∈ (P ∪ B).image Prod.fst) := by
    let W := (P ∪ B).image Prod.fst
    have hPS : P ∪ B ⊆ S := Finset.union_subset hP (hB.trans hN)
    have hWc : W.card = d := by
      rw [Finset.card_image_of_injOn (hinj.mono (by exact hPS)),
        Finset.card_union_of_disjoint (hPN.mono_right hB),hBc,hsum]
    let g (x : X) := decide (x ∈ W)
    have hg : g ∈ SmallSupport X d := by
      intro A hA
      have hAW : A ⊆ W := by intro x hx; simpa [g] using hA x hx
      exact (Finset.card_le_card hAW).trans_eq hWc
    obtain ⟨f,hf,he⟩ := (hpool K).2.1 g hg
    have hfH := (hpool K).1 hf
    have hfW : ∀ x ∈ W, f x = true := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      have hpK : p ∈ K := hBK hp
      rw [trace_eq_label he hpK]
      exact decide_eq_true hx
    exact ⟨f,hf,saturated_support_unique hfH hWc hfW⟩
  by_cases hmzero : m=0
  · obtain ⟨f,hf,he⟩ := make ∅ (Finset.empty_subset _) (by simp [hmzero]) P (by simp)
    refine ⟨P,hP,by omega,weakLaw_of_fitting_row hf ?_⟩
    intro x y hp
    rw [he]
    simp only [Finset.union_empty]
    cases y
    · have hn : x ∉ P.image Prod.fst := by
        intro hx
        obtain ⟨p,hp',he⟩ := Finset.mem_image.mp hx
        have he' : p = (x,false) := hinj (hP hp') hp he
        rw [he'] at hp'
        have hh := (Finset.mem_filter.mp hp').2
        contradiction
      simp [hn]
    · have hx : x ∈ P.image Prod.fst := Finset.mem_image.mpr ⟨(x,true),Finset.mem_filter.mpr ⟨hp,rfl⟩,rfl⟩
      simp [hx]
  · by_cases hnsmall : N.card ≤ 4*m
    · obtain ⟨f,hf,he⟩ := (hpool S).2.1 target ht
      have hSc : S.card ≤ 4*d := by
        rw [← hSN,Finset.card_union_of_disjoint hPN]
        omega
      exact ⟨S,Finset.Subset.rfl,hSc,weakLaw_of_fitting_row hf
        (trace_fit_transfer he Finset.Subset.rfl htfit)⟩
    · obtain ⟨E,hEN,hEc⟩ := Finset.exists_subset_card_eq (show 4*m ≤ N.card by omega)
      let e : Fin 4 × Fin m ≃ ↥E := Fintype.equivOfCardEq (by simp [hEc])
      let B (i : Fin 4) : Sample X := Finset.univ.image (fun j : Fin m => (e (i,j)).val)
      have hBE (i : Fin 4) : B i ⊆ E := by
        intro p hp
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
        exact (e (i,j)).property
      have hBc (i : Fin 4) : (B i).card = m := by
        have hi : Function.Injective (fun j : Fin m => (e (i,j)).val) := by
          intro j k hjk
          exact congrArg Prod.snd (e.injective (Subtype.ext hjk))
        rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
      have hBi {i j : Fin 4} {p : X × Bool} (hi : p ∈ B i) (hj : p ∈ B j) : i = j := by
        obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hi
        obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hj
        exact congrArg Prod.fst (e.injective (Subtype.ext (ha.trans hb.symm)))
      let K := P ∪ E
      have hKS : K ⊆ S := Finset.union_subset hP (hEN.trans hN)
      have hKc : K.card ≤ 4*d := (Finset.card_union_le _ _).trans (by omega)
      have hchoose (i : Fin 4) : ∃ f ∈ pool K, ∀ x, f x = decide (x ∈ (P∪B i).image Prod.fst) :=
        make (B i) ((hBE i).trans hEN) (hBc i) K (Finset.union_subset_union Finset.Subset.rfl (hBE i))
      choose f hf hfe using hchoose
      have hfneg (i : Fin 4) {p : X × Bool} (hp : p ∈ N) : (f i p.1 = true ↔ p ∈ B i) := by
        rw [hfe]
        simp only [decide_eq_true_eq]
        constructor
        · intro hx
          obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp hx
          have hqS : q ∈ S := (Finset.union_subset hP ((hBE i).trans (hEN.trans hN))) hq
          have he := hinj hqS (hN hp) hqp
          subst q
          rcases Finset.mem_union.mp hq with hpP | hpB
          · exact (Finset.disjoint_left.mp hPN hpP hp).elim
          · exact hpB
        · intro hpB
          exact Finset.mem_image.mpr ⟨p,Finset.mem_union_right _ hpB,rfl⟩
      have hfpos (i : Fin 4) {p : X × Bool} (hp : p ∈ P) : f i p.1 = true := by
        rw [hfe]
        exact decide_eq_true (Finset.mem_image.mpr ⟨p,Finset.mem_union_left _ hp,rfl⟩)
      have hfinj : Function.Injective f := by
        intro i j he
        obtain ⟨p,hp⟩ := Finset.card_pos.mp (by rw [hBc]; omega : 0 < (B i).card)
        have hpN := hEN (hBE i hp)
        have hfi := (hfneg i hpN).mpr hp
        rw [he] at hfi
        exact hBi hp ((hfneg j hpN).mp hfi)
      let C := Finset.univ.image f
      have hCc : C.card = 4 := by rw [Finset.card_image_of_injective _ hfinj,Finset.card_univ,Fintype.card_fin]
      have hCP : C ⊆ pool K := by
        intro g hg
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
        exact hf i
      have hCn : C.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨K,hKS,hKc,weakLaw_of_subpool hCP hCn ?_⟩
      intro p hp
      have hbad : (C.filter (fun g => g p.1 ≠ p.2)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro g hg j hj
        obtain ⟨hgC,hgn⟩ := Finset.mem_filter.mp hg
        obtain ⟨hjC,hjn⟩ := Finset.mem_filter.mp hj
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hgC
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hjC
        have hpp : p ∈ P ∪ N := by rwa [hSN]
        rcases Finset.mem_union.mp hpp with hpP | hpN
        · exact (hgn ((hfpos i hpP).trans (Finset.mem_filter.mp hpP).2.symm)).elim
        · have hb : p.2 = false := (Finset.mem_filter.mp hpN).2
          have hi : f i p.1 = true := by cases he : f i p.1 <;> simp_all
          have hk : f k p.1 = true := by cases he : f k p.1 <;> simp_all
          exact congrArg f (hBi ((hfneg i hpN).mp hi) ((hfneg k hpN).mp hk))
      have hsum' : (C.filter (fun g => g p.1 = p.2)).card + (C.filter (fun g => g p.1 ≠ p.2)).card = C.card :=
        Finset.card_filter_add_card_filter_not (s := C) (fun g => g p.1 = p.2)
      omega

end SampleCompression.SeedResearch

-- SampleCompressionGreedyWeakTrace
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

theorem weak_trace_of_bounded_version_errors {H : Set (X → Bool)}
    {pool : Sample X → Finset (X → Bool)} {S K0 : Sample X} {r : ℕ}
    (hpool : IsTraceSystem H pool) (hS : Realizable H S) (hK0 : K0 ⊆ S)
    (hbound : ∀ g ∈ H, Fits g K0 → (deviations g S).card ≤ r) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ K0.card+4*r ∧ WeakLaw (pool K) S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hS
  have maxPick (U : Sample X) (hU : U ⊆ S) :
      ∃ g ∈ H, Fits g U ∧ ∀ f ∈ H, Fits f U → (deviations f S).card ≤ (deviations g S).card := by
    let F := S.powerset.filter (fun B => ∃ g ∈ H, Fits g U ∧ deviations g S = B)
    have hF : F.Nonempty := by
      refine ⟨deviations target S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩⟩
      exact ⟨target,ht,fun x y hp => htfit x y (hU hp),rfl⟩
    obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image F Finset.card hF
    obtain ⟨g,hg,hgU,hgB⟩ := (Finset.mem_filter.mp hB).2
    refine ⟨g,hg,hgU,?_⟩
    intro f hf hfU
    have hfF : deviations f S ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),f,hf,hfU,rfl⟩
    simpa only [hgB] using hmax (deviations f S) hfF
  let pick (U : Sample X) : X → Bool :=
    if hU : U ⊆ S then Classical.choose (maxPick U hU) else target
  have hpick (U : Sample X) (hU : U ⊆ S) :
      pick U ∈ H ∧ Fits (pick U) U ∧
      ∀ f ∈ H, Fits f U → (deviations f S).card ≤ (deviations (pick U) S).card := by
    simpa only [pick,dite_eq_left hU] using Classical.choose_spec (maxPick U hU)
  let seed : ℕ → Sample X := Nat.rec K0 (fun _ U => U ∪ deviations (pick U) S)
  have hsuc (n : ℕ) : seed (n+1) = seed n ∪ deviations (pick (seed n)) S := rfl
  have hmono : Monotone seed := monotone_nat_of_le_succ fun n => by
    rw [hsuc]
    exact Finset.subset_union_left
  have hsub (n : ℕ) : seed n ⊆ S := by
    induction n with
    | zero => exact hK0
    | succ n ih => rw [hsuc]; exact Finset.union_subset ih (Finset.filter_subset _ _)
  have hzero (n : ℕ) : K0 ⊆ seed n := hmono (Nat.zero_le n)
  have hcard (n : ℕ) : (seed n).card ≤ K0.card+n*r := by
    induction n with
    | zero => change K0.card ≤ _; simp
    | succ n ih =>
      obtain ⟨hg,hfit,_⟩ := hpick (seed n) (hsub n)
      have hfit0 : Fits (pick (seed n)) K0 := fun x y hp => hfit x y (hzero n hp)
      have hb := hbound _ hg hfit0
      rw [hsuc]
      exact (Finset.card_union_le _ _).trans (by rw [Nat.succ_mul]; omega)
  let K := seed 4
  let D (i : Fin 4) := deviations (pick (seed i.val)) S
  have hDK (i : Fin 4) : D i ⊆ K := by
    have h1 : D i ⊆ seed (i.val+1) := by rw [hsuc]; exact Finset.subset_union_right
    exact h1.trans (hmono (by omega : i.val+1 ≤ 4))
  have hpair {i j : Fin 4} {p : X × Bool} (hi : p ∈ D i) (hj : p ∈ D j) : i = j := by
    have help (a b : Fin 4) (hab : a.val < b.val) (ha : p ∈ D a) (hb : p ∈ D b) : False := by
      have h1 : D a ⊆ seed (a.val+1) := by rw [hsuc]; exact Finset.subset_union_right
      have h2 := hmono (by omega : a.val+1 ≤ b.val)
      have hp := (h1.trans h2) ha
      have hh := (hpick (seed b.val) (hsub b.val)).2.1 p.1 p.2 hp
      exact (Finset.mem_filter.mp hb).2 hh.symm
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (help i j h hi hj).elim
    · exact Fin.ext h
    · exact (help j i h hj hi).elim
  have hchoose (i : Fin 4) : ∃ f ∈ pool K, deviations f S = D i := by
    obtain ⟨hg,hgfit,hmax⟩ := hpick (seed i.val) (hsub i.val)
    obtain ⟨f,hf,he⟩ := (hpool K).2.1 (pick (seed i.val)) hg
    have hfH := (hpool K).1 hf
    have hseedK : seed i.val ⊆ K := hmono (by omega : i.val ≤ 4)
    have hfFit := trace_fit_transfer he hseedK hgfit
    have hle := hmax f hfH hfFit
    have hDsub : D i ⊆ deviations f S := by
      intro p hp
      obtain ⟨hpS,hpg⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpS,Ne.symm (trace_mistake_transfer he (hDK i hp) (Ne.symm hpg))⟩
    exact ⟨f,hf,(Finset.eq_of_subset_of_card_le hDsub hle).symm⟩
  choose f hf hfe using hchoose
  refine ⟨K,hsub 4,hcard 4,?_⟩
  by_cases hE : ∃ i, D i = ∅
  · obtain ⟨i,hi⟩ := hE
    apply weakLaw_of_fitting_row (hf i)
    intro x y hp
    by_contra hn
    have hmem : (x,y) ∈ deviations (f i) S := Finset.mem_filter.mpr ⟨hp,Ne.symm hn⟩
    rw [hfe i,hi] at hmem
    exact Finset.notMem_empty _ hmem
  · have hfinj : Function.Injective f := by
      intro i j he
      obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hE ⟨i,h⟩)
      have hj : p ∈ D j := by rw [← hfe i,he,hfe j] at hp; exact hp
      have hi : p ∈ D i := by rw [← hfe j,← he,hfe i] at hj; exact hj
      exact hpair hi hj
    let C := Finset.univ.image f
    have hCc : C.card = 4 := by rw [Finset.card_image_of_injective _ hfinj,Finset.card_univ,Fintype.card_fin]
    have hCP : C ⊆ pool K := by
      intro g hg
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      exact hf i
    have hCn : C.Nonempty := Finset.card_pos.mp (by omega)
    refine weakLaw_of_subpool hCP hCn ?_
    intro p hp
    have hbad : (C.filter (fun g => g p.1 ≠ p.2)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro g hg j hj
      obtain ⟨hgC,hgn⟩ := Finset.mem_filter.mp hg
      obtain ⟨hjC,hjn⟩ := Finset.mem_filter.mp hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hgC
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hjC
      have hgi : p ∈ D i := by
        rw [← hfe i]
        exact Finset.mem_filter.mpr ⟨hp,Ne.symm hgn⟩
      have hgj : p ∈ D k := by
        rw [← hfe k]
        exact Finset.mem_filter.mpr ⟨hp,Ne.symm hjn⟩
      exact congrArg f (hpair hgi hgj)
    have hsum : (C.filter (fun g => g p.1 = p.2)).card + (C.filter (fun g => g p.1 ≠ p.2)).card = C.card :=
      Finset.card_filter_add_card_filter_not (s := C) (fun g => g p.1 = p.2)
    omega

theorem subclass_smallSupport_weak_trace (d : ℕ) {H : Set (X → Bool)}
    (hH : H ⊆ SampleCompression.DimensionHalving.SmallSupport X d)
    {pool : Sample X → Finset (X → Bool)} (hpool : IsTraceSystem H pool)
    {S : Sample X} (hS : Realizable H S) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ 4*d ∧ WeakLaw (pool K) S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hS
  let P := SampleCompression.DimensionHalving.positives S
  have hP : P ⊆ S := Finset.filter_subset _ _
  have hPc : P.card ≤ d :=
    SampleCompression.DimensionHalving.support_positive_card (hH ht) htfit
  have hinj : Set.InjOn Prod.fst (↑S : Set (X × Bool)) := by
    intro p hp q hq he
    apply Prod.ext he
    exact (htfit p.1 p.2 hp).symm.trans (he.symm ▸ htfit q.1 q.2 hq)
  have hB : ∀ g ∈ H, Fits g P → (deviations g S).card ≤ d-P.card := by
    intro g hg hfit
    let B := deviations g S
    have hBS : B ⊆ S := Finset.filter_subset _ _
    have hdis : Disjoint P B := by
      apply Finset.disjoint_left.mpr
      intro p hp hb
      exact (Finset.mem_filter.mp hb).2 ((hfit p.1 p.2 hp).symm)
    have hall : ∀ p ∈ P ∪ B, g p.1 = true := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (hfit p.1 p.2 hp).trans (Finset.mem_filter.mp hp).2
      · have hp' := Finset.mem_filter.mp hp
        have hfalse : p.2 = false := by
          cases he : p.2
          · rfl
          · exact (hp'.2 ((hfit p.1 p.2 (Finset.mem_filter.mpr ⟨hp'.1,he⟩)).symm)).elim
        cases hgx : g p.1 <;> simp_all
    have hS' : P ∪ B ⊆ S := Finset.union_subset hP hBS
    have hc := hH hg ((P∪B).image Prod.fst) (by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact hall p hp)
    rw [Finset.card_image_of_injOn (hinj.mono (by exact hS')),Finset.card_union_of_disjoint hdis] at hc
    change B.card ≤ d-P.card
    omega
  obtain ⟨K,hK,hKc,hlaw⟩ := weak_trace_of_bounded_version_errors hpool ⟨target,ht,htfit⟩ hP hB
  exact ⟨K,hK, hKc.trans (by omega),hlaw⟩

end SampleCompression.SeedResearch

-- SampleCompressionCertifiedBlocks
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

def ErrorBlockCertificate (H : Set (X → Bool)) (S U T : Sample X)
    (g : X → Bool) : Prop :=
  T ⊆ S ∧
  (∀ f ∈ H, Fits f U → correctPoints f T = correctPoints g T →
    deviations f S = deviations g S) ∧
  (∀ f ∈ H, Fits f U → Fits f T →
    Disjoint (deviations g S) (deviations f S))

def UniformErrorBlocks (H : Set (X → Bool)) (S K0 : Sample X) (r : ℕ) : Prop :=
  ∀ U : Sample X, K0 ⊆ U → U ⊆ S →
    ∃ g ∈ H, Fits g U ∧ ∃ T : Sample X, T.card ≤ r ∧ ErrorBlockCertificate H S U T g

lemma correctPoints_mono_eq {f g : X → Bool} {K T : Sample X}
    (hTK : T ⊆ K) (he : correctPoints f K = correctPoints g K) :
    correctPoints f T = correctPoints g T := by
  classical
  ext p
  constructor <;> intro hp
  · obtain ⟨hpT,hpf⟩ := Finset.mem_filter.mp hp
    have hpK : p ∈ correctPoints f K := Finset.mem_filter.mpr ⟨hTK hpT,hpf⟩
    rw [he] at hpK
    exact Finset.mem_filter.mpr ⟨hpT,(Finset.mem_filter.mp hpK).2⟩
  · obtain ⟨hpT,hpg⟩ := Finset.mem_filter.mp hp
    have hpK : p ∈ correctPoints g K := Finset.mem_filter.mpr ⟨hTK hpT,hpg⟩
    rw [← he] at hpK
    exact Finset.mem_filter.mpr ⟨hpT,(Finset.mem_filter.mp hpK).2⟩

theorem weak_trace_of_certified_blocks {H : Set (X → Bool)}
    {pool : Sample X → Finset (X → Bool)} {S K0 : Sample X} {r : ℕ}
    (hpool : IsTraceSystem H pool) (hS : Realizable H S) (hK0 : K0 ⊆ S)
    (hblocks : UniformErrorBlocks H S K0 r) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ K0.card+4*r ∧ WeakLaw (pool K) S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hS
  let pick (U : Sample X) : (X → Bool) × Sample X :=
    if h : K0 ⊆ U ∧ U ⊆ S then
      (Classical.choose (hblocks U h.1 h.2),
       Classical.choose (Classical.choose_spec (hblocks U h.1 h.2)).2.2)
    else (target,∅)
  have hpick (U : Sample X) (h0 : K0 ⊆ U) (hU : U ⊆ S) :
      (pick U).1 ∈ H ∧ Fits (pick U).1 U ∧ (pick U).2.card ≤ r ∧
        ErrorBlockCertificate H S U (pick U).2 (pick U).1 := by
    let h := hblocks U h0 hU
    have h' := Classical.choose_spec h
    have h'' := Classical.choose_spec h'.2.2
    have hp : K0 ⊆ U ∧ U ⊆ S := ⟨h0,hU⟩
    simpa only [pick,dite_eq_left hp] using And.intro h'.1 (And.intro h'.2.1 h'')
  let seed : ℕ → Sample X := Nat.rec K0 (fun _ U => U ∪ (pick U).2)
  have hsuc (n : ℕ) : seed (n+1) = seed n ∪ (pick (seed n)).2 := rfl
  have hmono : Monotone seed := monotone_nat_of_le_succ fun n => by
    rw [hsuc]
    exact Finset.subset_union_left
  have hzero (n : ℕ) : K0 ⊆ seed n := hmono (Nat.zero_le n)
  have hsub (n : ℕ) : seed n ⊆ S := by
    induction n with
    | zero => exact hK0
    | succ n ih =>
      have hT := (hpick (seed n) (hzero n) ih).2.2.2.1
      rw [hsuc]
      exact Finset.union_subset ih hT
  have hcard (n : ℕ) : (seed n).card ≤ K0.card+n*r := by
    induction n with
    | zero => change K0.card ≤ _; simp
    | succ n ih =>
      have hb := (hpick (seed n) (hzero n) (hsub n)).2.2.1
      rw [hsuc]
      exact (Finset.card_union_le _ _).trans (by rw [Nat.succ_mul]; omega)
  let K := seed 4
  let D (i : Fin 4) := deviations (pick (seed i.val)).1 S
  have hTK (i : Fin 4) : (pick (seed i.val)).2 ⊆ K := by
    have h1 : (pick (seed i.val)).2 ⊆ seed (i.val+1) := by rw [hsuc]; exact Finset.subset_union_right
    exact h1.trans (hmono (by omega : i.val+1 ≤ 4))
  have hpair {i j : Fin 4} {p : X × Bool} (hi : p ∈ D i) (hj : p ∈ D j) : i = j := by
    have help (a b : Fin 4) (hab : a.val < b.val) (ha : p ∈ D a) (hb : p ∈ D b) : False := by
      have h1 : (pick (seed a.val)).2 ⊆ seed (a.val+1) := by
        rw [hsuc]
        exact Finset.subset_union_right
      have hT : (pick (seed a.val)).2 ⊆ seed b.val := h1.trans (hmono (by omega : a.val+1 ≤ b.val))
      obtain ⟨hg,hfit,_,_⟩ := hpick (seed b.val) (hzero _) (hsub _)
      have hfitU : Fits (pick (seed b.val)).1 (seed a.val) :=
        fun x y hxy => hfit x y (hmono (by omega : a.val ≤ b.val) hxy)
      have hfitT : Fits (pick (seed b.val)).1 (pick (seed a.val)).2 :=
        fun x y hxy => hfit x y (hT hxy)
      have hd := (hpick (seed a.val) (hzero _) (hsub _)).2.2.2.2.2 _ hg hfitU hfitT
      exact Finset.disjoint_left.mp hd ha hb
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (help i j h hi hj).elim
    · exact Fin.ext h
    · exact (help j i h hj hi).elim
  have hchoose (i : Fin 4) : ∃ f ∈ pool K, deviations f S = D i := by
    obtain ⟨hg,hfit,_,hcert⟩ := hpick (seed i.val) (hzero _) (hsub _)
    obtain ⟨f,hf,he⟩ := (hpool K).2.1 _ hg
    have hfH := (hpool K).1 hf
    have hfU := trace_fit_transfer he (hmono (by omega : i.val ≤ 4)) hfit
    exact ⟨f,hf,hcert.2.1 f hfH hfU (correctPoints_mono_eq (hTK i) he)⟩
  choose f hf hfe using hchoose
  refine ⟨K,hsub 4,hcard 4,?_⟩
  by_cases hE : ∃ i, D i = ∅
  · obtain ⟨i,hi⟩ := hE
    apply weakLaw_of_fitting_row (hf i)
    intro x y hp
    by_contra hn
    have hmem : (x,y) ∈ deviations (f i) S := Finset.mem_filter.mpr ⟨hp,Ne.symm hn⟩
    rw [hfe i,hi] at hmem
    exact Finset.notMem_empty _ hmem
  · have hfinj : Function.Injective f := by
      intro i j he
      obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hE ⟨i,h⟩)
      have hj : p ∈ D j := by rw [← hfe i,he,hfe j] at hp; exact hp
      have hi : p ∈ D i := by rw [← hfe j,← he,hfe i] at hj; exact hj
      exact hpair hi hj
    let C := Finset.univ.image f
    have hCc : C.card = 4 := by rw [Finset.card_image_of_injective _ hfinj,Finset.card_univ,Fintype.card_fin]
    have hCP : C ⊆ pool K := by
      intro g hg
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      exact hf i
    have hCn : C.Nonempty := Finset.card_pos.mp (by omega)
    refine weakLaw_of_subpool hCP hCn ?_
    intro p hp
    have hbad : (C.filter (fun g => g p.1 ≠ p.2)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro g hg j hj
      obtain ⟨hgC,hgn⟩ := Finset.mem_filter.mp hg
      obtain ⟨hjC,hjn⟩ := Finset.mem_filter.mp hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hgC
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hjC
      have hgi : p ∈ D i := by
        rw [← hfe i]
        exact Finset.mem_filter.mpr ⟨hp,Ne.symm hgn⟩
      have hgj : p ∈ D k := by
        rw [← hfe k]
        exact Finset.mem_filter.mpr ⟨hp,Ne.symm hjn⟩
      exact congrArg f (hpair hgi hgj)
    have hsum : (C.filter (fun g => g p.1 = p.2)).card + (C.filter (fun g => g p.1 ≠ p.2)).card = C.card :=
      Finset.card_filter_add_card_filter_not (s := C) (fun g => g p.1 = p.2)
    omega

def FiniteUniformCertifiedBlocks : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d → ∀ S, Realizable H S →
      ∃ K0 : Sample X, K0 ⊆ S ∧ K0.card ≤ A*d ∧ UniformErrorBlocks H S K0 (A*d)

theorem selectable_trace_of_certified_blocks (h : FiniteUniformCertifiedBlocks.{u}) :
    FiniteSelectableWeakTrace.{u} := by
  obtain ⟨A,hA⟩ := h
  refine ⟨5*A,?_⟩
  intro X hX H d hpos hd
  refine ⟨tracePool H,tracePool_is_system H,?_⟩
  intro S hS
  obtain ⟨K0,hK0,hK0c,hblocks⟩ := hA X hX H d hpos hd S hS
  obtain ⟨K,hK,hKc,hlaw⟩ := weak_trace_of_certified_blocks (tracePool_is_system H) hS hK0 hblocks
  exact ⟨K,hK,hKc.trans (by rw [Nat.mul_assoc]; omega),hlaw⟩

theorem linear_of_certified_blocks (h : FiniteUniformCertifiedBlocks.{u}) :
    LinearSampleCompression.{u} :=
  linear_of_finite_selectable_trace (selectable_trace_of_certified_blocks h)

end SampleCompression.SeedResearch

-- SampleCompressionSparseTrace
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

lemma trace_agree_of_point_agree {K : Sample X} {f g : X → Bool}
    (h : ∀ p ∈ K, f p.1 = g p.1) : correctPoints f K = correctPoints g K := by
  classical
  ext p
  constructor <;> intro hp
  · obtain ⟨hpK,hpf⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpK,(h p hpK).symm.trans hpf⟩
  · obtain ⟨hpK,hpg⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpK,(h p hpK).trans hpg⟩

theorem separating_seed (C : Finset (X → Bool)) (S : Sample X)
    (hsep : Set.InjOn (fun g => correctPoints g S) (↑C : Set (X → Bool))) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ C.card ∧
      Set.InjOn (fun g => correctPoints g K) (↑C : Set (X → Bool)) := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨∅,Finset.empty_subset _,by simp,by simp [Set.InjOn]⟩
  | @insert g C hg ih =>
    have hsepC : Set.InjOn (fun g => correctPoints g S) (↑C : Set (X → Bool)) :=
      hsep.mono (by intro f hf; exact Finset.mem_insert_of_mem hf)
    obtain ⟨K,hKS,hKc,hKin⟩ := ih hsepC
    by_cases hcoll : ∃ f ∈ C, correctPoints f K = correctPoints g K
    · obtain ⟨f,hf,he⟩ := hcoll
      have hfg : f ≠ g := fun hh => hg (hh ▸ hf)
      have hdiff : ∃ p ∈ S, f p.1 ≠ g p.1 := by
        by_contra hn
        push Not at hn
        exact hfg (hsep (Finset.mem_insert_of_mem hf) (Finset.mem_insert_self _ _) (trace_agree_of_point_agree hn))
      obtain ⟨p,hp,hne⟩ := hdiff
      let L := insert p K
      refine ⟨L,Finset.insert_subset_iff.mpr ⟨hp,hKS⟩,?_,?_⟩
      · rw [Finset.card_insert_of_notMem hg]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hKc 1)
      · have help {a : X → Bool} (ha : a ∈ C) (hh : correctPoints a L = correctPoints g L) : False := by
          have hhK := correctPoints_mono_eq (Finset.subset_insert _ _) hh
          have haf : a = f := hKin ha hf (hhK.trans he.symm)
          subst a
          exact hne (trace_eq_label hh (Finset.mem_insert_self _ _))
        intro a ha b hb hh
        have ha' : a=g ∨ a∈C := Finset.mem_insert.mp ha
        have hb' : b=g ∨ b∈C := Finset.mem_insert.mp hb
        rcases ha' with rfl | ha'
        · rcases hb' with rfl | hb'
          · rfl
          · exact (help hb' hh.symm).elim
        · rcases hb' with rfl | hb'
          · exact (help ha' hh).elim
          · exact hKin ha' hb' (correctPoints_mono_eq (Finset.subset_insert _ _) hh)
    · refine ⟨K,hKS,hKc.trans (by rw [Finset.card_insert_of_notMem hg]; omega),?_⟩
      intro a ha b hb hh
      have ha' : a=g ∨ a∈C := Finset.mem_insert.mp ha
      have hb' : b=g ∨ b∈C := Finset.mem_insert.mp hb
      rcases ha' with rfl | ha'
      · rcases hb' with rfl | hb'
        · rfl
        · exact (hcoll ⟨b,hb',hh.symm⟩).elim
      · rcases hb' with rfl | hb'
        · exact (hcoll ⟨a,ha',hh⟩).elim
        · exact hKin ha' hb' hh

noncomputable def badTraces (C : Finset (X → Bool)) (K0 : Sample X) (p : X × Bool) : Finset (X → Bool) :=
  by classical exact C.filter (fun g => Fits g K0 ∧ g p.1 ≠ p.2)

theorem weak_trace_of_sparse_error_traces {H : Set (X → Bool)}
    {pool : Sample X → Finset (X → Bool)} {S K0 : Sample X} {q : ℕ}
    (hpool : IsTraceSystem H pool) (hS : Realizable H S) (hK0 : K0 ⊆ S)
    (hq : 0 < q)
    (hbad : ∀ p ∈ S, (badTraces (pool S) K0 p).card ≤ q) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ K0.card+4*q ∧ WeakLaw (pool K) S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hS
  let C := (pool S).filter (fun g => Fits g K0)
  have hCH : (↑C : Set (X → Bool)) ⊆ H := by
    intro g hg
    exact (hpool S).1 (Finset.mem_filter.mp hg).1
  have hCsep : Set.InjOn (fun g => correctPoints g S) (↑C : Set (X → Bool)) :=
    (hpool S).2.2.mono (by intro g hg; exact (Finset.mem_filter.mp hg).1)
  have getRep (g : X → Bool) (hg : g ∈ H) (hfit : Fits g K0) :
      ∃ f ∈ C, correctPoints f S = correctPoints g S := by
    obtain ⟨f,hf,he⟩ := (hpool S).2.1 g hg
    exact ⟨f,Finset.mem_filter.mpr ⟨hf,trace_fit_transfer he hK0 hfit⟩,he⟩
  by_cases hsmall : C.card < 4*q
  · obtain ⟨L,hLS,hLc,hLsep⟩ := separating_seed C S hCsep
    let K := K0 ∪ L
    have hKS : K ⊆ S := Finset.union_subset hK0 hLS
    have hKc : K.card ≤ K0.card+4*q := (Finset.card_union_le _ _).trans (by omega)
    obtain ⟨f,hf,he⟩ := (hpool K).2.1 target ht
    have hfH := (hpool K).1 hf
    have hf0 : Fits f K0 := trace_fit_transfer he Finset.subset_union_left
      (fun x y hp => htfit x y (hK0 hp))
    obtain ⟨a,ha,hea⟩ := getRep f hfH hf0
    obtain ⟨b,hb,heb⟩ := getRep target ht (fun x y hp => htfit x y (hK0 hp))
    have hL : correctPoints a L = correctPoints b L :=
      (correctPoints_mono_eq hLS hea).trans
        ((correctPoints_mono_eq Finset.subset_union_right he).trans
        (correctPoints_mono_eq hLS heb).symm)
    have hab := hLsep ha hb hL
    have hfS : correctPoints f S = correctPoints target S := by rw [← hea,hab,heb]
    exact ⟨K,hKS,hKc,weakLaw_of_fitting_row hf (trace_fit_transfer hfS Finset.Subset.rfl htfit)⟩
  · obtain ⟨E,hEC,hEc⟩ := Finset.exists_subset_card_eq (show 4*q ≤ C.card by omega)
    have hEsep : Set.InjOn (fun g => correctPoints g S) (↑E : Set (X → Bool)) :=
      hCsep.mono (by exact hEC)
    obtain ⟨L,hLS,hLc,hLsep⟩ := separating_seed E S hEsep
    let K := K0 ∪ L
    have hKS : K ⊆ S := Finset.union_subset hK0 hLS
    have hKc : K.card ≤ K0.card+4*q := (Finset.card_union_le _ _).trans (by omega)
    have chooseRep (g : ↥E) : ∃ f ∈ pool K, Fits f K0 ∧ correctPoints f K = correctPoints g.val K := by
      have hg := hCH (hEC g.property)
      have hg0 : Fits g.val K0 := (Finset.mem_filter.mp (hEC g.property)).2
      obtain ⟨f,hf,he⟩ := (hpool K).2.1 g.val hg
      exact ⟨f,hf,trace_fit_transfer he Finset.subset_union_left hg0,he⟩
    choose f hf hff using chooseRep
    have hfinj : Function.Injective f := by
      intro a b he
      apply Subtype.ext
      apply hLsep a.property b.property
      apply correctPoints_mono_eq Finset.subset_union_right
      calc
        correctPoints a.val K = correctPoints (f a) K := (hff a).2.symm
        _ = correctPoints (f b) K := by rw [he]
        _ = correctPoints b.val K := (hff b).2
    let P := E.attach.image f
    have hPc : P.card = 4*q := by
      rw [Finset.card_image_of_injective _ hfinj,Finset.card_attach,hEc]
    have hPP : P ⊆ pool K := by
      intro g hg
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hg
      exact hf a
    have hP0 : ∀ g ∈ P, Fits g K0 := by
      intro g hg
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hg
      exact (hff a).1
    have hPn : P.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨K,hKS,hKc,weakLaw_of_subpool hPP hPn ?_⟩
    intro p hp
    have hPbad : (P.filter fun g => g p.1 ≠ p.2).card ≤ q := by
      have hrep (g : ↥P) : ∃ a ∈ C, correctPoints a S = correctPoints g.val S :=
        getRep g.val ((hpool K).1 (hPP g.property)) (hP0 g.val g.property)
      let rep (g : ↥P) := Classical.choose (hrep g)
      have hrC (g : ↥P) : rep g ∈ C := (Classical.choose_spec (hrep g)).1
      have hrE (g : ↥P) : correctPoints (rep g) S = correctPoints g.val S :=
        (Classical.choose_spec (hrep g)).2
      have hri : Function.Injective rep := by
        intro g j he
        apply Subtype.ext
        apply (hpool K).2.2 (hPP g.property) (hPP j.property)
        apply correctPoints_mono_eq hKS
        exact (hrE g).symm.trans (he ▸ hrE j)
      let Q := P.attach.filter (fun g => g.val p.1 ≠ p.2)
      have hQc : Q.card = (P.filter fun g => g p.1 ≠ p.2).card := by
        have he : Q.image Subtype.val = P.filter (fun g => g p.1 ≠ p.2) := by
          ext g
          constructor
          · intro hg
            obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
            exact Finset.mem_filter.mpr ⟨a.property,(Finset.mem_filter.mp ha).2⟩
          · intro hg
            refine Finset.mem_image.mpr ⟨⟨g,(Finset.mem_filter.mp hg).1⟩,?_,rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,(Finset.mem_filter.mp hg).2⟩
        rw [← he,Finset.card_image_of_injective _ Subtype.val_injective]
      have hle : Q.card ≤ (badTraces (pool S) K0 p).card := by
        apply Finset.card_le_card_of_injOn rep
        · intro g hg
          obtain ⟨hgS,hg0⟩ := Finset.mem_filter.mp (hrC g)
          have hge := trace_eq_label (hrE g) hp
          exact Finset.mem_filter.mpr ⟨hgS,hg0,hge ▸ (Finset.mem_filter.mp hg).2⟩
        · exact hri.injOn
      exact hQc ▸ hle.trans (hbad p hp)
    have hsum : (P.filter (fun g => g p.1 = p.2)).card + (P.filter (fun g => g p.1 ≠ p.2)).card = P.card :=
      Finset.card_filter_add_card_filter_not (s := P) (fun g => g p.1 = p.2)
    omega

end SampleCompression.SeedResearch

-- SampleCompressionCertifiedStarObstruction
namespace SampleCompression.SeedResearch
universe u
variable {V : Type u} [DecidableEq V]

def graphStar (v : V) (x : V × V) : Bool := decide (x.1 = v ∨ x.2 = v)
def StarClass (V : Type u) [DecidableEq V] : Set (V × V → Bool) :=
  {g | g = (fun _ => false) ∨ ∃ v : V, g = graphStar v}

lemma graphStar_true {v : V} {x : V × V} : graphStar v x = true ↔ x.1 = v ∨ x.2 = v := by
  simp [graphStar]

theorem starClass_vc_two : VCAtMost (StarClass V) 2 := by
  classical
  intro A hA
  by_contra hn
  have hthree : 3 ≤ A.card := by omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hrest : 2 ≤ (A.erase p).card := by
    rw [Finset.card_erase_of_mem hp]
    omega
  obtain ⟨B,hB,hBc⟩ := Finset.exists_subset_card_eq hrest
  obtain ⟨q,z,hqz,hBq⟩ := Finset.card_eq_two.mp hBc
  have hq : q ∈ A.erase p := hB (by rw [hBq]; simp)
  have hz : z ∈ A.erase p := hB (by rw [hBq]; simp)
  obtain ⟨hqp,hqA⟩ := Finset.mem_erase.mp hq
  obtain ⟨hzp,hzA⟩ := Finset.mem_erase.mp hz
  let lab (b : Bool × Bool) (x : V × V) : Bool :=
    if x=p then true else if x=q then b.1 else if x=z then b.2 else false
  choose f hf hfit using fun b => hA (lab b)
  have hfp (b : Bool × Bool) : f b p = true := by simpa [lab] using hfit b p hp
  have hfq (b : Bool × Bool) : f b q = b.1 := by simpa [lab,hqp] using hfit b q hqA
  have hfz (b : Bool × Bool) : f b z = b.2 := by simpa [lab,hzp,hqz.symm] using hfit b z hzA
  have hmem (b : Bool × Bool) : f b ∈ ({graphStar p.1,graphStar p.2} : Finset (V × V → Bool)) := by
    rcases hf b with h | ⟨v,h⟩
    · have hh := hfp b
      rw [h] at hh
      contradiction
    · have hh := hfp b
      rw [h,graphStar_true] at hh
      rcases hh with hh | hh
      · subst v
        simp [h]
      · subst v
        simp [h]
  have hinj : Function.Injective f := by
    intro a b he
    apply Prod.ext
    · exact (hfq a).symm.trans ((congrArg (fun g => g q) he).trans (hfq b))
    · exact (hfz a).symm.trans ((congrArg (fun g => g z) he).trans (hfz b))
  have hc : (Finset.univ : Finset (Bool×Bool)).card ≤
      ({graphStar p.1,graphStar p.2} : Finset (V×V → Bool)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro b _
      exact hmem b
    · exact hinj.injOn
  have hfour : (Finset.univ : Finset (Bool×Bool)).card = 4 := by decide
  have htwo : ({graphStar p.1,graphStar p.2} : Finset (V×V → Bool)).card ≤ 2 := by
    calc
      _ ≤ ({graphStar p.2} : Finset (V×V → Bool)).card+1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  omega

noncomputable def negativeSample (V : Type u) [Fintype V] : Sample (V × V) :=
  by classical exact Finset.univ.map ⟨fun x => (x,false),fun _ _ h => congrArg Prod.fst h⟩

omit [DecidableEq V] in
lemma negativeSample_mem [Fintype V] {p : (V×V)×Bool} :
    p ∈ negativeSample V ↔ p.2 = false := by
  classical
  constructor
  · intro hp
    obtain ⟨x,_,h⟩ := Finset.mem_map.mp hp
    exact (congrArg Prod.snd h).symm
  · intro hp
    exact Finset.mem_map.mpr ⟨p.1,Finset.mem_univ _,Prod.ext rfl hp.symm⟩

noncomputable def touchedVertices (U : Sample (V×V)) : Finset V :=
  by classical exact (U.image fun p => p.1.1) ∪ (U.image fun p => p.1.2)

lemma touched_card (U : Sample (V×V)) : (touchedVertices U).card ≤ 2*U.card := by
  classical
  unfold touchedVertices
  exact (Finset.card_union_le _ _).trans (by
    have h1 := Finset.card_image_le (s := U) (f := fun p => p.1.1)
    have h2 := Finset.card_image_le (s := U) (f := fun p => p.1.2)
    omega)

lemma star_avoids_untouched [Fintype V] {U : Sample (V×V)} {v : V}
    (hU : U ⊆ negativeSample V) (hv : v ∉ touchedVertices U) :
    Fits (graphStar v) U := by
  classical
  intro x y hp
  have hy := negativeSample_mem.mp (hU hp)
  have hx1 : x.1 ≠ v := by
    intro he
    apply hv
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,y),hp,he⟩)
  have hx2 : x.2 ≠ v := by
    intro he
    apply hv
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y),hp,he⟩)
  change y = false at hy
  rw [hy]
  simp [graphStar,hx1,hx2]

lemma fresh_vertex [Fintype V] (U : Sample (V×V)) (v : V)
    (hcard : 2*U.card+1 < Fintype.card V) :
    ∃ w : V, w ∉ touchedVertices U ∧ w ≠ v := by
  classical
  let A := insert v (touchedVertices U)
  have hA : A.card < Fintype.card V := by
    have hh := Finset.card_insert_le v (touchedVertices U)
    have hh' := touched_card U
    dsimp [A]
    omega
  by_contra hn
  push Not at hn
  have hsub : (Finset.univ : Finset V) ⊆ A := by
    intro w _
    by_cases he : w=v
    · exact Finset.mem_insert.mpr (Or.inl he)
    · have hw : w ∈ touchedVertices U := by by_contra hnot; exact he (hn w hnot)
      exact Finset.mem_insert.mpr (Or.inr hw)
  have hh := Finset.card_le_card hsub
  rw [Finset.card_univ] at hh
  omega

theorem certified_star_obstruction (r : ℕ) :
    let V := Fin (4*r+2)
    let S := negativeSample V
    ∀ K0 : Sample (V×V), K0 ⊆ S → K0.card ≤ r →
      ¬ UniformErrorBlocks (StarClass V) S K0 r := by
  classical
  dsimp only
  intro K0 hK0 hK0c hblocks
  obtain ⟨g,hg,hgFit,T,hTc,hcert⟩ := hblocks K0 Finset.Subset.rfl hK0
  let U := K0 ∪ T
  have hUS : U ⊆ negativeSample (Fin (4*r+2)) := Finset.union_subset hK0 hcert.1
  have hUc : U.card ≤ 2*r := (Finset.card_union_le _ _).trans (by omega)
  have hcard : 2*U.card+1 < Fintype.card (Fin (4*r+2)) := by
    rw [Fintype.card_fin]
    omega
  rcases hg with he | ⟨v,he⟩
  · obtain ⟨w,hw,_⟩ := fresh_vertex U (0 : Fin (4*r+2)) hcard
    have hfit := star_avoids_untouched hUS hw
    have hfit0 : Fits (graphStar w) K0 := fun x y hp => hfit x y (Finset.mem_union_left _ hp)
    have hfitT : Fits (graphStar w) T := fun x y hp => hfit x y (Finset.mem_union_right _ hp)
    have hgT : Fits g T := by intro x y hp; rw [he]; exact (negativeSample_mem.mp (hcert.1 hp)).symm
    have ht1 : correctPoints (graphStar w) T = T :=
      Finset.filter_eq_self.mpr fun p hp => hfitT p.1 p.2 hp
    have ht2 : correctPoints g T = T :=
      Finset.filter_eq_self.mpr fun p hp => hgT p.1 p.2 hp
    have hd := hcert.2.1 (graphStar w) (Or.inr ⟨w,rfl⟩) hfit0 (ht1.trans ht2.symm)
    let p : ((Fin (4*r+2))×(Fin (4*r+2)))×Bool := ((w,w),false)
    have hp : p ∈ negativeSample (Fin (4*r+2)) := negativeSample_mem.mpr rfl
    have hpd : p ∈ deviations (graphStar w) (negativeSample (Fin (4*r+2))) :=
      Finset.mem_filter.mpr ⟨hp,by simp [p,graphStar]⟩
    rw [hd] at hpd
    have hbad := (Finset.mem_filter.mp hpd).2
    simp [he,p] at hbad
  · obtain ⟨w,hw,hne⟩ := fresh_vertex U v hcard
    have hfit := star_avoids_untouched hUS hw
    have hf0 : Fits (graphStar w) K0 := fun x y hp => hfit x y (Finset.mem_union_left _ hp)
    have hfT : Fits (graphStar w) T := fun x y hp => hfit x y (Finset.mem_union_right _ hp)
    have hdis := hcert.2.2 (graphStar w) (Or.inr ⟨w,rfl⟩) hf0 hfT
    let p : ((Fin (4*r+2))×(Fin (4*r+2)))×Bool := ((v,w),false)
    have hp : p ∈ negativeSample (Fin (4*r+2)) := negativeSample_mem.mpr rfl
    have hgD : p ∈ deviations g (negativeSample (Fin (4*r+2))) :=
      Finset.mem_filter.mpr ⟨hp,by simp [p,he,graphStar]⟩
    have hfD : p ∈ deviations (graphStar w) (negativeSample (Fin (4*r+2))) :=
      Finset.mem_filter.mpr ⟨hp,by simp [p,graphStar]⟩
    exact Finset.disjoint_left.mp hdis hgD hfD

theorem not_finite_uniform_certified_blocks : ¬ FiniteUniformCertifiedBlocks.{0} := by
  classical
  rintro ⟨A,hA⟩
  let r := A*2
  let V := Fin (4*r+2)
  let X := V×V
  let S := negativeSample V
  have hS : Realizable (StarClass V) S :=
    ⟨fun _ => false,Or.inl rfl,fun x y hp => (negativeSample_mem.mp hp).symm⟩
  obtain ⟨K0,hK0,hK0c,hcert⟩ :=
    hA X (inferInstance : Finite X) (StarClass V) 2 (by decide) starClass_vc_two S hS
  exact certified_star_obstruction r K0 hK0 hK0c hcert

end SampleCompression.SeedResearch

-- SampleCompressionDualFrequency
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

noncomputable def deviatingTraces (C : Finset (X → Bool)) (base : X → Bool) (x : X) :
    Finset (X → Bool) := by classical exact C.filter (fun g => g x ≠ base x)

theorem weak_trace_of_dual_frequency {H : Set (X → Bool)}
    {pool : Sample X → Finset (X → Bool)} {S : Sample X} {q : ℕ}
    (hpool : IsTraceSystem H pool) (hS : Realizable H S) (hq : 0 < q)
    (base : X → Bool)
    (hfreq : ∀ p ∈ S, (deviatingTraces (pool S) base p.1).card ≤ q) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ 1+4*q ∧ WeakLaw (pool K) S := by
  classical
  by_cases hdev : ∃ p ∈ S, p.2 ≠ base p.1
  · obtain ⟨p,hp,hpne⟩ := hdev
    let K0 : Sample X := {p}
    have hK0 : K0 ⊆ S := Finset.singleton_subset_iff.mpr hp
    have hbad (z : X × Bool) (_ : z ∈ S) : (badTraces (pool S) K0 z).card ≤ q := by
      apply le_trans _ (hfreq p hp)
      apply Finset.card_le_card
      intro g hg
      obtain ⟨hgS,hgf,_⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_filter.mpr ⟨hgS,(hgf p.1 p.2 (Finset.mem_singleton_self p)) ▸ hpne⟩
    obtain ⟨K,hK,hKc,hlaw⟩ := weak_trace_of_sparse_error_traces hpool hS hK0 hq hbad
    exact ⟨K,hK,by simpa [K0] using hKc,hlaw⟩
  · have hbad (p : X × Bool) (hp : p ∈ S) : (badTraces (pool S) ∅ p).card ≤ q := by
      apply le_trans _ (hfreq p hp)
      apply Finset.card_le_card
      intro g hg
      obtain ⟨hgS,_,hgn⟩ := Finset.mem_filter.mp hg
      have he : p.2 = base p.1 := by
        by_contra hn
        exact hdev ⟨p,hp,hn⟩
      exact Finset.mem_filter.mpr ⟨hgS,he ▸ hgn⟩
    obtain ⟨K,hK,hKc,hlaw⟩ := weak_trace_of_sparse_error_traces hpool hS (Finset.empty_subset _) hq hbad
    exact ⟨K,hK,hKc.trans (by simp),hlaw⟩

variable {V : Type u} [DecidableEq V]

lemma star_class_positive_frequency {C : Finset (V×V → Bool)}
    (hC : (↑C : Set (V×V → Bool)) ⊆ StarClass V) (x : V×V) :
    (deviatingTraces C (fun _ => false) x).card ≤ 2 := by
  classical
  have hsub : deviatingTraces C (fun _ => false) x ⊆
      ({graphStar x.1,graphStar x.2} : Finset (V×V → Bool)) := by
    intro g hg
    obtain ⟨hgC,hgne⟩ := Finset.mem_filter.mp hg
    rcases hC hgC with he | ⟨v,he⟩
    · exact (hgne (by rw [he])).elim
    · have ht : g x = true := by cases h : g x <;> simp_all
      rw [he,graphStar_true] at ht
      rcases ht with ht | ht
      · subst v
        simp [he]
      · subst v
        simp [he]
  exact (Finset.card_le_card hsub).trans (by
    calc
      ({graphStar x.1,graphStar x.2} : Finset (V×V → Bool)).card ≤
        ({graphStar x.2} : Finset (V×V → Bool)).card+1 := Finset.card_insert_le _ _
      _ = 2 := by simp)

theorem starClass_weak_trace {pool : Sample (V×V) → Finset (V×V → Bool)}
    (hpool : IsTraceSystem (StarClass V) pool) {S : Sample (V×V)}
    (hS : Realizable (StarClass V) S) :
    ∃ K : Sample (V×V), K ⊆ S ∧ K.card ≤ 9 ∧ WeakLaw (pool K) S := by
  classical
  exact weak_trace_of_dual_frequency hpool hS (show 0 < 2 by decide)
    (fun _ => false) (fun p _ => star_class_positive_frequency (hpool S).1 p.1)

end SampleCompression.SeedResearch

-- SampleCompressionPullbackTrace
namespace SampleCompression.SeedResearch
universe u v
variable {X : Type u} {Y : Type v}

def PullbackClass (G : Set (Y → Bool)) (pi : X → Y) : Set (X → Bool) :=
  {h | ∃ g ∈ G, h = g ∘ pi}

noncomputable def projectSample (pi : X → Y) (S : Sample X) : Sample Y :=
  by classical exact S.image (fun p => (pi p.1,p.2))

lemma project_trace_iff (pi : X → Y) (K : Sample X) {f g : Y → Bool} :
    correctPoints (f ∘ pi) K = correctPoints (g ∘ pi) K ↔
      correctPoints f (projectSample pi K) = correctPoints g (projectSample pi K) := by
  classical
  constructor
  · intro he
    apply trace_agree_of_point_agree
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact trace_eq_label (X := X) (f := f ∘ pi) (g := g ∘ pi) he hq
  · intro he
    apply trace_agree_of_point_agree
    intro p hp
    exact trace_eq_label (X := Y) (f := f) (g := g) he (Finset.mem_image.mpr ⟨p,hp,rfl⟩ :
      (pi p.1,p.2) ∈ projectSample pi K)

lemma project_realizable (pi : X → Y) {G : Set (Y → Bool)} {S : Sample X}
    (hS : Realizable (PullbackClass G pi) S) :
    Realizable G (projectSample pi S) := by
  classical
  obtain ⟨h,⟨g,hg,rfl⟩,hfit⟩ := hS
  refine ⟨g,hg,?_⟩
  intro y b hp
  obtain ⟨p,hpS,he⟩ := Finset.mem_image.mp hp
  have hf := hfit p.1 p.2 hpS
  exact (congrArg (fun q : Y×Bool => g q.1) he).symm.trans (hf.trans (congrArg Prod.snd he))

lemma lift_projected_key (pi : X → Y) (S : Sample X) (J : Sample Y)
    (hJ : J ⊆ projectSample pi S) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ J.card ∧ projectSample pi K = J := by
  classical
  have chooseP (p : ↥J) : ∃ q ∈ S, (pi q.1,q.2) = p.val := Finset.mem_image.mp (hJ p.property)
  choose f hf hfe using chooseP
  let K := J.attach.image f
  refine ⟨K,?_,Finset.card_image_le.trans_eq Finset.card_attach,?_⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact hf q
  · ext p
    constructor
    · intro hp
      obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hp
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
      exact he ▸ ((hfe a).symm ▸ a.property)
    · intro hp
      let a : ↥J := ⟨p,hp⟩
      exact Finset.mem_image.mpr ⟨f a,Finset.mem_image.mpr ⟨a,Finset.mem_attach _ _,rfl⟩,hfe a⟩

def RobustWeakTrace (H : Set (X → Bool)) (r : ℕ) : Prop :=
  ∀ pool : Sample X → Finset (X → Bool), IsTraceSystem H pool →
    ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧ WeakLaw (pool K) S

theorem robust_weak_trace_pullback {G : Set (Y → Bool)} {r : ℕ}
    (hG : RobustWeakTrace G r) (pi : X → Y) :
    RobustWeakTrace (PullbackClass G pi) r := by
  classical
  intro pool hpool S hS
  let T := projectSample pi S
  have hT : Realizable G T := project_realizable pi hS
  let key (J : Sample Y) : Sample X :=
    if hJ : J ⊆ T then Classical.choose (lift_projected_key pi S J hJ) else ∅
  have hkey (J : Sample Y) (hJ : J ⊆ T) :
      key J ⊆ S ∧ (key J).card ≤ J.card ∧ projectSample pi (key J) = J := by
    simpa only [key,dite_eq_left hJ] using Classical.choose_spec (lift_projected_key pi S J hJ)
  let inv (h : X → Bool) : Y → Bool :=
    if hh : h ∈ PullbackClass G pi then Classical.choose hh else fun _ => false
  have hinv {h : X → Bool} (hh : h ∈ PullbackClass G pi) :
      inv h ∈ G ∧ h = inv h ∘ pi := by
    simpa only [inv,dite_eq_left hh] using Classical.choose_spec hh
  let poolY (J : Sample Y) : Finset (Y → Bool) :=
    if J ⊆ T then (pool (key J)).image inv else tracePool G J
  have hpoolY : IsTraceSystem G poolY := by
    intro J
    by_cases hJ : J ⊆ T
    · have hePool : poolY J = (pool (key J)).image inv := by simp [poolY,hJ]
      rw [hePool]
      have hproj := (hkey J hJ).2.2
      refine ⟨?_,?_,?_⟩
      · intro g hg
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
        exact (hinv ((hpool (key J)).1 hf)).1
      · intro g hg
        have hg' : g ∘ pi ∈ PullbackClass G pi := ⟨g,hg,rfl⟩
        obtain ⟨f,hf,htrace⟩ := (hpool (key J)).2.1 (g ∘ pi) hg'
        have hfi := (hinv ((hpool (key J)).1 hf)).2
        have htrace' : correctPoints (inv f ∘ pi) (key J) = correctPoints (g ∘ pi) (key J) := by
          rw [← hfi]
          exact htrace
        refine ⟨inv f,Finset.mem_image.mpr ⟨f,hf,rfl⟩,?_⟩
        have hp := (project_trace_iff pi (key J)).mp htrace'
        rw [hproj] at hp
        exact hp
      · intro a ha b hb he
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hb
        have hf' := (hinv ((hpool (key J)).1 hf)).2
        have hg' := (hinv ((hpool (key J)).1 hg)).2
        have he' : correctPoints (inv f) (projectSample pi (key J)) =
            correctPoints (inv g) (projectSample pi (key J)) := by rw [hproj]; exact he
        have hh := (project_trace_iff pi (key J)).mpr he'
        rw [← hf',← hg'] at hh
        exact congrArg inv ((hpool (key J)).2.2 hf hg hh)
    · simpa [poolY,hJ] using tracePool_is_system G J
  obtain ⟨J,hJ,hJc,hlaw⟩ := hG poolY hpoolY T hT
  let K := key J
  have hK := hkey J hJ
  have hpoolEq : poolY J = (pool K).image inv := by simp [poolY,hJ,K]
  obtain ⟨w,hw,hwp⟩ := hlaw
  let wX (f : X → Bool) := w (inv f)
  have hInj : Set.InjOn inv (↑(pool K) : Set (X → Bool)) := by
    intro f hf g hg he
    exact ((hinv ((hpool K).1 hf)).2).trans (by rw [he]; exact (hinv ((hpool K).1 hg)).2.symm)
  have hsum : (∑ f ∈ pool K, wX f) = ∑ g ∈ poolY J, w g := by
    rw [hpoolEq,Finset.sum_image hInj]
  refine ⟨K,hK.1,hK.2.1.trans hJc,⟨wX,?_,?_⟩⟩
  · rw [hsum]
    exact hw
  · intro p hp
    let q : Y×Bool := (pi p.1,p.2)
    have hq : q ∈ T := Finset.mem_image.mpr ⟨p,hp,rfl⟩
    have he : ((pool K).filter (fun f => f p.1 = p.2)).image inv =
        (poolY J).filter (fun g => g q.1 = q.2) := by
      rw [hpoolEq]
      ext g
      constructor
      · intro hg
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨hfP,hfp⟩ := Finset.mem_filter.mp hf
        have hfi := (hinv ((hpool K).1 hfP)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨f,hfP,rfl⟩,(congrArg (fun h => h p.1) hfi).symm.trans hfp⟩
      · intro hg
        obtain ⟨hgP,hgq⟩ := Finset.mem_filter.mp hg
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hgP
        have hfi := (hinv ((hpool K).1 hf)).2
        exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,(congrArg (fun h => h p.1) hfi).trans hgq⟩,rfl⟩
    have hsum' : (∑ f ∈ (pool K).filter (fun f => f p.1 = p.2), wX f) =
        ∑ g ∈ (poolY J).filter (fun g => g q.1 = q.2),w g := by
      rw [← he,Finset.sum_image (hInj.mono (by intro g hg; exact (Finset.mem_filter.mp hg).1))]
    rw [hsum,hsum']
    exact hwp q hq

theorem replicated_smallSupport_weak_trace (d : ℕ) (pi : X → Y) :
    RobustWeakTrace (PullbackClass (SampleCompression.DimensionHalving.SmallSupport Y d) pi) (4*d) :=
  robust_weak_trace_pullback (fun _ hp _ hs => smallSupport_weak_trace d hp hs) pi

end SampleCompression.SeedResearch

-- SampleCompressionIrredundantTrace
namespace SampleCompression.SeedResearch
universe u v
variable {X : Type u} {Y : Type v}

theorem vc_of_surjective_pullback {G : Set (Y → Bool)} {d : ℕ}
    (pi : X → Y) (hpi : Function.Surjective pi)
    (h : VCAtMost (PullbackClass G pi) d) : VCAtMost G d := by
  classical
  let s (y : Y) : X := Classical.choose (hpi y)
  have hs (y : Y) : pi (s y) = y := Classical.choose_spec (hpi y)
  have hinj : Function.Injective s := fun a b he =>
    (hs a).symm.trans ((congrArg pi he).trans (hs b))
  let e : Y ↪ X := ⟨s,hinj⟩
  intro A hA
  have hsh : Shatters (PullbackClass G pi) (A.map e) := by
    intro b
    obtain ⟨g,hg,hfit⟩ := hA (b ∘ s)
    refine ⟨g ∘ pi,⟨g,hg,rfl⟩,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    change g (pi (s y)) = b (s y)
    rw [hs]
    exact hfit y hy
  simpa only [Finset.card_map] using h (A.map e) hsh

def IrredundantColumns (H : Set (X → Bool)) : Prop :=
  ∀ x y : X, (∀ g ∈ H, g x = g y) → x = y

def evalColumn (H : Set (X → Bool)) (x : X) : (↥H → Bool) :=
  fun g => g.val x

abbrev ColumnDomain (H : Set (X → Bool)) := ↥(Set.range (evalColumn H))

def columnMap (H : Set (X → Bool)) (x : X) : ColumnDomain H :=
  ⟨evalColumn H x,⟨x,rfl⟩⟩

def ColumnClass (H : Set (X → Bool)) : Set (ColumnDomain H → Bool) :=
  {g | g ∘ columnMap H ∈ H}

theorem columnMap_surj (H : Set (X → Bool)) : Function.Surjective (columnMap H) := by
  rintro ⟨y,⟨x,rfl⟩⟩
  exact ⟨x,rfl⟩

theorem column_pullback_eq (H : Set (X → Bool)) :
    PullbackClass (ColumnClass H) (columnMap H) = H := by
  ext h
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact hg
  · intro hh
    let g (y : ColumnDomain H) : Bool := y.val ⟨h,hh⟩
    have he : g ∘ columnMap H = h := rfl
    refine ⟨g,?_,he.symm⟩
    change g ∘ columnMap H ∈ H
    rw [he]
    exact hh

theorem column_irredundant (H : Set (X → Bool)) : IrredundantColumns (ColumnClass H) := by
  intro a b he
  apply Subtype.ext
  funext g
  let f (y : ColumnDomain H) : Bool := y.val g
  have hf : f ∈ ColumnClass H := by
    change (fun x => g.val x) ∈ H
    exact g.property
  exact he f hf

theorem column_vcAtMost {H : Set (X → Bool)} {d : ℕ} (h : VCAtMost H d) :
    VCAtMost (ColumnClass H) d :=
  vc_of_surjective_pullback (columnMap H) (columnMap_surj H)
    ((column_pullback_eq H).symm ▸ h)

def FiniteIrredundantRobustTrace : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d → IrredundantColumns H → RobustWeakTrace H (A*d)

def FiniteRobustTrace : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d → RobustWeakTrace H (A*d)

theorem robust_trace_iff_irredundant : FiniteRobustTrace.{u} ↔ FiniteIrredundantRobustTrace.{u} := by
  constructor
  · rintro ⟨A,hA⟩
    exact ⟨A,fun X hX H d hd0 hd _ => hA X hX H d hd0 hd⟩
  · rintro ⟨A,hA⟩
    refine ⟨A,?_⟩
    intro X hX H d hd0 hd
    have hFinite : Finite (ColumnDomain H) := Finite.of_surjective (columnMap H) (columnMap_surj H)
    have hh := hA (ColumnDomain H) hFinite (ColumnClass H) d hd0 (column_vcAtMost hd) (column_irredundant H)
    have hp := robust_weak_trace_pullback hh (columnMap H)
    simpa only [column_pullback_eq] using hp

theorem linear_of_irredundant_robust (h : FiniteIrredundantRobustTrace.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨A,hA⟩ := robust_trace_iff_irredundant.mpr h
  apply linear_of_finite_selectable_trace
  refine ⟨A,?_⟩
  intro X hX H d hd0 hd
  have hpool := tracePool_is_system H
  exact ⟨tracePool H,hpool,hA X hX H d hd0 hd (tracePool H) hpool⟩

end SampleCompression.SeedResearch

-- SampleCompressionSelectablePullback
namespace SampleCompression.SeedResearch
universe u v
variable {X : Type u} {Y : Type v}

def SelectableWeakTrace (H : Set (X → Bool)) (r : ℕ) : Prop :=
  ∃ pool : Sample X → Finset (X → Bool), IsTraceSystem H pool ∧
    ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧ WeakLaw (pool K) S

theorem selectable_weak_trace_pullback {G : Set (Y → Bool)} {r : ℕ}
    (hG : SelectableWeakTrace G r) (pi : X → Y) :
    SelectableWeakTrace (PullbackClass G pi) r := by
  classical
  obtain ⟨pool,hpool,hweak⟩ := hG
  let lift (g : Y → Bool) : X → Bool := g ∘ pi
  let poolX (K : Sample X) := (pool (projectSample pi K)).image lift
  have hpoolX : IsTraceSystem (PullbackClass G pi) poolX := by
    intro K
    let J := projectSample pi K
    refine ⟨?_,?_,?_⟩
    · intro f hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      exact ⟨g,(hpool J).1 hg,rfl⟩
    · rintro f ⟨g,hg,rfl⟩
      obtain ⟨a,ha,he⟩ := (hpool J).2.1 g hg
      exact ⟨lift a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,(project_trace_iff pi K).mpr he⟩
    · intro a ha b hb he
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hb
      exact congrArg lift ((hpool J).2.2 hg hf ((project_trace_iff pi K).mp he))
  refine ⟨poolX,hpoolX,?_⟩
  intro S hS
  let T := projectSample pi S
  obtain ⟨J,hJ,hJc,hlaw⟩ := hweak T (project_realizable pi hS)
  obtain ⟨K,hK,hKc,hproj⟩ := lift_projected_key pi S J hJ
  let C := pool J
  have hPX : poolX K = C.image lift := by simp [poolX,hproj,C]
  have hinj : Set.InjOn lift (↑C : Set (Y→Bool)) := by
    intro a ha b hb he
    apply (hpool J).2.2 ha hb
    have hh : correctPoints (a ∘ pi) K = correctPoints (b ∘ pi) K := by rw [show a ∘ pi = b ∘ pi from he]
    have hj := (project_trace_iff pi K).mp hh
    rwa [hproj] at hj
  obtain ⟨w,hw,hwp⟩ := hlaw
  let inv (f : X → Bool) : Y → Bool :=
    if h : ∃ g ∈ C, lift g = f then Classical.choose h else fun _ => false
  have hinv (g : Y→Bool) (hg : g ∈ C) : inv (lift g) = g := by
    have he : ∃ a ∈ C, lift a = lift g := ⟨g,hg,rfl⟩
    have hs := Classical.choose_spec he
    have hh := hinj hs.1 hg hs.2
    simpa only [inv,dite_eq_left he] using hh
  let wX (f : X → Bool) := w (inv f)
  have hsum : (∑ f ∈ poolX K, wX f) = ∑ g ∈ C, w g := by
    rw [hPX,Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro g hg
    change w (inv (lift g)) = w g
    rw [hinv g hg]
  refine ⟨K,hK,hKc.trans hJc,⟨wX,by rw [hsum]; exact hw,?_⟩⟩
  intro p hp
  let q : Y×Bool := (pi p.1,p.2)
  have hq : q ∈ T := Finset.mem_image.mpr ⟨p,hp,rfl⟩
  have he : (poolX K).filter (fun f => f p.1 = p.2) =
      (C.filter (fun g => g q.1 = q.2)).image lift := by
    rw [hPX]
    ext f
    constructor
    · intro hf
      obtain ⟨hfP,hfp⟩ := Finset.mem_filter.mp hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hfP
      exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,hfp⟩,rfl⟩
    · intro hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨hgC,hgq⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g,hgC,rfl⟩,hgq⟩
  have hsum' : (∑ f ∈ (poolX K).filter (fun f => f p.1 = p.2), wX f) =
      ∑ g ∈ C.filter (fun g => g q.1 = q.2), w g := by
    rw [he,Finset.sum_image (hinj.mono (by intro g hg; exact (Finset.mem_filter.mp hg).1))]
    apply Finset.sum_congr rfl
    intro g hg
    change w (inv (lift g)) = w g
    rw [hinv g (Finset.mem_filter.mp hg).1]
  rw [hsum,hsum']
  exact hwp q hq

def FiniteIrredundantSelectableTrace : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d → IrredundantColumns H → SelectableWeakTrace H (A*d)

theorem selectable_trace_iff_irredundant :
    FiniteSelectableWeakTrace.{u} ↔ FiniteIrredundantSelectableTrace.{u} := by
  constructor
  · rintro ⟨A,hA⟩
    exact ⟨A,fun X hX H d hd0 hd _ => hA X hX H d hd0 hd⟩
  · rintro ⟨A,hA⟩
    refine ⟨A,?_⟩
    intro X hX H d hd0 hd
    have hFinite : Finite (ColumnDomain H) := Finite.of_surjective (columnMap H) (columnMap_surj H)
    have hh := hA (ColumnDomain H) hFinite (ColumnClass H) d hd0 (column_vcAtMost hd) (column_irredundant H)
    have hp := selectable_weak_trace_pullback hh (columnMap H)
    simpa only [column_pullback_eq,SelectableWeakTrace] using hp

theorem linear_of_irredundant_selectable (h : FiniteIrredundantSelectableTrace.{u}) :
    LinearSampleCompression.{u} :=
  linear_of_finite_selectable_trace (selectable_trace_iff_irredundant.mpr h)

end SampleCompression.SeedResearch

-- SampleCompressionCommonSubseed
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial SampleCompression.SideInformation
universe u
variable {X : Type u}

noncomputable def subseedPool (A : Sample X → Finset (X → Bool))
    (K : Sample X) : Finset (X → Bool) :=
  by classical exact K.powerset.biUnion A

theorem mem_subseedPool_iff {A : Sample X → Finset (X → Bool)} {K : Sample X}
    {g : X → Bool} : g ∈ subseedPool A K ↔ ∃ T ⊆ K, g ∈ A T := by
  classical
  unfold subseedPool
  simp only [Finset.mem_biUnion,Finset.mem_powerset]

theorem subseedPool_card (A : Sample X → Finset (X → Bool)) (K : Sample X)
    (t : ℕ) (hA : ∀ T ⊆ K, (A T).card ≤ 2^t) :
    (subseedPool A K).card ≤ 2^(K.card+t) := by
  classical
  unfold subseedPool
  calc
    _ ≤ ∑ T ∈ K.powerset, (A T).card := Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ K.powerset, 2^t :=
      Finset.sum_le_sum fun T hT => hA T (Finset.mem_powerset.mp hT)
    _ = 2^(K.card+t) := by simp [Finset.card_powerset, Nat.pow_add]

theorem subseedPool_mono (A : Sample X → Finset (X → Bool)) {K L : Sample X}
    (hKL : K ⊆ L) : subseedPool A K ⊆ subseedPool A L := by
  classical
  intro g hg
  obtain ⟨T,hT,hgT⟩ := Finset.mem_biUnion.mp hg
  exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_powerset.mpr
    ((Finset.mem_powerset.mp hT).trans hKL), hgT⟩

def IsTraceList (H : Set (X → Bool)) (lists : Sample X → Sample X → Finset (X → Bool))
    (t : ℕ) : Prop :=
  ∀ K, (∀ T ⊆ K, (lists K T).card ≤ 2^t ∧
    ∀ g ∈ lists K T, g ∈ H ∧ correctPoints g K = T) ∧
    ∀ g ∈ H, (lists K (correctPoints g K)).Nonempty

theorem compressible_of_trace_lists {H : Set (X → Bool)} {r t : ℕ}
    (lists : Sample X → Sample X → Finset (X → Bool))
    (hlist : IsTraceList H lists t)
    (hcover : ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧
      WeakLaw (subseedPool (lists K) K) S) :
    Compressible H (15*(r+8*(r+t))+3) := by
  apply compressible_of_weak_pool
  refine ⟨fun K => subseedPool (lists K) K, ?_⟩
  intro S hs
  obtain ⟨K,hKS,hKr,hlaw⟩ := hcover S hs
  refine ⟨K,hKS,hKr,?_,weakOn_of_law hlaw⟩
  exact (subseedPool_card (lists K) K t (fun T hT => ((hlist K).1 T hT).1)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hKr t))

theorem compressible_of_subseed_lists {H : Set (X → Bool)} {r t : ℕ}
    (A : Sample X → Finset (X → Bool))
    (hA : ∀ T : Sample X, T.card ≤ r → (A T).card ≤ 2^t)
    (hcover : ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧
      WeakLaw (subseedPool A K) S) :
    Compressible H (15*(r+8*(r+t))+3) := by
  apply compressible_of_weak_pool
  refine ⟨subseedPool A, ?_⟩
  intro S hs
  obtain ⟨K,hKS,hKr,hlaw⟩ := hcover S hs
  refine ⟨K,hKS,hKr,?_,weakOn_of_law hlaw⟩
  exact (subseedPool_card A K t (fun T hTK => hA T
    ((Finset.card_le_card hTK).trans hKr))).trans
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hKr t))

def FiniteCommonSubseed : Prop :=
  ∃ a b : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d →
    ∃ A : Sample X → Finset (X → Bool),
      (∀ T : Sample X, T.card ≤ a*d → (A T).card ≤ 2^(b*d)) ∧
      ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ a*d ∧
        WeakLaw (subseedPool A K) S

theorem linear_of_finite_common_subseed (h : FiniteCommonSubseed.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨a,b,hab⟩ := h
  apply SampleCompression.Compactness.linear_iff_finite.mpr
  refine ⟨135*a+120*b+3,?_⟩
  intro X hX H d hd
  by_cases hz : d=0
  · subst d
    simpa using compress_zero hd
  have hp := Nat.pos_of_ne_zero hz
  obtain ⟨A,hA,hcov⟩ := hab X hX H d hp hd
  apply compressible_mono (compressible_of_subseed_lists A hA hcov)
  calc
    15*(a*d+8*(a*d+b*d))+3 ≤ 15*(a*d+8*(a*d+b*d))+3*d := by omega
    _ = (135*a+120*b+3)*d := by ring

theorem finite_common_subseed_of_linear (h : LinearSampleCompression.{u}) :
    FiniteCommonSubseed.{u} := by
  classical
  obtain ⟨a,ha⟩ := h
  refine ⟨a,0,?_⟩
  intro X hX H d hp hd
  obtain ⟨enc,dec,hok⟩ := ha X H d hd
  refine ⟨fun T => {dec T},by simp,?_⟩
  intro S hs
  obtain ⟨hsub,hcard,hfit⟩ := hok S hs
  refine ⟨enc S,hsub,hcard,weakLaw_of_fitting_row ?_ hfit⟩
  exact Finset.mem_biUnion.mpr ⟨enc S,Finset.mem_powerset.mpr Finset.Subset.rfl,
    Finset.mem_singleton_self _⟩

theorem finite_common_subseed_iff_linear :
    FiniteCommonSubseed.{u} ↔ LinearSampleCompression.{u} :=
  ⟨linear_of_finite_common_subseed,finite_common_subseed_of_linear⟩

end SampleCompression.SeedResearch

-- SampleCompressionOrientedLearner
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial SampleCompression.SideInformation
universe u
variable {X : Type u} [Fintype X]

def OrientedErrors (side : X → Bool) (e : X → X → Bool) : Prop :=
  (∀ x y, e x y = true → side x ≠ side y) ∧
  (∀ x y, e x y = true → e y x = false)

noncomputable def errMass (e : X → X → Bool) (w : X → ℕ) (x : X) : ℕ :=
  by classical exact ∑ y, if e x y then w y else 0

theorem oriented_weighted_weak {side : X → Bool} {e : X → X → Bool}
    (he : OrientedErrors side e) (w : X → ℕ) (hw : 0 < ∑ x, w x) :
    ∃ x, 0 < w x ∧ 4*errMass e w x ≤ ∑ y, w y := by
  classical
  let M := ∑ x, w x
  let a := ∑ x, if side x then w x else 0
  let b := ∑ x, if side x then 0 else w x
  let F := ∑ x, w x * errMass e w x
  have hM : a+b=M := by
    dsimp [a,b,M]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases side x <;> simp
  have hpair (x y : X) :
      w x*(if e x y then w y else 0)+w y*(if e y x then w x else 0) ≤
      (if side x then w x else 0)*(if side y then 0 else w y) +
      (if side y then w y else 0)*(if side x then 0 else w x) := by
    by_cases hxy : e x y = true
    · have hne := he.1 x y hxy
      have hyx := he.2 x y hxy
      cases hx : side x <;> cases hy : side y <;> simp_all [Nat.mul_comm]
    · have hx0 : e x y = false := by cases hh : e x y <;> simp_all
      by_cases hyx : e y x = true
      · have hne := he.1 y x hyx
        cases hx : side x <;> cases hy : side y <;> simp_all [Nat.mul_comm]
      · have hy0 : e y x = false := by cases hh : e y x <;> simp_all
        simp [hx0,hy0]
  have hswap :
      (∑ x, ∑ y, w y*(if e y x then w x else 0)) =
      ∑ x, ∑ y, w x*(if e x y then w y else 0) :=
    Finset.sum_comm
  have hFexp : F = ∑ x, ∑ y, w x*(if e x y then w y else 0) := by
    simp only [F,errMass,Finset.mul_sum]
  have hfirst :
      (∑ x, ∑ y, (if side x then w x else 0)*(if side y then 0 else w y)) = a*b := by
    dsimp [a,b]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hsecond :
      (∑ x, ∑ y, (if side y then w y else 0)*(if side x then 0 else w x)) = a*b := by
    rw [Finset.sum_comm]
    exact hfirst
  have hAB : 2*F ≤ 2*(a*b) := by
    calc
      2*F = F+F := by omega
      _ = (∑ x, ∑ y, w x*(if e x y then w y else 0)) +
          (∑ x, ∑ y, w y*(if e y x then w x else 0)) := by rw [hFexp,hswap]
      _ = ∑ x, ∑ y, (w x*(if e x y then w y else 0)+w y*(if e y x then w x else 0)) := by
        simp only [Finset.sum_add_distrib]
      _ ≤ ∑ x, ∑ y, ((if side x then w x else 0)*(if side y then 0 else w y) +
          (if side y then w y else 0)*(if side x then 0 else w x)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpair x y
      _ = _ := by simp only [Finset.sum_add_distrib,hfirst,hsecond,two_mul]
  have hF : F ≤ a*b := by omega
  have hbnd : 4*F ≤ M*M := by
    have hsq : 0 ≤ ( (a : ℤ) - (b : ℤ))^2 := sq_nonneg _
    have h : 4*a*b ≤ (a+b)*(a+b) := by
      exact_mod_cast (show 4*(a : ℤ)*(b : ℤ) ≤ ((a : ℤ)+b)*((a : ℤ)+b) by nlinarith)
    rw [hM] at h
    exact (Nat.mul_le_mul_left 4 hF).trans (by simpa [Nat.mul_assoc] using h)
  by_contra hn
  push Not at hn
  have hpoint (x : X) : (M+1)*w x ≤ 4*(w x*errMass e w x) := by
    by_cases h : 0 < w x
    · have hx : M+1 ≤ 4*errMass e w x := by
        dsimp [M]
        exact Nat.succ_le_of_lt (hn x h)
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right (w x) hx
    · have hz : w x=0 := by omega
      simp [hz]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset X)) (fun x _ => hpoint x)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  change (M+1)*M ≤ 4*F at hsum
  have hpos : 0 < M := hw
  rw [Nat.add_mul,Nat.one_mul] at hsum
  omega

omit [Fintype X] in

theorem no_weakLaw_of_two_errors {C : Finset (X → Bool)} {S : Sample X}
    {p q : X × Bool} (hp : p ∈ S) (hq : q ∈ S)
    (herr : ∀ g ∈ C, g p.1 ≠ p.2 ∨ g q.1 ≠ q.2) : ¬ WeakLaw C S := by
  classical
  rintro ⟨w,hw,h⟩
  have hsum :
      (∑ g ∈ C.filter (fun g => g p.1=p.2), w g) +
      (∑ g ∈ C.filter (fun g => g q.1=q.2), w g) ≤ ∑ g ∈ C, w g := by
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro g hg
    rcases herr g hg with he | he
    · by_cases hq' : g q.1=q.2 <;> simp [he,hq']
    · by_cases hp' : g p.1=p.2 <;> simp [he,hp']
  have h1 := h p hp
  have h2 := h q hq
  omega

omit [Fintype X] in
theorem no_weakOn_of_two_errors {C : Finset (X → Bool)} {S : Sample X}
    {p q : X × Bool} (hp : p ∈ S) (hq : q ∈ S)
    (herr : ∀ g ∈ C, g p.1 ≠ p.2 ∨ g q.1 ≠ q.2) : ¬ WeakOn C S := by
  classical
  intro hw
  by_cases hpeq : p=q
  · subst q
    obtain ⟨g,hg,hc⟩ := hw {p} (Finset.singleton_subset_iff.mpr hp)
    have he : g p.1 ≠ p.2 := (herr g hg).elim id id
    have hz : correctPoints g {p} = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hxp,hfit⟩ := Finset.mem_filter.mp hx
      have heq := Finset.mem_singleton.mp hxp
      subst x
      exact he hfit
    rw [hz] at hc
    simp at hc
  · obtain ⟨g,hg,hc⟩ := hw {p,q} (Finset.insert_subset_iff.mpr
      ⟨hp,Finset.singleton_subset_iff.mpr hq⟩)
    have he : (correctPoints g {p,q}).card ≤ 1 := by
      rcases herr g hg with h | h
      · have hsub : correctPoints g {p,q} ⊆ {q} := by
          intro x hx
          obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact (h he).elim
          · exact hx
        simpa using Finset.card_le_card hsub
      · have hsub : correctPoints g {p,q} ⊆ {p} := by
          intro x hx
          obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_singleton_self _
          · have hxq := Finset.mem_singleton.mp hx
            subst x
            exact (h he).elim
        simpa using Finset.card_le_card hsub
    have hn : ({p,q} : Sample X).card=2 := by simp [hpeq]
    rw [hn] at hc
    omega

def CommonError (side : X → Bool) (e : X → X → Bool) (k : ℕ) : Prop :=
  ∀ (T : Finset X), T.card ≤ k → ∀ b : Bool, (∀ x ∈ T, side x = b) →
    ∃ y, ∀ x ∈ T, e x y = true

noncomputable def orientedPool (e : X → X → Bool) (T : Finset X) :
    Finset (X → Bool) := by
  classical
  exact insert (fun _ : X => false) (T.image (fun x y => !(e x y)))

noncomputable def allTrueSample (X : Type u) [Fintype X] : Sample X :=
  by classical exact Finset.univ.image (fun x : X => (x,true))

theorem no_small_oriented_pool_weakOn {side : X → Bool} {e : X → X → Bool} {k : ℕ}
    (hc : CommonError side e k) (T : Finset X) (hT : T.card ≤ k) :
    ¬ WeakOn (orientedPool e T) (allTrueSample X) := by
  classical
  let L := T.filter (fun x => side x = false)
  let R := T.filter (fun x => side x = true)
  obtain ⟨p,hp⟩ := hc L ((Finset.card_filter_le _ _).trans hT) false
    (fun x hx => (Finset.mem_filter.mp hx).2)
  obtain ⟨q,hq⟩ := hc R ((Finset.card_filter_le _ _).trans hT) true
    (fun x hx => (Finset.mem_filter.mp hx).2)
  apply no_weakOn_of_two_errors (p := (p,true)) (q := (q,true))
  · exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩
  intro g hg
  change g ∈ insert (fun _ : X => false) (T.image (fun x y => !(e x y))) at hg
  rcases Finset.mem_insert.mp hg with rfl | hg
  · exact Or.inl Bool.false_ne_true
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg
  cases hside : side x
  · exact Or.inl (by simp [hp x (Finset.mem_filter.mpr ⟨hx,hside⟩)])
  · exact Or.inr (by simp [hq x (Finset.mem_filter.mpr ⟨hx,hside⟩)])

theorem no_small_oriented_pool {side : X → Bool} {e : X → X → Bool} {k : ℕ}
    (hc : CommonError side e k) (T : Finset X) (hT : T.card ≤ k) :
    ¬ WeakLaw (orientedPool e T) (allTrueSample X) :=
  fun h => no_small_oriented_pool_weakOn hc T hT (weakOn_of_law h)

end SampleCompression.SeedResearch

-- SampleCompressionSubseedObstruction
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial SampleCompression.SideInformation
universe u

abbrev OmitCoord (k : ℕ) := Fin (k*k+1)
abbrev OmitSet (k : ℕ) := {A : Finset (OmitCoord k) // A.card ≤ k}
abbrev OmitVertex (k : ℕ) := Sum (OmitSet k) (OmitCoord k)

def omitSide {k : ℕ} : OmitVertex k → Bool
  | .inl _ => false
  | .inr _ => true

def omitEdge {k : ℕ} : OmitVertex k → OmitVertex k → Bool
  | .inl A, .inr y => decide (y ∉ A.val)
  | .inr y, .inl A => decide (y ∈ A.val)
  | _, _ => false

theorem omit_oriented (k : ℕ) : OrientedErrors (@omitSide k) (@omitEdge k) := by
  constructor
  · intro x y h
    cases x <;> cases y <;> simp_all [omitSide,omitEdge]
  · intro x y h
    cases x <;> cases y <;> simp_all [omitEdge]

def omittedPart {k : ℕ} : OmitVertex k → Finset (OmitCoord k)
  | .inl A => A.val
  | .inr _ => ∅

def omitRightPart {k : ℕ} : OmitVertex k → Finset (OmitCoord k)
  | .inl _ => ∅
  | .inr y => {y}

theorem omit_common_error (k : ℕ) : CommonError (@omitSide k) (@omitEdge k) k := by
  classical
  intro T hT b hb
  cases b
  · let U := T.biUnion omittedPart
    have hU : U.card ≤ k*k := by
      calc
        _ ≤ ∑ x ∈ T, (omittedPart x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ T, k := by
          apply Finset.sum_le_sum
          intro x _
          cases x with
          | inl A => exact A.property
          | inr y => simp [omittedPart]
        _ = T.card*k := by simp
        _ ≤ k*k := Nat.mul_le_mul_right _ hT
    have hex : ∃ y : OmitCoord k, y ∉ U := by
      by_contra hn
      push Not at hn
      have hcard := Finset.card_le_card (show Finset.univ ⊆ U from fun x _ => hn x)
      rw [Finset.card_univ,Fintype.card_fin] at hcard
      omega
    obtain ⟨y,hy⟩ := hex
    refine ⟨Sum.inr y,?_⟩
    intro x hx
    cases x with
    | inl A =>
      have hn : y ∉ A.val := fun ha =>
        hy (Finset.mem_biUnion.mpr ⟨Sum.inl A,hx,ha⟩)
      simp [omitEdge,hn]
    | inr z =>
      have h := hb _ hx
      simp [omitSide] at h
  · let U := T.biUnion omitRightPart
    have hU : U.card ≤ k := by
      calc
        _ ≤ ∑ x ∈ T, (omitRightPart x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ T, 1 := by
          apply Finset.sum_le_sum
          intro x _
          cases x <;> simp [omitRightPart]
        _ = T.card := by simp
        _ ≤ k := hT
    let A : OmitSet k := ⟨U,hU⟩
    refine ⟨Sum.inl A,?_⟩
    intro x hx
    cases x with
    | inl Z =>
      have h := hb _ hx
      simp [omitSide] at h
    | inr y =>
      have hy : y ∈ A.val := Finset.mem_biUnion.mpr ⟨Sum.inr y,hx,Finset.mem_singleton_self _⟩
      simp [omitEdge,hy]

def ConstantClass (X : Type u) : Set (X → Bool) :=
  {g | ∃ b : Bool, ∀ x, g x = b}

theorem constantClass_vc_one (X : Type u) : VCAtMost (ConstantClass X) 1 := by
  classical
  intro A hA
  by_contra hn
  have hcard : 1 < A.card := by omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨g,⟨b,hb⟩,hg⟩ := hA (fun z => decide (z=x))
  have h1 : g x=true := by simpa using hg x hx
  have h2 : g y=false := by simpa [Ne.symm hxy] using hg y hy
  have hh := (hb x).trans (hb y).symm
  rw [h1,h2] at hh
  contradiction

theorem constantClass_shatters_singleton {X : Type u} (x : X) :
    Shatters (ConstantClass X) {x} := by
  intro b
  refine ⟨fun _ => b x,⟨b x,fun _ => rfl⟩,?_⟩
  intro y hy
  rw [Finset.mem_singleton.mp hy]

theorem constantClass_full_realizable (X : Type u) [Fintype X] :
    Realizable (ConstantClass X) (allTrueSample X) := by
  classical
  refine ⟨fun _ => true,⟨true,fun _ => rfl⟩,?_⟩
  intro x b hb
  obtain ⟨y,_,he⟩ := Finset.mem_image.mp hb
  exact (Prod.mk.inj he).2

noncomputable def onePointLearner {X : Type u} (e : X → X → Bool)
    (T : Sample X) : Finset (X → Bool) := by
  classical
  exact if T.card=1 then T.image (fun p y => if e p.1 y then !p.2 else p.2)
    else {fun _ => false}

theorem onePointLearner_card {X : Type u} (e : X → X → Bool) (T : Sample X) :
    (onePointLearner e T).card=1 := by
  classical
  unfold onePointLearner
  split
  · rename_i h
    obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp h
    simp
  · simp

theorem onePointLearner_singleton {X : Type u} (e : X → X → Bool) (p : X × Bool) :
    onePointLearner e {p} = {fun y => if e p.1 y then !p.2 else p.2} := by
  classical
  simp [onePointLearner]

noncomputable def sampleCoords {X : Type u} (K : Sample X) : Finset X :=
  by classical exact K.image Prod.fst

theorem onePointLearner_pool_subset {X : Type u} [Fintype X] (e : X → X → Bool)
    {K : Sample X} (hK : K ⊆ allTrueSample X) :
    subseedPool (onePointLearner e) K ⊆ orientedPool e (sampleCoords K) := by
  classical
  intro g hg
  obtain ⟨T,hT,hgT⟩ := mem_subseedPool_iff.mp hg
  unfold orientedPool
  unfold onePointLearner at hgT
  split at hgT
  · obtain ⟨p,hp,rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq (X → Bool)) _ _ _).mp hgT
    have hpK : p ∈ K := hT hp
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp (hK hpK)
    subst p
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨x,?_,?_⟩
    · unfold sampleCoords
      exact (@Finset.mem_image _ _ (Classical.decEq X) _ _ _).mpr ⟨(x,true),hpK,rfl⟩
    · funext y
      cases e x y <;> rfl
  · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hgT))

theorem onePointLearner_weighted {X : Type u} [Fintype X] {side : X → Bool}
    {e : X → X → Bool} (he : OrientedErrors side e) (S : Sample X)
    (b : Bool) (w : X → ℕ) (hw : 0 < ∑ x, w x)
    (hs : ∀ x, 0 < w x → (x,b) ∈ S) :
    ∃ T : Sample X, T ⊆ S ∧ T.card = 1 ∧ ∃ g ∈ onePointLearner e T,
      4*(∑ x, if g x=b then 0 else w x) ≤ ∑ x, w x := by
  classical
  obtain ⟨x,hx,herr⟩ := oriented_weighted_weak he w hw
  refine ⟨{(x,b)},Finset.singleton_subset_iff.mpr (hs x hx),by simp,
    fun y => if e x y then !b else b, ?_,?_⟩
  · rw [onePointLearner_singleton]
    exact Finset.mem_singleton_self _
  · have h : (∑ y, if (if e x y then !b else b)=b then 0 else w y) = errMass e w x := by
      unfold errMass
      apply Finset.sum_congr rfl
      intro y _
      cases b <;> cases e x y <;> simp
    rw [h]
    exact herr

theorem arbitrarily_bad_common_subseed (k : ℕ) :
    let X := OmitVertex k
    let e := @omitEdge k
    VCAtMost (ConstantClass X) 1 ∧
    Shatters (ConstantClass X) {Sum.inr (0 : OmitCoord k)} ∧
    Realizable (ConstantClass X) (allTrueSample X) ∧
    (∀ T : Sample X, (onePointLearner e T).card=1) ∧
    (∀ (S : Sample X) (b : Bool) (w : X → ℕ), 0 < ∑ x, w x →
      (∀ x, 0 < w x → (x,b) ∈ S) →
      ∃ T : Sample X, T ⊆ S ∧ T.card = 1 ∧ ∃ g ∈ onePointLearner e T,
        4*(∑ x, if g x=b then 0 else w x) ≤ ∑ x, w x) ∧
    ∀ K : Sample X, K ⊆ allTrueSample X → K.card ≤ k →
      ¬ WeakOn (subseedPool (onePointLearner e) K) (allTrueSample X) := by
  classical
  dsimp only
  refine ⟨constantClass_vc_one _,constantClass_shatters_singleton _,constantClass_full_realizable _,
    onePointLearner_card _,onePointLearner_weighted (omit_oriented k),?_⟩
  intro K hK hKr hw
  have hsub := onePointLearner_pool_subset (@omitEdge k) hK
  have hcoord : (sampleCoords K).card ≤ k := by
    unfold sampleCoords
    exact (@Finset.card_image_le _ _ _ _ (Classical.decEq (OmitVertex k))).trans hKr
  apply no_small_oriented_pool_weakOn (omit_common_error k) (sampleCoords K) hcoord
  intro T hT
  obtain ⟨g,hg,hgc⟩ := hw T hT
  exact ⟨g,hsub hg,hgc⟩

end SampleCompression.SeedResearch

-- SampleCompressionReplicatedPrimalDualObstruction
namespace SampleCompression.SeedResearch
universe u v
variable {X : Type u} {Y : Type v}

theorem pullback_vcAtMost {G : Set (Y → Bool)} {d : ℕ} (hG : VCAtMost G d)
    (pi : X → Y) : VCAtMost (PullbackClass G pi) d := by
  classical
  intro A hA
  have hInj : Set.InjOn pi (↑A : Set X) := by
    intro x hx y hy he
    by_contra hn
    obtain ⟨f,⟨g,hg,rfl⟩,hf⟩ := hA (fun z => decide (z=x))
    have hfx : g (pi x) = true := by simpa using hf x hx
    have hfy : g (pi y) = false := by simpa [Ne.symm hn] using hf y hy
    rw [he,hfy] at hfx
    contradiction
  have hsh : Shatters G (A.image pi) := by
    intro b
    obtain ⟨f,⟨g,hg,rfl⟩,hf⟩ := hA (b ∘ pi)
    refine ⟨g,hg,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hf x hx
  have hc := hG _ hsh
  simpa only [Finset.card_image_of_injOn hInj] using hc

theorem replicated_primal_dual_obstruction (r : ℕ) :
    let V := Fin (2*r+3)
    let H := PullbackClass (SampleCompression.DimensionHalving.SmallSupport V 2)
      (Prod.fst : V×V → V)
    let S := negativeSample V
    VCAtMost H 2 ∧ Realizable H S ∧ RobustWeakTrace H 8 ∧
      ∀ pool : Sample (V×V) → Finset (V×V → Bool), IsTraceSystem H pool →
      ∀ K0 : Sample (V×V), K0 ⊆ S → K0.card ≤ r →
        (∃ g ∈ H, Fits g K0 ∧ r < (deviations g S).card) ∧
        (∃ p ∈ S, r < (badTraces (pool S) K0 p).card) := by
  classical
  let V := Fin (2*r+3)
  let H := PullbackClass (SampleCompression.DimensionHalving.SmallSupport V 2)
    (Prod.fst : V×V → V)
  let S := negativeSample V
  have hvc : VCAtMost H 2 :=
    pullback_vcAtMost (SampleCompression.DimensionHalving.smallSupport_vc 2) Prod.fst
  have hzero : (fun _ : V => false) ∈ SampleCompression.DimensionHalving.SmallSupport V 2 := by
    intro A hA
    have he : A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact Bool.false_ne_true (hA x hx)
    simp [he]
  have hS : Realizable H S :=
    ⟨fun _ => false,⟨fun _ => false,hzero,rfl⟩,fun x y hp => (negativeSample_mem.mp hp).symm⟩
  refine ⟨hvc,hS,replicated_smallSupport_weak_trace 2 Prod.fst,?_⟩
  intro pool hpool K0 hK0 hK0c
  let B := K0.image (fun p => p.1.1)
  let U : Finset V := Finset.univ \ B
  have hBc : B.card ≤ r := Finset.card_image_le.trans hK0c
  have hUc : r+3 ≤ U.card := by
    dsimp [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  let g (A : Finset V) (z : V×V) : Bool := decide (z.1 ∈ A)
  have hgH (A : Finset V) (hA : A.card ≤ 2) : g A ∈ H := by
    refine ⟨fun z => decide (z∈A),?_,rfl⟩
    intro W hW
    have hWA : W ⊆ A := by intro z hz; simpa using hW z hz
    exact (Finset.card_le_card hWA).trans hA
  have hg0 (A : Finset V) (hA : A ⊆ U) : Fits (g A) K0 := by
    intro z b hz
    have hb : b = false := negativeSample_mem.mp (hK0 hz)
    have hn : z.1 ∉ A := by
      intro ha
      have hu := hA ha
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨(z,b),hz,rfl⟩)
    simp [g,hn,hb]
  constructor
  · refine ⟨g {x},hgH {x} (by simp),hg0 {x} (Finset.singleton_subset_iff.mpr hx),?_⟩
    let e : V ↪ ((V×V)×Bool) :=
      ⟨fun z => ((x,z),false),fun a b h => congrArg (fun p : (V×V)×Bool => p.1.2) h⟩
    have hsub : Finset.univ.map e ⊆ deviations (g {x}) S := by
      intro p hp
      obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hp
      change ((x,z),false) ∈ deviations (g {x}) S
      exact Finset.mem_filter.mpr ⟨negativeSample_mem.mpr rfl,by simp [g]⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin] at hcard
    change 2*r+3 ≤ _ at hcard
    change r < (deviations (g {x}) S).card
    omega
  · let p : (V×V)×Bool := ((x,x),false)
    have hp : p ∈ S := negativeSample_mem.mpr rfl
    refine ⟨p,hp,?_⟩
    have hpoolAll {f : V×V → Bool} (hf : f ∈ H) : f ∈ pool S := by
      obtain ⟨a,ha,he⟩ := (hpool S).2.1 f hf
      have haf : a=f := by
        funext z
        have hz : (z,false) ∈ S := negativeSample_mem.mpr rfl
        exact trace_eq_label he hz
      exact haf ▸ ha
    let A := U.erase x
    have hAcard : r < A.card := by
      dsimp [A]
      rw [Finset.card_erase_of_mem hx]
      omega
    have hbadmap : ∀ y ∈ A, g {x,y} ∈ badTraces (pool S) K0 p := by
      intro y hy
      have hyU := (Finset.mem_erase.mp hy).2
      have hpair : ({x,y} : Finset V) ⊆ U := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hx
        · rwa [Finset.mem_singleton.mp hz]
      have h2 : ({x,y} : Finset V).card ≤ 2 := by
        calc
          _ ≤ ({y} : Finset V).card+1 := Finset.card_insert_le _ _
          _ = 2 := by simp
      exact Finset.mem_filter.mpr ⟨hpoolAll (hgH _ h2),hg0 _ hpair,by simp [p,g]⟩
    have hInj : Set.InjOn (fun y => g {x,y}) (↑A : Set V) := by
      intro y hy z hz he
      have hyx := (Finset.mem_erase.mp hy).1
      have h1 : g {x,y} (y,x) = true := by simp [g]
      change g {x,y} = g {x,z} at he
      have h2 : g {x,z} (y,x) = true := by rw [← he]; exact h1
      have hyz : y=x ∨ y=z := by simpa [g] using h2
      exact hyz.resolve_left hyx
    have hle : A.card ≤ (badTraces (pool S) K0 p).card :=
      Finset.card_le_card_of_injOn (fun y => g {x,y}) hbadmap hInj
    change r < (badTraces (pool S) K0 p).card
    omega

end SampleCompression.SeedResearch

-- SampleCompressionProperSubseed
namespace SampleCompression.SeedResearch
open SampleCompression.VCOne
universe u
variable {X : Type u}

def DisjointErrors (S : Sample X) (g f : X → Bool) : Prop :=
  ∀ p ∈ S, g p.1 ≠ p.2 → f p.1 = p.2

lemma disjointErrors_symm {S : Sample X} {g f : X → Bool}
    (h : DisjointErrors S g f) : DisjointErrors S f g := by
  intro p hp hf
  by_contra hg
  exact hf (h p hp hg)

def ErrorBlockers (H : Set (X → Bool)) (S : Sample X) : Prop :=
  ∀ g ∈ H, ¬ Fits g S → ∃ p ∈ S, g p.1 ≠ p.2 ∧
    ∀ f ∈ H, f p.1=p.2 → DisjointErrors S g f

theorem vcOne_errorBlockers [Fintype X] {H : Set (X → Bool)} {S : Sample X}
    (hd : VCAtMost H 1) (hs : Realizable H S) : ErrorBlockers H S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hs
  intro g hg hnot
  let D (p : X × Bool) : Finset (X → Bool) :=
    Finset.univ.filter (fun f => f ∈ H ∧ f p.1 ≠ p.2)
  let E := S.filter (fun p => g p.1 ≠ p.2)
  have hE : E.Nonempty := by
    simp only [Fits,not_forall] at hnot
    obtain ⟨x,b,hp,he⟩ := hnot
    exact ⟨(x,b),Finset.mem_filter.mpr ⟨hp,he⟩⟩
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image E (fun q => (D q).card) hE
  obtain ⟨hpS,hpg⟩ := Finset.mem_filter.mp hp
  refine ⟨p,hpS,hpg,?_⟩
  intro f hf hfp q hqS hqg
  have hpb := htfit p.1 p.2 hpS
  have hqb := htfit q.1 q.2 hqS
  have hgp' : g p.1 ≠ target p.1 := hpb.symm ▸ hpg
  have hgq' : g q.1 ≠ target q.1 := hqb.symm ▸ hqg
  have hsub : D q ⊆ D p := by
    rcases comparable hd ht hg hgp' hgq' with hc | hc
    · have hrev : D p ⊆ D q := by
        intro z hz
        obtain ⟨_,hzH,hzp⟩ := Finset.mem_filter.mp hz
        have hh := hc ⟨hzH,hpb.symm ▸ hzp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzH,hqb ▸ hh.2⟩
      exact (Finset.eq_of_subset_of_card_le hrev
        (hmax q (Finset.mem_filter.mpr ⟨hqS,hqg⟩))).ge
    · intro z hz
      obtain ⟨_,hzH,hzq⟩ := Finset.mem_filter.mp hz
      have hh := hc ⟨hzH,hqb.symm ▸ hzq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzH,hpb ▸ hh.2⟩
  by_contra hbad
  exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hf,hbad⟩))).2.2 hfp

theorem proper_subseed_of_blockers {H : Set (X → Bool)} {S : Sample X}
    (A : Sample X → X → Bool)
    (hA : ∀ K ⊆ S, A K ∈ H ∧ Fits (A K) K)
    (hb : ErrorBlockers H S) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ 3 ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S := by
  classical
  let L (T : Sample X) : Finset (X → Bool) := {A T}
  have memA (K : Sample X) : A K ∈ subseedPool L K :=
    Finset.mem_biUnion.mpr ⟨K,Finset.mem_powerset.mpr Finset.Subset.rfl,
      Finset.mem_singleton_self _⟩
  let Blocked (K : Sample X) (g : X → Bool) : Prop :=
    ∃ p ∈ K, g p.1 ≠ p.2 ∧ ∀ f ∈ H, f p.1=p.2 → DisjointErrors S g f
  have fresh {K : Sample X} {P : Finset (X → Bool)}
      (hKS : K ⊆ S) (hP : ∀ g ∈ P, Blocked K g) :
      A K ∉ P ∧ ∀ g ∈ P, DisjointErrors S g (A K) := by
    have h := hA K hKS
    constructor
    · intro hg
      obtain ⟨p,hp,hbad,_⟩ := hP _ hg
      exact hbad (h.2 p.1 p.2 hp)
    · intro g hg
      obtain ⟨p,hp,_,hblock⟩ := hP _ hg
      exact hblock _ h.1 (h.2 p.1 p.2 hp)
  have extend {P : Finset (X → Bool)} {K : Sample X}
      (hKS : K ⊆ S) (hP : ∀ g ∈ P, Blocked K g)
      (hd : ∀ g ∈ P, ∀ f ∈ P, g ≠ f → DisjointErrors S g f) :
      ∀ g ∈ insert (A K) P, ∀ f ∈ insert (A K) P, g ≠ f →
        DisjointErrors S g f := by
    intro g hg f hf hne
    rcases Finset.mem_insert.mp hg with rfl | hg
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · exact (hne rfl).elim
      · exact disjointErrors_symm ((fresh hKS hP).2 _ hf)
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · exact (fresh hKS hP).2 _ hg
      · exact hd _ hg _ hf hne
  have build : ∀ n : ℕ, ∃ K : Sample X, K ⊆ S ∧ K.card ≤ n ∧
      ((∃ g ∈ subseedPool L K, Fits g S) ∨
        ∃ P : Finset (X → Bool), P.card=n ∧ P ⊆ subseedPool L K ∧
          (∀ g ∈ P, Blocked K g) ∧
          ∀ g ∈ P, ∀ f ∈ P, g ≠ f → DisjointErrors S g f) := by
    intro n
    induction n with
    | zero =>
      refine ⟨∅,Finset.empty_subset _,by simp,Or.inr ⟨∅,by simp,Finset.empty_subset _,?_,?_⟩⟩
      · simp
      · simp
    | succ n ih =>
      obtain ⟨K,hKS,hKc,hh⟩ := ih
      rcases hh with hex | ⟨P,hPc,hPsub,hP,hdisj⟩
      · exact ⟨K,hKS,hKc.trans (Nat.le_succ _),Or.inl hex⟩
      · by_cases hfit : Fits (A K) S
        · exact ⟨K,hKS,hKc.trans (Nat.le_succ _),Or.inl ⟨A K,memA K,hfit⟩⟩
        obtain ⟨p,hp,hpg,hblock⟩ := hb _ (hA K hKS).1 hfit
        let J := insert p K
        have hKJ : K ⊆ J := Finset.subset_insert _ _
        have hJS : J ⊆ S := Finset.insert_subset_iff.mpr ⟨hp,hKS⟩
        have hJc : J.card ≤ n+1 := (Finset.card_insert_le _ _).trans (by omega)
        refine ⟨J,hJS,hJc,Or.inr ⟨insert (A K) P,?_,?_,?_,extend hKS hP hdisj⟩⟩
        · rw [Finset.card_insert_of_notMem (fresh hKS hP).1,hPc]
        · intro g hg
          rcases Finset.mem_insert.mp hg with rfl | hg
          · exact subseedPool_mono L hKJ (memA K)
          · exact subseedPool_mono L hKJ (hPsub hg)
        · intro g hg
          rcases Finset.mem_insert.mp hg with rfl | hg
          · exact ⟨p,Finset.mem_insert_self _ _,hpg,hblock⟩
          · obtain ⟨q,hq,hbad,hbl⟩ := hP _ hg
            exact ⟨q,hKJ hq,hbad,hbl⟩
  obtain ⟨K,hKS,hKc,hh⟩ := build 3
  refine ⟨K,hKS,hKc,?_⟩
  rcases hh with ⟨g,hg,hfit⟩ | ⟨P,hPc,hPsub,hP,hdisj⟩
  · exact weakLaw_of_fitting_row hg hfit
  let Q := insert (A K) P
  have hQc : Q.card=4 := by
    dsimp [Q]
    rw [Finset.card_insert_of_notMem (fresh hKS hP).1,hPc]
  have hQsub : Q ⊆ subseedPool L K := Finset.insert_subset_iff.mpr ⟨memA K,hPsub⟩
  have hQdisj := extend hKS hP hdisj
  apply weakLaw_of_subpool hQsub (Finset.card_pos.mp (by omega))
  intro p hp
  have hbad : (Q.filter (fun g => g p.1 ≠ p.2)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro g hg f hf
    by_contra hne
    exact (Finset.mem_filter.mp hf).2 (hQdisj g (Finset.mem_filter.mp hg).1
      f (Finset.mem_filter.mp hf).1 hne p hp (Finset.mem_filter.mp hg).2)
  have hsum := Finset.card_filter_add_card_filter_not (s := Q) (p := fun g => g p.1=p.2)
  have hsum' : (Q.filter (fun g => g p.1=p.2)).card +
      (Q.filter (fun g => g p.1 ≠ p.2)).card = Q.card := by
    exact hsum
  rw [hQc] at hsum' ⊢
  omega

theorem vcOne_proper_consistent_subseed [Fintype X] {H : Set (X → Bool)}
    {S : Sample X} (hd : VCAtMost H 1) (hs : Realizable H S)
    (A : Sample X → X → Bool) (hA : ∀ K ⊆ S, A K ∈ H ∧ Fits (A K) K) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ 3 ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S :=
  proper_subseed_of_blockers A hA (vcOne_errorBlockers hd hs)

end SampleCompression.SeedResearch

-- SampleCompressionSparseLearner
namespace SampleCompression.SeedResearch
open SampleCompression.DimensionHalving
universe u
variable {X : Type u}

theorem proper_subseed_bounded_errors {H : Set (X → Bool)} {S K0 : Sample X}
    (A : Sample X → X → Bool) (hK0 : K0 ⊆ S)
    (hA : ∀ K ⊆ S, A K ∈ H ∧ Fits (A K) K)
    {r : ℕ} (hbound : ∀ g ∈ H, Fits g K0 → (deviations g S).card ≤ r) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ K0.card+3*r ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S := by
  classical
  let seed : ℕ → Sample X := Nat.rec K0 (fun _ U => U ∪ deviations (A U) S)
  have hsuc (n : ℕ) : seed (n+1) = seed n ∪ deviations (A (seed n)) S := rfl
  have hm : Monotone seed := monotone_nat_of_le_succ fun n => by
    rw [hsuc]
    exact Finset.subset_union_left
  have hsub (n : ℕ) : seed n ⊆ S := by
    induction n with
    | zero => exact hK0
    | succ n ih => rw [hsuc]; exact Finset.union_subset ih (Finset.filter_subset _ _)
  have hcard (n : ℕ) : (seed n).card ≤ K0.card+n*r := by
    induction n with
    | zero => change K0.card ≤ _; simp
    | succ n ih =>
      obtain ⟨hg,hfit⟩ := hA (seed n) (hsub n)
      have hf0 : Fits (A (seed n)) K0 := fun x y hp => hfit x y (hm (Nat.zero_le n) hp)
      have hb := hbound _ hg hf0
      rw [hsuc]
      exact (Finset.card_union_le _ _).trans (by rw [Nat.succ_mul]; omega)
  let K := seed 3
  let f (i : Fin 4) := A (seed i.val)
  let D (i : Fin 4) := deviations (f i) S
  have hf (i : Fin 4) : f i ∈ subseedPool (fun T => {A T}) K := by
    exact mem_subseedPool_iff.mpr ⟨seed i.val,hm (by omega : i.val≤3),Finset.mem_singleton_self _⟩
  have hpair {i j : Fin 4} {p : X × Bool} (hi : p ∈ D i) (hj : p ∈ D j) : i=j := by
    have help (a b : Fin 4) (hab : a.val<b.val) (ha : p ∈ D a) (hb : p ∈ D b) : False := by
      have h1 : D a ⊆ seed (a.val+1) := by rw [hsuc]; exact Finset.subset_union_right
      have h2 := hm (by omega : a.val+1≤b.val)
      have hp := (h1.trans h2) ha
      have hh := (hA (seed b.val) (hsub b.val)).2 p.1 p.2 hp
      exact (Finset.mem_filter.mp hb).2 hh.symm
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (help i j h hi hj).elim
    · exact Fin.ext h
    · exact (help j i h hj hi).elim
  refine ⟨K,hsub 3,hcard 3,?_⟩
  by_cases hE : ∃ i, D i=∅
  · obtain ⟨i,hi⟩ := hE
    apply weakLaw_of_fitting_row (hf i)
    intro x y hp
    by_contra hn
    have hmem : (x,y) ∈ D i := Finset.mem_filter.mpr ⟨hp,Ne.symm hn⟩
    rw [hi] at hmem
    exact Finset.notMem_empty _ hmem
  · have hfinj : Function.Injective f := by
      intro i j he
      obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hE ⟨i,h⟩)
      have hj : p ∈ D j := by
        have e : D i = D j := congrArg (fun g => deviations g S) he
        exact e ▸ hp
      exact hpair hp hj
    let C := Finset.univ.image f
    have hCc : C.card=4 := by rw [Finset.card_image_of_injective _ hfinj,Finset.card_univ,Fintype.card_fin]
    have hCP : C ⊆ subseedPool (fun T => {A T}) K := by
      intro g hg
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      exact hf i
    refine weakLaw_of_subpool hCP (Finset.card_pos.mp (by omega)) ?_
    intro p hp
    have hbad : (C.filter (fun g => g p.1 ≠ p.2)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro g hg j hj
      obtain ⟨hgC,hgn⟩ := Finset.mem_filter.mp hg
      obtain ⟨hjC,hjn⟩ := Finset.mem_filter.mp hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hgC
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hjC
      exact congrArg f (hpair (Finset.mem_filter.mpr ⟨hp,Ne.symm hgn⟩)
        (Finset.mem_filter.mpr ⟨hp,Ne.symm hjn⟩))
    have hsum : (C.filter (fun g => g p.1=p.2)).card +
        (C.filter (fun g => g p.1≠p.2)).card=C.card :=
      Finset.card_filter_add_card_filter_not (s := C) (fun g => g p.1=p.2)
    omega

theorem proper_subseed_smallSupport {H : Set (X → Bool)} {S : Sample X}
    {d : ℕ} (hH : H ⊆ SmallSupport X d) (hs : Realizable H S)
    (A : Sample X → X → Bool) (hA : ∀ K ⊆ S, A K ∈ H ∧ Fits (A K) K) :
    ∃ K : Sample X, K ⊆ S ∧ K.card≤3*d ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hs
  let P := positives S
  have hP : P ⊆ S := Finset.filter_subset _ _
  have hPc : P.card≤d := support_positive_card (hH ht) htfit
  have hinj : Set.InjOn Prod.fst (↑S : Set (X × Bool)) := by
    intro p hp q hq he
    apply Prod.ext he
    have hh := htfit p.1 p.2 hp
    have hh' := htfit q.1 q.2 hq
    exact hh.symm.trans (he.symm ▸ hh')
  have hB : ∀ g ∈ H, Fits g P → (deviations g S).card≤d-P.card := by
    intro g hg hfit
    let E := deviations g S
    have hE : E ⊆ S := Finset.filter_subset _ _
    have hdisj : Disjoint P E := by
      apply Finset.disjoint_left.mpr
      intro p hp he
      exact (Finset.mem_filter.mp he).2 (hfit p.1 p.2 hp).symm
    have hgtrue : ∀ x ∈ (P ∪ E).image Prod.fst, g x=true := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (hfit p.1 p.2 hp).trans (Finset.mem_filter.mp hp).2
      · have hbad := (Finset.mem_filter.mp hp).2
        cases hb : p.2
        · cases hg' : g p.1 <;> simp_all
        · have hpP : p ∈ P := Finset.mem_filter.mpr ⟨hE hp,hb⟩
          exact (hbad (hfit p.1 p.2 hpP).symm).elim
    have hc := hH hg ((P ∪ E).image Prod.fst) hgtrue
    rw [Finset.card_image_of_injOn (hinj.mono (Finset.union_subset hP hE)),
      Finset.card_union_of_disjoint hdisj] at hc
    change E.card≤d-P.card
    omega
  obtain ⟨K,hKS,hKc,hlaw⟩ := proper_subseed_bounded_errors A hP hA hB
  exact ⟨K,hKS,hKc.trans (by omega),hlaw⟩

end SampleCompression.SeedResearch
