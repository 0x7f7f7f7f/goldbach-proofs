import Mathlib

namespace G4SCShatteredPair

open Finset
open scoped Classical

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Row (X : Type) := X → Bool
abbrev Learner (X : Type) := Sample X → Row X

def VC (X : Type) (H : Set (Row X)) (d : ℕ) : Prop :=
  ∀ D : Finset X, (∀ f : Row X, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d

variable {X : Type} {H : Set (Row X)} {S K B : Sample X}

def Hits (h : Row X) (p : X × Bool) : Prop := h p.1 = p.2

def Fits (h : Row X) (D : Sample X) : Prop :=
  ∀ x b, (x,b) ∈ D → h x = b

def Realized (G : Set (Row X)) (D : Sample X) : Prop :=
  ∃ h ∈ G, Fits h D

def Consistent (G : Set (Row X)) (L : Learner X) : Prop :=
  ∀ U, Realized G U → L U ∈ G ∧ Fits (L U) U

def Private (G : Set (Row X)) (A D : Sample X) : Prop :=
  ∀ p ∈ D, ∃ h ∈ G, Fits h A ∧ (∀ q ∈ D, q ≠ p → Hits h q) ∧ ¬ Hits h p

def Forces (G : Set (Row X)) (A D : Sample X) : Prop :=
  ∀ h ∈ G, Fits h A → Fits h D

lemma restrict {h : Row X} (hs : Fits h S) (hu : K ⊆ S) : Fits h K :=
  fun x b hx => hs x b (hu hx)

lemma hit {h : Row X} {p : X × Bool} (hs : Fits h S) (hp : p ∈ S) : Hits h p :=
  hs _ _ hp

def score (L : Learner X) (A : Sample X) (w : Sample X → ℝ) (p : X × Bool) :=
  ∑ U ∈ A.powerset, if L U p.1 = p.2 then w U else 0

def Law (A : Sample X) (w : Sample X → ℝ) : Prop :=
  (∀ U ∈ A.powerset, 0 ≤ w U) ∧ (∑ U ∈ A.powerset, w U) = 1

def Unforced (G : Set (Row X)) (A : Sample X) (p : X × Bool) : Prop :=
  ∃ h ∈ G, Fits h A ∧ ¬ Hits h p

def ResidualTest (G : Set (Row X)) (M : Learner X) (A D : Sample X)
    (v : Sample X → ℝ) : Prop :=
  ∀ p ∈ D, Unforced G A p → (3:ℝ)/4 ≤ score M A v p

end G4SCShatteredPair
namespace G4W6Reduce
open G4SCShatteredPair Finset
open scoped Classical

variable {X : Type} {G : Set (Row X)} {L M : Learner X} {T S A B : Sample X}

def version (G : Set (Row X)) (A : Sample X) := {f | f ∈ G ∧ Fits f A}
noncomputable def train (L : Learner X) (A : Sample X) : Learner X := fun U => L (A ∪ U)

theorem splitFit {f : Row X} : Fits f (A ∪ B) ↔ Fits f A ∧ Fits f B := by
  constructor
  · exact fun h => ⟨restrict h subset_union_left,restrict h subset_union_right⟩
  · rintro ⟨a,b⟩ x y hy
    rcases mem_union.mp hy with h|h
    · exact a _ _ h
    · exact b _ _ h

def Budget (G : Set (Row X)) (L : Learner X) (S : Sample X) (k : ℕ) : Prop :=
  ∃ K ⊆ S, K.card ≤ k ∧ ∃ w, Law K w ∧ ResidualTest G L K S w

noncomputable def move (A B : Sample X) (w : Sample X → ℝ) (T : Sample X) : ℝ :=
  ∑ U ∈ B.powerset, if A ∪ U = T then w U else 0

theorem sum_move (A B : Sample X) (w f : Sample X → ℝ) :
    (∑ T ∈ (A ∪ B).powerset, move A B w T * f T) =
    ∑ U ∈ B.powerset, w U * f (A ∪ U) := by
  unfold move
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro U hu
  have hm : A ∪ U ∈ (A ∪ B).powerset := mem_powerset.mpr
    (union_subset_union (Subset.refl A) (mem_powerset.mp hu))
  rw [sum_eq_single_of_mem (A ∪ U) hm]
  · simp
  · intro T _ ne; simp [Ne.symm ne]

theorem liftBudget {n : ℕ} (asub : A ⊆ S)
    (h : Budget (version G A) (train L A) S n) :
    Budget G L S (A.card+n) := by
  obtain ⟨B,bs,cb,w,law,test⟩ := h
  refine ⟨A ∪ B,union_subset asub bs,(card_union_le _ _).trans (by omega),move A B w,?_,?_⟩
  · constructor
    · intro T _
      apply sum_nonneg
      intro U hu
      split
      · exact law.1 U hu
      · exact le_rfl
    · simpa using (sum_move A B w (fun _ => 1)).trans (by simpa using law.2 : (∑ U ∈ B.powerset, w U * (1:ℝ)) = 1)
  · rintro p hp ⟨f,hf,ok,err⟩
    have sub : Unforced (version G A) B p :=
      ⟨f,⟨hf,(splitFit.mp ok).1⟩,(splitFit.mp ok).2,err⟩
    have eq := sum_move A B w (fun U => if L U p.1 = p.2 then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at eq
    exact (test p hp sub).trans_eq eq.symm

theorem transfer {n : ℕ} (sub : A ⊆ S)
    (eq : ∀ U ⊆ S \ A, L (A ∪ U) = M U)
    (h : Budget (version G A) M (S \ A) n) : Budget G L S (A.card + n) := by
  apply liftBudget sub
  obtain ⟨B,bs,sz,w,law,test⟩ := h
  refine ⟨B,bs.trans sdiff_subset,sz,w,law,?_⟩
  rintro p hp hbad
  have na : p ∉ A := by
    obtain ⟨f,⟨_,ok⟩,_,err⟩ := hbad
    exact fun h => err (hit ok h)
  refine (test p (mem_sdiff.mpr ⟨hp,na⟩) hbad).trans_eq ?_
  unfold score
  refine sum_congr rfl ?_
  intro U hu
  rw [train,eq U ((mem_powerset.mp hu).trans bs)]

end G4W6Reduce
namespace G4W6Reduce
open G4SCShatteredPair Finset
open scoped Classical
variable {X : Type} {G : Set (Row X)} {D E : Sample X}

theorem basis [Finite X] (G : Set (Row X)) :
    ∃ pick : Sample X → Sample X, ∀ D, pick D ⊆ D ∧ Forces G (pick D) D ∧
      (∀ T ⊆ D, Forces G T D → (pick D).card ≤ T.card) ∧
      ∀ E ⊆ D, pick D ⊆ E → pick E = pick D := by
  let _ := Fintype.ofFinite (Sample X)
  let idx (A : Sample X) := (Fintype.equivFin (Sample X) A).val
  have inj : Function.Injective idx :=
    fun _ _ eq => (Fintype.equivFin (Sample X)).injective (Fin.ext eq)
  let key (A : Sample X) : ℕ ×ₗ ℕ := toLex (A.card, idx A)
  have best : ∀ D : Sample X, ∃ A ⊆ D, Forces G A D ∧
      ∀ B ⊆ D, Forces G B D → key A ≤ key B := by
    intro D
    let pool := D.powerset.filter fun T => Forces G T D
    have self : D ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fun _ _ h => h⟩
    obtain ⟨A,ha,opt⟩ := exists_min_image pool key ⟨D,self⟩
    obtain ⟨sub,force⟩ := mem_filter.mp ha
    exact ⟨A,mem_powerset.mp sub,force,
      fun B bs bf => opt B (mem_filter.mpr ⟨mem_powerset.mpr bs,bf⟩)⟩
  choose pick spec force opt using best
  refine ⟨pick,fun D => ⟨spec D,force D,?_,?_⟩⟩
  · intro T ts tf
    have h := opt D T ts tf
    simp only [key,Prod.Lex.toLex_le_toLex] at h
    omega
  · intro E ed ae
    have h := opt E (pick D) ae (fun f hf fits => restrict (force D f hf fits) ed)
    have g := opt D (pick E) ((spec E).trans ed)
      (fun f hf fits => force D f hf (restrict (force E f hf fits) ae))
    simp only [key,Prod.Lex.toLex_le_toLex] at h g
    apply inj
    omega

noncomputable def marked (B : Set (X × Bool)) (S : Sample X) := S.filter fun p => p ∈ B

theorem splitGlue [Finite X] (G : Set (Row X)) (B : Set (X × Bool)) (k : ℕ)
    (step : ∀ A : Sample X, ∃ M : Learner X, Consistent (version G A) M ∧
      ∀ D, Realized (version G A) D → (∀ p ∈ D, p ∉ B) → Budget (version G A) M D k) :
    ∃ L : Learner X, Consistent G L ∧ ∀ S, Realized G S →
      ∀ T ⊆ marked B S, Forces G T (marked B S) → Budget G L S (T.card + k) := by
  choose table good solve using step
  obtain ⟨pick,spec⟩ := basis G
  let sel (U : Sample X) := pick (marked B U)
  have sub : ∀ U, sel U ⊆ U := fun U =>
    (spec (marked B U)).1.trans (filter_subset _ _)
  let L : Learner X := fun U => table (sel U) (U \ sel U)
  refine ⟨L,?_,?_⟩
  · rintro U ⟨f,hf,fu⟩
    obtain ⟨⟨mem,fa⟩,fb⟩ := good (sel U) (U \ sel U)
      ⟨f,⟨hf,restrict fu (sub U)⟩,restrict fu sdiff_subset⟩
    refine ⟨mem,?_⟩
    intro x b hx
    by_cases h : (x,b) ∈ sel U
    · exact fa x b h
    · exact fb x b (mem_sdiff.mpr ⟨hx,h⟩)
  rintro S ⟨f,hf,fs⟩ T ts tf
  let A := sel S
  obtain ⟨aB,force,opt,stable⟩ := spec (marked B S)
  have eq : ∀ U ⊆ S \ A, L (A ∪ U) = table A U := by
    intro U hu
    have ss := union_subset (sub S) (hu.trans sdiff_subset)
    have e : sel (A ∪ U) = A := by
      apply stable
      · intro p hp
        obtain ⟨inU,inB⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨ss inU,inB⟩
      · intro p hp
        exact mem_filter.mpr ⟨mem_union.mpr (Or.inl hp),(mem_filter.mp (aB hp)).2⟩
    have rest : (A ∪ U) \ A = U := by
      ext p
      have miss : p ∈ U → p ∉ A := fun h => (mem_sdiff.mp (hu h)).2
      simp only [mem_sdiff,mem_union]
      tauto
    unfold L
    rw [e,rest]
  have localBudget : Budget (version G A) (table A) (S \ A) k := by
    let D := S \ marked B S
    have clean : ∀ p ∈ D, p ∉ B := by
      intro p hp hb
      exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hb⟩)
    obtain ⟨K,ks,sz,w,law,test⟩ := solve A D
      ⟨f,⟨hf,restrict fs (sub S)⟩,restrict fs sdiff_subset⟩ clean
    have le : D ⊆ S \ A := by
      intro p hp
      obtain ⟨hs,nb⟩ := mem_sdiff.mp hp
      exact mem_sdiff.mpr ⟨hs,fun ha => nb (aB ha)⟩
    refine ⟨K,ks.trans le,sz,w,law,?_⟩
    intro p hp un
    apply test p _ un
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,?_⟩
    obtain ⟨g,⟨hg,ok⟩,_,err⟩ := un
    exact fun hb => err (hit (force g hg ok) hb)
  obtain ⟨K,ks,sz,law⟩ := transfer (sub S) eq localBudget
  exact ⟨K,ks,sz.trans (Nat.add_le_add_right (opt T ts tf) k),law⟩

end G4W6Reduce

theorem Conjectures.SampleCompression.MarkedForcingGlue : (by
  classical
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  let ver {X : Type} (G : Set (X → Bool)) (A : Finset (X × Bool)) :=
    {f | f ∈ G ∧ fits f A}
  let budget {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool)
      (S : Finset (X × Bool)) (k : ℕ) : Prop :=
    ∃ K ⊆ S, K.card ≤ k ∧ ∃ w : Finset (X × Bool) → ℝ,
      ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
      ∀ p ∈ S, (∃ h ∈ G, fits h K ∧ h p.1 ≠ p.2) →
        (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0
  exact ∀ (X : Type) [Finite X] (G : Set (X → Bool)) (B : Set (X × Bool)) (k : ℕ),
    (∀ A : Finset (X × Bool), ∃ M : Finset (X × Bool) → X → Bool, consistent (ver G A) M ∧
      ∀ D, real X (ver G A) D → (∀ p ∈ D, p ∉ B) → budget (ver G A) M D k) →
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧ ∀ S, real X G S →
      ∀ T ⊆ S.filter (fun p => p ∈ B),
        (∀ h ∈ G, fits h T → fits h (S.filter (fun p => p ∈ B))) →
          budget G L S (T.card + k)) := by
  dsimp only
  intro X inst G B k step
  exact G4W6Reduce.splitGlue G B k step
