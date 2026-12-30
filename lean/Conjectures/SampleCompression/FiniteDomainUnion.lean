import Mathlib
import Conjectures.SampleCompression.PointedSubsetColoring

-- Uses SesamePalette.color and addr_inj from sesame7, W6-G5, sub_42bcd4847b66bf0662b1523462e46b49.

namespace G9eSCUnion
open Finset
open scoped Classical

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Row (X : Type) := X → Bool
abbrev Learner (X : Type) := Sample X → Row X
variable {X : Type} {A B : Set (Row X)} {S T U : Sample X}
  {D E : Learner X} {k b : ℕ}

def Fits (f : Row X) (S : Sample X) : Prop := ∀ p ∈ S, f p.1 = p.2
def Real (A : Set (Row X)) (S : Sample X) : Prop := ∃ f ∈ A, Fits f S
def Proper (A : Set (Row X)) (D : Learner X) : Prop :=
  ∀ S, Real A S → D S ∈ A ∧ Fits (D S) S
def Exact (A : Set (Row X)) (D : Learner X) (k : ℕ) : Prop :=
  Proper A D ∧ ∀ S, Real A S → ∃ T ⊆ S, T.card ≤ k ∧ Fits (D T) S

lemma subfit {f : Row X} (h : Fits f S) (s : T ⊆ S) : Fits f T :=
  fun p hp => h p (s hp)

lemma subreal (h : Real A S) (s : T ⊆ S) : Real A T := by
  obtain ⟨f,hf,ok⟩ := h
  exact ⟨f,hf,subfit ok s⟩

theorem complete (A : Set (Row X)) (D : Learner X) (b : ℕ)
    (cover : ∀ S, Real A S → b < S.card →
      ∃ U ⊆ S, U.card ≤ b ∧ D U ∈ A ∧ Fits (D U) S) :
    ∃ L : Learner X, Exact A L b := by
  let L : Learner X := fun U =>
    if D U ∈ A ∧ Fits (D U) U then D U
    else if h : Real A U then h.choose else fun _ => false
  have ok : Proper A L := by
    intro U hu
    unfold L
    split
    · assumption
    · exact hu.choose_spec
  refine ⟨L,ok,?_⟩
  intro S hs
  by_cases small : S.card ≤ b
  · exact ⟨S,Subset.refl _,small,(ok S hs).2⟩
  obtain ⟨U,us,sz,m,f⟩ := cover S hs (by omega)
  exact ⟨U,us,sz,by unfold L; rw [ite_eq_left (And.intro m (subfit f us))]; exact f⟩

theorem merge (first : Exact A D k) 
    (le : k ≤ b) (select : Learner X)
    (extension : ∀ S, Real B S → ¬ Real A S → b < S.card →
      ∃ U ⊆ S, k < U.card ∧ U.card ≤ b ∧ select U ∈ B ∧ Fits (select U) S) :
    ∃ L : Learner X, Exact (A ∪ B) L b := by
  let F : Learner X := fun U => if U.card ≤ k then D U else select U
  apply complete _ F b
  intro S hS big
  by_cases ha : Real A S
  · obtain ⟨T,ts,sz,good⟩ := first.2 S ha
    refine ⟨T,ts,sz.trans le,?_⟩
    unfold F
    rw [ite_eq_left sz]
    exact ⟨Or.inl (first.1 T (subreal ha ts)).1,good⟩
  obtain ⟨f,hf,fit⟩ := hS
  have hb : Real B S := ⟨f,Or.resolve_left hf (fun mem => ha ⟨f,mem,fit⟩),fit⟩
  obtain ⟨U,us,lo,hi,m,ok⟩ := extension S hb ha big
  refine ⟨U,us,hi,?_⟩
  unfold F
  rw [ite_eq_right lo.not_ge]
  exact ⟨Or.inr m,ok⟩

end G9eSCUnion
namespace G9eSCUnion
open Finset SesamePalette
open scoped Classical
variable {P X : Type} {t k : ℕ}

theorem power_margin (ht : 7 ≤ t) : 18*t*(2^t+1) < 4^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t h ih =>
    calc
      _ ≤ 18*(2*t)*(2*(2^t+1)) := by
        rw [pow_succ]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = 18*t*(2^t+1)*4 := by ring
      _ < _ := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem subsets_many (t : ℕ) : 16^t ≤ (17*t).choose t := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos t)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ ≤ t^t * 16^t := Nat.mul_le_mul_right _ (Nat.factorial_le_pow t)
    _ = (t*16)^t := (mul_pow ..).symm
    _ ≤ (17*t+1-t)^t := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_sub_le_descFactorial _ _

theorem slots {S T : Finset P} (sz : S.card = 18*t) (sub : T ⊆ S) (small : T.card ≤ t) :
    16^t ≤ ((S.powersetCard (2*t)).filter fun U => T ⊆ U).card := by
  obtain ⟨A,ta,asub,ac⟩ := exists_subsuperset_card_eq sub small (by omega)
  have eq : ((S \ A).powersetCard t).card = (17*t).choose t := by
    rw [card_powersetCard,card_sdiff_of_subset asub,sz,ac,show 18*t-t = 17*t by omega]
  apply (subsets_many t).trans
  rw [← eq]
  have empty : ∀ V ∈ (S \ A).powersetCard t, Disjoint A V := by
    intro V hv
    exact disjoint_left.mpr fun x ha h => (mem_sdiff.mp ((mem_powersetCard.mp hv).1 h)).2 ha
  apply card_le_card_of_injOn (fun V => A ∪ V)
  · intro V hv
    obtain ⟨vs,vc⟩ := mem_powersetCard.mp hv
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset asub (vs.trans sdiff_subset),by rw [card_union_of_disjoint (empty V hv)]; omega⟩,
      ta.trans subset_union_left⟩
  · intro V hv W hw h
    change A ∪ V = A ∪ W at h
    have ev := disjoint_left.mp (empty V hv)
    have ew := disjoint_left.mp (empty W hw)
    ext p
    have e : p ∈ A ∪ V ↔ p ∈ A ∪ W := by rw [h]
    simp only [mem_union] at e
    by_cases hp : p ∈ A
    · exact iff_of_false (ev hp) (ew hp)
    · simpa [hp] using e

theorem universal_code [Fintype P] (ht : 7 ≤ t) (dom : Fintype.card P ≤ 2^(2^t)) :
    ∃ decode : Finset P → Finset P, ∀ S : Finset P, S.card = 18*t →
      ∀ T ⊆ S, T.card ≤ t → ∃ U ⊆ S, U.card = 2*t ∧ T ⊆ U ∧ decode U = T := by
  let fam := (univ : Finset P).powersetCard (18*t)
  let jobs (S : Finset P) := (S.powerset.filter fun T => T.card ≤ t).image fun T => (S,T)
  let events := fam.biUnion jobs
  have hcard : events.card < 2^(4^t) := by
    have sz : ∀ S ∈ fam, (jobs S).card ≤ 2^(18*t) := by
      intro S hs
      have eq := (mem_powersetCard.mp hs).2
      exact card_image_le.trans ((card_filter_le ..).trans (by rw [card_powerset,eq]))
    have n : fam.card ≤ (2^(2^t))^(18*t) := by
      unfold fam
      rw [card_powersetCard,card_univ]
      exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left dom _)
    calc
      _ ≤ ∑ S ∈ fam, (jobs S).card := card_biUnion_le
      _ ≤ fam.card * 2^(18*t) := by
        simpa using sum_le_card_nsmul fam (fun S => (jobs S).card) (2^(18*t)) sz
      _ ≤ (2^(2^t))^(18*t) * 2^(18*t) := Nat.mul_le_mul_right _ n
      _ = 2^(18*t*(2^t+1)) := by rw [← pow_mul,← pow_add]; congr 1; ring
      _ < 2^(4^t) := Nat.pow_lt_pow_right (by decide) (power_margin ht)
  let D (e : Finset P × Finset P) :=
    (e.1.powersetCard (2*t)).filter fun U => e.2 ⊆ U
  let N := 2^(2*t)
  have hp : 0 < N := by unfold N; positivity
  let request (e : Finset P × Finset P) (U : Finset P) := addr N hp U.powerset e.2
  have plenty : ∀ e ∈ events, N * 4^t ≤ (D e).card := by
    intro e he
    obtain ⟨S,hm,hj⟩ := mem_biUnion.mp he
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hj
    obtain ⟨s,u⟩ := mem_filter.mp hT
    have eq : N * 4^t = 16^t := by
      unfold N
      rw [pow_mul,← mul_pow]
      rfl
    rw [eq]
    exact slots (mem_powersetCard.mp hm).2 (mem_powerset.mp s) u
  obtain ⟨paint,hit⟩ := color events D request hp hcard plenty
  let carries (U T : Finset P) := T ⊆ U ∧ paint U = addr N hp U.powerset T
  let decode (U : Finset P) := if h : ∃ T, carries U T then h.choose else ∅
  refine ⟨decode,?_⟩
  intro S sz T sub small
  have job : (S,T) ∈ events := mem_biUnion.mpr
    ⟨S,mem_powersetCard.mpr ⟨subset_univ _,sz⟩,
      mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_powerset.mpr sub,small⟩,rfl⟩⟩
  obtain ⟨U,u,e⟩ := hit _ job
  obtain ⟨us,tu⟩ := mem_filter.mp u
  obtain ⟨inc,uc⟩ := mem_powersetCard.mp us
  change T ⊆ U at tu
  have a : ∃ R, carries U R := ⟨T,tu,e⟩
  refine ⟨U,inc,uc,tu,?_⟩
  unfold decode
  rw [dite_eq_left a]
  have b : U.powerset.card ≤ N := by rw [card_powerset,uc]
  exact addr_inj hp b (mem_powerset.mpr a.choose_spec.1)
    (mem_powerset.mpr tu) (a.choose_spec.2.symm.trans e)

theorem finiteMerge [Fintype X] {A B : Set (Row X)} {D E : Learner X}
    (first : Exact A D k) (second : Exact B E k)
    (kt : k ≤ t) (ht : 7 ≤ t) (dom : Fintype.card (X × Bool) ≤ 2^(2^t)) :
    ∃ L : Learner X, Exact (A ∪ B) L (18*t) := by
  obtain ⟨decode,ok⟩ := universal_code ht dom
  apply merge first (by omega) (fun U => E (decode U))
  intro S real _ big
  obtain ⟨T,ts,tc,h⟩ := second.2 S real
  obtain ⟨R,tr,rs,rc⟩ := exists_subsuperset_card_eq ts
    (show T.card ≤ 18*t by omega) (by omega)
  obtain ⟨U,ur,uc,_,eq⟩ := ok R rc T tr (tc.trans kt)
  refine ⟨U,ur.trans rs,by omega,by omega,?_⟩
  rw [eq]
  exact ⟨(second.1 T (subreal real ts)).1,h⟩
end G9eSCUnion

theorem Conjectures.SampleCompression.FiniteDomainUnion : (by
  classical
  let fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ p ∈ S, f p.1 = p.2
  let real {X : Type} (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ f ∈ H, fits f S
  let proper {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ S, real H S → D S ∈ H ∧ fits (D S) S
  let scheme {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool)
      (k : ℕ) : Prop :=
    proper H D ∧ ∀ S, real H S → ∃ T ⊆ S, T.card ≤ k ∧ fits (D T) S
  let has {X : Type} (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ D : Finset (X × Bool) → X → Bool, scheme H D k
  exact ∀ (X : Type) [Fintype X] (A B : Set (X → Bool)) (k t : ℕ),
    k ≤ t → 7 ≤ t → Fintype.card (X × Bool) ≤ 2^(2^t) →
    has A k → has B k → has (A ∪ B) (18*t)) := by
  dsimp only
  intro X inst A B k t kt ht dom hA hB
  obtain ⟨D,d⟩ := hA
  obtain ⟨E,v⟩ := hB
  exact G9eSCUnion.finiteMerge (D := D) (E := E) (A := A) (B := B) (k := k) (t := t) d v kt ht dom
