import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Sort

-- Sample compression project, local proof sources, adapted for v4.36.
-- Jianghong Zhou, Hao Rong and Chen Lin, arXiv:2612.25653v1, https://github.com/hellocym/linear-sample-compression .

-- SampleCompression
namespace SampleCompression

universe u
variable {X : Type u}

abbrev Sample (X : Type u) := Finset (X × Bool)

def Fits (h : X → Bool) (S : Sample X) : Prop :=
  ∀ x y, (x, y) ∈ S → h x = y

def Realizable (H : Set (X → Bool)) (S : Sample X) : Prop :=
  ∃ h ∈ H, Fits h S

def Shatters (H : Set (X → Bool)) (A : Finset X) : Prop :=
  ∀ b : X → Bool, ∃ h ∈ H, ∀ x ∈ A, h x = b x

def VCAtMost (H : Set (X → Bool)) (d : ℕ) : Prop :=
  ∀ A : Finset X, Shatters H A → A.card ≤ d

def Compressible (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ (encode : Sample X → Sample X) (decode : Sample X → X → Bool),
    ∀ S, Realizable H S →
      encode S ⊆ S ∧ (encode S).card ≤ k ∧ Fits (decode (encode S)) S

def LinearSampleCompression : Prop :=
  ∃ C : ℕ, ∀ (X : Type u) (H : Set (X → Bool)) (d : ℕ),
    VCAtMost H d → Compressible H (C * d)

theorem agree_of_vc_zero {H : Set (X → Bool)} (hd : VCAtMost H 0)
    {f g : X → Bool} (hf : f ∈ H) (hg : g ∈ H) (x : X) : f x = g x := by
  by_contra hne
  have hs : Shatters H {x} := by
    intro b
    by_cases e : f x = b x
    · exact ⟨f, hf, by simpa using e⟩
    · have eg : g x = b x := by
        cases a : f x <;> cases c : g x <;> cases t : b x <;>
          simp_all
      exact ⟨g, hg, by simpa using eg⟩
  simpa using hd {x} hs

theorem compress_zero {H : Set (X → Bool)} (hd : VCAtMost H 0) :
    Compressible H 0 := by
  by_cases hex : ∃ f, f ∈ H
  · obtain ⟨f, hf⟩ := hex
    refine ⟨fun _ => ∅, fun _ => f, ?_⟩
    rintro S ⟨g, hg, hfit⟩
    exact ⟨Finset.empty_subset S, le_rfl, fun x y hxy =>
      (agree_of_vc_zero hd hf hg x).trans (hfit x y hxy)⟩
  · refine ⟨fun _ => ∅, fun _ _ => false, ?_⟩
    rintro S ⟨g, hg, _⟩
    exact (hex ⟨g, hg⟩).elim

end SampleCompression

-- SampleCompressionCombinatorial
namespace SampleCompression.Combinatorial

universe u
variable {X : Type u}

def Compatible (S T : Sample X) : Prop :=
  ∀ x b c, (x,b) ∈ S → (x,c) ∈ T → b = c

def ConflictFree (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ enc : Sample X → Sample X,
    (∀ S, Realizable H S → enc S ⊆ S ∧ (enc S).card ≤ k) ∧
    (∀ S T, Realizable H S → Realizable H T → enc S = enc T → Compatible S T)

theorem compressible_iff_conflictFree {H : Set (X → Bool)} {k : ℕ} :
    Compressible H k ↔ ConflictFree H k := by
  classical
  constructor
  · rintro ⟨enc,dec,hok⟩
    refine ⟨enc,fun S hs => ⟨(hok S hs).1,(hok S hs).2.1⟩,?_⟩
    intro S T hs ht he x b c hb hc
    exact ((hok S hs).2.2 x b hb).symm.trans
      (he ▸ (hok T ht).2.2 x c hc)
  · rintro ⟨enc,hkeys,hcompat⟩
    let dec (K : Sample X) (x : X) : Bool :=
      decide (∃ S, Realizable H S ∧ enc S = K ∧ (x,true) ∈ S)
    refine ⟨enc,dec,fun S hs => ⟨(hkeys S hs).1,(hkeys S hs).2,?_⟩⟩
    intro x b hb
    cases b
    · have hn : ¬ ∃ T, Realizable H T ∧ enc T = enc S ∧ (x,true) ∈ T := by
        rintro ⟨T,ht,he,htrue⟩
        have hf : false = true := hcompat S T hs ht he.symm x false true hb htrue
        contradiction
      simp [dec,hn]
    · have hy : ∃ T, Realizable H T ∧ enc T = enc S ∧ (x,true) ∈ T :=
        ⟨S,hs,rfl,hb⟩
      simp [dec,hy]

noncomputable def allowedKeys (S : Sample X) (k : ℕ) : Finset (Sample X) :=
  by classical exact S.powerset.filter (fun T => T.card ≤ k)

noncomputable def keyCapacity (F : Finset (Sample X)) (k : ℕ) : ℕ :=
  by classical exact (F.biUnion (fun S => allowedKeys S k)).card

theorem incompatible_family_key_bound {H : Set (X → Bool)} {k : ℕ}
    (hc : Compressible H k) (F : Finset (Sample X))
    (hr : ∀ S ∈ F, Realizable H S)
    (hcl : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → ¬ Compatible S T) :
    F.card ≤ keyCapacity F k := by
  classical
  obtain ⟨enc,hkeys,hcompat⟩ := compressible_iff_conflictFree.mp hc
  unfold keyCapacity
  apply Finset.card_le_card_of_injOn enc
  · intro S hS
    have hk := hkeys S (hr S hS)
    exact Finset.mem_biUnion.mpr ⟨S,hS,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hk.1,hk.2⟩⟩
  · intro S hS T hT he
    by_contra hne
    exact hcl S hS T hT hne (hcompat S T (hr S hS) (hr T hT) he)

theorem incompatible_family_obstructs {H : Set (X → Bool)} {k : ℕ}
    (F : Finset (Sample X)) (hr : ∀ S ∈ F, Realizable H S)
    (hcl : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → ¬ Compatible S T)
    (hsmall : keyCapacity F k < F.card) : ¬ Compressible H k :=
  fun hc => (not_lt_of_ge (incompatible_family_key_bound hc F hr hcl)) hsmall

noncomputable def versions (C : Finset (X → Bool)) (T : Sample X) : Finset (X → Bool) :=
  by classical exact C.filter (fun h => Fits h T)

noncomputable def votes (C : Finset (X → Bool)) (T : Sample X) (x : X) (b : Bool) :
    Finset (X → Bool) :=
  by classical exact (versions C T).filter (fun h => h x = b)

noncomputable def majority (C : Finset (X → Bool)) (T : Sample X) (x : X) : Bool :=
  decide ((votes C T x false).card ≤ (votes C T x true).card)

lemma versions_empty (C : Finset (X → Bool)) : versions C ∅ = C := by
  classical
  ext h
  simp [versions,Fits]

lemma versions_mono (C : Finset (X → Bool)) {T S : Sample X} (h : T ⊆ S) :
    versions C S ⊆ versions C T := by
  classical
  intro f hf
  obtain ⟨hfC,hfit⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨hfC,fun x b hb => hfit x b (h hb)⟩

lemma versions_insert (C : Finset (X → Bool)) (T : Sample X) (x : X) (b : Bool)
    [DecidableEq (X × Bool)] :
    versions C (insert (x,b) T) = votes C T x b := by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨hc,hfit⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hc,fun z a ha => ?_⟩,?_⟩
    · exact hfit z a (Finset.mem_insert_of_mem ha)
    · exact hfit x b (Finset.mem_insert_self _ _)
  · intro hf
    obtain ⟨hv,hb⟩ := Finset.mem_filter.mp hf
    obtain ⟨hc,hfit⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨hc,fun z a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with he | ht
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hb
    · exact hfit z a ht

lemma votes_sum (C : Finset (X → Bool)) (T : Sample X) (x : X) :
    (votes C T x false).card + (votes C T x true).card = (versions C T).card := by
  classical
  have he : (versions C T).filter (fun f => ¬ f x = false) = votes C T x true := by
    ext f
    cases hx : f x <;> simp [votes,hx]
  have h := Finset.card_filter_add_card_filter_not (s := versions C T) (fun f => f x = false)
  rw [he] at h
  exact h

lemma mistake_halves (C : Finset (X → Bool)) (T : Sample X) (x : X) (b : Bool)
    [DecidableEq (X × Bool)] (he : majority C T x ≠ b) :
    2 * (versions C (insert (x,b) T)).card ≤ (versions C T).card := by
  classical
  rw [versions_insert]
  have hsum := votes_sum C T x
  cases b
  · simp [majority] at he
    omega
  · simp [majority] at he
    omega

lemma exists_good_extension (C : Finset (X → Bool)) (S : Sample X)
    (hpos : 0 < (versions C S).card) (n : ℕ)
    (T : Sample X) (hTS : T ⊆ S) (hn : (versions C T).card ≤ n) :
    ∃ U : Sample X, ∃ j : ℕ, U ⊆ S ∧ U.card ≤ T.card+j ∧
      Fits (majority C U) S ∧ 2^j * (versions C S).card ≤ (versions C T).card := by
  classical
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases hfit : Fits (majority C T) S
    · exact ⟨T,0,hTS, by simp,hfit,by
        simpa using Finset.card_le_card (versions_mono C hTS)⟩
    · simp only [Fits,not_forall] at hfit
      obtain ⟨x,b,hb,hwrong⟩ := hfit
      let T' := insert (x,b) T
      have hT' : T' ⊆ S := Finset.insert_subset_iff.mpr ⟨hb,hTS⟩
      have hh : 2 * (versions C T').card ≤ (versions C T).card :=
        mistake_halves C T x b hwrong
      have hp : 0 < (versions C T').card :=
        hpos.trans_le (Finset.card_le_card (versions_mono C hT'))
      have hlt : (versions C T').card < n := by omega
      obtain ⟨U,j,hu,huc,huf,hum⟩ := ih _ hlt T' hT' le_rfl
      refine ⟨U,j+1,hu,?_,huf,?_⟩
      · have hcard : T'.card ≤ T.card+1 := Finset.card_insert_le (x,b) T
        omega
      · calc
          2^(j+1)*(versions C S).card = 2*(2^j*(versions C S).card) := by
            rw [Nat.pow_succ]; ac_rfl
          _ ≤ 2*(versions C T').card := Nat.mul_le_mul_left 2 hum
          _ ≤ (versions C T).card := hh

theorem majority_key (C : Finset (X → Bool)) (S : Sample X)
    (hS : Realizable (↑C : Set (X → Bool)) S) :
    ∃ U : Sample X, U ⊆ S ∧ Fits (majority C U) S ∧
      2^U.card * (versions C S).card ≤ C.card := by
  classical
  obtain ⟨g,hg,hfit⟩ := hS
  have hp : 0 < (versions C S).card :=
    Finset.card_pos.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,hfit⟩⟩
  obtain ⟨U,j,hu,hcard,huf,hmul⟩ :=
    exists_good_extension C S hp (versions C ∅).card ∅ (Finset.empty_subset _) le_rfl
  have hj : U.card ≤ j := by simpa using hcard
  refine ⟨U,hu,huf,?_⟩
  calc
    2^U.card * (versions C S).card ≤ 2^j * (versions C S).card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)
    _ ≤ (versions C ∅).card := hmul
    _ = C.card := by rw [versions_empty]

theorem compressible_of_card_le_pow (C : Finset (X → Bool)) {k : ℕ}
    (hk : C.card ≤ 2^k) : Compressible (↑C : Set (X → Bool)) k := by
  classical
  have hkey : ∀ S, Realizable (↑C : Set (X → Bool)) S →
      ∃ U : Sample X, U ⊆ S ∧ U.card ≤ k ∧ Fits (majority C U) S := by
    intro S hS
    obtain ⟨U,hu,huf,hmul⟩ := majority_key C S hS
    obtain ⟨g,hg,hfit⟩ := hS
    have hp : 1 ≤ (versions C S).card :=
      Finset.card_pos.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,hfit⟩⟩
    have hpow : 2^U.card ≤ 2^k := calc
      2^U.card = 2^U.card * 1 := by simp
      _ ≤ 2^U.card * (versions C S).card := Nat.mul_le_mul_left _ hp
      _ ≤ C.card := hmul
      _ ≤ 2^k := hk
    exact ⟨U,hu,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow,huf⟩
  refine ⟨fun S => if h : Realizable (↑C : Set (X → Bool)) S then
    Classical.choose (hkey S h) else ∅, majority C, ?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (hkey S hs)

def TwoPartCompressible (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ (enc : Sample X → Sample X × Sample X)
    (dec : Sample X × Sample X → X → Bool),
    ∀ S, Realizable H S →
      (enc S).1 ⊆ S ∧ (enc S).2 ⊆ S ∧
      (enc S).1.card + (enc S).2.card ≤ k ∧ Fits (dec (enc S)) S

def UniformSeedMass (H : Set (X → Bool)) (r t : ℕ) : Prop :=
  ∃ pool : Sample X → Finset (X → Bool),
    ∀ S, Realizable H S →
      ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧
        0 < (versions (pool K) S).card ∧
        (pool K).card ≤ 2^t * (versions (pool K) S).card

theorem two_part_of_seed_mass {H : Set (X → Bool)} {r t : ℕ}
    (h : UniformSeedMass H r t) : TwoPartCompressible H (r+t) := by
  classical
  obtain ⟨pool,hpool⟩ := h
  let dec (P : Sample X × Sample X) := majority (pool P.1) P.2
  have pick : ∀ S, Realizable H S → ∃ P : Sample X × Sample X,
      P.1 ⊆ S ∧ P.2 ⊆ S ∧ P.1.card+P.2.card ≤ r+t ∧ Fits (dec P) S := by
    intro S hS
    obtain ⟨K,hK,hr,hpos,hmass⟩ := hpool S hS
    obtain ⟨g,hg⟩ := Finset.card_pos.mp hpos
    obtain ⟨hgc,hgf⟩ := Finset.mem_filter.mp hg
    have hreal : Realizable (↑(pool K) : Set (X → Bool)) S := ⟨g,hgc,hgf⟩
    obtain ⟨U,hU,hfit,hmul⟩ := majority_key (pool K) S hreal
    have ht : U.card ≤ t := by
      by_contra hnot
      have hlt : t < U.card := by omega
      have hp : 2^t < 2^U.card := Nat.pow_lt_pow_right (by decide) hlt
      have hlt' := Nat.mul_lt_mul_of_pos_right hp hpos
      exact (not_lt_of_ge (hmul.trans hmass)) hlt'
    exact ⟨(K,U),hK,hU, Nat.add_le_add hr ht,hfit⟩
  refine ⟨fun S => if h : Realizable H S then Classical.choose (pick S h)
    else (∅,∅), dec, ?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

end SampleCompression.Combinatorial

-- SampleCompressionSeedResearch
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial

universe u
variable {X : Type u}

noncomputable def deviations (base : X → Bool) (S : Sample X) : Sample X :=
  by classical exact S.filter (fun p => p.2 ≠ base p.1)

def Version (H : Set (X → Bool)) (T : Sample X) : Set (X → Bool) :=
  {g | g ∈ H ∧ Fits g T}

def PositiveBreadth (H : Set (X → Bool)) (base : X → Bool) (r : ℕ) : Prop :=
  ∀ S, Realizable H S →
    ∃ T : Sample X, T ⊆ deviations base S ∧ T.card ≤ r ∧
      Version H T = Version H (deviations base S)

noncomputable def closureDecoder (H : Set (X → Bool)) (base : X → Bool)
    (T : Sample X) (x : X) : Bool :=
  by classical exact if ∀ g ∈ Version H T, g x ≠ base x then !base x else base x

lemma closure_fits {H : Set (X → Bool)} {base : X → Bool} {T S : Sample X}
    (hs : Realizable H S)
    (he : Version H T = Version H (deviations base S)) :
    Fits (closureDecoder H base T) S := by
  classical
  obtain ⟨g,hg,hfit⟩ := hs
  intro x b hb
  by_cases hne : b ≠ base x
  · have hi : (x,b) ∈ deviations base S := Finset.mem_filter.mpr ⟨hb,hne⟩
    have hh : ∀ f ∈ Version H T, f x ≠ base x := by
      intro f hf
      rw [he] at hf
      exact (hf.2 x b hi) ▸ hne
    simp only [closureDecoder,ite_eq_left hh]
    cases hbx : base x <;> cases b <;> simp_all
  · have hgv : g ∈ Version H T := by
      rw [he]
      exact ⟨hg,fun y c hc => hfit y c (Finset.mem_filter.mp hc).1⟩
    have hn : ¬ ∀ f ∈ Version H T, f x ≠ base x := by
      intro hh
      exact hh g hgv ((hfit x b hb).trans (not_ne_iff.mp hne))
    simp only [closureDecoder,ite_eq_right hn,not_ne_iff.mp hne]

theorem compressible_of_positive_breadth {H : Set (X → Bool)}
    {base : X → Bool} {r : ℕ} (h : PositiveBreadth H base r) :
    Compressible H r := by
  classical
  refine ⟨fun S => if hs : Realizable H S then Classical.choose (h S hs) else ∅,
    closureDecoder H base, ?_⟩
  intro S hs
  simp only [dite_eq_left hs]
  obtain ⟨hsub,hcard,he⟩ := Classical.choose_spec (h S hs)
  exact ⟨fun p hp => (Finset.mem_filter.mp (hsub hp)).1,hcard,closure_fits hs he⟩

theorem seed_mass_of_positive_breadth {H : Set (X → Bool)}
    {base : X → Bool} {r : ℕ} (h : PositiveBreadth H base r) :
    UniformSeedMass H r 0 := by
  classical
  refine ⟨fun T => {closureDecoder H base T}, ?_⟩
  intro S hs
  obtain ⟨T,hsub,hcard,he⟩ := h S hs
  have hfit := closure_fits hs he
  have hv : versions ({closureDecoder H base T} : Finset (X → Bool)) S =
      {closureDecoder H base T} := by
    unfold versions
    apply Finset.filter_eq_self.mpr
    intro f hf
    rwa [Finset.mem_singleton.mp hf]
  refine ⟨T,fun p hp => (Finset.mem_filter.mp (hsub hp)).1,hcard,?_,?_⟩
  · rw [hv,Finset.card_singleton]; decide
  · rw [hv,Finset.card_singleton]; decide

def SparseAt (b : Bool) (f : X → Bool) : Prop :=
  ∀ x y, f x = b → f y = b → x = y

def ExtremeClass (X : Type u) : Set (X → Bool) :=
  {f | ∃ b : Bool, SparseAt b f}

lemma bool_ne_not (b : Bool) : b ≠ !b := by
  cases b <;> decide

lemma extreme_const (b : Bool) :
    (fun _ : X => b) ∈ ExtremeClass X := by
  refine ⟨!b,?_⟩
  intro x y hx _
  exact (bool_ne_not b hx).elim

lemma extreme_exception (a : X) (b : Bool) [DecidableEq X] :
    (fun x : X => if x=a then !b else b) ∈ ExtremeClass X := by
  refine ⟨!b,?_⟩
  intro x y hx hy
  have hx' : x=a := by
    by_contra h
    simp only [ite_eq_right h] at hx
    exact bool_ne_not b hx
  have hy' : y=a := by
    by_contra h
    simp only [ite_eq_right h] at hy
    exact bool_ne_not b hy
  exact hx'.trans hy'.symm

theorem extreme_vcAtMost_three : VCAtMost (ExtremeClass X) 3 := by
  classical
  intro A hA
  by_contra hn
  have htwo : 2 ≤ A.card := by omega
  obtain ⟨B,hB,hcard⟩ := Finset.exists_subset_card_eq htwo
  have hc : 2 ≤ (A \ B).card := by
    rw [Finset.card_sdiff_of_subset hB,hcard]
    omega
  let lab (x : X) : Bool := decide (x ∈ B)
  obtain ⟨f,hf,hfit⟩ := hA lab
  obtain ⟨b,hsparse⟩ := hf
  cases b
  · have hle : (A \ B).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxA,hxB⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hyA,hyB⟩ := Finset.mem_sdiff.mp hy
      apply hsparse x y
      · rw [hfit x hxA]; simp [lab,hxB]
      · rw [hfit y hyA]; simp [lab,hyB]
    omega
  · have hle : B.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      apply hsparse x y
      · rw [hfit x (hB hx)]; simp [lab,hx]
      · rw [hfit y (hB hy)]; simp [lab,hy]
    omega

theorem extreme_not_positive_breadth [Fintype X] (base : X → Bool) (r : ℕ)
    (hn : 2*r+1 ≤ Fintype.card X) :
    ¬ PositiveBreadth (ExtremeClass X) base r := by
  classical
  intro h
  have hpart : ((Finset.univ : Finset X).filter (fun x => base x = true)).card +
      (Finset.univ.filter (fun x => base x ≠ true)).card = Fintype.card X := by
    simpa only [Finset.card_univ] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset X)) (fun x => base x = true)
  have hchoice : ∃ b : Bool,
      r < ((Finset.univ : Finset X).filter fun x => base x ≠ b).card := by
    by_cases hh : r < ((Finset.univ : Finset X).filter fun x => base x ≠ true).card
    · exact ⟨true,hh⟩
    · refine ⟨false,?_⟩
      have ht : (Finset.univ : Finset X).filter (fun x => base x = true) =
          Finset.univ.filter (fun x => base x ≠ false) := by
        ext x
        cases hx : base x <;> simp [hx]
      rw [← ht]
      have hh' : ((Finset.univ : Finset X).filter fun x => base x ≠ true).card ≤ r :=
        Nat.le_of_not_gt hh
      omega
  obtain ⟨b,hb⟩ := hchoice
  let P : Finset X := Finset.univ.filter fun x => base x ≠ b
  let e : X ↪ (X × Bool) := ⟨fun x => (x,b),fun x y he => congrArg Prod.fst he⟩
  let S : Sample X := P.map e
  have hpS : ∀ p ∈ S, p.2 = b ∧ p.2 ≠ base p.1 := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hp
    exact ⟨rfl,(Finset.mem_filter.mp hx).2.symm⟩
  have hr : Realizable (ExtremeClass X) S :=
    ⟨fun _ => b,extreme_const b,fun x y hxy => (hpS (x,y) hxy).1.symm⟩
  have hdev : deviations base S = S := by
    unfold deviations
    exact Finset.filter_eq_self.mpr fun p hp => (hpS p hp).2
  obtain ⟨T,hsub,hcard,heq⟩ := h S hr
  rw [hdev] at hsub heq
  have hScard : r < S.card := by simpa only [S,Finset.card_map,P] using hb
  have hnsub : ¬ S ⊆ T := fun hh => (not_lt_of_ge (Finset.card_le_card hh |>.trans hcard)) hScard
  obtain ⟨⟨x,c⟩,hx,hnot⟩ := Finset.not_subset.mp hnsub
  have hcb : c=b := (hpS (x,c) hx).1
  subst c
  let g (y : X) := if y=x then !b else b
  have hgf : Fits g T := by
    intro y c hc
    have hc' : c=b := (hpS (y,c) (hsub hc)).1
    subst c
    have hne : y ≠ x := by
      intro hy
      subst y
      exact hnot hc
    simp [g,hne]
  have hgm : g ∈ Version (ExtremeClass X) T := ⟨extreme_exception x b,hgf⟩
  rw [heq] at hgm
  have hbad : (!b) = b := by simpa [g] using hgm.2 x b hx
  exact bool_ne_not b hbad.symm

theorem bounded_vc_not_bounded_breadth (r : ℕ) :
    ∃ (X : Type) (H : Set (X → Bool)),
      VCAtMost H 3 ∧ ∀ base : X → Bool, ¬ PositiveBreadth H base r := by
  refine ⟨Fin (2*r+1),ExtremeClass _,extreme_vcAtMost_three,fun base => ?_⟩
  apply extreme_not_positive_breadth
  simp

def BoundedDisagreementCover (H : Set (X → Bool)) (r t : ℕ) : Prop :=
  ∃ B : Finset (X → Bool), B.card ≤ 2^t ∧ ∀ S, Realizable H S →
    ∃ base ∈ B, (deviations base S).card ≤ r

noncomputable def writeKey (base : X → Bool) (K : Sample X) (x : X) : Bool :=
  by classical exact if (x,true) ∈ K then true else
    if (x,false) ∈ K then false else base x

lemma write_deviations_fits {H : Set (X → Bool)} {S : Sample X}
    (hr : Realizable H S) (base : X → Bool) :
    Fits (writeKey base (deviations base S)) S := by
  classical
  obtain ⟨g,_,hg⟩ := hr
  intro x y hy
  let K := deviations base S
  have hcorrect : ∀ b, (x,b) ∈ K → b = y := by
    intro b hb
    exact (hg x b (Finset.mem_filter.mp hb).1).symm.trans (hg x y hy)
  by_cases hne : y ≠ base x
  · have hk : (x,y) ∈ K := Finset.mem_filter.mpr ⟨hy,hne⟩
    cases y
    · have hn : (x,true) ∉ K := fun h => by
        have hh := hcorrect true h
        contradiction
      simp only [writeKey, K, ite_eq_right hn, ite_eq_left hk]
    · simp only [writeKey, K, ite_eq_left hk]
  · have hn : ∀ b, (x,b) ∉ K := by
      intro b hb
      exact (Finset.mem_filter.mp hb).2 ((hcorrect b hb).trans (not_ne_iff.mp hne))
    simp only [writeKey, K, ite_eq_right (hn true), ite_eq_right (hn false),
      not_ne_iff.mp hne]

theorem seed_mass_of_bounded_cover {H : Set (X → Bool)} {r t : ℕ}
    (h : BoundedDisagreementCover H r t) : UniformSeedMass H r t := by
  classical
  obtain ⟨B,hB,hcover⟩ := h
  let pool (T : Sample X) := B.image (fun base => writeKey base T)
  refine ⟨pool,?_⟩
  intro S hS
  obtain ⟨base,hb,hr⟩ := hcover S hS
  let K := deviations base S
  have hmem : writeKey base K ∈ versions (pool K) S :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨base,hb,rfl⟩,
      write_deviations_fits hS base⟩
  have hp : 0 < (versions (pool K) S).card := Finset.card_pos.mpr ⟨_,hmem⟩
  refine ⟨K,Finset.filter_subset _ _,hr,hp,?_⟩
  calc
    (pool K).card ≤ B.card := Finset.card_image_le
    _ ≤ 2^t := hB
    _ = 2^t*1 := by simp
    _ ≤ 2^t*(versions (pool K) S).card := Nat.mul_le_mul_left _ hp

theorem extreme_bounded_cover : BoundedDisagreementCover (ExtremeClass X) 1 1 := by
  classical
  let B : Finset (X → Bool) := {fun _ => false,fun _ => true}
  refine ⟨B, ?_,?_⟩
  · calc
      B.card ≤ ({fun _ : X => true} : Finset (X → Bool)).card + 1 :=
        Finset.card_insert_le _ _
      _ = 2^1 := by simp
  · intro S hS
    obtain ⟨g,⟨b,hsparse⟩,hfit⟩ := hS
    refine ⟨fun _ => !b,?_,?_⟩
    · cases b <;> simp [B]
    · apply Finset.card_le_one.mpr
      intro p hp q hq
      obtain ⟨hpS,hpne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqS,hqne⟩ := Finset.mem_filter.mp hq
      have hp' : p.2 = b := by cases b <;> cases h : p.2 <;> simp_all
      have hq' : q.2 = b := by cases b <;> cases h : q.2 <;> simp_all
      have hcoord : p.1 = q.1 :=
        hsparse p.1 q.1 ((hfit p.1 p.2 hpS).trans hp') ((hfit q.1 q.2 hqS).trans hq')
      exact Prod.ext hcoord (hp'.trans hq'.symm)

theorem extreme_seed_mass : UniformSeedMass (ExtremeClass X) 1 1 :=
  seed_mass_of_bounded_cover extreme_bounded_cover

end SampleCompression.SeedResearch

-- SampleCompressionSideInformation
namespace SampleCompression.SideInformation

open SampleCompression
universe u
variable {X : Type u}

def SideCompressible (H : Set (X → Bool)) (k b : ℕ) : Prop :=
  ∃ (enc : Sample X → Sample X × Fin (2^b))
    (dec : Sample X × Fin (2^b) → X → Bool),
    ∀ S, Realizable H S → (enc S).1 ⊆ S ∧ (enc S).1.card ≤ k ∧ Fits (dec (enc S)) S

noncomputable def pairRank (U : Sample X) (k : ℕ) (hU : U.card ≤ k) :
    (↥U.powerset × ↥U.powerset) ↪ Fin (2^(2*k)) := by
  classical
  have he : Fintype.card (↥U.powerset × ↥U.powerset) ≤ 2^(2*k) := by
    rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powerset, ← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb he)

local instance powersetPairNonempty (U : Sample X) :
    Nonempty (↥U.powerset × ↥U.powerset) :=
  ⟨(⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩,
    ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩)⟩

theorem twoPart_side {H : Set (X → Bool)} {k : ℕ}
    (h : Combinatorial.TwoPartCompressible H k) : SideCompressible H k (2*k) := by
  classical
  obtain ⟨enc,dec,hok⟩ := h
  let make (S : Sample X) : Sample X × Fin (2^(2*k)) :=
    let P := enc S
    let U := P.1 ∪ P.2
    if hU : U.card ≤ k then
      (U,pairRank U k hU
        (⟨P.1,Finset.mem_powerset.mpr Finset.subset_union_left⟩,
         ⟨P.2,Finset.mem_powerset.mpr Finset.subset_union_right⟩))
    else (∅,⟨0,Nat.pow_pos (by decide)⟩)
  let read (Z : Sample X × Fin (2^(2*k))) : X → Bool :=
    if hU : Z.1.card ≤ k then
      let P := Function.invFun (pairRank Z.1 k hU) Z.2
      dec (P.1.val,P.2.val)
    else fun _ => false
  refine ⟨make,read,?_⟩
  intro S hS
  obtain ⟨h1,h2,hk,hfit⟩ := hok S hS
  let P := enc S
  let U := P.1 ∪ P.2
  have hU : U.card ≤ k := (Finset.card_union_le _ _).trans hk
  let p : ↥U.powerset × ↥U.powerset :=
    (⟨P.1,Finset.mem_powerset.mpr Finset.subset_union_left⟩,
     ⟨P.2,Finset.mem_powerset.mpr Finset.subset_union_right⟩)
  have hm : make S = (U,pairRank U k hU p) := by simp [make,P,U,p,hU]
  have hread : read (make S) = dec (enc S) := by
    rw [hm]
    dsimp only [read]
    rw [dite_eq_left hU]
    rw [Function.leftInverse_invFun (pairRank U k hU).injective p]
  rw [hm]
  refine ⟨Finset.union_subset h1 h2,hU,?_⟩
  rw [← hm,hread]
  exact hfit

theorem zeroBits {H : Set (X → Bool)} {k : ℕ}
    (h : SideCompressible H k 0) : Compressible H k := by
  obtain ⟨enc,dec,hok⟩ := h
  refine ⟨fun S => (enc S).1, fun U => dec (U,⟨0,by decide⟩),?_⟩
  intro S hs
  obtain ⟨hsub,hcard,hfit⟩ := hok S hs
  refine ⟨hsub,hcard,?_⟩
  have he : (enc S).2 = (⟨0,by decide⟩ : Fin (2^0)) := by
    apply Fin.ext
    have hh := (enc S).2.isLt
    norm_num at hh
    omega
  have hp : ((enc S).1, (⟨0,by decide⟩ : Fin (2^0))) = enc S := by
    rw [← he]
  simpa only [hp] using hfit

def BitElimination : Prop :=
  ∀ (X : Type u) (H : Set (X → Bool)) (k b : ℕ),
    0 < k+b → SideCompressible H k b → Compressible H (9*k+3*b+3)

def QuadraticWithBits : Prop :=
  ∃ C : ℕ, ∀ (X : Type u) (H : Set (X → Bool)) (d : ℕ), 0 < d → VCAtMost H d →
    ∃ k b : ℕ, k+b ≤ C*d*d ∧ SideCompressible H k b

def QuadraticNoBits : Prop :=
  ∃ C : ℕ, ∀ (X : Type u) (H : Set (X → Bool)) (d : ℕ), VCAtMost H d →
    Compressible H (C*d*d)

theorem compressible_mono {H : Set (X → Bool)} {k l : ℕ}
    (h : Compressible H k) (hkl : k ≤ l) : Compressible H l := by
  obtain ⟨e,r,hh⟩ := h
  exact ⟨e,r,fun S hs => ⟨(hh S hs).1,(hh S hs).2.1.trans hkl,(hh S hs).2.2⟩⟩

theorem eliminate_all (hbits : BitElimination.{u}) {H : Set (X → Bool)} {k b : ℕ}
    (h : SideCompressible H k b) : Compressible H (9*k+3*b+3) := by
  by_cases hp : 0 < k+b
  · exact hbits X H k b hp h
  · have hb : b = 0 := by omega
    subst b
    exact compressible_mono (zeroBits h) (by omega)

theorem quadratic_bridge (hli : QuadraticWithBits.{u}) (hbits : BitElimination.{u}) :
    QuadraticNoBits.{u} := by
  obtain ⟨C,hC⟩ := hli
  refine ⟨9*C+3,?_⟩
  intro X H d hd
  by_cases h0 : d=0
  · subst d
    simpa using compress_zero hd
  obtain ⟨k,b,hkb,hs⟩ := hC X H d (Nat.pos_of_ne_zero h0) hd
  apply compressible_mono (eliminate_all hbits hs)
  have ht : 9*k+3*b+3 ≤ 9*(C*d*d)+3 := by omega
  have hdd : 1 ≤ d*d := Nat.mul_pos (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h0)
  calc
    9*k+3*b+3 ≤ 9*(C*d*d)+3 := ht
    _ ≤ 9*(C*d*d)+3*(d*d) := by omega
    _ = (9*C+3)*d*d := by ring

theorem seed_bridge {H : Set (X → Bool)} {r t : ℕ} (hbits : BitElimination.{u})
    (h : Combinatorial.UniformSeedMass H r t) :
    Compressible H (15*(r+t)+3) := by
  have hs := twoPart_side (Combinatorial.two_part_of_seed_mass h)
  have ht := eliminate_all hbits hs
  exact compressible_mono ht (by omega)

end SampleCompression.SideInformation

-- SampleCompressionCompactness
namespace SampleCompression.Compactness

universe u
variable {X : Type u}

abbrev Decoder (X : Type u) := Sample X → X → Bool

def Restrict (H : Set (X → Bool)) (A : Finset X) : Set (A → Bool) :=
  (fun h : X → Bool => fun x : A => h x) '' H

def sampleEmbed (A : Finset X) : (A × Bool) ↪ (X × Bool) :=
  (⟨Subtype.val, Subtype.val_injective⟩ : A ↪ X).prodMap (Function.Embedding.refl Bool)

noncomputable def pull (A : Finset X) (S : Sample X) : Sample A :=
  S.preimage (sampleEmbed A) (sampleEmbed A).injective.injOn

@[simp] lemma pull_map (A : Finset X) (S : Sample A) :
    pull A (S.map (sampleEmbed A)) = S :=
  Finset.preimage_map (sampleEmbed A) S

lemma map_pull (A : Finset X) (S : Sample X) (hs : ∀ p ∈ S, p.1 ∈ A) :
    (pull A S).map (sampleEmbed A) = S := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_preimage.mp hq
  · intro hp
    let q : A × Bool := (⟨p.1,hs p hp⟩,p.2)
    exact Finset.mem_map.mpr ⟨q,Finset.mem_preimage.mpr hp,rfl⟩

lemma realizable_pull {H : Set (X → Bool)} {A : Finset X} {S : Sample X}
    (hs : Realizable H S) : Realizable (Restrict H A) (pull A S) := by
  obtain ⟨g,hg,hfit⟩ := hs
  refine ⟨fun x : A => g x,⟨g,hg,rfl⟩,?_⟩
  intro x y hxy
  have hmem : sampleEmbed A (x,y) ∈ S := Finset.mem_preimage.mp hxy
  exact hfit x y hmem

lemma vcAtMost_restrict {H : Set (X → Bool)} {d : ℕ}
    (hd : VCAtMost H d) (A : Finset X) : VCAtMost (Restrict H A) d := by
  classical
  intro B hB
  let e : A ↪ X := ⟨Subtype.val,Subtype.val_injective⟩
  have hs : Shatters H (B.map e) := by
    intro b
    obtain ⟨f,⟨g,hg,rfl⟩,hfit⟩ := hB (fun x : A => b x)
    refine ⟨g,hg,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact hfit y hy
  simpa only [Finset.card_map] using hd (B.map e) hs

def Good (S : Sample X) (k : ℕ) : Set (Decoder X) :=
  {D | ∃ T : Sample X, T ⊆ S ∧ T.card ≤ k ∧ Fits (D T) S}

lemma good_closed (S : Sample X) (k : ℕ) : IsClosed (Good S k) := by
  classical
  let keys := S.powerset.filter (fun T => T.card ≤ k)
  have he : Good S k =
      ⋃ T ∈ keys, ⋂ p ∈ S, (fun D : Decoder X => D T p.1) ⁻¹' ({p.2} : Set Bool) := by
    ext D
    simp only [Good,Set.mem_ofPred_eq,Set.mem_iUnion,keys,Finset.mem_filter,
      Finset.mem_powerset,Set.mem_iInter,Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · rintro ⟨T,hT,hk,hfit⟩
      exact ⟨T,⟨hT,hk⟩,fun p hp => hfit p.1 p.2 hp⟩
    · rintro ⟨T,⟨hT,hk⟩,hfit⟩
      exact ⟨T,hT,hk,fun x y hxy => hfit (x,y) hxy⟩
  rw [he]
  refine isClosed_biUnion_finset fun T _ => isClosed_iInter fun p =>
    isClosed_iInter fun _ => isClosed_singleton.preimage ?_
  exact (continuous_apply p.1).comp (continuous_apply T)

lemma finite_family_good {H : Set (X → Bool)} {k : ℕ}
    (hf : ∀ A : Finset X, Compressible (Restrict H A) k)
    (family : Finset {S : Sample X // Realizable H S}) :
    (⋂ S ∈ family, Good S.val k).Nonempty := by
  classical
  let U : Sample X := family.biUnion fun S => S.val
  let A : Finset X := U.image Prod.fst
  obtain ⟨enc,dec,hok⟩ := hf A
  let D : Decoder X := fun T x => if h : x ∈ A then dec (pull A T) ⟨x,h⟩ else false
  refine ⟨D, Set.mem_iInter.mpr fun S => Set.mem_iInter.mpr fun hS => ?_⟩
  have hs : ∀ p ∈ S.val, p.1 ∈ A := by
    intro p hp
    exact Finset.mem_image.mpr ⟨p,Finset.mem_biUnion.mpr ⟨S,hS,hp⟩,rfl⟩
  obtain ⟨hsub,hcard,hfit⟩ := hok (pull A S.val) (realizable_pull S.property)
  refine ⟨(enc (pull A S.val)).map (sampleEmbed A), ?_, ?_, ?_⟩
  · have hh := (Finset.map_subset_map (f := sampleEmbed A)).mpr hsub
    rw [map_pull A S.val hs] at hh
    exact hh
  · simpa only [Finset.card_map] using hcard
  · intro x y hxy
    have hx : x ∈ A := hs (x,y) hxy
    change D ((enc (pull A S.val)).map (sampleEmbed A)) x = y
    simp only [D,dite_eq_left hx,pull_map]
    exact hfit ⟨x,hx⟩ y (Finset.mem_preimage.mpr hxy)

theorem compressible_of_finite_restrictions {H : Set (X → Bool)} {k : ℕ}
    (hf : ∀ A : Finset X, Compressible (Restrict H A) k) :
    Compressible H k := by
  classical
  obtain ⟨D,hD⟩ := CompactSpace.iInter_nonempty
    (t := fun S : {S : Sample X // Realizable H S} => Good S.val k)
    (fun S => good_closed S.val k) (finite_family_good hf)
  have hchoose : ∀ S, Realizable H S →
      ∃ T : Sample X, T ⊆ S ∧ T.card ≤ k ∧ Fits (D T) S :=
    fun S hs => Set.mem_iInter.mp hD ⟨S,hs⟩
  refine ⟨fun S => if h : Realizable H S then Classical.choose (hchoose S h) else ∅, D, ?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (hchoose S hs)

lemma realizable_map {H : Set (X → Bool)} {A : Finset X} {S : Sample A}
    (hs : Realizable (Restrict H A) S) :
    Realizable H (S.map (sampleEmbed A)) := by
  obtain ⟨f,⟨g,hg,rfl⟩,hfit⟩ := hs
  refine ⟨g,hg,?_⟩
  intro x y hxy
  obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_map.mp hxy
  have ha : (a : X) = x := congrArg Prod.fst he
  have hb : b = y := congrArg Prod.snd he
  simpa only [ha,hb] using hfit a b hab

theorem compressible_restrict {H : Set (X → Bool)} {k : ℕ}
    (hc : Compressible H k) (A : Finset X) :
    Compressible (Restrict H A) k := by
  classical
  obtain ⟨enc,dec,hok⟩ := hc
  refine ⟨fun S => pull A (enc (S.map (sampleEmbed A))),
    fun T x => dec (T.map (sampleEmbed A)) x, ?_⟩
  intro S hS
  obtain ⟨hsub,hcard,hfit⟩ := hok _ (realizable_map hS)
  have hs : ∀ p ∈ enc (S.map (sampleEmbed A)), p.1 ∈ A := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp (hsub hp)
    exact q.1.property
  have hmap := map_pull A (enc (S.map (sampleEmbed A))) hs
  refine ⟨?_,?_,?_⟩
  · apply (Finset.map_subset_map (f := sampleEmbed A)).mp
    rw [hmap]
    exact hsub
  · rw [← Finset.card_map (sampleEmbed A),hmap]
    exact hcard
  · intro x y hxy
    change dec ((pull A (enc (S.map (sampleEmbed A)))).map (sampleEmbed A)) x = y
    rw [hmap]
    have hmem : sampleEmbed A (x,y) ∈ S.map (sampleEmbed A) :=
      Finset.mem_map.mpr ⟨(x,y),hxy,rfl⟩
    exact hfit x y hmem

theorem compressible_iff_finite_restrictions {H : Set (X → Bool)} {k : ℕ} :
    Compressible H k ↔ ∀ A : Finset X, Compressible (Restrict H A) k :=
  ⟨compressible_restrict, compressible_of_finite_restrictions⟩

theorem not_compressible_finite_witness {H : Set (X → Bool)} {k : ℕ}
    (hn : ¬ Compressible H k) :
    ∃ A : Finset X, ¬ Compressible (Restrict H A) k := by
  classical
  by_contra h
  apply hn
  apply compressible_of_finite_restrictions
  intro A
  by_contra ha
  exact h ⟨A,ha⟩

def FiniteLinearSampleCompression : Prop :=
  ∃ C : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    VCAtMost H d → Compressible H (C * d)

theorem linear_iff_finite :
    LinearSampleCompression.{u} ↔ FiniteLinearSampleCompression.{u} := by
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C,fun X _ H d hd => hC X H d hd⟩
  · rintro ⟨C,hC⟩
    refine ⟨C,fun X H d hd => compressible_of_finite_restrictions ?_⟩
    intro A
    exact hC A inferInstance (Restrict H A) d (vcAtMost_restrict hd A)

end SampleCompression.Compactness

-- SampleCompressionFiniteTransport
namespace SampleCompression.FiniteTransport

universe u v
variable {X : Type u} {Y : Type v}
open SampleCompression.Compactness
open SampleCompression.SideInformation

def PullClass (e : X ≃ Y) (H : Set (X → Bool)) : Set (Y → Bool) :=
  {g | (fun x => g (e x)) ∈ H}

def mapE (e : X ≃ Y) (S : Sample X) : Sample Y :=
  S.map (e.toEmbedding.prodMap (Function.Embedding.refl Bool))

@[simp] lemma mem_mapE (e : X ≃ Y) (S : Sample X) (y : Y) (b : Bool) :
    (y,b) ∈ mapE e S ↔ (e.symm y,b) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨x,c⟩,hp,he⟩ := Finset.mem_map.mp h
    have hx : e x = y := congrArg Prod.fst he
    have hc : c = b := congrArg Prod.snd he
    subst c
    rw [← hx,Equiv.symm_apply_apply]
    exact hp
  · intro h
    refine Finset.mem_map.mpr ⟨(e.symm y,b),h,?_⟩
    change (e (e.symm y),b) = (y,b)
    simp

@[simp] lemma mapE_symm_mapE (e : X ≃ Y) (S : Sample X) :
    mapE e.symm (mapE e S) = S := by
  ext p
  rcases p with ⟨x,b⟩
  simp

lemma mapE_mono (e : X ≃ Y) {S T : Sample X} (h : S ⊆ T) :
    mapE e S ⊆ mapE e T :=
  Finset.map_subset_map.mpr h

@[simp] lemma card_mapE (e : X ≃ Y) (S : Sample X) : (mapE e S).card = S.card :=
  Finset.card_map _

@[simp] lemma pullClass_symm (e : X ≃ Y) (H : Set (X → Bool)) :
    PullClass e.symm (PullClass e H) = H := by
  ext g
  change (fun x => g (e.symm (e x))) ∈ H ↔ g ∈ H
  simp

lemma vc_equiv (e : X ≃ Y) {H : Set (X → Bool)} {d : ℕ}
    (hd : VCAtMost H d) : VCAtMost (PullClass e H) d := by
  classical
  intro B hB
  let A := B.map e.symm.toEmbedding
  have hA : Shatters H A := by
    intro b
    obtain ⟨f,hf,hfit⟩ := hB (fun y => b (e.symm y))
    refine ⟨fun x => f (e x),hf,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    change f (e (e.symm y)) = b (e.symm y)
    simpa only [Equiv.apply_symm_apply] using hfit y hy
  simpa only [A,Finset.card_map] using hd A hA

lemma realizable_pull_equiv (e : X ≃ Y) {H : Set (X → Bool)} {S : Sample Y}
    (hS : Realizable (PullClass e H) S) : Realizable H (mapE e.symm S) := by
  obtain ⟨g,hg,hfit⟩ := hS
  refine ⟨fun x => g (e x),hg,?_⟩
  intro x b hb
  exact hfit (e x) b (mem_mapE e.symm S x b |>.mp hb)

theorem side_equiv (e : X ≃ Y) {H : Set (X → Bool)} {k b : ℕ}
    (h : SideCompressible H k b) : SideCompressible (PullClass e H) k b := by
  obtain ⟨enc,dec,hok⟩ := h
  refine ⟨fun S => (mapE e (enc (mapE e.symm S)).1,(enc (mapE e.symm S)).2),
    fun U y => dec (mapE e.symm U.1,U.2) (e.symm y),?_⟩
  intro S hs
  obtain ⟨hsub,hcard,hfit⟩ := hok (mapE e.symm S) (realizable_pull_equiv e hs)
  refine ⟨?_,by simpa only [card_mapE] using hcard,?_⟩
  · have hm := mapE_mono e hsub
    have he : mapE e (mapE e.symm S) = S := mapE_symm_mapE e.symm S
    rw [he] at hm
    exact hm
  · intro y c hy
    change dec (mapE e.symm (mapE e (enc (mapE e.symm S)).1),
      (enc (mapE e.symm S)).2) (e.symm y) = c
    rw [mapE_symm_mapE]
    apply hfit (e.symm y) c
    apply (mem_mapE e.symm S (e.symm y) c).mpr
    change (e (e.symm y),c) ∈ S
    simpa only [Equiv.apply_symm_apply] using hy

theorem compressible_equiv (e : X ≃ Y) {H : Set (X → Bool)} {k : ℕ}
    (h : Compressible H k) : Compressible (PullClass e H) k := by
  apply zeroBits
  apply side_equiv e
  obtain ⟨enc,dec,hok⟩ := h
  exact ⟨fun S => (enc S,⟨0,by decide⟩),fun U => dec U.1,hok⟩

theorem side_restrict {H : Set (X → Bool)} {k b : ℕ}
    (hc : SideCompressible H k b) (A : Finset X) :
    SideCompressible (Restrict H A) k b := by
  classical
  obtain ⟨enc,dec,hok⟩ := hc
  refine ⟨fun S => (pull A (enc (S.map (sampleEmbed A))).1,(enc (S.map (sampleEmbed A))).2),
    fun U x => dec (U.1.map (sampleEmbed A),U.2) x,?_⟩
  intro S hS
  obtain ⟨hsub,hcard,hfit⟩ := hok _ (realizable_map hS)
  have hs : ∀ p ∈ (enc (S.map (sampleEmbed A))).1, p.1 ∈ A := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp (hsub hp)
    exact q.1.property
  have hmap := map_pull A (enc (S.map (sampleEmbed A))).1 hs
  refine ⟨?_,?_,?_⟩
  · apply (Finset.map_subset_map (f := sampleEmbed A)).mp
    rw [hmap]
    exact hsub
  · change (pull A (enc (S.map (sampleEmbed A))).1).card ≤ k
    rw [← Finset.card_map (sampleEmbed A),hmap]
    exact hcard
  · intro x y hxy
    change dec ((pull A (enc (S.map (sampleEmbed A))).1).map (sampleEmbed A),
      (enc (S.map (sampleEmbed A))).2) x = y
    rw [hmap]
    have hmem : sampleEmbed A (x,y) ∈ S.map (sampleEmbed A) :=
      Finset.mem_map.mpr ⟨(x,y),hxy,rfl⟩
    exact hfit x y hmem

def FinBitElimination : Prop :=
  ∀ n : ℕ, ∀ (H : Set (Fin n → Bool)) (k b : ℕ),
    0 < k+b → SideCompressible H k b → Compressible H (9*k+3*b+3)

theorem bitElimination_of_fin (h : FinBitElimination) : BitElimination.{u} := by
  classical
  intro X H k b hpos hc
  apply compressible_of_finite_restrictions
  intro A
  let e := Fintype.equivFin A
  have hs := side_equiv e (side_restrict hc A)
  have hfin := h _ _ _ _ hpos hs
  have ht := compressible_equiv e.symm hfin
  simpa only [pullClass_symm] using ht

def FinQuadraticNoBits : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∀ (H : Set (Fin n → Bool)) (d : ℕ),
    VCAtMost H d → Compressible H (C*d*d)

theorem quadraticNoBits_of_fin (h : FinQuadraticNoBits) : QuadraticNoBits.{u} := by
  classical
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro X H d hd
  apply compressible_of_finite_restrictions
  intro A
  let e := Fintype.equivFin A
  have hvc := vc_equiv e (vcAtMost_restrict hd A)
  have hfin := hC _ _ _ hvc
  have ht := compressible_equiv e.symm hfin
  simpa only [pullClass_symm] using ht

end SampleCompression.FiniteTransport

-- HallCode
namespace TwoKeys
open Finset
abbrev Pattern := List (Option Bool)
abbrev Word := List Bool

def marks : Pattern → ℕ
  | [] => 0
  | none :: p => marks p
  | some _ :: p => marks p + 1

def expand : Pattern → Finset Word
  | [] => {[]}
  | some a :: p => (expand p).image (List.cons a)
  | none :: p => (expand p).image (List.cons false) ∪ (expand p).image (List.cons true)

def faces : Word → Finset Pattern
  | [] => {[]}
  | a :: w => (faces w).image (List.cons none) ∪ (faces w).image (List.cons (some a))

theorem disj {A : Type} [DecidableEq A] {a b : A} (h : a ≠ b) (s : Finset (List A)) :
    Disjoint (s.image (List.cons a)) (s.image (List.cons b)) := by
  simp [Finset.disjoint_left, Ne.symm h]

theorem inj {A : Type} (a : A) : Function.Injective (List.cons a) := by
  intro x y e
  exact (List.cons.inj e).2

theorem sizes (p : Pattern) : marks p ≤ p.length ∧ (expand p).card = 2^(p.length-marks p) := by
  induction p with
  | nil => simp [marks, expand]
  | cons a p ih =>
    obtain ⟨h,e⟩ := ih
    cases a with
    | some b => simp [marks, expand, card_image_of_injective _ (inj _), e, h]
    | none =>
      rw [expand, card_union_of_disjoint (disj (by decide) _)]
      simp only [List.length_cons, marks, card_image_of_injective _ (inj _), e]
      rw [show p.length + 1 - marks p = p.length - marks p + 1 by omega, pow_succ]
      exact ⟨by omega, by omega⟩

theorem compatible {p : Pattern} {w : Word} (h : w ∈ expand p) :
    p ∈ faces w ∧ w.length = p.length := by
  induction p generalizing w with
  | nil => simp [expand] at h; subst w; simp [faces]
  | cons a p ih =>
    cases a with
    | none =>
      simp only [expand, mem_union, mem_image] at h
      rcases h with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ <;>
        simp [faces,(ih hv).1,(ih hv).2]
    | some b =>
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      simp [faces,(ih hv).1,(ih hv).2]

def weight (p : Pattern) := 4^(p.length - marks p)

theorem mass (w : Word) : ∑ p ∈ faces w, weight p = 5^w.length := by
  induction w with
  | nil => simp [faces,weight,marks]
  | cons a w ih =>
    have add (p : Pattern) : weight (none :: p) = weight p * 4 := by
      have := (sizes p).1
      simp only [weight, List.length_cons, marks]
      rw [show p.length + 1 - marks p = p.length - marks p + 1 by omega, pow_succ]
    have keep (p : Pattern) : weight (some a :: p) = weight p := by
      simp [weight,marks]
    rw [faces, sum_union (disj (by simp) _), sum_image (inj _).injOn, sum_image (inj _).injOn]
    simp only [add,keep,← sum_mul,ih,List.length_cons,pow_succ]
    ring

abbrev Msg (b : ℕ) := Fin (2^b)
abbrev Left (M k b : ℕ) := { p : Pattern // p.length = M ∧ marks p ≤ k } × Msg b
variable {M k b : ℕ}

def proj (x : Left M k b) : Pattern × Msg b := (x.1.val, x.2)
def nbr (x : Left M k b) := expand x.1.val

theorem num (hm : 3*(3*k+b) ≤ 2*M) :
    5^M * 2^b ≤ 8^(M-k) := by
  have aux : 5^M * 2^(3*k+b) ≤ 8^M := by
    apply (Nat.pow_le_pow_iff_left (show 3 ≠ 0 by decide)).mp
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (3*k+b)]
    calc
      _ ≤ 5^(M*3) * 2^(2*M) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm)
      _ = (5^3 * 2^2)^M := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 3 M]
      _ ≤ (8^3)^M := Nat.pow_le_pow_left (by decide) _
      _ = 8^(M*3) := by rw [← pow_mul, Nat.mul_comm]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8^k by positivity)
  rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ M)]
  calc
    _ = 5^M * 2^(3*k+b) := by rw [pow_add, pow_mul]; ring
    _ ≤ _ := aux

theorem degree (hm : 3*(3*k+b) ≤ 2*M) (A : Finset (Left M k b)) (w : Word) :
    (A.filter fun x => w ∈ nbr x).card ≤ 2^(M-k) := by
  let B := A.filter fun x => w ∈ nbr x
  by_cases he : B.Nonempty
  · have hh (x) (h : x ∈ B) := compatible (mem_filter.mp h).2
    obtain ⟨x,hx⟩ := he
    have hw := (hh x hx).2.trans x.1.property.1
    have hsub : B.image proj ⊆ faces w ×ˢ (univ : Finset (Msg b)) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact mem_product.mpr ⟨(hh z hz).1,mem_univ _⟩
    have injp : Function.Injective (proj (M:=M) (k:=k) (b:=b)) := by
      intro x y h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (show (proj x).2 = (proj y).2 from congrArg Prod.snd h)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^(M-k) by positivity)
    change B.card * _ ≤ _
    calc
      _ = ∑ _x ∈ B, 4^(M-k) := by simp
      _ ≤ ∑ x ∈ B, weight (proj x).1 := by
        apply sum_le_sum
        intro y _
        simp only [weight,proj,y.1.property.1]
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left y.1.property.2 M)
      _ = ∑ x ∈ B.image proj, weight x.1 := by rw [sum_image injp.injOn]
      _ ≤ ∑ x ∈ faces w ×ˢ (univ : Finset (Msg b)), weight x.1 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = 5^M * 2^b := by
        rw [sum_product]
        simp only [sum_const,card_univ,Msg,Fintype.card_fin,nsmul_eq_mul, ← mul_sum,mass,hw]
        exact Nat.mul_comm _ _
      _ ≤ 8^(M-k) := num hm
      _ = _ := by rw [← mul_pow]; rfl
  · simp [show A.filter (fun x => w ∈ nbr x) = ∅ from not_nonempty_iff_eq_empty.mp he]

theorem code (hm : 3*(3*k+b) ≤ 2*M) :
    ∃ f : Left M k b → Word, Function.Injective f ∧ ∀ x, f x ∈ nbr x := by
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp
  intro A
  let U := A.biUnion nbr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(M-k) by positivity)
  calc
    _ = ∑ _x ∈ A, 2^(M-k) := by simp
    _ ≤ ∑ x ∈ A, (nbr x).card := by
      apply sum_le_sum
      intro x _
      rw [nbr, (sizes _).2,x.1.property.1]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left x.1.property.2 M)
    _ = ∑ x ∈ A, ∑ w ∈ U, if w ∈ nbr x then 1 else 0 := by
      apply sum_congr rfl
      intro x hx
      have eq : U.filter (fun w => w ∈ nbr x) = nbr x := by
        ext w
        exact mem_filter.trans ⟨And.right, fun h => ⟨mem_biUnion.mpr ⟨x,hx,h⟩,h⟩⟩
      rw [← sum_filter,eq]; simp
    _ = ∑ w ∈ U, (A.filter fun x => w ∈ nbr x).card := by
      rw [sum_comm]; simp
    _ ≤ ∑ _w ∈ U, 2^(M-k) := sum_le_sum fun w _ => degree hm A w
    _ = _ := by simp [U]

end TwoKeys

-- Switches
namespace TwoKeys
variable {X : Type}
abbrev Sample (X : Type) := List (X × Bool)

def switches : Bool → Sample X → ℕ
  | _, [] => 0
  | z, a :: s => (if z = a.2 then 0 else 1) + switches a.2 s

def labels (s : Sample X) := s.map Prod.snd
def readKey : Pattern → Sample X → Sample X
  | [], _ => []
  | _, [] => []
  | none :: p, _ :: s => readKey p s
  | some _ :: p, a :: s => a :: readKey p s

def Can (s t : Sample X) (n : ℕ) :=
  ∃ p : Pattern, p.length = n ∧ marks p = t.length ∧
    ∀ w ∈ expand p, ∃ u : Sample X, u.Sublist s ∧ labels u = w ∧ readKey p u = t

theorem allMarks (t : Sample X) : Can t t t.length := by
  induction t with
  | nil =>
    refine ⟨[],rfl,rfl,?_⟩
    intro w hw
    simp [expand] at hw
    exact ⟨[],List.Sublist.refl _,hw.symm,rfl⟩
  | cons a t ih =>
    obtain ⟨p,h,e,hp⟩ := ih
    refine ⟨some a.2 :: p,by simp [h],by simp [marks,e],?_⟩
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨u,hu,rfl,hr⟩ := hp v hv
    exact ⟨a :: u,hu.cons_cons _,rfl,by rw [readKey,hr]⟩

theorem skip {s s' t : Sample X} {n} (h : Can s t n) (hs : s.Sublist s') : Can s' t n := by
  obtain ⟨p,hp,hq,h⟩ := h
  refine ⟨p,hp,hq,?_⟩
  intro w hw
  obtain ⟨u,hu,he,hr⟩ := h w hw
  exact ⟨u,hu.trans hs,he,hr⟩

theorem takeMark (a : X × Bool) {s t : Sample X} {n} (ih : Can s t n) :
    Can (a :: s) (a :: t) (n+1) := by
  obtain ⟨p,h,e,hp⟩ := ih
  refine ⟨some a.2 :: p,by simp [h],by simp [marks,e],?_⟩
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨u,hu,rfl,hr⟩ := hp v hv
  exact ⟨a :: u,hu.cons_cons _,rfl,by rw [readKey,hr]⟩

theorem free (a c : X × Bool) (hne : a.2 ≠ c.2) {s t : Sample X} {n}
    (ih : Can s t n) : Can (a :: c :: s) t (n+1) := by
  obtain ⟨p,h,e,hp⟩ := ih
  refine ⟨none :: p,by simp [h],e,?_⟩
  intro w hw
  have aux (b : Bool) (v : Word) (hv : v ∈ expand p) :
      ∃ u : Sample X, u.Sublist (a :: c :: s) ∧ labels u = b :: v ∧ readKey (none :: p) u = t := by
    obtain ⟨u,hu,rfl,hr⟩ := hp v hv
    have hc : b = a.2 ∨ b = c.2 := by
      cases b <;> cases ha : a.2 <;> cases hb : c.2 <;> simp_all
    rcases hc with rfl | rfl
    · exact ⟨a :: u,(hu.cons c).cons_cons a,rfl,hr⟩
    · exact ⟨c :: u,(hu.cons_cons c).cons a,rfl,hr⟩
  simp only [expand,Finset.mem_union,Finset.mem_image] at hw
  rcases hw with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
  · exact aux false v hv
  · exact aux true v hv

theorem many (s t : Sample X) (z : Bool) (n : ℕ) (hs : t.Sublist s)
    (hc : t.length ≤ n) (hr : 2*n ≤ switches z s) : Can s t n := by
  by_cases he : t.length = n
  · subst n; exact skip (allMarks t) hs
  cases n with
  | zero => omega
  | succ n =>
    cases hs with
    | slnil => simp [switches] at hr
    | @cons_cons t s a ht =>
      simp only [switches] at hr
      simp only [List.length_cons] at hc
      exact takeMark a (many s t a.2 n ht (by omega) (by split at hr <;> omega))
    | @cons t s a ht =>
      cases ht with
      | slnil => simp [switches] at hr; split at hr <;> omega
      | @cons_cons t s c ht =>
        rw [switches,switches] at hr
        simp only [List.length_cons] at hc
        exact skip (takeMark c (many s t c.2 n ht (by omega) (by split_ifs at hr <;> omega)))
          ((List.Sublist.refl _).cons a)
      | @cons t s c ht =>
        by_cases ha : a.2 = c.2
        · rw [switches,switches,ha,ite_eq_left rfl] at hr
          apply skip (many (c :: s) t z (n+1) (ht.cons c) hc (by rw [switches]; omega))
          exact (List.Sublist.refl _).cons a
        · rw [switches,switches] at hr
          exact free a c ha (many s t c.2 n ht (by omega) (by split_ifs at hr <;> omega))
termination_by s.length

end TwoKeys

-- Fallback
namespace TwoKeys
variable {X : Type} [LinearOrder X]

def Sorted (s : Sample X) := s.Pairwise fun a c => a.1 < c.1
def Fits (g : X → Bool) (s : Sample X) := ∀ a ∈ s, g a.1 = a.2
def scan : Bool → Sample X → X → Bool
  | z, [], _ => z
  | z, a :: u, x => if a.1 ≤ x then scan a.2 u x else z

theorem before (z : Bool) (u : Sample X) (x : X) (h : ∀ a ∈ u, x < a.1) :
    scan z u x = z := by
  cases u with
  | nil => rfl
  | cons a u => rw [scan,ite_eq_right (not_le.mpr (h a (by simp)))]

omit [LinearOrder X] in
theorem slen (s : Sample X) (z : Bool) : switches z s ≤ s.length := by
  induction s generalizing z with
  | nil => simp [switches]
  | cons a s ih =>
    have := ih a.2
    rw [switches,List.length_cons]
    split <;> omega

theorem few (s : Sample X) (z : Bool) (n : ℕ) (hs : Sorted s)
    (h1 : switches z s ≤ n) (h2 : n ≤ s.length) :
    ∃ u : Sample X, u.Sublist s ∧ u.length = n ∧ Fits (scan z u) s := by
  induction s generalizing n z with
  | nil =>
    have : n = 0 := by simpa using h2
    subst n
    exact ⟨[],List.Sublist.refl _,rfl,by simp [Fits]⟩
  | cons a s ih =>
    obtain ⟨hlt,hso⟩ := List.pairwise_cons.mp hs
    rw [switches] at h1
    rw [List.length_cons] at h2
    by_cases hh : z = a.2 ∧ n ≤ s.length
    · obtain ⟨hz, hn⟩ := hh
      obtain ⟨u,hu,hl,hf⟩ := ih z n hso (by rw [hz]; omega) hn
      refine ⟨u,hu.cons a,hl,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (before _ _ _ fun b hb => hlt b (hu.subset hb)).trans hz
      · exact hf c hc
    · have := slen s a.2
      have hd : switches a.2 s < n := by
        split_ifs at h1 with hz
        · have := mt (And.intro hz) hh
          omega
        · omega
      obtain ⟨u,hu,hl,hf⟩ := ih a.2 (n-1) hso (by omega) (by omega)
      refine ⟨a :: u,hu.cons_cons _,by simp only [List.length_cons]; omega,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [scan,ite_eq_left le_rfl]
        exact before _ _ _ fun b hb => hlt b (hu.subset hb)
      · rw [scan,ite_eq_left (hlt c hc).le]
        exact hf c hc

end TwoKeys

-- Combine
namespace TwoKeys
variable {X : Type}
abbrev Decoder (X : Type) := Sample X → X → Bool
noncomputable def write (u : Sample X) (g : X → Bool) (x : X) : Bool := by
  classical
  exact if (x,true) ∈ u then true else if (x,false) ∈ u then false else g x

theorem written (s u : Sample X) (hu : u.Sublist s) (g f : X → Bool) (hf : Fits f s)
    (hg : u = s ∨ Fits g s) : Fits (write u g) s := by
  intro a ha
  have he := hf a ha
  unfold write
  split
  · rename_i h
    have := hf _ (hu.subset h)
    exact this.symm.trans he
  · split
    · rename_i h
      have := hf _ (hu.subset h)
      exact this.symm.trans he
    · rename_i h1 h2
      rcases hg with rfl | ok
      · cases a with
        | mk x b => cases b <;> simp_all
      · exact ok a ha

variable {M k b : ℕ}

noncomputable def unpack (f : Left M k b → Word) (D : Sample X → Msg b → X → Bool)
    (u : Sample X) : X → Bool := by
  classical
  exact if h : ∃ x, f x = labels u then
    D (readKey (Classical.choose h).1.val u) (Classical.choose h).2
  else fun _ => false

theorem high (hm : 3*(3*k+b) ≤ 2*M) (f : Left M k b → Word)
    (hi : Function.Injective f) (hn : ∀ x, f x ∈ nbr x)
    (D : Sample X → Msg b → X → Bool) (s t : Sample X) (j : Msg b)
    (ht : t.Sublist s) (hk : t.length ≤ k) (hr : 2*M ≤ switches false s) :
    ∃ u : Sample X, u.Sublist s ∧ u.length = M ∧ unpack f D u = D t j := by
  obtain ⟨p,hp,e,h⟩ := many s t false M ht (by omega) hr
  let x : Left M k b := (⟨p,hp,by omega⟩,j)
  obtain ⟨u,hu,hw,he⟩ := h (f x) (hn x)
  have hl := (compatible (hn x)).2
  rw [← hw] at hl
  have hex : ∃ y, f y = labels u := ⟨x,hw.symm⟩
  have hx : Classical.choose hex = x := hi ((Classical.choose_spec hex).trans hw)
  refine ⟨u,hu,?_,?_⟩
  · simpa [labels,x,hp] using hl
  · rw [unpack,dite_eq_left hex,hx]
    exact congrArg (fun a => D a j) he

variable [LinearOrder X]
noncomputable def combine (M : ℕ) (d e : Decoder X) (u : Sample X) :=
  write u (if u.length = M then e u else if u.length = 2*M then scan false u else d u)

def Threshold (k b : ℕ) := 2*((3*(3*k+b)+3)/4)

theorem threshold_bounds (h : 0 < k+b) :
    0 < Threshold k b ∧ Threshold k b % 2 = 0 ∧
    3*(3*k+b) ≤ 2*Threshold k b ∧ 2*Threshold k b ≤ 9*k+3*b+3 := by
  unfold Threshold; omega

theorem reserve (hm : 3*(3*k+b) ≤ 2*M) (hp : 0 < M)
    (Q : Sample X → Prop) (a : Sample X → ℕ) (d : Decoder X)
    (D : Sample X → Msg b → X → Bool)
    (first : ∀ s, Q s → ∃ u : Sample X, u.Sublist s ∧ u.length = a s ∧
      (u = s ∨ (u.length ≠ M ∧ u.length ≠ 2*M)) ∧ Fits (d u) s)
    (second : ∀ s, Q s → ∃ t : Sample X, t.Sublist s ∧ t.length ≤ k ∧
      ∃ j : Msg b, Fits (D t j) s) :
    ∃ R : Decoder X, ∀ s, Q s → Sorted s → ∃ v : Sample X,
      v.Sublist s ∧ v.length ≤ min s.length (min (a s) (2*M)) ∧ Fits (R v) s := by
  obtain ⟨f,hi,hn⟩ := code hm
  refine ⟨combine M d (unpack f D),?_⟩
  intro s hq hs
  obtain ⟨u,hu,ha,hmode,hfit⟩ := first s hq
  have hlen := hu.length_le
  by_cases hh : a s ≤ 2*M
  · refine ⟨u,hu,by omega,written s u hu _ _ hfit ?_⟩
    rcases hmode with h | ⟨h1,h2⟩
    · exact Or.inl h
    · right
      rwa [ite_eq_right h1,ite_eq_right h2]
  · by_cases hr : 2*M ≤ switches false s
    · obtain ⟨t,ht,hk,j,hj⟩ := second s hq
      obtain ⟨v,hv,hsize,hout⟩ := high hm f hi hn D s t j ht hk hr
      refine ⟨v,hv,by omega,written s v hv _ _ hfit (Or.inr ?_)⟩
      rwa [ite_eq_left hsize,hout]
    · obtain ⟨v,hv,hsize,hout⟩ := few s false (2*M) hs (by omega) (by omega)
      refine ⟨v,hv,by omega,written s v hv _ _ hfit (Or.inr ?_)⟩
      rwa [ite_eq_right (show v.length ≠ M by omega),ite_eq_left hsize]

end TwoKeys

-- TwoSchemes
namespace TwoKeys
variable {X : Type} [LinearOrder X] {k b : ℕ}

theorem simultaneous {A : Type} [Fintype A] (ha : Fintype.card A ≤ 2^b)
    (hpos : 0 < k+b) (Q : Sample X → Prop)
    (a : Sample X → ℕ) (d : Decoder X) (D : Sample X → A → X → Bool)
    (first : ∀ s, Q s → ∃ u : Sample X, u.Sublist s ∧ u.length = a s ∧
      (u = s ∨ u.length % 4 = 3) ∧ Fits (d u) s)
    (second : ∀ s, Q s → ∃ t : Sample X, t.Sublist s ∧ t.length ≤ k ∧
      ∃ j : A, Fits (D t j) s) :
    2*Threshold k b ≤ 9*k+3*b+3 ∧
    ∃ (E : Sample X → Sample X) (R : Decoder X),
      ∀ s, Q s → Sorted s → (E s).Sublist s ∧
        (E s).length ≤ min s.length (min (a s) (2*Threshold k b)) ∧ Fits (R (E s)) s := by
  classical
  obtain ⟨hp,he,hm,hu⟩ := threshold_bounds hpos
  refine ⟨hu,?_⟩
  have hcard : Fintype.card A ≤ Fintype.card (Msg b) := by simpa [Msg] using ha
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hcard
  let B : Sample X → Msg b → X → Bool := fun u => Function.extend i (D u) (fun _ _ => false)
  have hD : ∀ s, Q s → ∃ t : Sample X, t.Sublist s ∧ t.length ≤ k ∧
      ∃ j : Msg b, Fits (B t j) s := by
    intro s h
    obtain ⟨t,ht,hk,j,hj⟩ := second s h
    refine ⟨t,ht,hk,i j,?_⟩
    simpa [B,i.injective.extend_apply] using hj
  obtain ⟨R,hR⟩ := reserve hm hp Q a d B (by
    intro s h
    obtain ⟨u,h1,h2,h3,h4⟩ := first s h
    refine ⟨u,h1,h2,?_,h4⟩
    rcases h3 with h3 | h3
    · exact Or.inl h3
    · right; omega) hD
  let E : Sample X → Sample X := fun s =>
    if h : Q s ∧ Sorted s then Classical.choose (hR s h.1 h.2) else []
  refine ⟨E,R,?_⟩
  intro s hs hsort
  simp only [E,dite_eq_left (And.intro hs hsort)]
  exact Classical.choose_spec (hR s hs hsort)

end TwoKeys

-- Unordered
namespace TwoKeys
variable {X : Type} [LinearOrder X]
abbrev Bag (X : Type) := Finset (X × Bool)

def lexLE (x y : X × Bool) := toLex x ≤ toLex y
instance : DecidableRel (lexLE (X:=X)) := fun x y => inferInstanceAs (Decidable (toLex x ≤ toLex y))
instance : Std.Total (lexLE (X:=X)) := ⟨fun x y => le_total (toLex x) (toLex y)⟩
instance : Std.Antisymm (lexLE (X:=X)) :=
  ⟨fun _ _ h g => congrArg ofLex (le_antisymm h g)⟩
instance : IsTrans (X × Bool) lexLE := ⟨fun _ _ _ h g => le_trans h g⟩

def order (s : Bag X) : Sample X := s.sort lexLE
@[simp] theorem orderedSet (s : Bag X) : (order s).toFinset = s := Finset.sort_toFinset _ _
@[simp] theorem orderedLen (s : Bag X) : (order s).length = s.card := Finset.length_sort _
@[simp] theorem orderedMem {s : Bag X} {a : X × Bool} : a ∈ order s ↔ a ∈ s :=
  Finset.mem_sort _

theorem orderedSub {u s : Bag X} (h : u ⊆ s) : (order u).Sublist (order s) := by
  let v := (order s).filter (fun a => decide (a ∈ u))
  have hv : v.Sublist (order s) := List.filter_sublist
  have he : v.toFinset = u := by
    ext a
    simp [v, and_iff_right_of_imp (fun ha => h ha)]
  have hs : List.Pairwise lexLE v := List.Pairwise.sublist hv (Finset.pairwise_sort s lexLE)
  have hn : v.Nodup := (Finset.sort_nodup s lexLE).sublist hv
  have eq : order u = v := by rw [←he]; exact (List.toFinset_sort _ hn).mpr hs
  rwa [eq]

theorem reOrder {u : Sample X} {s : Bag X} (h : u.Sublist (order s)) :
    order u.toFinset = u :=
  (List.toFinset_sort _ ((Finset.sort_nodup s lexLE).sublist h)).mpr
    (List.Pairwise.sublist h (Finset.pairwise_sort s lexLE))

def Correct (g : X → Bool) (s : Bag X) := ∀ a ∈ s, g a.1 = a.2

theorem sortedOfFits {s : Bag X} {g} (h : Correct g s) : Sorted (order s) := by
  have ho : List.Pairwise lexLE (order s) := Finset.pairwise_sort _ _
  have hn : List.Pairwise (fun x y => x ≠ y) (order s) := Finset.sort_nodup _ _
  apply (ho.and hn).imp_of_mem
  intro a c ha hc hp
  rcases Prod.Lex.le_iff.mp hp.1 with hh | ⟨hh,_⟩
  · exact hh
  · change a.1 = c.1 at hh
    exact (hp.2 (Prod.ext hh ((h a (orderedMem.mp ha)).symm.trans
      ((congrArg g hh).trans (h c (orderedMem.mp hc)))))).elim

theorem asList {s : Sample X} {g : X → Bool} : Correct g s.toFinset ↔ Fits g s := by
  simp [Correct,Fits]

theorem unordered {A : Type} [Fintype A] {k b : ℕ} (ha : Fintype.card A ≤ 2^b)
    (hpos : 0 < k+b) (Q : Bag X → Prop) (a : Bag X → ℕ)
    (d : Bag X → X → Bool) (D : Bag X → A → X → Bool)
    (first : ∀ s, Q s → ∃ u : Bag X, u ⊆ s ∧ u.card = a s ∧
      (u = s ∨ u.card % 4 = 3) ∧ Correct (d u) s)
    (second : ∀ s, Q s → ∃ t : Bag X, t ⊆ s ∧ t.card ≤ k ∧
      ∃ j : A, Correct (D t j) s) :
    2*Threshold k b ≤ 9*k+3*b+3 ∧
    ∃ (E : Bag X → Bag X) (R : Bag X → X → Bool), ∀ s, Q s →
      E s ⊆ s ∧ (E s).card ≤ min s.card (min (a s) (2*Threshold k b)) ∧
      Correct (R (E s)) s := by
  let P := fun s : Sample X => Q s.toFinset ∧ order s.toFinset = s
  obtain ⟨hnum,E,R,hscheme⟩ := simultaneous ha hpos P
    (fun s => a s.toFinset) (fun u => d u.toFinset) (fun t => D t.toFinset)
    (by
      intro s h
      obtain ⟨u,hu,hl,hm,hc⟩ := first _ h.1
      have hsub := orderedSub hu
      rw [h.2] at hsub
      refine ⟨order u,hsub,by simpa using hl,?_,?_⟩
      · rcases hm with eq | e
        · exact Or.inl (eq ▸ h.2)
        · exact Or.inr (by simpa using e)
      · simpa only [orderedSet] using (asList.mp hc))
    (by
      intro s h
      obtain ⟨t,ht,hl,j,hc⟩ := second _ h.1
      have hsub := orderedSub ht
      rw [h.2] at hsub
      refine ⟨order t,hsub,by simpa using hl,j,?_⟩
      simpa only [orderedSet] using (asList.mp hc))
  refine ⟨hnum,fun s => (E (order s)).toFinset,fun v => R (order v),?_⟩
  intro s h
  obtain ⟨u,_,_,_,hf⟩ := first s h
  obtain ⟨hv,hl,hr⟩ := hscheme (order s) (by simp [P,h]) (sortedOfFits hf)
  have he := reOrder hv
  refine ⟨?_,?_,?_⟩
  · intro y hy
    exact orderedMem.mp (hv.subset (List.mem_toFinset.mp hy))
  · have hh := congrArg List.length he
    rw [orderedLen] at hh
    simpa only [hh,orderedLen,orderedSet] using hl
  · simpa only [orderedSet,he] using (asList.mpr hr)

end TwoKeys

-- SampleCompressionUpstreamAdapter
namespace SampleCompression.FiniteTransport

open SampleCompression.SideInformation
universe u

theorem fin_bit_elimination : FinBitElimination := by
  classical
  intro n H k b hpos hs
  obtain ⟨e,d,he⟩ := hs
  let Q : Sample (Fin n) → Prop := Realizable H
  let firstDecoder (s : Sample (Fin n)) (x : Fin n) : Bool := decide ((x,true) ∈ s)
  let D (t : Sample (Fin n)) (j : Fin (2^b)) : Fin n → Bool := d (t,j)
  have first : ∀ s, Q s → ∃ a : Sample (Fin n),
      a ⊆ s ∧ a.card = s.card ∧ (a = s ∨ a.card % 4 = 3) ∧
        TwoKeys.Correct (firstDecoder a) s := by
    intro s hr
    refine ⟨s,Finset.Subset.rfl,rfl,Or.inl rfl,?_⟩
    obtain ⟨f,_,hf⟩ := hr
    rintro ⟨x,y⟩ hp
    cases y
    · simp only [firstDecoder,decide_eq_false_iff_not]
      intro ht
      have hc := (hf x false hp).symm.trans (hf x true ht)
      contradiction
    · simp [firstDecoder,hp]
  have second : ∀ s, Q s → ∃ t : Sample (Fin n), t ⊆ s ∧ t.card ≤ k ∧
      ∃ j : Fin (2^b), TwoKeys.Correct (D t j) s := by
    intro s hr
    obtain ⟨hsub,hcard,hfit⟩ := he s hr
    refine ⟨(e s).1,hsub,hcard,(e s).2,?_⟩
    rintro ⟨x,y⟩ hp
    simpa [D] using hfit x y hp
  obtain ⟨hnum,E,R,hER⟩ :=
    TwoKeys.unordered (X := Fin n) (A := Fin (2^b)) (k := k) (b := b)
      (by simp) hpos Q (fun s => s.card) firstDecoder D first second
  refine ⟨E,R,?_⟩
  intro s hs
  obtain ⟨hsub,hcard,hfit⟩ := hER s hs
  refine ⟨hsub,hcard.trans ((min_le_right _ _).trans ((min_le_right _ _).trans hnum)),?_⟩
  intro x y hp
  exact hfit (x,y) hp

theorem bit_elimination : BitElimination.{u} :=
  bitElimination_of_fin fin_bit_elimination

end SampleCompression.FiniteTransport

-- SampleCompressionAdaptivePool
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial SampleCompression.SideInformation
universe u
variable {X : Type u}

def AdaptiveCover (H G : Set (X → Bool)) (r : ℕ) : Prop :=
  ∀ S, Realizable H S → ∃ g ∈ G, (deviations g S).card ≤ r

def SmallSeedPool (H : Set (X → Bool)) (r t : ℕ) : Prop :=
  ∃ pool : Sample X → Finset (X → Bool),
    (∀ K, K.card ≤ r → (pool K).card ≤ 2^t) ∧
    ∀ S, Realizable H S → ∃ K : Sample X,
      K ⊆ S ∧ K.card ≤ r ∧ ∃ g ∈ pool K, Fits g S

lemma override_fits [DecidableEq X] {H : Set (X → Bool)} {S K : Sample X} {g : X → Bool}
    (hr : Realizable H S) (hKS : K ⊆ S) (hg : Fits g (S \ K)) :
    Fits (writeKey g K) S := by
  classical
  obtain ⟨f,_,hf⟩ := hr
  intro x y hy
  have hc : ∀ b, (x,b) ∈ K → b = y := fun b hb =>
    (hf x b (hKS hb)).symm.trans (hf x y hy)
  by_cases hk : (x,y) ∈ K
  · cases y
    · have hn : (x,true) ∉ K := fun ht => by have := hc true ht; contradiction
      simp [writeKey,hn,hk]
    · simp [writeKey,hk]
  · have hn : ∀ b, (x,b) ∉ K := fun b hb => hk (hc b hb ▸ hb)
    have hh := hg x y (Finset.mem_sdiff.mpr ⟨hy,hk⟩)
    simpa [writeKey,hn true,hn false] using hh

theorem small_pool_of_adaptive_cover {H G : Set (X → Bool)} {r k : ℕ}
    (hcover : AdaptiveCover H G r) (hcomp : Compressible G k) :
    SmallSeedPool H (r+k) (r+k) := by
  classical
  obtain ⟨enc,dec,hok⟩ := hcomp
  let pool (K : Sample X) := K.powerset.image (fun A => writeKey (dec A) K)
  refine ⟨pool,?_,?_⟩
  · intro K hK
    calc
      (pool K).card ≤ K.powerset.card := Finset.card_image_le
      _ = 2^K.card := Finset.card_powerset _
      _ ≤ 2^(r+k) := Nat.pow_le_pow_right (by decide) hK
  · intro S hS
    obtain ⟨g,hg,hr⟩ := hcover S hS
    let E := deviations g S
    let T := S \ E
    have hreal : Realizable G T := by
      refine ⟨g,hg,?_⟩
      intro x b hb
      obtain ⟨hbS,hbE⟩ := Finset.mem_sdiff.mp hb
      by_contra hne
      exact hbE (Finset.mem_filter.mpr ⟨hbS,Ne.symm hne⟩)
    let Q := enc T
    obtain ⟨hQsub,hQcard,hQfit⟩ := hok T hreal
    let K := E ∪ Q
    have hES : E ⊆ S := Finset.filter_subset _ _
    have hQS : Q ⊆ S := hQsub.trans Finset.sdiff_subset
    have hKS : K ⊆ S := Finset.union_subset hES hQS
    have hKcard : K.card ≤ r+k :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add hr hQcard)
    have hfit : Fits (dec Q) (S \ K) := by
      intro x b hb
      obtain ⟨hbS,hbK⟩ := Finset.mem_sdiff.mp hb
      exact hQfit x b (Finset.mem_sdiff.mpr ⟨hbS,fun he => hbK (Finset.mem_union_left _ he)⟩)
    refine ⟨K,hKS,hKcard,writeKey (dec Q) K,?_,override_fits hS hKS hfit⟩
    exact Finset.mem_image.mpr ⟨Q,Finset.mem_powerset.mpr Finset.subset_union_right,rfl⟩

theorem uniform_mass_of_small_pool {H : Set (X → Bool)} {r t : ℕ}
    (h : SmallSeedPool H r t) : UniformSeedMass H r t := by
  classical
  obtain ⟨pool,hcard,hfit⟩ := h
  refine ⟨pool,?_⟩
  intro S hs
  obtain ⟨K,hKS,hKr,g,hg,hgf⟩ := hfit S hs
  have hp : 0 < (versions (pool K) S).card :=
    Finset.card_pos.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,hgf⟩⟩
  exact ⟨K,hKS,hKr,hp,(hcard K hKr).trans (by
    have hh := Nat.mul_le_mul_left (2^t) hp
    simpa using hh)⟩

theorem side_of_small_pool {H : Set (X → Bool)} {r t : ℕ}
    (h : SmallSeedPool H r t) : SideCompressible H r t := by
  classical
  obtain ⟨pool,hcard,hfit⟩ := h
  let rank (K : Sample X) (hk : K.card ≤ r) : ↥(pool K) ↪ Fin (2^t) :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
      simpa only [Fintype.card_coe] using hcard K hk))
  let read (p : Sample X × Fin (2^t)) : X → Bool :=
    if hk : p.1.card ≤ r then
      if he : ∃ g : ↥(pool p.1), rank p.1 hk g = p.2 then
        (Classical.choose he).val
      else fun _ => false
    else fun _ => false
  have hp : ∀ S, Realizable H S → ∃ K j, K ⊆ S ∧ K.card ≤ r ∧ Fits (read (K,j)) S := by
    intro S hs
    obtain ⟨K,hKS,hKr,g,hg,hgf⟩ := hfit S hs
    let w : ↥(pool K) := ⟨g,hg⟩
    let j := rank K hKr w
    refine ⟨K,j,hKS,hKr,?_⟩
    have he : ∃ g : ↥(pool K), rank K hKr g = j := ⟨w,rfl⟩
    have hw : Classical.choose he = w :=
      (rank K hKr).injective (Classical.choose_spec he)
    simpa only [read,dite_eq_left hKr,dite_eq_left he,hw,w] using hgf
  let enc (S : Sample X) : Sample X × Fin (2^t) :=
    if hs : Realizable H S then
      (Classical.choose (hp S hs),Classical.choose (Classical.choose_spec (hp S hs)))
    else (∅,⟨0,Nat.pow_pos (by decide)⟩)
  refine ⟨enc,read,?_⟩
  intro S hs
  simpa only [enc,dite_eq_left hs] using
    Classical.choose_spec (Classical.choose_spec (hp S hs))

theorem compressible_of_adaptive_cover {H G : Set (X → Bool)} {r k : ℕ}
    (hcover : AdaptiveCover H G r) (hcomp : Compressible G k) :
    Compressible H (12*(r+k)+3) := by
  have hs := side_of_small_pool (small_pool_of_adaptive_cover hcover hcomp)
  have hc := eliminate_all SampleCompression.FiniteTransport.bit_elimination hs
  exact compressible_mono hc (by omega)

end SampleCompression.SeedResearch

-- SampleCompressionVCOne
namespace SampleCompression.VCOne

universe u v
variable {X : Type u} {H : Set (X → Bool)}

def flips (H : Set (X → Bool)) (base : X → Bool) (x : X) :
    Set (X → Bool) := {g | g ∈ H ∧ g x ≠ base x}

lemma bool_other (a b c : Bool) (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma comparable (hd : VCAtMost H 1) {base g : X → Bool}
    (hb : base ∈ H) (hg : g ∈ H) {x y : X}
    (hx : g x ≠ base x) (hy : g y ≠ base y) :
    flips H base x ⊆ flips H base y ∨ flips H base y ⊆ flips H base x := by
  classical
  by_contra hn
  have h₁ : ¬ flips H base x ⊆ flips H base y := fun h => hn (Or.inl h)
  have h₂ : ¬ flips H base y ⊆ flips H base x := fun h => hn (Or.inr h)
  obtain ⟨f, hf, hfy⟩ := Set.not_subset.mp h₁
  obtain ⟨j, hj, hjx⟩ := Set.not_subset.mp h₂
  have hfH : f ∈ H := hf.1
  have hjH : j ∈ H := hj.1
  have hfY : f y = base y := by
    by_contra h
    exact hfy ⟨hfH, h⟩
  have hjX : j x = base x := by
    by_contra h
    exact hjx ⟨hjH, h⟩
  have hne : x ≠ y := by
    intro he
    subst y
    exact h₁ (fun _ h => h)
  have fitPair (b : X → Bool) (w : X → Bool)
      (wx : w x = b x) (wy : w y = b y) :
      ∀ z ∈ ({x,y} : Finset X), w z = b z := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact wx
    · exact wy
  have hs : Shatters H {x,y} := by
    intro b
    by_cases bx : b x = base x
    · by_cases by' : b y = base y
      · exact ⟨base, hb, fitPair b base bx.symm by'.symm⟩
      · exact ⟨j, hjH, fitPair b j (hjX.trans bx.symm) (bool_other _ _ _ hj.2 by')⟩
    · by_cases by' : b y = base y
      · exact ⟨f, hfH, fitPair b f (bool_other _ _ _ hf.2 bx) (hfY.trans by'.symm)⟩
      · exact ⟨g, hg, fitPair b g (bool_other _ _ _ hx bx) (bool_other _ _ _ hy by')⟩
  have h := hd {x,y} hs
  simp [hne] at h

lemma least_of_finite_chain {α : Type u} {β : Type v} (s : Finset α)
    (A : α → Set β) (hn : s.Nonempty)
    (hc : ∀ p ∈ s, ∀ q ∈ s, A p ⊆ A q ∨ A q ⊆ A p) :
    ∃ p ∈ s, ∀ q ∈ s, A p ⊆ A q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hn
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨p,hp,hm⟩ := ih hs (fun q hq r hr => hc q (Finset.mem_insert_of_mem hq) r (Finset.mem_insert_of_mem hr))
      rcases hc a (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp) with hap | hpa
      · refine ⟨a,Finset.mem_insert_self _ _, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact fun _ h => h
        · exact fun _ h => hm q hq (hap h)
      · refine ⟨p,Finset.mem_insert_of_mem hp, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hpa
        · exact hm q hq
    · refine ⟨a,Finset.mem_insert_self _ _, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact fun _ h => h
      · exact (hs ⟨q,hq⟩).elim

theorem compress_one (hd : VCAtMost H 1) : Compressible H 1 := by
  classical
  by_cases hex : ∃ base, base ∈ H
  · obtain ⟨base, hb⟩ := hex
    let A := flips H base
    let Key (S : Sample X) (p : X × Bool) : Prop :=
      p ∈ S ∧ p.2 ≠ base p.1 ∧ ∀ q ∈ S, q.2 ≠ base q.1 → A p.1 ⊆ A q.1
    let enc (S : Sample X) : Sample X :=
      if h : ∃ p, Key S p then {Classical.choose h} else ∅
    let dec (U : Sample X) (x : X) : Bool :=
      if ∃ p ∈ U, A p.1 ⊆ A x then !base x else base x
    refine ⟨enc, dec, ?_⟩
    rintro S ⟨g,hg,hfit⟩
    have getKey : (∃ q ∈ S, q.2 ≠ base q.1) → ∃ p, Key S p := by
      intro hq
      let P := S.filter fun p => p.2 ≠ base p.1
      have hn : P.Nonempty := by
        obtain ⟨q,hq,hbq⟩ := hq
        exact ⟨q,Finset.mem_filter.mpr ⟨hq,hbq⟩⟩
      have chain : ∀ p ∈ P, ∀ q ∈ P, A p.1 ⊆ A q.1 ∨ A q.1 ⊆ A p.1 := by
        intro p hp q hq
        have hp' := Finset.mem_filter.mp hp
        have hq' := Finset.mem_filter.mp hq
        exact comparable hd hb hg
          ((hfit p.1 p.2 hp'.1) ▸ hp'.2)
          ((hfit q.1 q.2 hq'.1) ▸ hq'.2)
      obtain ⟨p,hp,hm⟩ := least_of_finite_chain P (fun p => A p.1) hn chain
      exact ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2,
        fun q hq hdq => hm q (Finset.mem_filter.mpr ⟨hq,hdq⟩)⟩
    by_cases hk : ∃ p, Key S p
    · let p := Classical.choose hk
      have hp : Key S p := Classical.choose_spec hk
      have he : enc S = {p} := by simp only [enc,dite_eq_left hk,p]
      refine ⟨?_,?_,?_⟩
      · rw [he]
        exact Finset.singleton_subset_iff.mpr hp.1
      · rw [he,Finset.card_singleton]
      · intro x y hxy
        rw [he]
        by_cases hne : y ≠ base x
        · have hsub := hp.2.2 (x,y) hxy hne
          have htest : ∃ q ∈ ({p} : Sample X), A q.1 ⊆ A x :=
            ⟨p,Finset.mem_singleton_self p,hsub⟩
          simp only [dec,ite_eq_left htest]
          cases hbx : base x <;> cases y <;> simp_all
        · have htest : ¬ ∃ q ∈ ({p} : Sample X), A q.1 ⊆ A x := by
            rintro ⟨q,hq,hsub⟩
            have hqp := Finset.mem_singleton.mp hq
            subst q
            have hpFlip : g ∈ A p.1 := ⟨hg, (hfit p.1 p.2 hp.1) ▸ hp.2.1⟩
            exact (hsub hpFlip).2 ((hfit x y hxy).trans (not_ne_iff.mp hne))
          simp only [dec,ite_eq_right htest,not_ne_iff.mp hne]
    · have he : enc S = ∅ := by simp only [enc,dite_eq_right hk]
      refine ⟨by rw [he]; exact Finset.empty_subset _, by simp [he], ?_⟩
      intro x y hxy
      have hh : ¬ y ≠ base x := fun h => hk (getKey ⟨(x,y),hxy,h⟩)
      change dec (enc S) x = y
      rw [he]
      simpa [dec] using (not_ne_iff.mp hh).symm
  · refine ⟨fun _ => ∅, fun _ _ => false, ?_⟩
    rintro S ⟨g,hg,_⟩
    exact (hex ⟨g,hg⟩).elim

end SampleCompression.VCOne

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

-- SampleCompressionHalvingFinite
namespace SampleCompression.DimensionHalving
open SampleCompression.SideInformation
open SampleCompression.Compactness
universe u
variable {X : Type u}

def FiniteHalving : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    1 < d → VCAtMost H d → ReduceBySeed H (A*d) (d/2)

theorem local_halving_side_budget (A : ℕ)
    (hA : ∀ (G : Set (X → Bool)) (d : ℕ),
      1 < d → VCAtMost G d → ReduceBySeed G (A*d) (d/2))
    (d : ℕ) (H : Set (X → Bool)) (hd : VCAtMost H d) :
    SideCompressible H (2*(A+1)*d) (8*(A+1)*d) := by
  let a := A+1
  have main : ∀ (n : ℕ) (G : Set (X → Bool)), VCAtMost G n →
      SideCompressible G (2*a*n) (8*a*n) := by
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
      obtain ⟨pool,hvc,hseed⟩ := hA G d htwo hg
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
  exact main d H hd

theorem linear_of_finite_halving (hh : FiniteHalving.{u}) (hbits : BitElimination.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨A,hA⟩ := hh
  apply linear_iff_finite.mpr
  refine ⟨42*(A+1)+3,?_⟩
  intro X hX H d hd
  by_cases hz : d=0
  · subst d
    simpa only [Nat.mul_zero] using compress_zero hd
  let a := A+1
  have hs := local_halving_side_budget A (hA X hX) d H hd
  have ht := eliminate_all hbits hs
  apply compressible_mono ht
  have hh : 1 ≤ d := by omega
  calc
    9*(2*(A+1)*d)+3*(8*(A+1)*d)+3 = 42*a*d+3 := by dsimp [a]; ring
    _ ≤ 42*a*d+3*d := by omega
    _ = (42*(A+1)+3)*d := by dsimp [a]; ring

theorem finite_halving_of_linear (h : LinearSampleCompression.{u}) :
    FiniteHalving.{u} := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro X _ H d _ hd
  obtain ⟨enc,dec,hok⟩ := hC X H d hd
  refine ⟨fun K => {dec K}, ?_,?_⟩
  · intro K A hA
    exact (singleton_vc_zero (dec K) A hA).trans (Nat.zero_le _)
  · intro S hs
    obtain ⟨hsub,hcard,hfit⟩ := hok S hs
    exact ⟨enc S,hsub,hcard,dec (enc S),rfl,hfit⟩

theorem linear_iff_finite_halving (hbits : BitElimination.{u}) :
    LinearSampleCompression.{u} ↔ FiniteHalving.{u} :=
  ⟨finite_halving_of_linear,fun h => linear_of_finite_halving h hbits⟩

end SampleCompression.DimensionHalving

-- SampleCompressionHalvingRemainder
namespace SampleCompression.DimensionHalving
open SampleCompression.SideInformation
open SampleCompression.SeedResearch
open SampleCompression.Compactness
universe u
variable {X : Type u}

noncomputable def singleMarkedRank (U : Sample X) (k b : ℕ) (hU : U.card ≤ k) :
    (↥U.powerset × Fin (2^b)) ↪ Fin (2^(k+b)) := by
  classical
  have he : Fintype.card (↥U.powerset × Fin (2^b)) ≤ 2^(k+b) := by
    rw [Fintype.card_prod,Fintype.card_coe,Finset.card_powerset,Fintype.card_fin,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hU b)
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb he)

local instance singleMarkedNonempty (U : Sample X) (b : ℕ) :
    Nonempty (↥U.powerset × Fin (2^b)) :=
  ⟨(⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩,⟨0,Nat.pow_pos (by decide)⟩)⟩

theorem compose_remainder_side {H : Set (X → Bool)} {r k b : ℕ}
    (pool : Sample X → Set (X → Bool))
    (hseed : ∀ S, Realizable H S →
      ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧ Realizable (pool K) S)
    (hpool : ∀ K, SideCompressible (pool K) k b) :
    SideCompressible H (r+k) (r+k+b) := by
  classical
  choose enc dec hok using hpool
  let seed (S : Sample X) : Sample X :=
    if hS : Realizable H S then Classical.choose (hseed S hS) else ∅
  let make (S : Sample X) : Sample X × Fin (2^(r+k+b)) :=
    let K := seed S
    let Q := enc K (S \ K)
    let U := K ∪ Q.1
    if hU : U.card ≤ r+k then
      (U,singleMarkedRank U (r+k) b hU
        (⟨K,Finset.mem_powerset.mpr Finset.subset_union_left⟩,Q.2))
    else (∅,⟨0,Nat.pow_pos (by decide)⟩)
  let read (Z : Sample X × Fin (2^(r+k+b))) : X → Bool :=
    if hU : Z.1.card ≤ r+k then
      let P := Function.invFun (singleMarkedRank Z.1 (r+k) b hU) Z.2
      writeKey (dec P.1.val (Z.1 \ P.1.val,P.2)) P.1.val
    else fun _ => false
  refine ⟨make,read,?_⟩
  intro S hS
  let K := seed S
  let Q := enc K (S \ K)
  let U := K ∪ Q.1
  have hK : K ⊆ S ∧ K.card ≤ r ∧ Realizable (pool K) S := by
    simpa only [K,seed,dite_eq_left hS] using Classical.choose_spec (hseed S hS)
  obtain ⟨g,hg,hgfit⟩ := hK.2.2
  have hrem : Realizable (pool K) (S \ K) :=
    ⟨g,hg,fun x y hxy => hgfit x y (Finset.mem_sdiff.mp hxy).1⟩
  obtain ⟨hqsub,hqcard,hqfit⟩ := hok K (S \ K) hrem
  have hU : U.card ≤ r+k :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hK.2.1 hqcard)
  have hdiff : U \ K = Q.1 := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpU,hpK⟩ := Finset.mem_sdiff.mp hp
      exact (Finset.mem_union.mp hpU).resolve_left hpK
    · intro hp
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hp,(Finset.mem_sdiff.mp (hqsub hp)).2⟩
  let p : ↥U.powerset × Fin (2^b) :=
    (⟨K,Finset.mem_powerset.mpr Finset.subset_union_left⟩,Q.2)
  have hm : make S = (U,singleMarkedRank U (r+k) b hU p) := by
    simp [make,K,Q,U,p,hU]
  have hread : read (make S) = writeKey (dec K Q) K := by
    rw [hm]
    dsimp only [read]
    rw [dite_eq_left hU]
    rw [Function.leftInverse_invFun (singleMarkedRank U (r+k) b hU).injective p]
    change writeKey (dec K (U \ K,Q.2)) K = _
    rw [hdiff]
  rw [hm]
  refine ⟨Finset.union_subset hK.1 (hqsub.trans Finset.sdiff_subset),hU,?_⟩
  rw [← hm,hread]
  exact override_fits hS hK.1 hqfit

theorem local_halving_remainder_budget (A : ℕ)
    (hA : ∀ (G : Set (X → Bool)) (d : ℕ),
      1 < d → VCAtMost G d → ReduceBySeed G (A*d) (d/2))
    (d : ℕ) (H : Set (X → Bool)) (hd : VCAtMost H d) :
    SideCompressible H (2*(A+1)*d) (4*(A+1)*d) := by
  let a := A+1
  have main : ∀ (n : ℕ) (G : Set (X → Bool)), VCAtMost G n →
      SideCompressible G (2*a*n) (4*a*n) := by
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
      obtain ⟨pool,hvc,hseed⟩ := hA G d htwo hg
      have hpool : ∀ K, SideCompressible (pool K) (2*a*(d/2)) (4*a*(d/2)) :=
        fun K => ih (d/2) hlt (pool K) (hvc K)
      have hs := compose_remainder_side pool hseed hpool
      have hhalf : 2*(d/2) ≤ d := by omega
      have ha : A ≤ a := by simp [a]
      have hr : A*d ≤ a*d := Nat.mul_le_mul_right d ha
      have hk : 2*a*(d/2) ≤ a*d := calc
        2*a*(d/2) = a*(2*(d/2)) := by ring
        _ ≤ a*d := Nat.mul_le_mul_left a hhalf
      have hsum : A*d+2*a*(d/2) ≤ 2*a*d := calc
        _ ≤ a*d+a*d := Nat.add_le_add hr hk
        _ = _ := by ring
      have hb : 4*a*(d/2) ≤ 2*a*d := calc
        4*a*(d/2) = (2*a)*(2*(d/2)) := by ring
        _ ≤ (2*a)*d := Nat.mul_le_mul_left (2*a) hhalf
      have hbits : A*d+2*a*(d/2)+4*a*(d/2) ≤ 4*a*d := calc
        _ ≤ 2*a*d+2*a*d := Nat.add_le_add hsum hb
        _ = _ := by ring
      exact side_mono hs hsum hbits
  exact main d H hd

theorem linear_of_finite_halving_remainder (hh : FiniteHalving.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨A,hA⟩ := hh
  apply linear_iff_finite.mpr
  refine ⟨30*(A+1)+3,?_⟩
  intro X hX H d hd
  by_cases hz : d=0
  · subst d
    simpa only [Nat.mul_zero] using compress_zero hd
  let a := A+1
  have hs := local_halving_remainder_budget A (hA X hX) d H hd
  have ht := eliminate_all SampleCompression.FiniteTransport.bit_elimination hs
  apply compressible_mono ht
  have hh : 1 ≤ d := by omega
  calc
    9*(2*(A+1)*d)+3*(4*(A+1)*d)+3 = 30*a*d+3 := by dsimp [a]; ring
    _ ≤ 30*a*d+3*d := by omega
    _ = (30*(A+1)+3)*d := by dsimp [a]; ring

theorem linear_iff_finite_halving_verified :
    LinearSampleCompression.{u} ↔ FiniteHalving.{u} :=
  ⟨finite_halving_of_linear,linear_of_finite_halving_remainder⟩

end SampleCompression.DimensionHalving

theorem Conjectures.SampleCompression.HalvingEquivalence :
  (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let comp (X : Type) (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ (enc : Finset (X × Bool) → Finset (X × Bool)) (dec : Finset (X × Bool) → X → Bool),
      ∀ S, real X H S → enc S ⊆ S ∧ (enc S).card ≤ k ∧
        ∀ x b, (x,b) ∈ S → dec (enc S) x = b
  exact (∃ C : ℕ, ∀ (X : Type) (H : Set (X → Bool)) (d : ℕ),
    vc X H d → comp X H (C*d)) ↔
    (∃ A : ℕ, ∀ (X : Type), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
      1 < d → vc X H d →
      ∃ pool : Finset (X × Bool) → Set (X → Bool),
        (∀ K, vc X (pool K) (d/2)) ∧
        (∀ S, real X H S → ∃ K : Finset (X × Bool),
          K ⊆ S ∧ K.card ≤ A*d ∧ real X (pool K) S))) := by
  exact SampleCompression.DimensionHalving.linear_iff_finite_halving_verified.{0}
