import Mathlib
import Conjectures.SampleCompression.PrescribedOpponentMinimum
import Conjectures.SampleCompression.SubquadraticDeficitEquivalence
import Conjectures.SampleCompression.ClassSizeCapacityBound

/-!
S1e. Each of the two opponent branches is equivalent to S1 on its own.
The target is a conjunction of three biconditionals.

Inputs on the Goldbach sample-compression desk:
* Carl (carl-joseph-lee), PrescribedOpponentMinimum, sub_984afd6ca8804f95dac700437a85bcb7
* 百合园, SubquadraticDeficitEquivalence, sub_87ae951b4b209bc3f8ad4764b183aa67
* 百合园, ClassSizeCapacityBound, sub_431bc98e5c6b004e9e8171c49b6172ae

Use Carl's table identities and padding estimates at n = floor(N/4).
The minimum may be prescribed independently of the old family. We take
1 for S1c and 2 for S1d. No open statement is an assumption.
-/

namespace SC19Opponent

/-- L-sample-compression-subquadratic-uniform-capacity -/
def S1 : Prop := by
  classical
  let Smp (X : Type) := Finset (X × Bool)
  let ClassB (X : Type) := Set (X → Bool)
  let VC {X : Type} (H : ClassB X) (d : ℕ) :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let works {X : Type} (f : X → Bool) (S : Smp X) :=
    ∀ x y, (x,y) ∈ S → f x = y
  let real {X : Type} (H : ClassB X) (S : Smp X) := ∃ h ∈ H, works h S
  let Test {X : Type} (F : Finset (Smp X)) (k : ℕ) (w : Smp X → ℕ) : Prop :=
    ∃ g : Smp X → X → Bool,
      (∑ S ∈ F, w S) ≤ ∑ S ∈ F, ∑ T ∈ S.powerset,
        if T.card ≤ k ∧ works (g T) S then w S else 0
  let Uniform {X : Type} (H : ClassB X) (k : ℕ) :=
    ∀ F : Finset (Smp X), (∀ S ∈ F, real H S) → Test F k (fun _ => 1)
  let Cost := ℕ → ℕ → ℕ → Prop
  let Rule := ∀ {X : Type}, ClassB X → ℕ → Prop
  let savedLog : Cost := fun A d k => k * (1 + Nat.log 2 d) ≤ A*d*d
  let Reach (c : Cost) (P : Rule) (A d : ℕ) {X : Type} (H : ClassB X) :=
    ∃ k, c A d k ∧ P H k
  let Bound (c : Cost) (P : Rule) :=
    ∃ A : ℕ, ∀ (X : Type) [Fintype X] (H : ClassB X) (d : ℕ),
      0 < d → VC H d → Reach c P A d H
  exact Bound savedLog (@Uniform)

/-- L-sample-compression-subquadratic-unique-opponent -/
def S1c : Prop := by
  classical
  let Sample (X : Type) := Finset (X × Bool)
  let Family (X : Type) := Finset (Sample X)
  let fits {X : Type} (f : X → Bool) (S : Sample X) : Prop :=
    ∀ x y, (x,y) ∈ S → f x = y
  let vc {X : Type} (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let valid {X : Type} (H : Set (X → Bool)) (m : ℕ) (S : Sample X) : Prop :=
    (∃ h ∈ H, fits h S) ∧ S.card = m
  let keys (X : Type) [Fintype X] (k : ℕ) := (Finset.univ : Sample X).powersetCard k
  let wins {X : Type} (F : Family X) (T : Sample X) (f : X → Bool) :=
    F.filter fun S => T ⊆ S ∧ fits f S
  let cap {X : Type} [Fintype X] (F : Family X) (T : Sample X) :=
    Finset.univ.sup fun f : X → Bool => (wins F T f).card
  let total {X : Type} [Fintype X] (F : Family X) (k : ℕ) := ∑ T ∈ keys X k, cap F T
  let deficit {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop := total F k < F.card
  let Core {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop :=
    (∀ S ∈ F, ∃ h, fits h S) ∧ deficit F k ∧ ∀ G ⊂ F, G.card ≤ total G k
  let conflict {X : Type} (S R : Sample X) : Prop :=
    ∃ x a b, (x,a) ∈ S ∧ (x,b) ∈ R ∧ a ≠ b
  let AllMultiple {X : Type} (F : Family X) (k : ℕ) : Prop :=
    ∀ S ∈ F, ∀ T ∈ S.powersetCard k, 2 ≤ (F.filter fun R => T ⊆ R ∧ conflict S R).card
  let size {X : Type} [Fintype X] (H : Set (X → Bool)) : ℕ :=
    (Finset.univ.filter fun f : X → Bool => f ∈ H).card
  exact
    ∃ A : ℕ, 0 < A ∧
    ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d n m : ℕ) (F : Family X),
      0 < d → A*d*d ≤ n*(1 + Nat.log 2 d) → 2*(3*n) ≤ m → vc H d →
      (∀ Q ∈ F, valid H m Q) → m.choose (3*n) < size H →
      Core F (3*n) → AllMultiple F (3*n)

/-- L-sample-compression-subquadratic-multiple-opponents -/
def S1d : Prop := by
  classical
  let Sample (X : Type) := Finset (X × Bool)
  let Family (X : Type) := Finset (Sample X)
  let fits {X : Type} (f : X → Bool) (S : Sample X) : Prop :=
    ∀ x y, (x,y) ∈ S → f x = y
  let vc {X : Type} (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let valid {X : Type} (H : Set (X → Bool)) (m : ℕ) (S : Sample X) : Prop :=
    (∃ h ∈ H, fits h S) ∧ S.card = m
  let keys (X : Type) [Fintype X] (k : ℕ) := (Finset.univ : Sample X).powersetCard k
  let wins {X : Type} (F : Family X) (T : Sample X) (f : X → Bool) :=
    F.filter fun S => T ⊆ S ∧ fits f S
  let cap {X : Type} [Fintype X] (F : Family X) (T : Sample X) :=
    Finset.univ.sup fun f : X → Bool => (wins F T f).card
  let total {X : Type} [Fintype X] (F : Family X) (k : ℕ) := ∑ T ∈ keys X k, cap F T
  let deficit {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop := total F k < F.card
  let Core {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop :=
    (∀ S ∈ F, ∃ h, fits h S) ∧ deficit F k ∧ ∀ G ⊂ F, G.card ≤ total G k
  let conflict {X : Type} (S R : Sample X) : Prop :=
    ∃ x a b, (x,a) ∈ S ∧ (x,b) ∈ R ∧ a ≠ b
  let AllMultiple {X : Type} (F : Family X) (k : ℕ) : Prop :=
    ∀ S ∈ F, ∀ T ∈ S.powersetCard k, 2 ≤ (F.filter fun R => T ⊆ R ∧ conflict S R).card
  let size {X : Type} [Fintype X] (H : Set (X → Bool)) : ℕ :=
    (Finset.univ.filter fun f : X → Bool => f ∈ H).card
  exact
    ∃ A : ℕ, 0 < A ∧
    ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d n m : ℕ) (F : Family X),
      0 < d → A*d*d ≤ n*(1 + Nat.log 2 d) → 2*(3*n) ≤ m → vc H d →
      (∀ Q ∈ F, valid H m Q) → m.choose (3*n) < size H →
      Core F (3*n) → AllMultiple F (3*n) → False

end SC19Opponent

namespace SC19Opponent
open ExactOpponent Finset
open scoped Classical
noncomputable section

/-- Replacing N by ⌊N/4⌋ preserves the gate A and leaves room for B. -/
theorem scale {A B d N : ℕ} (hB : 0 < B) (hd : 0 < d)
    (h : 4 * (A + B) * d * d ≤ N * (1 + Nat.log 2 d)) :
    A * d * d ≤ (N / 4) * (1 + Nat.log 2 d) ∧ A + B ≤ N / 4 := by
  let L := 1 + Nat.log 2 d
  have hL : L ≤ d * d := by
    have hlog := Nat.log_lt_self 2 hd.ne'
    exact (show L ≤ d by unfold L; omega).trans (Nat.le_mul_of_pos_left _ hd)
  have hN : 4 * (A + B) ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hd hd)
    rw [← Nat.mul_assoc]
    exact h.trans (Nat.mul_le_mul_left N hL)
  refine ⟨?_, by omega⟩
  have bound : 4 * (A * d * d) + 4 * (d * d) ≤ 4 * (N / 4 * L) + 3 * L := by
    calc
      _ = 4 * (A + 1) * d * d := by ring
      _ ≤ 4 * (A + B) * d * d :=
        Nat.mul_le_mul_right d (Nat.mul_le_mul_right d
          (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hB A)))
      _ ≤ N * L := h
      _ ≤ (4 * (N / 4) + 3) * L := Nat.mul_le_mul_right L (by omega)
      _ = _ := by ring
  change A * d * d ≤ N / 4 * L
  omega

/-- The cost of the lift is covered for every t ≤ r/2. No division of
binomial coefficients, and no assumption that a denominator is nonzero. -/
theorem cost {m k r t : ℕ} (ht : 2 * t ≤ r) (hk : 4 * r ≤ k) (hm : 2 * k ≤ m) :
    (t + 1) * (m + (r - 1 + 2 * t)).choose r ≤ m.choose k := by
  have mono : ∀ i ≤ k, m.choose i ≤ m.choose k := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans ih
  have pref : t + 1 ≤ 2 ^ r :=
    (show t + 1 ≤ r + 1 by omega).trans Nat.lt_two_pow_self
  calc
    _ ≤ 2 ^ r * (m + (r - 1 + 2 * t)).choose r := Nat.mul_le_mul_right _ pref
    _ ≤ 3 ^ r * m.choose r := SmallCost.padding (by omega)
    _ ≤ m.choose (r + r) := SmallCost.tripling (by omega)
    _ ≤ m.choose k := mono _ (by omega)

variable {X : Type}

def Valid (H : Set (X → Bool)) (m : ℕ) (S : Sample X) : Prop :=
  (∃ h ∈ H, fits h S) ∧ S.card = m

def size [Fintype X] (H : Set (X → Bool)) : ℕ :=
  (univ.filter fun f : X → Bool => f ∈ H).card

/-- A row-wise minimum, with an attaining key for every row. -/
def Minimum (E : Rows X) (r t : ℕ) : Prop :=
  ∀ S ∈ E, (∀ T ∈ S.powersetCard r, t ≤ (rivals E S T).card) ∧
    ∃ T ∈ S.powersetCard r, (rivals E S T).card = t

/-- The table score from the public statement, indexed by distinct rows. -/
def tableValue [Fintype X] (E : Rows X) (k : ℕ) : ℕ :=
  let ok (h : X → Bool) (S : Sample X) := ∀ x b, (x,b) ∈ S → h x = b
  univ.sup fun g : Sample X → X → Bool =>
    ∑ a : E, ∑ T ∈ a.val.powersetCard k, if ok (g T) a.val then 1 else (0 : ℕ)

theorem total_eq_table [Fintype X] (E : Rows X) (k : ℕ) :
    total E k = tableValue E k :=
  (set_score E k).trans (table_score _ _)

/-- S1b gives the strict class-size condition from the deficit alone. -/
theorem large [Fintype X] {H : Set (X → Bool)} {m k : ℕ} {F : Rows X}
    (ok : ∀ S ∈ F, Valid H m S) (gap : total F k < F.card) :
    m.choose k < size H := by
  have cb := Conjectures.SampleCompression.ClassSizeCapacityBound X H m k F ok
  exact lt_of_not_ge fun small => (not_lt_of_ge (cb.2 small)) gap

/-- Apply the *public* prescribed-minimum theorem, translating both the
deficit and minimality (for all proper subfamilies) back to the S1 score. -/
theorem transfer [Fintype X] {H : Set (X → Bool)} {F : Rows X} {d m k r t : ℕ}
    (hd : 0 < d) (ht : 0 < t) (htr : 2 * t ≤ r) (hk : 4 * r ≤ k) (hm : 2 * k ≤ m)
    (hv : vc H d) (ok : ∀ S ∈ F, Valid H m S) (gap : total F k < F.card) :
    ∃ (Y : Type) (_ : Fintype Y) (K : Set (Y → Bool)) (E : Rows Y),
      vc K d ∧ (∀ S ∈ E, Valid K (m + (r - 1 + 2 * t)) S) ∧
      (m + (r - 1 + 2 * t)).choose r < size K ∧ core E r ∧ Minimum E r t := by
  have g : tableValue F k < Fintype.card F := by
    rw [← total_eq_table, Fintype.card_coe]
    exact gap
  obtain ⟨Y, fy, K, E, hK, valid, hE, hsub, hmin⟩ :=
    Conjectures.SampleCompression.PrescribedOpponentMinimum X F H (fun a : F => a.val)
      d r t k m hd (by omega) ht (by omega) (by omega) (cost htr hk hm)
      hv (fun a => ok a.val a.property) g
  have loss : total E r < E.card := (total_eq_table E r).trans_lt hE
  refine ⟨Y, fy, K, E, hK, valid, large valid loss, ⟨?_, loss, ?_⟩, hmin⟩
  · intro S hS
    obtain ⟨h, _, hs⟩ := (valid S hS).1
    exact ⟨h, hs⟩
  · exact fun D hD => (hsub D hD).trans_eq (total_eq_table D r).symm

end
end SC19Opponent

namespace SC19Opponent
open ExactOpponent Finset
open scoped Classical

/-- S1a, left side, with the score and core from Carl's source. -/
def CoreBound : Prop :=
  ∃ A : ℕ, 0 < A ∧
  ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d n m : ℕ) (F : Rows X),
    0 < d → A*d*d ≤ n*(1 + Nat.log 2 d) → 2*(3*n) ≤ m → vc H d →
    (∀ Q ∈ F, Valid H m Q) → core F (3*n) → False

theorem deficit_iff : CoreBound ↔ S1 :=
  Conjectures.SampleCompression.SubquadraticDeficitEquivalence

/-- Beyond a uniform gate, exclude exactly the row-wise minimum p n
when the key size is 3*n. The gate may depend on the whole function p. -/
def ExcludesProfile (p : ℕ → ℕ) : Prop :=
  ∃ A : ℕ, 0 < A ∧
  ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d n m : ℕ) (F : Rows X),
    0 < d → A*d*d ≤ n*(1 + Nat.log 2 d) → 2*(3*n) ≤ m → vc H d →
    (∀ Q ∈ F, Valid H m Q) → m.choose (3*n) < size H →
    core F (3*n) → Minimum F (3*n) (p n) → False

/-- For sufficiently large n the target may vary anywhere from 1 to
⌊3*n/2⌋. The lifted family, domain and concept class are allowed to change. -/
theorem s1_iff_profile (p : ℕ → ℕ) {B : ℕ} (hB : 0 < B)
    (hp : ∀ n ≥ B, 0 < p n ∧ 2 * p n ≤ 3 * n) : S1 ↔ ExcludesProfile p := by
  constructor
  · intro h
    obtain ⟨A, hA, noCore⟩ := deficit_iff.mpr h
    exact ⟨A, hA, fun X _ H d n m F hd hn hm hv ok _ hc _ =>
      noCore X H d n m F hd hn hm hv ok hc⟩
  · rintro ⟨A, hA, exclude⟩
    apply deficit_iff.mp
    refine ⟨4 * (A + B), by omega, ?_⟩
    intro X inst H d N m F hd hN hm hv ok hc
    obtain ⟨gate, room⟩ := scale hB hd hN
    let n := N / 4
    obtain ⟨ht, htr⟩ := hp n (by unfold n; omega)
    have hk : 4 * (3 * n) ≤ 3 * N := by unfold n; omega
    obtain ⟨Y, fy, K, E, hK, valid, big, hE, hmin⟩ :=
      transfer hd ht htr hk hm hv ok hc.2.1
    exact exclude Y K d n (m + (3*n - 1 + 2*p n)) E hd gate (by omega) hK valid big hE hmin

/-- In particular it suffices to test the minimum n at key size 3*n. -/
theorem s1_iff_linear_minimum : S1 ↔ ExcludesProfile (fun n => n) :=
  s1_iff_profile (fun n => n) (B := 1) (by decide) (fun n hn => ⟨hn, by omega⟩)

def Excludes (t : ℕ) : Prop := ExcludesProfile (fun _ => t)

/-- A single fixed positive minimum suffices. -/
theorem s1_iff_excludes (t : ℕ) (ht : 0 < t) : S1 ↔ Excludes t :=
  s1_iff_profile (fun _ => t) ht (fun n hn => ⟨ht, by omega⟩)

/-- If no core exists at the S1a scale, both branches hold at that scale. -/
theorem branches (h : S1) : S1c ∧ S1d := by
  obtain ⟨A, hA, noCore⟩ := deficit_iff.mpr h
  constructor
  · dsimp only [S1c]
    exact ⟨A, hA, fun X _ H d n m F hd hn hm hv ok _ hc =>
      (noCore X H d n m F hd hn hm hv ok hc).elim⟩
  · dsimp only [S1d]
    exact ⟨A, hA, fun X _ H d n m F hd hn hm hv ok _ hc _ =>
      noCore X H d n m F hd hn hm hv ok hc⟩

/-- S1c forbids a core in which every row has a key with a unique opponent.
A deficit has a row, so this is a genuine contradiction. -/
theorem s1c_excludes_one (h : S1c) : Excludes 1 := by
  dsimp only [S1c] at h
  obtain ⟨A, hA, multiple⟩ := h
  refine ⟨A, hA, ?_⟩
  intro X inst H d n m F hd hn hm hv ok big hc hmin
  obtain ⟨S, hS⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hc.2.1)
  obtain ⟨T, hT, h1⟩ := (hmin S hS).2
  have h2 : 2 ≤ (rivals F S T).card :=
    multiple X H d n m F hd hn hm hv ok big hc S hS T hT
  exact (by decide : ¬ 2 ≤ (1 : ℕ)) (h2.trans_eq h1)

/-- The lower half of Minimum ... 2 is already the AllMultiple premise. -/
theorem s1d_excludes_two (h : S1d) : Excludes 2 := by
  dsimp only [S1d] at h
  obtain ⟨A, hA, exclude⟩ := h
  refine ⟨A, hA, ?_⟩
  intro X inst H d n m F hd hn hm hv ok big hc hmin
  exact exclude X H d n m F hd hn hm hv ok big hc (fun S hS => (hmin S hS).1)

theorem s1_iff_s1c : S1 ↔ S1c :=
  ⟨fun h => (branches h).1, fun h => (s1_iff_excludes 1 (by decide)).mpr (s1c_excludes_one h)⟩

theorem s1_iff_s1d : S1 ↔ S1d :=
  ⟨fun h => (branches h).2, fun h => (s1_iff_excludes 2 (by decide)).mpr (s1d_excludes_two h)⟩

theorem s1c_iff_s1d : S1c ↔ S1d :=
  s1_iff_s1c.symm.trans s1_iff_s1d

end SC19Opponent

theorem Conjectures.SampleCompression.SubquadraticOpponentEquivalence : (by
  let S1 : Prop := by
    classical
    let Smp (X : Type) := Finset (X × Bool)
    let ClassB (X : Type) := Set (X → Bool)
    let VC {X : Type} (H : ClassB X) (d : ℕ) :=
      ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
    let works {X : Type} (f : X → Bool) (S : Smp X) :=
      ∀ x y, (x,y) ∈ S → f x = y
    let real {X : Type} (H : ClassB X) (S : Smp X) := ∃ h ∈ H, works h S
    let Test {X : Type} (F : Finset (Smp X)) (k : ℕ) (w : Smp X → ℕ) : Prop :=
      ∃ g : Smp X → X → Bool,
        (∑ S ∈ F, w S) ≤ ∑ S ∈ F, ∑ T ∈ S.powerset,
          if T.card ≤ k ∧ works (g T) S then w S else 0
    let Uniform {X : Type} (H : ClassB X) (k : ℕ) :=
      ∀ F : Finset (Smp X), (∀ S ∈ F, real H S) → Test F k (fun _ => 1)
    let Cost := ℕ → ℕ → ℕ → Prop
    let Rule := ∀ {X : Type}, ClassB X → ℕ → Prop
    let savedLog : Cost := fun A d k => k * (1 + Nat.log 2 d) ≤ A*d*d
    let Reach (c : Cost) (P : Rule) (A d : ℕ) {X : Type} (H : ClassB X) :=
      ∃ k, c A d k ∧ P H k
    let Bound (c : Cost) (P : Rule) :=
      ∃ A : ℕ, ∀ (X : Type) [Fintype X] (H : ClassB X) (d : ℕ),
        0 < d → VC H d → Reach c P A d H
    exact Bound savedLog (@Uniform)
  let S1c : Prop := by
    classical
    let Sample (X : Type) := Finset (X × Bool)
    let Family (X : Type) := Finset (Sample X)
    let fits {X : Type} (f : X → Bool) (S : Sample X) : Prop :=
      ∀ x y, (x,y) ∈ S → f x = y
    let vc {X : Type} (H : Set (X → Bool)) (d : ℕ) : Prop :=
      ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
    let valid {X : Type} (H : Set (X → Bool)) (m : ℕ) (S : Sample X) : Prop :=
      (∃ h ∈ H, fits h S) ∧ S.card = m
    let keys (X : Type) [Fintype X] (k : ℕ) := (Finset.univ : Sample X).powersetCard k
    let wins {X : Type} (F : Family X) (T : Sample X) (f : X → Bool) :=
      F.filter fun S => T ⊆ S ∧ fits f S
    let cap {X : Type} [Fintype X] (F : Family X) (T : Sample X) :=
      Finset.univ.sup fun f : X → Bool => (wins F T f).card
    let total {X : Type} [Fintype X] (F : Family X) (k : ℕ) := ∑ T ∈ keys X k, cap F T
    let deficit {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop := total F k < F.card
    let Core {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop :=
      (∀ S ∈ F, ∃ h, fits h S) ∧ deficit F k ∧ ∀ G ⊂ F, G.card ≤ total G k
    let conflict {X : Type} (S R : Sample X) : Prop :=
      ∃ x a b, (x,a) ∈ S ∧ (x,b) ∈ R ∧ a ≠ b
    let AllMultiple {X : Type} (F : Family X) (k : ℕ) : Prop :=
      ∀ S ∈ F, ∀ T ∈ S.powersetCard k, 2 ≤ (F.filter fun R => T ⊆ R ∧ conflict S R).card
    let size {X : Type} [Fintype X] (H : Set (X → Bool)) : ℕ :=
      (Finset.univ.filter fun f : X → Bool => f ∈ H).card
    exact
      ∃ A : ℕ, 0 < A ∧
      ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d n m : ℕ) (F : Family X),
        0 < d → A*d*d ≤ n*(1 + Nat.log 2 d) → 2*(3*n) ≤ m → vc H d →
        (∀ Q ∈ F, valid H m Q) → m.choose (3*n) < size H →
        Core F (3*n) → AllMultiple F (3*n)
  let S1d : Prop := by
    classical
    let Sample (X : Type) := Finset (X × Bool)
    let Family (X : Type) := Finset (Sample X)
    let fits {X : Type} (f : X → Bool) (S : Sample X) : Prop :=
      ∀ x y, (x,y) ∈ S → f x = y
    let vc {X : Type} (H : Set (X → Bool)) (d : ℕ) : Prop :=
      ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
    let valid {X : Type} (H : Set (X → Bool)) (m : ℕ) (S : Sample X) : Prop :=
      (∃ h ∈ H, fits h S) ∧ S.card = m
    let keys (X : Type) [Fintype X] (k : ℕ) := (Finset.univ : Sample X).powersetCard k
    let wins {X : Type} (F : Family X) (T : Sample X) (f : X → Bool) :=
      F.filter fun S => T ⊆ S ∧ fits f S
    let cap {X : Type} [Fintype X] (F : Family X) (T : Sample X) :=
      Finset.univ.sup fun f : X → Bool => (wins F T f).card
    let total {X : Type} [Fintype X] (F : Family X) (k : ℕ) := ∑ T ∈ keys X k, cap F T
    let deficit {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop := total F k < F.card
    let Core {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop :=
      (∀ S ∈ F, ∃ h, fits h S) ∧ deficit F k ∧ ∀ G ⊂ F, G.card ≤ total G k
    let conflict {X : Type} (S R : Sample X) : Prop :=
      ∃ x a b, (x,a) ∈ S ∧ (x,b) ∈ R ∧ a ≠ b
    let AllMultiple {X : Type} (F : Family X) (k : ℕ) : Prop :=
      ∀ S ∈ F, ∀ T ∈ S.powersetCard k, 2 ≤ (F.filter fun R => T ⊆ R ∧ conflict S R).card
    let size {X : Type} [Fintype X] (H : Set (X → Bool)) : ℕ :=
      (Finset.univ.filter fun f : X → Bool => f ∈ H).card
    exact
      ∃ A : ℕ, 0 < A ∧
      ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d n m : ℕ) (F : Family X),
        0 < d → A*d*d ≤ n*(1 + Nat.log 2 d) → 2*(3*n) ≤ m → vc H d →
        (∀ Q ∈ F, valid H m Q) → m.choose (3*n) < size H →
        Core F (3*n) → AllMultiple F (3*n) → False
  exact (S1 ↔ S1c) ∧ (S1 ↔ S1d) ∧ (S1c ↔ S1d)) := by
  exact ⟨SC19Opponent.s1_iff_s1c, SC19Opponent.s1_iff_s1d, SC19Opponent.s1c_iff_s1d⟩
