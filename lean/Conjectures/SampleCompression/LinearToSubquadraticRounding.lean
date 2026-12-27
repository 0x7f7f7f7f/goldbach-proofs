import Mathlib

private lemma log_bounds {d : ℕ} (hd : 0 < d) :
    1 + Nat.log 2 d ≤ d ∧ 1 + Nat.log 2 d ≤ d*d := by
  have h := Nat.log_lt_self 2 hd.ne'
  have h1 : 1 + Nat.log 2 d ≤ d := by omega
  exact ⟨h1,h1.trans (Nat.le_mul_of_pos_left _ hd)⟩

private lemma scale_bounds (a : ℕ) {d : ℕ} (hd : 0 < d) :
    let L := 1 + Nat.log 2 d
    let q := a*d*d / L + 1
    a*d*d ≤ q*L ∧ q*L ≤ (a+1)*d*d := by
  intro L q
  have hL : 0 < L := by unfold L; omega
  have lo := Nat.mod_lt (a*d*d) hL
  have hi := Nat.div_mul_le_self (a*d*d) L
  have e := Nat.div_add_mod (a*d*d) L
  rw [Nat.mul_comm L] at e
  have hl : L ≤ d*d := (log_bounds hd).2
  unfold q
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul a 1, Nat.one_mul, Nat.add_mul]
  omega


theorem Conjectures.SampleCompression.LinearToSubquadraticRounding : ((by
    classical
    let Smp (X : Type) := Finset (X × Bool)
    let ClassB (X : Type) := Set (X → Bool)
    let VC {X : Type} (H : ClassB X) (d : ℕ) :=
      ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
    let works {X : Type} (f : X → Bool) (S : Smp X) :=
      ∀ x y, (x,y) ∈ S → f x = y
    let real {X : Type} (H : ClassB X) (S : Smp X) := ∃ h ∈ H, works h S
    let Comp {X : Type} (H : ClassB X) (k : ℕ) :=
      ∃ (e : Smp X → Smp X) (g : Smp X → X → Bool),
        ∀ S, real H S → e S ⊆ S ∧ (e S).card ≤ k ∧ works (g (e S)) S
    let Test {X : Type} (F : Finset (Smp X)) (k : ℕ) (w : Smp X → ℕ) : Prop :=
      ∃ g : Smp X → X → Bool,
        (∑ S ∈ F, w S) ≤ ∑ S ∈ F, ∑ T ∈ S.powerset,
          if T.card ≤ k ∧ works (g T) S then w S else 0
    let Weighted {X : Type} (H : ClassB X) (k : ℕ) :=
      ∀ F : Finset (Smp X), (∀ S ∈ F, real H S) → ∀ w : Smp X → ℕ, Test F k w
    let Cost := ℕ → ℕ → ℕ → Prop
    let Rule := ∀ {X : Type}, ClassB X → ℕ → Prop
    let linear : Cost := fun A d k => k ≤ A*d
    let Reach (c : Cost) (P : Rule) (A d : ℕ) {X : Type} (H : ClassB X) :=
      ∃ k, c A d k ∧ P H k
    let Transfer (c : Cost) (P Q : Rule) :=
      ∀ A : ℕ, ∃ B : ℕ, ∀ (X : Type) [Fintype X] (H : ClassB X) (d : ℕ),
        0 < d → VC H d → Reach c P A d H → Reach c Q B d H
    exact Transfer linear (@Weighted) (@Comp)) → (by
    classical
    let Smp (X : Type) := Finset (X × Bool)
    let ClassB (X : Type) := Set (X → Bool)
    let VC {X : Type} (H : ClassB X) (d : ℕ) :=
      ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
    let works {X : Type} (f : X → Bool) (S : Smp X) :=
      ∀ x y, (x,y) ∈ S → f x = y
    let real {X : Type} (H : ClassB X) (S : Smp X) := ∃ h ∈ H, works h S
    let Comp {X : Type} (H : ClassB X) (k : ℕ) :=
      ∃ (e : Smp X → Smp X) (g : Smp X → X → Bool),
        ∀ S, real H S → e S ⊆ S ∧ (e S).card ≤ k ∧ works (g (e S)) S
    let Test {X : Type} (F : Finset (Smp X)) (k : ℕ) (w : Smp X → ℕ) : Prop :=
      ∃ g : Smp X → X → Bool,
        (∑ S ∈ F, w S) ≤ ∑ S ∈ F, ∑ T ∈ S.powerset,
          if T.card ≤ k ∧ works (g T) S then w S else 0
    let Weighted {X : Type} (H : ClassB X) (k : ℕ) :=
      ∀ F : Finset (Smp X), (∀ S ∈ F, real H S) → ∀ w : Smp X → ℕ, Test F k w
    let Cost := ℕ → ℕ → ℕ → Prop
    let Rule := ∀ {X : Type}, ClassB X → ℕ → Prop
    let savedLog : Cost := fun A d k => k * (1 + Nat.log 2 d) ≤ A*d*d
    let Reach (c : Cost) (P : Rule) (A d : ℕ) {X : Type} (H : ClassB X) :=
      ∃ k, c A d k ∧ P H k
    let Transfer (c : Cost) (P Q : Rule) :=
      ∀ A : ℕ, ∃ B : ℕ, ∀ (X : Type) [Fintype X] (H : ClassB X) (d : ℕ),
        0 < d → VC H d → Reach c P A d H → Reach c Q B d H
    exact Transfer savedLog (@Weighted) (@Comp))) := by
  intro transfer
  dsimp only
  intro A
  obtain ⟨B,hB⟩ := transfer A
  refine ⟨B*2, ?_⟩
  intro X inst H d hd hv h
  obtain ⟨k,hk,hw⟩ := h
  let L := 1 + Nat.log 2 d
  let q := 1*d*d / L + 1
  have hLo : 1*d*d ≤ q*L := (scale_bounds 1 hd).1
  have hHi : q*L ≤ (1+1)*d*d := (scale_bounds 1 hd).2
  have hL : 0 < L := by unfold L; omega
  have hdq : d ≤ q := by
    apply Nat.le_of_mul_le_mul_right _ hL
    simpa only [Nat.one_mul] using
      (Nat.mul_le_mul_left d (log_bounds hd).1).trans (by simpa only [Nat.one_mul] using hLo : d*d ≤ q*L)
  have hkq : k ≤ A*q := by
    change k*L ≤ A*d*d at hk
    apply Nat.le_of_mul_le_mul_right _ hL
    calc
      _ ≤ A*d*d := hk
      _ = A*(1*d*d) := by ring
      _ ≤ A*(q*L) := Nat.mul_le_mul_left _ hLo
      _ = _ := by ring
  obtain ⟨r,hr,hi⟩ := hB X H q (hd.trans_le hdq)
    (fun D hs => (hv D hs).trans hdq) ⟨k,hkq,hw⟩
  refine ⟨r,?_,hi⟩
  change r ≤ B*q at hr
  change r*L ≤ B*2*d*d
  calc
    _ ≤ B*q*L := Nat.mul_le_mul_right L hr
    _ = B*(q*L) := Nat.mul_assoc _ _ _
    _ ≤ B*((1+1)*d*d) := Nat.mul_le_mul_left _ hHi
    _ = _ := by ring

