import Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination.Loop
import Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination.Width
import Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination.Packing
import Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination.Rules
import Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination.Nums

theorem Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V] (D : V → V → Prop) (q s : ℕ),
    10 ^ 9 ≤ q → 2 ≤ s → 20000 * s ≤ q →
    let r := q + s
    let b := Nat.sqrt (q - 1) + 1
    let m := b + s
    let H := 8 * s
    let C := 20 * s
    let K := 50 * m
    let T := q - K
    let row (x : V) := Finset.univ.filter (D x)
    let walk (t : ℕ) (x y : V) : Prop :=
      ∃ f : ℕ → V, f 0 = x ∧ f t = y ∧ ∀ i < t, D (f i) (f (i + 1))
    let cycle (len : ℕ) : Prop :=
      ∃ f : Fin len → V, Function.Injective f ∧
        ∀ i, D (f i) (f ⟨(i.val + 1) % len, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let J (i : ℕ) (Z : Finset V) :=
      Finset.univ.filter (fun v => ∃ t < i, ∃ z ∈ Z, walk t z v)
    let L (i : ℕ) (Z : Finset V) := J i Z \ J (i - 1) Z
    let extOut (S : Finset V) :=
      Finset.univ.filter (fun y => y ∉ S ∧ ∃ x ∈ S, D x y)
    let strong (S : Finset V) : Prop :=
      ∀ x ∈ S, ∀ y ∈ S, x = y ∨ ∃ t : ℕ, 0 < t ∧ ∃ f : ℕ → V, f 0 = x ∧ f t = y ∧
        (∀ i ≤ t, f i ∈ S) ∧ ∀ i < t, D (f i) (f (i + 1))
    let Family : Finset (Finset V) :=
      Finset.univ.filter (fun F : Finset V =>
        strong F ∧ q + 1 ≤ F.card ∧ F.card ≤ r + H ∧ (extOut F).card = r - 1)
    let P (i : ℕ) (Z : Finset V) :=
      (Family.filter (fun F => F ⊆ J (i - 1) Z)).card
    let FullBound : Prop :=
      ∀ F ∈ Family, (F.filter (fun v => ¬ (extOut F ⊆ row v))).card ≤ C
    let ReturnBound : Prop :=
      ∀ F ∈ Family, Disjoint F (J (T + 2) (extOut F))
    let DisjFamily : Prop :=
      ∀ F ∈ Family, ∀ E ∈ Family, F ≠ E → Disjoint F E
    (∀ x, ¬ D x x) → (∀ x, r ≤ (row x).card) →
    (∀ len, 2 ≤ len → len ≤ q → ¬ cycle len) →
    ∀ wit : Finset V → ℕ → Option (Finset V),
      let validWit : Prop :=
        (∀ (Z : Finset V) (j : ℕ) (F : Finset V), 2 ≤ j → wit Z j = some F →
          F ∈ Family ∧ F ⊆ L (j - 1) Z ∧ extOut F = L j Z) ∧
        (∀ (Z : Finset V) (j : ℕ), 2 ≤ j →
          (∃ F ∈ Family, F ⊆ L (j - 1) Z ∧ extOut F = L j Z) → (wit Z j).isSome = true)
      let A (i : ℕ) (Z : Finset V) :=
        ((Finset.Icc 2 i).filter (fun j => (wit Z j).isSome = true)).card
      let B4 (F : Finset V) : Prop :=
        ∀ (i : ℕ), 1 ≤ i → i ≤ T →
          i * r - 1 ≤ (J i (extOut F)).card + A i (extOut F) ∧
          (J i (extOut F)).card + P i (extOut F) ≤ i * r - 1 + H
      let presc (F E : Finset V) (p : ℕ) : Prop :=
        1 ≤ p ∧ p ≤ T - 1 ∧ wit (extOut F) (p + 1) = some E
      validWit → FullBound → ReturnBound → DisjFamily →
      ∀ D₀ D₁ D₂ D₃ D₄ : Finset V, ∀ p₁ p₂ p₃ p₄ : ℕ,
        D₀ ∈ Family → D₁ ∈ Family → D₂ ∈ Family → D₃ ∈ Family → D₄ ∈ Family →
        D₁ ≠ D₂ → D₁ ≠ D₃ → D₁ ≠ D₄ → D₂ ≠ D₃ → D₂ ≠ D₄ → D₃ ≠ D₄ →
        presc D₀ D₁ p₁ → presc D₀ D₂ p₂ → presc D₀ D₃ p₃ → presc D₀ D₄ p₄ →
        p₁ < p₂ → p₂ + K + 1 < p₃ → p₃ < p₄ →
        B4 D₁ → B4 D₂ → B4 D₃ → B4 D₄ →
        (∀ F ∈ [D₁, D₂, D₃, D₄], ∀ E ∈ [D₁, D₂, D₃, D₄], F ≠ E →
          (∃ p : ℕ, presc F E p) ∨ (∃ p : ℕ, presc E F p ∧ p ≤ K + 1)) →
        q * r + 1 ≤ Fintype.card V) := by
  classical
  intro V _ _ D q s hq hs hsq r b m H C K T row walk cycle J L extOut strong
    Family P FullBound ReturnBound DisjFamily hx hd hc w validWit A B4 presc hv hf
    _ _ O X Y Z W p₁ p₂ p₃ p₄ _ hX hY hZ hW n12 n13 n14 n23 n24 n34
    l₁ l₂ l₃ l₄ h12 h23 h34 b₁ b₂ b₃ b₄ hcom
  have hr : 1 ≤ r := by dsimp [r]; omega
  have full : ∀ F ∈ Family, ∃ v ∈ F, FourD.extOut D F ⊆ FourD.row D v := by
    intro F hF
    by_contra! bad
    have hh := hf F hF
    have eq : F.filter (fun v => ¬ (extOut F ⊆ row v)) = F :=
      Finset.filter_true_of_mem bad
    rw [eq] at hh
    have := (Finset.mem_filter.mp hF).2.2.1
    dsimp [C] at hh
    omega
  have small : ∀ F ∈ Family, (FourD.extOut D F).card < r := by
    intro F hF
    have e : (FourD.extOut D F).card = r-1 := (Finset.mem_filter.mp hF).2.2.2.2
    omega
  have R : FourD.rules D Family w T q := FourD.get_rules hx hc hv full
  have ht : 1 ≤ T := by have t := l₁.2.1; have u := l₁.1; omega
  have hk : T+K ≤ q := by change q-K+K ≤ q; change 1 ≤ q-K at ht; omega
  obtain ⟨a,b',c,d,pa,pb,pc,pd,ab,bc,cd,da,tot⟩ :=
    FourD.circle R ht hk hX hY hZ hW n12 n13 n14 n23 n24 n34
      l₁ l₂ l₃ l₄ h12 h23 h34 hcom
  have w₁ := FourD.width (M := Family) (w := w) (D := D) (T := T) (H := H) (F := X)
    hr pa.1 (by omega) b₁
  have w₂ := FourD.width (M := Family) (w := w) (D := D) (T := T) (H := H) (F := Y)
    hr pb.1 (by omega) b₂
  have w₃ := FourD.width (M := Family) (w := w) (D := D) (T := T) (H := H) (F := Z)
    hr pc.1 (by omega) b₃
  have w₄ := FourD.width (M := Family) (w := w) (D := D) (T := T) (H := H) (F := W)
    hr pd.1 (by omega) b₄
  obtain ⟨lo,up⟩ := FourD.prices (H := H) (r := r) hq hs hsq rfl rfl rfl tot ab cd w₁ w₂ w₃ w₄
  have ov := @FourD.overlap V _ D r T H Family w
  exact lo.trans (FourD.packing (H := H) (D := D) hr hd
    (FourD.sub_order hx hc (by omega : 1 ≤ q)) (by dsimp [H]; omega) (by dsimp [r]; omega)
    _ _ _ _ (FourD.edge hv (small Y hY) pa pb) (FourD.edge hv (small Z hZ) pb pc)
    (FourD.edge hv (small W hW) pc pd) (FourD.edge hv (small X hX) pd pa)
    (ov hv R.1 hr pa pb.1 ab b₁ b₂ (FourD.cascade hv pa))
    (ov hv R.1 hr pb pc.1 bc b₂ b₃ (FourD.cascade hv pb))
    (ov hv R.1 hr pc pd.1 cd b₃ b₄ (FourD.cascade hv pc))
    (ov hv R.1 hr pd pa.1 da b₄ b₁ (FourD.cascade hv pd)) up)
