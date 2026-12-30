import Conjectures.CaccettaHaggkvist.LinearWedgeSparseCommonArrivalElimination.Prefix
import Conjectures.CaccettaHaggkvist.LinearWedgeSparseCommonArrivalElimination.Wave
import Conjectures.CaccettaHaggkvist.LinearWedgeSparseCommonArrivalElimination.Targets
import Conjectures.CaccettaHaggkvist.LinearWedgeSparseCommonArrivalElimination.Close
import Conjectures.CaccettaHaggkvist.LinearWedgeSparseCommonArrivalElimination.Pack

theorem Conjectures.CaccettaHaggkvist.LinearWedgeSparseCommonArrivalElimination : (by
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
    let R (t : ℕ) (v : V) :=
      Finset.univ.filter (fun w => ∃ d ∈ Finset.Icc 1 t, walk d v w)
    let U (t : ℕ) (F : Finset V) :=
      Finset.univ.filter (fun v => F ⊆ R (t - 1) v)
    let retained (F : Finset V) : Prop :=
      (J T (extOut F)).card + P T (extOut F) < T * r - 1 + H
    let FullBound : Prop :=
      ∀ F ∈ Family, (F.filter (fun v => ¬ (extOut F ⊆ row v))).card ≤ C
    let ReturnBound : Prop :=
      ∀ F ∈ Family, Disjoint F (J (T + 2) (extOut F))
    let DisjFamily : Prop :=
      ∀ F ∈ Family, ∀ E ∈ Family, F ≠ E → Disjoint F E
    let GainBound (t₁ t₂ : ℕ) : Prop :=
      ∀ gain : V → ℕ,
        (∀ v : V, (∀ F ∈ Family, v ∉ F) →
          q * r + gain v ≤ (R t₁ v).card + (R t₂ v).card +
            (Family.filter (fun F => v ∈ U t₁ F)).card +
            (Family.filter (fun F => v ∈ U t₂ F)).card) →
        (∑ v ∈ Finset.univ.filter (fun v => ∀ F ∈ Family, v ∉ F), gain v) ≤
          (s - 1) * q * Family.card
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
      let u (i : ℕ) (Z : Finset V) : ℤ :=
        ((J i Z).card : ℤ) + (A i Z : ℤ) - (((i - 1) * r + Z.card : ℕ) : ℤ)
      let SeedSurplus : Prop :=
        ∀ (Z : Finset V), 1 ≤ Z.card → Z.card ≤ r →
          ∀ (i j : ℕ), 1 ≤ i → i ≤ j → j ≤ T + 1 →
            0 ≤ u i Z ∧ min (H : ℤ) (u i Z) ≤ u j Z
      let EarlyPrefix : Prop :=
        ∀ (Z : Finset V), Z.card = r - 1 →
          (∀ j ∈ Finset.Icc 1 (q / 20 + 1), (L j Z).card ≤ r + H) →
          let X (j : ℕ) :=
            (L j Z).filter (fun v => ∃ t : ℕ, 0 < t ∧ ∃ f : ℕ → V,
              f 0 = v ∧ f t ∈ J (j - 1) Z ∧
              (∀ idx ≤ t, f idx ∈ J j Z) ∧ ∀ idx < t, D (f idx) (f (idx + 1)))
          let G (j : ℕ) := L j Z \ X j
          (∀ j ∈ Finset.Icc 1 (q / 20),
            (X j).card + r ≤ (L j Z).card + 9 ∧
            r ≤ (G j).card + 9 ∧
            (∀ x ∈ G j, row x ⊆ G j ∪ L (j + 1) Z) ∧
            r - 1 ≤ (L (j + 1) Z).card) ∧
          (∀ j ∈ Finset.Icc 1 (q / 20 + 1),
            u j Z = (∑ k ∈ Finset.Icc 2 j, max (0 : ℤ) (((L k Z).card : ℤ) - (r : ℤ))))
      validWit → SeedSurplus → EarlyPrefix →
      FullBound → ReturnBound → DisjFamily →
      1 ≤ Family.card → Family.card < 1200 * m →
      GainBound (q / 2) ((q + 1) / 2) →
      (∃ F ∈ Family, retained F) →
      q * r + 1 ≤ Fintype.card V) := by
  classical
  intro V _ _ D q s hq hs hqs r b m H C K T row walk cycle J L extOut strong M P R U retained
    FullBound ReturnBound DisjFamily GainBound hloop hd hc w validWit A u surplus early
    hw hsur he hfull hret _ _ hcard _ hex
  have hr : q ≤ r := by unfold r; omega
  have hrs : 20000*r ≤ 20001*q := by unfold r; omega
  have hH : 2500*H ≤ q := by unfold H; omega
  have hC : 1000*C ≤ q := by unfold C; omega
  have hb : 30000*b ≤ q := by
    let y := Nat.sqrt (q-1)
    have hy : y^2 ≤ q-1 := Nat.sqrt_le' _
    change 30000*(y+1) ≤ q
    by_cases h : y ≤ 31000
    · omega
    have : 31000*y ≤ y*y := Nat.mul_le_mul_right _ (by omega)
    rw [sq] at hy
    omega
  have hm : 10*M.card ≤ q := by unfold m at hcard; omega
  have ht : q - q/100 ≤ T := by unfold T K m; omega
  have hn (F) (hF : F ∈ M) : F.Nonempty := by
    have h := (Finset.mem_filter.mp hF).2.2.1
    exact Finset.card_pos.mp (by omega)
  obtain ⟨F,hF,hf⟩ := hex
  obtain ⟨_,hsize,_,hx⟩ := (Finset.mem_filter.mp hF).2
  obtain ⟨i,hi,hi',hl,hle⟩ := SparseD.prefixLayers hq hr hrs hH (T := T)
    (by omega) (M := M) (w := w) (D := D) hw hn hsur he (F := F) hx hf
  have safe : SparseD.Safe D q := SparseD.sub_order hloop hc (by omega)
  obtain ⟨ha,hout,hb'⟩ := hl.2.1 i (Finset.mem_Icc.mpr (by omega))
  have ha' := (Finset.card_le_card (SparseD.gl D i (extOut F))).trans
    (hl.1 i (Finset.mem_Icc.mpr (by omega)))
  obtain ⟨Z,hZ,hz,hh⟩ := SparseD.targets hq hr hrs hH safe hd ha ha' hb' hle hout
  obtain ⟨Y,hY,hy,hfast⟩ := SparseD.fast hq hr hrs hH safe hd ha' hle hout hZ hz hh
  have arr (z) (hz : z ∈ Y) := SparseD.arrive hq hr hrs hH hi hi' safe hd hl
    (hh z (hY hz)) (hfast z hz)
  refine SparseD.pack hq hr hrs hH hi hi' hC (T := T) (by omega) hm
    (w := w) (D := D) hsur (SparseD.charge hw hn) ?_ hsize (hfull F hF) (hret F hF) hl hy
    ((Finset.card_le_card (hY.trans hZ)).trans hle) (fun z hz => (arr z hz).1)
    (fun z hz => (arr z hz).2)
  exact fun _ _ hn hn' h => (Nat.not_lt_of_le hn') (SparseD.over hloop hc h hn)
