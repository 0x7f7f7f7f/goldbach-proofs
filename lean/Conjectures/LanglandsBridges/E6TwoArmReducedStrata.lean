import Mathlib
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.ProjectWith

set_option maxHeartbeats 600000 in
set_option maxRecDepth 5000 in
theorem Conjectures.LanglandsBridges.E6TwoArmReducedStrata : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      (a b : ℕ) (τ : Fin 6 → ℕ), b ≤ a → τ 3 = 0 → τ 5 = 0 →
      let D := Fin 6 → ℤ
      let J := D × ℕ
      let Y := Fin 3 × ℕ
      let pair : D → D := fun r =>
        ![2 * r 0 - r 1 - r 2 - r 4, 2 * r 1 - r 0,
          2 * r 2 - r 0 - r 3, 2 * r 3 - r 2,
          2 * r 4 - r 0 - r 5, 2 * r 5 - r 4]
      let rt : D → Prop := fun r => (∑ i, r i * pair r i) = 2
      let flip : D → D := fun r => ![r 0, r 1, r 4, r 5, r 2, r 3]
      ∀ X : List D, X =
        [![0,0,0,1,0,0], ![0,0,1,1,0,0], ![1,0,1,1,0,0], ![1,0,1,1,1,0],
         ![1,1,1,1,0,0], ![1,1,1,1,1,0], ![2,1,1,1,1,0], ![2,1,2,1,1,0]] →
      ∀ W : List D, W =
        [![1,0,1,1,1,1], ![1,1,1,1,1,1], ![2,1,1,1,1,1], ![2,1,1,1,2,1],
         ![2,1,2,1,1,1], ![2,1,2,1,2,1], ![3,1,2,1,2,1], ![3,2,2,1,2,1]] →
      ∀ Z : List D, Z = X.map flip →
      ∀ inner : List D, inner =
        [![0,0,0,0,1,0], ![0,0,1,0,0,0], ![0,1,0,0,0,0], ![1,0,0,0,0,0],
         ![1,0,0,0,1,0], ![1,0,1,0,0,0], ![1,1,0,0,0,0], ![1,0,1,0,1,0],
         ![1,1,0,0,1,0], ![1,1,1,0,0,0], ![1,1,1,0,1,0], ![2,1,1,0,1,0]] →
      ∀ roots : List D, roots = X ++ W ++ Z ++ inner →
      let short : D → ℕ := fun r => a * (r 3).toNat + b * (r 5).toNat
      let full : D → ℕ := fun r => short r + ∑ i, τ i * (r i).toNat
      let t : Polynomial k := Polynomial.X
      let rows := (D → Polynomial k) × (Fin 6 → Polynomial k)
      ∀ init : rows, init =
        (fun r =>
          if ∃ i : Fin 6, r = (fun j => if j = i then -1 else 0) then 1
          else if r = ![2,1,1,0,1,0] then t else 0, 0) →
      ∀ jet : (D → ℕ) → (J → k) → D → Polynomial k, jet = (fun len x r =>
        ∑ j ∈ Finset.range (len r), Polynomial.C (x (r,j)) * t ^ j) →
      ∀ act : (D → ℕ) → (J → k) → rows → D → rows, act = (fun len x f r =>
        let z := jet len x r
        (fun s => f.1 s + (if rt (s-r) then z * f.1 (s-r) else 0) +
          (if s = r then z * (∑ i, (pair r i : Polynomial k) * f.2 i) +
             z ^ 2 * f.1 (-r) else 0),
         fun i => f.2 i + (r i : Polynomial k) * z * f.1 (-r))) →
      ∀ locus : (D → ℕ) → Set (J → k), locus = (fun len => {x |
        (∀ r j, x (r,j) ≠ 0 → r ∈ roots ∧ 0 < j ∧ j < len r) ∧
        ∀ r ∈ roots, t ^ len r ∣ (roots.foldl (act len x) init).1 r}) →
      let dim := fun S : Set (J → k) =>
        ringKrullDim (MvPolynomial J k ⧸ MvPolynomial.vanishingIdeal k S)
      ∀ proj : (J → k) → (J → k), proj = (fun x ri =>
        let r := ri.1
        let j := ri.2
        let corr := ∑ p ∈ X.toFinset, ∑ q ∈ Z.toFinset,
          if r ∈ W ∧ p + q = r then (jet full x p - jet short x p) * jet short x q else 0
        if j < short r then x ri + corr.coeff j else 0) →
      let read : (J → k) → D → D → ℕ → k := fun x y u j =>
        x ((if j % 2 = 0 then y else u), j / 2)
      let U := fun x : J → k => read x ![1,1,1,1,0,0] ![0,0,0,1,0,0]
      let V := fun x : J → k => read x ![1,1,0,0,1,1] ![0,0,0,0,0,1]
      let P := fun (x : J → k) (j : ℕ) => if j < 2*b then U x j + V x j else 0
      let lo := if b = 0 then 0 else max 2 b
      let cut := fun s : ℕ =>
        if b = 0 then min (2*a) (max 2 ((2*a+2)/3)) else (2*a+s+2)/3
      let stratum : ℕ → Set (J → k) := fun s =>
        {x | x ∈ locus short ∧ (∀ i < s, P x i = 0) ∧ (s < 2*b → P x s ≠ 0)}
      let target : ℕ → Set (Y → k) := fun s => {y |
        (∀ i, y (0,i) ≠ 0 → cut s ≤ i ∧ i < 2*a) ∧
        (∀ i, y (1,i) ≠ 0 → s ≤ i ∧ i < 2*b) ∧
        (s < 2*b → y (1,s) ≠ 0) ∧ (∀ i, y (2,i) ≠ 0 → i < s)}
      let regular : {I L : Type} → Set (I → k) → ((I → k) → L → k) → Prop :=
        fun {I L} S f => ∀ j : L, ∃ p q : MvPolynomial I k,
          ∀ x ∈ S, MvPolynomial.eval x q ≠ 0 ∧
            f x j = MvPolynomial.eval x p / MvPolynomial.eval x q
      (∀ x ∈ locus short, ∃! s : ℕ, lo ≤ s ∧ s ≤ 2*b ∧ x ∈ stratum s) ∧
      (∀ s : ℕ, lo ≤ s → s ≤ 2*b →
        dim (stratum s) = ↑(2*a+2*b-cut s) ∧
        ∃ (f : (J → k) → Y → k) (g : (Y → k) → J → k),
          regular (stratum s) f ∧ regular (target s) g ∧
          Set.MapsTo f (stratum s) (target s) ∧ Set.MapsTo g (target s) (stratum s) ∧
          (∀ x ∈ stratum s, g (f x) = x ∧
            ∀ i, f x (0,i) = U x i ∧ f x (1,i) = P x i) ∧
          (∀ y ∈ target s, f (g y) = y)) ∧
      dim (locus short) = ↑(2*a+2*b-cut lo) ∧
      (2 ≤ b → dim (locus short) = ↑((4*a+5*b)/3)) ∧
      ((locus full).Nonempty →
        (∑ i, τ i) ≤ 1 ∧
        Set.MapsTo proj (locus full) (locus short) ∧
        (∀ j : J, ∃ f : MvPolynomial J k, ∀ x ∈ locus full,
          proj x j = MvPolynomial.eval x f) ∧
        (∀ y ∈ locus short,
          dim {x | x ∈ locus full ∧ proj x = y} ≤
            ↑(42 * τ 0 + 22 * τ 1 + 30 * τ 2 + 30 * τ 4)) ∧
        dim (locus full) ≤ ↑((4*a+5*b)/3+42))) := by
  intro k _ _ _ a b τ ha h3 h5 D J Y pair rt flip xs hX ws hW zs hZ core hI roots hR
    short full t rows init hi jet hj act hc locus hl dim proj hp
  change jet = ETS.jet (k := k) at hj
  subst jet
  change proj = ETS.projectWith (k := k) short full xs ws zs at hp
  change xs = ETS.xs at hX
  change ws = ETS.ws at hW
  change core = ETS.core at hI
  subst xs ws core
  change zs = ETS.zs at hZ
  subst zs
  change roots = ETS.roots at hR
  subst roots
  change init = ETS.init k at hi
  subst init
  have he : act = ETS.act (k := k) := by
    rw [hc]
    funext len x f r
    refine Prod.ext (funext fun s => ?_) rfl
    by_cases hr : rt (s-r)
    · have hr' : ETS.rt (s-r) := hr
      simp only [ETS.act, ETS.applyOne, hr, hr', ite_true]
      rfl
    · have hr' : ¬ ETS.rt (s-r) := hr
      simp only [ETS.act, ETS.applyOne, hr, hr', ite_false]
      rfl
  clear hc
  subst act
  change locus = ETS.locus (k := k) at hl
  subst locus
  change proj = ETS.projectWith (k := k) (ETS.short a b) (ETS.full a b τ) ETS.xs ETS.ws ETS.zs at hp
  rw [ETS.projectWith_eq] at hp
  subst proj
  intro read U V P lo cut stratum target regular
  have hshort : short = ETS.short a b := rfl
  have hfull : full = ETS.full a b τ := rfl
  have hdim : dim = ETS.dim (I := ETS.J) (k := k) := rfl
  have hU : U = ETS.U (k := k) := rfl
  have hP : P = ETS.P (k := k) b := rfl
  have hst : stratum = ETS.stratum (k := k) a b := by
    unfold stratum ETS.stratum
    rw [hP, hshort]
  have htgt : target = ETS.target (k := k) a b := rfl
  have hreg : @regular = @ETS.regular k _ := rfl
  rw [hst, htgt, hU, hP, hshort, hfull, hdim, hreg]
  exact ETS.result (k := k) ha h3 h5
