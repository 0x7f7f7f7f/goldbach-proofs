import Mathlib
import Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts.GradedQuotient
import Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts.SuperPBWCount

noncomputable section
open scoped Classical TensorProduct

namespace Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts

def lieSub {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (X : Set V) : ℕ → Submodule K (quadRel K X).Quotient :=
  Nat.rec (motive := fun _ => Submodule K (quadRel K X).Quotient)
    (LinearMap.range (eMap (K := K) X))
    (fun j B => Submodule.span K {z : (quadRel K X).Quotient |
      ∃ (v : V) (b : (quadRel K X).Quotient), b ∈ B ∧
        z = eMap (K := K) X v * b - ((-1 : K) ^ (j + 1)) • (b * eMap (K := K) X v)})

def lDim {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (X : Set V) (m : ℕ) : ℕ :=
  Module.finrank K ↥(lieSub (K := K) X (m - 1))

theorem lieSub_le_wordsSub {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (X : Set V) : ∀ j : ℕ, lieSub (K := K) X j ≤ wordsSub (K := K) X (j + 1)
  | 0 => by
    rintro z ⟨v, rfl⟩
    exact eMap_mem_wordsSub_one X v
  | j + 1 => by
    change Submodule.span K _ ≤ wordsSub X (j + 2)
    rw [Submodule.span_le]
    rintro z ⟨v, b, hb, rfl⟩
    have hb_w : b ∈ wordsSub X (j + 1) := lieSub_le_wordsSub X j hb
    have h1 : eMap X v * b ∈ wordsSub X (j + 2) := by
      have hm := mul_mem_wordsSub X (eMap_mem_wordsSub_one X v) hb_w
      have heq : 1 + (j + 1) = j + 2 := by omega
      rwa [heq] at hm
    have h2 : b * eMap X v ∈ wordsSub X (j + 2) := by
      simpa [Nat.add_assoc] using mul_mem_wordsSub X hb_w (eMap_mem_wordsSub_one X v)
    exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2)

def sbracket {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {X : Set V} (d₁ d₂ : ℕ) (x y : (quadRel K X).Quotient) : (quadRel K X).Quotient :=
  x * y - ((-1 : K) ^ (d₁ * d₂)) • (y * x)

private theorem neg_one_pow_mul_self (K : Type) [Field K] (m : ℕ) :
    (-1 : K) ^ m * (-1 : K) ^ m = 1 := by
  rw [← mul_pow]
  norm_num

private theorem neg_one_pow_even (K : Type) [Field K] {m : ℕ} (hm : m % 2 = 0) :
    (-1 : K) ^ m = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  rw [pow_mul]
  norm_num

private theorem neg_one_pow_odd (K : Type) [Field K] {m : ℕ} (hm : m % 2 = 1) :
    (-1 : K) ^ m = -1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
  rw [pow_add, pow_mul]
  norm_num

private theorem sbracket_zero_left {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {X : Set V} (d₁ d₂ : ℕ) (y : (quadRel K X).Quotient) :
    sbracket (X := X) d₁ d₂ 0 y = 0 := by
  simp [sbracket]

private theorem sbracket_add_left {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {X : Set V} (d₁ d₂ : ℕ) (x₁ x₂ y : (quadRel K X).Quotient) :
    sbracket (X := X) d₁ d₂ (x₁ + x₂) y =
      sbracket d₁ d₂ x₁ y + sbracket d₁ d₂ x₂ y := by
  dsimp [sbracket]
  rw [add_mul, mul_add, smul_add]
  abel

private theorem sbracket_smul_left {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {X : Set V} (d₁ d₂ : ℕ) (c : K) (x y : (quadRel K X).Quotient) :
    sbracket (X := X) d₁ d₂ (c • x) y = c • sbracket d₁ d₂ x y := by
  dsimp [sbracket]
  rw [smul_mul_assoc, mul_smul_comm, smul_sub, smul_comm]

private theorem sbracket_jacobi_one {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {X : Set V} (d₂ d₃ : ℕ) (a b y : (quadRel K X).Quotient) :
    sbracket (X := X) (1 + d₂) d₃ (sbracket 1 d₂ a b) y =
      sbracket 1 (d₂ + d₃) a (sbracket d₂ d₃ b y) -
        ((-1 : K) ^ d₂) • sbracket d₂ (1 + d₃) b (sbracket 1 d₃ a y) := by
  dsimp [sbracket]
  have h1 : (1 + d₂) * d₃ = d₃ + d₂ * d₃ := by ring
  have h2 : 1 * d₂ = d₂ := Nat.one_mul d₂
  have h3 : 1 * (d₂ + d₃) = d₂ + d₃ := Nat.one_mul _
  have h4 : d₂ * (1 + d₃) = d₂ + d₂ * d₃ := by ring
  have h5 : 1 * d₃ = d₃ := Nat.one_mul d₃
  rw [h1, h2, h3, h4, h5, pow_add, pow_add, pow_add]
  set e₂ : K := (-1 : K) ^ d₂
  set e₃ : K := (-1 : K) ^ d₃
  set η : K := (-1 : K) ^ (d₂ * d₃)
  have he₂ : e₂ * e₂ = 1 := neg_one_pow_mul_self K d₂
  simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  have hc1 : e₃ * (η * e₂) = e₂ * (e₃ * η) := by ring
  have hc2 : e₂ * (e₂ * η) = η := by
    calc e₂ * (e₂ * η) = (e₂ * e₂) * η := by ring
    _ = η := by rw [he₂, one_mul]
  have hc3 : e₂ * (e₂ * (η * e₃)) = e₃ * η := by
    calc e₂ * (e₂ * (η * e₃)) = (e₂ * e₂) * (e₃ * η) := by ring
    _ = e₃ * η := by rw [he₂, one_mul]
  rw [hc1, hc3, hc2]
  abel

private theorem sbracket_one_mem_lieSub {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {X : Set V} {j : ℕ} (v : V) {y : (quadRel K X).Quotient}
    (hy : y ∈ lieSub (K := K) X j) :
    sbracket 1 (j + 1) (eMap (K := K) X v) y ∈ lieSub (K := K) X (j + 1) := by
  change sbracket 1 (j + 1) (eMap X v) y ∈ Submodule.span K _
  apply Submodule.subset_span
  refine ⟨v, y, hy, ?_⟩
  dsimp [sbracket]
  rw [Nat.one_mul]

theorem sbracket_mem_lieSub {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {X : Set V} :
    ∀ {i j : ℕ} {x y : (quadRel K X).Quotient},
      x ∈ lieSub (K := K) X i → y ∈ lieSub (K := K) X j →
      sbracket (i + 1) (j + 1) x y ∈ lieSub (K := K) X (i + j + 1)
  | 0, j, x, y, hx, hy => by
    rcases hx with ⟨v, rfl⟩
    simpa using sbracket_one_mem_lieSub v hy
  | k + 1, j, x, y, hx, hy => by
    have ih : ∀ {j' : ℕ} {u w : (quadRel K X).Quotient},
        u ∈ lieSub (K := K) X k → w ∈ lieSub (K := K) X j' →
        sbracket (k + 1) (j' + 1) u w ∈ lieSub (K := K) X (k + j' + 1) :=
      fun hu hw => sbracket_mem_lieSub (i := k) hu hw
    change x ∈ Submodule.span K _ at hx
    refine Submodule.span_induction
      (p := fun x _ => sbracket (k + 2) (j + 1) x y ∈ lieSub X (k + 1 + j + 1))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨v, b, hb, rfl⟩
      have hgen : eMap X v * b - ((-1 : K) ^ (k + 1)) • (b * eMap X v) =
          sbracket 1 (k + 1) (eMap X v) b := by
        dsimp [sbracket]
        rw [Nat.one_mul]
      have hk2 : k + 2 = 1 + (k + 1) := by omega
      rw [hgen, hk2, sbracket_jacobi_one]
      have hby : sbracket (k + 1) (j + 1) b y ∈ lieSub X (k + j + 1) := ih hb hy
      have hT2 : sbracket 1 ((k + 1) + (j + 1)) (eMap X v) (sbracket (k + 1) (j + 1) b y) ∈
          lieSub X (k + 1 + j + 1) := by
        have hd : (k + 1) + (j + 1) = (k + j + 1) + 1 := by omega
        have hd' : (k + j + 1) + 1 = k + 1 + j + 1 := by omega
        rw [hd]
        simpa [hd'] using sbracket_one_mem_lieSub v hby
      have hay : sbracket 1 (j + 1) (eMap X v) y ∈ lieSub X (j + 1) :=
        sbracket_one_mem_lieSub v hy
      have hT3 : sbracket (k + 1) (1 + (j + 1)) b (sbracket 1 (j + 1) (eMap X v) y) ∈
          lieSub X (k + 1 + j + 1) := by
        have hd : 1 + (j + 1) = (j + 1) + 1 := by omega
        have hd' : k + (j + 1) + 1 = k + 1 + j + 1 := by omega
        rw [hd]
        simpa [hd'] using ih hb hay
      exact Submodule.sub_mem _ hT2 (Submodule.smul_mem _ _ hT3)
    · rw [sbracket_zero_left]
      exact Submodule.zero_mem _
    · intro u₁ u₂ _ _ ih₁ ih₂
      rw [sbracket_add_left]
      exact Submodule.add_mem _ ih₁ ih₂
    · intro c u _ ihu
      rw [sbracket_smul_left]
      exact Submodule.smul_mem _ c ihu

theorem sq_mem_lieSub_of_odd {K V : Type} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {X : Set V} {d : ℕ} (_hd1 : 1 ≤ d) (hodd : d % 2 = 1)
    {z : (quadRel K X).Quotient} (hz : z ∈ lieSub (K := K) X (d - 1)) :
    z * z ∈ lieSub (K := K) X (2 * d - 1) := by
  have hbr := sbracket_mem_lieSub hz hz
  have hd_eq : (d - 1) + 1 = d := by omega
  have hd2_eq : (d - 1) + (d - 1) + 1 = 2 * d - 1 := by omega
  rw [hd_eq, hd2_eq] at hbr
  have hdd_odd : (d * d) % 2 = 1 := by
    rw [Nat.mul_mod, hodd]
  have hpow : (-1 : K) ^ (d * d) = -1 := neg_one_pow_odd K hdd_odd
  have hsbr_eq : sbracket d d z z = (2 : K) • (z * z) := by
    dsimp [sbracket]
    rw [hpow, sub_eq_iff_eq_add, ← add_smul, show (2 : K) + (-1 : K) = 1 by norm_num, one_smul]
  rw [hsbr_eq] at hbr
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hinv : (2 : K)⁻¹ • ((2 : K) • (z * z)) = z * z := by
    rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  rw [← hinv]
  exact Submodule.smul_mem _ _ hbr

section PBWBasis

variable {K V A : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype A] [DecidableEq A]

theorem finiteDimensional_lieSub (B : Module.Basis A K V) (X : Set V) (j : ℕ) :
    FiniteDimensional K ↥(lieSub (K := K) X j) := by
  have : FiniteDimensional K ↥(wordsSub (K := K) X (j + 1)) :=
    finiteDimensional_wordsSub B X (j + 1)
  exact FiniteDimensional.of_injective (V₂ := ↥(wordsSub (K := K) X (j + 1)))
    (Submodule.inclusion (lieSub_le_wordsSub X j))
    (Submodule.inclusion_injective (lieSub_le_wordsSub X j))

def basisL (B : Module.Basis A K V) (X : Set V) (d : ℕ) :
    Module.Basis (Fin (lDim (K := K) X d)) K ↥(lieSub (K := K) X (d - 1)) :=
  letI : FiniteDimensional K ↥(lieSub (K := K) X (d - 1)) :=
    finiteDimensional_lieSub B X (d - 1)
  letI : Module.Free K ↥(lieSub (K := K) X (d - 1)) :=
    Module.Free.of_divisionRing K ↥(lieSub (K := K) X (d - 1))
  Module.finBasis K ↥(lieSub (K := K) X (d - 1))

def genVal (B : Module.Basis A K V) (X : Set V)
    (g : GenIdx (lDim (K := K) X)) : (quadRel K X).Quotient :=
  (basisL B X g.deg g.idx).val

theorem genVal_mem_lieSub (B : Module.Basis A K V) (X : Set V)
    (g : GenIdx (lDim (K := K) X)) :
    genVal B X g ∈ lieSub (K := K) X (g.deg - 1) :=
  (basisL B X g.deg g.idx).property

theorem genVal_mem_wordsSub (B : Module.Basis A K V) (X : Set V)
    (g : GenIdx (lDim (K := K) X)) :
    genVal B X g ∈ wordsSub (K := K) X g.deg := by
  have h := lieSub_le_wordsSub X (g.deg - 1) (genVal_mem_lieSub B X g)
  have hd : g.deg - 1 + 1 = g.deg := Nat.sub_add_cancel g.hdeg
  rwa [hd] at h

def wordVal (B : Module.Basis A K V) (X : Set V)
    (w : List (GenIdx (lDim (K := K) X))) : (quadRel K X).Quotient :=
  (w.map (genVal B X)).prod

@[simp]
theorem wordVal_nil (B : Module.Basis A K V) (X : Set V) :
    wordVal B X [] = 1 := rfl

@[simp]
theorem wordVal_cons (B : Module.Basis A K V) (X : Set V)
    (g : GenIdx (lDim (K := K) X)) (w : List (GenIdx (lDim (K := K) X))) :
    wordVal B X (g :: w) = genVal B X g * wordVal B X w := rfl

theorem wordVal_append (B : Module.Basis A K V) (X : Set V)
    (w₁ w₂ : List (GenIdx (lDim (K := K) X))) :
    wordVal B X (w₁ ++ w₂) = wordVal B X w₁ * wordVal B X w₂ := by
  simp [wordVal]

theorem wordVal_mem_wordsSub (B : Module.Basis A K V) (X : Set V)
    (w : List (GenIdx (lDim (K := K) X))) :
    wordVal B X w ∈ wordsSub (K := K) X (wordDeg w) := by
  induction w with
  | nil => exact one_mem_wordsSub_zero X
  | cons g tl ih =>
    rw [wordVal_cons, wordDeg_cons]
    exact mul_mem_wordsSub X (genVal_mem_wordsSub B X g) ih

def pbwSpan (B : Module.Basis A K V) (X : Set V) (n : ℕ) :
    Submodule K (quadRel K X).Quotient :=
  Submodule.span K (Set.range fun w :
    {w : List (GenIdx (lDim (K := K) X)) // IsSuperPBW w ∧ wordDeg w = n} =>
    wordVal B X w.val)

private theorem lieSub_eq_sum_genVal (B : Module.Basis A K V) (X : Set V)
    {d : ℕ} (hd : 1 ≤ d) {z : (quadRel K X).Quotient}
    (hz : z ∈ lieSub (K := K) X (d - 1)) :
    z = ∑ i : Fin (lDim (K := K) X d),
      ((basisL B X d).repr ⟨z, hz⟩ i) • genVal B X ⟨d, hd, i⟩ := by
  have hrepr := congrArg (lieSub (K := K) X (d - 1)).subtype
    ((basisL B X d).sum_repr ⟨z, hz⟩).symm
  change z = (lieSub (K := K) X (d - 1)).subtype _ at hrepr
  exact hrepr.trans (by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => rfl)

private def invCount {l : ℕ → ℕ} : List (GenIdx l) → ℕ
  | [] => 0
  | a :: tl => (tl.filter (fun b => decide (¬ superChainRel a b))).length + invCount tl

private theorem invCount_swap_head {l : ℕ → ℕ} (a b : GenIdx l)
    (post : List (GenIdx l)) (hba : b < a) :
    invCount (b :: a :: post) < invCount (a :: b :: post) := by
  have hnot_ab : ¬ superChainRel a b := fun hab =>
    not_lt_of_ge (superChainRel_le hab) hba
  have hab' : superChainRel b a := superChainRel_of_lt hba
  simp only [invCount, List.filter_cons, hnot_ab, hab', not_false_eq_true, not_true_eq_false,
    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
  omega

private theorem invCount_append_lt_of_perm {l : ℕ → ℕ} (pre : List (GenIdx l))
    {u v : List (GenIdx l)} (hp : u.Perm v) (hlt : invCount u < invCount v) :
    invCount (pre ++ u) < invCount (pre ++ v) := by
  induction pre with
  | nil => simpa using hlt
  | cons x tl ih =>
    have hperm' : (tl ++ u).Perm (tl ++ v) := List.Perm.append_left tl hp
    have hflen : ((tl ++ u).filter (fun b => decide (¬ superChainRel x b))).length =
        ((tl ++ v).filter (fun b => decide (¬ superChainRel x b))).length :=
      (hperm'.filter _).length_eq
    simp only [List.cons_append, invCount]
    omega

private theorem exists_bad_adj_of_not_isSuperPBW {l : ℕ → ℕ} :
    ∀ {w : List (GenIdx l)}, ¬ IsSuperPBW w →
      ∃ pre a b post, w = pre ++ a :: b :: post ∧ ¬ superChainRel a b
  | [], h => absurd List.isChain_nil h
  | [_], h => absurd (List.isChain_singleton _) h
  | a :: b :: rest, h => by
    by_cases hab : superChainRel a b
    · have htail : ¬ IsSuperPBW (b :: rest) := fun hrest =>
        h (List.IsChain.cons_cons hab hrest)
      obtain ⟨pre, x, y, post, heq, hxy⟩ := exists_bad_adj_of_not_isSuperPBW htail
      exact ⟨a :: pre, x, y, post, by simp [heq], hxy⟩
    · exact ⟨[], a, b, rest, rfl, hab⟩

theorem wordVal_mem_pbwSpan [CharZero K] (B : Module.Basis A K V) (X : Set V) :
    ∀ w : List (GenIdx (lDim (K := K) X)),
      wordVal B X w ∈ pbwSpan B X (wordDeg w) := by
  suffices hmain : ∀ L : ℕ, ∀ I : ℕ,
      ∀ w : List (GenIdx (lDim (K := K) X)),
        w.length = L → invCount w = I →
        wordVal B X w ∈ pbwSpan B X (wordDeg w) by
    intro w
    exact hmain w.length (invCount w) w rfl rfl
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ihL =>
    intro I
    induction I using Nat.strong_induction_on with
    | ind I ihI =>
      intro w hL hI
      by_cases hpbw : IsSuperPBW w
      · apply Submodule.subset_span
        exact ⟨⟨w, hpbw, rfl⟩, rfl⟩
      · obtain ⟨pre, a, b, post, rfl, hbad⟩ := exists_bad_adj_of_not_isSuperPBW hpbw
        have hba_le : b ≤ a := by
          by_contra hnot
          exact hbad (superChainRel_of_lt (lt_of_not_ge hnot))
        have hprod_split : wordVal B X (pre ++ a :: b :: post) =
            wordVal B X pre * (genVal B X a * genVal B X b) * wordVal B X post := by
          rw [wordVal_append, wordVal_cons, wordVal_cons]
          simp only [mul_assoc]
        by_cases heq : b = a
        · subst heq
          have hodd : b.deg % 2 = 1 := by
            by_contra hev
            apply hbad
            unfold superChainRel
            rw [ite_eq_right hev]
          have hsq : genVal B X b * genVal B X b ∈ lieSub X ((2 * b.deg) - 1) :=
            sq_mem_lieSub_of_odd b.hdeg hodd (genVal_mem_lieSub B X b)
          have h2deg : 1 ≤ 2 * b.deg := by
            have := b.hdeg; omega
          rw [hprod_split, lieSub_eq_sum_genVal B X h2deg hsq,
            Finset.mul_sum, Finset.sum_mul]
          refine Submodule.sum_mem _ fun i _ => ?_
          rw [mul_smul_comm, smul_mul_assoc]
          apply Submodule.smul_mem
          let w' := pre ++ (⟨2 * b.deg, h2deg, i⟩ : GenIdx (lDim X)) :: post
          have hw'_val : wordVal B X pre * genVal B X ⟨2 * b.deg, h2deg, i⟩ *
              wordVal B X post = wordVal B X w' := by
            dsimp [w']
            rw [wordVal_append, wordVal_cons]
            simp only [mul_assoc]
          have hw'_deg : wordDeg (pre ++ b :: b :: post) = wordDeg w' := by
            dsimp [w']
            simp only [wordDeg_append, wordDeg_cons]
            omega
          have hw'_len : w'.length < L := by
            rw [← hL]
            dsimp [w']
            simp only [List.length_append, List.length_cons]
            omega
          rw [hw'_val, hw'_deg]
          exact ihL w'.length hw'_len (invCount w') w' rfl rfl
        · have hba : b < a := lt_of_le_of_ne hba_le heq
          have hcomm : genVal B X a * genVal B X b =
              ((-1 : K) ^ (a.deg * b.deg)) • (genVal B X b * genVal B X a) +
                sbracket a.deg b.deg (genVal B X a) (genVal B X b) := by
            dsimp [sbracket]
            abel
          rw [hprod_split, hcomm, mul_add, add_mul]
          apply Submodule.add_mem
          · rw [mul_smul_comm, smul_mul_assoc]
            apply Submodule.smul_mem
            let w₁ := pre ++ b :: a :: post
            have hw₁_val : wordVal B X pre * (genVal B X b * genVal B X a) *
                wordVal B X post = wordVal B X w₁ := by
              dsimp [w₁]
              rw [wordVal_append, wordVal_cons, wordVal_cons]
              simp only [mul_assoc]
            have hw₁_deg : wordDeg (pre ++ a :: b :: post) = wordDeg w₁ := by
              dsimp [w₁]
              simp only [wordDeg_append, wordDeg_cons]
              omega
            have hw₁_len : w₁.length = L := by
              rw [← hL]
              dsimp [w₁]
              simp only [List.length_append, List.length_cons]
            have hw₁_inv : invCount w₁ < I := by
              rw [← hI]
              dsimp [w₁]
              exact invCount_append_lt_of_perm pre (List.Perm.swap a b post)
                (invCount_swap_head a b post hba)
            rw [hw₁_val, hw₁_deg]
            exact ihI (invCount w₁) hw₁_inv w₁ hw₁_len rfl
          · have hab_deg : 1 ≤ a.deg + b.deg := by
              have := a.hdeg; omega
            have hsbr : sbracket a.deg b.deg (genVal B X a) (genVal B X b) ∈
                lieSub X ((a.deg + b.deg) - 1) := by
              have h := sbracket_mem_lieSub (genVal_mem_lieSub B X a)
                (genVal_mem_lieSub B X b)
              have ha1 : (a.deg - 1) + 1 = a.deg := Nat.sub_add_cancel a.hdeg
              have hb1 : (b.deg - 1) + 1 = b.deg := Nat.sub_add_cancel b.hdeg
              have hab1 : (a.deg - 1) + (b.deg - 1) + 1 = (a.deg + b.deg) - 1 := by
                have := a.hdeg; have := b.hdeg; omega
              rwa [ha1, hb1, hab1] at h
            rw [lieSub_eq_sum_genVal B X hab_deg hsbr, Finset.mul_sum, Finset.sum_mul]
            refine Submodule.sum_mem _ fun i _ => ?_
            rw [mul_smul_comm, smul_mul_assoc]
            apply Submodule.smul_mem
            let w₂ := pre ++ (⟨a.deg + b.deg, hab_deg, i⟩ : GenIdx (lDim X)) :: post
            have hw₂_val : wordVal B X pre * genVal B X ⟨a.deg + b.deg, hab_deg, i⟩ *
                wordVal B X post = wordVal B X w₂ := by
              dsimp [w₂]
              rw [wordVal_append, wordVal_cons]
              simp only [mul_assoc]
            have hw₂_deg : wordDeg (pre ++ a :: b :: post) = wordDeg w₂ := by
              dsimp [w₂]
              simp only [wordDeg_append, wordDeg_cons]
              omega
            have hw₂_len : w₂.length < L := by
              rw [← hL]
              dsimp [w₂]
              simp only [List.length_append, List.length_cons]
              omega
            rw [hw₂_val, hw₂_deg]
            exact ihL w₂.length hw₂_len (invCount w₂) w₂ rfl rfl

theorem pbwSpan_eq_wordsSub [CharZero K] (B : Module.Basis A K V) (X : Set V) (n : ℕ) :
    pbwSpan B X n = wordsSub (K := K) X n := by
  apply le_antisymm
  · unfold pbwSpan
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have hw := wordVal_mem_wordsSub B X w.val
    rwa [w.2.2] at hw
  · have hlist : ∀ vs : List V,
        (vs.map (eMap (K := K) X)).prod ∈ pbwSpan B X vs.length := by
      intro vs
      induction vs with
      | nil =>
        apply Submodule.subset_span
        exact ⟨⟨[], List.isChain_nil, rfl⟩, rfl⟩
      | cons v tl ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons]
        have hv : eMap (K := K) X v ∈ lieSub (K := K) X (1 - 1) := ⟨v, rfl⟩
        rw [lieSub_eq_sum_genVal B X le_rfl hv, Finset.sum_mul]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [smul_mul_assoc]
        apply Submodule.smul_mem
        refine Submodule.span_induction
          (p := fun z _ => genVal B X ⟨1, le_rfl, i⟩ * z ∈ pbwSpan B X (tl.length + 1))
          ?_ ?_ ?_ ?_ ih
        · rintro _ ⟨w, rfl⟩
          dsimp only
          rw [← wordVal_cons]
          have hdeg : tl.length + 1 = wordDeg (⟨1, le_rfl, i⟩ :: w.val) := by
            rw [wordDeg_cons, w.2.2]
            dsimp only
            omega
          rw [hdeg]
          exact wordVal_mem_pbwSpan B X _
        · rw [mul_zero]
          exact Submodule.zero_mem _
        · intro x y _ _ ihx ihy
          rw [mul_add]
          exact Submodule.add_mem _ ihx ihy
        · intro c x _ ihx
          rw [mul_smul_comm]
          exact Submodule.smul_mem _ c ihx
    unfold wordsSub
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    dsimp only
    have hofFn : (List.ofFn fun j => eMap (K := K) X (v j)) =
        (List.ofFn v).map (eMap (K := K) X) := by
      rw [List.map_ofFn]
      rfl
    rw [hofFn]
    simpa [List.length_ofFn] using hlist (List.ofFn v)

private theorem tprod_hom_ext {R M N P : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    [Module R M] [Module R N] [Module R P]
    {f g : M ⊗[R] N →ₗ[R] P}
    (h : ∀ x y, f (x ⊗ₜ[R] y) = g (x ⊗ₜ[R] y)) : f = g := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact h x y
  | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]

private def parityPow (X : Set V) (p : ℕ) :
    (quadRel K X).Quotient →ₗ[K] (quadRel K X).Quotient :=
  if p % 2 = 1 then (parityQ (K := K) X).toLinearMap else LinearMap.id

private theorem parityPow_apply_one (X : Set V) (p : ℕ) :
    parityPow (K := K) X p 1 = 1 := by
  unfold parityPow
  split_ifs
  · exact map_one (parityQ X)
  · rfl

private theorem parityPow_add_apply (X : Set V) (p q : ℕ)
    (x : (quadRel K X).Quotient) :
    parityPow (K := K) X p (parityPow (K := K) X q x) =
      parityPow (K := K) X (p + q) x := by
  unfold parityPow
  by_cases hp : p % 2 = 1 <;> by_cases hq : q % 2 = 1
  · have hpq : (p + q) % 2 ≠ 1 := by omega
    rw [ite_eq_left hp, ite_eq_left hq, ite_eq_right hpq]
    exact parityQ_involutive X x
  · have hpq : (p + q) % 2 = 1 := by omega
    rw [ite_eq_left hp, ite_eq_right hq, ite_eq_left hpq]
    rfl
  · have hpq : (p + q) % 2 = 1 := by omega
    rw [ite_eq_right hp, ite_eq_left hq, ite_eq_left hpq]
    rfl
  · have hpq : (p + q) % 2 ≠ 1 := by omega
    rw [ite_eq_right hp, ite_eq_right hq, ite_eq_right hpq]
    rfl

private theorem parityPow_of_mem_wordsSub (X : Set V) (p : ℕ) {q : ℕ}
    {b : (quadRel K X).Quotient} (hb : b ∈ wordsSub (K := K) X q) :
    parityPow (K := K) X p b = ((-1 : K) ^ (p * q)) • b := by
  unfold parityPow
  by_cases hp : p % 2 = 1
  · rw [ite_eq_left hp]
    change parityQ X b = ((-1 : K) ^ (p * q)) • b
    rw [parityQ_of_mem_wordsSub X hb]
    congr 1
    by_cases hq : q % 2 = 1
    · have hpq : (p * q) % 2 = 1 := by rw [Nat.mul_mod, hp, hq]
      rw [neg_one_pow_odd K hq, neg_one_pow_odd K hpq]
    · have hq0 : q % 2 = 0 := by omega
      have hpq0 : (p * q) % 2 = 0 := by rw [Nat.mul_mod, hq0, Nat.mul_zero]
      rw [neg_one_pow_even K hq0, neg_one_pow_even K hpq0]
  · rw [ite_eq_right hp]
    have hp0 : p % 2 = 0 := by omega
    have hpq0 : (p * q) % 2 = 0 := by rw [Nat.mul_mod, hp0, Nat.zero_mul]
    rw [neg_one_pow_even K hpq0, one_smul]
    rfl

private theorem parityPow_mul_of_mem_wordsSub (X : Set V) (p : ℕ) {q : ℕ}
    {b : (quadRel K X).Quotient} (hb : b ∈ wordsSub (K := K) X q)
    (x : (quadRel K X).Quotient) :
    parityPow (K := K) X p (b * x) =
      ((-1 : K) ^ (p * q)) • (b * parityPow (K := K) X p x) := by
  unfold parityPow
  by_cases hp : p % 2 = 1
  · rw [ite_eq_left hp]
    change parityQ X (b * x) = ((-1 : K) ^ (p * q)) • (b * parityQ X x)
    rw [map_mul]
    have hpb : parityQ X b = ((-1 : K) ^ (p * q)) • b := by
      have h := parityPow_of_mem_wordsSub X p hb
      unfold parityPow at h
      rwa [ite_eq_left hp] at h
    rw [hpb, smul_mul_assoc]
  · rw [ite_eq_right hp]
    change b * x = ((-1 : K) ^ (p * q)) • (b * x)
    have hp0 : p % 2 = 0 := by omega
    have hpq0 : (p * q) % 2 = 0 := by rw [Nat.mul_mod, hp0, Nat.zero_mul]
    rw [neg_one_pow_even K hpq0, one_smul]

private def leftMulOp {X : Set V} (a : (quadRel K X).Quotient) :
    Module.End K ((quadRel K X).Quotient ⊗[K] (quadRel K X).Quotient) :=
  TensorProduct.map (LinearMap.mulLeft K a) LinearMap.id

private def rightDegOp (X : Set V) (p : ℕ) (a : (quadRel K X).Quotient) :
    Module.End K ((quadRel K X).Quotient ⊗[K] (quadRel K X).Quotient) :=
  TensorProduct.map (parityPow (K := K) X p) (LinearMap.mulLeft K a)

private theorem leftMulOp_zero {X : Set V} :
    leftMulOp (K := K) (X := X) 0 = 0 := by
  apply tprod_hom_ext
  intro x y
  simp [leftMulOp]

private theorem leftMulOp_add {X : Set V} (a b : (quadRel K X).Quotient) :
    leftMulOp (X := X) (a + b) = leftMulOp a + leftMulOp b := by
  apply tprod_hom_ext
  intro x y
  simp [leftMulOp, add_mul, TensorProduct.add_tmul]

private theorem leftMulOp_smul {X : Set V} (c : K) (a : (quadRel K X).Quotient) :
    leftMulOp (X := X) (c • a) = c • leftMulOp a := by
  apply tprod_hom_ext
  intro x y
  simp [leftMulOp, TensorProduct.smul_tmul']

private theorem rightDegOp_zero (X : Set V) (p : ℕ) :
    rightDegOp (K := K) X p 0 = 0 := by
  apply tprod_hom_ext
  intro x y
  simp [rightDegOp]

private theorem rightDegOp_add (X : Set V) (p : ℕ) (a b : (quadRel K X).Quotient) :
    rightDegOp (K := K) X p (a + b) = rightDegOp X p a + rightDegOp X p b := by
  apply tprod_hom_ext
  intro x y
  simp [rightDegOp, add_mul, TensorProduct.tmul_add]

private theorem rightDegOp_smul (X : Set V) (p : ℕ) (c : K)
    (a : (quadRel K X).Quotient) :
    rightDegOp (K := K) X p (c • a) = c • rightDegOp X p a := by
  apply tprod_hom_ext
  intro x y
  simp [rightDegOp]

private theorem leftMulOp_mul_leftMulOp {X : Set V}
    (a b : (quadRel K X).Quotient) :
    leftMulOp (X := X) a * leftMulOp b = leftMulOp (a * b) := by
  apply tprod_hom_ext
  intro x y
  simp [leftMulOp]

private theorem rightDegOp_mul_rightDegOp (X : Set V) (p q : ℕ)
    (a b : (quadRel K X).Quotient) :
    rightDegOp (K := K) X p a * rightDegOp X q b = rightDegOp X (p + q) (a * b) := by
  apply tprod_hom_ext
  intro x y
  simp [rightDegOp, parityPow_add_apply]

private theorem rightDegOp_mul_leftMulOp (X : Set V) (p : ℕ) {q : ℕ}
    (a : (quadRel K X).Quotient) {b : (quadRel K X).Quotient}
    (hb : b ∈ wordsSub (K := K) X q) :
    rightDegOp (K := K) X p a * leftMulOp b =
      ((-1 : K) ^ (p * q)) • (leftMulOp b * rightDegOp X p a) := by
  apply tprod_hom_ext
  intro x y
  simp [leftMulOp, rightDegOp, parityPow_mul_of_mem_wordsSub X p hb,
    TensorProduct.smul_tmul']

private def deltaPhi (X : Set V) :
    V →ₗ[K] Module.End K ((quadRel K X).Quotient ⊗[K] (quadRel K X).Quotient) where
  toFun v := leftMulOp (eMap (K := K) X v) + rightDegOp X 1 (eMap (K := K) X v)
  map_add' v₁ v₂ := by
    rw [map_add, leftMulOp_add, rightDegOp_add]
    ac_rfl
  map_smul' c v := by
    rw [map_smul, leftMulOp_smul, rightDegOp_smul, smul_add]
    rfl

private theorem deltaPhi_sq_zero (X : Set V) {v : V} (hv : v ∈ X) :
    deltaPhi (K := K) X v * deltaPhi (K := K) X v = 0 := by
  dsimp [deltaPhi]
  rw [mul_add, add_mul, add_mul, leftMulOp_mul_leftMulOp, rightDegOp_mul_rightDegOp,
    rightDegOp_mul_leftMulOp X 1 _ (eMap_mem_wordsSub_one X v),
    eMap_sq_zero hv, leftMulOp_zero, rightDegOp_zero]
  simp only [Nat.mul_one, pow_one, zero_add, add_zero]
  set M := leftMulOp (eMap (K := K) X v) * rightDegOp X 1 (eMap (K := K) X v)
  calc (-1 : K) • M + M = (-1 : K) • M + (1 : K) • M := by rw [one_smul]
    _ = ((-1 : K) + (1 : K)) • M := (add_smul _ _ _).symm
    _ = 0 := by norm_num

private theorem deltaPhi_apply (X : Set V) (v : V) :
    deltaPhi (K := K) X v =
      leftMulOp (eMap (K := K) X v) + rightDegOp X 1 (eMap (K := K) X v) := rfl

private def deltaOp (X : Set V) :
    (quadRel K X).Quotient →ₐ[K]
      Module.End K ((quadRel K X).Quotient ⊗[K] (quadRel K X).Quotient) :=
  liftQuadAlgHom (K := K)
    (B := Module.End K ((quadRel K X).Quotient ⊗[K] (quadRel K X).Quotient))
    X (deltaPhi (K := K) X) (fun _ hv => deltaPhi_sq_zero (K := K) X hv)

private theorem deltaOp_eMap (X : Set V) (v : V) :
    deltaOp (K := K) X (eMap (K := K) X v) =
      leftMulOp (eMap (K := K) X v) + rightDegOp X 1 (eMap (K := K) X v) :=
  Eq.trans
    (liftQuadAlgHom_eMap (K := K)
      (B := Module.End K ((quadRel K X).Quotient ⊗[K] (quadRel K X).Quotient))
      X (deltaPhi (K := K) X) (fun _ hv => deltaPhi_sq_zero (K := K) X hv) v)
    (deltaPhi_apply (K := K) X v)

private theorem deltaOp_of_mem_lieSub (X : Set V)
    {j : ℕ} {z : (quadRel K X).Quotient}
    (hz : z ∈ lieSub (K := K) X j) :
    deltaOp X z = leftMulOp z + rightDegOp X (j + 1) z := by
  induction j generalizing z with
  | zero =>
    rcases hz with ⟨v, rfl⟩
    exact deltaOp_eMap X v
  | succ j ih =>
    change z ∈ Submodule.span K _ at hz
    refine Submodule.span_induction
      (p := fun z _ => deltaOp X z = leftMulOp z + rightDegOp X (j + 2) z)
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨v, b, hb, rfl⟩
      set a := eMap (K := K) X v
      set ε : K := (-1 : K) ^ (j + 1)
      have hε : ε * ε = 1 := neg_one_pow_mul_self K (j + 1)
      have ha_op : deltaOp X a = leftMulOp a + rightDegOp X 1 a :=
        deltaOp_eMap X v
      have hb_op : deltaOp X b = leftMulOp b + rightDegOp X (j + 1) b := ih hb
      have hb_w : b ∈ wordsSub X (j + 1) := lieSub_le_wordsSub X j hb
      have ha_w : a ∈ wordsSub X 1 := eMap_mem_wordsSub_one X v
      have hz_eq : a * b - ε • (b * a) = a * b + (-ε) • (b * a) := by
        rw [sub_eq_add_neg]
        congr 1
        exact (eq_neg_of_add_eq_zero_left
          (by rw [← add_smul, neg_add_cancel, zero_smul])).symm
      rw [hz_eq, map_add, map_smul, map_mul, map_mul, ha_op, hb_op,
        leftMulOp_add, leftMulOp_smul, rightDegOp_add, rightDegOp_smul]
      rw [mul_add, add_mul, add_mul, mul_add, add_mul, add_mul,
        leftMulOp_mul_leftMulOp, leftMulOp_mul_leftMulOp,
        rightDegOp_mul_rightDegOp, rightDegOp_mul_rightDegOp,
        rightDegOp_mul_leftMulOp X 1 a hb_w,
        rightDegOp_mul_leftMulOp X (j + 1) b ha_w]
      have h1 : 1 * (j + 1) = j + 1 := Nat.one_mul _
      have h2 : (j + 1) * 1 = j + 1 := Nat.mul_one _
      have h3 : 1 + (j + 1) = j + 2 := by omega
      have h4 : (j + 1) + 1 = j + 2 := by omega
      rw [h1, h2, h3, h4]
      change ((leftMulOp (a * b) + ε • (leftMulOp b * rightDegOp X 1 a)) +
          (leftMulOp a * rightDegOp X (j + 1) b + rightDegOp X (j + 2) (a * b))) +
        (-ε) • ((leftMulOp (b * a) + ε • (leftMulOp a * rightDegOp X (j + 1) b)) +
          (leftMulOp b * rightDegOp X 1 a + rightDegOp X (j + 2) (b * a))) = _
      rw [smul_add, smul_add, smul_add, smul_smul]
      set C₁ := leftMulOp a * rightDegOp X (j + 1) b
      set C₂ := leftMulOp b * rightDegOp X 1 a
      set L₁ := leftMulOp (a * b)
      set L₂ := (-ε) • leftMulOp (b * a)
      set R₁ := rightDegOp X (j + 2) (a * b)
      set R₂ := (-ε) • rightDegOp X (j + 2) (b * a)
      have hC₁ : C₁ + (-ε * ε) • C₁ = 0 := by
        have hc : -ε * ε = -1 := by rw [neg_mul, hε]
        rw [hc]
        calc C₁ + (-1 : K) • C₁ = (1 : K) • C₁ + (-1 : K) • C₁ := by rw [one_smul]
          _ = ((1 : K) + (-1 : K)) • C₁ := (add_smul _ _ _).symm
          _ = 0 := by norm_num
      have hC₂ : ε • C₂ + (-ε) • C₂ = 0 := by
        rw [← add_smul, add_neg_cancel, zero_smul]
      calc ((L₁ + ε • C₂) + (C₁ + R₁)) + ((L₂ + (-ε * ε) • C₁) + ((-ε) • C₂ + R₂))
          = ((L₁ + L₂) + (R₁ + R₂)) + (C₁ + (-ε * ε) • C₁) + (ε • C₂ + (-ε) • C₂) := by
            ac_rfl
        _ = (L₁ + L₂) + (R₁ + R₂) := by rw [hC₁, hC₂, add_zero, add_zero]
    · simp [leftMulOp_zero, rightDegOp_zero]
    · intro x y _ _ ihx ihy
      rw [map_add, ihx, ihy, leftMulOp_add, rightDegOp_add]
      ac_rfl
    · intro c x _ ihx
      rw [map_smul, ihx, leftMulOp_smul, rightDegOp_smul, smul_add]

private def posSplits (K : Type) [Field K] {l : ℕ → ℕ} :
    List (GenIdx l) → List (K × List (GenIdx l) × List (GenIdx l))
  | [] => []
  | b :: tl =>
    ((1 : K), [b], tl) ::
      (posSplits K tl).flatMap fun s =>
        [ (s.1, b :: s.2.1, s.2.2),
          (s.1 * (-1 : K) ^ (b.deg * wordDeg s.2.1), s.2.1, b :: s.2.2) ]

private theorem posSplits_mem_props {l : ℕ → ℕ} :
    ∀ {w : List (GenIdx l)} {s : K × List (GenIdx l) × List (GenIdx l)},
      s ∈ posSplits K w → s.2.1 ≠ [] ∧ ∀ u ∈ s.2.1, u ∈ w
  | [], _, h => by simp [posSplits] at h
  | b :: tl, s, h => by
    simp only [posSplits, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨s', hs', htwo⟩
    · refine ⟨by simp, fun u hu => ?_⟩
      rw [List.mem_singleton.mp hu]
      exact List.mem_cons_self
    · obtain ⟨hne, hmem⟩ := posSplits_mem_props hs'
      simp only [List.not_mem_nil, or_false] at htwo
      rcases htwo with rfl | rfl
      · refine ⟨by simp, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem b (hmem u hu')
      · exact ⟨hne, fun u hu => List.mem_cons_of_mem b (hmem u hu)⟩

private theorem list_sum_flatMap_two {M α β : Type*} [AddCommMonoid M]
    (xs : List α) (p₁ p₂ : α → β) (F : β → M) :
    ((xs.flatMap fun s => [p₁ s, p₂ s]).map F).sum =
      (xs.map fun s => F (p₁ s) + F (p₂ s)).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp [List.flatMap_cons, ih, add_assoc]

private theorem deltaOp_wordVal_apply (B : Module.Basis A K V) (X : Set V)
    (w : List (GenIdx (lDim (K := K) X))) :
    deltaOp X (wordVal B X w) (1 ⊗ₜ[K] 1) =
      (1 : (quadRel K X).Quotient) ⊗ₜ[K] wordVal B X w +
        ((posSplits K w).map fun s =>
          s.1 • (wordVal B X s.2.1 ⊗ₜ[K] wordVal B X s.2.2)).sum := by
  induction w with
  | nil =>
    simp [posSplits, wordVal]
  | cons b tl ih =>
    rw [wordVal_cons, map_mul]
    change deltaOp X (genVal B X b) (deltaOp X (wordVal B X tl) (1 ⊗ₜ[K] 1)) = _
    have hb_op : deltaOp X (genVal B X b) =
        leftMulOp (genVal B X b) + rightDegOp X b.deg (genVal B X b) := by
      have h := deltaOp_of_mem_lieSub X (genVal_mem_lieSub B X b)
      have hd : (b.deg - 1) + 1 = b.deg := Nat.sub_add_cancel b.hdeg
      rwa [hd] at h
    rw [ih, hb_op]
    change leftMulOp (genVal B X b) _ + rightDegOp X b.deg (genVal B X b) _ = _
    rw [map_add, map_add, map_list_sum, map_list_sum, List.map_map, List.map_map]
    have hL1 : leftMulOp (genVal B X b) (1 ⊗ₜ[K] wordVal B X tl) =
        (1 : K) • (wordVal B X [b] ⊗ₜ[K] wordVal B X tl) := by
      simp [leftMulOp, wordVal]
    have hR1 : rightDegOp X b.deg (genVal B X b) (1 ⊗ₜ[K] wordVal B X tl) =
        (1 : (quadRel K X).Quotient) ⊗ₜ[K] wordVal B X (b :: tl) := by
      simp [rightDegOp, parityPow_apply_one, wordVal]
    have hLs : List.map (leftMulOp (genVal B X b) ∘ fun s :
          K × List (GenIdx (lDim X)) × List (GenIdx (lDim X)) =>
          s.1 • (wordVal B X s.2.1 ⊗ₜ[K] wordVal B X s.2.2)) (posSplits K tl) =
        (posSplits K tl).map (fun s =>
          s.1 • (wordVal B X (b :: s.2.1) ⊗ₜ[K] wordVal B X s.2.2)) := by
      refine List.map_congr_left fun s _ => ?_
      dsimp only [Function.comp_apply]
      rw [map_smul]
      simp [leftMulOp, wordVal]
    have hRs : List.map (rightDegOp X b.deg (genVal B X b) ∘ fun s :
          K × List (GenIdx (lDim X)) × List (GenIdx (lDim X)) =>
          s.1 • (wordVal B X s.2.1 ⊗ₜ[K] wordVal B X s.2.2)) (posSplits K tl) =
        (posSplits K tl).map (fun s =>
          (s.1 * (-1 : K) ^ (b.deg * wordDeg s.2.1)) •
            (wordVal B X s.2.1 ⊗ₜ[K] wordVal B X (b :: s.2.2))) := by
      refine List.map_congr_left fun s _ => ?_
      dsimp only [Function.comp_apply]
      rw [map_smul]
      unfold rightDegOp
      rw [TensorProduct.map_tmul,
        parityPow_of_mem_wordsSub X b.deg (wordVal_mem_wordsSub B X s.2.1),
        TensorProduct.smul_tmul', smul_smul]
      rfl
    rw [hL1, hR1, hLs, hRs]
    simp only [posSplits, List.map_cons, List.sum_cons, list_sum_flatMap_two,
      List.sum_map_add]
    ac_rfl

private def alphaGen (B : Module.Basis A K V) (X : Set V)
    (g : GenIdx (lDim (K := K) X)) : (quadRel K X).Quotient →ₗ[K] K :=
  (Classical.choose (LinearMap.exists_extend ((basisL B X g.deg).coord g.idx))).comp
    (projQ B X g.deg)

private theorem alphaGen_of_mem_wordsSub_ne (B : Module.Basis A K V) (X : Set V)
    (g : GenIdx (lDim (K := K) X)) {m : ℕ} {z : (quadRel K X).Quotient}
    (hz : z ∈ wordsSub (K := K) X m) (hne : m ≠ g.deg) :
    alphaGen B X g z = 0 := by
  dsimp [alphaGen]
  rw [projQ_of_mem_wordsSub B X hz, ite_eq_right hne, map_zero]

private theorem alphaGen_one (B : Module.Basis A K V) (X : Set V)
    (g : GenIdx (lDim (K := K) X)) :
    alphaGen B X g 1 = 0 :=
  alphaGen_of_mem_wordsSub_ne B X g (one_mem_wordsSub_zero X)
    (by have := g.hdeg; omega)

private theorem alphaGen_genVal (B : Module.Basis A K V) (X : Set V)
    (g g' : GenIdx (lDim (K := K) X)) :
    alphaGen B X g (genVal B X g') = if g' = g then 1 else 0 := by
  by_cases hd : g'.deg = g.deg
  · rcases g with ⟨d, hd1, i⟩
    rcases g' with ⟨d', hd1', i'⟩
    dsimp only at hd
    cases hd
    have hext := Classical.choose_spec
      (LinearMap.exists_extend ((basisL B X d).coord i))
    have hproj : projQ B X d (genVal B X ⟨d, hd1', i'⟩) =
        genVal B X ⟨d, hd1', i'⟩ := by
      rw [projQ_of_mem_wordsSub B X (genVal_mem_wordsSub B X ⟨d, hd1', i'⟩),
        ite_eq_left rfl]
    dsimp [alphaGen]
    rw [hproj]
    have hval : genVal B X ⟨d, hd1', i'⟩ =
        (lieSub X (d - 1)).subtype (basisL B X d i') := rfl
    rw [hval, ← LinearMap.comp_apply, hext, Module.Basis.coord_apply,
      Module.Basis.repr_self]
    by_cases hi : i' = i
    · subst hi
      simp
    · have hne : (⟨d, hd1', i'⟩ : GenIdx (lDim X)) ≠ ⟨d, hd1, i⟩ := fun h =>
        hi (by injection h)
      rw [ite_eq_right hne, Finsupp.single_eq_of_ne' hi]
  · have hne : g' ≠ g := fun h => hd (congrArg GenIdx.deg h)
    rw [ite_eq_right hne]
    exact alphaGen_of_mem_wordsSub_ne B X g (genVal_mem_wordsSub B X g') hd

private def evalLeft {X : Set V} (α : (quadRel K X).Quotient →ₗ[K] K) :
    ((quadRel K X).Quotient ⊗[K] (quadRel K X).Quotient) →ₗ[K]
      (quadRel K X).Quotient :=
  TensorProduct.lift (LinearMap.mk₂ K (fun x y => α x • y)
    (fun x₁ x₂ y => by rw [map_add, add_smul])
    (fun c x y => by rw [map_smul, smul_eq_mul, mul_smul])
    (fun x y₁ y₂ => smul_add (α x) y₁ y₂)
    (fun c x y => smul_comm (α x) c y))

@[simp]
private theorem evalLeft_tmul {X : Set V} (α : (quadRel K X).Quotient →ₗ[K] K)
    (x y : (quadRel K X).Quotient) :
    evalLeft α (x ⊗ₜ[K] y) = α x • y := rfl

private def derivGen (B : Module.Basis A K V) (X : Set V)
    (g : GenIdx (lDim (K := K) X)) :
    (quadRel K X).Quotient →ₗ[K] (quadRel K X).Quotient where
  toFun z := evalLeft (alphaGen B X g) (deltaOp X z (1 ⊗ₜ[K] 1))
  map_add' z₁ z₂ := by
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' c z := by
    rw [map_smul, LinearMap.smul_apply, map_smul]
    rfl

private theorem derivGen_one (B : Module.Basis A K V) (X : Set V)
    (g : GenIdx (lDim (K := K) X)) :
    derivGen B X g 1 = 0 := by
  change evalLeft (alphaGen B X g) (deltaOp X 1 (1 ⊗ₜ[K] 1)) = 0
  rw [map_one]
  change evalLeft (alphaGen B X g) (1 ⊗ₜ[K] 1) = 0
  rw [evalLeft_tmul, alphaGen_one, zero_smul]

private theorem derivGen_wordVal_eq_sum (B : Module.Basis A K V) (X : Set V)
    (g : GenIdx (lDim (K := K) X)) (w : List (GenIdx (lDim (K := K) X))) :
    derivGen B X g (wordVal B X w) =
      ((posSplits K w).map fun s =>
        s.1 • (alphaGen B X g (wordVal B X s.2.1) • wordVal B X s.2.2)).sum := by
  change evalLeft (alphaGen B X g) (deltaOp X (wordVal B X w) (1 ⊗ₜ[K] 1)) = _
  rw [deltaOp_wordVal_apply, map_add, evalLeft_tmul, alphaGen_one, zero_smul, zero_add,
    map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  dsimp only [Function.comp_apply]
  rw [map_smul, evalLeft_tmul]

private theorem derivGen_wordVal_cons_of_le (B : Module.Basis A K V) (X : Set V)
    {g a : GenIdx (lDim (K := K) X)} {tl : List (GenIdx (lDim (K := K) X))}
    (hga : g ≤ a) (htl : ∀ x ∈ tl, g ≤ x) :
    derivGen B X g (wordVal B X (a :: tl)) =
      (if a = g then (1 : K) else 0) • wordVal B X tl +
        ((-1 : K) ^ (a.deg * g.deg)) •
          (genVal B X a * derivGen B X g (wordVal B X tl)) := by
  change evalLeft (alphaGen B X g)
    (deltaOp X (wordVal B X (a :: tl)) (1 ⊗ₜ[K] 1)) = _
  rw [wordVal_cons, map_mul]
  change evalLeft (alphaGen B X g)
    (deltaOp X (genVal B X a) (deltaOp X (wordVal B X tl) (1 ⊗ₜ[K] 1))) = _
  have ha_op : deltaOp X (genVal B X a) =
      leftMulOp (genVal B X a) + rightDegOp X a.deg (genVal B X a) := by
    have h := deltaOp_of_mem_lieSub X (genVal_mem_lieSub B X a)
    rwa [Nat.sub_add_cancel a.hdeg] at h
  rw [deltaOp_wordVal_apply B X tl, ha_op]
  change evalLeft (alphaGen B X g)
    (leftMulOp (genVal B X a) _ + rightDegOp X a.deg (genVal B X a) _) = _
  rw [map_add, map_add, map_add, map_add, map_add]
  have h1 : evalLeft (alphaGen B X g)
      (leftMulOp (genVal B X a) (1 ⊗ₜ[K] wordVal B X tl)) =
      (if a = g then (1 : K) else 0) • wordVal B X tl := by
    unfold leftMulOp
    rw [TensorProduct.map_tmul, LinearMap.mulLeft_apply, mul_one, LinearMap.id_apply,
      evalLeft_tmul, alphaGen_genVal]
  have h2 : evalLeft (alphaGen B X g)
      (leftMulOp (genVal B X a) (((posSplits K tl).map fun s =>
        s.1 • (wordVal B X s.2.1 ⊗ₜ[K] wordVal B X s.2.2)).sum)) = 0 := by
    rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
    apply List.sum_eq_zero
    intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨s, hs, rfl⟩
    obtain ⟨hne, hmem⟩ := posSplits_mem_props hs
    obtain ⟨u, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
    have hu_deg : g.deg ≤ u.deg :=
      genIdx_deg_mono (htl u (hmem u (hcons ▸ List.mem_cons_self)))
    have ha_deg : g.deg ≤ a.deg := genIdx_deg_mono hga
    have hg1 := g.hdeg
    have hdeg_ne : wordDeg (a :: s.2.1) ≠ g.deg := by
      rw [wordDeg_cons, hcons, wordDeg_cons]
      omega
    dsimp only [Function.comp_apply]
    rw [map_smul, map_smul]
    unfold leftMulOp
    rw [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
      evalLeft_tmul, ← wordVal_cons,
      alphaGen_of_mem_wordsSub_ne B X g (wordVal_mem_wordsSub B X (a :: s.2.1)) hdeg_ne,
      zero_smul, smul_zero]
  have h3 : evalLeft (alphaGen B X g)
      (rightDegOp X a.deg (genVal B X a) (1 ⊗ₜ[K] wordVal B X tl)) = 0 := by
    unfold rightDegOp
    rw [TensorProduct.map_tmul, parityPow_apply_one, evalLeft_tmul, alphaGen_one,
      zero_smul]
  have h4 : evalLeft (alphaGen B X g)
      (rightDegOp X a.deg (genVal B X a) (((posSplits K tl).map fun s =>
        s.1 • (wordVal B X s.2.1 ⊗ₜ[K] wordVal B X s.2.2)).sum)) =
      ((-1 : K) ^ (a.deg * g.deg)) •
        (genVal B X a * derivGen B X g (wordVal B X tl)) := by
    rw [map_list_sum, map_list_sum, List.map_map, List.map_map,
      derivGen_wordVal_eq_sum B X g tl]
    let T : (quadRel K X).Quotient →ₗ[K] (quadRel K X).Quotient :=
      ((-1 : K) ^ (a.deg * g.deg)) • LinearMap.mulLeft K (genVal B X a)
    change _ = T (((posSplits K tl).map _).sum)
    rw [map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
    dsimp only [Function.comp_apply, T]
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.mulLeft_apply]
    unfold rightDegOp
    rw [TensorProduct.map_tmul,
      parityPow_of_mem_wordsSub X a.deg (wordVal_mem_wordsSub B X s.2.1),
      LinearMap.mulLeft_apply, evalLeft_tmul, map_smul, smul_assoc]
    by_cases hdeg_eq : wordDeg s.2.1 = g.deg
    · rw [hdeg_eq, mul_smul_comm, mul_smul_comm]
      exact smul_comm _ _ _
    · simp only [alphaGen_of_mem_wordsSub_ne B X g (wordVal_mem_wordsSub B X s.2.1) hdeg_eq,
        zero_smul, smul_zero, mul_zero]
  rw [h1, h2, h3, h4, add_zero, zero_add]

private theorem derivGen_wordVal_of_gt (B : Module.Basis A K V) (X : Set V)
    (g : GenIdx (lDim (K := K) X)) :
    ∀ {w : List (GenIdx (lDim (K := K) X))},
      (∀ x ∈ w, g < x) → derivGen B X g (wordVal B X w) = 0
  | [], _ => derivGen_one B X g
  | a :: tl, hgt => by
    have hga : g < a := hgt a List.mem_cons_self
    have htl : ∀ x ∈ tl, g < x := fun x hx => hgt x (List.mem_cons_of_mem a hx)
    rw [derivGen_wordVal_cons_of_le B X (le_of_lt hga) (fun x hx => le_of_lt (htl x hx)),
      ite_eq_right (ne_of_gt hga), zero_smul, zero_add,
      derivGen_wordVal_of_gt B X g htl, mul_zero, smul_zero]

private theorem pbw_split_min {l : ℕ → ℕ} (g : GenIdx l) :
    ∀ {w : List (GenIdx l)},
      w.Pairwise superChainRel → (∀ x ∈ w, g ≤ x) →
      w = List.replicate (w.count g) g ++ w.filter (fun x => decide (x ≠ g))
  | [], _, _ => rfl
  | a :: tl, hpw, hmin => by
    obtain ⟨ha_tl, hpw_tl⟩ := List.pairwise_cons.mp hpw
    have hmin_tl : ∀ x ∈ tl, g ≤ x := fun x hx => hmin x (List.mem_cons_of_mem a hx)
    by_cases hag : a = g
    · subst hag
      rw [List.count_cons_self, List.replicate_succ, List.cons_append,
        List.filter_cons_of_neg (by simp)]
      congr 1
      exact pbw_split_min a hpw_tl hmin_tl
    · have hga : g < a := lt_of_le_of_ne (hmin a List.mem_cons_self) (Ne.symm hag)
      have hno : ∀ x ∈ a :: tl, x ≠ g := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact hag
        · exact ne_of_gt (lt_of_lt_of_le hga (superChainRel_le (ha_tl x hxtl)))
      have hcnt : (a :: tl).count g = 0 :=
        List.count_eq_zero.mpr fun hm => hno g hm rfl
      have hfilt : (a :: tl).filter (fun x => decide (x ≠ g)) = a :: tl :=
        List.filter_eq_self.mpr fun x hx => decide_eq_true (hno x hx)
      rw [hcnt, hfilt, List.replicate_zero, List.nil_append]

private theorem derivGen_replicate_even (B : Module.Basis A K V) (X : Set V)
    {g : GenIdx (lDim (K := K) X)} (hev : g.deg % 2 ≠ 1)
    {w' : List (GenIdx (lDim (K := K) X))} (hw' : ∀ x ∈ w', g < x) :
    ∀ k : ℕ,
      derivGen B X g (wordVal B X (List.replicate (k + 1) g ++ w')) =
        ((k + 1 : ℕ) : K) • wordVal B X (List.replicate k g ++ w')
  | 0 => by
    simp only [List.replicate_one, List.replicate_zero, List.singleton_append,
      List.nil_append, Nat.zero_add, Nat.cast_one, one_smul]
    rw [derivGen_wordVal_cons_of_le B X le_rfl (fun x hx => le_of_lt (hw' x hx)),
      ite_eq_left rfl, one_smul, derivGen_wordVal_of_gt B X g hw', mul_zero,
      smul_zero, add_zero]
  | k + 1 => by
    have htl_le : ∀ x ∈ List.replicate (k + 1) g ++ w', g ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · rw [List.eq_of_mem_replicate hx1]
      · exact le_of_lt (hw' x hx2)
    have hgg_even : (g.deg * g.deg) % 2 = 0 := by
      have hg0 : g.deg % 2 = 0 := by omega
      rw [Nat.mul_mod, hg0]
    have hsign : (-1 : K) ^ (g.deg * g.deg) = 1 := neg_one_pow_even K hgg_even
    rw [List.replicate_succ, List.cons_append,
      derivGen_wordVal_cons_of_le B X le_rfl htl_le,
      ite_eq_left rfl, one_smul, hsign, one_smul,
      derivGen_replicate_even B X hev hw' k, mul_smul_comm, ← wordVal_cons]
    have hcons_rep : g :: (List.replicate k g ++ w') =
        List.replicate (k + 1) g ++ w' := by
      rw [List.replicate_succ, List.cons_append]
    rw [hcons_rep]
    have hsc : (1 : K) + ((k + 1 : ℕ) : K) = ((k + 1 + 1 : ℕ) : K) := by
      push_cast; ring
    nth_rw 1 [← one_smul K (wordVal B X (List.replicate (k + 1) g ++ w'))]
    rw [← add_smul, hsc]

private theorem isSuperPBW_tail {l : ℕ → ℕ} {w : List (GenIdx l)}
    (hw : IsSuperPBW w) : IsSuperPBW w.tail := by
  cases w with
  | nil => exact List.isChain_nil
  | cons a tl =>
    rw [isSuperPBW_iff_pairwise] at hw ⊢
    exact (List.pairwise_cons.mp hw).2

private theorem derivGen_wordVal_of_mem_min (B : Module.Basis A K V) (X : Set V)
    {g : GenIdx (lDim (K := K) X)} {w : List (GenIdx (lDim (K := K) X))}
    (hw : IsSuperPBW w) (hmin : ∀ x ∈ w, g ≤ x) (hmem : g ∈ w) :
    w = g :: w.tail ∧ 1 ≤ w.count g ∧
      derivGen B X g (wordVal B X w) =
        ((w.count g : ℕ) : K) • wordVal B X w.tail := by
  have hpw := (isSuperPBW_iff_pairwise w).mp hw
  have hsplit := pbw_split_min g hpw hmin
  have hcnt_pos : 1 ≤ w.count g := List.count_pos_iff.mpr hmem
  obtain ⟨k, hk⟩ : ∃ k, w.count g = k + 1 := ⟨w.count g - 1, by omega⟩
  let w' := w.filter (fun x => decide (x ≠ g))
  have hw'_gt : ∀ x ∈ w', g < x := by
    intro x hx
    obtain ⟨hxw, hne⟩ := List.mem_filter.mp hx
    exact lt_of_le_of_ne (hmin x hxw) (Ne.symm (of_decide_eq_true hne))
  have hw_eq : w = g :: (List.replicate k g ++ w') := by
    calc w = List.replicate (w.count g) g ++ w' := hsplit
    _ = g :: (List.replicate k g ++ w') := by
      rw [hk, List.replicate_succ, List.cons_append]
  have htail_eq : w.tail = List.replicate k g ++ w' := by
    rw [hw_eq, List.tail_cons]
  refine ⟨by rw [htail_eq]; exact hw_eq, hcnt_pos, ?_⟩
  by_cases hodd : g.deg % 2 = 1
  · have hk0 : k = 0 := by
      by_contra hkne
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hw_eq, List.replicate_succ, List.cons_append, List.pairwise_cons] at hpw
      have hgg : superChainRel g g := hpw.1 g List.mem_cons_self
      unfold superChainRel at hgg
      rw [ite_eq_left hodd] at hgg
      exact lt_irrefl g hgg
    subst hk0
    rw [hk, htail_eq, hw_eq]
    simp only [List.replicate_zero, List.nil_append, Nat.zero_add, Nat.cast_one, one_smul]
    rw [derivGen_wordVal_cons_of_le B X le_rfl (fun x hx => le_of_lt (hw'_gt x hx)),
      ite_eq_left rfl, one_smul, derivGen_wordVal_of_gt B X g hw'_gt,
      mul_zero, smul_zero, add_zero]
  · rw [hk, htail_eq]
    conv_lhs => rw [hw_eq, ← List.cons_append, ← List.replicate_succ]
    exact derivGen_replicate_even B X hodd hw'_gt k

theorem superPBW_linearIndependent [CharZero K] (B : Module.Basis A K V) (X : Set V) :
    LinearIndependent K
      (fun w : {w : List (GenIdx (lDim (K := K) X)) // IsSuperPBW w} =>
        wordVal B X w.val) := by
  rw [linearIndependent_iff']
  suffices hmain : ∀ M : ℕ,
      ∀ (s : Finset {w : List (GenIdx (lDim (K := K) X)) // IsSuperPBW w})
        (f : {w : List (GenIdx (lDim (K := K) X)) // IsSuperPBW w} → K),
        (∀ w ∈ s, w.val.length ≤ M) →
        (∀ w ∈ s, f w ≠ 0) →
        ∑ w ∈ s, f w • wordVal B X w.val = 0 →
        s = ∅ by
    intro s f hsum w hw
    by_contra hfw
    let s' := s.filter (fun u => f u ≠ 0)
    have hsum' : ∑ u ∈ s', f u • wordVal B X u.val = 0 := by
      rw [← hsum]
      refine Finset.sum_subset (Finset.filter_subset _ s) fun u hus hnot => ?_
      have hzero : f u = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hus, hne⟩)
      rw [hzero, zero_smul]
    have hempty := hmain (s'.sup fun u => u.val.length) s' f
      (fun u hu => Finset.le_sup (f := fun v : {w // IsSuperPBW w} => v.val.length) hu)
      (fun u hu => (Finset.mem_filter.mp hu).2) hsum'
    have hmem : w ∈ s' := Finset.mem_filter.mpr ⟨hw, hfw⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty w hmem
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ihM =>
    intro s f hlen hnz hsum
    by_contra hs_ne
    obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs_ne
    by_cases hnil_ex : ∃ u ∈ s, u.val = []
    · obtain ⟨u₀, hu₀, hunil⟩ := hnil_ex
      have hproj0 := congrArg (projQ B X 0) hsum
      rw [map_zero, map_sum] at hproj0
      have hsingle : ∑ w ∈ s, projQ B X 0 (f w • wordVal B X w.val) =
          f u₀ • (1 : (quadRel K X).Quotient) := by
        rw [Finset.sum_eq_single u₀]
        · rw [map_smul, hunil, wordVal_nil,
            projQ_of_mem_wordsSub B X (one_mem_wordsSub_zero X), ite_eq_left rfl]
        · intro w hws hne
          rw [map_smul]
          have hwnil : w.val ≠ [] := fun h => hne (Subtype.ext (h.trans hunil.symm))
          obtain ⟨a, tl, hcons⟩ := List.exists_cons_of_ne_nil hwnil
          have hdeg_ne : wordDeg w.val ≠ 0 := by
            rw [hcons, wordDeg_cons]
            have := a.hdeg
            omega
          rw [projQ_of_mem_wordsSub B X (wordVal_mem_wordsSub B X w.val),
            ite_eq_right hdeg_ne, smul_zero]
        · intro hnot
          exact absurd hu₀ hnot
      rw [hsingle] at hproj0
      rcases smul_eq_zero.mp hproj0 with hf0 | h10
      · exact hnz u₀ hu₀ hf0
      · exact one_ne_zero_quadQuot B X h10
    · push Not at hnil_ex
      let H : Finset (GenIdx (lDim (K := K) X)) := s.biUnion (fun w => w.val.toFinset)
      obtain ⟨a₀, tl₀, hw₀_cons⟩ := List.exists_cons_of_ne_nil (hnil_ex w₀ hw₀)
      have hH_ne : H.Nonempty := ⟨a₀, Finset.mem_biUnion.mpr
        ⟨w₀, hw₀, List.mem_toFinset.mpr (hw₀_cons ▸ List.mem_cons_self)⟩⟩
      let g := H.min' hH_ne
      have hg_min : ∀ w ∈ s, ∀ x ∈ w.val, g ≤ x := fun w hws x hxw =>
        Finset.min'_le H x (Finset.mem_biUnion.mpr ⟨w, hws, List.mem_toFinset.mpr hxw⟩)
      obtain ⟨w₁, hw₁_s, hw₁_mem⟩ : ∃ w₁ ∈ s, g ∈ w₁.val := by
        have hgH := Finset.min'_mem H hH_ne
        obtain ⟨w₁, hw₁_s, hgw₁⟩ := Finset.mem_biUnion.mp hgH
        exact ⟨w₁, hw₁_s, List.mem_toFinset.mp hgw₁⟩
      have hM_pos : 1 ≤ M := by
        have hlen1 := hlen w₁ hw₁_s
        obtain ⟨_, _, hc⟩ := List.exists_cons_of_ne_nil (hnil_ex w₁ hw₁_s)
        rw [hc, List.length_cons] at hlen1
        omega
      let s_g := s.filter (fun w => g ∈ w.val)
      let s_ng := s.filter (fun w => g ∉ w.val)
      have hderiv := congrArg (derivGen B X g) hsum
      rw [map_zero, ← Finset.sum_filter_add_sum_filter_not s (fun w => g ∈ w.val),
        map_add, map_sum, map_sum] at hderiv
      have hng_zero : ∑ w ∈ s_ng, derivGen B X g (f w • wordVal B X w.val) = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        obtain ⟨hws, hnotg⟩ := Finset.mem_filter.mp hw
        have hgt : ∀ x ∈ w.val, g < x := fun x hx =>
          lt_of_le_of_ne (hg_min w hws x hx) (fun heq => hnotg (heq ▸ hx))
        rw [map_smul, derivGen_wordVal_of_gt B X g hgt, smul_zero]
      change ∑ w ∈ s_g, _ + ∑ w ∈ s_ng, _ = 0 at hderiv
      rw [hng_zero, add_zero] at hderiv
      let tailPBW : {w : List (GenIdx (lDim (K := K) X)) // IsSuperPBW w} →
          {w : List (GenIdx (lDim (K := K) X)) // IsSuperPBW w} :=
        fun w => ⟨w.val.tail, isSuperPBW_tail w.2⟩
      have hsg_prop : ∀ w ∈ s_g,
          w.val = g :: (tailPBW w).val ∧ 1 ≤ w.val.count g ∧
          derivGen B X g (wordVal B X w.val) =
            ((w.val.count g : ℕ) : K) • wordVal B X (tailPBW w).val := by
        intro w hw
        obtain ⟨hws, hgw⟩ := Finset.mem_filter.mp hw
        exact derivGen_wordVal_of_mem_min B X w.2 (hg_min w hws) hgw
      have hinj : ∀ a ∈ s_g, ∀ b ∈ s_g, tailPBW a = tailPBW b → a = b := by
        intro a ha b hb hab
        apply Subtype.ext
        rw [(hsg_prop a ha).1, (hsg_prop b hb).1, congrArg Subtype.val hab]
      let f' : {w : List (GenIdx (lDim (K := K) X)) // IsSuperPBW w} → K :=
        fun u =>
          if h : ∃ w ∈ s_g, tailPBW w = u then
            let w := Classical.choose h
            f w * ((w.val.count g : ℕ) : K)
          else 0
      have hf'_apply : ∀ w ∈ s_g,
          f' (tailPBW w) = f w * ((w.val.count g : ℕ) : K) := by
        intro w hw
        have hex : ∃ w' ∈ s_g, tailPBW w' = tailPBW w := ⟨w, hw, rfl⟩
        dsimp [f']
        simp only [hex, ↓reduceDIte]
        obtain ⟨hw', heq⟩ := Classical.choose_spec hex
        rw [hinj _ hw' _ hw heq]
      let s' := s_g.image tailPBW
      have hs'_sum : ∑ u ∈ s', f' u • wordVal B X u.val = 0 := by
        dsimp [s']
        rw [Finset.sum_image (fun a ha b hb hab => hinj a ha b hb hab)]
        rw [← hderiv]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [hf'_apply w hw, map_smul, (hsg_prop w hw).2.2, smul_smul]
      have hs'_len : ∀ u ∈ s', u.val.length ≤ M - 1 := by
        intro u hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
        have hwlen := hlen w (Finset.mem_filter.mp hw).1
        rw [(hsg_prop w hw).1, List.length_cons] at hwlen
        omega
      have hs'_nz : ∀ u ∈ s', f' u ≠ 0 := by
        intro u hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
        rw [hf'_apply w hw]
        have hcnt_ne : ((w.val.count g : ℕ) : K) ≠ 0 := by
          have hpos := (hsg_prop w hw).2.1
          exact Nat.cast_ne_zero.mpr (by omega)
        exact mul_ne_zero (hnz w (Finset.mem_filter.mp hw).1) hcnt_ne
      have hs'_empty : s' = ∅ :=
        ihM (M - 1) (by omega) s' f' hs'_len hs'_nz hs'_sum
      have hw₁_sg : w₁ ∈ s_g := Finset.mem_filter.mpr ⟨hw₁_s, hw₁_mem⟩
      have hw₁_s' : tailPBW w₁ ∈ s' := Finset.mem_image_of_mem tailPBW hw₁_sg
      rw [hs'_empty] at hw₁_s'
      exact Finset.notMem_empty _ hw₁_s'

theorem finrank_wordsSub_eq_pbw_coeff [CharZero K] (B : Module.Basis A K V) (X : Set V)
    (n : ℕ) :
    (Module.finrank K ↥(wordsSub (K := K) X n) : ℝ) =
      PowerSeries.coeff n
        (∏ d ∈ Finset.Icc 1 n,
          if d % 2 = 1 then (1 + PowerSeries.X ^ d) ^ (lDim (K := K) X d)
          else (∑ j ∈ Finset.range (n + 1), (PowerSeries.X ^ d) ^ j) ^ (lDim (K := K) X d)) := by
  let IdxN := {w : List (GenIdx (lDim (K := K) X)) // IsSuperPBW w ∧ wordDeg w = n}
  let eqv : IdxN ≃ PBWOn (allGens (lDim (K := K) X) n) n :=
    { toFun := fun w => ⟨w.val, w.2.1,
        fun x hx => by
          rw [allGens, List.mem_flatMap]
          have hle : x.deg ≤ n := by
            have := mem_deg_le_wordDeg hx
            rw [w.2.2] at this
            exact this
          have hd : x.deg ∈ List.range' 1 n :=
            List.mem_range'_1.mpr ⟨x.hdeg, by omega⟩
          refine ⟨⟨x.deg, hd⟩, List.mem_attach _ _, ?_⟩
          rw [List.mem_map]
          exact ⟨x.idx, List.mem_finRange x.idx, rfl⟩,
        w.2.2⟩
      invFun := fun w => ⟨w.val, w.2.1, w.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Finite IdxN := Finite.of_equiv _ eqv.symm
  let wordValSub : IdxN → ↥(wordsSub (K := K) X n) :=
    fun w => ⟨wordVal B X w.val, by
      have hw := wordVal_mem_wordsSub B X w.val
      rwa [w.2.2] at hw⟩
  let incl : IdxN → {w : List (GenIdx (lDim (K := K) X)) // IsSuperPBW w} :=
    fun w => ⟨w.val, w.2.1⟩
  have hincl_inj : Function.Injective incl := fun u v h => by
    have hval : (incl u).val = (incl v).val := congrArg Subtype.val h
    exact Subtype.ext hval
  have hli_Q : LinearIndependent K (fun w : IdxN => wordVal B X w.val) :=
    (superPBW_linearIndependent B X).comp incl hincl_inj
  have hli_sub : LinearIndependent K wordValSub :=
    LinearIndependent.of_comp (wordsSub (K := K) X n).subtype hli_Q
  have hspan_sub : ⊤ ≤ Submodule.span K (Set.range wordValSub) := by
    have hlift : ∀ z ∈ pbwSpan B X n,
        ∃ u ∈ Submodule.span K (Set.range wordValSub), u.val = z := by
      intro z hz
      refine Submodule.span_induction
        (p := fun z _ => ∃ u ∈ Submodule.span K (Set.range wordValSub), u.val = z)
        ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨w, rfl⟩
        exact ⟨wordValSub w, Submodule.subset_span ⟨w, rfl⟩, rfl⟩
      · exact ⟨0, Submodule.zero_mem _, rfl⟩
      · rintro x y _ _ ⟨ux, hux, rfl⟩ ⟨uy, huy, rfl⟩
        exact ⟨ux + uy, Submodule.add_mem _ hux huy, rfl⟩
      · rintro c x _ ⟨ux, hux, rfl⟩
        exact ⟨c • ux, Submodule.smul_mem _ c hux, rfl⟩
    rintro ⟨z, hz⟩ _
    have hz' : z ∈ pbwSpan B X n := by rwa [pbwSpan_eq_wordsSub B X n]
    obtain ⟨u, hu_mem, hu_eq⟩ := hlift z hz'
    have heq : (⟨z, hz⟩ : ↥(wordsSub X n)) = u := Subtype.ext hu_eq.symm
    rwa [heq]
  let pbwBasis : Module.Basis IdxN K ↥(wordsSub (K := K) X n) :=
    Module.Basis.mk hli_sub hspan_sub
  rw [Module.finrank_eq_nat_card_basis pbwBasis]
  exact card_superPBW_eq_coeff (lDim (K := K) X) n

end PBWBasis

end Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts
