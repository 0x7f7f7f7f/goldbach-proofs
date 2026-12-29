import Mathlib
import Conjectures.SierksmaTverberg.FoundationsClosureAndExtremals
import Conjectures.SierksmaTverberg.CommonRootJoinAndGrowthRate
import Conjectures.SierksmaTverberg.CoincidentAndCollinearReductions
import Conjectures.SierksmaTverberg.SarkariaTverbergAndKflatExtension
import Conjectures.SierksmaTverberg.WaveTwoLosslessAssembly
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound
import Conjectures.SierksmaTverberg.FourPartBilinearRankLowerBound
import Conjectures.SierksmaTverberg.WaveThreeGrowthAndCoplanarAssembly
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts

set_option maxHeartbeats 400000 in
theorem Conjectures.SierksmaTverberg.PostFourDimAndFiveDimAssembly : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  let TverbergMin : (ℕ → ℕ → ℕ) :=
    fun d r =>
      sInf {m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), TverbergCount d r P = m}
  let MixedConfig :
      (∀ (d r a b : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → Prop) :=
    fun d r a b P =>
      (∀ (t : Fin a), ∃ c : Fin d → ℝ,
        ∀ (u : Fin (r - 1)) (h : t.1 * (r - 1) + u.1 < (r - 1) * (d + 1) + 1),
          P ⟨t.1 * (r - 1) + u.1, h⟩ = c) ∧
      (∀ (s : Fin b), ∃ p0 v0 : Fin d → ℝ,
        ∀ (v : Fin (2 * (r - 1)))
          (h : (a + 2 * s.1) * (r - 1) + v.1 < (r - 1) * (d + 1) + 1),
          ∃ τ : ℝ, P ⟨(a + 2 * s.1) * (r - 1) + v.1, h⟩ = p0 + τ • v0)
  let MixedMin : (ℕ → ℕ → ℕ → ℕ → ℕ) :=
    fun d r a b =>
      sInf {m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        MixedConfig d r a b P ∧ TverbergCount d r P = m}
  let HasKFlatSubset :
      (∀ (d r k : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → Prop) :=
    fun d r k P =>
      ∃ (e : Fin ((r - 1) * (k + 1) + 1) ↪ Fin ((r - 1) * (d + 1) + 1))
        (φ : (Fin k → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
        (P0 : Fin ((r - 1) * (k + 1) + 1) → (Fin k → ℝ)),
        ∀ i : Fin ((r - 1) * (k + 1) + 1), P (e i) = φ (P0 i)
  let FullConjecture : Prop :=
    ∀ (d r : ℕ), 1 ≤ d → 2 ≤ r →
      ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        (r - 1).factorial ^ d ≤ TverbergCount d r P
  let ThreePartsAllDim : Prop :=
    ∀ (d : ℕ), 4 ≤ d →
      ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
        2 ^ d ≤ TverbergCount d 3 P
  let FiveDimThreeParts : Prop :=
    ∀ P : Fin 13 → (Fin 5 → ℝ), 32 ≤ TverbergCount 5 3 P
  exact
    (TverbergMin 4 3 = 16 ∧
      ((∀ (d : ℕ), 5 ≤ d →
          ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
            2 ^ d ≤ TverbergCount d 3 P) ↔
        (∀ (d : ℕ), 1 ≤ d →
          ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
            2 ^ d ≤ TverbergCount d 3 P)) ∧
      (∀ d : ℕ, 4 ≤ d → MixedMin d 3 (d - 4) 0 = 2 ^ d) ∧
      MixedMin 5 3 1 0 = 32 ∧ MixedMin 6 3 0 1 = 64 ∧
      (∀ (d : ℕ), 4 ≤ d →
        ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
          HasKFlatSubset d 3 4 P → 2 ^ d ≤ TverbergCount d 3 P)) ∧
    ((∀ P : Fin 13 → (Fin 3 → ℝ), HasKFlatSubset 3 4 2 P → 216 ≤ TverbergCount 3 4 P) ∧
      (∀ (d : ℕ), 3 ≤ d →
        ∀ P : Fin ((4 - 1) * (d + 1) + 1) → (Fin d → ℝ),
          HasKFlatSubset d 4 2 P → 6 ^ d ≤ TverbergCount d 4 P) ∧
      (∀ (d : ℕ), 5 ≤ d →
        ∀ P : Fin ((4 - 1) * (d + 1) + 1) → (Fin d → ℝ),
          HasKFlatSubset d 4 3 P → 6 ^ d ≤ TverbergCount d 4 P) ∧
      6 ≤ TverbergMin 2 4 ∧ 11 ≤ TverbergMin 3 4 ∧
      43 ≤ TverbergMin 4 4 ∧ 86 ≤ TverbergMin 5 4 ∧
      11 ≤ TverbergMin 4 6 ∧ 27 ≤ TverbergMin 5 6 ∧
      1959 ≤ TverbergMin 4 10 ∧ 487062 ≤ TverbergMin 3 12 ∧
      (∃ A : ℕ, 1 ≤ A ∧
        ∀ (d r : ℕ), 1 ≤ d → 2 ≤ r →
          (r - 1).factorial ^ d ≤ A ^ ((r - 1) * (d + 1)) * TverbergMin d r ∧
          TverbergMin d r ≤ (r - 1).factorial ^ d) ∧
      Real.sqrt 8 ≤
        Filter.liminf (fun d : ℕ => (TverbergMin d 4 : ℝ) ^ (1 / (d : ℝ))) Filter.atTop ∧
      Filter.liminf (fun d : ℕ => (TverbergMin d 4 : ℝ) ^ (1 / (d : ℝ))) Filter.atTop ≤ 6) ∧
    (20 ≤ TverbergMin 5 3 →
      (∀ (d : ℕ), 5 ≤ d →
        ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
          HasKFlatSubset d 3 5 P → 9 ^ (d - 5) * 20 ≤ TverbergCount d 3 P) ∧
      (∀ (d : ℕ), 6 ≤ d →
        ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
          HasKFlatSubset d 3 5 P → 2 ^ d ≤ TverbergCount d 3 P)) ∧
    (FiveDimThreeParts →
      TverbergMin 5 3 = 32 ∧
      ((∀ (d : ℕ), 6 ≤ d →
          ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
            2 ^ d ≤ TverbergCount d 3 P) →
        (∀ (d : ℕ), 1 ≤ d →
          ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
            2 ^ d ≤ TverbergCount d 3 P)) ∧
      (∀ d : ℕ, 5 ≤ d → MixedMin d 3 (d - 5) 0 = 2 ^ d) ∧
      MixedMin 6 3 1 0 = 64 ∧ MixedMin 7 3 0 1 = 128 ∧
      (∀ (d : ℕ), 5 ≤ d →
        ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
          HasKFlatSubset d 3 5 P → 2 ^ d ≤ TverbergCount d 3 P)) ∧
    ((FullConjecture → FiveDimThreeParts) ∧ (ThreePartsAllDim → FiveDimThreeParts))) := by
  classical
  intro valid cnt mi config mixed flat full high five
  have base := Conjectures.SierksmaTverberg.FoundationsClosureAndExtremals
  have growth := Conjectures.SierksmaTverberg.CommonRootJoinAndGrowthRate
  have reductions := Conjectures.SierksmaTverberg.CoincidentAndCollinearReductions
  have ex := Conjectures.SierksmaTverberg.SarkariaTverbergAndKflatExtension.2.2.1
  have w := Conjectures.SierksmaTverberg.WaveTwoLosslessAssembly
  have g := Conjectures.SierksmaTverberg.WaveThreeGrowthAndCoplanarAssembly
  have h4 := Conjectures.SierksmaTverberg.FourDimElevenThreeParts
  have corr := Conjectures.SierksmaTverberg.FourPartBilinearRankLowerBound
  have minEq (d : ℕ) (hd : 1 ≤ d)
      (hl : ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ), 2^d ≤ cnt d 3 P) :
      mi d 3 = 2^d := by
    refine le_antisymm (base.2.2.2.2.2.1 d 3 hd (by decide)).2 ?_
    refine le_csInf ⟨_, fun _ => 0, rfl⟩ ?_
    rintro m ⟨P,rfl⟩
    exact hl P
  have eq4 : mi 4 3 = 16 := minEq 4 (by decide) h4
  have h3 (P : Fin 9 → (Fin 3 → ℝ)) : 8 ≤ cnt 3 3 P := by
    have step : mi 4 3 ≤ 2 * mi 3 3 := growth.2.1 3 3 (by decide)
    have low : mi 3 3 ≤ cnt 3 3 P := Nat.sInf_le ⟨P,rfl⟩
    omega
  have red := w.2.1 h3 h4
  have mk5 (d : ℕ) (hd : 5 ≤ d)
      (P : Fin ((3-1)*(d+1)+1) → (Fin d → ℝ)) (hp : flat d 3 5 P) :
      9^(d-5) * mi 5 3 ≤ cnt d 3 P := by
    have H : 3^((3-1)*(d-5)) * mi 5 3 ≤ cnt d 3 P :=
      ex d 3 5 (by omega) (by decide) hd P hp
    rw [pow_mul] at H
    exact H
  refine ⟨?_, ?_, ?_, ?_, fun h => h 5 3 (by decide) (by decide), fun h => h 5 (by decide)⟩
  · obtain ⟨ha,hb,hc⟩ := w.2.2.1 h4
    exact ⟨eq4, ⟨red, fun h d hd => h d (by omega)⟩, ha,hb,hc,w.2.2.2.2.2.1 ex h4⟩
  · obtain ⟨a,b,c⟩ := g.1 corr
    obtain ⟨d,e,f,i,_⟩ := g.2.1 corr
    obtain ⟨j,k,l,m⟩ := g.2.2.1 Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds
    exact ⟨a,b,c,d,e,f,i,j,k,l,m,
      g.2.2.2.1 Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.2,
      g.2.2.2.2.1 corr⟩
  · intro h
    constructor
    · exact fun d hd P hp => (Nat.mul_le_mul_left _ h).trans (mk5 d hd P hp)
    · intro d hd P hp
      refine le_trans ?_ ((Nat.mul_le_mul_left _ h).trans (mk5 d (by omega) P hp))
      have he : 2 ^ d = 2 ^ (d-6) * 64 := by
        conv => lhs; rw [← Nat.sub_add_cancel hd, pow_add]
        rfl
      rw [he, show d-5 = d-6+1 by omega, pow_succ, mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ≤ 9) _) (by decide)
  · intro h
    have eq5 : mi 5 3 = 32 := minEq 5 (by decide) h
    have hh (d a b : ℕ) (hd : a + 2*b + 5 = d) : mixed d 3 a b = 2 ^ d := by
      have ht : mixed d 3 a b = 2 ^ (a + 2*b) * mi (d-a-2*b) 3 :=
        reductions.2.1 d 3 a b (by omega) (by decide) (by omega)
      rw [ht, show d-a-2*b = 5 by omega, eq5, ← hd, pow_add (2 : ℕ) (a + 2*b) 5] <;> rfl
    refine ⟨eq5, ?_, fun d hd => hh d (d-5) 0 (by omega), hh 6 1 0 rfl, hh 7 0 1 rfl, ?_⟩
    · intro h6
      apply red
      intro d hd
      by_cases he : d = 5
      · subst d
        exact h
      · exact h6 d (by omega)
    · intro d hd P hp
      refine le_trans ?_ (mk5 d hd P hp)
      rw [eq5]
      conv => lhs; rw [← Nat.sub_add_cancel hd, pow_add]
      exact Nat.mul_le_mul_right 32 (Nat.pow_le_pow_left (by decide : 2 ≤ 9) _)
