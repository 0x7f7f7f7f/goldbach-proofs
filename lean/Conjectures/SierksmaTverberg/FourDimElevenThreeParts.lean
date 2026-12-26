import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Base.CloseEight
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Base.CloseNine
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Seven.Cases42
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Seven.Cases52
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Seven.Cases64
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Seven.Cases63
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Lift.Classified

/- Two successive contractions give the input for the seven-label scans.
   For each active width, restore two labels and check the resulting catalogue.
   The eight- and nine-column obstructions then exclude all original systems
   of size at most fifteen. Closedness removes the general position assumption. -/

theorem Conjectures.SierksmaTverberg.FourDimElevenThreeParts : (by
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
  exact
    ∀ P : Fin 11 → (Fin 4 → ℝ), 16 ≤ TverbergCount 4 3 P) := by
  exact ElevenGeom.Assembly.sixteen
    ⟨@ElevenGeom.Seven.classify42, @ElevenGeom.Seven.classify52,
      @ElevenGeom.Seven.classify64, @ElevenGeom.Seven.classify63⟩
    ⟨ElevenGeom.Recovery.Seven.closed44, ElevenGeom.Recovery.Seven.closed53,
      ElevenGeom.Recovery.Seven.closed62, ElevenGeom.Recovery.Seven.closed45,
      ElevenGeom.Recovery.Seven.closed54, ElevenGeom.Recovery.Seven.closed63⟩
    ElevenGeom.Assembly.dischargeEight ElevenGeom.Assembly.dischargeNine
