import Conjectures.Bsd.ClosureErFoundW28Reserve.G2D1_05_BalletV6Example
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2D1_06_LitStadium

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Top barrel of the shard. It exports the V6 stadium and checks it on the
   concrete real-line seat, whose sampled flags move from 0 to 1. -/

noncomputable section

namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Arena

open Filter
open ErUpperMegaA.NSA PatchUpperBalletAirV4.BalletV4

/-- Uniform statement of the V6 stadium. -/
def LitStadiumV6 : Prop :=
  ∀ {α : Type} {Slow : Filter α} {seats : α → Set Slot} {m wingK : ℝ},
    0 < m → Lit Slow seats → Choreography Slow seats m wingK →
      ∀ᶠ x in Slow, ∃ K : ℝ, 1 ≤ K ∧ Stadium seats m x K

theorem litStadiumV6 : LitStadiumV6 := fun mp r c => Lit.stadium mp r c

variable {G : Scale} (κ : ErUpperMegaA.HX.Sig G)

/-- The concrete real-line seat of the V6 example. -/
def lineSlot : Slot :=
  ⟨G, κ, κ, Line.curve κ, Line.space κ, fun _ => Line.space κ, Line.design, Line.strip,
    1, Line.play κ, 1, Line.bundle κ⟩

theorem line_lit (large : Scale.lt (ErUpperMegaA.ScaleSeq.QS 400000) G) :
    Lit (⊤ : Filter Unit) (fun _ => {lineSlot κ}) :=
  ⟨Eventually.of_forall fun _ s hs => by
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact ⟨Line.floor κ large, Line.packs κ, Line.guides κ⟩⟩

theorem line_choreography :
    Choreography (⊤ : Filter Unit) (fun _ => {lineSlot κ}) 2 2 :=
  Eventually.of_forall fun _ => ⟨2, by norm_num, fun s hs => by
    rw [Set.mem_singleton_iff] at hs
    subst hs
    rw [max_self]
    exact ⟨Line.quota κ, Line.angle κ, Line.local_laws κ⟩⟩

/-- Non-vacuity: on every scale meeting the public size cutoff, the stadium
    hypotheses hold for a moving seat and the stadium conclusion follows. -/
theorem line_stadium (large : Scale.lt (ErUpperMegaA.ScaleSeq.QS 400000) G) :
    Lit (⊤ : Filter Unit) (fun _ => {lineSlot κ}) ∧
      Choreography (⊤ : Filter Unit) (fun _ => {lineSlot κ}) 2 2 ∧
      BalletV6.track (Line.play κ) 0 ≠ BalletV6.track (Line.play κ) 1 ∧
      ∃ K : ℝ, 1 ≤ K ∧ Stadium (fun _ : Unit => {lineSlot κ}) 2 () K := by
  have r := line_lit κ large
  have c := line_choreography κ
  exact ⟨r, c, Line.moves κ, eventually_top.mp (litStadiumV6 (by norm_num) r c) ()⟩

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Arena

/-- Shard export: the V6 stadium together with its real-line non-vacuity check. -/
theorem Conjectures.Bsd.ClosureErArithmeticRoot.G2D1_LitStadium :
    Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Arena.LitStadiumV6 ∧
      ∀ {G : Conjectures.Bsd.ErUpperMegaA.NSA.Scale} (κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G),
        Conjectures.Bsd.ErUpperMegaA.NSA.Scale.lt
            (Conjectures.Bsd.ErUpperMegaA.ScaleSeq.QS 400000) G →
          ∃ K : ℝ, 1 ≤ K ∧ Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Arena.Stadium
            (fun _ : Unit =>
              {Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Arena.lineSlot κ}) 2 () K :=
  ⟨Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Arena.litStadiumV6,
    fun κ large =>
      (Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Arena.line_stadium κ large).2.2.2⟩
