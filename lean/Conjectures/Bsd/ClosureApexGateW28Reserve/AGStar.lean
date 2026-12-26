import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase11
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase06

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- SPDX-License-Identifier: Apache-2.0
   Preserve the p269 star hypothesis across the two namespaces. Transfer
   finite tensors and their prices, then pull the distance table back along
   the map of sites. No choice of an ambient degenerate scene is involved. -/
noncomputable section
open scoped Classical

namespace Conjectures.Bsd.ShaInitialV2.AG
open OAI.NumberTheory OAI.NumberTheory.RankCircuits OAI.NumberTheory.EllipticRank

def layout {S X : Type} (L : Transcendence.Tensor.Layout S X) :
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X :=
  ⟨L.rel, L.equivalence, L.separate, L.glue⟩

variable {S : Type} {W : Finset S → ℝ}

set_option maxHeartbeats 400000 in
def price (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W
    (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) :
    ExtendedRiemannHypothesis.Price W (ExtendedRiemannHypothesis.trivAV ℚ) where
  val L t := p.val (layout L) t
  ultra := p.ultra
  val_eq_bot := by
    intro X _ L t
    exact p.val_eq_bot (L := layout L) (T := t)
  val_tmul L M t u := p.val_tmul (layout L) (layout M) t u
  val_smul L c t := p.val_smul (layout L) c t
  mono_kernel := by
    intro X Y _ _ L M t u f hf hi h
    exact p.mono_kernel (L := layout L) (M := layout M) (T := t) (U := u)
      (f := f) hf hi h
  width_nonneg := p.width_nonneg
  width_singleton := p.width_singleton
  direct := by
    intro X I _ _ s L t hs hL ht
    exact p.direct (L := layout L) (T := t) hs hL ht

set_option maxHeartbeats 400000 in
theorem respects {p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W
    (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)}
    (h : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Respects p) :
    Modular.Respects (price p) := by
  intro X Y _ _ L t M u hc
  exact h (L := layout L) (t := t) (M := layout M) (u := u) hc

def tripod (x : Star.Tripod) : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.EllipticRank.Star.Tripod :=
  ⟨x.radius, x.dir, x.radius_nonneg, x.dir_zero⟩

def grove (x : Star.Grove) : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.EllipticRank.Star.Grove :=
  x.mapRange tripod (show tripod 0 = 0 from rfl)

theorem grove_zero : grove 0 = 0 := by
  apply Finsupp.ext
  intro i
  simp only [grove, Finsupp.mapRange_apply, Finsupp.zero_apply]
  rfl

theorem grove_smul (t : ℝ) (x : Star.Grove) : grove (t • x) = t • grove x := by
  apply Finsupp.ext
  intro i
  simp only [grove, Finsupp.mapRange_apply, Finsupp.smul_apply]
  change tripod (Star.Hub.ray (x i).dir (t * (x i).radius)) =
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.EllipticRank.Star.Hub.ray (x i).dir (t * (x i).radius)
  unfold Star.Hub.ray Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.EllipticRank.Star.Hub.ray
  split <;> rfl

theorem flat {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : E → Star.Grove} (h : Star.IsFlat a) :
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.EllipticRank.Star.IsFlat (fun v => grove (a v)) where
  zero := by rw [h.zero, grove_zero]
  smul ht v := by rw [h.smul ht, grove_smul]
  gap v w := by
    change Star.sqGap (a v) (a w) = _
    exact h.gap v w
  axes := by
    obtain ⟨U,hu,onU⟩ := h.axes
    refine ⟨U,hu,?_⟩
    intro v i hi
    rw [grove,Finsupp.mapRange_apply,onU v i hi]
    rfl

def site (x : Star.scene.Site) : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.EllipticRank.Star.scene.Site :=
  (x.1, grove x.2)

theorem step {x y : Star.scene.Site} {r : ℝ} (h : Scene.Step (S := Star.scene) x y r) :
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Scene.Step (S := Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.EllipticRank.Star.scene) (site x) (site y) r := by
  cases h with
  | apt a p q =>
    let A : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.EllipticRank.Star.scene.Apt _ :=
      ⟨fun v => grove (a.y v), flat (Star.isFlat_apt a)⟩
    exact Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Scene.Step.apt A p q

theorem starGoal (h : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.EllipticRank.Star.Goal) : Star.Goal := by
  intro s
  let T := s.image site
  obtain ⟨d,⟨w,p,hp,hd⟩,r⟩ := h T
  let f : s → T := fun x => ⟨site x.val, Finset.mem_image_of_mem _ x.2⟩
  let P : Modular.MPrice T := ⟨w, price p, Modular.Respects.preserves (p := price p) (respects hp)⟩
  refine ⟨_, (P.pull f).distances, ?_⟩
  intro x y t ht
  rw [Modular.MPrice.pull_d]
  exact (hd (f x) (f y)).symm.trans (r (f x) (f y) t (step ht))

end Conjectures.Bsd.ShaInitialV2.AG
end
