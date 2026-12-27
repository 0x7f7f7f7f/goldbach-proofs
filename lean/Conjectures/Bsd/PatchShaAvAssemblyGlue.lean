import Mathlib
import Conjectures.Bsd.ClosurePatchShaFaithful
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2



theorem Conjectures.Bsd.PatchShaAvAssemblyGlue : ((Conjectures.Bsd.ShaAvCoarseV1.SAV.HasProjectiveModel ∧ Conjectures.Bsd.ShaAvCoarseV1.SAV.MetricKit ∧ Conjectures.Bsd.ShaAvCoarseV1.SAV.TorusKit ∧ Conjectures.Bsd.ShaAvCoarseV1.SAV.ArchTorusKit ∧ Conjectures.Bsd.ShaAvCoarseV1.Block1ReembedKit ∧ Conjectures.Bsd.ShaAvCoarseV1.Block2ShiftLaw ∧ Conjectures.Bsd.ShaAvArenaV2.BlockArenaTheory ∧ Conjectures.Bsd.ShaAvArenaV2.BlockMxTheory ∧ Conjectures.Bsd.ShaAvCoarseV1.Block5Approximation ∧ Conjectures.Bsd.ShaAvArenaV2.BlockBridgeToNoSimpleBad ∧ Conjectures.Bsd.ShaAvCoarseV1.BlockPoincareReduction ∧ Conjectures.Bsd.ShaAvCoarseV1.BlockPoincareDescent → Conjectures.Bsd.PatchShaFaithful.ShaAVAfterBaseChangeTheorem)) := by
  rintro ⟨model,metric,torus,arch,reembed,_shift,arena,mx,approx,bridge,red,descent⟩
  have simple := @bridge metric torus arch approx (@mx arch) arena
  have general := @red torus reembed simple
  exact @descent model general torus metric reembed
