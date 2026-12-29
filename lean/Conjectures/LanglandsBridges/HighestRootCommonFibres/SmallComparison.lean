import Conjectures.LanglandsBridges.HighestRootCommonFibres.SmallAdjoint
import Conjectures.LanglandsBridges.HighestRootCommonFibres.SmallShift

noncomputable section
open scoped Classical
namespace HRC
open EIC
open ERL (F)
open Fund

variable {n : ℕ} {k : Type} [Field k]

namespace Fund

variable {i : Fin n} {d : ℕ} {g g' : Op (F k)} {f f' : X n k → X n k}
  {r : L} {v : Space (F k)}

-- The two pullback lattices agree, so integrality of a conjugated
-- endomorphism transfers by surjectivity on the standard representation.
theorem transfer_tests (h : Track i d g f) (h' : Track i d g' f')
    (he : ∀ w, ok (f w) ↔ ok (f' w)) (hr : Block n r) (hv : reg (g v)) :
    Tests n r (g' v) := by
  intro w hw
  obtain ⟨u,rfl⟩ := h'.surj w
  rw [h'.restrict_eq hr]
  apply (he _).mp
  rw [← h.restrict_eq hr]
  exact test_of_reg hv hr _ ((he _).mpr hw)

theorem transfer_reg (hn : n = 2 ∨ n = 3) (h : Track i d g f) (h' : Track i d g' f')
    (he : ∀ w, ok (f w) ↔ ok (f' w)) (hv : reg (g v)) : reg (g' v) := by
  have hr := gamma_block hn i
  have ht := transfer_tests h h' he hr hv
  constructor
  · exact recover hv hr ht (fun l => (h.rem _ hr v l).trans (h'.rem _ hr v l).symm)
  intro b hb
  rcases classify hn b hb with ⟨a,b,hab,rfl⟩|hq|⟨r,hr,j,rfl⟩|⟨r,hr,j,rfl⟩
  · exact ht.coord_int hr hn hab
  · rw [h'.fixed _ hb hq,← h.fixed _ hb hq]
    exact hv.coord _
  · have hp := ok_proj hv hr
    rw [h.pos r hr,← h.hom] at hp
    have hp' : ok (proj n k r (g' v)) := by
      rw [h'.pos r hr,← h'.hom]
      exact (he _).mp hp
    exact (intg_sign_iff _ _ _).mp (hp' j)
  · obtain ⟨u,hu⟩ := h'.surj (unitV k j)
    have hu' : ok (f' u) := by rw [hu]; exact unit_ok k j
    have hy := pair_ok (ok_dual hv hr) ((he u).mpr hu')
    rwa [h.neg r hr,← h'.neg r hr,hu,pair_unit,dual_apply,intg_sign_iff] at hy

theorem compared (hn : n = 2 ∨ n = 3) (h : Track i d g f) (h' : Track i d g' f') :
    same g g' ↔ ∀ w, ok (f w) ↔ ok (f' w) := by
  constructor
  · intro hs w
    have hr := gamma_block hn i
    have hz := pow_ne_zero d (factor_ne k i (-delta i))
    have hw := hs (embed n k (-delta i) ((factor k i (-delta i) ^ d)⁻¹ • w))
    rwa [h.emb _ hr,h'.emb _ hr,reg_embed hn hr,reg_embed hn hr,h.hom,h'.hom,
      smul_inv_smul₀ hz,smul_inv_smul₀ hz] at hw
  intro he v
  exact ⟨transfer_reg hn h h' he,transfer_reg hn h' h (fun w => (he w).symm)⟩

theorem cancel_scale (m : L) : same (g * scale k m) (g' * scale k m) ↔ same g g' := by
  refine ⟨fun h v => ?_,fun h v => h (scale k m v)⟩
  have he : scale k m (scale k (-m) v) = v := by
    rw [← mul_apply_eq_comp,← scale_add,add_neg_cancel,scale_zero,one_apply_eq_self]
  have hv := h (scale k (-m) v)
  rwa [mul_apply_eq_comp,mul_apply_eq_comp,he] at hv

end Fund

theorem small_iff [NeZero (2 : F k)] (hn : n = 2 ∨ n = 3) (q : ℕ) (i : Fin n) (h l : T n k)
    (hh : flag h.length h) (hl : flag l.length l) (he : h.length = l.length) :
    same (large q i h) (large q i l) ↔ equal h l := by
  have ht := track hn i h hh.2
  have lt := track hn i l hl.2
  rw [← he] at lt
  rw [large_body,large_body,cancel_scale]
  exact compared hn ht lt

end HRC
