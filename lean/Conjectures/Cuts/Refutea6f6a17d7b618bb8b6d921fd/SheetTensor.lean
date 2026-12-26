import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.SheetLinks

/- Adapted from the verified BSD community modules ClosureC08OptimizerTheory.M11_Wave.
Original source openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Only the category sections used by the page construction are included.
The pointed ultralimit is supplied by the record model. -/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Ob
open Arr Cut

variable {C : Sheet} [C.Tensor]
  {X Y Z : C.Ob} {f g : C.Arr}
  {U V W : C.Cut}

section
variable (X Y Z : C.Ob)

@[simp] theorem src_plusMul : (plusMul X Y Z).src = ((HasPlus.plus (X) (Y))) * Z := by simp [plusMul]
@[simp] theorem tgt_plusMul : (plusMul X Y Z).tgt = (HasPlus.plus (X * Z) (Y * Z)) := by simp [plusMul]

theorem plusMul_on : (Arr.On (plusMul X Y Z) (((HasPlus.plus (X) (Y))) * Z) ((HasPlus.plus (X * Z) (Y * Z)))) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem fst_plusMul :
    (Arr.comp ((X * Z).fst (Y * Z)) (plusMul X Y Z)) = X.fst Y * Z.id := by
  rw [plusMul]; simpa only [Arr.tgt_mul, Ob.tgt_fst, Ob.tgt_id, Ob.tgt_snd] using Arr.fst_comp_pair (X.fst Y * Z.id) (X.snd Y * Z.id)

@[simp] theorem snd_plusMul :
    (Arr.comp ((X * Z).snd (Y * Z)) (plusMul X Y Z)) = X.snd Y * Z.id := by
  rw [plusMul]; simpa only [Arr.tgt_mul, Ob.tgt_fst, Ob.tgt_id, Ob.tgt_snd] using Arr.snd_comp_pair (f := X.fst Y * Z.id) (g := X.snd Y * Z.id) rfl rfl (by simp)

@[simp] theorem plusMul_inl :
    (Arr.comp (plusMul X Y Z) (X.inl Y * Z.id)) = (X * Z).inl (Y * Z) := by
  focus (rewrite [plusMul, pair_comp, ← comp_mul_id, ← comp_mul_id,
       fst_inl, snd_inl, zero_mul_arr, ← id_mul, pair_zero_right]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact Arr.comp_id (by simp)

@[simp] theorem plusMul_inr :
    (Arr.comp (plusMul X Y Z) (X.inr Y * Z.id)) = (X * Z).inr (Y * Z) := by
  focus (rewrite [plusMul, pair_comp, ← comp_mul_id, ← comp_mul_id,
       fst_inr, snd_inr, zero_mul_arr, ← id_mul, pair_zero_left]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact Arr.comp_id (by simp)

end

section
variable (Z X Y : C.Ob)

@[simp] theorem src_mulPlus : (mulPlus Z X Y).src = Z * ((HasPlus.plus (X) (Y))) := by simp [mulPlus]
@[simp] theorem tgt_mulPlus : (mulPlus Z X Y).tgt = (HasPlus.plus (Z * X) (Z * Y)) := by simp [mulPlus]

theorem mulPlus_on : (Arr.On (mulPlus Z X Y) (Z * ((HasPlus.plus (X) (Y)))) ((HasPlus.plus (Z * X) (Z * Y)))) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem fst_mulPlus :
    (Arr.comp ((Z * X).fst (Z * Y)) (mulPlus Z X Y)) = Z.id * X.fst Y := by
  rw [mulPlus]; simpa only [Arr.tgt_mul, Ob.tgt_fst, Ob.tgt_id, Ob.tgt_snd] using Arr.fst_comp_pair (Z.id * X.fst Y) (Z.id * X.snd Y)

@[simp] theorem snd_mulPlus :
    (Arr.comp ((Z * X).snd (Z * Y)) (mulPlus Z X Y)) = Z.id * X.snd Y := by
  rw [mulPlus]; simpa only [Arr.tgt_mul, Ob.tgt_fst, Ob.tgt_id, Ob.tgt_snd] using Arr.snd_comp_pair (f := Z.id * X.fst Y) (g := Z.id * X.snd Y) rfl rfl (by simp)

@[simp] theorem mulPlus_inl :
    (Arr.comp (mulPlus Z X Y) (Z.id * X.inl Y)) = (Z * X).inl (Z * Y) := by
  focus (rewrite [mulPlus, pair_comp, ← id_mul_comp, ← id_mul_comp,
       fst_inl, snd_inl, mul_zero_arr, ← id_mul, pair_zero_right]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact Arr.comp_id (by simp)

@[simp] theorem mulPlus_inr :
    (Arr.comp (mulPlus Z X Y) (Z.id * X.inr Y)) = (Z * X).inr (Z * Y) := by
  focus (rewrite [mulPlus, pair_comp, ← id_mul_comp, ← id_mul_comp,
       fst_inr, snd_inr, mul_zero_arr, ← id_mul, pair_zero_left]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact Arr.comp_id (by simp)

end

section
variable (X Y Z : C.Ob)

theorem plusMul_copair :
    (Arr.comp (plusMul X Y Z) ((X.inl Y * Z.id).copair (X.inr Y * Z.id))) =
      ((HasPlus.plus (X * Z) (Y * Z))).id := by
  focus (rewrite [comp_copair, plusMul_inl, plusMul_inr, copair_inl_inr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem copair_plusMul :
    (Arr.comp ((X.inl Y * Z.id).copair (X.inr Y * Z.id)) (plusMul X Y Z)) =
      (((HasPlus.plus (X) (Y))) * Z).id := by
  focus (rewrite [plusMul, copair_pair, ← comp_mul_id, ← comp_mul_id,
       ← add_mul_arr, inl_fst_add_inr_snd, ← id_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

@[simp] theorem mono_plusMul : (plusMul X Y Z).Mono :=
  mono_of_left_inv ((copair_plusMul ..).trans (by rw [src_plusMul]))

@[simp] theorem epi_plusMul : (plusMul X Y Z).Epi :=
  epi_of_right_inv ((plusMul_copair ..).trans (by rw [tgt_plusMul]))

@[simp] theorem iso_plusMul : (plusMul X Y Z).Iso :=
  ⟨mono_plusMul .., epi_plusMul ..⟩

theorem inv_plusMul :
    (plusMul X Y Z).inv = (X.inl Y * Z.id).copair (X.inr Y * Z.id) :=
  (iso_plusMul ..).inv_eq_of_right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by rw [plusMul_copair, tgt_plusMul])

end

section
variable (Z X Y : C.Ob)

theorem mulPlus_copair :
    (Arr.comp (mulPlus Z X Y) ((Z.id * X.inl Y).copair (Z.id * X.inr Y))) =
      ((HasPlus.plus (Z * X) (Z * Y))).id := by
  focus (rewrite [comp_copair, mulPlus_inl, mulPlus_inr, copair_inl_inr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem copair_mulPlus :
    (Arr.comp ((Z.id * X.inl Y).copair (Z.id * X.inr Y)) (mulPlus Z X Y)) =
      (Z * ((HasPlus.plus (X) (Y)))).id := by
  focus (rewrite [mulPlus, copair_pair, ← id_mul_comp, ← id_mul_comp,
       ← mul_add_arr, inl_fst_add_inr_snd, ← id_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

@[simp] theorem mono_mulPlus : (mulPlus Z X Y).Mono :=
  mono_of_left_inv ((copair_mulPlus ..).trans (by rw [src_mulPlus]))

@[simp] theorem epi_mulPlus : (mulPlus Z X Y).Epi :=
  epi_of_right_inv ((mulPlus_copair ..).trans (by rw [tgt_mulPlus]))

@[simp] theorem iso_mulPlus : (mulPlus Z X Y).Iso :=
  ⟨mono_mulPlus .., epi_mulPlus ..⟩

theorem inv_mulPlus :
    (mulPlus Z X Y).inv = (Z.id * X.inl Y).copair (Z.id * X.inr Y) :=
  (iso_mulPlus ..).inv_eq_of_right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by rw [mulPlus_copair, tgt_mulPlus])

end

theorem plusMul_pair (nf : f.tgt = X) (ng : g.tgt = Y) {h : C.Arr}
    (nh : h.tgt = Z) (s : f.src = g.src) :
    (Arr.comp (plusMul X Y Z) ((f.pair g) * h)) = (f * h).pair (g * h) := by
  rw [plusMul, pair_comp, ← comp_mul_comp, ← comp_mul_comp,
      show Arr.comp (X.fst Y) (f.pair g) = f by simpa only [nf, ng] using Arr.fst_comp_pair f g,
      show Arr.comp (X.snd Y) (f.pair g) = g by simpa only [nf, ng] using Arr.snd_comp_pair nf ng s,
      id_comp nh] <;> simp [nf, ng, nh, s]

theorem copair_mul (nf : f.src = X) (ng : g.src = Y) {h : C.Arr}
    (nh : h.src = Z) (t : f.tgt = g.tgt) :
    (f.copair g) * h = (Arr.comp ((f * h).copair (g * h)) (plusMul X Y Z)) := by
  focus (rewrite [plusMul, copair_pair, ← comp_mul_comp, ← comp_mul_comp, comp_id,
       ← add_mul_arr, ← nf, ← ng]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem plusMul_nat (f g h : C.Arr) :
    (Arr.comp (plusMul f.tgt g.tgt h.tgt) (((HasPlus.plus (f) (g))) * h)) =
      (Arr.comp (((HasPlus.plus (f * h) (g * h)))) (plusMul f.src g.src h.src)) := by
  focus (rewrite [plus_eq_pair f g, plusMul_pair, plusMul, plus_pair, ← comp_mul_comp,
       ← comp_mul_comp, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mulPlus_pair (nf : f.tgt = X) (ng : g.tgt = Y) {h : C.Arr}
    (nh : h.tgt = Z) (s : f.src = g.src) :
    (Arr.comp (mulPlus Z X Y) (h * (f.pair g))) = (h * f).pair (h * g) := by
  rw [mulPlus, pair_comp, ← comp_mul_comp, ← comp_mul_comp,
      show Arr.comp (X.fst Y) (f.pair g) = f by simpa only [nf, ng] using Arr.fst_comp_pair f g,
      show Arr.comp (X.snd Y) (f.pair g) = g by simpa only [nf, ng] using Arr.snd_comp_pair nf ng s,
      id_comp nh] <;> simp [nf, ng, nh, s]

theorem mul_copair (nf : f.src = X) (ng : g.src = Y) {h : C.Arr}
    (nh : h.src = Z) (t : f.tgt = g.tgt) :
    h * (f.copair g) = (Arr.comp ((h * f).copair (h * g)) (mulPlus Z X Y)) := by
  focus (rewrite [mulPlus, copair_pair, ← comp_mul_comp, ← comp_mul_comp, comp_id,
       ← mul_add_arr, ← nf, ← ng]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mulPlus_nat (h f g : C.Arr) :
    (Arr.comp (mulPlus h.tgt f.tgt g.tgt) (h * ((HasPlus.plus (f) (g))))) =
      (Arr.comp (((HasPlus.plus (h * f) (h * g)))) (mulPlus h.src f.src g.src)) := by
  focus (rewrite [plus_eq_pair f g, mulPlus_pair, mulPlus, plus_pair, ← comp_mul_comp,
       ← comp_mul_comp, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem plusMul_nat_on {X' Y' Z' : C.Ob} {h : C.Arr}
    (nf : (Arr.On (f) (X) (X'))) (ng : (Arr.On (g) (Y) (Y'))) (nh : (Arr.On (h) (Z) (Z'))) :
    (Arr.comp (plusMul X' Y' Z') (((HasPlus.plus (f) (g))) * h)) =
      (Arr.comp (((HasPlus.plus (f * h) (g * h)))) (plusMul X Y Z)) := by
  rw [← nf.tgt, ← ng.tgt, ← nh.tgt, plusMul_nat, nf.src, ng.src, nh.src]

theorem tgt_plusMul_ext (nf : f.tgt = ((HasPlus.plus (X) (Y))) * Z) (ng : g.tgt = ((HasPlus.plus (X) (Y))) * Z)
    (hl : (Arr.comp (X.fst Y * Z.id) (f)) = (Arr.comp (X.fst Y * Z.id) (g)))
    (hr : (Arr.comp (X.snd Y * Z.id) (f)) = (Arr.comp (X.snd Y * Z.id) (g))) : f = g := by
  apply (mono_plusMul X Y Z).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [plusMul, pair_comp, pair_comp, hl, hr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem src_plusMul_ext (nf : f.src = ((HasPlus.plus (X) (Y))) * Z) (ng : g.src = ((HasPlus.plus (X) (Y))) * Z)
    (hl : (Arr.comp (f) (X.inl Y * Z.id)) = (Arr.comp (g) (X.inl Y * Z.id)))
    (hr : (Arr.comp (f) (X.inr Y * Z.id)) = (Arr.comp (g) (X.inr Y * Z.id))) : f = g := by
  apply (iso_plusMul X Y Z).inv.epi.cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [inv_plusMul, comp_copair, comp_copair, hl, hr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mulPlus_nat_on {X' Y' Z' : C.Ob} {h : C.Arr}
    (nf : (Arr.On (f) (X) (X'))) (ng : (Arr.On (g) (Y) (Y'))) (nh : (Arr.On (h) (Z) (Z'))) :
    (Arr.comp (mulPlus Z' X' Y') (h * ((HasPlus.plus (f) (g))))) =
      (Arr.comp (((HasPlus.plus (h * f) (h * g)))) (mulPlus Z X Y)) := by
  rw [← nf.tgt, ← ng.tgt, ← nh.tgt, mulPlus_nat, nf.src, ng.src, nh.src]

theorem tgt_mulPlus_ext (nf : f.tgt = Z * ((HasPlus.plus (X) (Y)))) (ng : g.tgt = Z * ((HasPlus.plus (X) (Y))))
    (hl : (Arr.comp (Z.id * X.fst Y) (f)) = (Arr.comp (Z.id * X.fst Y) (g)))
    (hr : (Arr.comp (Z.id * X.snd Y) (f)) = (Arr.comp (Z.id * X.snd Y) (g))) : f = g := by
  apply (mono_mulPlus Z X Y).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [mulPlus, pair_comp, pair_comp, hl, hr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem src_mulPlus_ext (nf : f.src = Z * ((HasPlus.plus (X) (Y)))) (ng : g.src = Z * ((HasPlus.plus (X) (Y))))
    (hl : (Arr.comp (f) (Z.id * X.inl Y)) = (Arr.comp (g) (Z.id * X.inl Y)))
    (hr : (Arr.comp (f) (Z.id * X.inr Y)) = (Arr.comp (g) (Z.id * X.inr Y))) : f = g := by
  apply (iso_mulPlus Z X Y).inv.epi.cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [inv_mulPlus, comp_copair, comp_copair, hl, hr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem im_copair_mul (t : f.tgt = g.tgt) (h : C.Arr) :
    ((f.copair g) * h).im = (f * h).im ⊔ (g * h).im := by
  focus (rewrite [copair_mul rfl rfl rfl t, (epi_plusMul ..).im_comp, im_copair]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem ker_pair_mul (s : f.src = g.src) (h : C.Arr) :
    ((f.pair g) * h).ker = (f * h).ker ⊓ (g * h).ker := by
  focus (rewrite [← (mono_plusMul f.tgt g.tgt h.tgt).ker_comp,
       plusMul_pair, ker_pair]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem map_plusMul_box [C.Rectangle] (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ Z.full) :
    (plusMul X Y Z).map ((X.box Y U V) * W) =
      (X * Z).box (Y * Z) (U * W) (V * W) := by
  rw [box, sup_mul_cut, map_sup,
      ← map_mul_id hu hw,
      ← map_mul_id hv hw,
      ← map_comp, ← map_comp, plusMul_inl, plusMul_inr]
  rfl

theorem im_mul_copair (t : f.tgt = g.tgt) (h : C.Arr) :
    (h * (f.copair g)).im = (h * f).im ⊔ (h * g).im := by
  focus (rewrite [mul_copair rfl rfl rfl t, (epi_mulPlus ..).im_comp, im_copair]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem ker_mul_pair (s : f.src = g.src) (h : C.Arr) :
    (h * (f.pair g)).ker = (h * f).ker ⊓ (h * g).ker := by
  focus (rewrite [← (mono_mulPlus h.tgt f.tgt g.tgt).ker_comp,
       mulPlus_pair, ker_pair]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem map_mulPlus_box [C.Rectangle] (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ Z.full) :
    (mulPlus Z X Y).map (W * (X.box Y U V)) =
      (Z * X).box (Z * Y) (W * U) (W * V) := by
  rw [box, mul_sup_cut, map_sup,
      ← map_id_mul hw hu,
      ← map_id_mul hw hv,
      ← map_comp, ← map_comp, mulPlus_inl, mulPlus_inr]
  rfl

theorem mulPlus_swap (X Y Z : C.Ob) :
    (Arr.comp (mulPlus Z X Y) (((HasPlus.plus (X) (Y))).swap Z)) =
      (Arr.comp (((HasPlus.plus (X.swap Z) (Y.swap Z)))) (plusMul X Y Z)) := by
  focus (rewrite [mulPlus, pair_comp, plusMul, plus_pair,
       swap_nat_of_tgt, swap_nat_of_tgt, src_fst, src_id, src_snd]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem plusMul_swap (Z X Y : C.Ob) :
    (Arr.comp (plusMul X Y Z) (Z.swap ((HasPlus.plus (X) (Y))))) =
      (Arr.comp (((HasPlus.plus (Z.swap X) (Z.swap Y)))) (mulPlus Z X Y)) := by
  focus (rewrite [plusMul, pair_comp, mulPlus, plus_pair,
       swap_nat_of_tgt, swap_nat_of_tgt, src_id, src_fst, src_snd]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

@[simp] theorem plusMul_one (X Y : C.Ob) :
    plusMul X Y 1 = ((HasPlus.plus (X) (Y))).id := by simp [plusMul,id_one]

@[simp] theorem one_mulPlus (X Y : C.Ob) :
    mulPlus 1 X Y = ((HasPlus.plus (X) (Y))).id := by simp [mulPlus,id_one]

theorem plusMul_mul (X Y Z T : C.Ob) :
    plusMul X Y (Z*T) =
      (Arr.comp (plusMul (X*Z) (Y*Z) T) (plusMul X Y Z * T.id)) := by
  focus (rewrite [plusMul.eq_def X Y Z, plusMul_pair, plusMul, id_mul,
       mul_assoc, mul_assoc]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mul_mulPlus (T Z X Y : C.Ob) :
    mulPlus (T*Z) X Y =
      (Arr.comp (mulPlus T (Z*X) (Z*Y)) (T.id * mulPlus Z X Y)) := by
  focus (rewrite [mulPlus.eq_def Z X Y, mulPlus_pair, mulPlus, id_mul,
       mul_assoc, mul_assoc]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem plusMul_mulPlus (T X Y Z : C.Ob) :
    (Arr.comp (plusMul (T*X) (T*Y) Z) (mulPlus T X Y * Z.id)) =
      (Arr.comp (mulPlus T (X*Z) (Y*Z)) (T.id * plusMul X Y Z)) := by
  focus (rewrite [mulPlus.eq_def T X Y, plusMul_pair, plusMul, mulPlus_pair,
       mul_assoc, mul_assoc]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Conjectures.Bsd.SeedC03.Sheet.Ob

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Arr Ob Cut

variable {C : Sheet}
  {f g f' g' u v w : C.Arr} {X Y Z : C.Ob}

theorem Exact.of_epi_epi_mono (p : Exact f g)
    (eu : u.Epi) (ev : v.Epi) (mw : w.Mono)
    (sf : (Arr.comp (v) (f)) = (Arr.comp (f') (u))) (sg : (Arr.comp (w) (g)) = (Arr.comp (g') (v)))
    (hu : u.tgt = f'.src)
    (hv : v.tgt = g'.src)
    (hw : g.tgt = w.src) :
    Exact f' g' := by
  refine ⟨?_, ?_⟩
  · simpa only [tgt_comp,hv] using congrArg Arr.tgt sf.symm
  rw [← eu.im_comp hu, ← sf, im_comp, p.eq, ← mw.ker_comp hw, sg,
      ker_comp hv, ev.map_comap (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))]

variable [C.Tensor]

namespace Arr

theorem Epi.mul_flip (e : (f*g).Epi) : (g*f).Epi := by
  rw [← swap_conj]
  exact (epi_swap ..).comp (e.comp (epi_swap ..) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem Mono.mul_flip (m : (f*g).Mono) : (g*f).Mono := by
  rw [← swap_conj]
  exact (mono_swap ..).comp (m.comp (mono_swap ..) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

end Arr

theorem Exact.mul_flip (p : Exact (f*f') (g*g'))
    (e : f.tgt = g.src) (e' : f'.tgt = g'.src) :
    Exact (f'*f) (g'*g) :=
  p.of_epi_epi_mono (epi_swap ..) (epi_swap ..) (mono_swap ..)
    (swap_nat ..) (swap_nat_of_src e.symm e'.symm)
    (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

namespace Ob.Flat

theorem exact_mul_id (h : X.Flat) (p : Exact f g) :
    Exact (f * X.id) (g * X.id) :=
  h p

theorem exact_id_mul (h : X.Flat) (p : Exact f g) :
    Exact (X.id * f) (X.id * g) :=
  (h p).mul_flip p.mid rfl

theorem mono_mul_id (h : X.Flat) (m : f.Mono) : (f * X.id).Mono := by
  have p : Exact ((0 : C.Ob).zero f.src) f := ⟨rfl,by rw [im_zero,m.ker]⟩
  rw [Mono, ← (h p).eq, zero_mul_arr, im_zero]

theorem epi_mul_id (h : X.Flat) (e : f.Epi) : (f * X.id).Epi := by
  have p : Exact f (f.tgt.zero 0) := ⟨rfl,by rw [ker_zero,e.im]⟩
  rw [Epi, (h p).eq, zero_mul_arr, ker_zero, src_id, tgt_mul, tgt_id]

theorem mono_id_mul (h : X.Flat) (m : f.Mono) : (X.id * f).Mono :=
  (h.mono_mul_id m).mul_flip

theorem epi_id_mul (h : X.Flat) (e : f.Epi) : (X.id * f).Epi :=
  (h.epi_mul_id e).mul_flip

theorem shortExact_mul_id (h : X.Flat) (p : ShortExact f g) :
    ShortExact (f * X.id) (g * X.id) :=
  ⟨h p.toExact, h.mono_mul_id p.mono, h.epi_mul_id p.epi⟩

theorem shortExact_id_mul (h : X.Flat) (p : ShortExact f g) :
    ShortExact (X.id * f) (X.id * g) :=
  ⟨h.exact_id_mul p.toExact, h.mono_id_mul p.mono, h.epi_id_mul p.epi⟩

end Ob.Flat

section
variable [C.Biexact]

theorem Ob.flat (X : C.Ob) : X.Flat := Biexact.flat X

instance : C.RightExact where
  epi X _ e := X.flat.epi_mul_id e
  exact X _ _ p _ := X.flat p

theorem Exact.mul_id (p : Exact f g) (X : C.Ob) :
    Exact (f * X.id) (g * X.id) :=
  X.flat p

theorem Exact.id_mul (p : Exact f g) (X : C.Ob) :
    Exact (X.id * f) (X.id * g) :=
  X.flat.exact_id_mul p

theorem ShortExact.mul_id (p : ShortExact f g) (X : C.Ob) :
    ShortExact (f * X.id) (g * X.id) :=
  X.flat.shortExact_mul_id p

theorem ShortExact.id_mul (p : ShortExact f g) (X : C.Ob) :
    ShortExact (X.id * f) (X.id * g) :=
  X.flat.shortExact_id_mul p

theorem Arr.Mono.mul (mf : f.Mono) (mg : g.Mono) : (f*g).Mono := by
  rw [mul_eq_comp]
  exact (g.tgt.flat.mono_mul_id mf).comp (f.src.flat.mono_id_mul mg) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

end

section
variable [C.RightExact]

theorem Arr.Epi.mul_id (e : f.Epi) (X : C.Ob) : (f * X.id).Epi :=
  RightExact.epi X e

theorem Arr.Epi.id_mul (e : f.Epi) (X : C.Ob) : (X.id * f).Epi :=
  (e.mul_id X).mul_flip

theorem Arr.Epi.mul (ef : f.Epi) (eg : g.Epi) : (f*g).Epi := by
  rw [mul_eq_comp]
  exact (ef.mul_id _).comp (eg.id_mul _) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem Exact.mul_id_of_epi (p : Exact f g) (e : g.Epi) (X : C.Ob) :
    Exact (f * X.id) (g * X.id) :=
  RightExact.exact X p e

theorem Exact.id_mul_of_epi (p : Exact f g) (e : g.Epi) (X : C.Ob) :
    Exact (X.id * f) (X.id * g) :=
  (p.mul_id_of_epi e X).mul_flip p.mid rfl

end

namespace Ob

@[simp] theorem flat_one : (1 : C.Ob).Flat := by
  intro f g p
  rw [id_one, mul_one, mul_one]
  exact p

theorem Flat.mul (h : X.Flat) (k : Y.Flat) : (X*Y).Flat := by
  intro f g p
  rw [id_mul, ← mul_assoc, ← mul_assoc]
  exact k (h p)

end Ob

theorem Exact.im_le_ker_mul_id (p : Exact f g) (X : C.Ob) :
    (f * X.id).im ≤ (g * X.id).ker := by
  have m : (f * X.id).tgt = (g * X.id).src := by simp [p.mid]
  rw [← comp_eq_zero_iff m, ← comp_mul_id p.mid, (Arr.comp_eq_zero_iff p.mid).mpr p.eq.le, zero_mul_arr]
  simp

theorem Arr.cylinder_comm (f u : C.Arr) :
    (Arr.comp (f * u.tgt.id) (f.src.id * u)) = (Arr.comp (f.tgt.id * u) (f * u.src.id)) :=
  (mul_eq_comp ..).symm.trans (mul_eq_comp' ..)

theorem Arr.cylinder_comm_on (hf : (Arr.On (f) (X) (Y))) {W : C.Ob} (hu : (Arr.On (u) (Z) (W))) :
    (Arr.comp (f * W.id) (X.id * u)) = (Arr.comp (Y.id * u) (f * Z.id)) := by
  rw [← hu.tgt, ← hu.src, ← hf.src, ← hf.tgt, cylinder_comm]

theorem Arr.map_cylinder_ker_le (f u : C.Arr) :
    (f.src.id * u).map (f * u.src.id).ker ≤ (f * u.tgt.id).ker := by
  rw [map_le_iff_le_comap (by simpa [Arr.src_mul, Ob.src_id] using (f * u.src.id).ker_le_full), ← ker_comp (by simp), cylinder_comm]
  exact ker_le_ker_comp ..

theorem Arr.map_cylinder_im_le (f u : C.Arr) :
    (f.tgt.id * u).map (f * u.src.id).im ≤ (f * u.tgt.id).im := by
  rw [← im_comp, ← cylinder_comm]
  exact im_comp_le_im ..

namespace Ob

theorem Flat.retract (h : Y.Flat)
    (hu : (Arr.On (u) (X) (Y))) (hv : (Arr.On (v) (Y) (X))) (e : (Arr.comp (v) (u)) = X.id) :
    X.Flat := by
  intro f g p
  refine ⟨by simp [p.mid], le_antisymm (p.im_le_ker_mul_id X) ?_⟩
  have hk := map_cylinder_ker_le g u
  rw [hu.src, hu.tgt, ← (h p).eq] at hk
  have hi := map_cylinder_im_le f v
  rw [hv.src, hv.tgt, p.mid] at hi
  refine le_trans ?_ (((g.src.id * v).map_mono hk).trans hi)
  focus (rewrite [← map_comp, ← id_mul_comp, e, ← id_mul, map_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact le_inf le_rfl (by rw [show g.src * X = (g * X.id).src by simp]; exact (g * X.id).ker_le_full)

theorem Flat.iso (h : X.Flat) (hf : (Arr.On (f) (X) (Y))) (i : f.Iso) : Y.Flat :=
  h.retract (u := f.inv) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) hf (by rw [i.comp_inv, hf.tgt])

theorem flat_iff_of_iso (hf : (Arr.On (f) (X) (Y))) (i : f.Iso) : X.Flat ↔ Y.Flat :=
  ⟨fun h => h.iso hf i, fun k => k.iso (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) i.inv⟩

theorem Flat.mul_flip (h : (X*Y).Flat) : (Y*X).Flat :=
  h.iso (swap_on ..) (iso_swap ..)

theorem flat_of_full_bot (h : X.full = ⊥) : X.Flat := by
  refine flat_one.retract (u := X.zero 1) (v := (1 : C.Ob).zero X) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) ?_
  rw [zero_comp, src_zero]
  exact ((eq_zero_iff_im (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).mpr (by rw [im_id,h])).symm

@[simp] theorem flat_zero : (0 : C.Ob).Flat := flat_of_full_bot full_zero

@[simp] theorem flat_tag [C.Tag] (X : C.Ob) (r : ℝ) :
    (X.tag r).Flat ↔ X.Flat :=
  (flat_iff_of_iso (enter_on ..) (iso_enter ..)).symm

end Ob

omit [C.Tensor] in

theorem Exact.of_epi_mono_mono (p : Exact f' g')
    (eu : u.Epi) (mv : v.Mono) (mw : w.Mono)
    (sf : (Arr.comp (v) (f)) = (Arr.comp (f') (u))) (sg : (Arr.comp (w) (g)) = (Arr.comp (g') (v)))
    (hu : u.tgt = f'.src)
    (hv : f.tgt = v.src)
    (hw : g.tgt = w.src) :
    Exact f g := by
  have mid : v.tgt = g'.src := by
    simpa only [tgt_comp,p.mid] using congrArg Arr.tgt sf
  refine ⟨?_, ?_⟩
  · simpa only [src_comp, ← hv] using congrArg Arr.src sg.symm
  rw [← mw.ker_comp hw, sg, ker_comp mid, ← p.eq, ← eu.im_comp hu, ← sf,
      im_comp, mv.comap_map (by rw [← hv]; exact Arr.im_le_full _)]

theorem Ob.mulPlus_nat_id (f : C.Arr) (X Y : C.Ob) :
    (Arr.comp (mulPlus f.tgt X Y) (f * ((HasPlus.plus (X) (Y))).id)) =
      (Arr.comp (((HasPlus.plus (f * X.id) (f * Y.id)))) (mulPlus f.src X Y)) := by
  simpa only [src_id,tgt_id,id_plus_id] using mulPlus_nat f X.id Y.id

theorem Ob.plusMul_nat_id (X Y : C.Ob) (f : C.Arr) :
    (Arr.comp (plusMul X Y f.tgt) (((HasPlus.plus (X) (Y))).id * f)) =
      (Arr.comp (((HasPlus.plus (X.id * f) (Y.id * f)))) (plusMul X Y f.src)) := by
  simpa only [src_id,tgt_id,id_plus_id] using plusMul_nat X.id Y.id f

theorem Ob.Flat.plus (h : X.Flat) (k : Y.Flat) : ((HasPlus.plus (X) (Y))).Flat := by
  intro f g p
  apply ((h p).plus (k p)).of_epi_mono_mono
    (epi_mulPlus ..) (mono_mulPlus ..) (mono_mulPlus g.tgt X Y)
    (mulPlus_nat_id ..) _ (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [p.mid, mulPlus_nat_id]

@[simp] theorem Ob.flat_plus :
    ((HasPlus.plus (X) (Y))).Flat ↔ X.Flat ∧ Y.Flat := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.1.plus h.2⟩
  · exact h.retract (u := X.inl Y) (v := X.fst Y) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ Ob.fst_inl
  · exact h.retract (u := X.inr Y) (v := X.snd Y) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ Ob.snd_inr

class EnoughFlat (C : Sheet) [C.Tensor] : Prop where
  cover (X : C.Ob) : ∃ p : C.Arr, p.tgt = X ∧ p.Epi ∧ p.src.Flat

instance [C.Biexact] : C.EnoughFlat where
  cover X := ⟨X.id, rfl, epi_id _, X.flat⟩

omit [C.Tensor] in
theorem Arr.Mono.exists_epi_over (m : g.Mono) (t : f.tgt = g.tgt) (e : f.im = g.im) :
    ∃ u : C.Arr, u.tgt = g.src ∧ u.Epi ∧ (Arr.comp (g) (u)) = f := by
  obtain ⟨u,h,rfl⟩ := (exists_comp_eq_iff m t).mpr e.le
  refine ⟨u,h.tgt,?_,rfl⟩
  rw [Epi,h.tgt]
  apply (m.map_inj (by rw [← h.tgt]; exact u.im_le_full) le_rfl).mp
  rw [map_full rfl, ← im_comp, e]

omit [C.Tensor] in
theorem Arr.exists_epi_mono_fact [C.Reg] (f : C.Arr) :
    ∃ u v : C.Arr, u.tgt = v.src ∧ u.Epi ∧ v.Mono ∧ (Arr.comp (v) (u)) = f := by
  obtain ⟨u,tu,e,c⟩ := (mono_incl f.tgt f.im).exists_epi_over (f := f) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    (im_incl f.im_le_full).symm
  exact ⟨u, _, tu, e, mono_incl .., c⟩

theorem Ob.flat_iff_mono [C.Reg] [C.RightExact] :
    X.Flat ↔ ∀ f : C.Arr, f.Mono → (f * X.id).Mono := by
  refine ⟨fun h _ => h.mono_mul_id, ?_⟩
  intro h f g p
  obtain ⟨u,v,t,e,m,rfl⟩ := g.exists_epi_mono_fact
  have q : Exact f u := ⟨p.mid, p.eq.trans (m.ker_comp t)⟩
  rw [comp_mul_id t]
  have qx := q.mul_id_of_epi e X
  exact ⟨by simp [qx.mid, t], by rw [qx.eq, (h v m).ker_comp (by simp [t])]⟩

theorem rightExact_of_kernels
    (epi : ∀ g : C.Arr, g.Epi → ∀ X : C.Ob, (g * X.id).Epi)
    (test : ∀ g : C.Arr, g.Epi → ∀ X : C.Ob, ∃ f : C.Arr, Exact f g ∧ f.Mono ∧
      Exact (f * X.id) (g * X.id)) :
    C.RightExact where
  epi X g e := epi g e X
  exact X f g p e := by
    obtain ⟨v,q,m,h⟩ := test g e X
    obtain ⟨u,t,d,rfl⟩ :=
      m.exists_epi_over (p.mid.trans q.mid.symm) (p.eq.trans q.eq.symm)
    rw [comp_mul_id t]
    exact ⟨by simp [h.mid, t], by rw [Arr.im_comp, (epi _ d _).im, show (u * X.id).tgt = (v * X.id).src by simp [t], Arr.map_full rfl, h.eq]⟩

theorem Cut.wt_mul_rotation [C.Rectangle] {U V : C.Cut}
    (h : U*V ≤ (X*Y*Z).full) :
    U*V ≤ (X*(Y*Z)).full := by rwa [← mul_assoc]

end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Arr Ob

variable {C D : Sheet}

namespace Splits
variable [D.Tensor]

section
variable {ι : Type 1} [Monoid ι] {P : ι → Prop} {ob : ι → D.Ob}
    (s : Splits P ob)

@[simp] theorem src_unit : s.unit.src = ob 1 := s.unit_on.src
@[simp] theorem tgt_unit : s.unit.tgt = 1 := s.unit_on.tgt
@[simp] theorem src_split (X Y) : (s.split X Y).src = ob (X * Y) := (s.split_on X Y).src
@[simp] theorem tgt_split (X Y) : (s.split X Y).tgt = ob X * ob Y := (s.split_on X Y).tgt

end

variable [Monoid C.Ob] {F : C.Map D} (s : Splits F.Dom F.ob)

def one : F.Link :=
  ⟨1, 1, s.dom_one, s.unit, s.unit_on, s.unit_iso⟩

private lemma _iso_mul {D : Sheet} [D.Tensor] {f g : D.Arr} (hf : f.Iso) (hg : g.Iso) : (f * g).Iso :=
  ⟨Arr.mono_of_left_inv (g := f.inv * g.inv) (by rw [← Arr.comp_mul_comp (by simp) (by simp), hf.inv_comp, hg.inv_comp, Arr.src_mul, Ob.id_mul]),
   Arr.epi_of_right_inv (g := f.inv * g.inv) (by rw [← Arr.comp_mul_comp (by simp) (by simp), hf.comp_inv, hg.comp_inv, Arr.tgt_mul, Ob.id_mul])⟩

def mul (l m : F.Link) : F.Link :=
  ⟨l.src * m.src, l.tgt * m.tgt, s.dom_mul l.dom m.dom,
    (Arr.comp (l.iso * m.iso) (s.split l.src m.src)), ⟨by simp [(s.split_on l.src m.src).src], by simp [l.src_iso, l.tgt_iso, m.src_iso, m.tgt_iso]⟩, Arr.Iso.comp (_iso_mul l.isIso m.isIso) (s.split_iso l.src m.src l.dom m.dom) (by simp [(s.split_on l.src m.src).tgt, l.src_iso, m.src_iso])⟩

@[simp] theorem src_one : s.one.src = 1 := rfl
@[simp] theorem tgt_one : s.one.tgt = 1 := rfl
@[simp] theorem src_mul (l m : F.Link) : (s.mul l m).src = l.src * m.src := rfl
@[simp] theorem tgt_mul (l m : F.Link) : (s.mul l m).tgt = l.tgt * m.tgt := rfl
theorem iso_one : s.one.iso = s.unit := rfl
theorem iso_mul (l m : F.Link) :
    (s.mul l m).iso = (Arr.comp (l.iso * m.iso) (s.split l.src m.src)) := rfl

theorem one_mul (l : F.Link) : s.mul s.one l = l := by
  apply Link.ext (by simp)
  focus (rewrite [iso_mul, iso_one, src_one, mul_eq_comp', tgt_unit, Link.src_iso,
    comp_assoc, split_one_mul, id_one, Monoid.one_mul, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mul_one (l : F.Link) : s.mul l s.one = l := by
  apply Link.ext (by simp)
  focus (rewrite [iso_mul, iso_one, src_one, mul_eq_comp, tgt_unit, Link.src_iso,
    comp_assoc, split_mul_one, id_one, Monoid.mul_one, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mul_assoc (l m n : F.Link) : s.mul (s.mul l m) n = s.mul l (s.mul m n) := by
  apply Link.ext (Semigroup.mul_assoc l.src m.src n.src)
  rw [iso_mul, iso_mul, s.iso_mul l, iso_mul, src_mul, src_mul]
  calc
    _ = Arr.comp (l.iso * m.iso * n.iso)
        (Arr.comp (s.split l.src m.src * (F.ob n.src).id) (s.split (l.src * m.src) n.src)) := by
          focus (rewrite [← comp_assoc, ← comp_mul_comp, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    _ = _ := by
          focus (rewrite [split_assoc, Semigroup.mul_assoc, ← comp_assoc, ← comp_mul_comp, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_mul_iff (l m n p : F.Link) {f g h : C.Arr}
    (tf : (Arr.On (f) (l.src) (n.src))) (tg : (Arr.On (g) (m.src) (p.src)))
    (th : (Arr.On (h) (l.src * m.src) (n.src * p.src))) :
    (s.mul l m).arr (s.mul n p) h = l.arr n f * m.arr p g ↔
      (Arr.comp (F.arr f * F.arr g) (s.split l.src m.src)) = (Arr.comp (s.split n.src p.src) (F.arr h)) := by
  focus (rewrite [← (s.mul l m).isIso.epi.cancel_iff, Link.arr_iso,
    iso_mul, iso_mul, ← comp_assoc (l.arr n f * _), ← comp_mul_comp,
    Link.arr_iso, Link.arr_iso, comp_mul_comp, comp_assoc, comp_assoc,
    Mono.cancel_iff, eq_comm]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact (_iso_mul n.isIso p.isIso).mono | exact (_iso_mul m.isIso l.isIso).mono | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_swap_iff (l m : F.Link) {h : C.Arr} (t : (Arr.On (h) (l.src * m.src) (m.src * l.src))) :
    (s.mul l m).arr (s.mul m l) h = l.tgt.swap m.tgt ↔
      (Arr.comp ((F.ob l.src).swap (F.ob m.src)) (s.split l.src m.src)) = (Arr.comp (s.split m.src l.src) (F.arr h)) := by
  focus (rewrite [← (s.mul l m).isIso.epi.cancel_iff, Link.arr_iso,
    iso_mul, iso_mul, ← comp_assoc (l.tgt.swap _), swap_nat_on l.iso_on m.iso_on,
    comp_assoc, comp_assoc, Mono.cancel_iff, eq_comm]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact (_iso_mul m.isIso l.isIso).mono | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Splits

variable [C.Tensor] [D.Tensor] (F : C.Map D)
variable {X Y Z W : C.Ob} {f g : C.Arr}

section
variable [F.Sym]

theorem dom_one : F.Dom 1 := F.splits.dom_one
theorem dom_mul (d : F.Dom X) (e : F.Dom Y) : F.Dom (X * Y) := F.splits.dom_mul d e

theorem unit_on : (Arr.On (F.unit) (F.ob 1) (1)) := F.splits.unit_on
@[simp] theorem src_unit : F.unit.src = F.ob 1 := F.unit_on.src
@[simp] theorem tgt_unit : F.unit.tgt = 1 := F.unit_on.tgt
theorem iso_unit : F.unit.Iso := F.splits.unit_iso

theorem split_on (X Y) : (Arr.On (F.split X Y) (F.ob (X * Y)) (F.ob X * F.ob Y)) :=
  F.splits.split_on X Y
@[simp] theorem src_split (X Y) : (F.split X Y).src = F.ob (X * Y) :=
  (F.split_on X Y).src
@[simp] theorem tgt_split (X Y) : (F.split X Y).tgt = F.ob X * F.ob Y :=
  (F.split_on X Y).tgt
theorem iso_split (d : F.Dom X) (e : F.Dom Y) : (F.split X Y).Iso :=
  F.splits.split_iso X Y d e

theorem split_one_mul (d : F.Dom X) :
    (Arr.comp (F.unit * (F.ob X).id) (F.split 1 X)) = (F.ob X).id := F.splits.split_one_mul X d
theorem split_mul_one (d : F.Dom X) :
    (Arr.comp ((F.ob X).id * F.unit) (F.split X 1)) = (F.ob X).id := F.splits.split_mul_one X d

theorem split_assoc (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) :
    (Arr.comp (F.split X Y * (F.ob Z).id) (F.split (X * Y) Z)) =
      (Arr.comp ((F.ob X).id * F.split Y Z) (F.split X (Y * Z))) :=
  F.splits.split_assoc X Y Z d e k

theorem split_nat (d : F.Dom f.src) (e : F.Dom f.tgt)
    (k : F.Dom g.src) (v : F.Dom g.tgt) :
    (Arr.comp (F.arr f * F.arr g) (F.split f.src g.src)) = (Arr.comp (F.split f.tgt g.tgt) (F.arr (f * g))) :=
  Sym.natural f g d e k v

theorem split_nat_on (hf : (Arr.On (f) (X) (Y))) (hg : (Arr.On (g) (Z) (W)))
    (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) (v : F.Dom W) :
    (Arr.comp (F.arr f * F.arr g) (F.split X Z)) = (Arr.comp (F.split Y W) (F.arr (f * g))) := by
  rcases hf with ⟨rfl, rfl⟩
  rcases hg with ⟨rfl, rfl⟩
  exact F.split_nat d e k v

theorem split_nat_src (hf : f.src = X) (hg : g.src = Y)
    (d : F.Dom X) (e : F.Dom f.tgt) (k : F.Dom Y) (v : F.Dom g.tgt) :
    (Arr.comp (F.arr f * F.arr g) (F.split X Y)) = (Arr.comp (F.split f.tgt g.tgt) (F.arr (f * g))) := by
  subst X Y; exact F.split_nat d e k v

theorem split_nat_tgt (hf : f.tgt = X) (hg : g.tgt = Y)
    (d : F.Dom f.src) (e : F.Dom X) (k : F.Dom g.src) (v : F.Dom Y) :
    (Arr.comp (F.arr f * F.arr g) (F.split f.src g.src)) = (Arr.comp (F.split X Y) (F.arr (f * g))) := by
  subst X Y; exact F.split_nat d e k v

theorem split_swap (d : F.Dom X) (e : F.Dom Y) :
    (Arr.comp ((F.ob X).swap (F.ob Y)) (F.split X Y)) = (Arr.comp (F.split Y X) (F.arr (X.swap Y))) :=
  Sym.swap X Y d e

namespace Link

instance : Monoid F.Link where
  one := F.splits.one
  mul := F.splits.mul
  one_mul := F.splits.one_mul
  mul_one := F.splits.mul_one
  mul_assoc := F.splits.mul_assoc

@[simp] theorem src_one : (1 : F.Link).src = 1 := rfl
@[simp] theorem tgt_one : (1 : F.Link).tgt = 1 := rfl
theorem iso_one : (1 : F.Link).iso = F.unit := rfl

theorem arr_one : (1 : F.Link).arr 1 1 = 1 := by focus (rewrite [← id_one, arr_id_of, tgt_one, id_one]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

variable {F}

@[simp] theorem src_mul (l m : F.Link) : (l * m).src = l.src * m.src := rfl
@[simp] theorem tgt_mul (l m : F.Link) : (l * m).tgt = l.tgt * m.tgt := rfl
theorem iso_mul (l m : F.Link) :
    (l * m).iso = (Arr.comp (l.iso * m.iso) (F.split l.src m.src)) := rfl

theorem arr_mul (l m n p : F.Link) (hf : (Arr.On (f) (l.src) (n.src))) (hg : (Arr.On (g) (m.src) (p.src))) :
    (l * m).arr (n * p) (f * g) = l.arr n f * m.arr p g :=
  (F.splits.arr_mul_iff l m n p hf hg (hf.mul hg)).mpr
    (F.split_nat_on hf hg l.dom n.dom m.dom p.dom)

theorem arr_swap (l m : F.Link) :
    (l * m).arr (m * l) (l.src.swap m.src) = l.tgt.swap m.tgt :=
  (F.splits.arr_swap_iff l m (swap_on ..)).mpr (F.split_swap l.dom m.dom)

theorem arr_swap_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    (l * m).arr (m * l) (X.swap Y) = l.tgt.swap m.tgt := by subst X Y; exact arr_swap l m

theorem cmp_mul (l m n p : F.Link) (h : l.src = n.src) (k : m.src = p.src) :
    (l * m).cmp (n * p) = l.cmp n * m.cmp p := by
  focus (rewrite [← arr_id_cmp _ _ rfl, src_mul, id_mul, arr_mul, arr_id_cmp, arr_id_cmp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem commute_of_apart (l m : F.Link)
    (s : l.src.Apart m.src) (t : l.tgt.Apart m.tgt) : Commute l m := by
  apply eq_of_cmp s.eq
  focus (rewrite [← arr_id_cmp _ _ rfl, src_mul, ← s.swap, arr_swap, t.swap, tgt_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Link

theorem iso_mul_link (d : F.Dom X) (e : F.Dom Y) :
    (F.link X * F.link Y).iso = F.split X Y := by
  focus (rewrite [Link.iso_mul, iso_link, iso_link, src_link, src_link, ← id_mul, id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

section
variable [F.StrictMul]

theorem unit_eq_one : F.unit = 1 := StrictMul.unit_one

theorem split_id (d : F.Dom X) (e : F.Dom Y) :
    F.split X Y = (F.ob X * F.ob Y).id := StrictMul.split_id X Y d e

theorem ob_one : F.ob 1 = 1 := by simpa using congrArg Arr.src F.unit_eq_one
theorem ob_mul (d : F.Dom X) (e : F.Dom Y) :
    F.ob (X * Y) = F.ob X * F.ob Y := by simpa using congrArg Arr.src (F.split_id d e)

theorem arr_one : F.arr 1 = 1 := by
  rw [← id_one, F.arr_id F.dom_one, ob_one, id_one]
theorem arr_mul (d : F.Dom f.src) (e : F.Dom f.tgt)
    (k : F.Dom g.src) (v : F.Dom g.tgt) :
    F.arr (f * g) = F.arr f * F.arr g := by
  have h := F.split_nat d e k v
  rw [F.split_id d k, F.split_id e v, comp_id (by simp [F.ob_mul d k]), id_comp (by simp [F.ob_mul e v])] at h
  exact h.symm

theorem arr_swap (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.swap Y) = (F.ob X).swap (F.ob Y) := by
  have h := F.split_swap d e
  rw [F.split_id d e, F.split_id e d, comp_id (by simp [F.ob_mul d e]), id_comp (by simp [F.ob_mul e d])] at h
  exact h.symm

theorem apart_ob (d : F.Dom X) (e : F.Dom Y) (h : X.Apart Y) :
    (F.ob X).Apart (F.ob Y) := by
  rw [Apart, ← F.arr_swap d e, h.swap, F.arr_id (F.dom_mul d e), F.ob_mul d e]

theorem link_one : F.link 1 = 1 := by
  apply Link.ext (by simp [F.src_link F.dom_one])
  rw [F.iso_link F.dom_one, F.ob_one, id_one, Link.iso_one, F.unit_eq_one]

theorem link_mul (d : F.Dom X) (e : F.Dom Y) :
    F.link (X * Y) = F.link X * F.link Y := by
  apply Link.ext (by simp [F.src_link (F.dom_mul d e), F.src_link d, F.src_link e])
  rw [F.iso_link (F.dom_mul d e), F.ob_mul d e, F.iso_mul_link d e, F.split_id d e]

end
end

omit [D.Tensor] in
theorem dom_tag [C.Tag] (d : F.Dom X) (r : ℝ) : F.Dom (X.tag r) := by
  simpa using F.dom_iso (iso_enter X r) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

variable [C.Tag] [D.Tag]

namespace Link
variable {F}

def tag (l : F.Link) (r : ℝ) : F.Link := l.step (l.src.enter r) (l.tgt.enter r)

@[simp] theorem src_tag (l : F.Link) (r : ℝ) : (l.tag r).src = l.src.tag r := by
  rw [tag, l.src_step (by simp) (by simp) (by simp) (by simp), Ob.tgt_enter]
@[simp] theorem tgt_tag (l : F.Link) (r : ℝ) : (l.tag r).tgt = l.tgt.tag r := by
  rw [tag, l.tgt_step (by simp) (by simp) (by simp) (by simp), Ob.tgt_enter]

theorem arr_enter (l : F.Link) (r : ℝ) :
    l.arr (l.tag r) (l.src.enter r) = l.tgt.enter r := by focus (rewrite [tag, arr_step]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
theorem arr_enter_of (l : F.Link) (h : X = l.src) (r : ℝ) :
    l.arr (l.tag r) (X.enter r) = l.tgt.enter r := by subst X; exact arr_enter ..

theorem eq_tag {l m : F.Link} {r : ℝ} (h : m.src = l.src.tag r)
    (e : l.arr m (l.src.enter r) = l.tgt.enter r) : m = l.tag r :=
  ext_epi (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (e.trans (arr_enter l r).symm) (by rw [arr_enter]; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem tag_commute [F.Sym] (l m : F.Link) {r s : ℝ} (h : r ≠ s) :
    Commute (l.tag r) (m.tag s) := by
  apply commute_of_apart
  · simpa using tag_apart l.src m.src h
  · simpa using tag_apart l.tgt m.tgt h

end Link

variable [F.StrictTag]

theorem arr_enter (d : F.Dom X) (r : ℝ) :
    F.arr (X.enter r) = (F.ob X).enter r := StrictTag.enter X r d
theorem ob_tag (d : F.Dom X) (r : ℝ) :
    F.ob (X.tag r) = (F.ob X).tag r := by simpa using congrArg Arr.tgt (F.arr_enter d r)
theorem link_tag (d : F.Dom X) (r : ℝ) :
    F.link (X.tag r) = (F.link X).tag r := by
  apply Link.eq_tag (by simp [F.src_link (F.dom_tag d r), F.src_link d])
  focus (rewrite [F.src_link d, F.link_arr, F.arr_enter, F.tgt_link]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact F.dom_tag d r | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Conjectures.Bsd.SeedC03.Sheet.Map

end
