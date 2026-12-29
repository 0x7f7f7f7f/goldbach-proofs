import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Projection

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
open Function Filter Set
open scoped Classical
noncomputable section

lemma separate_vector {E : Type} [AddCommGroup E] [Module ℚ E] (U : Submodule ℚ E)
    {a : E} (ha : a ∉ U) :
    ∃ w : E →+ ℝ, (∀ x ∈ U, w x = 0) ∧ w a = 1 := by
  have hn : U.mkQ a ≠ 0 := by
    rw [U.mkQ_apply]
    exact mt (Submodule.Quotient.mk_eq_zero U).mp ha
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  let w := (Rat.castHom ℝ).toAddMonoidHom.comp (f.comp U.mkQ).toAddMonoidHom
  refine ⟨w, fun x hx => ?_, ?_⟩
  · change (f (U.mkQ x) : ℝ) = 0
    rw [U.mkQ_apply,(Submodule.Quotient.mk_eq_zero U).mpr hx,map_zero,Rat.cast_zero]
  change (f (U.mkQ a) : ℝ) = 1
  rw [hf,Rat.cast_one]

structure Width where
  a : ℝ
  pos : 0 < a
  lt : a < 1
  w : ℝ →+ ℝ
  unit : w 1 = 0
  split : w a = 1

theorem width_exists : Nonempty Width := by
  let a : ℝ := Real.sqrt 2 / 2
  have hx := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp : 0 < a := by unfold a; positivity
  have hl : a < 1 := by unfold a; nlinarith
  let U := Submodule.span ℚ {(1 : ℝ)}
  have hn : a ∉ U := by
    intro h
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp h
    rw [Rat.smul_one_eq_cast] at hq
    apply irrational_sqrt_two
    refine ⟨q*2, ?_⟩
    push_cast
    rw [hq]
    unfold a
    ring
  obtain ⟨w,hw,he⟩ := separate_vector U hn
  exact ⟨⟨a,hp,hl,w,hw 1 (Submodule.subset_span (Set.mem_singleton 1)),he⟩⟩

lemma map_integer_mul (w : ℝ →+ ℝ) (m : ℤ) (t : ℝ) :
    w (m * t) = m * w t := by
  simpa only [zsmul_eq_mul] using map_zsmul w m t

lemma map_natural_mul (w : ℝ →+ ℝ) (m : ℕ) (t : ℝ) :
    w (m * t) = m * w t := by
  simpa only [nsmul_eq_mul] using map_nsmul w m t

lemma Width.on_int (W : Width) (m : ℤ) : W.w m = 0 := by
  simpa [W.unit] using map_integer_mul W.w m 1

lemma Width.on_nat (W : Width) (m : ℕ) : W.w m = 0 := by
  simpa [W.unit] using map_natural_mul W.w m 1

lemma Width.scaled_eq (W : Width) (u v : ℤ) (m : ℕ)
    (he : u * W.a + v * (1-W.a) = m * (1-W.a)) : u = 0 := by
  have e := congrArg W.w he
  rw [map_add, map_integer_mul, map_integer_mul, map_natural_mul, map_sub,
    W.split,W.unit] at e
  have hv : (v : ℝ) = m + u := by linarith
  have hu : (u : ℝ) = 0 := by rw [hv] at he; linarith
  exact_mod_cast hu

lemma mark_nonneg (P : Prop) : 0 ≤ mark P := by
  unfold mark
  split <;> norm_num

lemma band_count_nonneg {T : Set V} (ht : localSet T) {u v : Fin 2} (hu : u ≠ v)
    (x a b h : ℝ) : 0 ≤ (bandRow ht hu x a b).count h :=
  finsum_nonneg fun _ => mul_nonneg (mark_nonneg _) (mark_nonneg _)

lemma band_count_pos {T : Set V} (ht : localSet T) {u v : Fin 2} (hu : u ≠ v)
    (x a b : ℝ) {h : ℝ} (hh : 0 < h) (p : T) (hx : x-p.val u ∈ Ico a b)
    (hp : p.val v ∈ Ico 0 h) : 0 < (bandRow ht hu x a b).count h := by
  let F := bandRow ht hu x a b
  rw [Row.count_part _ _ h hh.le le_rfl]
  apply Finset.sum_pos'
  · exact fun i _ => mul_nonneg (mark_nonneg _) (mark_nonneg _)
  have hw : F.wt p = 1 := mark_yes hx
  have hs : F.site p ∈ Ico 0 h := hp
  exact ⟨p, (F.mem_slice h p).mpr ⟨hw.trans_ne one_ne_zero, by
    rw [abs_of_nonneg hs.1];exact hs.2.le⟩,by rw [hw,mark_yes hs];norm_num⟩

end
end TilingPlane
