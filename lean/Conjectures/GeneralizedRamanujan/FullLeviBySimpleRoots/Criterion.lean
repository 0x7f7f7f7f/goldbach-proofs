import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Detection
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Exchange
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Limits
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.RankOne

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]


variable {n r : ℕ} {G B H : Subgroup (MatGroup n K)} [IsAlgClosed K]

theorem normalizer_of_solvable (T : TorusChart r G) (ht : T.t.range ≤ B)
    (hb : B ≤ G) (hi : ZIrreducible B) (hsol : Group.IsSolvable B)
    {x : MatGroup n K} (hx : x ∈ B) (hn : x ∈ normGrp T) : x ∈ T.t.range := by
  let _ : Module.Finite K (FP K n) := fp_finite K n
  obtain ⟨ρ,C,hr,hC,hne,hs,hf⟩ := flag_model G
  obtain ⟨v,hv,hv0,hfix⟩ := solvable_fixed ρ C hr hC hne hs hb hi hsol
  obtain ⟨F,hm,hd,hstab⟩ := hf _ hv hv0
  refine normalizer_in_flag T ht F hm hd ?_ hx hn
  intro y hy
  let g : G := ⟨y,hb hy⟩
  exact hstab g ((mem_lineStab ρ v g).mp (hfix hy))

omit [Module.Finite K V] in
theorem LineFlags.normalizer {ρ : G →* End K V} {C : Set V} (hf : LineFlags ρ C)
    (T : TorusChart r G) {w : V} (hw : w ∈ C) (hw0 : w ≠ 0) (ht : T.t.range ≤ LineStab ρ w)
    {x : MatGroup n K} (hx : x ∈ LineStab ρ w) (hn : x ∈ normGrp T) :
    x ∈ T.t.range := by
  obtain ⟨F,hm,hd,hs⟩ := hf _ hw hw0
  exact normalizer_in_flag T ht F hm hd hs hx hn

omit [Module.Finite K V] in
theorem LineFlags.free {ρ : G →* End K V} {C : Set V} (hf : LineFlags ρ C)
    (T : TorusChart r G) {w : V} (hw : w ∈ C) (hw0 : w ≠ 0) (ht : T.t.range ≤ LineStab ρ w)
    (x y : G) (hx : x.val ∈ normGrp T) (hy : y.val ∈ normGrp T)
    (h : ∃ c : K, ρ x w = c • ρ y w) : y.val⁻¹*x.val ∈ T.t.range := by
  apply hf.normalizer T hw hw0 ht _ ((normGrp T).mul_mem ((normGrp T).inv_mem hy) hx)
  obtain ⟨c,hc⟩ := h
  apply (mem_lineStab ρ w (y⁻¹*x)).mpr
  exact ⟨c,by rw [map_mul,mul_apply_eq_comp,hc,map_smul,← mul_apply_eq_comp,← map_mul,
      inv_mul_cancel,map_one,one_apply_eq_self]⟩

end
end FL
end

section
namespace FL
noncomputable section
open ST PI PI.SS Module
open ResearchSupport.Defs.Ramanujan.C3
variable {K : Type} [Field K] {n r : ℕ} {G B : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {α β a δ : Weight r} {w : G}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : G →* End K V}
    {v : V} {C : Set V}

theorem rayAlg_zsmul (δ : Weight r) (m : ℤ) : rayAlg (K := K) (m • δ) ≤ rayAlg δ := by
  apply Algebra.adjoin_le
  rintro _ ⟨j,rfl⟩
  have he : (rayChar (m • δ) j : SplitPoints r K →* K) = rayChar δ (m*j) := by
    apply MonoidHom.ext
    intro t
    change ((wtEval (m • δ) t)^j : Kˣ).val = ((wtEval δ t)^(m*j) : Kˣ).val
    rw [wt_smul,zpow_mul]
  change ((rayChar (m • δ) j : SplitPoints r K →* K) : _ → K) ∈ rayAlg δ
  rw [he]
  exact power_mem δ (m*j)

theorem rayNorm_zsmul (T : TorusChart r G) (δ : Weight r) (m : ℤ) :
    rayNorm T (m • δ) ≤ rayNorm T δ := by
  intro y hy
  exact ⟨hy.1,fun i j => rayAlg_zsmul δ m (hy.2.1 i j),fun i j => rayAlg_zsmul δ m (hy.2.2 i j)⟩

theorem Prim.rayNorm_le (hδ : Prim δ) (T : TorusChart r G) (ha : a ∈ posRay δ) :
    rayNorm T a ≤ rayNorm T δ := by
  rw [hδ.2] at ha
  obtain ⟨m,_,rfl⟩ := ha
  simpa only [natCast_zsmul] using rayNorm_zsmul T δ m

theorem height_sign (ha : a ∈ posRay δ) (L : Weight r →+ ℤ) :
    (0 < L δ → 0 < L a) ∧ (L δ < 0 → L a < 0) := by
  obtain ⟨i,j,hi,hj,he⟩ := ha
  have h := congrArg L he
  rw [map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at h
  constructor
  · intro hδ
    have hp := mul_pos (show (0:ℤ) < i by exact_mod_cast hi) hδ
    rw [h] at hp
    exact pos_of_mul_pos_right hp (by positivity)
  · intro hδ
    have hp := mul_neg_of_pos_of_neg (show (0:ℤ) < i by exact_mod_cast hi) hδ
    rw [h] at hp
    exact neg_of_mul_neg_right hp (by positivity)

variable [IsAlgClosed K]

theorem FlagOrbit.sign_ends (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hc : HomCone ρ C) (D : VSplit T ρ)
    (hv : VWeight T ρ α v) (L : Weight r →+ ℤ)
    (hL : ∀ b ∈ FixWeights T ρ C, b ≠ α → L b < L α)
    (hδ : δ ≠ 0) (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range) :
    (∃ b, Ends T ρ C δ b α ∧ 0 < L δ) ∨ (∃ b, Ends T ρ C δ α b ∧ L δ < 0) := by
  obtain ⟨e,he⟩ := weight_equiv T w hw.1.2
  have hx := hv.move w hw.1.2 he
  have hx0 := action_ne ρ h.nonzero w
  have hy : ρ w v ∈ C := h.stable w v h.base
  have ha : α ∈ FixWeights T ρ C := ⟨v,h.base,h.nonzero,hv⟩
  have hb : e α ∈ FixWeights T ρ C := ⟨_,hy,hx0,hx⟩
  have hne : e α ≠ α := by
    intro eq
    rw [eq] at hx
    have hp := (hc.vertex D α ha).2 v h.base h.nonzero hv _ hy hx
    exact hn (hf.normalizer T h.base h.nonzero h.fixed ((mem_lineStab ρ v w).mpr hp) hw.1)
  obtain ⟨hm,hp⟩ := D.project_self hx hx0
  obtain ⟨k,hk⟩ := D.align_rail hc w hw.2 hv _ hm (hp.trans_ne hx0)
  have hlt := hL _ hb hne
  rw [hk,map_add,map_zsmul] at hlt
  change L α + k * L δ < L α at hlt
  have hneg : k * L δ < 0 := by omega
  rcases mul_neg_iff.mp hneg with ⟨hk₀,hδ₀⟩|⟨hk₀,hδ₀⟩
  · right
    exact ⟨e α,⟨hδ,ha,hb,k,hk₀,hk⟩,hδ₀⟩
  · left
    exact ⟨e α,⟨hδ,hb,ha,-k,neg_pos.mpr hk₀,by rw [hk,neg_smul,add_neg_cancel_right]⟩,hδ₀⟩

end
end FL
end

section
namespace FL
noncomputable section
open ST PI PI.SS Module
open ResearchSupport.Defs.Ramanujan.C3
variable {K : Type} [Field K] {n r : ℕ} {G B : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {α β a δ : Weight r} {w : G}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : G →* End K V}
    {v : V} {C : Set V}

variable [IsAlgClosed K]

theorem FlagOrbit.upper_borel (h : FlagOrbit ρ C v T B) (hc : HomCone ρ C)
    (D : VSplit T ρ) (hv : VWeight T ρ α v) (hδ : Prim δ)
    (p : Ends T ρ C δ β α) : posStream T G δ ≤ B := by
  rw [← h.borel]
  apply component_le (posStream_irred (stable_of_torus T T.inside) hδ.1)
  intro x hx
  let u : G := ⟨x,posStream_le _ _ _ hx⟩
  exact (mem_lineStab ρ v u).mpr ⟨1,
    (p.fix_upper (u := u) hc D hx (hδ.aligned _ _ hx) h.base hv).trans (one_smul K _).symm⟩

theorem FlagOrbit.upper_pos (h : FlagOrbit ρ C v T B) (hc : HomCone ρ C)
    (D : VSplit T ρ) (hv : VWeight T ρ α v) (hδ : Prim δ)
    (p : Ends T ρ C δ β α) (ha : a ∈ posRay δ) (hpos : Positive T G a) :
    Positive T B a := by
  obtain ⟨u,hu⟩ := hpos
  have hle : posStream T G a ≤ B := by
    rw [posStream_eq T G ha]
    exact h.upper_borel hc D hv hδ p
  exact ⟨u,hu.1,hu.2.1,hu.2.2.1,fun z => hle (root_in_posStream hc.hc hu z),hu.2.2.2.2⟩

variable [Module.Finite K V]

theorem FlagOrbit.lower_neg (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G) (D : VSplit T ρ)
    (hv : VWeight T ρ α v) (hδ : Prim δ)
    (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (p : Ends T ρ C δ α β) (ha : a ∈ posRay δ) :
    ¬ Positive T B a := by
  rintro ⟨u,hu⟩
  have hm := hu.2.2.2.1 1
  let g : G := ⟨_,hB.1 hm⟩
  have hsg : g.val ∈ posStream T G δ := by
    rw [← posStream_eq T G ha]
    exact posStream_sub hB.1 T a (root_in_posStream hB.2.1 hu 1)
  have hg1 : g.val ≠ 1 := fun he => one_ne_zero (root_inj hu (he.trans hu.2.1.symm))
  apply p.moves_lower hδ D h hf hG hB hw hn hsg hg1 h.base h.nonzero hv
  have hh : B ≤ LineStab ρ v := by rw [← h.borel]; exact part_subset _
  exact hh hm

theorem FlagOrbit.weight_sign (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G) (D : VSplit T ρ)
    (hv : VWeight T ρ α v) (L : Weight r →+ ℤ)
    (hL : ∀ b ∈ FixWeights T ρ C, b ≠ α → L b < L α)
    (hpos : Positive T G a) (hw : w.val ∈ rayNorm T a) (hn : w.val ∉ T.t.range) :
    (0 < L a ∧ Positive T B a) ∨ (L a < 0 ∧ ¬ Positive T B a) := by
  have hc := h.toHomCone hG.1 hG.2.1
  obtain ⟨δ,he,hδ⟩ := primitive_exists hpos.choose_spec.1
  have ha := posRay_symm he
  have hw' : w.val ∈ rayNorm T δ := hδ.rayNorm_le T ha hw
  rcases h.sign_ends hf hc D hv L hL hδ.1 hw' hn with ⟨b,p,ht⟩|⟨b,p,ht⟩
  · exact Or.inl ⟨(height_sign ha L).1 ht,h.upper_pos hc D hv hδ p ha hpos⟩
  · exact Or.inr ⟨(height_sign ha L).2 ht,h.lower_neg hf hG hB D hv hδ hw' hn p ha⟩

end
end FL
end

section
namespace FL
noncomputable section
open ST PI PI.SS Module
open ResearchSupport.Defs.Ramanujan.C3
variable {K : Type} [Field K] {n r : ℕ} {G B : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {α β a δ : Weight r} {w : G}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : G →* End K V}
    {v : V} {C : Set V}

variable [IsAlgClosed K]

theorem sign_criterion (hG : GeomReductive G) (hB : IsBorelOf B G)
    (T : TorusChart r G) (ht : T.t.range ≤ B)
    (hr : ∀ a, Positive T G a → ∃ w ∈ rayNorm T a, w ∉ T.t.range) :
    ∃ height : Weight r →+ ℤ, (∀ a, Positive T B a → 0 < height a) ∧
      ∀ a, Positive T G a → Positive T B a ∨ Positive T B (-a) := by
  let _ : Module.Finite K (FP K n) := fp_finite K n
  obtain ⟨ρ,C,v,h,hf⟩ := full_flags hG hB T ht
  obtain ⟨D⟩ := split_rep T ρ h.regular
  obtain ⟨α,_,hv⟩ := D.fixed_weight h.nonzero (fun t =>
    (mem_lineStab ρ v (torusMon T t)).mp (h.fixed ⟨_,rfl⟩))
  have hc := h.toHomCone hG.1 hG.2.1
  obtain ⟨L,hL⟩ := (hc.vertex D α ⟨v,h.base,h.nonzero,hv⟩).1
  have cor (a : Weight r) (ha : Positive T G a) : ∃ b, CorootIn T G a b := by
    obtain ⟨x,hx,hn⟩ := hr a ha
    exact coroot_normalized T G le_rfl a ha.choose_spec.1 x hx.1.1 hn hx.2
      (fun t => (hx.1.2 _).mp ⟨t,rfl⟩)
  have sign (a : Weight r) (ha : Positive T G a) :
      (0 < L a ∧ Positive T B a) ∨ (L a < 0 ∧ ¬ Positive T B a) := by
    obtain ⟨x,hx,hn⟩ := hr a ha
    exact h.weight_sign (w := ⟨x,hx.1.1⟩) hf hG hB D hv L hL ha hx hn
  refine ⟨L,?_,?_⟩
  · intro a ha
    rcases sign a (pos_mono T hB.1 ha) with hp | hp
    · exact hp.1
    · exact False.elim (hp.2 ha)
  intro a ha
  rcases sign a ha with hp|hp
  · exact Or.inl hp.2
  rcases sign (-a) (pos_neg T cor ha) with hn | hn
  · exact Or.inr hn.2
  have e := hn.1
  rw [map_neg] at e
  exact False.elim ((neg_pos.mpr hp.1).not_ge e.le)

end
end FL
end

section
namespace FL
noncomputable section
open ST
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}

theorem all_roots_group (T : TorusChart r G) (hi : ZIrreducible G) (hc : ZClosed G)
    (hL : H ≤ G) (hiL : ZIrreducible H) (hcL : ZClosed H) (ht : T.t.range ≤ H)
    (hall : ∀ {a : Weight r} {u : K → MatGroup n K},
      RootMap T G a u → Set.range u = (posStream T G a : Set _))
    (hroot : ∀ a, Positive T G a → Positive T H a) : G ≤ H := by
  apply group_of_posStreams T hi hc hL hiL hcL ht
  intro a ha ho
  obtain ⟨i,hp,hpos⟩ := ray_root hi hc (stable_of_le T.inside) ha ho
  obtain ⟨u,hu⟩ := hroot _ hpos
  have hg : RootMap T G (i • a) u :=
    ⟨hu.1,hu.2.1,hu.2.2.1,fun z => hL (hu.2.2.2.1 z),hu.2.2.2.2⟩
  have e := posStream_eq T G (ray_subset_posRay a (show i • a ∈ ray a from ⟨i,hp,rfl⟩))
  rw [← e]
  intro x hx
  obtain ⟨t,rfl⟩ := (hall hg).ge hx
  exact hu.2.2.2.1 t

theorem roots_reduced (T : TorusChart r G) (hi : ZIrreducible G) (hc : ZClosed G)
    (hall : ∀ {a : Weight r} {u : K → MatGroup n K},
      RootMap T G a u → Set.range u = (posStream T G a : Set _)) :
    ∀ a, Positive T G a → ∀ b, Positive T G b → ∀ i j : ℤ, 0 < i → 0 < j →
      i • a = j • b → a = b := by
  rintro a ⟨u,hu⟩ b hb i j hi' hj' e
  have hp : b ∈ posRay a := by
    refine ⟨i.toNat,j.toNat,by omega,by omega,?_⟩
    rw [← Int.toNat_of_nonneg hi'.le, ← Int.toNat_of_nonneg hj'.le] at e
    simpa only [natCast_zsmul] using e
  exact (no_ray_multiple hu hi hc (stable_of_le T.inside) (hall hu) hp
    (positive_occurs hb)).symm

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.C3
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ}
    {G B L : Subgroup (MatGroup n K)}

theorem reflection_exists (hG : GeomReductive G) (T : TorusChart r G) :
    Reflections T := by
  obtain ⟨B,hB,ht⟩ := borel_exists T hG.1 hG.2.1
  let _ : Module.Finite K (FP K n) := fp_finite K n
  obtain ⟨ρ,U,v,h,hf⟩ := full_flags hG hB T ht
  obtain ⟨D⟩ := split_rep T ρ h.regular
  apply lift_reflection h hf hG hB D
  intro y hy hy0 ht' u w δ b hu hw hb htop he
  exact D.aligned_endpoint (h.toHomCone hG.1 hG.2.1) hf hy hy0 ht' u w hu hw hb htop he

theorem full_of_simple (hG : GeomReductive G) (hB : IsBorelOf B G)
    (hL : GeomReductive L) (hLG : L ≤ G) (T : TorusChart r G)
    (ht : T.t.range ≤ B) (hl : T.t.range ≤ L)
    (hsimple : ∀ a b, SimpleWeight T B a → CorootOf T a b → Positive T L a) :
    G ≤ L := by
  have hr := reflection_exists hG T
  have hall : ∀ {a : Weight r} {u : K → MatGroup n K},
      RootMap T G a u → Set.range u = (posStream T G a : Set _) :=
    fun {_} {_} hu => hr.full_ray hG hB ht hu
  have red := roots_reduced T hG.2.1 hG.1 hall
  have hrL := reflection_exists hL (restrictTorus T hl hLG)
  obtain ⟨height,hp,hcover⟩ := sign_criterion hG hB T ht hr
  have hf : Set.Finite {a | Positive T B a} :=
    (finite_occurs T B).subset (fun _ hx => positive_occurs hx)
  have ha (a : Weight r) (h : Positive T L a) : ∃ b, CorootIn T L a b :=
    hrL.coroot a h
  have reduced : ∀ a, Positive T B a → ∀ b, Positive T B b → ∀ i j : ℤ,
      0 < i → 0 < j → i • a = j • b → a = b :=
    fun _ a _ b => red _ (pos_mono T hB.1 a) _ (pos_mono T hB.1 b)
  have hroot := roots_in_levi T B L hLG hB.1 height hf hp reduced hcover hr.coroot ha hsimple
  exact all_roots_group T hG.2.1 hG.1 hLG hL.2.1 hL.1 hl hall hroot

end
end FL
end
