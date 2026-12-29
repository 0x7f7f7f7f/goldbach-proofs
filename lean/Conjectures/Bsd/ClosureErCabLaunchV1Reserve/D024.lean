import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D023
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- OAI.NumberTheory.EllipticRank.Shield.Lower
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas NSA.Pin21 NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)
variable [Pages z] (a : Stencil)
set_option synthInstance.maxSize 2048 in
lemma row_rank (i) (f) {g : (t.spot a i).End}
    (h : (t.trim (a.atTime i)).comp f = g.comp (t.trim (a.atTime i))) :
    (t.row a f i).rank = ((t.P a _ .canon i).comp g).rank := by
  rw [row, ← Hom.comp_assoc, t.trim_lane, Hom.comp_assoc, h, ← Hom.comp_assoc,
    Hom.rank, Hom.range, Hom.image_comp, Hom.image_top, (t.trim_surj _).range]
  rfl
set_option synthInstance.maxSize 2048 in
lemma scan_diag [z.G.Small a.I] (f : t.Can.End)
    (h : ∀ i, f.comp (t.P a t.s .canon i) = (t.P a t.s .canon i).comp f) :
    t.scan a f = Scale.sum (fun i => (t.row a f i).rank) := by
  rw [t.scan_rank]
  have y:=t.legal_spot a
  have r:Legal (t.row a f):=(t.legal_row a).app (legal_all f)
  have m:=((t.legal_P a).app (legal_all t.s)).app (legal_all Mode.canon)
  refine le_antisymm (rank_pi_le y r) ?_
  refine le_trans ?_ (le_rank_pi (m := t.P a t.s .canon)
    y r m (fun i j hij => ?_))
  · apply le_of_eq
    congr 1; funext i
    rw [row, Hom.comp_assoc, Hom.comp_assoc, h i,
      ← Hom.comp_assoc (t.P ..), t.P_idem a t.live z.valid_canon]
  · rw [row, Hom.comp_assoc, Hom.comp_assoc, h j,
      ← Hom.comp_assoc (t.P ..), t.P_zero a t.live z.valid_canon hij.ne]
    apply Hom.ext; intro x; simp
set_option synthInstance.maxSize 2048 in
abbrev weight (i) := z.G.res (density (t.tile a i))
set_option synthInstance.maxSize 2048 in
omit [Pages z] in
lemma density_bounds (i) : 0 ≤ density (t.tile a i) ∧ density (t.tile a i) ≤ 1 := by
  suffices h:∀ {S:NSA.Obj.{0}} [HIdx S] (c:Pas.Swatch S), Nonempty S →
      0 ≤ density c ∧ density c ≤ 1 from h _ z.nonempty
  intro S inst c
  refine (askM (Pin21.ad (Pin21.ad (Pin21.ad (Pin21.ad Pin21.start S) c) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_
  rintro ⟨⟨⟨⟨_,L⟩,c⟩,f⟩,d⟩ ne
  letI:=f
  letI:=d
  letI:Nonempty L:=ne
  change 0 ≤ (∑ i:L,if c i then (1:ℝ) else 0)/Fintype.card L ∧
    (∑ i:L,if c i then (1:ℝ) else 0)/Fintype.card L ≤ 1
  constructor
  · exact div_nonneg (Finset.sum_nonneg (by intros; split <;> norm_num)) (by positivity)
  · apply (div_le_one (by positivity)).mpr
    simpa using (Finset.sum_le_sum (g := fun _ => 1) (s := Finset.univ)
      (f := fun j => if c j then (1:ℝ) else 0) (by intros; split <;> norm_num))
set_option synthInstance.maxSize 2048 in
omit [Pages z] in
private theorem tileLower72 : Legal (t.tile a) := by
  refine legal_fun fun I _ h => ?_
  have sw : Legal a.switch := by
    refine legal_fun fun J _ g => ?_
    unfold Stencil.switch
    exact plot_read _ _ _ (plot_push _ _ (legal_auto _ J) g)
  unfold tile select
  simp only [Pin21.Image.pick,Pin21.ad,Pin21.extend,Pin21.start]
  exact plot_read _ _ _ (plot_push _ _ (legal_auto _ I) (sw.map h))
omit [Pages z] in
theorem densityPlot72 : Legal (fun i=>density (t.tile a i)):=by
  refine legal_fun fun I _ h=>?_
  have x:=(tileLower72 t a).map h
  unfold density
  simp only [Pin21.Image.pick,Pin21.ad,Pin21.extend,Pin21.start]
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _
    (plot_push _ _ (legal_auto _ I) x) (legal_auto _ I)) (legal_auto _ I))
omit [Pages z] in
lemma legal_weight : Legal (t.weight a) :=
  Scale.legal_res_of_mod (densityPlot72 t a)
    (fun i=>B35.down z.G.mod_one (t.density_bounds a i).1 (t.density_bounds a i).2)
lemma dG72 (z:Plates plain):z.d≤z.G:=by
  have dr:z.d < z.r:=lt_of_not_ge fun h=>z.gaps_d.2 (z.on_r.2.mono h)
  exact dr.le.trans (z.on_h.2.le.trans z.on_G.2.1.le)
omit [Pages z] in
lemma legal_out_mu : Legal (fun i => z.G.res (t.out a i).mu) :=by
  refine Scale.legal_res_of_mod (legal_fun fun I _ h=>?_) ?_
  · have k:=(t.legal_out a).map h
    exact Lift.plot_map₂ (· * ·) (Lift.plot_map Stamp.t k)
      (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand k))
  · intro i
    have h:z.Live (t.out a i):=t.cut_live _
    exact h.mu.2.mono (dG72 z)
variable [z.G.Small a.I]
set_option synthInstance.maxSize 2048 in
lemma vol_formula (hz : Thin z) :
    t.vol a = Scale.sum (fun i =>
      (z.B * z.unit) * z.G.res (t.out a i).mu * t.weight a i) := by
  rw [vol,t.scan_diag]
  · congr 1; funext i
    rw [t.row_rank a i 1 (g := Hom.id _) (by apply Hom.ext; intro x; simp), Hom.comp_id,
      t.proj_rank (t.cut_live _) z.valid_canon hz, (t.free_can (t.cut_le _)).dim,
      ← mul_assoc]
  · intro; apply Hom.ext; intro x; simp
set_option synthInstance.maxSize 2048 in
lemma cost_sum : t.cost a = Scale.sum (fun i =>
    ((t.P a (t.out a i) .canon i).comp (t.walk _)).rank) := by
  rw [cost, t.scan_diag a _ (fun _ => t.walk_lane le_rfl _)]
  congr 1; funext i
  exact t.row_rank a i _ (z.resY_powY t.live t.has z.valid_canon (t.cut_le _) _)
set_option synthInstance.maxSize 2048 in
lemma cost_formula (hz : Thin z) :
    t.cost a = z.unit * Scale.sum (fun i =>
      (z.B * z.G.res (t.out a i).mu - z.G.res (z.fare t.p t.steps * (t.out a i).nu))
       * t.weight a i) := by
  rw [t.cost_sum, ← Scale.sum_mul]
  · congr 1; funext i
    have h : t.out a i ≤ t.s := t.cut_le _
    rw [t.proj_rank_comp (t.live.mono h) z.valid_canon hz _
      (fun _ => (t.walk_lane h _).symm), Hom.rank,
      z.dim_powY (t.live.mono h) t.has z.valid_canon t.load_steps, mul_assoc]
  · have nu : Legal (fun i => z.G.res (z.fare t.p t.steps * (t.out a i).nu)) :=
      Scale.legal_res_of_mod (legal_fun fun I _ h=>by
        have k:=(t.legal_out a).map h
        have b:=Lift.plot_map Stamp.toBand k
        exact Lift.plot_map₂ (· * ·) (legal_auto _ I)
          (Lift.plot_map₂ (· * ·) (Lift.plot_map Stamp.t k)
            (Lift.plot_map₂ (· - ·) (Lift.plot_map (·⁻¹) (Lift.plot_map Band.a b))
              (Lift.plot_map (·⁻¹) (Lift.plot_map Band.b b))))) (fun i=>by
        have h:z.Live (t.out a i):=t.cut_live _
        have x:z.d.Mod (t.out a i).nu:=by
          have v:=(t.out a i).nu_bounds.2
          rw [div_eq_mul_inv] at v
          refine Grow.trans (Grow.of_abs_le ?_) (h.mu.2.mul h.mod.2.1)
          rwa [abs_of_pos (t.out a i).nu_pos,abs_of_pos ((t.out a i).nu_pos.trans_le v)]
        have f:z.d.Mod (z.fare t.p t.steps):=by
          rw [Params.fare_eq]
          exact t.load_steps.mul ((z.on_p t.p t.has).mono z.gaps_d.1.le)
        exact (f.mul x).mono (dG72 z))
    refine legal_fun fun I _ h=>?_
    have m:=(Scale.legal_mul.map (legal_auto z.B I)).app ((t.legal_out_mu a).map h)
    exact (Scale.legal_mul.map ((Scale.legal_sub.map m).app (nu.map h))).app ((t.legal_weight a).map h)
set_option synthInstance.maxSize 2048 in
omit [z.G.Small a.I] in
lemma row_gated (i) :
    t.row a (t.gated t.s) i =
      (t.P a (t.out a i) .canon i).comp
        ((t.lane _ .canon t.B).comp ((t.tilt (t.out a i)).comp (t.trim (a.atTime i)))) := by
  rw [row, gated, ← Hom.comp_assoc, t.trim_lane, Hom.comp_assoc,
    ← Hom.comp_assoc (t.trim _), t.trim_lane, Hom.comp_assoc, t.trim_tilt]
set_option synthInstance.maxSize 2048 in
lemma gated_zero {i j : a.I} (h : hval i ≤ hval j) (x : t.Can.El ⊤) :
    (t.row a (t.gated t.s) i).comp (t.P a t.s .canon j) x = 0 ↔
      ((t.P a (t.out a i) .canon i).comp (t.P a _ .canon j))
        (t.tilt (t.out a i) (t.trim (a.atTime i) x)) = 0 := by
  have lt : t.out a i ≤ t.s := t.cut_le _
  rw [t.row_gated, Hom.comp_assoc, Hom.comp_assoc, Hom.comp_assoc, t.trim_lane,
    ← Hom.comp_assoc (t.tilt _), t.tilt_proj lt]
  simp only [Hom.comp_apply]
  apply t.B_diag (t.live.mono lt) z.valid_canon a
  intro k hk
  rw [← Hom.comp_apply, t.P_zero a (t.live.mono lt) z.valid_canon (hk.trans_le h).ne]
  simp
set_option synthInstance.maxSize 2048 in
lemma fee_lower : t.cost a ≤ t.fee a := by
  rw [cost_sum, fee, t.scan_rank]
  have y:=t.legal_spot a
  have r:Legal (t.row a (t.gated t.s)):=(t.legal_row a).app (legal_all _)
  have m:=((t.legal_P a).app (legal_all t.s)).app (legal_all Mode.canon)
  refine le_trans ?_ (le_rank_pi (m:=t.P a t.s .canon) y r m (fun i j h=>?_) )
  swap
  · apply Hom.ext;intro x
    simp only [Hom.zero_apply, t.gated_zero a h.le,
      t.P_zero a (t.cut_live _) z.valid_canon h.ne]
  have l:Legal (fun i=>((t.P a (t.out a i) .canon i).comp (t.walk (t.out a i))).rank):=by
    refine legal_fun fun I _ h=>?_
    have x:=y.map h
    have v:=(t.legal_out a).map h
    have w:=(((t.legal_P a).map v).app (legal_auto Mode.canon I)).app h
    exact ((Hom.legal_rank.map x).app x).app
      (((((Hom.legal_comp.map x).app x).app x).app w).app (t.legal_walk.map v))
  refine Scale.sum_mono l (legal_fun fun I _ h=>?_) (fun i => (t.tilt_proj_rank (t.cut_le _) _).trans ?_)
  · have x:=legal_auto t.Can I
    have w:=y.map h
    exact ((Hom.legal_rank.map x).app w).app
      (((((Hom.legal_comp.map x).app x).app w).app (r.map h)).app (m.map h))
  rw [← t.row_rank a _ _ (t.trim_tilt _)]
  apply le_of_eq
  suffices (t.row a (t.tilt t.s) i).ker =
      ((t.row a (t.gated t.s) i).comp (t.P a t.s .canon i)).ker by
    apply add_left_cancel (a := (t.row a (t.tilt t.s) i).ker.dim)
    rw [ker_rank, this, ker_rank]
  apply Obj.Sub.ext
  intro x
  rw [Hom.mem_ker, Hom.mem_ker, t.gated_zero a le_rfl,
    t.P_idem a (t.cut_live _) z.valid_canon, row, ← Hom.comp_assoc,
    t.trim_lane, Hom.comp_assoc, t.trim_tilt]
  simp only [Hom.comp_apply]
end Deck
end OAI.NumberTheory.RankCircuits.Square.Shield
end
end
-- OAI.NumberTheory.EllipticRank.Shield.Suffix
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas NSA.Pin21
namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)
set_option synthInstance.maxSize 2048 in
lemma leak_mono {G : Scale} {κ : Sig G} {C : HX G κ} {X : C.Obj}
    {U V W : X.Sub} (h : U ≤ V ⊔ W) :
    U.leak W ≤ V.leak W := by
  apply (Obj.Sub.leak_mono_left h W).trans
  rw [Obj.Sub.sup_leak, sup_idem, Obj.Sub.leak_self, add_zero]
variable [Pages z] (a : Stencil) [z.G.Small a.I]
set_option synthInstance.maxSize 2048 in
lemma Q_glue (f : t.Sep.End) (V : t.Sep.Sub)
    (h : ∀ i, ∃ T : t.Sep.Sub, T ≤ t.endSep (a.atTime i) ∧
      T.Free z.B (t.tailMass (a.atTime i)) ∧
      (f.comp (t.P a t.s .sep i)).image T ≤ V) :
    (f.image (t.Q a)).leak t.wall ≤ V.leak t.wall := by
  apply leak_mono
  rw [Hom.image_le_iff]
  intro x hx
  rw [t.mem_Q] at hx
  apply t.map_mem_of_P a t.live z.valid_sep
  intro i
  obtain ⟨T,g,r,k⟩ := h i
  obtain ⟨y,hy,w,hw,e⟩ := Obj.Sub.mem_sup.mp
    (t.return_suffix g r (Hom.mem_preimage.mpr (hx i)))
  rw [show t.P a t.s .sep i x = t.P a t.s .sep i (y+w) by
      rw [e, ← Hom.comp_apply, t.P_idem a t.live z.valid_sep],
    ← Hom.comp_apply, Hom.apply_add]
  exact Obj.Sub.mem_sup.mpr ⟨_, Hom.image_le_iff.mp k hy,
    _, t.late_wall (Hom.apply_mem_rollIm _ hw), rfl⟩
set_option synthInstance.maxSize 2048 in
lemma encode_leak (V : t.Sep.Sub) :
    (t.encode.image V).leak t.wall = V.leak t.wall := by
  have h : t.encode.Bijective := t.E_bij t.live z.valid_sep
  simpa only [show t.encode.image t.wall = t.wall from
    t.v_wall ((z.ok_fromInt _).integralAt _) h] using h.1.leak_image V t.wall
section
variable {g : z.branch} {M : z.mat} (piv : t.Pivot g M)
include piv
set_option synthInstance.maxSize 2048 in
lemma pivot_Q :
    (t.vert M).image (t.Q a) = t.Q a := by
  refine t.vert_Q a piv.integral piv.bij (fun i => ?_)
  unfold P proj lane vv tile
  rw [← z.verY_mul t.live t.has z.valid_canon z.valid_canon z.valid_canon
      (t.flies ..) (z.fliesV piv.integral ..),
    piv.mask, z.verY_mul t.live t.has z.valid_canon z.valid_canon z.valid_canon
      (z.fliesV piv.integral ..) (t.flies ..)]
set_option synthInstance.maxSize 2048 in
omit [z.G.Small a.I] in
lemma pivot_push :
    ((t.br g).comp t.encode).comp (t.vert M) = (t.vert M).comp t.push := by
  have e : t.encode.comp (t.vert M) = (t.vert M).comp t.encode := by
    unfold encode vert
    rw [← z.verY_mul t.live t.has z.valid_sep z.valid_sep z.valid_sep
        (t.flies ..) (z.fliesV piv.integral ..),
      piv.encode, z.verY_mul t.live t.has z.valid_sep z.valid_sep z.valid_sep
        (z.fliesV piv.integral ..) (t.flies ..)]
  have f : (t.br g).comp (t.vert M) = (t.vert M).comp (t.gw t.s) := by
    have v : z.FliesB t.s t.p .sep .sep (z.vert M) := z.fliesV piv.integral ..
    rw [show t.vert M = z.brY _ _ .sep .sep (z.vert M) by rfl, br,
      ← z.brY_mul t.live t.has z.valid_sep z.valid_sep z.valid_sep piv.flies v, piv.cross]
    exact z.brY_mul t.live t.has z.valid_sep z.valid_sep z.valid_sep v (t.flies_spin ..)
  rw [Hom.comp_assoc, e, ← Hom.comp_assoc, f, Hom.comp_assoc]
set_option synthInstance.maxSize 2048 in
lemma pivot_leak :
    (((t.br g).comp t.encode).image (t.Q a)).leak t.wall =
      (t.push.image (t.Q a)).leak t.wall := by
  nth_rw 1 [← t.pivot_Q a piv]
  nth_rw 1 [← t.v_wall piv.integral piv.bij]
  rw [← Hom.image_comp, t.pivot_push piv, Hom.image_comp, piv.bij.1.leak_image]
end
set_option synthInstance.maxSize 2048 in
lemma sleeve_bound (b : Stencil) [z.G.Small b.I]
    (mono : ∀ k, a.depth k ≤ b.depth k)
    (balance : t.fee a ≤ t.cost b)
    {g : z.branch} {M : z.mat} (piv : t.Pivot g M)
    {lo hi : Line z.L} {V W} (sw : t.Sleeve lo hi V W)
    (below : ∀ i, a.depth (t.index i) ≤ hi i)
    (above : ∀ i, lo i ≤ b.depth (t.index i)) :
    ((t.br g).image (t.encode.image W)).leak t.wall ≤
      (t.encode.image V).leak t.wall + (t.vol b - t.vol a) := by
  have hiW : W ≤ t.Q a := by
    rw [Obj.Sub.le_iff]
    intro x hx
    rw [t.mem_Q]
    intro i
    apply Hom.image_le_iff.mp (t.R_endSep _)
    exact Hom.image_le_iff.mp (sw.high (a.switch i) _
      (fun j r => (t.depth a r).symm.trans_le (below j))) hx
  have plain : (t.Q b).leak t.wall ≤ V.leak t.wall := by
    simpa only [show (Hom.id _).image (t.Q b) = t.Q b by apply Obj.Sub.ext; intro x; simp [Hom.mem_image]] using
      t.Q_glue b (Hom.id _) V (fun i => by
        simpa using sw.low (b.switch i) (b.atTime i) (fun j r =>
          (above j).trans_eq (t.depth b r)))
  rw [← Hom.image_comp, t.encode_leak]
  apply (Obj.Sub.leak_mono_left (Hom.image_mono _ hiW) _).trans
  rw [t.pivot_leak a piv, t.gated_loss]
  rw [t.plain_loss] at plain
  linarith only [t.dim_gap a mono, balance, plain]
end Deck
namespace Deck
variable {z : Plates true} [Pages z] [HIdx z.L] (t : Deck z)
set_option synthInstance.maxSize 2048 in
lemma free_endSep (gau : Gauges z) (i) : (t.endSep i).Free z.B (t.tailMass i) := by
  rw [← top_inf_eq (a := t.endSep i)]
  refine Obj.Sub.Free.kernel (t.free_sep le_rfl) (z.resY _ (t.cut i) _ _) ?_
  rw [Hom.image_top, (gau.sep_surj t.live t.has (t.cut_le i)).range]
  exact t.free_sep (t.cut_le i)
set_option synthInstance.maxSize 2048 in
lemma gauge_bound (gau : Gauges z)
    (a b : Stencil) [z.G.Small a.I] [z.G.Small b.I]
    (cross : ∀ i j, a.depth i ≤ b.depth j + (i - j)) :
    t.fee b - t.cost a ≤ t.vol b - t.vol a := by
  have mono : ∀ i, a.depth i ≤ b.depth i := by
    intro i; have := cross i i
    have h:i-i=0:=by
      refine (ask (ad start i) _).use ?_
      rintro ⟨_,i⟩
      exact Nat.sub_self i
    rwa [h,add_zero] at this
  obtain ⟨u,wall,correct⟩ := gau.correct t.f t.label t.k t.live t.has t.tensor
  let f := t.decode.comp u.hom
  have inj : f.Injective :=
    (t.F_bij t.live z.valid_sep).1.comp u.bijective.1
  have wallF : f.image t.wall = t.wall := by
    rw [Hom.image_comp, wall]
    exact t.v_wall ((z.ok_fromInt _).integralAt _) (t.F_bij t.live z.valid_sep)
  suffices (t.push.image (t.Q b)).leak t.wall ≤ (t.Q a).leak t.wall by
    rw [t.gated_loss,t.plain_loss] at this
    linarith only [this,t.dim_gap a mono]
  rw [← inj.leak_image, wallF, ← Hom.image_comp]
  apply t.Q_glue b
  intro j
  refine ⟨_,le_rfl,t.free_endSep gau _,?_⟩
  rw [Hom.image_le_iff]
  intro x hx
  rw [t.mem_Q]
  intro i
  apply Hom.image_le_iff.mp (t.R_endSep _)
  let d := a.atTime i - b.atTime j
  apply z.tailY_anti t.live t.has z.valid_sep
    (show a.atTime i ≤ b.atTime j + d by
      unfold d
      refine (ask (ad (ad start (a.atTime i)) (b.atTime j)) _).use ?_
      rintro ⟨⟨_,x⟩,y⟩
      change x ≤ y + (x-y)
      exact le_trans (Nat.sub_le_iff_le_add.mp (le_refl (x-y))) (Nat.add_comm (x-y) y).le)
  rw [← Hom.comp_apply]
  change (t.endSep _).contains (((t.lane _ _ _).comp
      ((((t.lane _ _ _).comp _).comp ((t.gw _).comp (t.lane _ _ _))).comp
        (t.lane _ _ _))) x)
  simp only [Hom.comp_assoc]
  rw [← Hom.comp_assoc, ← t.lane_mul t.live z.valid_sep, ← t.lane_mul t.live z.valid_sep]
  refine Hom.image_le_iff.mp
    (correct (t.order (a.switch i) (b.switch j) d ?_) _) hx
  intro l r hl hr
  have e := cross (t.index l) (t.index r)
  rw [t.depth a hl, t.depth b hr] at e
  unfold d
  revert e
  refine (ask (ad (ad (ad (ad start (a.atTime i)) (b.atTime j)) (t.index l)) (t.index r)) _).use ?_
  rintro ⟨⟨⟨⟨_,x⟩,y⟩,u⟩,v⟩ e
  change x ≤ y + (u-v) at e
  change x-y ≤ u-v
  exact Nat.sub_le_iff_le_add.mpr ((Nat.add_comm y (u-v)) ▸ e)
end Deck
end OAI.NumberTheory.RankCircuits.Square.Shield
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- OAI.NumberTheory.RankCircuits.Glaze.Spiral
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX Glaze
namespace Scope
variable {z : Station} (p : z.Scope)
set_option synthInstance.maxSize 2048 in
abbrev double := p.w + p.w
set_option synthInstance.maxSize 2048 in
abbrev triple := p.w + p.double
variable {o : Obs z.G}
set_option synthInstance.maxSize 2048 in
lemma val_view_V (z : Sheets true) {o : Obs z.G} (u : (fixed ℝ))
    (x : z.C.Pin o z.w) (h : ((z.v u).contains x)) :
    (z.v u).val ((z.V u).view x h) = x :=
  Zone.val_view _ _ _
set_option synthInstance.maxSize 2048 in
abbrev raise (x : z.C.Pin o z.w) := z.C.act (z.rung p.radix) x
set_option synthInstance.maxSize 2048 in
lemma raise_comm (M : z.intGrid) (x : z.C.Pin o z.w) :
    p.raise (z.C.act (z.strut M) x) = z.C.act (z.strut M) (p.raise x) := by
  unfold raise; rw [← act_comp,rung_comm,act_comp]
variable {u : (fixed ℝ)}
private lemma plusWide (p:z.Scope) (h:z.Width u):z.Width (p.w+u):=
  ⟨add_nonneg p.width.1 h.1,p.width.2.add h.2⟩
set_option synthInstance.maxSize 2048 in
def wind (h : z.Width u) : (OAI.NumberTheory.RankCircuits.HX.Obj.Iso ((OAI.NumberTheory.RankCircuits.HX.Obj.prod (z.V p.w) (z.V u))) (z.V (p.w + u))) :=
  ⟨_,z.vx_radix p.width h (p.plusWide h) p.radix_pos (AlmostEq.refl _) p.radix_fine⟩
set_option synthInstance.maxSize 2048 in
lemma wind_val (h : z.Width u) (x : ((OAI.NumberTheory.RankCircuits.HX.Obj.prod (z.V p.w) (z.V u))).El o) :
    (z.v _).val (p.wind h x) =
      (z.v _).val x.fst + p.raise ((z.v _).val x.snd) := by
  have l:=p.width.pass (p.plusWide h) (AlmostLE.of_le (le_add_of_nonneg_right h.1))
  have r : z.Pass u (p.w+u) (z.natMat p.radix) :=
    ⟨h,p.plusWide h,z.ok_natMat _,by
      rw [add_comm u]
      exact AlmostLE.add (AlmostLE.trans (AlmostLE.of_le (z.ht_natMat _))
        (AlmostEq.le p.radix_fine)) (AlmostLE.refl u)⟩
  simp only [wind,Hom.copair_apply]
  erw [Zone.val_add,z.vx_val l,z.vx_val r,z.track_one,act_id,
    raise,rung_track]
set_option synthInstance.maxSize 2048 in
lemma raise_mem (h : z.Width u) {x : z.C.Pin o z.w} (hx : ((z.v u).contains x)) :
    ((z.v (p.w+u)).contains (p.raise x)) := by
  have r := (z.v _).val_mem (p.wind h (HX.Obj.El.pair 0 ((z.V _).view x hx)))
  simp [wind_val] at r
  rw [val_view_V] at r
  erw [Zone.val_zero (z.v p.w) (s:=o),zero_add] at r
  exact r
set_option synthInstance.maxSize 2048 in
lemma raise_zero (h : z.Width u) {x : z.C.Pin o z.w} (hx : ((z.v u).contains x))
    (g : ((z.v p.w).contains (p.raise x))) : x = 0 := by
  let y := ((z.V _).view (p.raise x) g).pair (- ((z.V _).view x hx))
  have e : y = 0 := by
    rw [← (p.wind h).apply_eq_zero]
    apply (Zone.val_inj (z.v (p.w+u))).mp
    rw [wind_val]
    erw [Zone.val_zero (z.v (p.w+u)) (s:=o)]
    simp [y,raise]
    rw [val_view_V,val_view_V]; simp
  have a := congrArg (fun a => (z.v u).val a.snd) e
  simp [y] at a
  rw [val_view_V] at a
  erw [Zone.val_zero (z.v u) (s:=o),neg_eq_zero] at a
  exact a
set_option synthInstance.maxSize 2048 in
lemma v_le_double : z.v p.w ≤ z.v p.double :=
  z.v_mono p.width (p.plusWide p.width) (AlmostLE.of_le (le_add_of_nonneg_right p.width.1))
set_option synthInstance.maxSize 2048 in
lemma peel {x : z.C.Pin o z.w} (hx : ((z.v p.double).contains x)) :
    ∃ y, (z.v p.w).contains y ∧ ((z.v p.w).contains (x - p.raise y)) := by
  obtain ⟨q,e⟩ := (p.wind p.width).surjective ((z.V _).view x hx)
  refine ⟨_,(z.v _).val_mem q.snd, ?_⟩
  have b := p.wind_val p.width q
  rw [e,val_view_V] at b
  rw [b, add_sub_cancel_right]
  exact Zone.val_mem ..
set_option synthInstance.maxSize 2048 in
lemma raise_restrict {x : z.C.Pin o z.w} (hx : ((z.v p.double).contains x))
    (g : ((z.v p.double).contains (p.raise x))) : ((z.v p.w).contains x) := by
  obtain ⟨y,my,e⟩ := p.peel g
  have t := p.raise_zero (p.plusWide p.width) ((z.v _).sub_mem hx (p.v_le_double my))
    (by simpa [raise] using e)
  exact (sub_eq_zero.mp t).symm ▸ my
set_option synthInstance.maxSize 2048 in
def middle : (OAI.NumberTheory.RankCircuits.HX.Hom (z.V p.triple) (z.V p.w)) :=
  (Hom.fst _ _).comp ((p.wind p.width).symm.hom.comp
    ((Hom.snd _ _).comp (p.wind (p.plusWide p.width)).symm.hom))
set_option synthInstance.maxSize 2048 in
lemma porch (x : (z.V p.double).El o) (h : ((z.v p.w).contains ((z.v _).val x))) :
    (z.v _).val ((p.wind p.width).symm x).fst = (z.v _).val x := by
  have e : (p.wind p.width).symm x = ((z.V _).view _ h).pair 0 := by
    apply (p.wind p.width).injective
    rw [HX.Obj.Iso.apply_symm_apply]
    apply (Zone.val_inj (z.v p.double)).mp
    rw [wind_val]
    simp [raise]; rw [val_view_V]
    erw [Zone.val_zero (z.v p.w) (s:=o)]
    simp
  rw [e]; simp; rw [val_view_V]
set_option synthInstance.maxSize 2048 in
lemma middle_spec (x : (z.V p.triple).El o) (h : ((z.v p.double).contains ((z.v _).val x))) :
    ((z.v p.w).contains ((z.v _).val x - p.raise ((z.v _).val (p.middle x)))) := by
  let g : z.Width p.double := p.plusWide p.width
  obtain ⟨q,rfl⟩ := (p.wind g).surjective x
  rw [wind_val] at h
  rw [wind_val,middle,Hom.comp_apply,Hom.comp_apply,Hom.comp_apply,HX.Obj.Iso.symm_apply_apply,
    Hom.fst_apply, Hom.snd_apply,porch, add_sub_cancel_right]
  · exact Zone.val_mem ..
  exact p.raise_restrict (Zone.val_mem ..)
    (by simpa using (z.v _).sub_mem h (p.v_le_double (Zone.val_mem _ q.fst)))
open Classical in
set_option synthInstance.maxSize 2048 in
def project (A : z.realGrid) : (z.V p.w).End :=
  if h : p.Focused A then
    p.middle.comp ((z.v _).map _ _ (snap_image h))
  else 0
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
open NSA.Transfer.Prog in
lemma project_legal : Legal p.project := by
  classical
  have f:Legal p.Focused:=p.focused_legal
  have s:Legal p.snap:=by
    refine legal_fun fun J _ a=>?_
    exact plot_read _ _ _ (plot_push _ _ (legal_auto _ J) a)
  unfold project
  refine legal_fun fun _ _ a=>plot_dite (f.map a) (plot_fun fun J r h _=>?_)
    (plot_fun fun J _ _ _=>legal_auto _ J)
  have w:=legal_auto z.w J
  have U:=legal_auto (z.v p.w) J
  have V:=legal_auto (z.v p.triple) J
  have b:=z.legal_strut.map (s.map (a.reindex r))
  have d:=((((Zone.legal_map.map w).app w).app U).app V).app b
  have x:=legal_auto (z.V p.w) J
  exact ((((Hom.legal_comp.map x).app (legal_auto (z.V p.triple) J)).app x).app
    (legal_auto p.middle J)).app (d.app (plot_proof fun i=>snap_image (h i)))
variable {p} {A : z.realGrid}
set_option synthInstance.maxSize 2048 in
lemma Reads.shot (r : p.Reads o) (h : p.Tender o A) (x : (z.V p.w).El o) :
    (z.v p.w).contains (z.C.act (z.strut (p.snap A)) ((z.v _).val x) -
      p.raise ((z.v _).val (p.project A x))) := by
  rw [project,dite_eq_left h.focused]
  erw [Hom.comp_apply]
  have a := p.middle_spec ((z.v _).map _ _ (snap_image h.focused) x)
  erw [Zone.val_map] at a
  exact a (snap_over r h (Zone.val_mem ..))
set_option synthInstance.maxSize 2048 in
lemma Reads.project_eq (r : p.Reads o) (h : p.Tender o A) {x y : (z.V p.w).El o}
    (g : (z.v p.w).contains (z.C.act (z.strut (p.snap A)) ((z.v _).val x) -
      p.raise ((z.v _).val y))) : p.project A x = y := by
  rw [← sub_eq_zero]
  apply (Zone.val_inj (z.v p.w)).mp
  erw [Zone.val_zero (z.v p.w) (s:=o)]
  refine p.raise_zero p.width (Zone.val_mem ..) ?_
  erw [Zone.val_sub (z.v p.w)]
  simpa [raise] using (z.v _).sub_mem g (r.shot h x)
end Scope
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
-- OAI.NumberTheory.EllipticRank.Oscillator.Dial
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station.Scope
open NSA Growth HX Glaze
open scoped Classical
variable {z : Station}
variable (p : z.Scope) {o : Obs z.G}
set_option synthInstance.maxSize 2048 in
abbrev tape := z.V p.w
set_option synthInstance.maxSize 2048 in
abbrev tape3 := (OAI.NumberTheory.RankCircuits.HX.Obj.prod p.tape ((OAI.NumberTheory.RankCircuits.HX.Obj.prod p.tape p.tape)))
set_option synthInstance.maxSize 2048 in
def Affordable (M : z.intGrid) :=
  z.Scoped (2*p.pay) (z.gloss M)
set_option synthInstance.maxSize 2048 in
theorem Affordable.image {M} (h : p.Affordable M) :
    (z.v p.w).image (z.strut M) ≤ z.v p.triple := by
  have g:z.Width p.double:=⟨add_nonneg p.width.1 p.width.1,p.width.2.add p.width.2⟩
  refine image_strut h p.width ⟨add_nonneg p.width.1 g.1,p.width.2.add g.2⟩ ?_
  rw [pay,mul_div_assoc,mul_div_cancel_left₀ _ z.on_n.1.ne',two_mul]
  exact AlmostLE.of_le le_rfl
set_option synthInstance.maxSize 2048 in
def roll (M) (h : p.Affordable M) : (OAI.NumberTheory.RankCircuits.HX.Hom p.tape (z.V p.triple)) :=
  (z.v _).map _ _ (h.image p)
set_option synthInstance.maxSize 2048 in
theorem roll_val {M} (h) (x : p.tape.El o) :
    (z.v p.triple).val (p.roll M h x) =
    z.C.act (z.strut M) ((z.v p.w).val x) :=
  Zone.val_map ..
set_option synthInstance.maxSize 2048 in
private lemma wide14 : z.Width p.double:=⟨add_nonneg p.width.1 p.width.1,p.width.2.add p.width.2⟩
set_option synthInstance.maxSize 2048 in
def first : (OAI.NumberTheory.RankCircuits.HX.Hom (z.V p.triple) p.tape) :=
  (Hom.fst _ _).comp (p.wind p.wide14).symm.hom
set_option synthInstance.maxSize 2048 in
def head (M : z.intGrid) : p.tape.End :=
  if h : p.Affordable M then p.first.comp (p.roll M h) else 0
set_option synthInstance.maxSize 2048 in
def neck (M : z.intGrid) : p.tape.End :=
  if h : p.Affordable M then p.middle.comp (p.roll M h) else 0
set_option synthInstance.maxSize 2048 in
def digit : Bool → z.intGrid → p.tape.End
  | false => p.head
  | true => p.neck
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 840000 in
open NSA.Transfer.Prog in
private lemma legal14 (L:HX.Hom (z.V p.triple) p.tape) :
    Legal (fun M=>if h:p.Affordable M then L.comp (p.roll M h) else 0):=by
  have f:Legal p.Affordable:=by
    refine legal_fun fun I A h=>?_
    have d:=plot_push Unit (fun _=>Type) (legal_auto empty I) (legal_auto z.coords I)
    have a:Plot (fun i=>z.gloss (A i)):=plot_read _ _ _ (plot_push _ _ d h)
    exact plot_readProp _ _ (plot_push _ _ (plot_push _ _ d (legal_auto (2*p.pay) I)) a)
  refine legal_fun fun _ _ a=>plot_dite (f.map a) (plot_fun fun J r h _=>?_)
    (plot_fun fun J _ _ _=>legal_auto _ J)
  have w:=legal_auto z.w J
  have U:=legal_auto (z.v p.w) J
  have V:=legal_auto (z.v p.triple) J
  have b:=z.legal_strut.map (a.reindex r)
  have d:=((((Zone.legal_map.map w).app w).app U).app V).app b
  have x:=legal_auto (z.V p.w) J
  exact ((((Hom.legal_comp.map x).app (legal_auto (z.V p.triple) J)).app x).app
    (legal_auto L J)).app (d.app (plot_proof fun i=>(h i).image p))
theorem legal_head : Legal p.head := p.legal14 p.first
theorem legal_neck : Legal p.neck := p.legal14 p.middle
theorem legal_digit (b : Bool) : Legal (p.digit b) := by
  cases b
  · exact p.legal_head
  · exact p.legal_neck
set_option synthInstance.maxSize 2048 in
abbrev val (x : p.tape.El o) := (z.v p.w).val x
variable {p} {M : z.intGrid}
set_option synthInstance.maxSize 2048 in
theorem digits_of (a : p.Affordable M) {x y w : p.tape.El o} (r : p.tape.El o)
    (e : z.C.act (z.strut M) (p.val x) =
      p.val y + p.raise (p.val w + p.raise (p.val r))) :
    p.head M x = y ∧ p.neck M x = w := by
  have e' : (p.wind p.wide14).symm (p.roll M a x) =
      y.pair (p.wind p.width (w.pair r)) := by
    apply (p.wind p.wide14).injective
    rw [HX.Obj.Iso.apply_symm_apply]
    apply (Zone.val_inj (z.v p.triple)).mp
    erw [p.roll_val,wind_val]
    simp only [HX.Obj.El.fst_pair,HX.Obj.El.snd_pair,wind_val]
    exact e
  simp [head,neck,a,first,middle,e']
set_option synthInstance.maxSize 2048 in
theorem digits_val (a : p.Affordable M) (x : p.tape.El o) :
    ∃ r : p.tape.El o, z.C.act (z.strut M) (p.val x) =
      p.val (p.head M x) + p.raise (p.val (p.neck M x) + p.raise (p.val r)) := by
  let d := p.wind p.wide14
  let y := d.symm (p.roll M a x)
  let w := (p.wind p.width).symm y.snd
  refine ⟨w.snd, ?_⟩
  rw [← p.roll_val a, head, neck, dite_eq_left a, dite_eq_left a]
  simp only [first,middle,Hom.comp_apply,Hom.fst_apply,Hom.snd_apply]
  change _ = p.val y.fst + p.raise (p.val w.fst + p.raise _)
  rw [← p.wind_val p.width w, show p.wind p.width w = y.snd from
    HX.Obj.Iso.apply_symm_apply .., ← p.wind_val p.wide14 y]
  rw [show d y = _ from d.apply_symm_apply _]
open NSA.Pin21 hiding ad im ask
open NSA.Pin25
set_option synthInstance.maxSize 2048 in
theorem digit_zero (p : z.Scope) (b : Bool) : p.digit b 0 = 0 := by
  apply Hom.ext; intro x; rw [Hom.zero_apply]
  have a : p.Affordable 0 := by
    have eq:z.gloss 0=0:=by
      refine (NSA.Pin25.ask (NSA.Pin25.ad NSA.Pin25.sx z.coords) _).use ?_
      rintro ⟨_,D⟩
      exact Matrix.ext fun i j=>by change ((0:ℤ):ℝ)=0; norm_num
    unfold Affordable
    rw [eq]
    exact (Tender.zero (p:=p) (o:=⊤)).focused.mono (by
      have h:0≤p.pay:=mul_nonneg z.on_n.1.le p.width.1
      linarith)
  have e := digits_of a (x := x) (y := 0) (w := 0) 0
    (by simp [val,raise,z.strut_zero]; erw [Zone.val_zero (z.v p.w)]; simp)
  cases b
  · exact e.1
  · exact e.2
end OAI.NumberTheory.RankCircuits.Square.Station.Scope
end
end
-- OAI.NumberTheory.EllipticRank.Oscillator.Zip
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj
variable (z : Station)
set_option synthInstance.maxSize 2048 in
abbrev FineCut := GoodCut z.toPlates z.grid
set_option synthInstance.maxSize 2048 in
theorem mem_restrict {x o} {U} {a : (z.V x).El o} :
    ((z.restrict U x).contains a) ↔ ((U).contains ((z.v x).val a)) := by
  rw [Sheets.restrict, mem_hull]
  constructor
  · rintro ⟨p,m,h,rfl⟩
    rw [Scope.val_view_V]
    exact m
  · intro h
    exact ⟨_,h,Zone.val_mem .., Zone.view_val ..⟩
variable {z} (p : z.Scope) {U V : z.C.Zone z.w} {x y : (fixed ℝ)}
set_option synthInstance.maxSize 2048 in
theorem Scope.zip (u : z.FineCut U) (w : z.Width x) :
    (p.wind w).image ((z.restrict U p.w).prod (z.restrict U x)) =
      z.restrict U (p.w+x) := by
  refine Sub.eq_of_le_of_dim_ge (Hom.image_le_iff.mpr ?_) ?_
  · intro a h
    rw [Sub.mem_prod,z.mem_restrict,z.mem_restrict] at h
    rw [z.mem_restrict, p.wind_val]
    exact U.add_mem h.1 (u.strut _ (Zone.mem_image.mpr ⟨_,h.2,rfl⟩))
  · have d:=z.dr35.trans z.rG.le
    have a:z.Width (p.w+x):=⟨add_nonneg p.width.1 w.1,p.width.2.add w.2⟩
    rw [Iso.dim_image, Sub.dim_prod,
      u.dim_restrict w,u.dim_restrict p.width,u.dim_restrict a,
      Scale.res_add (p.width.2.mono d) (w.2.mono d), mul_add]
set_option synthInstance.maxSize 2048 in
theorem zip_leak (u : z.FineCut U) (v : z.FineCut V) (w : z.Width x) :
    (z.restrict U (p.w+x)).leak (z.restrict V (p.w+x)) =
      (z.restrict U p.w).leak (z.restrict V p.w) + (z.restrict U x).leak (z.restrict V x) := by
  rw [← p.zip u w, ← p.zip v w, Iso.leak_image, Sub.leak_prod]
set_option synthInstance.maxSize 2048 in
theorem restrict_leak (u : z.FineCut U) (v : z.FineCut V) (lo : 0 ≤ x) (hi : x ≤ 1) :
    (z.restrict U x).leak (z.restrict V x) =
      (z.restrict U 1).leak (z.restrict V 1) * z.G.res x := by
  let f y := (z.restrict U y).leak (z.restrict V y)
  suffices f x * z.G.res 1 = f 1 * z.G.res x by simpa using this
  have l:Legal f:=by
    refine legal_fun fun I _ a=>?_
    exact ((Sub.legal_leak.map (z.legal_V.map a)).app
      ((z.legal_restrict.map (legal_auto U I)).app a)).app
      ((z.legal_restrict.map (legal_auto V I)).app a)
  have wide {t:Hy ℝ} (a:0≤t) (b:t≤1):z.Width t:=⟨a,z.d.mod_one.of_between a b⟩
  refine Legal.linearOn l z.G.mod_one (B := z.mass U) ?_ ?_ lo hi
  · intro y a b
    unfold f
    rw [abs_of_nonneg (Sub.leak_nonneg ..)]
    apply le_trans (Sub.leak_le_dim ..)
    rw [u.dim_restrict (wide a b)]
    apply mul_le_of_le_one_right (Sub.dim_nonneg _)
    simpa using B35.res (z.G.mod_one.of_between a b) z.G.mod_one b
  · intro x y a b c
    have hx:=wide a ((le_add_of_nonneg_right b).trans c)
    have hy:=wide b ((le_add_of_nonneg_left a).trans c)
    have hxy:=wide (add_nonneg a b) c
    have s (w : (fixed ℝ)) (h : z.Width w) : f (1+w) = f 1 + f w :=
      zip_leak (z := z) ⟨1,wide zero_le_one le_rfl,zero_lt_one,by simpa using z.G.mod_one⟩ u v h
    apply add_left_cancel (a:=f 1)
    rw [←s _ hxy,←add_assoc,←add_assoc,←s _ hx]
    have n:1≤1+x:=le_add_of_nonneg_right a
    have i:z.G.Mod (1+x)⁻¹:=z.G.mod_one.of_between
      (inv_pos.mpr (zero_lt_one.trans_le n)).le (inv_le_one_of_one_le₀ n)
    exact zip_leak (z := z) ⟨1+x,⟨add_nonneg zero_le_one a,z.d.mod_one.add hx.2⟩,
      zero_lt_one.trans_le n,i⟩ u v hy
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
-- OAI.NumberTheory.RankCircuits.Glaze.Action
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pinMuch
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX Glaze
namespace Scope
variable {z : Station} {p : z.Scope}
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow renaming of_abs_le → s25le, trans_much → s25tm, trans → s25tr
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much renaming add → s25add, abs_lt → s25lt
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
open NSA.Transfer.Prog
private lemma bigA40 {z:Station}:Much z.sharp.v 1 (z.n:Hy ℝ):=by
  have t:= s25lt z.bounds.1
  rw [abs_one] at t
  exact s25tm (s25le (by rw [abs_one,abs_pow]; exact one_le_pow₀ t.le)) z.bounds.2
private lemma payA40 (p:z.Scope) (o:Obs z.G): Much o.q.v 1 p.pay:=by
  intro h
  have m:z.sharp.Mod p.pay:=Scale.Mod.mono h (o.le.trans z.sharp_ge)
  have e:=m.mul (p.bounds.2.2.mono z.sharp_ge)
  rw [pay,mul_inv_cancel_right₀ p.bounds.2.1.ne'] at e
  exact bigA40 (z:=z) e
open NSA.Transfer NSA.ShelfModel NSA.Lift Filter Classical Params
private lemma guardA40 {I:NSA.Obj.{0}} {u:Hy ℝ} {A:gridAt ℝ I} {j:Stage}
    {D:Sample → Type} {x:Sample → ℝ} {a:∀ i,Matrix (D i) (D i) ℝ}
    (r:Rep j I D) (b:Rep j u x) (c:Rep j A a):
    Tr j (gridGuard u A) (fun i => Guard (x i) (a i)):=by
  unfold gridGuard
  exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r) b) c)
private lemma sc17 (z:Station) {j:Stage} {D:Sample→Type} (h:Rep j z.coords D)
    {M:z.intGrid} {A:∀ i,Matrix (D i) (D i) ℤ} (a:Rep j M A)
    {u:Hy ℝ} {x:Sample→ℝ} (b:Rep j u x):
    Tr j (z.Scoped u (z.gloss M)) (fun i=>Guard (x i) (pushZ (A i))):=by
  have q:Rep j (z.gloss M) (fun i=>pushZ (A i)) :=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a)
  exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty h) b) q)
private theorem mulRep17 (z:Station) {j:Stage} {D:Sample → Type} (h:Rep j z.coords D)
    (ff:∀ i, Finite (D i)) {M N:z.intGrid} {A B:∀ i, Matrix (D i) (D i) ℤ}
    (a:Rep j M A) (b:Rep j N B) :
    Rep j (M*N) (fun i => letI:=ff i; letI:=Fintype.ofFinite (D i); A i * B i) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof
    ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type 0))) × (Matrix ρ.2 ρ.2 ℤ))) × (Matrix ρ.1.2 ρ.1.2 ℤ))
    (fun ρ => Finite ρ.1.1.2) (IsHFinite z.coords) _ (inferInstance:HFinite z.coords).out _ ff (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a) b))
private theorem sm26 (z:Station) {j:Stage} {D:Sample → Type} (h:Rep j z.coords D)
    (ff:∀ i, Finite (D i)) {M N:z.realGrid} {A B:∀ i, Matrix (D i) (D i) ℝ}
    (a:Rep j M A) (b:Rep j N B) :
    Rep j (M*N) (fun i => letI:=ff i; letI:=Fintype.ofFinite (D i); A i * B i) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof
    ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type 0))) × (Matrix ρ.2 ρ.2 ℝ))) × (Matrix ρ.1.2 ρ.1.2 ℝ))
    (fun ρ => Finite ρ.1.1.2) (IsHFinite z.coords) _ (inferInstance:HFinite z.coords).out _ ff (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a) b))
private theorem sa26 (z:Station) {j:Stage} {D:Sample → Type} (h:Rep j z.coords D)
    {M N:z.realGrid} {A B:∀ i, Matrix (D i) (D i) ℝ} (a:Rep j M A) (b:Rep j N B) :
    Rep j (M+N) (fun i => A i + B i) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a) b)
private theorem sb40 (z:Station) {j:Stage} {D:Sample → Type} (h:Rep j z.coords D)
    {M N:z.intGrid} {A B:∀ i, Matrix (D i) (D i) ℤ} (a:Rep j M A) (b:Rep j N B) :
    Rep j (M-N) (fun i => A i - B i) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a) b)
private lemma snapRep40 (p:z.Scope) {j:Stage} {D:Sample→Type} (d:Rep j z.coords D)
    {N:Sample→ℕ} (r:Rep j p.radix N)
    {M:z.realGrid} {U:∀i,Matrix (D i) (D i) ℝ} (c:Rep j M U):
    Rep j (p.snap M) (fun i=>trim (N i) (U i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty d) r) c)
private lemma smulRep40 (z:Station) {j:Stage} {D:Sample→Type} (d:Rep j z.coords D)
    {n:Hy ℕ} {N:Sample→ℕ} (r:Rep j n N)
    {M:z.intGrid} {U:∀i,Matrix (D i) (D i) ℤ} (c:Rep j M U):
    Rep j (n • M) (fun i=>N i • U i) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty d) r) c)
variable {o : Obs z.G} {A B : z.realGrid}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 690000 in
private lemma Tender.snap_add (a : p.Tender o A) (b : p.Tender o B) :
    p.Tender o (z.gloss (p.snap (A+B) - p.snap A - p.snap B)) := by
  obtain ⟨u,hu,gu,h⟩ := a; obtain ⟨v,hv,gv,g⟩ := b
  have s:pinMuch o.q.v (max u v) p.pay:=by
    rcases le_total u v with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have one:=payA40 p o
  refine ⟨max u v + 1 + 1,by linarith [le_max_left u v],s25add (s25add s one) one,?_⟩
  obtain ⟨j,D,d⟩:=exists_rep_hy z.coords
  obtain ⟨l,N,k⟩:=(rep_std j ℕ).exists_rep p.radix
  obtain ⟨a,M,hA⟩:=(rep_gridAt (α:=ℝ) (d.reidx l)).exists_rep A
  obtain ⟨b,Q,hB⟩:=(rep_gridAt (α:=ℝ) ((d.reidx l).reidx a)).exists_rep B
  obtain ⟨c,U,x⟩:=(rep_std b.stage ℝ).exists_rep u
  obtain ⟨f,V,y⟩:=(rep_std c.stage ℝ).exists_rep v
  have d:=((((d.reidx l).reidx a).reidx b).reidx c).reidx f
  obtain ⟨w,_,ff⟩:=reindex_of_eventually ((rep_finite d).mp (inferInstance:HFinite z.coords).out)
  have d:=d.reidx w
  have k:=((((k.reidx a).reidx b).reidx c).reidx f).reidx w
  have hA:=(((hA.reidx b).reidx c).reidx f).reidx w
  have hB:=((hB.reidx c).reidx f).reidx w
  have x:=(x.reidx f).reidx w
  have y:=y.reidx w
  have i:=snapRep40 p d k hA
  have j:=snapRep40 p d k hB
  have o:=snapRep40 p d k (sa26 z d hA hB)
  apply (sc17 z d (sb40 z d (sb40 z d o i) j) (pa (pa (pmax x y) (po _)) (po _))).mpr
  filter_upwards [(guardA40 d x hA).mp h,(guardA40 d y hB).mp g] with t h g
  letI:=ff t
  exact h.err_add g _
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 690000 in
private lemma Tender.snap_mul (a : p.Tender o A) (b : p.Tender o B) :
    ∃ u : (fixed ℝ), 0 ≤ u ∧ (pinMuch o.q.v u p.pay) ∧
      z.Scoped (hlog p.radix + u)
        (z.gloss (p.snap A * p.snap B - p.radix • p.snap (A*B))) := by
  obtain ⟨u,hu,gu,h⟩ := a; obtain ⟨v,hv,gv,g⟩ := b
  have one:=payA40 p o
  have k:pinMuch o.q.v 3 p.pay:=by
    rw [show (3:Hy ℝ)=1+1+1 by norm_num]
    exact s25add (s25add one one) one
  refine ⟨u+v+3,by linarith,s25add (s25add gu gv) k,?_⟩
  rw [← add_assoc, ← add_assoc]
  have r := p.log_bounds.1
  obtain ⟨j,D,d⟩:=exists_rep_hy z.coords
  obtain ⟨l,N,k⟩:=(rep_std j ℕ).exists_rep p.radix
  obtain ⟨a,M,hA⟩:=(rep_gridAt (α:=ℝ) (d.reidx l)).exists_rep A
  obtain ⟨b,Q,hB⟩:=(rep_gridAt (α:=ℝ) ((d.reidx l).reidx a)).exists_rep B
  obtain ⟨c,U,x⟩:=(rep_std b.stage ℝ).exists_rep u
  obtain ⟨f,V,y⟩:=(rep_std c.stage ℝ).exists_rep v
  have d:=((((d.reidx l).reidx a).reidx b).reidx c).reidx f
  obtain ⟨w,_,ff⟩:=reindex_of_eventually ((rep_finite d).mp (inferInstance:HFinite z.coords).out)
  have d:=d.reidx w
  have k:=((((k.reidx a).reidx b).reidx c).reidx f).reidx w
  have hA:=(((hA.reidx b).reidx c).reidx f).reidx w
  have hB:=((hB.reidx c).reidx f).reidx w
  have x:=(x.reidx f).reidx w
  have y:=y.reidx w
  have i:=snapRep40 p d k hA
  have j:=snapRep40 p d k hB
  have o:=snapRep40 p d k (sm26 z d ff hA hB)
  have l0:=phnat (α:=ℝ) k
  have three:Rep w.stage (3:Hy ℝ) (fun _=>(3:ℝ)):=by
    rw [show (3:Hy ℝ)=1+1+1 by norm_num,show (3:ℝ)=1+1+1 by norm_num]
    exact pa (pa (po _) (po _)) (po _)
  apply (sc17 z d (sb40 z d (mulRep17 z d ff i j) (smulRep40 z d k o))
    (pa (pa (pa (rep_map Real.log l0) x) y) three)).mpr
  filter_upwards [(guardA40 d x hA).mp h,(guardA40 d y hB).mp g,(ple (po _) l0).mp r] with t h g l1
  letI:=ff t
  letI:=@Fintype.ofFinite _ (ff t)
  exact h.err_mul g l1
namespace Reads
variable (r : p.Reads o) (x : (z.V p.w).El o)
set_option synthInstance.maxSize 2048 in
include r in
lemma add (a : p.Tender o A) (b : p.Tender o B) :
    p.project (A+B) x = p.project A x + p.project B x := by
  obtain ⟨_,nn,t,g⟩ := a.snap_add b
  have d := strut_over_same r g nn t (Zone.val_mem _ x)
  rw [strut_sub,strut_sub,act_sub_map, act_sub_map] at d
  apply r.project_eq (a.add b)
  convert (z.v _).add_mem d ((z.v _).add_mem (r.shot a x) (r.shot b x)) using 1
  erw [Zone.val_add]
  simp only [raise, act_add]
  abel
set_option synthInstance.maxSize 2048 in
include r in
lemma mul (a : p.Tender o A) (b : p.Tender o B) :
    p.project (A*B) x = p.project A (p.project B x) := by
  apply r.project_eq (a.mul b)
  refine p.raise_restrict ((z.v _).sub_mem (snap_over r (a.mul b) (Zone.val_mem ..))
    (p.raise_mem p.width (Zone.val_mem ..))) ?_
  obtain ⟨_,nn,t,g⟩ := a.snap_mul b
  have d := strut_over_double r g nn t (Zone.val_mem _ x)
  have e := snap_over r a (r.shot b x)
  have f := p.raise_mem p.width (r.shot a (p.project B x))
  rw [strut_sub,strut_mul,strut_smul,act_sub_map,act_comp,act_comp] at d
  rw [act_sub,← p.raise_comm] at e
  convert (z.v _).sub_mem ((z.v _).add_mem e f) d using 1
  simp only [raise,act_sub]
  abel
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 450000 in
include r in
lemma integral {M : z.intGrid} (a : p.Tender o (z.gloss M)) :
    (z.v _).val (p.project (z.gloss M) x) = z.C.act (z.strut M) ((z.v _).val x) := by
  have e : ((z.v p.w).contains (z.C.act (z.strut M) ((z.v _).val x))) := by
    obtain ⟨_,nn,t,g⟩ := a
    exact strut_over_same r g nn t (Zone.val_mem ..)
  suffices p.project (z.gloss M) x = (z.V _).view _ e by rw [this,val_view_V]
  apply r.project_eq a
  rw [show p.snap (z.gloss M) = p.radix • M by
    refine (ask (ad (ad (ad sx z.coords) p.radix) M) _).use ?_
    rintro ⟨⟨⟨_,D⟩,n⟩,M⟩
    exact trim_int ..,
    strut_smul,act_comp, val_view_V,raise, sub_self]
  simp
end Reads
variable (p)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 690000 in
lemma project_one : p.project 1 = 1 := by
  classical
  have eq : z.gloss 1 = 1 := by
    have f:IsHFinite z.coords:=(inferInstance:HFinite z.coords).out
    revert f
    refine (ask (ad sx z.coords) _).use ?_
    rintro ⟨_,D⟩ f
    letI:Finite D:=f
    letI:=Fintype.ofFinite D
    exact map_one (Int.castRingHom ℝ).mapMatrix
  rw [← eq]
  apply Hom.ext;intro x
  apply (z.v p.w).val_inj.mp
  rw [p.readsTop.integral _ (by rw [eq]; exact Tender.one),
    strut_one,act_id,Hom.one_apply]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 690000 in
lemma project_zero : p.project 0 = 0 := by
  apply Hom.ext;intro x
  have e := p.readsTop.add x Tender.zero Tender.zero
  rw [Hom.zero_apply]
  rwa [show (0:z.realGrid) + 0 = 0 by
    refine (ask (ad sx z.coords) _).use ?_
    rintro ⟨_,D⟩
    simp,
    left_eq_add] at e
set_option synthInstance.maxSize 2048 in
lemma project_mul (a : p.Tender ⊤ A) (b : p.Tender ⊤ B) :
    p.project (A*B) = p.project A * p.project B := by
  apply Hom.ext;intro x; rw [p.readsTop.mul x a b,Hom.mul_apply]
end Scope
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
-- OAI.NumberTheory.RankCircuits.Glaze.Plate
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Glaze
variable (z : Archive)
set_option synthInstance.maxSize 2048 in
abbrev scope : z.main.Scope := ⟨hiSlot.mu, (z.main.live z.main_slots.1).mu, hiSlot.mu_pos, by
  rw [Slot.mu,mul_inv_rev]
  exact (z.main_slots.2.2.mul z.main_slots.2.1).mono z.main.ug35⟩
set_option synthInstance.maxSize 2048 in
abbrev realGrid := z.main.realGrid
set_option synthInstance.maxSize 2048 in
abbrev Focused (M : z.realGrid) := z.scope.Focused M
set_option synthInstance.maxSize 2048 in
lemma legal_focused : Legal z.Focused := z.scope.focused_legal
set_option synthInstance.maxSize 2048 in
def projector (M : z.realGrid) : z.High.carrier.End := z.scope.project M
set_option synthInstance.maxSize 2048 in
lemma legal_projector : Legal z.projector := z.scope.project_legal
set_option synthInstance.maxSize 2048 in
example {I : NSA.Obj.{0}} (key : z.main.coords → I) (x : z.High.Pt) : Prop :=
  ∀ A : z.realGrid, z.Focused A → (∀ i j, key i ≠ key j → A i j = 0) →
    x.leak (z.projector A) x = 0
end OAI.NumberTheory.RankCircuits.Archive
end
end
-- OAI.NumberTheory.EllipticRank.Oscillator.Feel
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Glaze
namespace Params
set_option synthInstance.maxSize 2048 in
def Thin (z : Params) (M : z.intGrid) :=
  z.Scoped 0 (z.gloss M)
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Lift Filter
open scoped Classical
set_option synthInstance.maxSize 2048 in
private lemma sc17 (z:Params) {j:Stage} {D:Sample→Type} (h:Rep j z.coords D)
    {M:z.intGrid} {A:∀ i,Matrix (D i) (D i) ℤ} (a:Rep j M A)
    {u:Hy ℝ} {x:Sample→ℝ} (b:Rep j u x):
    Tr j (z.Scoped u (z.gloss M)) (fun i=>Guard (x i) (pushZ (A i))):=by
  have q:Rep j (z.gloss M) (fun i=>pushZ (A i)) :=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a)
  exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty h) b) q)
private theorem mulRep17 (z:Params) {j:Stage} {D:Sample → Type} (h:Rep j z.coords D)
    (ff:∀ i, Finite (D i)) {M N:z.intGrid} {A B:∀ i, Matrix (D i) (D i) ℤ}
    (a:Rep j M A) (b:Rep j N B) :
    Rep j (M*N) (fun i => letI:=ff i; letI:=Fintype.ofFinite (D i); A i * B i) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof
    ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type 0))) × (Matrix ρ.2 ρ.2 ℤ))) × (Matrix ρ.1.2 ρ.1.2 ℤ))
    (fun ρ => Finite ρ.1.1.2) (IsHFinite z.coords) _ (inferInstance:HFinite z.coords).out _ ff (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a) b))
set_option maxHeartbeats 710000 in
theorem Scoped.mul_int {z : Params} {u v} {M N}
    (a : z.Scoped u (z.gloss M)) (b : z.Scoped v (z.gloss N)) :
    z.Scoped (u+v) (z.gloss (M*N)) := by
  obtain ⟨j,D,h⟩:=exists_rep_hy z.coords
  obtain ⟨r,A,k⟩:=(rep_gridAt (α:=ℤ) h).exists_rep M
  obtain ⟨s,B,l⟩:=(rep_gridAt (α:=ℤ) (h.reidx r)).exists_rep N
  obtain ⟨t,U,o⟩:=(rep_std s.stage ℝ).exists_rep u
  obtain ⟨q,V,p⟩:=(rep_std t.stage ℝ).exists_rep v
  have m:=(((h.reidx r).reidx s).reidx t).reidx q
  obtain ⟨w,_,ff⟩:=reindex_of_eventually ((rep_finite m).mp (inferInstance:HFinite z.coords).out)
  have d:=m.reidx w
  have e:=(((k.reidx s).reidx t).reidx q).reidx w
  have g:=((l.reidx t).reidx q).reidx w
  have x:=(o.reidx q).reidx w
  have y:=p.reidx w
  apply (sc17 z d (mulRep17 z d ff e g) (rep_map₂ (fun a b:ℝ=>a+b) x y)).mpr
  filter_upwards [(sc17 z d e x).mp a,(sc17 z d g y).mp b] with i u v
  letI:=ff i
  letI:=Fintype.ofFinite (D (r (s (t (q (w i))))))
  have eq (P Q:Matrix (D (r (s (t (q (w i)))))) (D (r (s (t (q (w i)))))) ℤ):
      pushZ (P*Q)=pushZ P*pushZ Q:=by
    ext; simp [pushZ,Matrix.mul_apply]
  rw [eq]
  exact u.mul v
set_option synthInstance.maxSize 2048 in
theorem Thin.mul {z : Params} {M N} (m : z.Thin M) (n : z.Thin N) :
    z.Thin (M*N) := by
  simpa only [Thin,zero_add] using Scoped.mul_int m n
end Params
namespace Station.Scope
open NSA.Pin21 hiding ad im ask
open NSA.Pin25
variable {z : Station} {p : z.Scope} {M N : z.intGrid}
set_option synthInstance.maxSize 2048 in
theorem Affordable.mul_left (m : z.Thin M) (a : p.Affordable N) :
    p.Affordable (M*N) := by
  simpa only [Affordable,zero_add] using Params.Scoped.mul_int m a
set_option synthInstance.maxSize 2048 in
theorem Affordable.mul_right (a : p.Affordable M) (n : z.Thin N) :
    p.Affordable (M*N) := by
  simpa only [Affordable,add_zero] using Params.Scoped.mul_int a n
variable (p) {o : Obs z.G}
set_option synthInstance.maxSize 2048 in
theorem thin_affordable (m : z.Thin M) : p.Affordable M :=
  Params.Scoped.mono m (mul_nonneg zero_le_two (mul_nonneg z.on_n.1.le p.width.1))
set_option synthInstance.maxSize 2048 in
theorem head_thin (m : z.Thin M) (x : p.tape.El o) :
    z.C.act (z.strut M) (p.val x) = p.val (p.head M x) := by
  have i := image_strut m p.width p.width (AlmostLE.of_le (by rw [zero_div,add_zero]))
  let y := ((z.v _).map _ _ i) x
  have e : p.val y = z.C.act (z.strut M) (p.val x) := Zone.val_map ..
  rw [(digits_of (p.thin_affordable m) (x := x) (y := y) (w := 0) 0
      (by rw [e]; simp [val,raise]; erw [Zone.val_zero (z.v p.w)];simp)).1,e]
set_option synthInstance.maxSize 2048 in
theorem digit_left (m : z.Thin M) (a : p.Affordable N) (b) :
    p.head M * p.digit b N = p.digit b (M*N) := by
  apply Hom.ext;intro x
  obtain ⟨r,e⟩ := digits_val a x
  have v := digits_of (a.mul_left m) (x := x)
    (y := p.head M (p.head N x)) (w := p.head M (p.neck N x)) (p.head M r)
    (by rw [z.strut_mul, act_comp,e,act_add,← p.raise_comm,act_add,← p.raise_comm]; simp_rw [p.head_thin m])
  rw [Hom.mul_apply]
  cases b
  · exact v.1.symm
  · exact v.2.symm
set_option synthInstance.maxSize 2048 in
theorem digit_right (a : p.Affordable M) (n : z.Thin N) (b) :
    p.digit b M * p.head N = p.digit b (M*N) := by
  apply Hom.ext;intro x
  obtain ⟨r,e⟩ := digits_val a (p.head N x)
  rw [← p.head_thin n,← act_comp, ← z.strut_mul] at e
  have v := digits_of (a.mul_right n) r e
  rw [Hom.mul_apply]
  cases b
  · exact v.1.symm
  · exact v.2.symm
set_option synthInstance.maxSize 2048 in
theorem head_mul (m : z.Thin M) (n : z.Thin N) :
    p.head M * p.head N = p.head (M*N) :=
  p.digit_right (p.thin_affordable m) n false
set_option synthInstance.maxSize 2048 in
@[simp] theorem head_zero : p.head 0 = 0 := p.digit_zero false
set_option synthInstance.maxSize 2048 in
theorem val_inj {x y : p.tape.El o} : p.val x = p.val y ↔ x = y := Zone.val_inj _
set_option synthInstance.maxSize 2048 in
@[simp] theorem head_one : p.head 1 = 1 := by
  have t : z.Thin 1 := by
    have f:IsHFinite z.coords:=(inferInstance:HFinite z.coords).out
    revert f
    refine (NSA.Pin25.ask (NSA.Pin25.ad NSA.Pin25.sx z.coords) _).use ?_
    rintro ⟨_,D⟩ f
    letI:Finite D:=f
    classical
    simpa [pushZ] using Guard.one (I:=D) (K:=ℝ)
  apply Hom.ext;intro x
  rw [Hom.one_apply, ← p.val_inj, ← p.head_thin t, z.strut_one, act_id]
set_option synthInstance.maxSize 2048 in
theorem head_add (m : z.Thin M) (n : z.Thin N) (t : z.Thin (M+N)) :
    p.head (M+N) = p.head M + p.head N := by
  apply Hom.ext;intro x
  have e (y w : p.tape.El ⊤) : p.val (y+w) = p.val y + p.val w := Zone.val_add ..
  rw [Hom.add_apply, ← p.val_inj, e, ← p.head_thin t, ← p.head_thin m, ← p.head_thin n]
  unfold strut
  rw [z.grid.strut_add, act_add_map]
end Station.Scope
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.EllipticRank.Rebase.PrefixSplit
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLE
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
private lemma height40 {z:Plates true} {s:Slot} {p:HPrime}
    (hs:z.Live s) (hp:z.Has p):s.t*p.log≤z.floorWide:=by
  let g:=z.u.mid (z.u.mid z.basic)
  have l:z.u < g:=z.gaps_slotCap.2.1
  have h:g < z.u.mid z.basic:=z.gaps_slotCap.2.2
  have a:g.Mod z.slotCap:=Scale.le_def.mp (le_refl g)
  have b:=(a.of_between s.t_pos.le hs.2.2).mul ((z.log_mod p hp).mono l.le)
  have u:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt
    (Grow.trans_much b (Scale.lt_def.mp h))
  exact (le_abs_self _).trans (u.le.trans (abs_of_pos (zero_lt_one.trans z.gaps_floorWide.1)).le)
private lemma slim40 {z:Plates true} {s:Slot} {p:HPrime}
    (hs:z.Live s) (hp:z.Has p):z.Slim (s.t*p.log):=by
  have l:z.u.mid z.basic < z.basic:=z.ledge_gaps.2.1
  have h:z.basic < z.basic.mid (z.basic.mid z.bigger):=z.ledge_gaps.2.2.1
  exact ⟨(mul_pos s.t_pos p.log_pos).le,(height40 hs hp).trans (Scale.v_strictMono (l.trans h)).le⟩
namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p} (hs : z.Live s) (hp : z.Has p)
include u hs hp
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
theorem prefix_split {b h} {e : (fixed ℕ)} (hb : z.Width b)
    (he : (pinEq z.sharp.v b (z.fare p e))) (hh : z.G.Mod h)
    (g : (pinLE z.sharp.v (b + h * s.b) (s.t * p.log))) :
    let K := z.knot U s p .canon
    let D := (z.powY s p .canon e).range
    let E := (z.Y s p .canon).rollIm (z.G.res h)
    K ⊓ (D ⊔ E) ≤ K ⊓ D ⊔ K ⊓ E := by
  rcases le_total h 0 with neg|pos
  · have t : (z.Y s p .canon).rollIm (z.G.res h) = ⊤ :=
      top_unique (le_trans (rollIm_zero).ge (rollIm_anti _ (by rw [←Scale.res_zero (G:=z.G)]; exact (Scale.res_le_iff hh z.G.mod_zero).mpr (AlmostLE.of_le neg))))
    rw [t]
    simp
  let x := s.t * p.log
  have slim : z.Slim x := slim40 hs hp
  have hx := z.slim_width slim
  have bx : (pinLE z.sharp.v b x)  := AlmostLE.trans
    (AlmostLE.of_le (le_add_of_nonneg_right (mul_nonneg pos s.b_pos.le))) g
  let y := max 0 (x-b)
  have hy : z.Width y := ⟨le_max_left ..,z.d.mod_zero.max (hx.2.sub hb.2)⟩
  have add : (pinEq z.sharp.v (b+y) x) := by
    rcases le_total x b with l|l
    · rw [show y=0 from max_eq_left (sub_nonpos.mpr l),add_zero]
      exact AlmostLE.antisymm bx (AlmostLE.of_le l)
    · rw [show y=x-b from max_eq_right (sub_nonneg.mpr l),add_sub_cancel]
      exact AlmostEq.refl x
  have power:pinLE z.sharp.v (y+z.fare p e) x:=by
    rw [add_comm]
    exact AlmostEq.le (AlmostEq.trans (AlmostEq.add (AlmostEq.symm he) (AlmostEq.refl y)) add)
  obtain ⟨cut,spl⟩ := u.cut_split hp hb hy hx add he
  intro K D E o c inboth
  obtain ⟨k,d⟩ := Sub.mem_inf.mp inboth
  obtain ⟨v,vArc,rfl⟩ := Hom.mem_image.mp ((u.ey_arc hs hp (x := x) rfl).ge k)
  have vu := u.arc hp slim s.a_pos s.b vArc
  have pv : (((z.ey s p x).preimage (D ⊔ E)).contains v) := Hom.mem_preimage.mpr d
  unfold D E at pv
  rw [z.ey_prefix_eq hs hp hx hb bx he hh g, Hom.mem_preimage,
    ← z.cut_arc hp hb hx bx s.a_pos,Hom.comp_apply,
    ((z.arc_on hp hx s.a_pos).proj s.b).fixed vArc] at pv
  let w := z.vy p b x 1 (z.cut p x b v)
  have wu := u.vy hp (hb.pass hx bx)
    (Hom.mem_image_of_mem _ (cut.le (Hom.mem_image_of_mem _ vu)))
  have diff := (z.bind U p x).sub_mem vu wu
  refine Sub.mem_sup.mpr ⟨_,Sub.mem_inf.mpr ⟨u.ey hs hp hx (Hom.mem_image_of_mem _ diff), ?_⟩,
    _, Sub.mem_inf.mpr ⟨u.ey hs hp hx (Hom.mem_image_of_mem _ wu),
      Hom.apply_mem_rollIm _ (Hom.apply_mem_rollIm _ pv)⟩, by simp⟩
  have n : (((z.cut p x b).ker).contains (v - w)) := by
    unfold w
    rw [Hom.mem_ker,Hom.apply_sub, ← Hom.comp_apply, z.cut_vy hp hb hx bx]
    simp
  obtain ⟨r,_,eq⟩ := Hom.mem_image.mp (spl.le (Sub.mem_inf.mpr ⟨diff,n⟩))
  rw [← eq, ← Hom.comp_apply,z.ey_vy hs hp (z.pass_power hy hx power),Hom.comp_apply]
  exact Hom.mem_range.mpr ⟨_,rfl⟩
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Glaze.Walk
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → pinLE, Much → pinMuch
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open Params Classical NSA Growth HX Glaze
open NumberField
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
open NSA.ShelfModel Filter NF
private structure Gl36 (z:Station) (j:Stage) where
  K:Sample → StationField
  L:Sample → Type
  k:∀ i,Kit (K i).K
  a:Rep j z.k K
  b:Rep j z.L L
  c:Rep j z.kit k
  e:∀ i,Finite (L i)
variable {z:Station} {j:Stage}
private theorem gg36 (z:Station):∃ j,Nonempty (Gl36 z j):=by
  obtain ⟨j,K,L,a,b⟩:=pair_rep_hy z.k z.L
  obtain ⟨r,_,e⟩:=reindex_of_eventually ((rep_finite b).mp z.finite.out)
  obtain ⟨s,k,c⟩:=(rep_kits (a.reidx r)).exists_rep z.kit
  exact ⟨_,⟨⟨_,_,k,(a.reidx r).reidx s,(b.reidx r).reidx s,c,fun i => e (s i)⟩⟩⟩
private def Gl36.pull (q:Gl36 z j) (r:Reidx j):Gl36 z r.stage:=
  ⟨_,_,_,q.a.reidx r,q.b.reidx r,q.c.reidx r,fun i => q.e (r i)⟩
private abbrev Gl36.D (q:Gl36 z j) (i:Sample):=q.L i × Arch (q.K i).K
private abbrev Gl36.M (q:Gl36 z j) (i:Sample):=Matrix (q.L i) (q.L i) (q.K i).K
private abbrev Gl36.F (q:Gl36 z j) (i:Sample):=Matrix (q.D i) (q.D i) ℤ
private theorem Gl36.coord (q:Gl36 z j):Rep j z.coords q.D:=rep_prod q.b (rep_arch q.a)
private theorem Gl36.grid (q:Gl36 z j):Rep j z.intGrid q.F:=rep_gridAt q.coord
private theorem Gl36.mat (q:Gl36 z j):Rep j z.mat q.M:=rep_mat q.a q.b q.b
private abbrev Gl36.R (q:Gl36 z j) (i:Sample):=Matrix (q.D i) (q.D i) ℝ
private theorem Gl36.tab (q:Gl36 z j) {A:z.mat} {X:∀ i,q.M i} (h:Rep j A X):
    Rep j (z.table A) (fun i => letI:=@Fintype.ofFinite _ (q.e i);(q.k i).table (X i)):=
  rep_read _ _ _ _ _ _ _ (models_assumeProof _ _ _ _ _ _ (by exact q.e) (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.a) q.b) q.c) h))
private theorem Gl36.one (q:Gl36 z j):Rep j (1:z.realGrid) (fun i => (1:q.R i)):=by
  have e (a b:∀ i,DecidableEq (q.D i)):a=b:=Subsingleton.elim _ _
  let d:=fun i => (inferInstance:DecidableEq (q.D i))
  have a:Rep j (1:z.realGrid) (fun i => letI:=Classical.typeDecidableEq (q.D i);(1:q.R i)):=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.coord)
  rw [show (fun i => letI:=Classical.typeDecidableEq (q.D i);(1:q.R i)) =
      (fun i => letI:=d i;(1:q.R i)) from
    congrArg (fun b:∀ i,DecidableEq (q.D i) => fun i => letI:=b i;(1:q.R i))
      (e (fun i => Classical.typeDecidableEq (q.D i)) d)] at a
  exact a
private theorem Gl36.mul (q:Gl36 z j) {A B:z.realGrid} {X Y:∀ i,q.R i}
    (h:Rep j A X) (l:Rep j B Y) (e:∀ i,Finite (q.D i)):
    Rep j (A*B) (fun i => letI:=@Fintype.ofFinite _ (e i);X i*Y i):=
  rep_read _ _ _ _ _ _ _ (models_assumeProof _ _ _ _ _ _ (by exact e) (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.coord) h) l))
private lemma Gl36.fe (q:Gl36 z j) (i:Sample):Finite (q.D i):=by
  letI:=q.e i
  unfold Gl36.D
  infer_instance
open NSA.Lift
private lemma guard36 {I:NSA.Obj.{0}} {u:Hy ℝ} {A:gridAt ℝ I} {j:Stage}
    {D:Sample → Type} {x:Sample → ℝ} {a:∀ i,Matrix (D i) (D i) ℝ}
    (r:Rep j I D) (b:Rep j u x) (c:Rep j A a):
    Tr j (gridGuard u A) (fun i => Guard (x i) (a i)):=by
  unfold gridGuard
  exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r) b) c)
variable (z)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 670000 in
def sunset : z.realGrid := (Prog.read _ (fun ρ => Matrix (ρ.1.2 × (Arch (Square.StationField.K ρ.1.1.2))) (ρ.1.2 × (Arch (Square.StationField.K ρ.1.1.2))) ℝ) (fun ρ => Glaze.forth ρ.2) (Prog.push _ (fun ρ => Square.Kit (Square.StationField.K ρ.1.2)) _ (Prog.push _ (fun ρ => Type) _ (Prog.push Unit (fun ρ => Square.StationField) _ Prog.empty z.k) z.L) z.kit) z.realGrid (by
    obtain ⟨j,⟨q⟩⟩:=gg36 z
    exact Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ models_empty q.a) q.b) q.c) (rep_gridAt (α:=ℝ) q.coord)))
variable {z}
private lemma Gl36.sunset (q:Gl36 z j):Rep j z.sunset (fun i=>(forth (q.k i):q.R i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty q.a) q.b) q.c)
variable (z)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 670000 in
def sunrise : z.realGrid := (Prog.read _ (fun ρ => Matrix (ρ.1.2 × (Arch (Square.StationField.K ρ.1.1.2))) (ρ.1.2 × (Arch (Square.StationField.K ρ.1.1.2))) ℝ) (fun ρ => Glaze.back ρ.2) (Prog.push _ (fun ρ => Square.Kit (Square.StationField.K ρ.1.2)) _ (Prog.push _ (fun ρ => Type) _ (Prog.push Unit (fun ρ => Square.StationField) _ Prog.empty z.k) z.L) z.kit) z.realGrid (by
    obtain ⟨j,⟨q⟩⟩:=gg36 z
    exact Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ models_empty q.a) q.b) q.c) (rep_gridAt (α:=ℝ) q.coord)))
variable {z}
private lemma Gl36.sunrise (q:Gl36 z j):Rep j z.sunrise (fun i=>(back (q.k i):q.R i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty q.a) q.b) q.c)
variable (z)
set_option synthInstance.maxSize 2048 in
lemma sunset_off (i j : z.coords) (h : ifst i ≠ ifst j) : z.sunset i j = 0 := by
  obtain ⟨j0,⟨p⟩⟩:=gg36 z
  obtain ⟨r,X,a⟩:=p.coord.exists_rep i
  obtain ⟨s,Y,b⟩:=(p.pull r).coord.exists_rep j
  let q:=(p.pull r).pull s
  have u:=a.reidx s
  have off:=(tr_not _ _ ((rep_ifst q.b (rep_arch q.a) u).eq_iff (rep_ifst q.b (rep_arch q.a) b))).mp h
  have e:Rep s.stage (z.sunset i j) (fun t=>forth (q.k t) (X (s t)) (Y t)):=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.coord) q.sunset) u) b)
  apply (e.eq_iff (rep_std _ (0:ℝ))).mpr
  filter_upwards [off] with t h
  exact forth_off _ _ _ h
set_option synthInstance.maxSize 2048 in
lemma rise_set : z.sunrise * z.sunset = 1 := by
  obtain ⟨j,⟨q⟩⟩:=gg36 z
  apply ((q.mul q.sunrise q.sunset q.fe).eq_iff q.one).mpr
  filter_upwards with i
  letI:=@Fintype.ofFinite _ (q.e i)
  have h (v:Fintype (q.D i)):(letI:=v;back (L:=q.L i) (q.k i)*forth (q.k i)=1):=by
    obtain rfl:=Subsingleton.elim v (instFintypeProd (q.L i) (Arch (q.K i).K))
    exact back_forth _
  exact h (@Fintype.ofFinite _ (q.fe i))
set_option synthInstance.maxSize 2048 in
lemma set_rise : z.sunset * z.sunrise = 1 := by
  obtain ⟨j,⟨q⟩⟩:=gg36 z
  apply ((q.mul q.sunset q.sunrise q.fe).eq_iff q.one).mpr
  filter_upwards with i
  letI:=@Fintype.ofFinite _ (q.e i)
  have h (v:Fintype (q.D i)):(letI:=v;forth (L:=q.L i) (q.k i)*back (q.k i)=1):=by
    obtain rfl:=Subsingleton.elim v (instFintypeProd (q.L i) (Arch (q.K i).K))
    exact forth_back _
  exact h (@Fintype.ofFinite _ (q.fe i))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 670000 in
def exposed (A : z.mat) : z.realGrid := (Prog.read _ (fun ρ => Matrix (ρ.1.1.2 × (Arch (Square.StationField.K ρ.1.2))) (ρ.1.1.2 × (Arch (Square.StationField.K ρ.1.2))) ℝ) (fun ρ => Glaze.render ρ.2) (Prog.push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (Square.StationField.K ρ.2)) _ (Prog.push _ (fun ρ => Square.StationField) _ (Prog.push Unit (fun ρ => Type) _ Prog.empty z.L) z.k) A) z.realGrid (by
    obtain ⟨j,⟨p⟩⟩:=gg36 z
    obtain ⟨r,X,h⟩:=p.mat.exists_rep A
    let q:=p.pull r
    exact Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ models_empty q.b) q.a) h) (rep_gridAt (α:=ℝ) q.coord)))
variable {z}
private lemma Gl36.exp (q:Gl36 z j) {A:z.mat} {X:∀i,q.M i} (h:Rep j A X):
    Rep j (z.exposed A) (fun i=>render (X i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty q.b) q.a) h)
variable (z)
set_option synthInstance.maxSize 2048 in
lemma exposed_mul (A B : z.mat) :
    z.exposed (A*B) = z.exposed A * z.exposed B := by
  obtain ⟨j,⟨p⟩⟩:=gg36 z
  obtain ⟨r,X,a⟩:=p.mat.exists_rep A
  obtain ⟨s,Y,b⟩:=(p.pull r).mat.exists_rep B
  let q:=(p.pull r).pull s
  have l:=a.reidx s
  apply ((q.exp (rep_mmul q.a q.b q.b q.b l b z.finite.out q.e)).eq_iff
    (q.mul (q.exp l) (q.exp b) q.fe)).mpr
  filter_upwards with i
  letI:=@Fintype.ofFinite _ (q.e i)
  have h (U V:q.M i) (v:Fintype (q.D i)):render (U*V)=(letI:=v;render U*render V):=by
    obtain rfl:=Subsingleton.elim v (instFintypeProd (q.L i) (Arch (q.K i).K))
    exact render_mul (q.k i) _ _
  exact h (X (s i)) (Y i) (@Fintype.ofFinite _ (q.fe i))
set_option synthInstance.maxSize 2048 in
def bottled (A : z.mat) : z.realGrid := z.sunrise * z.exposed A * z.sunset
set_option synthInstance.maxSize 2048 in
lemma bottled_mul (A B : z.mat) :
    z.bottled (A*B) = z.bottled A * z.bottled B := by
  rw [bottled,bottled,bottled,exposed_mul]
  obtain ⟨j,⟨p⟩⟩:=gg36 z
  obtain ⟨r,X,a⟩:=p.mat.exists_rep A
  obtain ⟨s,Y,b⟩:=(p.pull r).mat.exists_rep B
  let q:=(p.pull r).pull s
  have x:=q.exp (a.reidx s)
  have y:=q.exp b
  apply ((q.mul (q.mul q.sunrise (q.mul x y q.fe) q.fe) q.sunset q.fe).eq_iff
    (q.mul (q.mul (q.mul q.sunrise x q.fe) q.sunset q.fe)
      (q.mul (q.mul q.sunrise y q.fe) q.sunset q.fe) q.fe)).mpr
  filter_upwards with i
  letI:=@Fintype.ofFinite _ (q.e i)
  have h (U V:q.M i) (v:Fintype (q.D i)):
      letI:=v
      back (q.k i)*(render U*render V)*forth (q.k i) =
       back (q.k i)*render U*forth (q.k i)*(back (q.k i)*render V*forth (q.k i)):=by
    obtain rfl:=Subsingleton.elim v (instFintypeProd (q.L i) (Arch (q.K i).K))
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (forth (q.k i)) (back (q.k i)),forth_back,Matrix.one_mul]
  exact h (X (s i)) (Y i) (@Fintype.ofFinite _ (q.fe i))
private lemma Gl36.glos {z:Station} (q:Gl36 z j) {A:z.mat} {X:∀i,q.M i} (a:Rep j A X):
    Rep j (z.gloss (z.table A)) (fun i=>letI:=@Fintype.ofFinite _ (q.e i);pushZ ((q.k i).table (X i))):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.coord) (q.tab a))
set_option synthInstance.maxSize 2048 in
lemma gloss_table {A : z.mat} (h : z.OK A) :
    z.gloss (z.table A) = z.bottled A := by
  obtain ⟨j,⟨p⟩⟩:=gg36 z
  obtain ⟨r,X,a⟩:=p.mat.exists_rep A
  let q:=p.pull r
  apply ((q.glos a).eq_iff (q.mul (q.mul q.sunrise (q.exp a) q.fe) q.sunset q.fe)).mpr
  filter_upwards [(rep_OK q.a q.b q.b a).mp h] with i u
  letI:=@Fintype.ofFinite _ (q.e i)
  have e (U:q.M i) (u:Integral U) (v:Fintype (q.D i)):pushZ ((q.k i).table U)=(letI:=v;back (q.k i)*render U*forth (q.k i)):=by
    obtain rfl:=Subsingleton.elim v (instFintypeProd (q.L i) (Arch (q.K i).K))
    obtain ⟨M,e,v⟩ := ruler_back (q.k i) _ u
    rw [Kit.table_eq (q.k i) v];exact e
  exact e (X i) u (@Fintype.ofFinite _ (q.fe i))
set_option synthInstance.maxSize 2048 in
lemma bottled_track {A : z.mat} (h : z.OK A) :
    ∃ M, z.gloss M = z.bottled A ∧ z.strut M = z.track A :=
  ⟨_,z.gloss_table h,z.grid.strut_table h⟩
set_option synthInstance.maxSize 2048 in
private lemma dglog_nn : 0 ≤ hlog z.k.dg := by
  obtain ⟨j,⟨q⟩⟩:=gg36 z
  have e:=rep_map (fun K:StationField=>(Module.finrank ℚ K.K:ℝ)) q.a
  apply (ple (rep_std _ (0:ℝ)) (rep_map Real.log e)).mpr
  filter_upwards [(ple (rep_std _ (1:ℝ)) e).mp z.k.dg_ge] with i h
  exact Real.log_nonneg h
private lemma kitnn38:0≤z.k.kitCost z.kit:=by
  obtain ⟨j,⟨q⟩⟩:=gg36 z
  exact (ple (rep_std _ (0:ℝ)) (rep_kitCost q.a q.c)).mpr (.of_forall fun i=>(q.k i).nonneg)
namespace Scope
variable {z} (p : z.Scope) {o : Obs z.G}
private lemma big38 {z:Station}:Much z.sharp.v 1 (z.n:Hy ℝ):=by
  have t:= Much.abs_lt z.bounds.1
  rw [abs_one] at t
  exact Grow.trans_much (Grow.of_abs_le (by rw [abs_one,abs_pow]; exact one_le_pow₀ t.le)) z.bounds.2
private lemma pay38 (p:z.Scope) (o:Obs z.G): Much o.q.v 1 p.pay:=by
  intro h
  have m:z.sharp.Mod p.pay:=Scale.Mod.mono h (o.le.trans z.sharp_ge)
  have e:=m.mul (p.bounds.2.2.mono z.sharp_ge)
  rw [pay,mul_inv_cancel_right₀ p.bounds.2.1.ne'] at e
  exact big38 (z:=z) e
private lemma small38 (p:z.Scope) (o:Obs z.G) {x:Hy ℝ} (h:z.u.Mod x):Much o.q.v x p.pay:=by
  intro l
  have m:z.sharp.Mod p.pay:=Grow.trans (Grow.change l (Scale.le_def.mp (o.le.trans z.sharp_ge)))
    (h.mono (z.ug35.trans z.sharp_ge))
  have e:=m.mul (p.bounds.2.2.mono z.sharp_ge)
  rw [pay,mul_inv_cancel_right₀ p.bounds.2.1.ne'] at e
  exact big38 (z:=z) e
set_option synthInstance.maxSize 2048 in
lemma tender_set : p.Tender o z.sunset :=
  ⟨ z.k.kitCost z.kit + hlog z.k.dg,add_nonneg z.kitnn38 z.dglog_nn,
    small38 p o (z.fits.kit.add z.fits.log_dg),by
      obtain ⟨j,⟨q⟩⟩:=gg36 z
      apply (guard36 q.coord (pa (rep_kitCost q.a q.c)
        (rep_map Real.log (rep_map (fun K:StationField=>(Module.finrank ℚ K.K:ℝ)) q.a))) q.sunset).mpr
      filter_upwards with i
      letI:=q.e i
      exact guard_forth _⟩
set_option synthInstance.maxSize 2048 in
lemma tender_rise : p.Tender o z.sunrise :=
  ⟨ z.k.kitCost z.kit + hlog z.k.dg,add_nonneg z.kitnn38 z.dglog_nn,
    small38 p o (z.fits.kit.add z.fits.log_dg),by
      obtain ⟨j,⟨q⟩⟩:=gg36 z
      apply (guard36 q.coord (pa (rep_kitCost q.a q.c)
        (rep_map Real.log (rep_map (fun K:StationField=>(Module.finrank ℚ K.K:ℝ)) q.a))) q.sunrise).mpr
      filter_upwards with i
      letI:=q.e i
      exact guard_back _⟩
set_option synthInstance.maxSize 2048 in
lemma tender_bottled {A} (a : p.Tender o (z.exposed A)) : p.Tender o (z.bottled A) :=
  (p.tender_rise.mul a).mul p.tender_set
set_option synthInstance.maxSize 2048 in
lemma tender_scalar {b} (t : (pinMuch o.q.v (z.k.home b / z.n) p.w)) :
    p.Tender o (z.bottled (z.scalar b)) := by
  have n:0≤z.k.home b:=Params.home_nonneg _
  apply p.tender_bottled
  have u:Much o.q.v (z.k.home b) p.pay:=by
    intro h
    apply t
    have d:=h.mul (Grow.refl (z.n:Hy ℝ)⁻¹)
    rw [pay,mul_comm (z.n:Hy ℝ),mul_inv_cancel_right₀ z.on_n.1.ne',←div_eq_mul_inv] at d
    exact d
  refine ⟨_,add_nonneg n z.dglog_nn,Much.add u (small38 p o z.fits.log_dg),?_⟩
  obtain ⟨j,⟨v⟩⟩:=gg36 z
  obtain ⟨r,x,h⟩:=(rep_K v.a).exists_rep b
  let q:=v.pull r
  have cx:Tr r.stage (Prog.readProp ((_:Unit)×StationField) (fun k=>NumberField.IsTotallyComplex k.2.K)
    (Prog.push Unit (fun _=>StationField) (fixed StationField) Prog.empty z.k))
    (fun i=>NumberField.IsTotallyComplex (q.K i).K):=
    tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.a)
  apply (guard36 q.coord (pa (rep_home q.a h) (rep_map Real.log
    (rep_map (fun K:StationField=>(Module.finrank ℚ K.K:ℝ)) q.a)))
      (q.exp (A:=z.scalar b) (rep_matrixSMul q.a q.b q.b h (rep_matrixOne q.a q.b)))).mpr
  filter_upwards [cx.mp z.toAmbient.complex] with i k
  letI:=q.e i
  letI:=k
  exact render_scalar _
set_option synthInstance.maxSize 2048 in
lemma dawn_dusk : p.project z.sunrise * p.project z.sunset = 1 := by
  rw [← p.project_mul p.tender_rise p.tender_set,rise_set,project_one]
set_option synthInstance.maxSize 2048 in
lemma dusk_dawn : p.project z.sunset * p.project z.sunrise = 1 := by
  rw [← p.project_mul p.tender_set p.tender_rise,set_rise,project_one]
set_option synthInstance.maxSize 2048 in
def dusk : (z.V p.w).Aut :=
  ⟨p.project z.sunset, Hom.bijective_of_inverse (p.project z.sunrise)
    (by intro x; rw [← Hom.mul_apply,p.dawn_dusk,Hom.one_apply])
    (by intro x; rw [← Hom.mul_apply,p.dusk_dawn,Hom.one_apply])⟩
set_option synthInstance.maxSize 2048 in
lemma dusk_hom : p.dusk.hom = p.project z.sunset := rfl
set_option synthInstance.maxSize 2048 in
lemma dawn_hom : p.dusk.symm.hom = p.project z.sunrise := by
  apply Hom.ext
  intro x
  apply p.dusk.injective
  rw [HX.Obj.Iso.apply_symm_apply, dusk_hom, ← Hom.mul_apply,p.dusk_dawn,Hom.one_apply]
end Scope
set_option synthInstance.maxSize 2048 in
abbrev windowScope {s} (h : Slot.Good z.u s) : z.Scope := ⟨s.mu,⟨⟨s.mu_pos.le, (Slot.mu35 h.1).mono z.gaps_d.1.le⟩,s.mu_pos,(Slot.miMu37 h).mono z.ug35⟩⟩
variable {s : Slot} (hs : s.Good z.u) {o : Obs z.G} {A : z.mat}
set_option synthInstance.maxSize 2048 in
include hs in
private lemma submerge (t : (pinMuch o.q.v (z.price A) s.mu)) :
    ∃ b : z.k.K, b ≠ 0 ∧ NF.Whole b ∧ z.OK (z.scalar b * A) ∧
      ((pinMuch o.q.v (NF.home b / z.n) s.mu)) ∧ ((pinMuch o.q.v (z.ht (z.scalar b * A)) s.mu)) := by
  obtain ⟨b,ne,hb,ok,p,q⟩:=z.clear A
  rw [←z.scalar_mul_matrix] at ok q
  have u:=((B35.nLarge z.bounds.1 z.bounds.2 (trop_hnatCast _)).mono z.sharp_ge).mul_mod ((Slot.miMu37 hs).mono z.ug35)
  rw [one_div] at p q
  have e:Much o.q.v (z.n:Hy ℝ)⁻¹ s.mu:=by
    intro l
    have d:=Grow.change l (Scale.le_def.mp o.le)
    have a:=d.mul (Grow.refl s.mu⁻¹)
    rw [mul_inv_cancel₀ s.mu_pos.ne'] at a
    exact u a
  have k:=Much.add t e
  refine ⟨b,ne,hb,ok,?_,?_⟩
  · exact Grow.trans_much (Grow.of_abs_le (by rw [abs_of_nonneg (div_nonneg (Params.home_nonneg _) z.on_n.1.le)];exact p.trans (le_abs_self _))) k
  · exact Grow.trans_much (Grow.of_abs_le (by rw [abs_of_nonneg (z.ht_nonneg _)];exact q.trans (le_abs_self _))) k
variable (r : (z.windowScope hs).Reads o)
include r
set_option synthInstance.maxSize 2048 in
private lemma ver_integral (h : z.OK A) (t : (pinMuch o.q.v (z.ht A) s.mu))
    (a : (z.windowScope hs).Tender o (z.bottled A)) (x : (z.X s).El o) :
    z.ver s A x = (z.windowScope hs).project (z.bottled A) x := by
  let u := s.mu + z.ht A
  have live := z.live hs.1
  have w : z.Width u := ⟨add_nonneg s.mu_pos.le (z.ht_nonneg _),
    ((Slot.mu35 hs.1).mono z.gaps_d.1.le).add
      (Grow.trans (Grow.of_abs_le (Much.abs_lt t).le) ((Slot.mu35 hs.1).mono z.gaps_d.1.le))⟩
  have e : (pinLE z.sharp.v s.mu u) := AlmostLE.of_le (le_add_of_nonneg_right (z.ht_nonneg _))
  have g : z.Pass s.mu u A := ⟨(z.windowScope hs).width,w,h,AlmostLE.refl _⟩
  have k : z.vx s.mu u A x = z.vx s.mu u 1 ((z.windowScope hs).project (z.bottled A) x) := by
    obtain ⟨M,m,l⟩ := z.bottled_track h
    rw [← m] at a ⊢
    apply (z.v u).val_inj.mp
    refine Eq.trans (z.vx_val g x) (Eq.trans ?_ (z.vx_val (live.mu.pass w e) _).symm)
    rw [z.track_one,act_id]
    exact (show _ from by rw [←l];exact (r.integral x a).symm)
  rw [← Hom.id_apply (X := z.X s) x, ← z.ev_self live,
    ← Hom.comp_apply, ← z.ev_vx live g, Hom.comp_apply,
    k,← Hom.comp_apply, z.ev_vx live (live.mu.pass w e), z.ver_one live,
    Hom.id_comp,z.ev_self live,Hom.id_apply,Hom.id_apply]
set_option synthInstance.maxSize 2048 in
lemma ver_project (t : (pinMuch o.q.v (z.price A) s.mu))
    (a : (z.windowScope hs).Tender o (z.bottled A)) (x : (z.X s).El o) :
    z.ver s A x = (z.windowScope hs).project (z.bottled A) x := by
  obtain ⟨b,n,w,c,h,g⟩ := z.submerge hs t
  have l : (pinMuch o.q.v (z.ht (z.scalar b)) s.mu) := by rw [z.ht_scalar_eq];exact h
  have md {x:Hy ℝ} (l:Much o.q.v x s.mu):z.d.Mod x:=
    Grow.trans (Grow.of_abs_le (Much.abs_lt l).le) ((Slot.mu35 hs.1).mono z.gaps_d.1.le)
  have k:z.Cheap (z.scalar b):=B35.down (md h) (z.price_nonneg _) (z.price_scalar w)
  have d := (z.windowScope hs).tender_scalar h
  have live := z.live hs.1
  apply (z.ver_scalar_bijective live k n).1
  rw [← Hom.comp_apply, ← z.ver_mul live k (md t),
    z.ver_integral hs r c g (by rw [bottled_mul]; exact d.mul a),
    z.ver_integral hs r (z.ok_scalar w) l d,
    bottled_mul, r.mul x d a]
set_option synthInstance.maxSize 2048 in
theorem dusk_ver (t : (pinMuch o.q.v (z.price A) s.mu))
    (a : (z.windowScope hs).Tender o (z.exposed A)) (x : (z.X s).El o) :
    (z.windowScope hs).dusk (z.ver s A x) = (z.windowScope hs).project (z.exposed A) ((z.windowScope hs).dusk x) := by
  rw [z.ver_project hs r t ((z.windowScope hs).tender_bottled a), bottled,
    r.mul x ((z.windowScope hs).tender_rise.mul a) (z.windowScope hs).tender_set, r.mul _ (z.windowScope hs).tender_rise a,
    ← (z.windowScope hs).dawn_hom, ← (z.windowScope hs).dusk_hom, HX.Obj.Iso.apply_symm_apply]
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
-- OAI.NumberTheory.EllipticRank.Oscillator.Bottle
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pinMuch
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Square Real
namespace Glaze
section
variable {I : Type} [Fintype I]
set_option synthInstance.maxSize 2048 in
private def Budget (A : Matrix I I ℝ) (u : ℝ) :=
  ∀ i, ∑ j, ‖A i j‖ ≤ exp u
set_option synthInstance.maxSize 2048 in
private theorem Budget.mul {A B : Matrix I I ℝ} {u v}
    (a : Budget A u) (b : Budget B v) :
    Budget (A*B) (u+v) := by
  intro i
  simp only [Matrix.mul_apply, exp_add]
  apply (Finset.sum_le_sum fun j _ => norm_sum_le ..).trans
  rw [Finset.sum_comm]
  simp only [norm_mul, ← Finset.mul_sum]
  apply (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (b j) (norm_nonneg _)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (a i) (exp_pos _).le
set_option synthInstance.maxSize 2048 in
private theorem Guard.budget {A : Matrix I I ℝ} {u} (a : Guard u A) :
    Budget A u :=
  fun i => (Finset.sum_le_sum fun _ _ => norm_weight _).trans (Guard.iff.mp a i)
set_option synthInstance.maxSize 2048 in
private theorem guard_int {M : Matrix I I ℤ} {u} (b : Budget (pushZ M) u) :
    Guard u (pushZ M) := by
  refine Guard.iff.mpr fun i => le_trans (Finset.sum_le_sum fun j _ => ?_) (b i)
  change weight (M i j : ℝ) ≤ _
  unfold weight
  split
  · exact norm_nonneg _
  · rename_i h
    have a : M i j ≠ 0 := by exact_mod_cast h
    refine max_le ?_ le_rfl
    rw [Real.norm_eq_abs]
    change 1 ≤ |(M i j : ℝ)|
    exact_mod_cast (Int.one_le_abs a)
end
variable {K L : Type} [Field K] [NumberField K] [Fintype L]
set_option synthInstance.maxSize 2048 in
private theorem budget_render (A : Matrix L L K) : Budget (render A) (1 + rowHt A) := by
  classical
  intro i
  simp only [Fintype.sum_prod_type, render, Matrix.of_apply]
  calc _ ≤ ∑ j, 2 * ‖i.2 (A i.1 j)‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          apply le_trans (Finset.sum_le_sum fun k _ => norm_add_le ..)
          rw [Finset.sum_add_distrib]
          simpa [apply_ite (‖·‖),two_mul] using
            (add_le_add) (Complex.abs_re_le_norm (i.2 (A i.1 j))) (Complex.abs_im_le_norm _)
       _ ≤ _ := by
          rw [← Finset.mul_sum,exp_add]
          exact mul_le_mul (by linarith [Real.add_one_le_exp (1:ℝ)]) (le_rowHt ..)
            (by positivity) (by positivity)
open Module
set_option synthInstance.maxSize 2048 in
theorem guard_bottle (k : Kit K) {A : Matrix L L K} (h : Integral A) :
    Guard (k.cost + log (finrank ℚ K) + (1 + rowHt A) +
      (k.cost + log (finrank ℚ K))) (back k * render A * forth k) := by
  have b := ((guard_back k).budget.mul (budget_render A)).mul (guard_forth k).budget
  obtain ⟨m,e,-⟩ := ruler_back k A h
  rw [← e] at b ⊢
  exact guard_int b
set_option synthInstance.maxSize 2048 in
theorem bottle_off (k : Kit K) (A : Matrix L L K) (i j : L × Arch K)
    (h : A i.1 j.1 = 0) :
    (back (L:=L) k * render A * forth (L:=L) k) i j = 0 := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases a : y.1 = j.1
  · apply mul_eq_zero_of_left
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases b : i.1 = x.1
    · simp [render,← b,a,h]
    · simp [back,tile,b]
  · rw [forth_off _ _ _ a,mul_zero]
end Glaze
namespace Square.Station
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open Params Classical NSA Growth HX Glaze
open NumberField
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
open NSA.ShelfModel Filter NF
private structure Gf41 (z:Station) (j:Stage) where
  K:Sample → StationField
  L:Sample → Type
  k:∀ i,Kit (K i).K
  a:Rep j z.k K
  b:Rep j z.L L
  c:Rep j z.kit k
  e:∀ i,Finite (L i)
variable {z:Station} {j:Stage}
private theorem fg41 (z:Station):∃ j,Nonempty (Gf41 z j):=by
  obtain ⟨j,K,L,a,b⟩:=pair_rep_hy z.k z.L
  obtain ⟨r,_,e⟩:=reindex_of_eventually ((rep_finite b).mp z.finite.out)
  obtain ⟨s,k,c⟩:=(rep_kits (a.reidx r)).exists_rep z.kit
  exact ⟨_,⟨⟨_,_,k,(a.reidx r).reidx s,(b.reidx r).reidx s,c,fun i => e (s i)⟩⟩⟩
private def Gf41.pull (q:Gf41 z j) (r:Reidx j):Gf41 z r.stage:=
  ⟨_,_,_,q.a.reidx r,q.b.reidx r,q.c.reidx r,fun i => q.e (r i)⟩
private abbrev Gf41.D (q:Gf41 z j) (i:Sample):=q.L i × Arch (q.K i).K
private abbrev Gf41.M (q:Gf41 z j) (i:Sample):=Matrix (q.L i) (q.L i) (q.K i).K
private theorem Gf41.coord (q:Gf41 z j):Rep j z.coords q.D:=rep_prod q.b (rep_arch q.a)
private theorem Gf41.mat (q:Gf41 z j):Rep j z.mat q.M:=rep_mat q.a q.b q.b
private abbrev Gf41.R (q:Gf41 z j) (i:Sample):=Matrix (q.D i) (q.D i) ℝ
private theorem Gf41.mul (q:Gf41 z j) {A B:z.realGrid} {X Y:∀ i,q.R i}
    (h:Rep j A X) (l:Rep j B Y) (e:∀ i,Finite (q.D i)):
    Rep j (A*B) (fun i => letI:=@Fintype.ofFinite _ (e i);X i*Y i):=
  rep_read _ _ _ _ _ _ _ (models_assumeProof _ _ _ _ _ _ (by exact e) (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.coord) h) l))
private lemma Gf41.fe (q:Gf41 z j) (i:Sample):Finite (q.D i):=by
  letI:=q.e i
  unfold Gf41.D
  infer_instance
open NSA.Lift
private lemma gd41 {I:NSA.Obj.{0}} {u:Hy ℝ} {A:gridAt ℝ I} {j:Stage}
    {D:Sample → Type} {x:Sample → ℝ} {a:∀ i,Matrix (D i) (D i) ℝ}
    (r:Rep j I D) (b:Rep j u x) (c:Rep j A a):
    Tr j (gridGuard u A) (fun i => Guard (x i) (a i)):=by
  unfold gridGuard
  exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r) b) c)
private lemma Gf41.sunset (q:Gf41 z j):Rep j z.sunset (fun i=>(forth (q.k i):q.R i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty q.a) q.b) q.c)
private lemma Gf41.sunrise (q:Gf41 z j):Rep j z.sunrise (fun i=>(back (q.k i):q.R i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty q.a) q.b) q.c)
private lemma Gf41.exp (q:Gf41 z j) {A:z.mat} {X:∀i,q.M i} (h:Rep j A X):
    Rep j (z.exposed A) (fun i=>render (X i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty q.b) q.a) h)
variable (z)
private lemma dglog41 : 0 ≤ hlog z.k.dg := by
  obtain ⟨j,⟨q⟩⟩:=fg41 z
  have e:=rep_map (fun K:StationField=>(Module.finrank ℚ K.K:ℝ)) q.a
  apply (ple (rep_std _ (0:ℝ)) (rep_map Real.log e)).mpr
  filter_upwards [(ple (rep_std _ (1:ℝ)) e).mp z.k.dg_ge] with i h
  exact Real.log_nonneg h
private lemma kitnn41:0≤z.k.kitCost z.kit:=by
  obtain ⟨j,⟨q⟩⟩:=fg41 z
  exact (ple (rep_std _ (0:ℝ)) (rep_kitCost q.a q.c)).mpr (.of_forall fun i=>(q.k i).nonneg)
namespace Scope
variable {z} (p : z.Scope) {o : Obs z.G}
private lemma big41 {z:Station}:Much z.sharp.v 1 (z.n:Hy ℝ):=by
  have t:= Much.abs_lt z.bounds.1
  rw [abs_one] at t
  exact Grow.trans_much (Grow.of_abs_le (by rw [abs_one,abs_pow]; exact one_le_pow₀ t.le)) z.bounds.2
private lemma small41 (p:z.Scope) (o:Obs z.G) {x:Hy ℝ} (h:z.u.Mod x):Much o.q.v x p.pay:=by
  intro l
  have m:z.sharp.Mod p.pay:=Grow.trans (Grow.change l (Scale.le_def.mp (o.le.trans z.sharp_ge)))
    (h.mono (z.ug35.trans z.sharp_ge))
  have e:=m.mul (p.bounds.2.2.mono z.sharp_ge)
  rw [pay,mul_inv_cancel_right₀ p.bounds.2.1.ne'] at e
  exact big41 (z:=z) e
end Scope
private lemma Gf41.bot {z:Station} (q:Gf41 z j) {A:z.mat} {X:∀i,q.M i} (h:Rep j A X):
    Rep j (z.bottled A) (fun i=>letI:=@Fintype.ofFinite _ (q.e i);back (q.k i)*render (X i)*forth (q.k i)):=by
  have u:=q.mul (q.mul q.sunrise (q.exp h) q.fe) q.sunset q.fe
  refine Eq.mp (congrArg (fun f:∀ i,q.R i=>Rep j (z.bottled A) f) ?_) u
  funext i
  letI:=@Fintype.ofFinite _ (q.e i)
  let b:Fintype (q.D i) → q.R i:=fun v=>by
    letI:=v
    exact back (q.k i)*render (X i)*forth (q.k i)
  exact congrArg b (Subsingleton.elim (@Fintype.ofFinite _ (q.fe i))
    (instFintypeProd (q.L i) (Arch (q.K i).K)))
private theorem se42 {z:Station} {j:Stage} {D:Sample → Type} (h:Rep j z.coords D)
    {M:z.realGrid} {A:∀ i, Matrix (D i) (D i) ℝ} (a:Rep j M A)
    {x y:z.coords} {X Y:∀ i,D i} (b:Rep j x X) (c:Rep j y Y) :
    Rep j (M x y) (fun i => A i (X i) (Y i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a) b) c)
set_option synthInstance.maxSize 2048 in
theorem bottled_off (A : z.mat) (i j)
    (h : A (ifst i) (ifst j) = 0) :
    z.bottled A i j = 0 := by
  obtain ⟨j0,⟨p⟩⟩:=fg41 z
  obtain ⟨r,X,a⟩:=p.coord.exists_rep i
  obtain ⟨s,Y,b⟩:=(p.pull r).coord.exists_rep j
  obtain ⟨t,U,c⟩:=((p.pull r).pull s).mat.exists_rep A
  let q:=((p.pull r).pull s).pull t
  have x:=(a.reidx s).reidx t
  have y:=b.reidx t
  have k:=(rep_entry q.a q.b q.b c (rep_ifst q.b (rep_arch q.a) x) (rep_ifst q.b (rep_arch q.a) y)).eq_iff (rep_fieldZero q.a)
  have e:=se42 q.coord (M:=z.bottled A) (q.bot c) x y
  apply (e.eq_iff (rep_std _ (0:ℝ))).mpr
  filter_upwards [k.mp h] with l hl
  letI:=@Fintype.ofFinite _ (q.e l)
  exact Glaze.bottle_off _ _ _ _ hl
set_option synthInstance.maxSize 2048 in
theorem scoped_bottled {A} (a : z.OK A) :
    z.Scoped (z.k.kitCost z.kit + hlog z.k.dg + (1 + NF.ht A) +
      (z.k.kitCost z.kit + hlog z.k.dg)) (z.bottled A) := by
  obtain ⟨j,⟨p⟩⟩:=fg41 z
  obtain ⟨r,X,c⟩:=p.mat.exists_rep A
  let q:=p.pull r
  have u:=pa (rep_kitCost q.a q.c) (rep_map Real.log (rep_map (fun K:StationField=>(Module.finrank ℚ K.K:ℝ)) q.a))
  apply (gd41 q.coord (pa (pa u (pa (rep_std _ (1:ℝ)) (rep_ht q.a q.b q.b c))) u) (q.bot c)).mpr
  filter_upwards [(rep_OK q.a q.b q.b c).mp a] with i f
  letI:=@Fintype.ofFinite _ (q.e i)
  exact Glaze.guard_bottle _ f
variable {z} (p : z.Scope) {o : Obs z.G}
set_option synthInstance.maxSize 2048 in
theorem Scope.tender_ok {A} (a : z.OK A) (h : (pinMuch o.q.v (z.ht A) p.w)) :
    p.Tender o (z.bottled A) := by
  have n:0≤NF.ht A:=by
    obtain ⟨j,⟨v⟩⟩:=fg41 z
    obtain ⟨r,X,e⟩:=v.mat.exists_rep A
    let q:=v.pull r
    apply (ple (rep_std _ (0:ℝ)) (rep_ht q.a q.b q.b e)).mpr
    filter_upwards with i
    letI:=q.e i
    exact rowHt_nonneg _
  have u:Much o.q.v (NF.ht A) p.pay:=by
    intro l
    apply h
    have d:=l.mul (Grow.refl (z.n:Hy ℝ)⁻¹)
    rw [pay,mul_comm (z.n:Hy ℝ),mul_inv_cancel_right₀ z.on_n.1.ne',←div_eq_mul_inv] at d
    exact d
  have nn:=add_nonneg z.kitnn41 z.dglog41
  have r:=Scope.small41 p o (z.fits.kit.add z.fits.log_dg)
  exact ⟨_,add_nonneg (add_nonneg nn (add_nonneg zero_le_one n)) nn,
    Much.add (Much.add r (Much.add (Scope.small41 _ _ z.u.mod_one) u)) r,z.scoped_bottled a⟩
end Square.Station
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Glaze.Flashbulb
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pinMuch
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX Glaze
namespace Scope
variable {z : Station} (p : z.Scope)
variable {o : Obs z.G} {A : z.realGrid} {p}
open HFinset
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow renaming of_abs_le → s25le, trans_much → s25tm, trans → s25tr
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much renaming add → s25add, abs_lt → s25lt
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
open NSA.Transfer.Prog
open NSA.Transfer NSA.ShelfModel NSA.Lift Filter Classical Params
private lemma guard43 {I:NSA.Obj.{0}} {u:Hy ℝ} {A:gridAt ℝ I} {j:Stage}
    {D:Sample → Type} {x:Sample → ℝ} {a:∀ i,Matrix (D i) (D i) ℝ}
    (r:Rep j I D) (b:Rep j u x) (c:Rep j A a):
    Tr j (gridGuard u A) (fun i => Guard (x i) (a i)):=by
  unfold gridGuard
  exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r) b) c)
private theorem sub43 (z:Station) {j:Stage} {D:Sample → Type} (h:Rep j z.coords D)
    {M N:z.realGrid} {A B:∀ i, Matrix (D i) (D i) ℝ} (a:Rep j M A) (b:Rep j N B) :
    Rep j (M-N) (fun i => A i - B i) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a) b)
private lemma snap43 (p:z.Scope) {j:Stage} {D:Sample→Type} (d:Rep j z.coords D)
    {N:Sample→ℕ} (r:Rep j p.radix N)
    {M:z.realGrid} {U:∀i,Matrix (D i) (D i) ℝ} (c:Rep j M U):
    Rep j (p.snap M) (fun i=>trim (N i) (U i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty d) r) c)
private theorem se43 {z:Station} {j:Stage} {D:Sample → Type} (h:Rep j z.coords D)
    {M:z.realGrid} {A:∀ i, Matrix (D i) (D i) ℝ} (a:Rep j M A)
    {x y:z.coords} {X Y:∀ i,D i} (b:Rep j x X) (c:Rep j y Y) :
    Rep j (M x y) (fun i => A i (X i) (Y i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a) b) c)
set_option synthInstance.maxSize 2048 in
lemma tender_scoped (p : z.Scope) {M} (h : z.Scoped 0 M) : p.Tender ⊤ M :=
  ⟨_,le_rfl,small38 p ⊤ z.u.mod_zero,h⟩
set_option synthInstance.maxSize 2048 in
lemma tender_shutter (p : z.Scope) (s) : p.Tender ⊤ (z.shutter s) :=
  p.tender_scoped (z.shutter_scoped _)
set_option synthInstance.maxSize 2048 in
lemma shutter_rank (p : z.Scope) (s) :
    (p.project (z.shutter s)).rank = z.G.res (share s) * z.G.res p.w := by
  have := z.coords_nonempty
  rw [← z.dim_V p.width]
  have l:Legal z.shutter:=by
    refine legal_fun fun J _ a=>?_
    exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty J) (legal_auto z.coords J)) a)
  refine Hom.rank_uniform (fun s => p.project (z.shutter s)) (legal_fun fun _ _ v=>p.project_legal.map (l.map v))
    (by rw [z.shutter_univ,p.project_one]) ?_ ?_ ?_ ?_ s
  · intro t
    rw [← p.project_mul (p.tender_shutter _) (p.tender_shutter _),z.shutter_idem]
  · intro s t h
    rw [← p.project_mul (p.tender_shutter _) (p.tender_shutter _),
      (z.shutter_disjoint _ _ h).1,p.project_zero]
  · intro s t h; rw [(z.shutter_disjoint _ _ h).2]
    apply Hom.ext;intro x; rw [Hom.add_apply]; exact p.readsTop.add x (p.tender_shutter _) (p.tender_shutter _)
  · intro s t e
    obtain ⟨F,G,f,g,h⟩ := z.shutter_exchange _ _ e
    refine ⟨p.project F,p.project G,?_⟩
    rw [h,p.project_mul (p.tender_scoped f) ((p.tender_shutter t).mul (p.tender_scoped g)),
      p.project_mul (p.tender_shutter _) (p.tender_scoped g)]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
theorem Reads.low (r : p.Reads o) (a : p.Tender o A)
    (s : HFinset z.coords) (hs : ∀ i j, i ∉ s → A i j = 0)
    (tiny : (pinMuch o.q.v ((HFinset.card s : (fixed ℝ))) (hcard z.coords : (fixed ℝ))))
    (x : (z.V p.w).El o) : p.project A x = 0 := by
  have e : LeAt o (p.project (z.shutter s)).range ⊥ := by
    rw [HX.Obj.Sub.leAt_iff_vanish,HX.Obj.Sub.leak_bot,← Hom.rank,p.shutter_rank]
    have hm: z.G.Mod (share s):=Scale.Mod.of_between z.G.mod_one (share_bounds s).1 (share_bounds s).2
    have m:z.G.Mod p.w:=p.readsTop
    rw [←Scale.res_mul hm m]
    have ts:o.q.Tiny (share s):=by
      intro h
      have d:=h.mul (Grow.refl (hcard z.coords:Hy ℝ))
      rw [one_mul,share] at d
      by_cases r:(hcard z.coords:Hy ℝ)=0
      · apply tiny
        rw [r]
        exact Grow.zero _
      rw [div_mul_cancel₀ _ r] at d
      exact tiny d
    have u:Much o.q.v (share s*p.w) o.unit.val:=by
      intro f
      apply ts
      have k:=(Grow.trans r f).mul (Grow.refl p.w⁻¹)
      rw [mul_inv_cancel₀ p.bounds.2.1.ne',mul_inv_cancel_right₀ p.bounds.2.1.ne'] at k
      exact k
    have i:Grow z.G.v 1 o.unit.val:=by
      have q:=(Grow.refl (g:=z.G.v) o.unit.val).mul (show Grow z.G.v o.unit.val⁻¹ 1 from (o.unit⁻¹).mod)
      rw [mul_inv_cancel₀ (show o.unit.val≠0 from (show 0<o.unit.val from o.pos).ne'),mul_one] at q
      exact q
    have d:Much o.q.v ((z.G.res (share s*p.w)).val-share s*p.w) o.unit.val:=
      fun h=>AlmostEq.symm (Scale.res_approx (hm.mul m)) (Grow.trans i (Grow.change h o.le))
    have q:=Much.add d u
    rwa [sub_add_cancel] at q
  have h := HX.Obj.Sub.mem_bot.mp <| e ((p.project (z.shutter s)).apply_mem_range (p.project A x))
  rwa [← r.mul x (p.tender_shutter s).coarsen a,z.shutter_fix s A hs] at h
set_option synthInstance.maxSize 2048 in
def Glow (u δ ε : (fixed ℝ)) {I : NSA.Obj.{0}}
    (k : (Arr z.coords I)) (A : z.realGrid) :=
  (Prog.readProp _ (fun ρ => Glaze.Lantern ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 (fun i => fun j => (ρ.1.2 i) = (ρ.1.2 j)) ρ.2) (Prog.push _ (fun ρ => Matrix (ρ.1.1.1.1.1.1.2 × (Arch (Square.StationField.K ρ.1.1.1.1.1.2))) (ρ.1.1.1.1.1.1.2 × (Arch (Square.StationField.K ρ.1.1.1.1.1.2))) ℝ) _ (Prog.push _ (fun ρ => (ρ.1.1.1.1.1.2 × (Arch (Square.StationField.K ρ.1.1.1.1.2))) → ρ.2) _ (Prog.push _ (fun ρ => Type) _ (Prog.push _ (fun ρ => ℝ) _ (Prog.push _ (fun ρ => ℝ) _ (Prog.push _ (fun ρ => ℝ) _ (Prog.push _ (fun ρ => Square.StationField) _ (Prog.push Unit (fun ρ => Type) _ Prog.empty ((Square.Params.toSettings (Square.Chassis.toParams (Square.Sheets.toChassis (Square.Plates.toSheets (Square.Trial.toPlates (Square.Factory.toTrial (Square.Station.toFactory z))))))).12)) ((Square.Params.toAmbient (Square.Chassis.toParams (Square.Sheets.toChassis (Square.Plates.toSheets (Square.Trial.toPlates (Square.Factory.toTrial (Square.Station.toFactory z))))))).1)) u) δ) ε) I) k) A))
private theorem lamp43 {D I:Type} [Fintype D] {u d e:ℝ} {N:ℕ} {k:D→I} {A:Matrix D D ℝ}
    (lamp:Lantern u d e (fun i j=>k i=k j) A) (rp:1≤(N:ℝ)) (zt:Real.log (N:ℝ)+e < -2):
    Guard u A ∧ ∃ (B U V:Matrix D D ℝ) (s:Finset D),
      Guard u B ∧ Guard u U ∧ Guard u V ∧
      (∀i j,k i≠k j→B i j=0) ∧ (∀i j,i∉s→V i j=0) ∧
      (s.card:ℝ)≤d*Nat.card D ∧ trim N (A-(B+U*V))=0:=by
  obtain ⟨a,B,U,V,s,b,y,v,m,f,t,g⟩:=lamp
  refine ⟨a,B,U,V,s,b,y,v,m,f,t, trim_zero fun i j => ?_⟩
  have l := Real.exp_lt_exp.mpr zt
  rw [Real.exp_add,Real.exp_log (by linarith),Real.exp_neg] at l
  have n := g i j
  rw [tsum_fintype] at n
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,←sub_sub]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left n (by positivity)) (l.trans_le (by
    rw [inv_eq_one_div]
    gcongr
    norm_num
    linarith [Real.add_one_le_exp 2]))
private lemma off43 {I:NSA.Obj.{0}} {k:Arr z.coords I} {j:Stage}
    {D T:Sample→Type} {K:∀i,D i→T i} {B:∀i, Matrix (D i) (D i) ℝ} {M:z.realGrid}
    (r:Rep j z.coords D) (v:Rep j I T) (l:Rep j k K) (b:Rep j M B):
    Tr j (∀ x y,k x≠k y→M x y=0) (fun i=>∀x y,K i x≠K i y→B i x y=0):=by
  refine tr_all _ _ _ _ r fun x p X hx=>tr_all _ _ _ _ (r.reidx p) fun y s Y hy=>?_
  have d:=(r.reidx p).reidx s
  have f:=(v.reidx p).reidx s
  have m:=(l.reidx p).reidx s
  exact tr_arrow _ _ _ _ (tr_not _ _ ((rep_ieval d f m (hx.reidx s)).eq_iff (rep_ieval d f m hy)))
    ((se43 d ((b.reidx p).reidx s) (hx.reidx s) hy).eq_iff (rep_std _ (0:ℝ)))
private lemma sparse43 {s:HFinset z.coords} {j:Stage} {D:Sample→Type}
    {S:∀i,Finset (D i)} {B:∀i, Matrix (D i) (D i) ℝ} {M:z.realGrid}
    (r:Rep j z.coords D) (l:Rep j s S) (b:Rep j M B):
    Tr j (∀ x y,x∉s→M x y=0) (fun i=>∀x y,x∉S i→B i x y=0):=by
  refine tr_all _ _ _ _ r fun x p X hx=>tr_all _ _ _ _ (r.reidx p) fun y q Y hy=>?_
  have d:=(r.reidx p).reidx q
  exact tr_arrow _ _ _ _ (tr_not _ _ (rep_mem d ((l.reidx p).reidx q) (hx.reidx q)))
    ((se43 d ((b.reidx p).reidx q) (hx.reidx q) hy).eq_iff (rep_std _ (0:ℝ)))
section
variable {u δ ε:Hy ℝ} {I:NSA.Obj.{0}} {k:Arr z.coords I}
private def Split43 (p:z.Scope) (k:Arr z.coords I) (A:z.realGrid) (u δ:Hy ℝ):Prop:=
      z.Scoped u A ∧ ∃ (B U V : z.realGrid) (s : HFinset z.coords),
      z.Scoped u B ∧ z.Scoped u U ∧ z.Scoped u V ∧
      (∀ i j, k i ≠ k j → B i j = 0) ∧
      (∀ i j, i ∉ s → V i j = 0) ∧
      (HFinset.card s : (fixed ℝ)) ≤ δ * hcard z.coords ∧
      p.snap (A - (B + U*V)) = 0
set_option maxHeartbeats 1000000 in
private lemma now43 {j:Stage} {T J:Sample→Type} {H D E:Sample→ℝ} {N:Sample→ℕ}
    {K:∀i,T i→J i} {M:∀i,Matrix (T i) (T i) ℝ}
    (v:NSA.Rep j z.coords T) (y:NSA.Rep j I J) (m:NSA.Rep j k K)
    (w:NSA.Rep j A M) (h:NSA.Rep j u H) (d:NSA.Rep j δ D) (n:NSA.Rep j p.radix N)
    (ok:∀t,Lantern (H t) (D t) (E t) (fun x y=>K t x=K t y) (M t) ∧
      Finite (T t) ∧ 1≤(N t:ℝ) ∧ Real.log (N t:ℝ)+E t< -2):Split43 p k A u δ:=by
  have ff:∀t,Finite (T t):=fun t=>(ok t).2.1
  letI ft:∀t,Fintype (T t):=fun t=>@Fintype.ofFinite _ (ff t)
  have full (t):=lamp43 (D:=T t) (k:=K t) (N:=N t) (ok t).1 (ok t).2.2.1 (ok t).2.2.2
  choose B U V S hz using fun t=>(full t).2
  obtain ⟨B',hB⟩:=(rep_gridAt (α:=ℝ) v).exists_represented B
  obtain ⟨U',hU⟩:=(rep_gridAt (α:=ℝ) v).exists_represented U
  obtain ⟨V',hV⟩:=(rep_gridAt (α:=ℝ) v).exists_represented V
  obtain ⟨S',hS⟩:=(rep_hFinset v).exists_represented S
  refine ⟨(guard43 v h w).mpr (.of_forall fun t=>(full t).1),B',U',V',S',
    (guard43 v h hB).mpr (.of_forall fun t=>(hz t).1),
    (guard43 v h hU).mpr (.of_forall fun t=>(hz t).2.1),
    (guard43 v h hV).mpr (.of_forall fun t=>(hz t).2.2.1),
    (off43 v y m hB).mpr (.of_forall fun t=>(hz t).2.2.2.1),
    (sparse43 v hS hV).mpr (.of_forall fun t=>(hz t).2.2.2.2.1),?_,?_⟩
  · exact (ple (phnat (α:=ℝ) (HFinset.rep_card v hS)) (pm d (phnat (rep_hcard v)))).mpr
      (.of_forall fun t=>(hz t).2.2.2.2.2.1)
  · have zero:NSA.Rep j (0:z.intGrid) (fun t=>(0:Matrix (T t) (T t) ℤ)):=
      rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty v)
    exact ((snap43 p v n (sub43 z v w (sa26 z v hB (sm26 z v ff hU hV)))).eq_iff zero).mpr
      (.of_forall fun t=>(hz t).2.2.2.2.2.2)

set_option maxHeartbeats 850000 in
private lemma atStage43 {j:Stage} {L J:Sample→Type} {F:Sample→StationField}
    {H D E:Sample→ℝ} {N:Sample→ℕ}
    {K:∀i,L i × Arch (F i).K→J i}
    {M:∀i,Matrix (L i × Arch (F i).K) (L i × Arch (F i).K) ℝ}
    (l:NSA.Rep j z.L L) (f:NSA.Rep j z.k F) (h:NSA.Rep j u H) (d:NSA.Rep j δ D)
    (g:NSA.Rep j ε E) (y:NSA.Rep j I J) (m:NSA.Rep j k K) (w:NSA.Rep j A M)
    (n:NSA.Rep j p.radix N) (lamp:Glow u δ ε k A) (zt:hlog p.radix+ε< -2):
    Split43 p k A u δ:=by
  have v:NSA.Rep j z.coords (fun i=>L i × Arch (F i).K):=rep_prod l (NF.rep_arch f)
  have tr:Tr j (Glow u δ ε k A) (fun t=>Lantern (H t) (D t) (E t)
      (fun x y=>K t x=K t y) (M t)):=by
    unfold Glow
    exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      models_empty l) f) h) d) g) y) m) w)
  have s:=phnat (α:=ℝ) n
  have ok:=(tr.mp lamp).and (((rep_finite v).mp (inferInstance:HFinite z.coords).out).and
    (((ple (po _) s).mp p.log_bounds.1).and
      ((plt (pa (rep_map Real.log s) g) (pn (rep_std j (2:ℝ)))).mp zt)))
  obtain ⟨r,_,e⟩:=reindex_of_eventually ok
  exact now43 (E:=fun i=>E (r i)) (v.reidx r) (y.reidx r) (m.reidx r)
    (w.reidx r) (h.reidx r) (d.reidx r) (n.reidx r) e
set_option maxHeartbeats 850000 in
private lemma split43 (lamp:Glow u δ ε k A) (zt:hlog p.radix+ε< -2):Split43 p k A u δ:=by
  obtain ⟨j,L,F,l,f⟩:=pair_rep_hy z.L z.k
  obtain ⟨r0,H,h⟩:=(rep_std j ℝ).exists_rep u
  obtain ⟨a,D,d⟩:=(rep_std r0.stage ℝ).exists_rep δ
  obtain ⟨b,E,g⟩:=(rep_std a.stage ℝ).exists_rep ε
  obtain ⟨c,J,y⟩:=(rep_std b.stage (Type 0)).exists_rep I
  have l:=(((l.reidx r0).reidx a).reidx b).reidx c
  have f:=(((f.reidx r0).reidx a).reidx b).reidx c
  have v:NSA.Rep c.stage z.coords (fun i=>L (r0 (a (b (c i))))×Arch (F (r0 (a (b (c i))))).K):=
    rep_prod l (NF.rep_arch f)
  obtain ⟨e,K,m⟩:=(rep_arr v y).exists_rep k
  obtain ⟨i,M,w⟩:=(rep_gridAt (α:=ℝ) (v.reidx e)).exists_rep A
  obtain ⟨j,N,n⟩:=(rep_std i.stage ℕ).exists_rep p.radix
  have l:=((l.reidx e).reidx i).reidx j
  have f:=((f.reidx e).reidx i).reidx j
  have h:=(((((h.reidx a).reidx b).reidx c).reidx e).reidx i).reidx j
  have d:=((((d.reidx b).reidx c).reidx e).reidx i).reidx j
  have g:=(((g.reidx c).reidx e).reidx i).reidx j
  have y:=((y.reidx e).reidx i).reidx j
  have m:=(m.reidx i).reidx j
  have w:=w.reidx j
  have v:=((v.reidx e).reidx i).reidx j
  exact atStage43 l f h d g y m w n lamp zt
private lemma cancel43 (A B:z.realGrid):A-B+B=A:=by
  obtain ⟨j,D,h⟩:=exists_rep_hy z.coords
  have x:=rep_gridAt (α:=ℝ) h
  obtain ⟨r,X,k⟩:=x.exists_rep A
  obtain ⟨s,Y,t⟩:=(x.reidx r).exists_rep B
  have d:=(h.reidx r).reidx s
  exact ((sa26 z d (sub43 z d (k.reidx s) t) t).eq_iff (k.reidx s)).mpr
    (.of_forall fun i=>sub_add_cancel (X (s i)) (Y i))
end
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
theorem Reads.align (r : p.Reads o)
    {u δ ε : (fixed ℝ)} (un : 0 ≤ u) (ut : (pinMuch o.q.v u p.pay))
    (dt : o.q.Tiny δ) (et : ε ≤ -(2 * p.pay))
    {I : NSA.Obj.{0}} {k : (Arr z.coords I)} (lamp : Glow u δ ε k A) :
    p.Tender o A ∧ ∃ B, p.Focused B ∧ (∀ i j, k i ≠ k j → B i j = 0) ∧
      ∀ x : (z.V p.w).El o, p.project A x = p.project B x := by
  obtain ⟨a,B,U,V,s,b,y,v,e,f,t,g⟩ :
      z.Scoped u A ∧ ∃ (B U V : z.realGrid) (s : HFinset z.coords),
      z.Scoped u B ∧ z.Scoped u U ∧ z.Scoped u V ∧
      (∀ i j, k i ≠ k j → B i j = 0) ∧
      (∀ i j, i ∉ s → V i j = 0) ∧
      (HFinset.card s : (fixed ℝ)) ≤ δ * hcard z.coords ∧
      p.snap (A - (B + U*V)) = 0 := by
    have zt : hlog p.radix + ε < -2 := by
      have q:Much o.q.v 3 p.pay:=by
        apply small38 p o
        simpa only [show (1:Hy ℝ)+1+1=3 by norm_num] using ((z.u.mod_one.add z.u.mod_one).add z.u.mod_one)
      have b:=Much.abs_lt q
      rw [abs_of_pos (mul_pos z.on_n.1 p.bounds.2.1),abs_of_pos (by norm_num:(0:Hy ℝ)<3)] at b
      linarith only [p.log_bounds.2.2,b,et]
    exact split43 lamp zt
  have a' : p.Tender o A := ⟨_,un,ut,a⟩
  have b' : p.Tender o B := ⟨_,un,ut,b⟩
  have u' : p.Tender o U := ⟨_,un,ut,y⟩
  have v' : p.Tender o V := ⟨_,un,ut,v⟩
  have nn : 0 ≤ (HFinset.card s : (fixed ℝ)) :=trop_hnatCast _
  have pc : 0 < (hcard z.coords : (fixed ℝ)) := by
    obtain ⟨j,D,l⟩:=exists_rep_hy z.coords
    apply (plt (pz _) (phnat (rep_hcard l))).mpr
    filter_upwards [(rep_finite l).mp (inferInstance:HFinite z.coords).out,
      (tr_nonempty _ _ l).mp z.coords_nonempty] with t ft ne
    letI:=ft
    letI:=ne
    exact Nat.cast_pos.mpr Nat.card_pos
  have ts:Much o.q.v (HFinset.card s:Hy ℝ) (hcard z.coords:Hy ℝ):=by
    intro j
    apply dt
    have l:=j.trans (Grow.of_abs_le ((abs_of_nonneg nn).le.trans (t.trans (le_abs_self _))))
    have d:=l.mul (Grow.refl (hcard z.coords:Hy ℝ)⁻¹)
    rw [mul_inv_cancel₀ pc.ne',mul_inv_cancel_right₀ pc.ne'] at d
    exact d
  refine ⟨a',B,b'.focused,e,fun x => ?_⟩
  have uv := u'.mul v'
  have w := b'.add uv
  have d := a'.sub w
  have null : p.project (A - (B + U*V)) x = 0 :=
    r.project_eq d (by simp [g,z.strut_zero,raise]; erw [Zone.val_zero (z.v p.w)]; simp)
  have q := r.add x d w
  rwa [cancel43 A (B+U*V), null, zero_add, r.add x b' uv,
    r.mul x u' v', r.low v' s f ts, Hom.apply_zero, add_zero] at q
end Scope
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
-- OAI.NumberTheory.RankCircuits.Glaze.Scene
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pinMuch
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Glaze
variable (z : Archive)
set_option synthInstance.maxSize 2048 in
def walk : z.High.Aut := z.High.move z.High z.scope.dusk.symm rfl
variable {I : NSA.Obj.{0}}
set_option synthInstance.maxSize 2048 in
def Projected (k : z.main.coords → I) (x : z.High.Pt) :=
  ∀ M : z.realGrid, z.Focused M → (∀ i j, k i ≠ k j → M i j = 0) →
    x.leak (z.projector M) x = 0
set_option synthInstance.maxSize 2048 in
theorem walk_fixed {k : z.main.coords → I} {x : z.High.Pt}
    (h : z.Projected k x) (lane : ∀ i j, ifst i = ifst j → k i = k j) :
    z.walk x = x := by
  have e : x.leak z.scope.dusk.hom x = 0 :=
    h _ (z.scope.tender_set (o := ⊤)).focused fun i j u =>
      z.main.sunset_off i j fun g => u (lane _ _ g)
  rw [Arena.Obj.leak_eq_owe _ (by rfl)] at e
  have g : z.High.move z.High z.scope.dusk rfl x = x :=
    Arena.Pt.eq_of_le_of_tr_ge (by simpa using e) (by simp)
  simpa [walk,Arena.Obj.move_symm] using
    (congrArg z.walk g).symm
set_option synthInstance.maxSize 2048 in
lemma scope_read : z.scope.Reads z.High.obs := by
  change (Grow gS.v hiSlot.mu z.High.unit.val)
  rw [z.unit_High]
  have m:=(Slot.mu35 z.main_slots.1).mono z.main.ug35
  have i:=(Slot.miMu37 z.main_slots).mono z.main.ug35
  have q:=Scale.res_approx m
  have g:Growth.Grow z.main.G.v 1 hiSlot.mu:=by
    have h:=(Grow.refl hiSlot.mu).mul i
    rwa [mul_inv_cancel₀ hiSlot.mu_pos.ne',mul_one] at h
  by_contra h
  have r:pinMuch gS.v (z.main.G.res hiSlot.mu).val hiSlot.mu:=h
  have v:pinMuch gS.v (hiSlot.mu-(z.main.G.res hiSlot.mu).val) hiSlot.mu:=
    fun l=>q (Grow.trans g (Grow.change l z.High.obs.le))
  have e:=Much.add v r
  rw [sub_add_cancel] at e
  exact e (Grow.refl _)
variable {A : z.main.mat}
set_option synthInstance.maxSize 2048 in
theorem walk_leak (x y : z.High.Pt)
    (t : (pinMuch gS.v (z.main.price A) hiSlot.mu)) (a : z.scope.Tender z.High.obs (z.main.exposed A)) :
    (z.walk x).leak (z.main.ver hiSlot A) (z.walk y) =
    x.leak (z.projector (z.main.exposed A)) y := by
  rw [walk,Arena.Obj.leak_move,Arena.Obj.leak_move_right,HX.Obj.Iso.symm_symm]
  refine x.leak_congr_obs y fun i => ?_
  rw [Hom.comp_apply,Hom.comp_apply,
    z.main.dusk_ver z.main_slots z.scope_read t a, HX.Obj.Iso.apply_symm_apply]
  rfl
open Station.Scope in
set_option synthInstance.maxSize 2048 in
theorem walk_glow {k : (Arr z.main.coords I)} {x : z.High.Pt}
    (h : z.Projected k x) (t : (pinMuch gS.v (z.main.price A) hiSlot.mu))
    {u δ ε : (fixed ℝ)} (un : 0 ≤ u) (ut : (pinMuch gS.v u z.scope.pay))
    (dt : gS.Tiny δ) (et : ε ≤ -(2 * z.scope.pay))
    (lamp : Glow u δ ε k (z.main.exposed A)) :
    (z.walk x).leak (z.main.ver hiSlot A) (z.walk x) = 0 := by
  obtain ⟨a,B,b,g,e⟩ := z.scope_read.align un ut dt et lamp
  rw [z.walk_leak x x t a, ← h B b g]
  exact x.leak_congr_obs x e
end OAI.NumberTheory.RankCircuits.Archive
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- OAI.NumberTheory.EllipticRank.Rebase.Slit
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
namespace Span
variable {z: Plates true} [Rooted z] (b: Span z)
set_option synthInstance.maxSize 2048 in
def rx (x): Trace (z.V x) (b.sheets.V x) :=
  stitch (z.restrict b.U x) (b.sheets.den_le x)
set_option synthInstance.maxSize 2048 in
def rf₂ (x p): Trace (z.V₂ x p) (b.sheets.V₂ x p) :=
  stitch (z.bind₂ b.U p x) (b.sheets.den₂_le p x)
set_option synthInstance.maxSize 2048 in
def rf (x p): Trace (z.Vy x p) (b.sheets.Vy x p) :=
  ((b.rf₂ x p).on (z.film x p) (b.sheets.film x p)).off (z.slice x p) (b.sheets.slice x p)
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 450000 in
theorem legal_rx: Legal b.rx := by
  refine legal_fun fun I _ x => ?_
  have y := b.sheets.legal_V.map x
  have t := (z.toSheets.legal_restrict.map (legal_all b.U I)).app x
  have ny := Obj.legal_num.map y
  have dy := Obj.legal_den.map y
  exact ((((legal_stitch.map (z.toSheets.legal_V.map x)).app ny).app dy).app t).app (plot_proof _)
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 450000 in
theorem legal_rf₂: Legal b.rf₂ := by
  refine legal_fun fun _ _ u => plot_fun fun I r _ v => ?_
  have x := u.reindex r
  have y := (b.sheets.legal_V₂.map x).app v
  have z₂ := (z.toSheets.legal_V₂.map x).app v
  have t := ((z.legal_bind₂.map (legal_all b.U I)).app v).app x
  have ny := Obj.legal_num.map y
  have dy := Obj.legal_den.map y
  exact ((((legal_stitch.map z₂).app ny).app dy).app
    t).app (plot_proof _)
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 450000 in
private theorem plotOnOff {G : Scale} {κ : Sig G} {C : HX G κ} {I : Probe}
    {X Y U V : I → C.Obj} {S : ∀ i, (X i).Sub} {T : ∀ i, (Y i).Sub}
    {r : ∀ i, Trace (X i) (Y i)} {f : ∀ i, HX.Hom (S i).obj (U i)}
    {g : ∀ i, HX.Hom (T i).obj (V i)} (x : Plot X) (y : Plot Y)
    (u : Plot U) (v : Plot V) (s : Plot S) (t : Plot T) (a : Plot r)
    (l : Plot f) (m : Plot g) :
    Plot (fun i => ((r i).on (S i) (T i)).off (f i) (g i)) := by
  have q := ((((Trace.legal_on.map x).app y).app a).app s).app t
  have e := (Sub.legal_obj.map x).app s
  have e' := (Sub.legal_obj.map y).app t
  exact ((((((Trace.legal_off.map e).app u).app e').app v).app q).app l).app m
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 450000 in
theorem legal_rf: Legal b.rf := by
  refine legal_fun fun _ _ u => plot_fun fun I r _ v => ?_
  have x := u.reindex r
  have q := (z.toSheets.legal_V₂.map x).app v
  have w := (b.sheets.legal_V₂.map x).app v
  have a := (z.toSheets.legal_film.map x).app v
  have c := (b.sheets.legal_film.map x).app v
  have j := (z.toSheets.legal_Vy.map x).app v
  have k := (b.sheets.legal_Vy.map x).app v
  have d := (b.legal_rf₂.map x).app v
  have l := (z.toSheets.legal_slice.map x).app v
  have m := (b.sheets.legal_slice.map x).app v
  exact plotOnOff q w j k a c d l m
variable {x} (hx: z.Slim x)
include hx
theorem ax: Anchor (b.rx x) (z.restrict b.L x) (z.restrict b.U x):= by
  apply Anchor.mk_stitch
  · rw [z.zone_restrict,z.zone_restrict]
    change _=_ ⊓ b.L
    rw [inf_comm _ b.L,← inf_assoc,inf_eq_left.mpr b.le]
  · rw [z.zone_restrict]
    change b.U ⊓ z.v (min z.ledge (max 0 x)) ⊔ b.L=_ ⊔ b.L
    rw [max_eq_right hx.1,min_eq_right hx.2]
theorem fx: Frames (b.rx x) (z.restrict b.L x) (z.restrict b.U x) :=
  (b.ax hx).frames
variable {p} (hp: z.Has p)
include hp
set_option synthInstance.maxSize 2048 in
theorem af₂: Anchor (b.rf₂ x p) (z.bind₂ b.L p x) (z.bind₂ b.U p x):= by
  have a:= b.ax hx
  have u: z.height (z.restrict b.U x).zone=0:= by
    rw [z.zone_restrict]
    exact z.Q.ht_zero_inf b.syncU.ht (z.ht_v _)
  apply Anchor.mk_stitch
  · rw [Plates.bind₂,Plates.bind₂,z.zone_onDouble,z.zone_onDouble,a.lo]
    exact z.Q.red_inf u b.syncL.ht hp
  · change z.red₂ p (b.sheets.v x)=_
    rw [Plates.bind₂,z.zone_onDouble,a.hi]
    exact z.Q.red_sup u b.syncL.ht hp
theorem ff₂: Frames (b.rf₂ x p) (z.bind₂ b.L p x) (z.bind₂ b.U p x) :=
  (b.af₂ hx hp).frames
theorem slice :
    Frames (b.rf x p) (z.bind b.L p x) (z.bind b.U p x) ∧
    Ported (b.rf₂ x p) (b.rf x p) (z.slice x p) (b.sheets.slice x p):= by
  have v:= z.free_V₂_dim hp x
  have u:= b.syncU.free_bind₂ hp (z.slim_width hx)
  have h:= b.ff₂ hx hp
  exact h.drip_frames (z.wrap_slice ..) (wrap_crop z.B_pos.le _) v u
    (h.roll_down (u.inf_rollIm v _))
theorem ff: Frames (b.rf x p) (z.bind b.L p x) (z.bind b.U p x) :=
  (b.slice hx hp).1
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- OAI.NumberTheory.EllipticRank.Apex.ACT.Cloning
-- OAI.NumberTheory.RankCircuits.Momentum
-- OAI.NumberTheory.RankCircuits.Pas.Cockpit.Land
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze.Landing
open NSA Growth Square HX Pas
variable {z : Archive} {s : Slot} {p : HPrime} {m : Mode}
variable (d : Landing z s p m)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
lemma flies {A} (ha : z.main.OkLocal A) (d : Landing z s p m) :
    z.main.Flies s p m m A :=
  z.main.flies_coherent (p:=p) (m:=m) (n:=m) (A:=A) ha
    (Still.coherent (s:=z.main) (p:=p) (test_still (E:=z.E) d.test) A) le_rfl le_rfl s
set_option synthInstance.maxSize 2048 in
def deck (d : Landing z s p m) : Deck z p (z.main.Y s p m) where
  spin := z.main.fly s p m m
  legal := (((z.main.legal_fly.app (legal_all s)).app (legal_all p)).app (legal_all m)).app (legal_all m)
  test := d.test
  spin_one := z.main.fly_one d.slot d.prime d.mode.valid
  spin_add ha hb := z.main.fly_add d.slot d.prime d.mode.valid d.mode.valid
    (d.flies ha) (d.flies hb)
  spin_mul ha hb := z.main.fly_mul d.slot d.prime d.mode.valid d.mode.valid d.mode.valid
    (d.flies ha) (d.flies hb)
set_option synthInstance.maxSize 2048 in
lemma spin (A) : d.deck.spin A = z.main.fly s p m m A := rfl
set_option synthInstance.maxSize 2048 in
lemma depth (e) : d.deck.depth e = z.main.powY s p m e := rfl
set_option synthInstance.maxSize 2048 in
theorem legal_deck : Legal (@deck z) := by
  refine legal_fun fun _ _ s=>plot_fun fun _ r _ p=>plot_fun fun _ t _ m=>plot_fun fun _ u _ _=>?_
  have v:=((z.main.legal_fly.map (((s.reindex r).reindex t).reindex u)).app
    ((p.reindex t).reindex u)).app (m.reindex u)
  exact v.app (m.reindex u)
set_option synthInstance.maxSize 2048 in
lemma wind (T : Torch z) {u : Swarm z} (hu : Cooled p u) :
    d.deck.wind T u = T.hot s p m u := by
  apply Obj.Iso.hom_injective
  rw [Deck.wind_hom T d.deck hu, T.hot_hom d hu]
  rfl
set_option synthInstance.maxSize 2048 in
lemma link_res {t : Slot} (ht : t ≤ s) (e : Landing z t p m) :
    d.deck.Link e.deck (z.main.resY s t p m) :=
  fun _ ha => z.main.resY_fly d.slot ht d.prime d.mode.valid d.mode.valid (d.flies ha)
set_option synthInstance.maxSize 2048 in
lemma link_rad (a) :
    d.deck.Link d.deck (z.main.radY s p m a) :=
  fun _ ha => z.main.radY_fly d.slot d.prime d.mode.valid d.mode.valid (d.flies ha) a
set_option synthInstance.maxSize 2048 in
def vlDeck (d : Landing z s p m) (e : (fixed ℕ)) :
    Deck z p (z.main.powY s p m e).range.quo :=
  d.deck.quo _ (d.deck.link_depth e).closed_range
set_option synthInstance.maxSize 2048 in
theorem legal_vlDeck : Legal (@vlDeck z) := by
  refine legal_fun fun _ _ s=>plot_fun fun _ r _ p=>plot_fun fun _ t _ m=>plot_fun fun _ u _ a=>
    plot_fun fun _ v _ e=>?_
  have i:=(((s.reindex r).reindex t).reindex u).reindex v
  have j:=((p.reindex t).reindex u).reindex v
  have l:=(m.reindex u).reindex v
  have y:=((z.main.legal_Y.map i).app j).app l
  have h:=(((z.main.legal_powY.map i).app j).app l).app e
  have k:=(((legal_deck.map i).app j).app l).app (a.reindex v)
  exact ((((Deck.legal_quo.map j).app y).app k).app (((Hom.legal_range.map y).app y).app h)).app (plot_proof _)
set_option synthInstance.maxSize 2048 in
lemma link_vl (e) :
    d.deck.Link (d.vlDeck e) (z.main.powY s p m e).range.proj :=
  d.deck.link_quo ..
set_option synthInstance.maxSize 2048 in
lemma vl_depth (e) : (d.vlDeck e).depth e = 0 := by
  apply right_epi (z.main.powY s p m e).range.proj_surjective
  rw [← (d.link_vl e).depth e,d.depth]
  apply Hom.ext; intro x
  simp only [Hom.comp_apply,Hom.zero_apply]
  rw [← Hom.mem_ker,Obj.Sub.proj_ker]
  exact Hom.mem_range.mpr ⟨_,rfl⟩
end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Landing
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- OAI.NumberTheory.RankCircuits.Por.Determine
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open MeasurableSpace Set Filter Topology
private def events : Set (Set Phase) := {s | ∃ f, PL f ∧ s = f ⁻¹' Iic 0}
private lemma pi : IsPiSystem events := by
  rintro _ ⟨f,p,rfl⟩ _ ⟨g,q,rfl⟩ _
  exact ⟨_,p.sup q,Set.ext fun _ => by simp⟩
private lemma gen : (inferInstance : MeasurableSpace Phase) = generateFrom events := by
  have meas {f} (p : PL f) : Measurable[generateFrom events] f :=
    measurable_of_Iic fun t =>
      measurableSet_generateFrom ⟨_,p.sub (PL.const t),by ext; simp⟩
  apply le_antisymm
  · intro _ h
    exact ((meas PL.first).prodMk (meas PL.second)) h
  · apply generateFrom_le
    rintro _ ⟨f,p,rfl⟩
    exact p.cont.measurable measurableSet_Iic
private def test (f : Label) (n : ℕ) : Label := fun z => max 0 (min 1 (1-n*f z))
private lemma test_pl {f} (p : PL f) (n : ℕ) : PL (test f n) :=
  (PL.const _).sup ((PL.const _).inf ((PL.const _).sub (p.scale _)))
private lemma test_bound (f : Label) n z : test f n z ∈ Icc 0 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
private lemma test_point (f : Label) z :
    Tendsto (fun n => test f n z) atTop (𝓝 ((f ⁻¹' Iic 0).indicator (fun _ => 1) z)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases le_or_gt (f z) 0 with h|h
  · rw [indicator_of_mem (show z ∈ f ⁻¹' Iic 0 from h)]
    filter_upwards with n
    have k := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h
    unfold test
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  · rw [indicator_of_notMem (show z ∉ f ⁻¹' Iic 0 from h.not_ge)]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/f z))]
      with n hn
    have k := (div_le_iff₀ h).mp hn
    exact (max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr k))).symm
variable (μ ν : Measure Phase) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
private lemma test_lim {f} (p : PL f) :
    Tendsto (fun n => ∫ z, test f n z ∂μ) atTop (𝓝 (μ.real (f ⁻¹' Iic 0))) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => 1)
    (fun n => (test_pl p n).cont.aestronglyMeasurable)
    (integrable_const _)
    (fun n => .of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (test_bound f n z).1]
      exact (test_bound f n z).2)
    (.of_forall (test_point f))
  rwa [integral_indicator (p.cont.measurable measurableSet_Iic),
    setIntegral_const,smul_eq_mul,mul_one] at h
lemma determine (cmp : ∀ f, PL f → (∀ z, f z ∈ Icc 0 1) →
    ∫ z, f z ∂μ ≤ ∫ z, f z ∂ν) : μ = ν := by
  refine ext_of_generate_finite _ gen pi ?_ (by simp)
  rintro _ ⟨f,p,rfl⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply tendsto_nhds_unique (test_lim μ p)
  refine (test_lim ν p).congr (fun n => le_antisymm ?_ (cmp _ (test_pl p n) (test_bound f n)))
  have i (r : Measure Phase) [IsProbabilityMeasure r] : Integrable (test f n) r :=
    Integrable.of_bound (test_pl p n).cont.aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (test_bound f n z).1]
      exact (test_bound f n z).2)
  have s := cmp _ ((PL.const 1).sub (test_pl p n)) (fun z =>
    ⟨sub_nonneg.mpr (test_bound f n z).2,sub_le_self _ (test_bound f n z).1⟩)
  rw [integral_sub (integrable_const _) (i μ),integral_sub (integrable_const _) (i ν)] at s
  simp at s
  linarith
end OAI.NumberTheory.RankCircuits.Por
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- OAI.NumberTheory.RankCircuits.Assembly.Lift
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
open MeasureTheory Window
def stretch (d : ℝ) (n : ℤ) : Set ℝ := Set.Ioc (n*d) (n*d+d)
lemma stretch_unique {d : ℝ} (hd : 0 < d) (x : ℝ) : ∃! n, x ∈ stretch d n := by
  have e (n : ℤ) :
      x - n • d ∈ Set.Ioc 0 (0+d) ↔ x ∈ stretch d n := by
    simp only [stretch,Set.mem_Ioc,zsmul_eq_mul]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  simp_rw [← e]
  exact existsUnique_sub_zsmul_mem_Ioc hd x 0
lemma disjoint_stretch {d : ℝ} (hd : 0 < d) : Pairwise (Function.onFun Disjoint (stretch d)) :=
  fun _ _ h => Set.disjoint_left.mpr fun {x} hi hj => h ((stretch_unique hd x).unique hi hj)
namespace Shell
variable {d θ : ℝ} (S : Shell d θ)
def piece (n : ℤ) := S.μ.map (railShift (n*d) (n*θ))
private lemma marg (n : ℤ) :
    MeasurePreserving (fun z => (z.1,z.2.1)) (S.piece n)
      ((volume.restrict (stretch d n)).prod gauss) := by
  constructor
  · fun_prop
  have p := (measurePreserving_add_right volume (n*d)).restrict_preimage
    (s:=stretch d n) measurableSet_Ioc
  rw [show (· + n*d) ⁻¹' stretch d n = Set.Ioc 0 d by
    ext x; simp only [stretch,Set.mem_preimage,Set.mem_Ioc]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith] at p
  rw [piece,Measure.map_map (by fun_prop) (measurable_railShift _ _)]
  exact ((p.prod (MeasurePreserving.id gauss)).comp (S.law n)).map_eq
def rail (hd : 0 < d) : Rail d θ where
  μ := Measure.sum S.piece
  marginal := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_sum (by fun_prop)]
    simp_rw [(S.marg _).map_eq]
    have u : ⋃ n, stretch d n = Set.univ :=
      Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr (stretch_unique hd x).exists)
    rw [← Measure.prod_sum_left,← Measure.restrict_iUnion (disjoint_stretch hd) (fun _ => measurableSet_Ioc),
      u,Measure.restrict_univ]
  invariant := by
    refine ⟨measurable_railShift _ _, ?_⟩
    have e (n) : (S.piece n).map (railShift d θ) = S.piece (n+1) := by
      unfold piece
      rw [Measure.map_map (measurable_railShift _ _) (measurable_railShift _ _)]
      congr 1
      ext z <;> simp [railShift,add_mul,rot_rot,add_comm,add_left_comm]
    rw [Measure.map_sum (measurable_railShift _ _).aemeasurable]
    simp_rw [e]
    ext t ht
    rw [Measure.sum_apply _ ht, Measure.sum_apply _ ht]
    exact (Equiv.addRight (1:ℤ)).tsum_eq (fun i => S.piece i t)
lemma piece_strip (hd : 0 < d) (n : ℤ) {I : Set ℝ} (hi : MeasurableSet I)
    (h : I ⊆ stretch d n) :
    (S.piece n).restrict (Prod.fst ⁻¹' I) = (S.rail hd).strip I := by
  have : IsFiniteMeasure (S.piece n) := by unfold piece; infer_instance
  refine Measure.eq_of_le_of_measure_univ_eq
    (Measure.restrict_mono_measure (Measure.le_sum _ _) _) ?_
  have hf : MeasurePreserving Prod.fst (S.piece n) (volume.restrict (stretch d n)) :=
    let q := measurePreserving_fst.comp (S.marg n)
    q
  rw [Rail.strip_univ _ hi,Measure.restrict_apply_univ,
    hf.measure_preimage hi.nullMeasurableSet, Measure.restrict_apply hi,
    Set.inter_eq_left.mpr h]
end Shell
namespace Dust
variable {I : Type*} {d θ : ℝ} (B : Dust I d θ)
theorem rail_dominates (hd : 0 < d)
    {S : Shell d θ} (hS : B.Blended S)
    (n : ℤ) (a b : ℝ)
    (hsub : Set.Ioc a b ⊆ stretch d n)
    (f : RailPoint → ℝ) (hf : Continuous f)
    {C : ℝ} (hc : ∀ z, z.1 ∈ Set.Ioo a b → |f z| ≤ C)
    (A : I → ℝ) {K : ℝ} (hA : ∀ i, 0 ≤ A i ∧ A i ≤ K)
    (h : ∀ i, B.pos i + n*d ∈ Set.Ioo a b →
      B.sample (f ∘ railShift (n*d) (n*θ)) i ≤ A i) :
    ∫ z, f z ∂(S.rail hd).strip (Set.Ioc a b) ≤ B.avg.eval A := by
  have e : (S.rail hd).strip (Set.Ioc a b) = (S.rail hd).strip (Set.Ioo a b) := by
    apply Measure.restrict_congr_set
    exact (S.rail hd).fst.quasiMeasurePreserving.preimage_ae_eq Ioo_ae_eq_Ioc.symm
  let T := railShift (n*d) (n*θ)
  have hp : MeasurePreserving T S.μ (S.piece n) := ⟨measurable_railShift _ _,rfl⟩
  have hm := hp.restrict_preimage (measurable_fst (measurableSet_Ioo (a:=a) (b:=b)))
  have v (x : ℝ) :
      x + n*d ∈ Set.Ioo a b ↔ x ∈ Set.Ioo (a-n*d) (b-n*d) := by
    simp only [Set.mem_Ioo,sub_lt_iff_lt_add,lt_sub_iff_add_lt]
  rw [show T ⁻¹' (Prod.fst ⁻¹' Set.Ioo a b) =
    (Prod.fst ⁻¹' Set.Ioo (a-n*d) (b-n*d)) by ext; exact v _,
    S.piece_strip hd n measurableSet_Ioo (Set.Ioo_subset_Ioc_self.trans hsub)] at hm
  rw [e, ← int_map hm f hf.aestronglyMeasurable]
  refine B.dominates hS _ _ _ (hf.comp (continuous_railShift _ _))
    (fun z hz => hc _ ((v _).mpr hz)) A hA (fun i hi => h i ((v _).mpr hi))
end Dust
end OAI.NumberTheory.RankCircuits.Assembly
end
end
end
