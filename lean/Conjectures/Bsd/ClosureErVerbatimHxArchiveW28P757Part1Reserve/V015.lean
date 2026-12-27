import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28P757Part1Reserve.V014

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

-- OAI.NumberTheory.RankCircuits.Flags.Line
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open HMeasure Growth Tally

namespace Mesh

def ticks (e a b: ℝ):= Finset.Ioc ⌊a/e⌋ ⌊b/e⌋

variable {e a b: ℝ} (p: 0 < e)

include p in
theorem mem {i: ℤ}: i ∈ ticks e a b ↔ a < i*e ∧ i*e ≤ b:= by
  rw [ticks,Finset.mem_Ioc,Int.floor_lt,Int.le_floor,div_lt_iff₀ p,le_div_iff₀ p]

def measure (p: 0 < e) (a b: ℝ): FMeasure ℝ :=
  ((FMeasure.count (ticks e a b)).density (fun _ => e) (fun _ _ => p.le)).map (fun i => i*e)

theorem measure_supp {t} (ht: t ∈ (measure p a b).supp): a < t ∧ t ≤ b:= by
  contrapose! ht
  rw [FMeasure.mem_supp_iff,not_not,FMeasure.weight,measure,FMeasure.eval_map,
    FMeasure.eval_density,FMeasure.eval_count]
  exact Finset.sum_eq_zero fun i hi => by
    rw [ite_eq_right ?_, mul_zero]
    rintro rfl
    obtain ⟨x, y⟩:= (mem p).mp hi
    exact (ht x).not_ge y

theorem measure_card_le: ((measure p a b).supp.card: ℝ) * e ≤ (measure p a b).mass:= by
  simp only [measure,FMeasure.mass_map,FMeasure.mass_density,FMeasure.eval_count,
    Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ p.le
  norm_cast
  refine le_trans (Finset.card_le_card (t:= (ticks e a b).image (fun i: ℤ => i*e)) ?_)
    Finset.card_image_le
  intro t ht
  contrapose! ht
  rw [FMeasure.mem_supp_iff,not_not,FMeasure.weight,FMeasure.eval_map,
    FMeasure.eval_density,FMeasure.eval_count]
  exact Finset.sum_eq_zero fun i hi => by
    rw [ite_eq_right (fun h => ht (Finset.mem_image.mpr ⟨i,hi,Eq.symm h⟩)),mul_zero]

theorem floor_bounds (p: 0 < e) (x: ℝ) :
    (⌊x/e⌋: ℝ)*e ≤ x ∧ x < ((⌊x/e⌋: ℝ)+1)*e :=
  ⟨(le_div_iff₀ p).mp (Int.floor_le _), (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)⟩

theorem measure_mass :
    |(measure p a b).mass - max (b-a) 0| ≤ e:= by
  simp only [measure,FMeasure.mass_map,FMeasure.mass_density,FMeasure.eval_count,
    Finset.sum_const,nsmul_eq_mul,ticks,Int.card_Ioc]
  obtain ⟨ha,ha'⟩:= floor_bounds p a
  obtain ⟨hb,hb'⟩:= floor_bounds p b
  by_cases h: ⌊a/e⌋ ≤ ⌊b/e⌋
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h), Int.cast_sub]
    rcases le_total a b with k|k
    · rw [max_eq_left (sub_nonneg.mpr k)]
      apply abs_le.mpr; constructor <;> linarith
    · rw [max_eq_right (sub_nonpos.mpr k)]
      have hq : (⌊a/e⌋:ℝ) ≤ (⌊b/e⌋:ℝ) := by exact_mod_cast h
      apply abs_le.mpr; constructor <;> linarith [mul_nonneg (sub_nonneg.mpr hq) p.le]
  · have k: b ≤ a:= le_of_not_ge fun z => h (Int.floor_mono (div_le_div_of_nonneg_right z p.le))
    rw [Int.toNat_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)), max_eq_right (sub_nonpos.mpr k)]
    simpa using p.le

theorem measure_restrict {c d: ℝ} (h: c ≤ a) (k: b ≤ d) (f) :
    (measure p a b).eval f =
      (measure p c d).eval (fun x => if a < x ∧ x ≤ b then f x else 0):= by
  have z: (ticks e c d).filter (fun i: ℤ => a < i*e ∧ i*e ≤ b) = ticks e a b:= by
    ext i
    rw [Finset.mem_filter,mem p,mem p,and_iff_right_iff_imp]
    exact fun ⟨x,y⟩ => ⟨h.trans_lt x,y.trans k⟩
  simp [measure,mul_ite,← Finset.sum_filter,z]

theorem measure_id :
    ∃ x, |x - (a+b)/2| ≤ e ∧
      (measure p a b).eval (fun t => t) = (measure p a b).mass * x:= by
  let m:= ⌊a/e⌋ + ⌊b/e⌋ + 1
  let x:= (m: ℝ) * e / 2
  refine ⟨x, ?_, ?_⟩
  · obtain ⟨ha,ha'⟩:= floor_bounds p a
    obtain ⟨hb,hb'⟩:= floor_bounds p b
    unfold x m
    push_cast
    apply abs_le.mpr; constructor <;> linarith
  rw [← FMeasure.eval_const]
  simp only [measure,FMeasure.eval_map,FMeasure.eval_density,FMeasure.eval_count]
  have k: ∀ i ∈ ticks e a b, m - i ∈ ticks e a b:= by
    simp only [ticks,Finset.mem_Ioc]
    intros; omega
  have h: ∑ i ∈ ticks e a b, e * (i * e) =
      ∑ i ∈ ticks e a b, e * ((↑(m-i): ℝ) * e) :=
    Finset.sum_nbij' (m - ·) (m - ·) k k (by simp) (by simp) (by simp)
  have z: (∑ i ∈ ticks e a b, e * (i * e)) + (∑ i ∈ ticks e a b, e * ((↑(m-i): ℝ) * e)) =
      2 * (∑ _ ∈ ticks e a b, e*x):= by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold x
    push_cast
    ring
  rw [← h,two_mul] at z
  linarith only [z]

end Mesh

namespace Scale
variable {G: Scale}

open ShelfModel Transfer Transfer.Prog Filter

abbrev BoxArgs:= (_: (_: (_: PUnit.{1}) × ℝ) × ℝ) × ℝ

def tickMeasure {e: fixed Real} (p: 0 < e) (a b: fixed Real): HMeasure (fixed Real) :=
  Prog.read {z: BoxArgs // 0 < z.1.1.2} (fun _ => FMeasure ℝ)
    (fun z => Mesh.measure z.2 z.1.1.2 z.1.2)
    (assumeProof BoxArgs (fun z => 0 < z.1.1.2) (0 < e)
      (push _ _ (fixed ℝ) (push _ _ (fixed ℝ) (push _ _ (fixed ℝ) empty e) a) b) p)
    (HMeasure (fixed ℝ)) (by
      obtain ⟨j,X,Y,x,y⟩:= pair_rep_hy a b
      obtain ⟨r,E,d⟩:= (rep_std j ℝ).exists_rep e
      obtain ⟨q,_,h⟩:= reindex_of_eventually ((plt (pz _) d).mp p)
      exact fits _ _ _ _ _ _ (models_assumeProof BoxArgs (fun z => 0 < z.1.1.2) (0 < e)
        _ p _ h (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
          (models_push _ _ _ _ _ _ _ models_empty (d.reidx q)) ((x.reidx r).reidx q))
          ((y.reidx r).reidx q))) (rep_hMeasure (rep_std _ ℝ)))

def mesh (_: Scale):= horizonH⁻¹

theorem mesh_spec (G: Scale): 0 < G.mesh ∧ G.Tiny G.mesh:= by
  refine ⟨inv_pos.mpr horizon_inf.1,fun h => G.below ?_⟩
  simpa only [mesh,inv_inv] using Grow.inv_bounded h

def line (G: Scale) (a b: fixed Real) (_: G.Mod a) (_: G.Mod b) :=
  tickMeasure G.mesh_spec.1 a b

theorem legal_line: Legal (line G) :=
  legal_fun fun _ _ ha => plot_fun fun _ s _ hb => plot_fun fun _ r _ _ =>
    plot_fun fun P q _ _ => plot_read _ _ _ (plot_assumeProof _ _
      (plot_push _ _ (plot_push _ _ (legal_auto _ P) (((ha.reindex s).reindex r).reindex q))
        ((hb.reindex r).reindex q)))

variable {a b c d: fixed Real}

set_option maxHeartbeats 1000000 in
theorem repLine {j: Stage} {E X Y: Sample → ℝ}
    (e: Rep j G.mesh E) (x: Rep j a X) (y: Rep j b Y) (pos: ∀ i, 0 < E i) (ma mb) :
    Rep j (G.line a b ma mb) (fun i => Mesh.measure (pos i) (X i) (Y i)) :=
  by
    unfold line tickMeasure
    exact rep_read {z: BoxArgs // 0 < z.1.1.2} (fun _ => FMeasure ℝ)
      (fun z => Mesh.measure z.2 z.1.1.2 z.1.2)
      (assumeProof BoxArgs (fun z => 0 < z.1.1.2) (0 < G.mesh)
        (push _ _ (fixed ℝ) (push _ _ (fixed ℝ) (push _ _ (fixed ℝ) empty G.mesh) a) b)
        G.mesh_spec.1) (HMeasure (fixed ℝ)) _
      (fun i => ⟨⟨⟨⟨PUnit.unit,E i⟩,X i⟩,Y i⟩,pos i⟩)
      (models_assumeProof BoxArgs (fun z => 0 < z.1.1.2) (0 < G.mesh)
        _ G.mesh_spec.1 (fun i => ⟨⟨⟨PUnit.unit,E i⟩,X i⟩,Y i⟩) pos
        (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
          (models_push _ _ _ _ _ _ _ models_empty e) x) y))

theorem repsLine (G: Scale) (a b: fixed ℝ) :
    ∃ j, ∃ E X Y: Sample → ℝ, Rep j G.mesh E ∧ Rep j a X ∧ Rep j b Y ∧ ∀ i, 0 < E i:= by
  obtain ⟨j,X,Y,x,y⟩:= pair_rep_hy a b
  obtain ⟨r,E,d⟩:= (rep_std j ℝ).exists_rep G.mesh
  obtain ⟨q,_,h⟩:= reindex_of_eventually ((plt (pz _) d).mp G.mesh_spec.1)
  exact ⟨_,_,_,_,d.reidx q,(x.reidx r).reidx q,(y.reidx r).reidx q,h⟩

theorem line_supp {ma mb} {t} (h: t ∈ supp (G.line a b ma mb)): a < t ∧ t ≤ b:= by
  obtain ⟨j,E,X,Y,e,x,y,p⟩:= repsLine G a b
  obtain ⟨r,T,k⟩:= (rep_std j ℝ).exists_rep t
  have u:= rep_supp (rep_std _ ℝ) (repLine e x y p ma mb)
  apply (tr_and _ _ _ _ (plt (x.reidx r) k) (ple k (y.reidx r))).mpr
  exact ((HFinset.rep_mem (rep_std _ ℝ) (u.reidx r) k).mp h).mono
    fun _ q => Mesh.measure_supp _ q

theorem meshNear {x y: Hy ℝ} (h: |x-y| ≤ G.mesh): AlmostEq G.v x y :=
  (Grow.of_abs_le (h.trans (le_abs_self _))).trans_much G.mesh_spec.2

theorem line_mass_approx (ma mb) :
    AlmostEq G.v (mass (G.line a b ma mb)) (max (b-a) 0):= by
  obtain ⟨j,E,X,Y,e,x,y,p⟩:= repsLine G a b
  apply meshNear
  rw [internal_abs]
  apply (ple (Lift.rep_map (fun v: ℝ => |v|) (ps (rep_mass (rep_std _ ℝ)
    (repLine e x y p ma mb)) (pmax (ps y x) (pz _)))) e).mpr
  exact Eventually.of_forall fun _ => Mesh.measure_mass _

instance (ma mb): G.ModMass (G.line a b ma mb) :=
  ⟨(line_mass_approx ma mb).bounded ((mb.sub ma).max G.mod_zero)⟩

instance (ma mb): SlimSupport (G.line a b ma mb):= by
  rw [slim_iff]
  have u: (HFinset.card (supp (G.line a b ma mb)): fixed Real) * horizonH⁻¹ ≤ mass (G.line a b ma mb):= by
    obtain ⟨j,E,X,Y,e,x,y,p⟩:= repsLine G a b
    have m:= repLine e x y p ma mb
    apply (ple (pm (phnat (HFinset.rep_card (rep_std _ ℝ) (rep_supp (rep_std _ ℝ) m))) e)
      (rep_mass (rep_std _ ℝ) m)).mpr
    exact Eventually.of_forall fun _ => Mesh.measure_card_le _
  have k: Grow horizonH G.v 1 :=
    Grow.base_of_le (le_of_not_ge fun z => G.below (Grow.base_of_le z))
  have b:= Grow.change (G.mod_mass (G.line a b ma mb)) k
  have v:= b.mul (Grow.base_of_le (le_rfl: |horizonH| ≤ |horizonH|))
  rw [one_mul] at v
  apply (HMeasure.boundedCard (trop_hnatCast _) _).trans v
  rwa [← div_le_iff₀ horizon_inf.1,div_eq_mul_inv]

theorem res_line_mass (ma mb) :
    G.res (mass (G.line a b ma mb)) = max (G.res b-G.res a) 0:= by
  rw [(res_eq_iff (G.mod_mass _) ((mb.sub ma).max G.mod_zero)).mpr (line_mass_approx ma mb),
    res_max (mb.sub ma) G.mod_zero,res_sub mb ma,res_zero]


theorem branchRep {j: Stage} {P: Prop} {p: Sample → Prop}
    [Decidable P] [∀ i, Decidable (p i)] {g: fixed ℝ} {F: Sample → ℝ}
    (a: Tr j P p) (b: Rep j g F) :
    Rep j (if P then g else 0) (fun i => if p i then F i else 0):= by
  obtain ⟨x,h⟩:= (rep_std j ℝ).exists_represented (fun i => if p i then F i else 0)
  by_cases w: P
  · have k:= (b.eq_iff h).mpr ((a.mp w).mono fun _ e => (if_pos e).symm)
    rwa [if_pos w,k]
  · have k:= ((pz j).eq_iff h).mpr (((tr_not _ _ a).mp w).mono fun _ e => (if_neg e).symm)
    rwa [if_neg w,k]

set_option maxHeartbeats 1600000 in
theorem line_restrict_eval (ma mb mc md) (h: c ≤ a) (k: b ≤ d)
    (g: Arr (fixed ℝ) (fixed ℝ)) :
    heval (G.line a b ma mb) g = heval (G.line c d mc md)
      (fun t => if a < t ∧ t ≤ b then g t else 0):= by
  obtain ⟨j,E,A,B,e,x,y,p⟩:= repsLine G a b
  obtain ⟨r,C,u⟩:= (rep_std j ℝ).exists_rep c
  obtain ⟨s,D,v⟩:= (rep_std r.stage ℝ).exists_rep d
  obtain ⟨z,F,w⟩:= (rep_arr (rep_std s.stage ℝ) (rep_std _ ℝ)).exists_rep g
  have M:= ((repLine e x y p ma mb).reidx r).reidx s
  have N:= repLine ((e.reidx r).reidx s) (u.reidx s) v (fun i => p (r (s i))) mc md
  have X:= ((x.reidx r).reidx s).reidx z
  have Y:= ((y.reidx r).reidx s).reidx z
  rw [heval_arr]
  apply ((rep_eval (rep_std _ ℝ) (M.reidx z) w).eq_iff
    (rep_heval (rep_std _ ℝ) (N.reidx z) (fun t => if a < t ∧ t ≤ b then g t else 0)
      (fun i t => if A (r (s (z i))) < t ∧ t ≤ B (r (s (z i))) then F i t else 0)
      (fun _ q _ l => branchRep (tr_and _ _ _ _ (plt (X.reidx q) l)
        (ple l (Y.reidx q))) (rep_ieval (rep_std _ ℝ) (rep_std _ ℝ) (w.reidx q) l)))).mpr
  filter_upwards [(ple ((u.reidx s).reidx z) X).mp h,(ple Y (v.reidx z)).mp k] with i a b
  exact Mesh.measure_restrict _ a b _

theorem reval_line_restrict (ma mb mc md) (h: c ≤ a) (k: b ≤ d)
    {f: (fixed Real) → G.R} (lf: Legal f) :
    reval (G.line a b ma mb) f =
      reval (G.line c d mc md) (fun t => if a < t ∧ t ≤ b then f t else 0):= by
  obtain ⟨g,e⟩:= lf.approxRes_on (G.line a b ma mb + G.line c d mc md)
  have w:= reval_approx_on (G.line a b ma mb) (legal_ieval_const g)
    (fun i hi => e i (by rw [supp_add]; exact HFinset.mem_union.mpr (.inl hi)))
  rw [line_restrict_eval ma mb mc md h k] at w
  have z:= reval_approx_on (G.line c d mc md)
    (g:= fun t => if a < t ∧ t ≤ b then g t else 0)
    (f:= fun t => if a < t ∧ t ≤ b then f t else 0)
    (legal_fun fun _ _ m => plot_ite ((legal_and.map
      (legal_truth.map (Lift.plot_map₂ (· < ·: ℝ → ℝ → Prop) (legal_auto a _) m))).app
      (legal_truth.map (Lift.plot_map₂ (· ≤ ·: ℝ → ℝ → Prop) m (legal_auto b _))))
      ((legal_ieval_const g).map m) (legal_auto 0 _))
    (by
      intro t ht
      split
      · exact e _ (by rw [supp_add]; exact HFinset.mem_union.mpr (.inr ht))
      · exact AlmostEq.refl _)
  exact R.eq_iff.mpr (w.symm.trans z)

theorem reval_line_const (ma mb) (x: G.R) :
    reval (G.line a b ma mb) (fun _ => x) = max (G.res b-G.res a) 0 * x :=
  by rw [reval_const (G.line a b ma mb) x,res_line_mass]

theorem reval_line_id (ma mb) :
    reval (G.line a b ma mb) G.res =
      max (G.res b-G.res a) 0 * ((G.res a + G.res b)/2):= by
  have z: ∀ t ∈ supp (G.line a b ma mb),G.Mod t:= by
    intro t e
    obtain ⟨l,r⟩:= line_supp e
    exact (Grow.of_abs_le (show |t| ≤ |(max |a| |b|)| from
      (abs_le.mpr ⟨by linarith [le_max_left |a| |b|,neg_le_abs a],
        by linarith [le_max_right |a| |b|,le_abs_self b]⟩).trans (le_abs_self _))).trans
          (ma.abs.max mb.abs)
  rw [reval_res_on _ (g:= fun t => t) (legal_fun fun _ _ k => k) z]
  obtain ⟨x,h,k⟩: ∃ x, |x - (a+b)/2| ≤ G.mesh ∧
      heval (G.line a b ma mb) (fun t => t) = mass (G.line a b ma mb) * x:= by
    obtain ⟨j,E,A,B,e,u,v,p⟩:= repsLine G a b
    have m:= repLine e u v p ma mb
    have d:= rep_mass (rep_std _ ℝ) m
    have y:= rep_heval (rep_std _ ℝ) m (fun t => t) (fun _ t => t) (fun _ _ _ l => l)
    apply (tr_ex _ _ (fun x => |x - (a+b)/2| ≤ G.mesh ∧
      heval (G.line a b ma mb) (fun t => t) = mass (G.line a b ma mb) * x)
      (fun i x => |x - (A i+B i)/2| ≤ E i ∧
        (Mesh.measure (p i) (A i) (B i)).eval (fun t => t) =
        (Mesh.measure (p i) (A i) (B i)).mass * x) (rep_std j ℝ) (by
          intro x r X q
          rw [internal_abs]
          exact tr_and _ _ _ _ (ple (Lift.rep_map (fun t: ℝ => |t|)
            (ps q (pd ((pa u v).reidx r) (rep_std _ (2:ℝ))))) (e.reidx r))
            (tr_eq _ _ _ _ _ _ (y.reidx r) (pm (d.reidx r) q)))).mpr
    exact Eventually.of_forall fun _ => Mesh.measure_id _
  have nt: ¬ G.Tiny 2:= fun k => k (Grow.of_abs_le (by norm_num))
  have mt: G.Mod 2:= G.mod_std 2
  have md: G.Mod ((a+b)/2):= by
    rw [div_eq_mul_inv]
    exact (ma.add mb).mul (mod_inv_of_nontiny nt)
  have hx:= (meshNear h).bounded md
  have e: G.res x = (G.res a + G.res b)/2:= by
    rw [(res_eq_iff hx md).mpr (meshNear h), res_div (ma.add mb) mt nt,res_add ma mb,res_ofNat]
  rw [k,res_mul (G.mod_mass _) hx,res_line_mass,e]

end Scale
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Flags.Piece
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open Tally Growth
variable {G: Scale}

def VanishesOutside (f: (fixed Real) → G.R) (a b: (fixed Real)): Prop :=
  ∀ t, ¬(a < t ∧ t ≤ b) → f t = 0

structure Piece (G: Scale) where
  val: (fixed Real) → G.R
  lv: Legal val
  support: ∃ b, G.Mod b ∧ VanishesOutside val (-b) b

namespace Piece

universe u

def On (F: Piece G) (a b: (fixed Real)):= VanishesOutside F.val a b

instance: CoeFun (Piece G) (fun _ => (fixed Real) → G.R):= ⟨val⟩

theorem ext {F H: Piece G} (e: ∀ t, F t = H t): F = H:= by
  cases F; cases H; congr; exact funext e

def Rep (p: ((fixed Real) → G.R) × (fixed Real)) (F: Piece G): Prop :=
  p.1 = F.val ∧ G.Mod p.2 ∧ F.On (-p.2) p.2

abbrev space :=
  let t:= internalSpace Dyn.{0}
  ((t.hom t.witness).prod t).witness

instance: Law (Piece G) space:= Law.present Rep

variable {F H: Piece G} {a b c d: (fixed Real)}

theorem On.mono (h: F.On a b) (l: c ≤ a) (u: b ≤ d): F.On c d :=
  fun _ r => h _ fun ⟨x,y⟩ => r ⟨l.trans_lt x,y.trans u⟩

instance: AllLegal (Piece G):= by
  constructor; intro F
  obtain ⟨b,m,s⟩:= F.support
  have l:= F.lv
  exact legal_present (R:= Rep) (a:= (F.val,b)) (fun i => plot_pair (F.lv i) (legal_auto b i)) ⟨rfl,m,s⟩

set_option maxHeartbeats 950000 in
theorem legal_iff {I: Obj} [Testable I] (x: I → Piece G) :
    Legal x ↔ Legal (fun i => (x i).val) ∧ ∃ b, G.Mod b ∧ ∀ i, (x i).On (-b) b:= by
  refine (legal_family_present_iff (fun _ => Rep) x).trans ?_
  constructor
  · rintro ⟨p,lp,r⟩
    obtain ⟨b,m,_,h⟩:= Legal.exists_mod_bound (f:= fun i => (p i).2) (legal_fun fun _ _ h => plot_snd (lp.map h))
      (fun i => (r i).2.1)
    rw [← funext fun i => (r i).1]
    exact ⟨legal_fun fun _ _ h => plot_fst (lp.map h),b,m,fun i =>
      (r i).2.2.mono (neg_le_neg (le_of_abs_le (h i))) (le_of_abs_le (h i))⟩
  · rintro ⟨l,b,m,s⟩
    exact ⟨fun i => ((x i).val,b),legal_fun fun _ _ h => plot_pair (l.map h) (legal_auto b _),fun _ => ⟨rfl,m,s _⟩⟩

theorem legal_val: Legal (@val G):= by
  refine legal_fun fun I x hx => ?_
  exact plot_iff_legal.mpr ((legal_iff x).mp hx.asLegal).1

def make (f: (fixed Real) → G.R) (lf: Legal f) (a b) (ma: G.Mod a) (mb: G.Mod b)
    (s: VanishesOutside f a b): Piece G :=
  ⟨f,lf,max (-a) b,ma.neg.max mb,fun _ r => s _ fun h =>
    r ⟨(neg_le.mp (le_max_left _ _)).trans_lt h.1,h.2.trans (le_max_right ..)⟩⟩

theorem legal_make: Legal (@make G):= by
  refine legal_fun fun _ f₀ hf₀ => plot_fun fun _ R1 z₀ hz₀ =>
    plot_fun fun _ R2 a₀ ha₀ => plot_fun fun _ R3 b₀ hb₀ =>
    plot_fun fun _ R4 ma₀ hma₀ => plot_fun fun _ R5 mb₀ hmb₀ =>
    plot_fun fun I R6 s₀ hs₀ => ?_
  let f:= fun j: I => f₀ (R1 (R2 (R3 (R4 (R5 (R6 j))))))
  have hf:= ((((((hf₀.reindex R1).reindex R2).reindex R3).reindex R4).reindex R5).reindex R6)
  let a:= fun j: I => a₀ (R3 (R4 (R5 (R6 j))))
  have ha:= ((((ha₀.reindex R3).reindex R4).reindex R5).reindex R6)
  let b:= fun j: I => b₀ (R4 (R5 (R6 j)))
  have hb:= (((hb₀.reindex R4).reindex R5).reindex R6)
  let ma:= fun j: I => ma₀ (R5 (R6 j))
  let mb:= fun j: I => mb₀ (R6 j)
  let s:= fun j: I => s₀ j
  refine plot_iff_legal.mpr (legal_family_present (fun _ => Rep) _
    (fun i => (f i,max (-a i) (b i))) (Plot.asLegal (plot_pair hf
      (Lift.plot_map₂ (max: ℝ → ℝ → ℝ) (Lift.plot_map (Neg.neg: ℝ → ℝ) ha) hb))) ?_)
  exact fun i => ⟨rfl,(ma i).neg.max (mb i),fun t r => s i t fun h =>
    r ⟨(neg_le.mp (le_max_left _ _)).trans_lt h.1,h.2.trans (le_max_right ..)⟩⟩

def integral (F: Piece G): G.R :=
  let b:= F.support.choose
  let mb:= F.support.choose_spec.1
  reval (G.line (-b) b mb.neg mb) F

private theorem up (ma mb mc md) (s: F.On a b) (l: c ≤ a) (u: b ≤ d) :
    reval (G.line a b ma mb) F = reval (G.line c d mc md) F:= by
  rw [Scale.reval_line_restrict _ _ mc md l u F.lv]
  congr 1
  funext t; split
  · rfl
  · exact (s _ (by assumption)).symm

theorem integral_eq (ma mb) (s: F.On a b) :
    F.integral = reval (G.line a b ma mb) F:= by
  unfold integral
  let u:= F.support.choose
  have mu: G.Mod u:= F.support.choose_spec.1
  rw [up ma mb (mu.neg.min ma) (mu.max mb) s (min_le_right ..) (le_max_right ..)]
  exact up _ _ _ _ F.support.choose_spec.2 (min_le_left ..) (le_max_left ..)

theorem legal_integral: Legal (@integral G):= by
  suffices h: ∀ (I: Probe) (x: Obj.El ↑I → Piece G), Plot x → Plot fun i => integral (x i) from fun I => plot_fun fun J r x a => h J x ‹Plot x›
  refine fun I x hx => (?_: Plot fun i => integral (x i))
  obtain ⟨_,b,m,s⟩:= (legal_iff x).mp hx.asLegal
  rw [funext fun i => integral_eq m.neg m (s i)]
  exact plot_reval (legal_auto (fixed ℝ) I) (legal_auto (Scale.line G (-b) b (Scale.Mod.neg m) m) I)
          (Plot.app (‹Legal fun i => (x i).val› I) (plot_id I))

theorem common (F H: Piece G) :
    ∃ b, G.Mod b ∧ F.On (-b) b ∧ H.On (-b) b :=
  let ⟨_,f,s⟩:= F.support
  let ⟨_,h,t⟩:= H.support
  ⟨_,f.max h,On.mono s (neg_le_neg (le_max_left ..)) (le_max_left ..),On.mono t (neg_le_neg (le_max_right ..)) (le_max_right ..)⟩

theorem integral_le (h: ∀ t, F t ≤ H t): F.integral ≤ H.integral:= by
  obtain ⟨_,m,s,t⟩:= common F H
  rw [integral_eq m.neg m s,integral_eq m.neg m t]
  exact reval_mono _ F.lv H.lv h

open HMeasure
section
variable {I: Obj.{u}}
variable (μ: HMeasure I) [G.ModMass μ] [SlimSupport μ] (x: I → Piece G) (lx: Legal x)

include lx in
omit [G.ModMass μ] in
theorem support_on_supp: ∃ b, G.Mod b ∧ ∀ i ∈ supp μ, (x i).On (-b) b:= by
  have: Testable (SupportObj μ):= SlimSupport.test
  obtain ⟨_,b,n,s⟩:= (legal_iff (fun i: SupportObj μ => x (ival i))).mp (legal_subfun lx)
  exact ⟨b,n,fun i hi => by simpa only [ival_isub] using s (isub i (HFinset.mem_pred.mpr hi))⟩

include lx in
theorem vanish_mix (s: ∀ i ∈ supp μ, (x i).On a b) :
    VanishesOutside (fun t => reval μ (fun i => x i t)) a b:= by
  intro t r
  simpa using reval_congr μ (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (legal_val J) (Plot.app (lx J) ‹Plot x_1›)) (legal_auto t J)) (by exact fun I_1 => plot_fun fun J r x a => legal_auto 0 J) (fun i hi =>
    s i hi t r)

def mix (lx: Legal x): Piece G where
  val t:= reval μ (fun i => x i t)
  lv:= by exact fun I_1 => plot_fun fun J r x_1 a => plot_reval (legal_auto I J) (legal_auto μ J) (plot_fun fun J_1 r x_2 a => Plot.app (Plot.app (legal_val J_1) (Plot.app (lx J_1) ‹Plot x_2›)) (Plot.app (Plot.asLegal ‹Plot x_1› J_1)
    (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
  support :=
    let ⟨b,m,s⟩:= support_on_supp μ x lx
    ⟨b,m,vanish_mix μ x lx s⟩

theorem mix_on (s: ∀ i ∈ supp μ, (x i).On a b) :
    (mix μ x lx).On a b:= vanish_mix μ x lx s

theorem integral_mix :
    (mix μ x lx).integral = reval μ (fun i => (x i).integral):= by
  obtain ⟨b,m,s⟩:= support_on_supp μ x lx
  rw [integral_eq m.neg m (mix_on μ x lx s)]
  exact (reval_comm _ μ (f:= fun t i => x i t) (by exact fun I_1 => plot_fun fun J r x_1 a => plot_fun fun J_1 r x_2 a => Plot.app (Plot.app (legal_val J_1) (Plot.app (lx J_1) ‹Plot x_2›)) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app
    (legal_ieval_const r J_1) (plot_id J_1))))).trans
    (reval_congr _ (by exact fun I_1 => plot_fun fun J r x_1 a => plot_reval (legal_auto (fixed ℝ) J) (legal_auto (Scale.line G (-b) b (Scale.Mod.neg m) m) J) (plot_fun fun J_1 r x_2 a => Plot.app (Plot.app (legal_val J_1) (Plot.app
       (lx J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_2›)) (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (legal_integral J) (Plot.app (lx J) ‹Plot x_1›)) (fun i hi =>
      (integral_eq m.neg m (s i hi)).symm))

end

private theorem support2 {I: Probe} {K: I → Obj} [∀ i, Testable (K i)]
    (x: ∀ i, K i → Piece G) (lK: Legal K) (lx: Legal x) :
    ∃ b, G.Mod b ∧ ∀ i j, (x i j).On (-b) b:= by
  obtain ⟨K,rfl⟩:= lK.internal
  obtain ⟨_,b,n,s⟩:= (legal_iff (fun p: ISigma K => x (ISigma.fst p) (ISigma.snd p))).mp
    (legal_fun fun J _ a => (lx.map (Transfer.Prog.plot_read _ _ _
      (Transfer.Prog.plot_push _ _ (legal_auto _ J) a))).app
        (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ J) a)))

  exact ⟨b,n,fun i j => by rw [← ISigma.apply_mk x i j]; exact s _⟩

theorem legal_mix: Legal (@mix G):= by
  suffices h: ∀ (I: Probe) (x: Obj.El ↑I → Obj), Plot x → ∀ (x_1: (i: Obj.El ↑I) → Obj.El (HMeasure (x i))), Plot x_1 → ∀ (x_2: ∀ (i: Obj.El ↑I), Scale.ModMass G (x_1 i)), Plot x_2 → ∀ (x_3: ∀ (i: Obj.El ↑I), SlimSupport
    (x_1 i)), Plot x_3 → ∀ (x_4: (i: Obj.El ↑I) → Obj.El (x i) → Piece G), Plot x_4 → ∀ (x_5: ∀ (i: Obj.El ↑I), Legal (x_4 i)), Plot x_5 → Plot fun i => mix (x_1 i) (x_4 i) (x_5 i) from fun I => plot_fun fun J r x a => plot_fun
    fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun fun J_5 r_4 x_5 a => h J_5 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))) (Plot.reindex
    (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) r_4) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))) (Plot.reindex (Plot.reindex (Plot.reindex
    (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) r_4) (fun j => x_2 (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3) r_4) (fun j => x_3 (ieval r_3 (ieval r_4 j))) (Plot.reindex
    (Plot.reindex ‹Plot x_3› r_3) r_4) (fun j => x_4 (ieval r_4 j)) (Plot.reindex ‹Plot x_4› r_4) x_5 ‹Plot x_5›
  refine fun I k hk μ hμ m _hm h _hh x hx lx _hl => (?_: Plot fun i => mix (μ i) (x i) (lx i))
  have: ∀ i, Testable (SupportObj (μ i)):= fun _ => SlimSupport.test
  obtain ⟨b,n,s⟩:= support2 (fun i (j: SupportObj (μ i)) => x i (ival j))
    (plot_support hk hμ).asLegal (Plot.asLegal (plot_fun fun J r _ a =>
      (hx.reindex r).app (HMeasure.plot_ival (hk.reindex r)
        (plot_pred (hk.reindex r) (plot_supp (hk.reindex r) (hμ.reindex r))) a)))
  rw [plot_iff_legal,legal_iff (I:= I)]
  refine ⟨?_,b,n,fun i => mix_on _ _ _ fun j hj => ?_⟩
  · exact Plot.asLegal (plot_fun fun J r _ a => plot_reval (mass:= fun i => m (r i)) (hk.reindex r) (hμ.reindex r)
      (plot_fun fun _ q _ d => (legal_val.map (((hx.reindex r).reindex q).app d)).app (a.reindex q)))
  · simpa only [ival_isub] using s i (isub j (HFinset.mem_pred.mpr hj))

instance: Zero (Piece G) :=
  ⟨⟨fun _ => 0, legalK 0,0,G.mod_zero,fun _ _ => rfl⟩⟩

theorem zero_val (t): (0: Piece G) t = 0:= rfl

theorem zero_on: (0: Piece G).On a b:= fun _ _ => rfl

theorem integral_zero: (0: Piece G).integral = 0:= by
  rw [integral_eq G.mod_zero G.mod_zero zero_on]
  exact reval_zero _

instance: Add (Piece G) where
  add F H:= ⟨fun t => F t + H t, legal_fun fun _ _ a => (Scale.legal_add.map (F.lv.map a)).app (H.lv.map a),
    let ⟨b,m,s,t⟩:= common F H
    ⟨b,m,fun _ r => by dsimp only; rw [s _ r,t _ r,add_zero]⟩⟩

instance: SMul G.R (Piece G) where
  smul y F:= ⟨fun t => y * F t, legal_fun fun _ _ a => (Scale.legal_mul.map (legal_auto y _)).app (F.lv.map a),
    let ⟨b,m,s⟩:= F.support
    ⟨b,m,fun _ r => by dsimp only; rw [s _ r,mul_zero]⟩⟩

instance: Neg (Piece G):= ⟨fun F => (-1: G.R) • F⟩
instance: Sub (Piece G):= ⟨fun F H => F + -H⟩

def mulRight (F: Piece G) (a: G.R):= a • F
def div (F: Piece G) (a: G.R):= a⁻¹ • F

variable (F H)
theorem add_val (t): (F+H) t = F t + H t:= rfl
theorem smul_val (y: G.R) (t): (y • F) t = y * F t:= rfl
theorem neg_val (t): (-F) t = -F t:= neg_one_mul _
theorem sub_val (t): (F-H) t = F t - H t:= by
  change (F + -H) t = _
  rw [add_val,neg_val,sub_eq_add_neg]
theorem mulRight_val (y: G.R) (t): F.mulRight y t = F t * y:= mul_comm ..
theorem div_val (y: G.R) (t): F.div y t = F t / y :=
  (div_eq_inv_mul ..).symm

variable {F H}

theorem On.add (s: F.On a b) (t: H.On a b): (F+H).On a b :=
  fun _ r => by rw [add_val,s _ r,t _ r,add_zero]
theorem On.smul (s: F.On a b) (y: G.R): (y • F).On a b :=
  fun _ r => by rw [smul_val,s _ r,mul_zero]
theorem On.neg (s: F.On a b): (-F).On a b:= s.smul _
theorem On.sub (s: F.On a b) (t: H.On a b): (F-H).On a b:= s.add t.neg

theorem legal_add: Legal (fun F H: Piece G => F + H):= by
  refine legal_fun fun _ x₀ hx₀ => plot_fun fun I R1 y₀ hy₀ => ?_
  let x:= fun j: I => x₀ (R1 j)
  have hx:= (hx₀.reindex R1)
  let y:= fun j: I => y₀ j
  have hy:= hy₀
  obtain ⟨_,a,m,s⟩:= (legal_iff x).mp hx.asLegal
  obtain ⟨_,b,n,t⟩:= (legal_iff y).mp hy.asLegal
  rw [plot_iff_legal,legal_iff (I:= I)]
  refine ⟨?_,_,m.max n,fun i => ((s i).mono (neg_le_neg (le_max_left ..)) (le_max_left ..)).add
    ((t i).mono (neg_le_neg (le_max_right ..)) (le_max_right ..))⟩
  exact Plot.asLegal (plot_fun fun _ r _ z =>
    (Scale.legal_add.map (((legal_val.map hx).reindex r).app z)).app
      (((legal_val.map hy).reindex r).app z))

theorem legal_smul: Legal (fun (y: G.R) (F: Piece G) => y • F):= by
  refine legal_fun fun _ y₀ hy₀ => plot_fun fun I R1 x₀ hx₀ => ?_
  let y:= fun j: I => y₀ (R1 j)
  have hy:= (hy₀.reindex R1)
  let x:= fun j: I => x₀ j
  have hx:= hx₀
  obtain ⟨_,a,m,s⟩:= (legal_iff x).mp hx.asLegal
  rw [plot_iff_legal,legal_iff (I:= I)]
  refine ⟨?_,_,m,fun i => (s i).smul _⟩
  exact Plot.asLegal (plot_fun fun _ r _ z => (Scale.legal_mul.map (hy.reindex r)).app
    (((legal_val.map hx).reindex r).app z))

theorem legal_neg: Legal (fun F: Piece G => -F):= by
  change Legal (fun F: Piece G => (-1: G.R) • F)
  exact legal_smul.app (legal_auto _)

theorem legal_sub: Legal (fun F H: Piece G => F - H):= by
  change Legal (fun F H: Piece G => F + -H)
  exact legal_fun fun _ _ x => plot_fun fun _ r _ y => (legal_add.map (x.reindex r)).app (legal_neg.map y)

theorem legal_mulRight: Legal (@mulRight G):= legal_fun fun _ _ x => plot_fun fun _ r _ y => (legal_smul.map y).app (x.reindex r)

theorem legal_div_const (y: G.R): Legal (fun F: Piece G => F.div y):= by
  exact legal_smul.app (legal_auto _)

variable (F H)

theorem integral_add: (F+H).integral = F.integral + H.integral:= by
  obtain ⟨_,m,s,t⟩:= common F H
  rw [integral_eq m.neg m (s.add t),integral_eq m.neg m s,integral_eq m.neg m t]
  exact reval_add _ F.lv H.lv

theorem integral_smul (y: G.R): (y • F).integral = y * F.integral:= by
  obtain ⟨_,m,s⟩:= F.support
  rw [integral_eq m.neg m (On.smul s y),integral_eq m.neg m s]
  exact reval_mul _ _ F.lv

theorem integral_neg: (-F).integral = -F.integral :=
  (integral_smul F (-1)).trans (neg_one_mul _)

theorem integral_sub: (F-H).integral = F.integral - H.integral :=
  (integral_add F (-H)).trans (by rw [integral_neg,sub_eq_add_neg])

theorem integral_mulRight (y: G.R): (F.mulRight y).integral = F.integral * y :=
  (integral_smul F y).trans (mul_comm ..)
theorem integral_div (y: G.R): (F.div y).integral = F.integral / y :=
  (integral_smul F y⁻¹).trans (div_eq_inv_mul ..).symm

end Piece
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.Low.Tune
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

structure Tune (G L : Scale) where
  le : L ≤ G
  unit : G.R
  pos : 0 < unit
  total : G.R
  total_pos : 0 < total
  idx : NSA.Obj.{0}
  [small : G.Small idx]

variable {G L : Scale}

namespace Tune

variable (t : Tune G L)

abbrev obs : Obs G := ⟨L, t.le, t.total, t.total_pos⟩

def Span (x : G.R) (y : L.R) : Prop :=
  AlmostEq L.v (x / t.unit).val y.val

def Fix (_t : Tune G L) (x : G.R) (y : L.R) : Prop :=
  AlmostEq L.v x.val y.val

theorem zero : t.Span 0 0 := by unfold Span; rw [zero_div,Scale.R.val_zero,Scale.R.val_zero]; exact AlmostEq.refl _

variable {t} {x x' : G.R} {y y' : L.R}

theorem Span.add (h : t.Span x y) (k : t.Span x' y') :
    t.Span (x+x') (y+y') := by
  unfold Span at *
  rw [add_div]
  exact h.add k

theorem Span.sub (h : t.Span x y) (k : t.Span x' y') :
    t.Span (x-x') (y-y') := by
  unfold Span at *
  rw [sub_div]
  exact h.sub k

end Tune
end OAI.NumberTheory.EllipticRank.Low
end
end
-- OAI.NumberTheory.RankCircuits.Flags.Layer

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Growth

namespace NSA.Piece

variable {G : Scale}


theorem pulseGap {s d : G.R} (p : 0 < d) (t : Much s d 1) :
    Much s 1 d.sqrt⁻¹ ∧ 0 ≤ d.sqrt⁻¹ ∧ Much s (d.sqrt⁻¹*d) 1 := by
  have m := d.sqrt_props
  have j : d.sqrt ^ 2 = d := m.2.trans (max_eq_left p.le)
  have z : d.sqrt ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide)] at j
    exact p.ne j
  have u : Much s d.sqrt 1 := by
    intro h
    apply t
    simpa only [one_pow,j] using h.pow 2
  have e : d.sqrt⁻¹*d = d.sqrt := by
    calc
      _ = d.sqrt⁻¹ * d.sqrt^2 := congrArg (d.sqrt⁻¹ * ·) j.symm
      _ = d.sqrt := by rw [sq,inv_mul_cancel_left₀ z]
  refine ⟨?_,inv_nonneg.mpr m.1,e.symm ▸ u⟩
  intro h
  apply u
  simpa only [one_mul,inv_mul_cancel₀ z] using h.mul (Grow.refl d.sqrt)

theorem pulseFar {s B : G.R} {b y : Hy ℝ} (hy : -b < y ∧ y ≤ b)
    (z : ¬ (-min b B.val < y ∧ y ≤ min b B.val))
    (g : Much s 1 B) (n : 0 ≤ B) (j : Grow s.val y 1) : False := by
  have l : B.val ≤ |y| := by
    by_contra! k
    obtain ⟨a,c⟩ := abs_lt.mp k
    apply z
    have h : -y < min b B.val := lt_min (by linarith only [hy.1]) (by linarith only [a])
    exact ⟨by linarith only [h],le_min hy.2 c.le⟩
  have m : Grow s.val B.val 1 :=
    (Grow.of_abs_le (by rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ B.val from n)]; exact l)).trans j
  exact g m

theorem pulseArea {s B d : G.R} {c : Hy ℝ} (mc : G.Mod c)
    (k : c ≤ B.val) (p : 0 < d) (n : 0 ≤ B) (v : Much s (B*d) 1) :
    Much s (max (G.res c - G.res (-c)) 0 * d) 1 := by
  have a : G.res c ≤ B := by
    have q := (G.res_le_iff mc B.mod).mpr (AlmostLE.of_le k)
    rwa [G.res_val] at q
  rw [G.res_neg,sub_neg_eq_add]
  apply Grow.trans_much _ (v.add v)
  apply Grow.of_abs_le
  rw [abs_of_nonneg (mul_nonneg (le_max_right ..) p.le),← add_mul,
    abs_of_nonneg (mul_nonneg (add_nonneg n n) p.le)]
  exact mul_le_mul_of_nonneg_right (max_le (add_le_add a a) (add_nonneg n n)) p.le

theorem pulseFinish {s x y z : G.R} (e : Much s z 1) (h : x ≤ y+z) :
    AlmostLE s x y := by
  have a : max (x-y) 0 ≤ |z| := max_le
    ((sub_le_iff_le_add'.mpr h).trans (le_abs_self _)) (abs_nonneg _)
  exact Grow.trans_much (Grow.of_abs_le (by rw [abs_of_nonneg (le_max_right ..)]; exact a)) e


theorem resMonoSand {a b: fixed ℝ} (ma: G.Mod a) (mb: G.Mod b) (h: a ≤ b): G.res a ≤ G.res b :=
  (Scale.res_le_iff ma mb).mpr (.of_le h)
theorem bandPlot {P: Probe} {a b t: P → fixed ℝ} (x: Plot a) (y: Plot b) (z: Plot t):
    Plot (fun i => a i < t i ∧ t i ≤ b i) :=
  (legal_and.map (legal_truth.map (Lift.plot_map₂ (· < ·: ℝ → ℝ → Prop) x z))).app
    (legal_truth.map (Lift.plot_map₂ (· ≤ ·: ℝ → ℝ → Prop) z y))

theorem plot_pulse_eval {P : Probe} {a b t : P → Hy ℝ} {y : P → G.R}
    (u : Plot a) (v : Plot b) (w : Plot y) (h : Plot t) :
    Plot (fun i => if a i < t i ∧ t i ≤ b i then y i else 0) :=
  plot_ite ((legal_and.map (legal_truth.map
    (Lift.plot_map₂ (fun x z : ℝ => x < z) u h))).app
    (legal_truth.map (Lift.plot_map₂ (fun x z : ℝ => x ≤ z) h v))) w (legal_auto _ _)

def pulse (a b : (fixed Real)) (ma : G.Mod a) (mb : G.Mod b) (y : G.R) :=
  make (fun t => if a < t ∧ t ≤ b then y else 0)
    (legal_fun fun W _ h => plot_pulse_eval (legal_auto a W) (legal_auto b W) (legal_auto y W) h)
    a b ma mb
    (fun _ h => ite_eq_right h)

theorem legal_pulse : Legal (@pulse G) := by
  refine legal_fun fun _ _ u => plot_fun fun _ r _ v => plot_fun fun _ q _ m =>
    plot_fun fun _ z _ n => plot_fun fun W s _ w => ?_
  have a' := (((u.reindex r).reindex q).reindex z).reindex s
  have b' := ((v.reindex q).reindex z).reindex s
  unfold pulse
  exact ((((((legal_make.map (plot_fun fun _ o _ h =>
    plot_pulse_eval (a'.reindex o) (b'.reindex o) (w.reindex o) h)).app
      (plot_proof _)).app a').app b').app ((m.reindex z).reindex s)).app (n.reindex s)).app
        (plot_proof _)

theorem pulse_val (a b ma mb) (y : G.R) (t) :
    pulse a b ma mb y t = if a < t ∧ t ≤ b then y else 0 := rfl

open Tally in
theorem integral_pulse (a b ma mb) (y : G.R) :
    (pulse a b ma mb y).integral = max (G.res b - G.res a) 0 * y := by
  rw [integral_eq ma mb (show (pulse a b ma mb y).On a b from fun _ h => ite_eq_right h),
    ← Scale.reval_line_const ma mb y]
  apply reval_congr _ (pulse a b ma mb y).lv (legalK _)
  intro t ht; exact ite_eq_left (Scale.line_supp ht)

theorem eq_zero_of_not_mod (F : Piece G) (t) (h : ¬ G.Mod t) : F t = 0 :=
  let ⟨b,m,s⟩ := F.support
  s _ fun u => h (Grow.trans (Grow.of_abs_le
    ((abs_le.mpr ⟨u.1.le,u.2⟩).trans (le_abs_self b))) m)

variable {F H : Piece G}

open HMeasure Tally in
set_option maxHeartbeats 1800000 in
theorem integral_ale {s : G.R}
    (h : ∀ t, F t ≤ H t ∨ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (s) (F t) (H t) ∧ OAI.NumberTheory.RankCircuits.Growth.Grow (s.val) (t) (1))) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (s) (F.integral) (H.integral) := by
  obtain ⟨b,mb,sF,sH⟩ := common F H
  let μ := G.line (-b) b mb.neg mb
  rcases em (∀ t ∈ supp μ, F t ≤ H t) with z|z
  · have : F.integral ≤ H.integral := by
      rw [integral_eq mb.neg mb sF,integral_eq mb.neg mb sH]
      exact reval_mono_on μ F.lv H.lv z
    exact AlmostLE.of_le this
  push Not at z
  obtain ⟨x,hx,px⟩ := z
  have : Testable (SupportObj μ) := SlimSupport.test
  have : Nonempty (SupportObj μ) := ⟨isub x (HFinset.mem_pred.mpr hx)⟩
  obtain ⟨i,mx⟩ := Legal.exists_max (f := fun i : SupportObj μ => F (ival i) - H (ival i))
    (legal_bin Scale.legal_sub (legal_subfun F.lv) (legal_subfun H.lv))
  let w := ival i
  let d := F w - H w
  have m (t) (ht : t ∈ supp μ) : F t - H t ≤ d := by
    simpa only [ival_isub] using mx (isub t (HFinset.mem_pred.mpr ht))
  have p : 0 < d := (sub_pos.mpr px).trans_le (m x hx)
  have t : Much s d 1 := by
    have z : AlmostLE s (F w) (H w) :=
      ((h w).resolve_left (not_le.mpr (sub_pos.mp p))).1
    unfold AlmostLE at z
    rw [max_eq_left p.le] at z
    exact z
  let B := d.sqrt⁻¹
  obtain ⟨g,n,v⟩ := pulseGap p t
  let c := min b B.val
  have mc : G.Mod c := mb.min B.mod
  let K := pulse (-c) c mc.neg mc d
  have cb : c ≤ b := min_le_left ..
  have sK : K.On (-b) b := fun x hx =>
    ite_eq_right (fun r => hx ⟨(neg_le_neg cb).trans_lt r.1,r.2.trans cb⟩)
  have e : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (s) (K.integral) (1) := by
    unfold K
    rw [integral_pulse]
    exact pulseArea mc (min_le_right ..) p n v
  have l : F.integral ≤ H.integral + K.integral := by
    rw [integral_eq mb.neg mb sF,integral_eq mb.neg mb sH,integral_eq mb.neg mb sK]
    rw [← reval_add μ H.lv K.lv]
    apply reval_mono_on μ F.lv (legal_bin Scale.legal_add H.lv K.lv)
    intro y hy
    change F y ≤ H y + pulse (-c) c mc.neg mc d y
    rw [pulse_val]
    split
    · exact (sub_le_iff_le_add'.mp (m y hy))
    · rename_i z
      unfold c at z
      rw [add_zero]
      exact (h y).resolve_right fun j => pulseFar (Scale.line_supp hy) z g n j.2
  exact pulseFinish e l

namespace Layer

class Rule (R : G.R → G.R → Prop) where
  Goal : (fixed Real) → G.R → G.R → Prop
  at_zero (t) : Goal t 0 0
  up {F H : Piece G} :
    (∀ t, Goal t (F t) (H t)) → R F.integral H.integral

instance : Rule (G := G) (· ≤ ·) := ⟨fun _ => (· ≤ ·), fun _ => le_rfl, integral_le⟩

instance : Rule (G := G) Eq :=
  ⟨fun _ => Eq, fun _ => rfl, fun h => congrArg integral (ext h)⟩

instance (s : G.R) : Rule (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE s) :=
  ⟨fun t x y => x ≤ y ∨ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (s) (x) (y) ∧ OAI.NumberTheory.RankCircuits.Growth.Grow (s.val) (t) (1)),
   fun _ => Or.inl le_rfl, integral_ale⟩

instance (s : G.R) : Rule (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq s) where
  Goal t x y := x = y ∨ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (s) (x) (y) ∧ OAI.NumberTheory.RankCircuits.Growth.Grow (s.val) (t) (1))
  at_zero _ := Or.inl rfl
  up h := AlmostLE.antisymm
    (integral_ale fun t => (h t).imp Eq.le (fun j => ⟨AlmostEq.le j.1,j.2⟩))
    (integral_ale fun t => (h t).imp (fun e => e.ge) (fun j => ⟨AlmostEq.le (AlmostEq.symm j.1),j.2⟩))

def Check (R : G.R → G.R → Prop) [q : Rule R] (F H : Piece G) : Prop :=
  ∀ t, q.Goal t (F t) (H t)

variable {R : G.R → G.R → Prop} [q : Rule R]

theorem withMod (h : ∀ t, G.Mod t → q.Goal t (F t) (H t)) : Check R F H := by
  intro t
  by_cases m : G.Mod t
  · exact h t m
  rw [eq_zero_of_not_mod _ _ m,eq_zero_of_not_mod _ _ m]
  exact q.at_zero t

theorem both (h : Check R F H) : R F.integral H.integral := q.up h

theorem right (h : Check R 0 H) : R 0 H.integral := integral_zero ▸ q.up h

theorem left (h : Check R F 0) : R F.integral 0 := integral_zero ▸ q.up h

universe u

variable {I : Obj.{u}}

theorem mix_val (μ : HMeasure I) [G.ModMass μ] [HMeasure.SlimSupport μ]
    (x : I → Piece G) (lx : Legal x) (t) :
    mix μ x lx t = reval μ (fun i => x i t) := rfl

end Layer

end NSA.Piece

end OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.RankCircuits.NSA.Piece

variable {G : Scale}

def stair (b : (fixed Real)) (mb : G.Mod b) (y : G.R) :=
  pulse 0 b G.mod_zero mb y - pulse b 0 mb G.mod_zero y

theorem legal_stair : Legal (@stair G) := by
  refine legal_fun fun _ _ u => plot_fun fun _ r _ m => plot_fun fun P q _ w => ?_
  have x := (u.reindex r).reindex q
  have z := legal_auto (0 : fixed ℝ) P
  have y := m.reindex q
  exact (legal_sub.map (((((legal_pulse.map z).app x).app (plot_proof _)).app y).app w)).app
    (((((legal_pulse.map x).app z).app y).app (plot_proof _)).app w)

theorem stair_val (b mb) (y : G.R) (t) :
    stair b mb y t = (if t ≤ b then y else 0) - (if t ≤ 0 then y else 0) := by
  rw [stair,sub_val,pulse_val,pulse_val]
  by_cases h : t ≤ b <;> by_cases k : t ≤ 0 <;> simp [h,k,← not_le]

theorem integral_stair (b mb) (y : G.R) :
    (stair b mb y).integral = G.res b * y := by
  rw [stair,integral_sub,integral_pulse,integral_pulse,Scale.res_zero,← sub_mul]
  congr 1
  rw [sub_zero,zero_sub]
  rcases le_total 0 (G.res b) with e|e
  · rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e),sub_zero]
  · rw [max_eq_right e,max_eq_left (neg_nonneg.mpr e),zero_sub,neg_neg]

theorem make_val (f : (fixed Real) → G.R) (l a b ma mb s t) :
    make f l a b ma mb s t = f t := rfl

end OAI.NumberTheory.RankCircuits.NSA.Piece

end
end

-- OAI.NumberTheory.RankCircuits.Flags.Lift

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag

open NSA Growth

variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} {κ₁: HX.Sig G} {D: HX G κ₁} {V: C.Obj}

variable {W: D.Obj}

section

variable (X: V.Flag) (Y: W.Flag) (h: V.Sub → W.Sub → G.R)

set_option synthInstance.maxSize 2048 in
def diff (t):= h (X.cut t) (Y.cut t) - h ((0: V.Flag).cut t) ((0: W.Flag).cut t)

set_option synthInstance.maxSize 2048 in
theorem legal_diff: Legal (@diff G κ C κ₁ D):= by
  refine legal_fun fun _ v₀ hv₀ => plot_fun fun _ R1 w₀ hw₀ =>
    plot_fun fun _ R2 x₀ hx₀ => plot_fun fun _ R3 y₀ hy₀ =>
    plot_fun fun _ R4 f₀ hf₀ => plot_fun fun P R5 z₀ hz₀ => ?_
  have hv:= (((((hv₀.reindex R1).reindex R2).reindex R3).reindex R4).reindex R5)
  have hw:= ((((hw₀.reindex R2).reindex R3).reindex R4).reindex R5)
  have hx:= (((hx₀.reindex R3).reindex R4).reindex R5)
  have hy:= ((hy₀.reindex R4).reindex R5)
  have hf:= (hf₀.reindex R5)
  have hz:= hz₀
  have a:= legal_cut.map hv
  have b:= legal_cut.map hw
  exact (Scale.legal_sub.map ((hf.app ((a.app hx).app hz)).app ((b.app hy).app hz))).app
    ((hf.app ((a.app (legal_zero.map hv)).app hz)).app ((b.app (legal_zero.map hw)).app hz))

set_option synthInstance.maxSize 2048 in
theorem diff_on {a b} (hx: X.Within a b) (hy: Y.Within a b)
    (l: a ≤ 0) (r: 0 ≤ b): VanishesOutside (X.diff Y h) a b:= by
  intro t k
  unfold diff
  rcases le_or_gt t a with e | e
  · simp [hx.low e,hy.low e,e.trans l]
  · have g: b < t:= not_le.mp fun f => k ⟨e,f⟩
    simp [hx.high g,hy.high g,not_le.mpr (r.trans_lt g)]

set_option synthInstance.maxSize 2048 in
def crossDensity (lh: Legal h): Piece G :=
  ⟨_,((((legal_diff.app (legal_auto V)).app (legal_auto W)).app (legal_auto X)).app
    (legal_auto Y)).app lh,
    let ⟨_,m,p,x⟩:= X.exists_box
    let ⟨_,n,q,y⟩:= Y.exists_box
    ⟨_,m.max n,diff_on X Y h (x.mono (le_max_left ..)) (y.mono (le_max_right ..))
      (neg_nonpos.mpr (p.trans (le_max_left ..))) (q.trans (le_max_right ..))⟩⟩

set_option synthInstance.maxSize 2048 in
theorem legal_crossDensity: Legal (@crossDensity G κ C κ₁ D):= by
  refine legal_fun fun _ v₀ hv₀ => plot_fun fun _ R1 w₀ hw₀ =>
    plot_fun fun _ R2 x₀ hx₀ => plot_fun fun _ R3 y₀ hy₀ =>
    plot_fun fun _ R4 f₀ hf₀ => plot_fun fun I R5 l₀ hl₀ => ?_
  have hv:= (((((hv₀.reindex R1).reindex R2).reindex R3).reindex R4).reindex R5)
  have hw:= ((((hw₀.reindex R2).reindex R3).reindex R4).reindex R5)
  have hx:= (((hx₀.reindex R3).reindex R4).reindex R5)
  have hy:= ((hy₀.reindex R4).reindex R5)
  have hf:= (hf₀.reindex R5)
  obtain ⟨_,m,p,s⟩:= boxes hx.asLegal
  obtain ⟨_,n,q,r⟩:= boxes hy.asLegal
  rw [plot_iff_legal,Piece.legal_iff (I:= I)]
  exact ⟨(((((legal_diff.map hv).app hw).app hx).app hy).app hf).asLegal,_,m.max n,fun i =>
    diff_on _ _ _ ((s i).mono (le_max_left ..)) ((r i).mono (le_max_right ..))
      (neg_nonpos.mpr (p.trans (le_max_left ..))) (q.trans (le_max_right ..))⟩

set_option synthInstance.maxSize 2048 in
theorem crossDensity_val (lh t): X.crossDensity Y h lh t =
    h (X.cut t) (Y.cut t) - h ((0: V.Flag).cut t) ((0: W.Flag).cut t):= rfl

set_option synthInstance.maxSize 2048 in
open Classical in
def cross:= if l: Legal h then (X.crossDensity Y h l).integral else 0

set_option synthInstance.maxSize 2048 in
theorem cross_layer (l: Legal h) :
    X.cross Y h = (X.crossDensity Y h l).integral:= dite_eq_left l

set_option synthInstance.maxSize 2048 in
theorem legal_cross: Legal (@cross G κ C κ₁ D):= by
  refine legal_fun fun _ v₀ hv₀ => plot_fun fun _ R1 w₀ hw₀ =>
    plot_fun fun _ R2 x₀ hx₀ => plot_fun fun _ R3 y₀ hy₀ =>
    plot_fun fun I R4 f₀ hf₀ => ?_
  have hv:= ((((hv₀.reindex R1).reindex R2).reindex R3).reindex R4)
  have hw:= (((hw₀.reindex R2).reindex R3).reindex R4)
  have hx:= ((hx₀.reindex R3).reindex R4)
  have hy:= (hy₀.reindex R4)
  have hf:= hf₀
  rw [funext fun i => cross_layer _ _ _ (hf.legal i)]
  exact Piece.legal_integral.map ((((((legal_crossDensity.map hv).app hw).app hx).app hy).app
    hf).app (plot_proof _))

end

variable (X: V.Flag) (h: V.Sub → G.R)

set_option synthInstance.maxSize 2048 in
def lift:= X.cross X (fun x _ => h x)

set_option synthInstance.maxSize 2048 in
theorem legal_lift: Legal (@lift G κ C):= by
  refine legal_fun fun _ v₀ hv₀ => plot_fun fun _ R1 x₀ hx₀ =>
    plot_fun fun I R2 f₀ hf₀ => ?_
  have hv:= ((hv₀.reindex R1).reindex R2)
  have hx:= (hx₀.reindex R2)
  let f:= fun j: I => f₀ j
  have hf:= hf₀
  exact ((((legal_cross.map hv).app hv).app hx).app hx).app
    (plot_fun fun _ r _ k => plot_fun fun _ q _ _ =>
      ((hf.reindex r).reindex q).app (k.reindex q))

set_option synthInstance.maxSize 2048 in
def density (lh: Legal h):= X.crossDensity X (fun x _ => h x) (legal_fun fun _ _ a => plot_fun fun _ r _ _ => lh.map (a.reindex r))

set_option synthInstance.maxSize 2048 in
theorem legal_density: Legal (@density G κ C):= by
  refine legal_fun fun _ v₀ hv₀ => plot_fun fun _ R1 x₀ hx₀ =>
    plot_fun fun _ R2 f₀ hf₀ => plot_fun fun I R3 l₀ hl₀ => ?_
  have hv:= (((hv₀.reindex R1).reindex R2).reindex R3)
  have hx:= ((hx₀.reindex R2).reindex R3)
  let f:= fun j: I => f₀ (R3 j)
  have hf:= (hf₀.reindex R3)
  let l:= fun j: I => l₀ j
  have k: Plot (fun i:I => fun a (_: (v₀ (R1 (R2 (R3 i)))).Sub) => f i a) :=
    plot_fun fun _ r _ k => plot_fun fun _ q _ _ =>
      ((hf.reindex r).reindex q).app (k.reindex q)
  unfold density
  exact (((((legal_crossDensity.map hv).app hv).app hx).app hx).app k).app (plot_proof _)

set_option synthInstance.maxSize 2048 in
theorem lift_layer (lh: Legal h) :
    X.lift h = (X.density h lh).integral :=
  cross_layer ..

set_option synthInstance.maxSize 2048 in
theorem density_val (lh t) :
    X.density h lh t = h (X.cut t) - h ((0: V.Flag).cut t):= rfl

set_option synthInstance.maxSize 2048 in
theorem lift_const (a ma) (lh: Legal h:= by assumption) :
    (V.const a ma).lift h = G.res a * (h ⊤ - h ⊥):= by
  rw [← Piece.integral_stair _ ma]
  rw [lift_layer _ _ lh]
  apply congrArg Piece.integral; apply Piece.ext; intro t
  rw [density_val,Piece.stair_val,cut_const,cut_zero]
  split_ifs <;> ring

set_option synthInstance.maxSize 2048 in
@[simp] theorem lift_zero: (0: V.Flag).lift h = 0:= by
  rw [lift,cross]; split
  · rw [← Piece.integral_zero]
    apply congrArg Piece.integral; apply Piece.ext; intro t
    rw [crossDensity_val,Piece.zero_val,sub_self]
  · rfl

set_option synthInstance.maxSize 2048 in
theorem lift_add (k) (lh: Legal h:= by assumption) (lk: Legal k:= by assumption) :
    X.lift (fun x => h x + k x) = X.lift h + X.lift k:= by
  have l: Legal (fun x => h x + k x):= legal_fun fun _ _ a => (Scale.legal_add.map (lh.map a)).app (lk.map a)
  rw [lift_layer _ _ l, lift_layer _ _ lh, lift_layer _ _ lk,← Piece.integral_add]
  apply congrArg Piece.integral; apply Piece.ext; intro t
  simp only [Piece.add_val,density_val]
  ring

set_option synthInstance.maxSize 2048 in
theorem lift_neg (lh: Legal h:= by assumption) :
    X.lift (fun x => -h x) = -X.lift h:= by
  have l: Legal (fun x => -h x):= legal_fun fun _ _ a => Scale.legal_neg.map (lh.map a)
  rw [lift_layer _ _ l, lift_layer _ _ lh,← Piece.integral_neg]
  apply congrArg Piece.integral; apply Piece.ext; intro t
  simp only [Piece.neg_val,density_val]
  ring

set_option synthInstance.maxSize 2048 in
theorem lift_sub (k) (lh: Legal h:= by assumption) (lk: Legal k:= by assumption) :
    X.lift (fun x => h x - k x) = X.lift h - X.lift k:= by
  have l: Legal (fun x => h x - k x):= legal_fun fun _ _ a => (Scale.legal_sub.map (lh.map a)).app (lk.map a)
  rw [lift_layer _ _ l, lift_layer _ _ lh, lift_layer _ _ lk,← Piece.integral_sub]
  apply congrArg Piece.integral; apply Piece.ext; intro t
  simp only [Piece.sub_val,density_val]
  ring

set_option synthInstance.maxSize 2048 in
theorem lift_mul (c: G.R) (lh: Legal h:= by assumption) :
    X.lift (fun x => c * h x) = c * X.lift h:= by
  have l: Legal (fun x => c * h x):= legal_fun fun _ _ a => (Scale.legal_mul.map (legal_auto c _)).app (lh.map a)
  rw [lift_layer _ _ l, lift_layer _ _ lh,← Piece.integral_smul]
  apply congrArg Piece.integral; apply Piece.ext; intro t
  simp only [Piece.smul_val,density_val]
  ring

set_option synthInstance.maxSize 2048 in
theorem lift_div (c: G.R) (lh: Legal h:= by assumption) :
    X.lift (fun x => h x / c) = X.lift h / c:= by
  have l: Legal (fun x => h x / c):= legal_fun fun _ _ a => (Scale.legal_div_const c).map (lh.map a)
  rw [lift_layer _ _ l, lift_layer _ _ lh,← Piece.integral_div]
  apply congrArg Piece.integral; apply Piece.ext; intro t
  simp only [Piece.div_val,density_val]
  ring

set_option synthInstance.maxSize 2048 in
theorem lift_mix {I: NSA.Obj.{0}} (μ: HMeasure I) [G.ModMass μ] [HMeasure.SlimSupport μ]
    (f: I → V.Sub → G.R) (lf: Legal f:= by assumption) :
    X.lift (fun x => reval μ (fun i => f i x)) =
      reval μ (fun i => X.lift (f i)):= by
  have l: Legal (fun x => reval μ (fun i => f i x)) :=
    legal_fun fun _ _ z => plot_reval (legal_auto I _) (legal_auto μ _)
      (plot_fun fun _ r _ a => (lf.map a).app (z.reindex r))
  have k (i: I):= (lf.app (legal_auto i))
  have d: Legal (fun i => X.density (f i) (k i)) :=
    legal_fun fun _ _ a => (((legal_density.map (legal_auto V _)).app
      (legal_auto X _)).app (lf.map a)).app (plot_proof _)
  rw [lift_layer _ _ l,funext (fun i => lift_layer X (f i) (k i)),← Piece.integral_mix _ _ d]
  apply congrArg Piece.integral; apply Piece.ext; intro t
  simp only [density_val,Piece.Layer.mix_val]
  exact (reval_sub μ (legal_fun fun _ _ a => (lf.map a).app (legal_auto _ _))
    (legal_fun fun _ _ a => (lf.map a).app (legal_auto _ _))).symm

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

namespace OAI.NumberTheory.RankCircuits.NSA

variable {G: Scale} {κ: HX.Sig G}

def Piece.window (a b: (fixed ℝ)) (ma: G.Mod a) (mb: G.Mod b)
    (f: (fixed ℝ) → G.R) (l: Legal f) :=
  Piece.make (fun t => if a < t ∧ t ≤ b then f t else 0)
    (legal_fun fun _ _ z => plot_ite (Piece.bandPlot (legal_auto a _) (legal_auto b _) z)
      (l.map z) (legal_auto _ _))
    a b ma mb (fun _ h => ite_eq_right h)

theorem Piece.legal_window: Legal (@window G):= by
  refine legal_fun fun _ a₀ ha₀ => plot_fun fun _ R1 b₀ hb₀ =>
    plot_fun fun _ R2 m₀ hm₀ => plot_fun fun _ R3 n₀ hn₀ =>
    plot_fun fun _ R4 f₀ hf₀ => plot_fun fun I R5 l₀ hl₀ => ?_
  let a:= fun j: I => a₀ (R1 (R2 (R3 (R4 (R5 j)))))
  have ha:= (((((ha₀.reindex R1).reindex R2).reindex R3).reindex R4).reindex R5)
  let b:= fun j: I => b₀ (R2 (R3 (R4 (R5 j))))
  have hb:= ((((hb₀.reindex R2).reindex R3).reindex R4).reindex R5)
  have hm:= (((hm₀.reindex R3).reindex R4).reindex R5)
  have hn:= ((hn₀.reindex R4).reindex R5)
  let f:= fun j: I => f₀ (R5 j)
  have hf:= (hf₀.reindex R5)
  have z: Plot (fun i:I => fun t => if a i < t ∧ t ≤ b i then f i t else 0) :=
    plot_fun fun _ r _ k => plot_ite (Piece.bandPlot (ha.reindex r) (hb.reindex r) k)
      ((hf.reindex r).app k) (legal_auto _ _)
  unfold Piece.window
  exact ((((((Piece.legal_make.map z).app (plot_proof _)).app ha).app hb).app hm).app hn).app (plot_proof _)

theorem Piece.window_val (a b ma mb) (f: (fixed ℝ) → G.R) (l t) :
    Piece.window a b ma mb f l t = if a < t ∧ t ≤ b then f t else 0:= rfl

def lineInt (a b: (fixed ℝ)) (f: (fixed ℝ) → G.R)
    (ma: G.Mod a:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) (mb: G.Mod b:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) :=
  reval (G.line a b ma mb) f

theorem legal_lineInt: Legal (@lineInt G):= by
  refine legal_fun fun _ a₀ ha₀ => plot_fun fun _ R1 b₀ hb₀ =>
    plot_fun fun _ R2 f₀ hf₀ => plot_fun fun _ R3 m₀ hm₀ =>
    plot_fun fun I R4 n₀ hn₀ => ?_
  have ha:= ((((ha₀.reindex R1).reindex R2).reindex R3).reindex R4)
  have hb:= (((hb₀.reindex R2).reindex R3).reindex R4)
  have hf:= ((hf₀.reindex R3).reindex R4)
  have hm:= (hm₀.reindex R4)
  have hn:= hn₀
  exact plot_reval (legal_auto (fixed ℝ) I)
    ((((Scale.legal_line.map ha).app hb).app hm).app hn) hf

open Tally in
theorem lineInt_layer (a b) (f: (fixed ℝ) → G.R) (ma mb) (l: Legal f) :
    lineInt a b f ma mb = (Piece.window a b ma mb f l).integral:= by
  rw [lineInt, Piece.integral_eq ma mb (fun _ h => ite_eq_right h)]
  refine reval_congr _ l (Piece.window a b ma mb f l).lv ?_
  intro t ht; exact (ite_eq_left (Scale.line_supp ht)).symm

open Growth in
theorem lineInt_const {a b: (fixed ℝ)} (h: a ≤ b) (x: G.R) {ma mb} :
    lineInt a b (fun _ => x) ma mb = (G.res b - G.res a) * x:= by
  rw [lineInt,Scale.reval_line_const,max_eq_left (sub_nonneg.mpr (Piece.resMonoSand ma mb h))]

end OAI.NumberTheory.RankCircuits.NSA

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag

open NSA Growth

variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} {κ₁: HX.Sig G} {D: HX G κ₁} {V: C.Obj} {W: D.Obj}

variable {X: V.Flag} {Y: W.Flag} {a b: (fixed ℝ)}

set_option synthInstance.maxSize 2048 in
theorem Within.cross (hx: X.Within a b) (hy: Y.Within a b) (e: a ≤ b)
    (h: V.Sub → W.Sub → G.R)
    (ma: G.Mod a:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) (mb: G.Mod b:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _)
    (l: Legal h:= by assumption) :
    X.cross Y h =
      G.res a * h ⊤ ⊤ - G.res b * h ⊥ ⊥ +
      lineInt a b (fun t => h (X.cut t) (Y.cut t)) ma mb:= by
  rw [← Piece.integral_stair _ ma, ← Piece.integral_stair _ mb]
  have k: Legal (fun t => h (X.cut t) (Y.cut t)) :=
    legal_fun fun _ _ a => (l.map (X.legal.map a)).app (Y.legal.map a)
  rw [cross_layer _ _ _ l,lineInt_layer a b _ ma mb k,← Piece.integral_sub,← Piece.integral_add]
  apply congrArg Piece.integral; apply Piece.ext; intro t
  simp only [crossDensity_val,Piece.add_val,Piece.sub_val,Piece.stair_val,Piece.window_val,cut_zero]
  rcases le_or_gt t a with lo | lo
  · rw [hx.low lo,hy.low lo,ite_eq_left lo,ite_eq_left (lo.trans e),
      ite_eq_right (mt And.left (not_lt.mpr lo))]
    split <;> ring
  rw [ite_eq_right (not_le.mpr lo)]
  rcases le_or_gt t b with hi | hi
  · rw [ite_eq_left hi, ite_eq_left (And.intro lo hi)]; split <;> ring
  · rw [hx.high hi,hy.high hi, ite_eq_right (not_le.mpr hi),
      ite_eq_right (mt And.right (not_le.mpr hi))]
    split <;> ring

set_option synthInstance.maxSize 2048 in
theorem Within.lift (hx: X.Within a b) (e: a ≤ b) (h: V.Sub → G.R)
    (ma: G.Mod a:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) (mb: G.Mod b:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _)
    (l: Legal h:= by assumption) :
    X.lift h = G.res a * h ⊤ - G.res b * h ⊥ + lineInt a b (fun t => h (X.cut t)) ma mb :=
  hx.cross hx e (fun x _ => h x) ma mb
    (legal_fun fun _ _ z => plot_fun fun _ r _ _ => l.map (z.reindex r))

set_option synthInstance.maxSize 2048 in
theorem lift_comm (X: V.Flag) (Y: W.Flag) (h: V.Sub → W.Sub → G.R)
    (l: Legal h:= by assumption) :
    X.lift (fun x => Y.lift (fun y => h x y)) =
      Y.lift (fun y => X.lift (fun x => h x y)):= by
  obtain ⟨r,m,e,hx⟩:= X.exists_box
  have w: X.Within (-r) r:= hx
  have z: -r ≤ r:= neg_le_self e
  have a: Legal (fun x => Y.lift (fun y => h x y)) :=
    legal_fun fun _ _ k => ((legal_lift.map (legal_auto W _)).app (legal_auto Y _)).app (l.map k)
  have b (y): Legal (fun x => h x y) :=
    legal_fun fun _ _ k => (l.map k).app (legal_auto y _)
  have c: Legal (fun t y => h (X.cut t) y):= legal_fun fun _ _ k => l.map (X.legal.map k)
  rw [w.lift z _ m.neg m a,funext fun y => w.lift z (fun x => h x y) m.neg m (b y)]
  unfold lineInt
  have l₀:= l.app (legal_auto (⊤: V.Sub))
  have l₁:= l.app (legal_auto (⊥: V.Sub))
  have l₂: Legal (fun y => G.res (-r) * h ⊤ y) :=
    legal_fun fun _ _ p => (Scale.legal_mul.map (legal_auto _ _)).app (l₀.map p)
  have l₃: Legal (fun y => G.res r * h ⊥ y) :=
    legal_fun fun _ _ p => (Scale.legal_mul.map (legal_auto _ _)).app (l₁.map p)
  have l₄: Legal (fun y => G.res (-r) * h ⊤ y - G.res r * h ⊥ y) :=
    legal_fun fun _ _ p => (Scale.legal_sub.map (l₂.map p)).app (l₃.map p)
  have l₅: Legal (fun y => reval (G.line (-r) r m.neg m) (fun t => h (X.cut t) y)) :=
    legal_fun fun _ _ p => plot_reval (legal_auto (fixed ℝ) _) (legal_auto (G.line (-r) r m.neg m) _)
      (plot_fun fun _ q _ t => (c.map t).app (p.reindex q))
  rw [Y.lift_add _ _ l₄ l₅,Y.lift_sub _ _ l₂ l₃,Y.lift_mul _ _ l₀,Y.lift_mul _ _ l₁,
    Y.lift_mix _ (fun t y => h (X.cut t) y) c]

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

end
end

-- OAI.NumberTheory.RankCircuits.Flags.Leakage

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj

open NSA Growth

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {W U : C.Obj} (X Y : V.Flag)

namespace Flag
set_option synthInstance.maxSize 2048 in
def tr := X.lift Sub.dim

set_option synthInstance.maxSize 2048 in
theorem legal_tr : Legal (@tr G κ C) := by
  exact legal_fun fun _ _ v => plot_fun fun _ r _ p =>
    ((legal_lift.map (v.reindex r)).app p).app (Sub.legal_dim.map (v.reindex r))

end Flag
set_option synthInstance.maxSize 2048 in
def Flag.over := X.cross Y Sub.leak
namespace Flag

set_option synthInstance.maxSize 2048 in
def d₁ := X.over Y + Y.over X

set_option synthInstance.maxSize 2048 in
def leak (X : V.Flag) (f : (Hom V W)) (Y : W.Flag) :=
  X.cross Y fun x y => (f.image x).leak y

set_option synthInstance.maxSize 2048 in
theorem legal_over : Legal (@Flag.over G κ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ p => plot_fun fun _ q _ h => ?_
  have u := (v.reindex r).reindex q
  exact ((((legal_cross.map u).app u).app (p.reindex q)).app h).app (Sub.legal_leak.map u)

set_option synthInstance.maxSize 2048 in
theorem legal_d₁ : Legal (@d₁ G κ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ p => plot_fun fun _ q _ h => ?_
  have a := legal_over.map ((v.reindex r).reindex q)
  exact (Scale.legal_add.map ((a.app (p.reindex q)).app h)).app ((a.app h).app (p.reindex q))

set_option synthInstance.maxSize 2048 in
theorem legal_leak : Legal (@leak G κ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ w => plot_fun fun _ q _ p =>
    plot_fun fun _ s _ f => plot_fun fun _ t _ h => ?_
  have a := (((v.reindex r).reindex q).reindex s).reindex t
  have b := ((w.reindex q).reindex s).reindex t
  have m := ((Hom.legal_image.map a).app b).app (f.reindex t)
  exact ((((legal_cross.map a).app b).app ((p.reindex s).reindex t)).app h).app
    (plot_fun fun _ z _ e => (Sub.legal_leak.map (b.reindex z)).app ((m.reindex z).app e))

set_option synthInstance.maxSize 2048 in
def overDensity := X.crossDensity Y Sub.leak (Sub.legal_leak.app (legal_auto V))

set_option synthInstance.maxSize 2048 in
theorem legal_overDensity : Legal (@overDensity G κ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ p => plot_fun fun _ q _ h => ?_
  have u := (v.reindex r).reindex q
  unfold overDensity
  exact (((((legal_crossDensity.map u).app u).app (p.reindex q)).app h).app
    (Sub.legal_leak.map u)).app (plot_proof _)

set_option synthInstance.maxSize 2048 in
theorem overDensity_val (t) :
    X.overDensity Y t = (X.cut t).leak (Y.cut t) := by
  rw [overDensity,crossDensity_val,Sub.leak_self,sub_zero]

set_option synthInstance.maxSize 2048 in
theorem over_layer : X.over Y = (X.overDensity Y).integral :=
  cross_layer ..

set_option synthInstance.maxSize 2048 in
def leakDensity (X : V.Flag) (f : (Hom V W)) (Y : W.Flag) :=
  X.crossDensity Y (fun x y => (f.image x).leak y)
    (legal_fun fun P _ e => (Sub.legal_leak.map (legal_auto W P)).app
      ((((Hom.legal_image.map (legal_auto V P)).app (legal_auto W P)).app (legal_auto f P)).app e))

set_option synthInstance.maxSize 2048 in
theorem legal_leakDensity : Legal (@leakDensity G κ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ w => plot_fun fun _ q _ p =>
    plot_fun fun _ s _ f => plot_fun fun _ t _ h => ?_
  have a := (((v.reindex r).reindex q).reindex s).reindex t
  have b := ((w.reindex q).reindex s).reindex t
  have m := ((Hom.legal_image.map a).app b).app (f.reindex t)
  unfold leakDensity
  exact (((((legal_crossDensity.map a).app b).app ((p.reindex s).reindex t)).app h).app
    (plot_fun fun _ z _ e => (Sub.legal_leak.map (b.reindex z)).app
      ((m.reindex z).app e))).app (plot_proof _)

set_option synthInstance.maxSize 2048 in
theorem leakDensity_val (f : (Hom V W)) (Z : W.Flag) (t) :
    X.leakDensity f Z t = (f.image (X.cut t)).leak (Z.cut t) := by
  rw [leakDensity,crossDensity_val,cut_zero,cut_zero]
  split <;> simp

set_option synthInstance.maxSize 2048 in
theorem leak_layer (f : (Hom V W)) (Z : W.Flag) :
    X.leak f Z = (X.leakDensity f Z).integral := cross_layer ..

set_option synthInstance.maxSize 2048 in
@[simp] theorem tr_zero : (0 : V.Flag).tr = 0 := lift_zero _

set_option synthInstance.maxSize 2048 in
@[simp] theorem tr_const (a ma) : (V.const a ma).tr = G.res a * V.dim := by
  rw [tr,lift_const _ _ _ (Sub.legal_dim.app (legal_auto V))]; simp

set_option synthInstance.maxSize 2048 in
theorem tr_layer (P : V.Flag) :
    P.tr = (P.density Sub.dim (Sub.legal_dim.app (legal_auto V))).integral :=
  P.lift_layer _ _

theorem tr_sort : (X ⊓ Y).tr + (X ⊔ Y).tr = X.tr + Y.tr := by
  simp only [tr_layer,← Piece.integral_add]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp only [Piece.add_val,density_val,cut_inf,cut_sup]
  linarith [Sub.dim_inf_add_sup (X.cut t) (Y.cut t)]

set_option synthInstance.maxSize 2048 in
theorem over_eq : X.over Y = (X ⊔ Y).tr - Y.tr := by
  rw [over_layer,tr_layer,tr_layer,← Piece.integral_sub]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [overDensity_val,Piece.sub_val,density_val,density_val,cut_sup,Sub.leak_eq]
  ring

set_option synthInstance.maxSize 2048 in
theorem over_eq' : X.over Y = X.tr - (X ⊓ Y).tr := by
  rw [over_eq]; linarith [X.tr_sort Y]

set_option synthInstance.maxSize 2048 in
theorem over_nonneg : 0 ≤ X.over Y := by
  rw [over_layer,← Piece.integral_zero]
  apply Piece.integral_le
  intro t
  simp only [Piece.zero_val,overDensity_val]
  exact Sub.leak_nonneg ..

set_option synthInstance.maxSize 2048 in
theorem over_triangle (Z : V.Flag) : X.over Z ≤ X.over Y + Y.over Z :=
  by
  rw [over_layer,over_layer,over_layer,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,overDensity_val]
  exact Sub.leak_triangle ..

set_option synthInstance.maxSize 2048 in
@[simp] theorem over_self : X.over X = 0 := by rw [over_eq,sup_idem,sub_self]

set_option synthInstance.maxSize 2048 in
theorem d₁_nonneg : 0 ≤ X.d₁ Y := add_nonneg (over_nonneg ..) (over_nonneg ..)

set_option synthInstance.maxSize 2048 in
theorem d₁_comm : X.d₁ Y = Y.d₁ X := add_comm ..

set_option synthInstance.maxSize 2048 in
@[simp] theorem d₁_self : X.d₁ X = 0 := by simp [d₁]

set_option synthInstance.maxSize 2048 in
theorem d₁_triangle (Z : V.Flag) : X.d₁ Z ≤ X.d₁ Y + Y.d₁ Z := by
  unfold d₁; linarith [X.over_triangle Y Z, Z.over_triangle Y X]

set_option synthInstance.maxSize 2048 in
theorem over_le_d₁ : X.over Y ≤ X.d₁ Y := le_add_of_nonneg_right (over_nonneg ..)

set_option synthInstance.maxSize 2048 in
theorem tr_sub_le_over : X.tr - Y.tr ≤ X.over Y := by
  rw [over_eq]
  refine sub_le_sub ?_ le_rfl
  rw [tr_layer,tr_layer]
  apply Piece.integral_le
  intro t
  rw [density_val,density_val,cut_sup]
  exact sub_le_sub (Sub.dim_mono le_sup_left) le_rfl

variable {X Y}

set_option synthInstance.maxSize 2048 in
theorem tr_mono (h : X ≤ Y) : X.tr ≤ Y.tr :=
  by
  rw [tr_layer,tr_layer]
  apply Piece.integral_le
  intro t
  simp only [density_val]
  exact sub_le_sub (Sub.dim_mono (h t)) le_rfl

set_option synthInstance.maxSize 2048 in
theorem over_of_le (h : X ≤ Y) : X.over Y = 0 := by rw [over_eq,sup_eq_right.mpr h,sub_self]

set_option synthInstance.maxSize 2048 in
theorem over_mono_left (h : X ≤ Y) (Z) : X.over Z ≤ Y.over Z :=
  by
  rw [over_layer,over_layer]
  apply Piece.integral_le
  intro t
  simp only [overDensity_val]
  exact Sub.leak_mono_left (h t) _

set_option synthInstance.maxSize 2048 in
theorem over_anti_right (Z : V.Flag) (h : X ≤ Y) : Z.over Y ≤ Z.over X :=
  by
  rw [over_layer,over_layer]
  apply Piece.integral_le
  intro t
  simp only [overDensity_val]
  exact Sub.leak_anti_right _ (h t)

set_option synthInstance.maxSize 2048 in
theorem d₁_of_le (h : X ≤ Y) : X.d₁ Y = Y.tr - X.tr := by
  rw [d₁,over_of_le h, zero_add, over_eq, sup_eq_left.mpr h]

set_option synthInstance.maxSize 2048 in
theorem dim_sort (x y z w : V.Sub) :
    (x ⊓ y).dim + (z ⊓ w).dim ≤
      (x ⊓ z ⊓ (y ⊓ w)).dim + ((x ⊔ z) ⊓ (y ⊔ w)).dim := by
  rw [← Sub.dim_inf_add_sup, inf_inf_inf_comm]
  exact add_le_add le_rfl (Sub.dim_mono (sup_le (inf_le_inf le_sup_left le_sup_left)
    (inf_le_inf le_sup_right le_sup_right)))

set_option synthInstance.maxSize 2048 in
theorem cut_leak_sort (x y z w : V.Sub) :
    (x ⊓ z).leak (y ⊓ w) + (x ⊔ z).leak (y ⊔ w) ≤ x.leak y + z.leak w := by
  unfold Sub.leak; linarith [dim_sort x y z w, x.dim_inf_add_sup z]

set_option synthInstance.maxSize 2048 in
theorem cut_image_leak_sort (f : (Hom V W)) (x z : V.Sub) (y w : W.Sub) :
    (f.image (x ⊓ z)).leak (y ⊓ w) + (f.image (x ⊔ z)).leak (y ⊔ w) ≤
      (f.image x).leak y + (f.image z).leak w := by
  rw [Hom.image_sup]
  exact le_trans (add_le_add (Sub.leak_mono_left
    (le_inf (f.image_mono inf_le_left) (f.image_mono inf_le_right)) _) le_rfl)
    (cut_leak_sort ..)

set_option synthInstance.maxSize 2048 in
theorem cut_image_leak_comp (f : (Hom V W)) (g : (Hom W U))
    (x : V.Sub) (y : W.Sub) (z : U.Sub) :
    ((g.comp f).image x).leak z ≤ (f.image x).leak y + (g.image y).leak z := by
  rw [Hom.image_comp]
  exact (Sub.leak_triangle _ (g.image y) _).trans (add_le_add (g.leak_image_le ..) le_rfl)

set_option synthInstance.maxSize 2048 in
theorem cut_image_leak_add (f g : (Hom V W)) (x : V.Sub) (y : W.Sub) :
    ((f+g).image x).leak y ≤ (f.image x).leak y + (g.image x).leak y := by
  have h : (f+g).image x ≤ f.image x ⊔ g.image x := Hom.image_le_iff.mpr fun _ p => by
    rw [Hom.add_apply]
    exact Sub.mem_sup.mpr ⟨_,f.mem_image_of_mem p,_,g.mem_image_of_mem p,rfl⟩
  exact (Sub.leak_mono_left h y).trans (by simpa using Sub.leak_sup_le (f.image x) (g.image x) y y)

set_option synthInstance.maxSize 2048 in
theorem over_sort (X Y Z T : V.Flag) :
    (X ⊓ Z).over (Y ⊓ T) + (X ⊔ Z).over (Y ⊔ T) ≤ X.over Y + Z.over T := by
  rw [over_layer,over_layer,over_layer,over_layer,← Piece.integral_add,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,overDensity_val,cut_inf,cut_sup]
  exact cut_leak_sort ..

set_option synthInstance.maxSize 2048 in
theorem leak_sort (f : (Hom V W)) (X Z : V.Flag) (Y T : W.Flag) :
    (X ⊓ Z).leak f (Y ⊓ T) + (X ⊔ Z).leak f (Y ⊔ T) ≤ X.leak f Y + Z.leak f T := by
  rw [leak_layer,leak_layer,leak_layer,leak_layer,← Piece.integral_add,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,leakDensity_val,cut_inf,cut_sup]
  exact cut_image_leak_sort ..

set_option synthInstance.maxSize 2048 in
@[simp] theorem leak_id : X.leak (Hom.id V) Y = X.over Y := by
  rw [leak_layer,over_layer]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp only [leakDensity_val,overDensity_val]
  have e : (Hom.id V).image (X.cut t) = X.cut t := by apply Sub.ext; intro; simp [Hom.mem_image]
  rw [e]

variable (X) (f : (Hom V W)) (Z : W.Flag)

set_option synthInstance.maxSize 2048 in
theorem leak_nonneg : 0 ≤ X.leak f Z := by
  rw [leak_layer,← Piece.integral_zero]
  apply Piece.integral_le
  intro t
  simp only [Piece.zero_val,leakDensity_val]
  exact Sub.leak_nonneg ..

set_option synthInstance.maxSize 2048 in
@[simp] theorem leak_zero : X.leak 0 Z = 0 := by
  rw [leak_layer,← Piece.integral_zero]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp only [leakDensity_val,Piece.zero_val]
  rw [Sub.leak_eq_zero,Hom.image_le_iff]
  simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem leak_neg : X.leak (-f) Z = X.leak f Z := by
  rw [leak_layer,leak_layer]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp only [leakDensity_val]
  have e : (-f).preimage (Z.cut t) = f.preimage (Z.cut t) := by apply Sub.ext; intro; simp
  rw [Hom.leak_image, Hom.leak_image, e]

set_option synthInstance.maxSize 2048 in
theorem leak_add (g : (Hom V W)) : X.leak (f+g) Z ≤ X.leak f Z + X.leak g Z :=
  by
  rw [leak_layer,leak_layer,leak_layer,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,leakDensity_val]
  exact cut_image_leak_add ..

set_option synthInstance.maxSize 2048 in
theorem leak_comp (g : (Hom W U)) (T : U.Flag) : X.leak (g.comp f) T ≤ X.leak f Z + Z.leak g T :=
  by
  rw [leak_layer,leak_layer,leak_layer,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,leakDensity_val]
  exact cut_image_leak_comp ..

set_option synthInstance.maxSize 2048 in
theorem leak_triangle (Y : V.Flag) (T : W.Flag) : X.leak f Z ≤ X.over Y + Y.leak f T + T.over Z :=
  by
  rw [leak_layer,over_layer,leak_layer,over_layer,← Piece.integral_add,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,leakDensity_val,overDensity_val]
  refine (Sub.leak_triangle _ _ _).trans (add_le_add ?_ le_rfl)
  exact (Sub.leak_triangle _ _ _).trans (add_le_add (f.leak_image_le ..) le_rfl)

set_option synthInstance.maxSize 2048 in
theorem leak_eq_zero (h : ∀ t, f.image (X.cut t) ≤ Z.cut t) : X.leak f Z = 0 :=
  by
  rw [leak_layer,← Piece.integral_zero]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp only [leakDensity_val,Piece.zero_val]
  exact Sub.leak_eq_zero.mpr (h t)

variable {X Z} {a b : (fixed Real)}

set_option synthInstance.maxSize 2048 in
theorem Within.leak_le_rank (hx : X.Within a b) (hz : Z.Within a b)
    (ma : G.Mod a := by assumption) (mb : G.Mod b := by assumption) :
    X.leak f Z ≤ max (G.res b - G.res a) 0 * f.rank := by
  rw [← Piece.integral_pulse _ _ ma mb]
  rw [leak_layer]
  apply Piece.integral_le
  intro t
  simp only [leakDensity_val,Piece.pulse_val]
  split
  · exact (Sub.leak_le_dim ..).trans (Sub.dim_mono (f.image_le_range _))
  · next h =>
      rcases le_or_gt t a with e|e
      · simp [hz.low e]
      · simp [hx.high (not_le.mp (mt (And.intro e) h))]

set_option synthInstance.maxSize 2048 in
theorem Within.over_le_dim (hx : X.Within a b) (hy : Y.Within a b)
    (ma : G.Mod a := by assumption) (mb : G.Mod b := by assumption) :
    X.over Y ≤ max (G.res b - G.res a) 0 * V.dim :=
  calc
    _ = X.leak (Hom.id _) Y := leak_id.symm
    _ ≤ _ := (hx.leak_le_rank _ hy ma mb).trans (mul_le_mul_of_nonneg_left
      ((Hom.id _).rank_le_left) (le_max_right ..))

set_option synthInstance.maxSize 2048 in
theorem lift_sub_le (X Y : V.Flag) (h : V.Sub → G.R) (k : G.R)
    (slope : ∀ x y, x ≤ y → |h y - h x| ≤ k * (y.dim - x.dim))
    (l : Legal h := by assumption) :
    X.lift h - Y.lift h ≤ k * X.d₁ Y := by
  rw [lift_layer X h l,lift_layer Y h l,d₁,over_layer,over_layer,← Piece.integral_sub,← Piece.integral_add,← Piece.integral_smul]
  apply Piece.integral_le
  intro t
  simp only [Piece.sub_val,Piece.smul_val,Piece.add_val,density_val,overDensity_val]
  unfold Sub.leak
  rw [inf_comm (Y.cut t)]
  have l₁ := (abs_le.mp (slope (X.cut t ⊓ Y.cut t) _ inf_le_left)).2
  have l₂ := (abs_le.mp (slope (X.cut t ⊓ Y.cut t) _ inf_le_right)).1
  rw [mul_add]
  linarith only [l₁,l₂]

end Flag
end OAI.NumberTheory.RankCircuits.HX.Obj

end
end

-- OAI.NumberTheory.RankCircuits.Flags.Move

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj

open NSA Growth

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {W U : C.Obj} (u : (Iso V W)) (X Y : V.Flag)

namespace Iso

set_option synthInstance.maxSize 2048 in
def cutMap : CutMap V W :=
  ⟨u.image,fun _ _ => u.hom.image_mono,by simp,u.surjective.range,
    ((Hom.legal_image.app (legal_auto V)).app (legal_auto W)).app (legal_auto u.hom)⟩

set_option synthInstance.maxSize 2048 in
def move := u.cutMap.map X

set_option synthInstance.maxSize 2048 in
theorem legal_cutMap : Legal (@cutMap G κ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ w => plot_fun fun _ q _ i => ?_
  have a := (v.reindex r).reindex q
  have b := w.reindex q
  exact ((Hom.legal_image.map a).app b).app (((legal_hom.map a).app b).app i)

set_option synthInstance.maxSize 2048 in
theorem legal_move : Legal (@move G κ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ w => plot_fun fun _ q _ i =>
    plot_fun fun _ z _ h => ?_
  have a := ((v.reindex r).reindex q).reindex z
  have b := (w.reindex q).reindex z
  exact (((CutMap.legal_map.map a).app b).app
    (((legal_cutMap.map a).app b).app (i.reindex z))).app h

set_option synthInstance.maxSize 2048 in
@[simp] theorem cut_move (t) : (u.move X).cut t = u.image (X.cut t) := rfl

set_option synthInstance.maxSize 2048 in
theorem lift_move (h : W.Sub → G.R) (l : Legal h := by assumption) :
    (u.move X).lift h = X.lift (fun a => h (u.image a)) := by
  have k : Legal (fun a => h (u.image a)) :=
    legal_fun fun _ _ e => l.map (u.cutMap.legal.map e)
  rw [Flag.lift_layer _ _ l,Flag.lift_layer _ _ k]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [Flag.density_val,Flag.density_val,cut_move,Flag.cut_zero,Flag.cut_zero]
  split
  · rw [show u.image ⊤ = ⊤ from u.surjective.range]
  · simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_refl : (refl V).move X = X := by apply Flag.ext; intro t; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_trans (v : (Iso W U)) : (u.trans v).move X = v.move (u.move X) :=
  by apply Flag.ext; intro t; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem symm_move_move : u.symm.move (u.move X) = X := by rw [← move_trans]; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_symm_move (Z) : u.move (u.symm.move Z) = Z := by rw [← move_trans]; simp

set_option synthInstance.maxSize 2048 in
theorem move_mono : Monotone u.move := u.cutMap.map_mono

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_le_move : u.move X ≤ u.move Y ↔ X ≤ Y :=
  forall_congr' fun _ => u.image_le_image

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_inj : u.move X = u.move Y ↔ X = Y := by
  simp only [le_antisymm_iff,move_le_move]

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_inf : u.move (X ⊓ Y) = u.move X ⊓ u.move Y := by apply Flag.ext; intro t; simp [image_inf]

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_sup : u.move (X ⊔ Y) = u.move X ⊔ u.move Y := by apply Flag.ext; intro t; simp [Hom.image_sup]

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_zero : u.move 0 = 0 := u.cutMap.map_zero

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_const (a ma) : u.move (V.const a ma) = W.const a ma := u.cutMap.map_const ..

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_shift (a ma) : u.move (X.shift a ma) = (u.move X).shift a ma :=
  u.cutMap.map_shift ..

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_scale (a ma) : u.move (X.scale a ma) = (u.move X).scale a ma :=
  u.cutMap.map_scale ..

set_option synthInstance.maxSize 2048 in
@[simp] theorem tr_move : (u.move X).tr = X.tr := by rw [Flag.tr,u.lift_move X _ (Sub.legal_dim.app (legal_auto W)),Flag.tr]; simp

set_option synthInstance.maxSize 2048 in
@[simp] theorem over_move : (u.move X).over (u.move Y) = X.over Y := by rw [Flag.over_eq,Flag.over_eq,← move_sup,tr_move,tr_move]

set_option synthInstance.maxSize 2048 in
@[simp] theorem d₁_move : (u.move X).d₁ (u.move Y) = X.d₁ Y := by simp [Flag.d₁]

set_option synthInstance.maxSize 2048 in
theorem leak_eq_over (Z) : X.leak u.hom Z = (u.move X).over Z := by
  rw [Flag.leak_layer,Flag.over_layer]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [Flag.leakDensity_val,Flag.overDensity_val]
  rfl

set_option synthInstance.maxSize 2048 in
theorem leak_move (f : (Hom W U)) (Z) : (u.move X).leak f Z = X.leak (f.comp u.hom) Z :=
  by
  rw [Flag.leak_layer,Flag.leak_layer]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [Flag.leakDensity_val,Flag.leakDensity_val,cut_move]
  simp [Hom.image_comp]

set_option synthInstance.maxSize 2048 in
theorem leak_move_right (f : (Hom U W)) (Z : U.Flag) :
    Z.leak f (u.move X) = Z.leak (u.symm.hom.comp f) X := by
  rw [Flag.leak_layer,Flag.leak_layer]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [Flag.leakDensity_val,Flag.leakDensity_val,cut_move]
  rw [← u.symm.leak_image]; simp [Hom.image_comp]

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_add : u.move (X+Y) = u.move X + u.move Y := by
  apply Flag.ext; intro t; apply eq_of_forall_ge_iff
  intro a; simp only [cut_move,Hom.image_le,Flag.cut_add_le,← image_inf]

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_seg (t) : u.move (X.seg Y t) = (u.move X).seg (u.move Y) t := by
  simp [Flag.seg]

variable (a b : V.Aut)

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_one : (1 : V.Aut).move X = X := move_refl X

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_mul : (a*b).move X = a.move (b.move X) := move_trans ..

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_inv_move : a⁻¹.move (a.move X) = X := symm_move_move ..

set_option synthInstance.maxSize 2048 in
@[simp] theorem move_move_inv : a.move (a⁻¹.move X) = X := move_symm_move ..

end Iso

namespace Flag

set_option synthInstance.maxSize 2048 in
theorem On.move {X : V.Flag} {s} (h : X.On s) : (u.move X).On s := h.map u.cutMap

set_option synthInstance.maxSize 2048 in
theorem Within.move {X : V.Flag} {a b} (h : X.Within a b) : (u.move X).Within a b :=
  h.map u.cutMap

set_option synthInstance.maxSize 2048 in
instance : MulAction V.Aut V.Flag where
  smul := Iso.move
  one_smul := Iso.move_one
  mul_smul _ _ _ := Iso.move_mul ..

set_option synthInstance.maxSize 2048 in
theorem smul_eq (a : V.Aut) : a • X = a.move X := rfl

set_option synthInstance.maxSize 2048 in
theorem legal_smul : Legal (fun (V : C.Obj) (a : V.Aut) (X : V.Flag) => a • X) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ h => plot_fun fun _ q _ x => ?_
  have a := (v.reindex r).reindex q
  exact (((Iso.legal_move.map a).app a).app (h.reindex q)).app x

end Flag

end OAI.NumberTheory.RankCircuits.HX.Obj

end
end

-- OAI.NumberTheory.RankCircuits.Flags.Frame

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj

open NSA Growth

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

set_option synthInstance.maxSize 2048 in
structure Frame (V : C.Obj) where
  index : NSA.Obj.{0}
  [small : G.Small index]
  pre : index → V.Sub
  post : index → V.Sub
  low : index → V.Sub
  high : index → V.Sub
  legal_pre : Legal pre
  legal_post : Legal post
  legal_low : Legal low
  legal_high : Legal high
  join i : pre i ⊔ low i = post i
  meet i : post i ⊓ high i = pre i
  telescope (h : V.Sub → G.R) (lh : Legal h) :
    Scale.sum (fun i => h (post i) - h (pre i)) = h ⊤ - h ⊥

namespace Frame

open Tally

instance (F : Frame V) : G.Small F.index := F.small

set_option synthInstance.maxSize 2048 in
def gap (h : V.Sub → G.R) (a b : V.Sub) := h (a ⊓ b) + h (a ⊔ b) - h a - h b

set_option synthInstance.maxSize 2048 in
theorem legal_gap : Legal (@gap G κ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ h => plot_fun fun _ q _ a =>
    plot_fun fun _ s _ b => ?_
  have u := ((v.reindex r).reindex q).reindex s
  have k := (h.reindex q).reindex s
  have y := a.reindex s
  have i := k.app (((Sub.legal_inf.map u).app y).app b)
  have j := k.app (((Sub.legal_sup.map u).app y).app b)
  exact (Scale.legal_sub.map ((Scale.legal_sub.map
    ((Scale.legal_add.map i).app j)).app (k.app y))).app (k.app b)

set_option synthInstance.maxSize 2048 in
theorem gap_of_le (h : V.Sub → G.R) {a b} (k : a ≤ b) : gap h a b = 0 := by
  rw [gap,inf_of_le_left k,sup_of_le_right k]; ring

set_option synthInstance.maxSize 2048 in
theorem gap_of_ge (h : V.Sub → G.R) {a b} (k : b ≤ a) : gap h a b = 0 := by
  rw [gap,inf_of_le_right k,sup_of_le_left k]; ring

variable (F : V.Frame)

set_option synthInstance.maxSize 2048 in
def step (h : V.Sub → G.R) (i : F.index) := h (F.post i) - h (F.pre i)

set_option synthInstance.maxSize 2048 in
def mass := F.step Sub.dim

set_option synthInstance.maxSize 2048 in
def defect (h : V.Sub → G.R) (a : V.Sub) :=
  Scale.sum (fun i => gap h (F.pre i) (F.post i ⊓ a))

set_option synthInstance.maxSize 2048 in
theorem legal_step : Legal F.step := by
  exact legal_fun fun _ _ h => plot_fun fun _ r _ i =>
    (Scale.legal_sub.map ((h.reindex r).app (F.legal_post.map i))).app
      ((h.reindex r).app (F.legal_pre.map i))

set_option synthInstance.maxSize 2048 in
theorem legal_mass : Legal F.mass := F.legal_step.app (Sub.legal_dim.app (legal_auto V))

set_option synthInstance.maxSize 2048 in
theorem legal_defect : Legal F.defect := by
  refine legal_fun fun _ _ h => plot_fun fun P r _ b => ?_
  refine ((Scale.legal_sum.map (legal_auto F.index P)).app
    (plot_proof fun _ => F.small)).app ?_
  exact plot_fun fun W q _ i =>
    (((legal_gap.map (legal_auto V W)).app ((h.reindex r).reindex q)).app
      (F.legal_pre.map i)).app (((Sub.legal_inf.map (legal_auto V W)).app
        (F.legal_post.map i)).app (b.reindex q))

set_option synthInstance.maxSize 2048 in
theorem pre_le_post (i) : F.pre i ≤ F.post i := by rw [← F.join]; exact le_sup_left

set_option synthInstance.maxSize 2048 in
theorem low_le_post (i) : F.low i ≤ F.post i := by rw [← F.join]; exact le_sup_right

set_option synthInstance.maxSize 2048 in
theorem pre_le_high (i) : F.pre i ≤ F.high i := by rw [← F.meet]; exact inf_le_right

set_option synthInstance.maxSize 2048 in
theorem sum_step (h : V.Sub → G.R) (l : Legal h := by assumption) :
    Scale.sum (F.step h) = h ⊤ - h ⊥ := F.telescope h l

set_option synthInstance.maxSize 2048 in
@[simp] theorem sum_mass : Scale.sum F.mass = V.dim := by rw [mass,F.sum_step _ (Sub.legal_dim.app (legal_auto V))]; simp

set_option synthInstance.maxSize 2048 in
theorem mass_nonneg (i) : 0 ≤ F.mass i :=
  sub_nonneg.mpr (Sub.dim_mono (F.pre_le_post i))

set_option synthInstance.maxSize 2048 in
theorem post_eq_pre {i} (z : F.mass i = 0) : F.post i = F.pre i := by
  exact (Sub.eq_of_le_of_dim_ge (F.pre_le_post i) (sub_eq_zero.mp z).le).symm

set_option synthInstance.maxSize 2048 in
theorem step_zero {i} (z : F.mass i = 0) (h) : F.step h i = 0 := by simp [step,F.post_eq_pre z]

set_option synthInstance.maxSize 2048 in
theorem cross_zero {i} (h : F.low i ≤ F.high i) : F.mass i = 0 := by
  have k : F.post i ≤ F.high i := by rw [← F.join]; exact sup_le (F.pre_le_high i) h
  rw [mass,step,← F.meet,inf_of_le_left k,sub_self]

set_option synthInstance.maxSize 2048 in
theorem in_step {a : V.Sub} {i} (h : F.low i ≤ a) :
    F.pre i ⊔ (F.post i ⊓ a) = F.post i :=
  le_antisymm (sup_le (F.pre_le_post i) inf_le_left)
    ((F.join i).symm.le.trans (sup_le_sup le_rfl (le_inf (F.low_le_post i) h)))

set_option synthInstance.maxSize 2048 in
theorem outside {a : V.Sub} {i} (h : a ≤ F.high i) : F.post i ⊓ a ≤ F.pre i := by
  rw [← F.meet]; exact inf_le_inf le_rfl h

set_option synthInstance.maxSize 2048 in
theorem defect_bot (h : V.Sub → G.R) (l : Legal h := by assumption) :
    F.defect h ⊥ = 0 := by
  unfold defect
  rw [← mul_zero (G.res (hcard F.index)),← Scale.sum_const]
  apply congrArg Scale.sum
  funext i
  apply gap_of_ge; simp

set_option synthInstance.maxSize 2048 in
theorem defect_top (h : V.Sub → G.R) (l : Legal h := by assumption) :
    F.defect h ⊤ = 0 := by
  unfold defect
  rw [← mul_zero (G.res (hcard F.index)),← Scale.sum_const]
  apply congrArg Scale.sum
  funext i
  exact gap_of_le _ (le_inf (F.pre_le_post i) le_top)

set_option synthInstance.maxSize 2048 in
@[simp] theorem defect_dim (a) : F.defect Sub.dim a = 0 := by
  unfold defect
  rw [← mul_zero (G.res (hcard F.index)),← Scale.sum_const]
  apply congrArg Scale.sum
  funext i
  rw [gap,Sub.dim_inf_add_sup]; ring

set_option synthInstance.maxSize 2048 in
structure Marks (a : V.Sub) (p : F.index → Prop) : Prop where
  legal : Legal p
  yes {i} : p i → F.low i ≤ a
  no {i} : ¬p i → a ≤ F.high i

set_option synthInstance.maxSize 2048 in
theorem marks_top : F.Marks ⊤ (fun _ => True) := ⟨legalK _,fun _ => le_top,by simp⟩

set_option synthInstance.maxSize 2048 in
theorem marks_bot : F.Marks ⊥ (fun _ => False) := ⟨legalK _,by simp,fun _ => bot_le⟩

variable {F} {a b : V.Sub} {p q : F.index → Prop}

set_option synthInstance.maxSize 2048 in
theorem Marks.congr (h : F.Marks a p) (e : ∀ i, p i ↔ q i) : F.Marks a q :=
  (funext fun i => propext (e i)) ▸ h

set_option synthInstance.maxSize 2048 in
theorem Marks.inf (h : F.Marks a p) (k : F.Marks b q) :
    F.Marks (a ⊓ b) (fun i => p i ∧ q i) where
  legal := legal_bin legal_and h.legal k.legal
  yes e := le_inf (h.yes e.1) (k.yes e.2)
  no e := (not_and_or.mp e).elim (fun x => inf_le_left.trans (h.no x))
    (fun x => inf_le_right.trans (k.no x))

set_option synthInstance.maxSize 2048 in
theorem Marks.sup (h : F.Marks a p) (k : F.Marks b q) :
    F.Marks (a ⊔ b) (fun i => p i ∨ q i) where
  legal := legal_bin legal_or h.legal k.legal
  yes e := e.elim (fun x => (h.yes x).trans le_sup_left) (fun x => (k.yes x).trans le_sup_right)
  no e := sup_le (h.no (not_or.mp e).1) (k.no (not_or.mp e).2)

set_option synthInstance.maxSize 2048 in
theorem Marks.formula [DecidablePred p] (m : F.Marks a p)
    (h : V.Sub → G.R) (l : Legal h := by assumption) :
    h a - h ⊥ + F.defect h a = Scale.sum (fun i => if p i then F.step h i else 0) := by
  have lp : Legal p := m.legal
  have k : Legal (fun u => h (u ⊓ a)) :=
    legal_fun fun P _ u => l.map (((Sub.legal_inf.map (legal_auto V P)).app u).app (legal_auto a P))
  have e := F.telescope (fun u => h (u ⊓ a)) k
  rw [top_inf_eq,bot_inf_eq] at e
  have z : Legal (fun i => gap h (F.pre i) (F.post i ⊓ a)) :=
    legal_fun fun P _ i =>
      (((legal_gap.map (legal_auto V P)).app (l P)).app
        (F.legal_pre.map i)).app (((Sub.legal_inf.map (legal_auto V P)).app
          (F.legal_post.map i)).app (legal_auto a P))
  have d : Legal (fun i => h (F.post i ⊓ a) - h (F.pre i ⊓ a)) := F.legal_step.app k
  rw [← e,defect,← Scale.sum_add d z]
  apply congrArg Scale.sum
  funext i
  rw [gap, ← inf_assoc, inf_of_le_left (F.pre_le_post i)]
  split
  · next k => rw [F.in_step (m.yes k),step]; ring
  · next k => rw [sup_of_le_left (F.outside (m.no k))]; ring

set_option synthInstance.maxSize 2048 in
theorem Marks.dim [DecidablePred p] (m : F.Marks a p) :
    a.dim = Scale.sum (fun i => if p i then F.mass i else 0) := by
  simpa [mass] using m.formula Sub.dim (Sub.legal_dim.app (legal_auto V))

set_option synthInstance.maxSize 2048 in
theorem Marks.le_iff (ma : F.Marks a p) (mb : F.Marks b q) :
    a ≤ b ↔ ∀ i, 0 < F.mass i → p i → q i := by
  classical
  refine ⟨fun h i w k => by_contra fun n =>
    w.ne' (F.cross_zero ((ma.yes k).trans (h.trans (mb.no n)))), ?_⟩
  intro h
  apply inf_eq_left.mp
  refine Sub.eq_of_le_of_dim_ge inf_le_left ?_
  have lp : Legal p := ma.legal; have lq : Legal q := mb.legal
  rw [ma.dim,(ma.inf mb).dim]
  apply le_of_eq
  apply congrArg Scale.sum
  funext i
  rcases (F.mass_nonneg i).eq_or_lt with z|z
  · simp [← z]
  by_cases t : p i
  · simp [t,h i z t]
  · simp [t]

end Frame

end OAI.NumberTheory.RankCircuits.HX.Obj

end
end
-- OAI.NumberTheory.RankCircuits.Flags.Code

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Frame

open NSA Growth

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

set_option synthInstance.maxSize 2048 in
structure Code (F : V.Frame) (X : V.Flag) where
  val : F.index → (fixed Real)
  mod (i) : G.Mod (val i)
  legal_val : Legal val
  low (i) : F.low i ≤ X.cut (val i)
  high {i t} : val i < t → X.cut t ≤ F.high i

namespace Code

variable {F : V.Frame} {X Y : V.Flag} (x : F.Code X) (y : F.Code Y)

set_option synthInstance.maxSize 2048 in
def res (i) := G.res' (x.val i) (x.mod i)

set_option synthInstance.maxSize 2048 in
theorem legal_res : Legal x.res := Scale.legal_res_of_mod x.legal_val x.mod

set_option synthInstance.maxSize 2048 in
theorem marks (t) : F.Marks (X.cut t) (fun i => t ≤ x.val i) :=
  ⟨legal_fun fun W _ h => legal_truth.map (Lift.plot_map₂ (fun a b : ℝ => a ≤ b)
    (legal_auto t W) (x.legal_val.map h)),fun h => (x.low _).trans (X.antitone h), fun h => x.high (not_le.mp h)⟩

set_option synthInstance.maxSize 2048 in
theorem le_iff : X ≤ Y ↔ ∀ i, 0 < F.mass i → x.val i ≤ y.val i :=
  ⟨fun h i w => ((x.marks _).le_iff (y.marks _)).mp (h (x.val i)) i w le_rfl,
   fun h t => ((x.marks t).le_iff (y.marks t)).mpr (fun i w k => le_trans k (h i w))⟩

set_option synthInstance.maxSize 2048 in
theorem eq_iff : X = Y ↔ ∀ i, 0 < F.mass i → x.val i = y.val i := by
  rw [le_antisymm_iff,x.le_iff y,y.le_iff x]
  simp only [le_antisymm_iff,forall_and]

set_option synthInstance.maxSize 2048 in
theorem within_iff (a b) :
    X.Within a b ↔ ∀ i, 0 < F.mass i → a ≤ x.val i ∧ x.val i ≤ b := by
  constructor
  · intro h i w
    refine ⟨(F.marks_top.le_iff (x.marks a)).mp (h.low le_rfl).ge i w trivial, ?_⟩
    exact le_of_not_gt fun k =>
      ((x.marks _).le_iff F.marks_bot).mp (h.high k).le i w le_rfl
  · intro h
    constructor
    · intro t ht
      exact top_unique ((F.marks_top.le_iff (x.marks t)).mpr fun i w _ => ht.trans (h i w).1)
    · intro t ht
      exact bot_unique (((x.marks t).le_iff F.marks_bot).mpr fun i w =>
        not_le.mpr ((h i w).2.trans_lt ht))

set_option synthInstance.maxSize 2048 in
theorem box_iff (b) : X.box b ↔ ∀ i, 0 < F.mass i → |x.val i| ≤ b := by
  simp only [Flag.box,x.within_iff,abs_le]

set_option synthInstance.maxSize 2048 in
def Ordered := ∀ i, F.post i ≤ X.cut (x.val i)

end Code

set_option synthInstance.maxSize 2048 in
def const (F : V.Frame) (a) (ma : G.Mod a := by assumption) : F.Code (V.const a ma) where
  val _ := a
  mod _ := ma
  legal_val := legalK _
  low _ := by simp
  high k := by simp [not_le.mpr k]

set_option synthInstance.maxSize 2048 in
def zero (F : V.Frame) : F.Code 0 := F.const 0 G.mod_zero

namespace Code

variable {F : V.Frame} {X Y : V.Flag} (x : F.Code X) (y : F.Code Y)

set_option synthInstance.maxSize 2048 in
def inf : F.Code (X ⊓ Y) where
  val i := min (x.val i) (y.val i)
  mod i := (x.mod i).min (y.mod i)
  legal_val := legal_fun fun _ _ h => Lift.plot_map₂
    (fun a b : ℝ => min a b) (x.legal_val.map h) (y.legal_val.map h)
  low i := ((x.marks _).inf (y.marks _)).yes ⟨min_le_left ..,min_le_right ..⟩
  high k := ((x.marks _).inf (y.marks _)).no (mt le_min_iff.mpr (not_le.mpr k))

set_option synthInstance.maxSize 2048 in
def sup : F.Code (X ⊔ Y) where
  val i := max (x.val i) (y.val i)
  mod i := (x.mod i).max (y.mod i)
  legal_val := legal_fun fun _ _ h => Lift.plot_map₂
    (fun a b : ℝ => max a b) (x.legal_val.map h) (y.legal_val.map h)
  low i := ((x.marks _).sup (y.marks _)).yes (le_max_iff.mp le_rfl)
  high k := ((x.marks _).sup (y.marks _)).no (mt le_max_iff.mpr (not_le.mpr k))

set_option synthInstance.maxSize 2048 in
def combine (f) (h : Flag.CanCombine G f) : F.Code (X.combine Y f h) where
  val i := f (x.val i) (y.val i)
  mod i := h.mod (x.mod i) (y.mod i)
  legal_val := legal_bin h.legal x.legal_val y.legal_val
  low i := (le_inf (x.low i) (y.low i)).trans (Flag.le_cut_combine le_rfl)
  high k := Flag.cut_combine_le.mpr fun a b w =>
    ((x.marks a).inf (y.marks b)).no fun ⟨e,d⟩ => not_le.mpr k (w.trans (h.mono e d))

set_option synthInstance.maxSize 2048 in
def rescore (f m b) (l : Legal f := by assumption) : F.Code (X.rescore f m b l) :=
  x.combine x _ _

set_option synthInstance.maxSize 2048 in
def add : F.Code (X + Y) := x.combine y _ _

set_option synthInstance.maxSize 2048 in
def shift (a) (ma : G.Mod a := by assumption) : F.Code (X.shift a ma) :=
  x.rescore _ _ _ _

set_option synthInstance.maxSize 2048 in
def scale (a) (ma : G.Mod a := by assumption) : F.Code (X.scale a ma) :=
  x.rescore _ _ _ _

set_option synthInstance.maxSize 2048 in
def seg (t) : F.Code (X.seg Y t) :=
  (x.scale _ _).add (y.scale _ _)

set_option synthInstance.maxSize 2048 in
def clamp (a b) (ma : G.Mod a := by assumption) (mb : G.Mod b := by assumption) :
    F.Code (X.clamp a b ma mb) :=
  (x.sup (F.const a ma)).inf (F.const b mb)

set_option synthInstance.maxSize 2048 in
def clip (b) (mb : G.Mod b := by assumption) : F.Code (X.clip b mb) :=
  x.clamp _ _ _ _

set_option synthInstance.maxSize 2048 in
@[simp] theorem val_seg (t i) : (x.seg y t).val i =
    (1 - min (max t 0) 1) * x.val i + min (max t 0) 1 * y.val i := by
  let s := min (max t 0) 1
  change max (1-s) 0 * _ + max s 0 * _ = _
  rw [max_eq_left (sub_nonneg.mpr (min_le_right ..) : 0 ≤ 1-s), max_eq_left (le_min (le_max_right ..) zero_le_one : 0 ≤ s)]

set_option synthInstance.maxSize 2048 in
theorem res_eq (i) : x.res i = G.res (x.val i) := rfl

set_option synthInstance.maxSize 2048 in
@[simp] theorem val_zero (i) : (F.zero).val i = 0 := rfl

set_option synthInstance.maxSize 2048 in
@[simp] theorem val_const (a ma i) : (F.const a ma).val i = a := rfl

set_option synthInstance.maxSize 2048 in
@[simp] theorem val_inf (i) : (x.inf y).val i = min (x.val i) (y.val i) := rfl

set_option synthInstance.maxSize 2048 in
@[simp] theorem val_sup (i) : (x.sup y).val i = max (x.val i) (y.val i) := rfl

set_option synthInstance.maxSize 2048 in
@[simp] theorem val_add (i) : (x.add y).val i = x.val i + y.val i := rfl

set_option synthInstance.maxSize 2048 in
@[simp] theorem val_shift (a ma i) : (x.shift a ma).val i = x.val i + a := rfl

set_option synthInstance.maxSize 2048 in
@[simp] theorem val_scale (a ma i) : (x.scale a ma).val i = max a 0 * x.val i := rfl

set_option synthInstance.maxSize 2048 in
@[simp] theorem val_clamp (a b ma mb i) : (x.clamp a b ma mb).val i = min (max (x.val i) a) b :=
  rfl

set_option synthInstance.maxSize 2048 in
@[simp] theorem val_clip (b mb i) : (x.clip b mb).val i = min (max (x.val i) (-b)) b := rfl

set_option synthInstance.maxSize 2048 in
@[simp] theorem val_combine (f h i) : (x.combine y f h).val i = f (x.val i) (y.val i) := rfl

set_option synthInstance.maxSize 2048 in
@[simp] theorem val_rescore (f m b l i) : (x.rescore f m b l).val i = f (x.val i) := rfl

set_option synthInstance.maxSize 2048 in
@[simp] theorem res_zero (i) : (F.zero).res i = 0 := Scale.res_zero

set_option synthInstance.maxSize 2048 in
@[simp] theorem res_const (a ma i) : (F.const a ma).res i = (G.res a) := rfl

set_option synthInstance.maxSize 2048 in
@[simp] theorem res_inf (i) : (x.inf y).res i = min (x.res i) (y.res i) :=
  Scale.res_min (x.mod i) (y.mod i)

set_option synthInstance.maxSize 2048 in
@[simp] theorem res_sup (i) : (x.sup y).res i = max (x.res i) (y.res i) :=
  Scale.res_max (x.mod i) (y.mod i)

set_option synthInstance.maxSize 2048 in
@[simp] theorem res_add (i) : (x.add y).res i = x.res i + y.res i :=
  Scale.res_add (x.mod i) (y.mod i)

set_option synthInstance.maxSize 2048 in
@[simp] theorem res_shift (a ma i) : (x.shift a ma).res i = x.res i + (G.res a) :=
  Scale.res_add (x.mod i) ma

set_option synthInstance.maxSize 2048 in
@[simp] theorem res_scale (a ma i) : (x.scale a ma).res i = max (G.res a) 0 * x.res i := by
  rw [res_eq,val_scale,Scale.res_mul (ma.max G.mod_zero) (x.mod i),
    Scale.res_max ma G.mod_zero,Scale.res_zero,res_eq]

set_option synthInstance.maxSize 2048 in
@[simp] theorem res_clamp (a b ma mb i) :
    (x.clamp a b ma mb).res i = min (max (x.res i) (G.res a)) (G.res b) := by
  simp [clamp,Flag.clamp]

set_option synthInstance.maxSize 2048 in
@[simp] theorem res_clip (b mb i) :
    (x.clip b mb).res i = min (max (x.res i) (-G.res b)) (G.res b) := by
  simp [clip,Flag.clip,Scale.res_neg]

set_option synthInstance.maxSize 2048 in
@[simp] theorem res_seg (t i) : (x.seg y t).res i =
    (1 - G.res (min (max t 0) 1)) * x.res i + G.res (min (max t 0) 1) * y.res i := by
  let s := min (max t 0) 1
  have m : G.Mod s := Flag.factorMod G t
  simp only [res_eq,val_seg]
  rw [Scale.res_add ((G.mod_one.sub m).mul (x.mod i)) (m.mul (y.mod i)),
    Scale.res_mul (G.mod_one.sub m) (x.mod i),Scale.res_mul m (y.mod i),
    Scale.res_sub G.mod_one m,Scale.res_one]

variable {x}

set_option synthInstance.maxSize 2048 in
theorem Ordered.rescore (o : x.Ordered) (f m b l) : (x.rescore f m b l).Ordered :=
  fun i => (o i).trans (Flag.le_cut_rescore le_rfl)

set_option synthInstance.maxSize 2048 in
theorem Ordered.scale (o : x.Ordered) (a) (ma : G.Mod a := by assumption) :
    (x.scale a ma).Ordered := o.rescore _ _ _ _

set_option synthInstance.maxSize 2048 in
theorem Ordered.shift (o : x.Ordered) (a) (ma : G.Mod a := by assumption) :
    (x.shift a ma).Ordered := o.rescore _ _ _ _

open Tally

set_option synthInstance.maxSize 2048 in
theorem Ordered.defect_zero (o : x.Ordered) (h : V.Sub → G.R) (t)
    (l : Legal h := by assumption) : F.defect h (X.cut t) = 0 := by
  unfold defect
  rw [← mul_zero (G.res (hcard F.index)),← Scale.sum_const]
  apply congrArg Scale.sum
  funext i
  rcases le_or_gt t (x.val i) with e|e
  · rw [inf_of_le_left ((o i).trans (X.antitone e))]
    exact gap_of_le _ (F.pre_le_post i)
  · exact gap_of_ge _ (F.outside (x.high e))

variable (x)

set_option synthInstance.maxSize 2048 in
theorem lift_eq (h : V.Sub → G.R) (w : F.index → G.R)
    (e : ∀ {a p} [DecidablePred p], F.Marks a p →
      h a - h ⊥ = Scale.sum (fun i => if p i then w i else 0))
    (lh : Legal h := by assumption) (lw : Legal w := by assumption) :
    X.lift h = Scale.sum (fun i => x.res i * w i) := by
  have eq : (fun i => x.res i * w i) =
      fun i => (Piece.stair (x.val i) (x.mod i) (w i)).integral :=
    funext fun i => (Piece.integral_stair ..).symm
  have L : Legal (fun i => Piece.stair (x.val i) (x.mod i) (w i)) :=
    legal_fun fun _ _ k => ((Piece.legal_stair.map (x.legal_val.map k)).app
      (plot_proof _)).app (lw.map k)
  have := G.small_hFinite F.index
  let μ := HMeasure.count (HFinset.univ F.index)
  have m : HMeasure.SlimSupport μ := G.count_slim _
  rw [eq,Flag.lift_layer _ _ lh]
  refine Eq.trans ?_ (Piece.integral_mix μ _ L)
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [Flag.density_val,Piece.Layer.mix_val]
  change h (X.cut t) - h ((0 : V.Flag).cut t) =
    Scale.sum (fun i => Piece.stair (x.val i) (x.mod i) (w i) t)
  rw [← sub_sub_sub_cancel_right _ _ (h ⊥),e (x.marks t),e (F.zero.marks t)]
  have : Testable F.index := Scale.Small.testable G _
  have a := legal_switch (x.marks t).legal lw (legalK (0 : G.R))
  have b := legal_switch (F.zero.marks t).legal lw (legalK (0 : G.R))
  rw [← Scale.sum_sub a b]
  apply congrArg Scale.sum
  funext i
  exact (Piece.stair_val ..).symm

set_option synthInstance.maxSize 2048 in
theorem lift_defect (h : V.Sub → G.R) (l : Legal h := by assumption) :
    X.lift h + X.lift (F.defect h) = Scale.sum (fun i => x.res i * F.step h i) := by
  have d := F.legal_defect.app l
  rw [← Flag.lift_add _ _ _ l d]
  refine x.lift_eq _ _ ?_ (legal_fun fun _ _ p => (Scale.legal_add.map (l.map p)).app (d.map p)) (F.legal_step.app l)
  intro a p _ m
  rw [← m.formula h l, F.defect_bot h l]
  ring

set_option synthInstance.maxSize 2048 in
theorem Ordered.lift {x : F.Code X} (o : x.Ordered)
    (h : V.Sub → G.R) (l : Legal h := by assumption) :
    X.lift h = Scale.sum (fun i => x.res i * F.step h i) := by
  rw [← x.lift_defect h l,left_eq_add,Flag.lift_layer _ _ (F.legal_defect.app l),
    ← Piece.integral_zero]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [Flag.density_val,Piece.zero_val,o.defect_zero h t l,Flag.cut_zero]
  split <;> simp [F.defect_bot h l,F.defect_top h l]

set_option synthInstance.maxSize 2048 in
theorem lift_add (o : (x.add y).Ordered)
    (h : V.Sub → G.R) (l : Legal h := by assumption) :
    (X+Y).lift h =
      (X.lift h + X.lift (F.defect h)) + (Y.lift h + Y.lift (F.defect h)) := by
  have d := F.legal_step.app l
  rw [o.lift h l,x.lift_defect h l,y.lift_defect h l,
    ← Scale.sum_add (legal_bin Scale.legal_mul x.legal_res d) (legal_bin Scale.legal_mul y.legal_res d)]
  apply congrArg Scale.sum
  funext i
  rw [res_add,add_mul]

set_option synthInstance.maxSize 2048 in
theorem tr : X.tr = Scale.sum (fun i => x.res i * F.mass i) := by
  refine x.lift_eq Sub.dim F.mass ?_ (Sub.legal_dim.app (legal_auto V)) F.legal_mass
  intro _ _ _ m
  rw [Sub.dim_bot,sub_zero,m.dim]

end Code

end OAI.NumberTheory.RankCircuits.HX.Obj.Frame

end
end

-- OAI.NumberTheory.RankCircuits.Flags.Apartment

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag

open NSA Growth

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {X Y : V.Flag} {s r : Grain G} {t : (fixed Real)}

set_option synthInstance.maxSize 2048 in
def aboveStd (p : Finset ℝ) (t : ℝ) : ℝ :=
  let z := p.filter (t < ·)
  if h : z.Nonempty then z.min' h else t+1

theorem std_spec (s : Finset ℝ) (t : ℝ) :
    t < aboveStd s t ∧ ∀ a ∈ s, t < a → aboveStd s t ≤ a := by
  unfold aboveStd
  dsimp only
  split
  · exact ⟨(Finset.mem_filter.mp (Finset.min'_mem ..)).2, fun a m l =>
      Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨m,l⟩)⟩
  · next h =>
      exact ⟨lt_add_one _, fun a m l => (h ⟨a,Finset.mem_filter.mpr ⟨m,l⟩⟩).elim⟩

def above (s : Grain G) (t : Hy ℝ) : Hy ℝ := Lift.map₂ aboveStd s.pointSet t

theorem legal_above : Legal (@above G) :=
  legal_fun fun _ _ h => plot_fun fun _ r _ k =>
    Lift.plot_map₂ aboveStd (Grain.legal_pointSet.map (h.reindex r)) k

open NSA.ShelfModel NSA.Transfer Filter in
theorem above_spec (s : Grain G) (t) :
    t < above s t ∧ ∀ a ∈ s, t < a → above s t ≤ a := by
  obtain ⟨j,S,w⟩ := (rep_hFinset (rep_std .first ℝ)).exists_rep s.points
  obtain ⟨r,T,z⟩ := (rep_std j.stage ℝ).exists_rep t
  have h := w.reidx r
  have d := Lift.rep_map₂ aboveStd (s.point_rep h) z
  refine ⟨(plt z d).mpr (Eventually.of_forall fun i => (std_spec _ _).1),?_⟩
  intro a e b
  obtain ⟨q,A,f⟩ := (rep_std r.stage ℝ).exists_rep a
  apply (ple (d.reidx q) f).mpr
  exact (((HFinset.rep_mem (rep_std _ ℝ) (h.reidx q) f).mp e).and
    ((plt (z.reidx q) f).mp b)).mono fun i g => (std_spec _ _).2 _ g.1 g.2

set_option synthInstance.maxSize 2048 in
def after (X : V.Flag) (t : (fixed Real)) := X.cut (above X.grain.choose t)

set_option synthInstance.maxSize 2048 in
theorem after_is_cut (X : V.Flag) (t) : ∃ a, t < a ∧ X.after t = X.cut a :=
  ⟨_,(above_spec ..).1,rfl⟩

set_option synthInstance.maxSize 2048 in
theorem On.le_cut_above (hx : X.On s) {a} (h : t < a) : X.cut a ≤ X.cut (above s t) :=
  hx.le fun b m l => (above_spec s t).2 b m (h.trans_le l)

set_option synthInstance.maxSize 2048 in
theorem le_after {a} (h : t < a) : X.cut a ≤ X.after t :=
  X.grain.choose_spec.le_cut_above h

set_option synthInstance.maxSize 2048 in
theorem after_le {u} : X.after t ≤ u ↔ ∀ a, t < a → X.cut a ≤ u :=
  ⟨fun k _ h => (le_after h).trans k, fun k => k _ (above_spec ..).1⟩

set_option synthInstance.maxSize 2048 in
theorem after_le_cut : X.after t ≤ X.cut t := after_le.mpr fun _ h => X.antitone h.le

set_option synthInstance.maxSize 2048 in
theorem On.after (hx : X.On s) (t) : X.after t = X.cut (above s t) :=
  le_antisymm (after_le.mpr fun _ => hx.le_cut_above) (le_after (above_spec ..).1)

set_option synthInstance.maxSize 2048 in
theorem legal_after : Legal (@after G κ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ q _ h => plot_fun fun W r t z => ?_
  obtain ⟨a,l,k⟩ := grains (h.reindex r).asLegal
  rw [funext fun i => (k i).after (t i)]
  exact ((legal_cut.map ((v.reindex q).reindex r)).app (h.reindex r)).app
    ((legal_above.map (plot_iff_legal.mpr l)).app z)

namespace Rect

open IPred

set_option synthInstance.maxSize 2048 in
def high (X Y : V.Flag) (p : grid s r) := X.after (x p) ⊔ Y.after (y p)

set_option synthInstance.maxSize 2048 in
def total (p : grid s r) := x p + y p

set_option synthInstance.maxSize 2048 in
def before (p : grid s r) : IPred (grid s r) :=
  opack (fun q => truthData (total p < total q ∨ (total p = total q ∧ x p < x q)))

variable {p q : grid s r}

set_option synthInstance.maxSize 2048 in
theorem plot_order {P : Probe} {a b : P → Grain G} {p q : ∀ i, grid (a i) (b i)}
    (u : Plot a) (v : Plot b) (h : Plot p) (k : Plot q) :
    Plot (fun i => total (p i) < total (q i) ∨
      (total (p i) = total (q i) ∧ x (p i) < x (q i))) := by
  have l := plot_x u v h
  have m := plot_x u v k
  have d : Plot (fun i => total (p i)) :=
    Lift.plot_map₂ (fun x y : ℝ => x+y) l (plot_y u v h)
  have e : Plot (fun i => total (q i)) :=
    Lift.plot_map₂ (fun x y : ℝ => x+y) m (plot_y u v k)
  simp only [le_antisymm_iff]
  have c := (legal_and.map (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x ≤ y) d e))).app
    (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x ≤ y) e d))
  exact (legal_or.map (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x < y) d e))).app
    ((legal_and.map c).app (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x < y) l m)))

theorem plot_before {P : Probe} {a b : P → Grain G} {p : ∀ i, grid (a i) (b i)}
    (u : Plot a) (v : Plot b) (h : Plot p) : Plot (fun i => before (p i)) := by
  have : ∀ i, Testable (grid (a i) (b i)) := fun _ => Scale.Small.testable G _
  exact plot_opack (plot_grid u v) (legal_auto (fixed Prop) P)
    (plot_fun fun _ z _ w => legal_truthData.map
      (plot_order (u.reindex z) (v.reindex z) (h.reindex z) w))

theorem before_iff : p ∈ before q ↔
    x q + y q < x p + y p ∨ (x q + y q = x p + y p ∧ x q < x p) := by
  have d : Testable (grid s r) := Scale.Small.testable G _
  have l : Legal (fun i : grid s r => truthData (total q < total i ∨
      (total q = total i ∧ x q < x i))) := by
    refine legal_fun fun P _ h => legal_truthData.map ?_
    exact plot_order (legal_auto s P) (legal_auto r P) (legal_auto q P) h
  change Truth (ieval (before q) p) ↔ _
  unfold before
  rw [opack_apply l]
  exact truth_std _

set_option synthInstance.maxSize 2048 in
theorem ext (a : x p = x q) (b : y p = y q) : p = q := by
  have l : ifst p = ifst q := ival_inj a
  have u : isnd p = isnd q := ival_inj b
  exact (ipair_eta p).symm.trans ((congrArg₂ ipair l u).trans (ipair_eta q))

set_option synthInstance.maxSize 2048 in
open Classical in
def span (X Y : V.Flag) (u : IPred (grid s r)) :=
  Sub.join (fun i => if i ∈ u then lo X Y i else ⊥)

set_option synthInstance.maxSize 2048 in
def pre (X Y : V.Flag) (p : grid s r) := span X Y (before p)

set_option synthInstance.maxSize 2048 in
def post (X Y : V.Flag) (p : grid s r) := span X Y (plus p (before p))

set_option synthInstance.maxSize 2048 in
theorem legal_high : Legal (@high G κ C) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 s hs =>
    plot_fun fun _ r2 r hr =>
    plot_fun fun _ r3 xx hxx =>
    plot_fun fun _ r4 yy hyy =>
    plot_fun fun P r5 i hi => ?_
  have a := (((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)
  have b := ((((hs.reindex r2).reindex r3).reindex r4).reindex r5)
  have c := (((hr.reindex r3).reindex r4).reindex r5)
  have f := ((hxx.reindex r4).reindex r5)
  have g := (hyy.reindex r5)
  exact ((Sub.legal_sup.map a).app (((legal_after.map a).app f).app
    (plot_x b c hi))).app (((legal_after.map a).app g).app (plot_y b c hi))

set_option synthInstance.maxSize 2048 in
theorem legal_span : Legal (@span G κ C) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 s hs =>
    plot_fun fun _ r2 r hr =>
    plot_fun fun _ r3 xx hxx =>
    plot_fun fun _ r4 yy hyy =>
    plot_fun fun P r5 i hi => ?_
  have a := (((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)
  have b := ((((hs.reindex r2).reindex r3).reindex r4).reindex r5)
  have c := (((hr.reindex r3).reindex r4).reindex r5)
  have f := ((hxx.reindex r4).reindex r5)
  have g := (hyy.reindex r5)
  classical
  have d := plot_grid b c
  have k := ((((legal_lo.map a).app b).app c).app f).app g
  unfold span
  refine (((Sub.legal_join.map d).app (plot_proof _)).app a).app ?_
  exact plot_fun fun W z _ e => plot_ite
    (legal_truth.map ((((legal_ieval.map (d.reindex z)).app
      (legal_auto (fixed Prop) W)).app (hi.reindex z)).app e))
    ((k.reindex z).app e) (Sub.legal_bot.map (a.reindex z))

set_option synthInstance.maxSize 2048 in
theorem legal_pre : Legal (@pre G κ C) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 s hs =>
    plot_fun fun _ r2 r hr =>
    plot_fun fun _ r3 xx hxx =>
    plot_fun fun _ r4 yy hyy =>
    plot_fun fun P r5 i hi => ?_
  have a := (((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)
  have b := ((((hs.reindex r2).reindex r3).reindex r4).reindex r5)
  have c := (((hr.reindex r3).reindex r4).reindex r5)
  have f := ((hxx.reindex r4).reindex r5)
  have g := (hyy.reindex r5)
  exact (((((legal_span.map a).app b).app c).app f).app g).app (plot_before b c hi)

set_option synthInstance.maxSize 2048 in
open NSA.Transfer NSA.Transfer.Prog in
theorem plot_plus {P : Probe} {A : P → NSA.Obj.{0}}
    {k : ∀ i, A i} {s : ∀ i, IPred (A i)}
    (a : Plot A) (b : Plot k) (c : Plot s) :
    Plot (fun i => IPred.plus (k i) (s i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) a) b) c)

theorem legal_post : Legal (@post G κ C) := by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 s hs =>
    plot_fun fun _ r2 r hr =>
    plot_fun fun _ r3 xx hxx =>
    plot_fun fun _ r4 yy hyy =>
    plot_fun fun P r5 i hi => ?_
  have a := (((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)
  have b := ((((hs.reindex r2).reindex r3).reindex r4).reindex r5)
  have c := (((hr.reindex r3).reindex r4).reindex r5)
  have f := ((hxx.reindex r4).reindex r5)
  have g := (hyy.reindex r5)
  exact (((((legal_span.map a).app b).app c).app f).app g).app (plot_plus (plot_grid b c) hi (plot_before b c hi))

set_option synthInstance.maxSize 2048 in
theorem span_le {u : IPred (grid s r)} {a} :
    span X Y u ≤ a ↔ ∀ i, i ∈ u → lo X Y i ≤ a := by
  classical
  have k : Legal (fun i : grid s r => if i ∈ u then lo X Y i else ⊥) :=
    legal_fun fun W _ h => plot_ite (legal_truth.map ((legal_ieval_const u).map h))
      ((((((legal_lo.map (legal_auto V W)).app (legal_auto s W)).app (legal_auto r W)).app
        (legal_auto X W)).app (legal_auto Y W)).app h) (legal_auto _ W)
  rw [span,Sub.join_le_iff k]
  refine forall_congr' fun i => ?_
  split <;> simp_all

set_option synthInstance.maxSize 2048 in
theorem span_full (hx : X.On s) (hy : Y.On r) :
    span X Y (fullP : IPred (grid s r)) = ⊤ := by
  simp only [span,mem_fullP,↓reduceIte,join_lo hx hy]

set_option synthInstance.maxSize 2048 in
@[simp] theorem span_empty : span X Y (emptyP : IPred (grid s r)) = ⊥ := by
  rw [eq_bot_iff,span_le]; simp

set_option synthInstance.maxSize 2048 in
theorem step (X Y : V.Flag) (p : grid s r) :
    pre X Y p ⊔ lo X Y p = post X Y p := by
  apply eq_of_forall_ge_iff
  intro a
  simp only [pre, post, sup_le_iff, span_le, mem_plus]
  exact ⟨fun ⟨h,k⟩ i => Or.rec (fun e => e ▸ k) (h i),
    fun h => ⟨fun i e => h i (.inr e), h p (.inl rfl)⟩⟩

set_option synthInstance.maxSize 2048 in
theorem post_le_add : post X Y p ≤ (X+Y).cut (x p + y p) := by
  refine span_le.mpr fun i h => le_cut_add ?_
  rcases mem_plus.mp h with rfl | h
  · exact le_rfl
  · exact (before_iff.mp h).elim LT.lt.le (fun e => e.1.le)

set_option synthInstance.maxSize 2048 in
theorem pre_le_high : pre X Y p ≤ high X Y p := by
  refine span_le.mpr fun i h => ?_
  have k : x p < x i ∨ y p < y i := by
    rcases before_iff.mp h with e | e
    · by_contra! w
      exact e.not_ge (add_le_add w.1 w.2)
    · exact Or.inl e.2
  rcases k with k | k
  · exact inf_le_left.trans ((le_after k).trans le_sup_left)
  · exact inf_le_right.trans ((le_after k).trans le_sup_right)

set_option synthInstance.maxSize 2048 in
theorem lt_le_pre (hx : X.On s) (hy : Y.On r) {a b} (h : x p + y p < a+b) :
    X.cut a ⊓ Y.cut b ≤ pre X Y p := by
  rcases le_or_gt a s.hi with e | e
  · rcases le_or_gt b r.hi with d | d
    · rw [← hx.ceil e,← hy.ceil d]
      obtain ⟨i,m,n⟩ := exists_xy (Grain.ceil_mem e) (Grain.ceil_mem d)
      rw [← m,← n]
      refine span_le.mp le_rfl i (before_iff.mpr (.inl ?_))
      rw [m,n]
      exact h.trans_le (add_le_add (Grain.le_ceil e) (Grain.le_ceil d))
    · simp [hy.high d]
  · simp [hx.high e]

set_option synthInstance.maxSize 2048 in
theorem corner {a b u v : V.Sub} (l : u ≤ a) (k : v ≤ b) :
    (a ⊓ b) ⊓ (u ⊔ v) = (u ⊓ b) ⊔ (a ⊓ v) := by
  rw [inf_assoc, inf_comm b, sup_comm u v,
    sup_inf_assoc_of_le _ k, ← inf_sup_assoc_of_le _ (inf_le_left.trans l), sup_comm]

set_option synthInstance.maxSize 2048 in
theorem meet (hx : X.On s) (hy : Y.On r) :
    post X Y p ⊓ high X Y p = pre X Y p := by
  rw [← step,sup_inf_assoc_of_le _ pre_le_high,sup_eq_left,lo,high,
    corner after_le_cut after_le_cut]
  obtain ⟨a,ha,e⟩ := X.after_is_cut (x p)
  obtain ⟨b,hb,d⟩ := Y.after_is_cut (y p)
  rw [e,d]
  exact sup_le (lt_le_pre hx hy (add_lt_add_of_lt_of_le ha le_rfl))
    (lt_le_pre hx hy (add_lt_add_of_le_of_lt le_rfl hb))

set_option synthInstance.maxSize 2048 in
theorem telescope (hx : X.On s) (hy : Y.On r) (h : V.Sub → G.R) (l : Legal h := by assumption) :
    Scale.sum (fun p : grid s r => h (post X Y p) - h (pre X Y p)) = h ⊤ - h ⊥ := by
  rw [← span_full hx hy,← span_empty (s := s) (r := r) (X := X) (Y := Y)]
  have u : Legal (fun p : grid s r => before p) :=
    legal_fun fun W _ k => plot_before (legal_auto s W) (legal_auto r W) k
  have v : Legal (fun z : IPred (grid s r) => h (span X Y z)) :=
    legal_fun fun W _ k => l.map ((((((legal_span.map (legal_auto V W)).app
      (legal_auto s W)).app (legal_auto r W)).app (legal_auto X W)).app (legal_auto Y W)).app k)
  refine sum_chain before ?_ ?_ ?_ (fun z => h (span X Y z)) u v
  · simp [before_iff]
  · intro i j k
    simp only [before_iff]
    rintro (a|⟨a,p⟩) (b|⟨b,q⟩)
    · exact Or.inl (b.trans a)
    · exact Or.inl (b.trans_lt a)
    · exact Or.inl (b.trans_eq a)
    · exact Or.inr ⟨b.trans a,q.trans p⟩
  · intro i j
    simp only [before_iff]
    intro a b
    have u := (not_or.mp a).1
    have v := (not_or.mp b).1
    have c := le_antisymm (not_lt.mp u) (not_lt.mp v)
    have d := le_antisymm (not_lt.mp fun z => a (.inr ⟨c.symm,z⟩))
      (not_lt.mp fun z => b (.inr ⟨c,z⟩))
    exact ext d (by rw [d] at c; exact add_left_cancel c)

variable (hx : X.On s) (hy : Y.On r)

set_option synthInstance.maxSize 2048 in
def frame : V.Frame where
  index := grid s r
  pre := pre X Y
  post := post X Y
  low := lo X Y
  high := high X Y
  legal_pre := ((((legal_pre.app (legal_auto V)).app (legal_auto s)).app
    (legal_auto r)).app (legal_auto X)).app (legal_auto Y)
  legal_post := ((((legal_post.app (legal_auto V)).app (legal_auto s)).app
    (legal_auto r)).app (legal_auto X)).app (legal_auto Y)
  legal_low := ((((legal_lo.app (legal_auto V)).app (legal_auto s)).app
    (legal_auto r)).app (legal_auto X)).app (legal_auto Y)
  legal_high := ((((legal_high.app (legal_auto V)).app (legal_auto s)).app
    (legal_auto r)).app (legal_auto X)).app (legal_auto Y)
  join := step X Y
  meet _ := meet hx hy
  telescope h l := telescope hx hy h l

set_option synthInstance.maxSize 2048 in
def left : (frame hx hy).Code X where
  val := x
  mod := x_mod
  legal_val := legal_fun fun P _ e => plot_x (legal_auto s P) (legal_auto r P) e
  low _ := inf_le_left
  high k := (le_after k).trans le_sup_left

set_option synthInstance.maxSize 2048 in
def right : (frame hx hy).Code Y where
  val := y
  mod := y_mod
  legal_val := legal_fun fun P _ e => plot_y (legal_auto s P) (legal_auto r P) e
  low _ := inf_le_right
  high k := (le_after k).trans le_sup_right

set_option synthInstance.maxSize 2048 in
theorem ordered : ((left hx hy).add (right hx hy)).Ordered :=
  fun _ => post_le_add

end Rect

set_option synthInstance.maxSize 2048 in
theorem On.frame (hx : X.On s) (hy : Y.On r) :
    ∃ (F : V.Frame) (x : F.Code X) (y : F.Code Y),
    (x.add y).Ordered ∧
    (∀ i, x.val i ∈ s) ∧ (∀ i, y.val i ∈ r) ∧
    hcard F.index = s.card * r.card :=
  ⟨Rect.frame hx hy,Rect.left hx hy,Rect.right hx hy,Rect.ordered hx hy,Rect.x_mem,Rect.y_mem, by
    change hcard (Rect.grid s r) = _
    exact hcard_prod s.index r.index⟩

set_option synthInstance.maxSize 2048 in
theorem frame (X Y : V.Flag) :
    ∃ (F : V.Frame) (x : F.Code X) (y : F.Code Y), (x.add y).Ordered := by
  obtain ⟨_,hx⟩ := X.grain
  obtain ⟨_,hy⟩ := Y.grain
  exact ⟨Rect.frame hx hy,Rect.left hx hy,Rect.right hx hy,Rect.ordered hx hy⟩

set_option synthInstance.maxSize 2048 in
@[simp] theorem plus_zero (X : V.Flag) : X + 0 = X := by
  obtain ⟨F,x,_,_⟩ := X.frame X
  simp [(x.add F.zero).eq_iff x]

set_option synthInstance.maxSize 2048 in
theorem ordered_frame (X : V.Flag) : ∃ (F : V.Frame) (x : F.Code X), x.Ordered := by
  rw [← X.plus_zero]
  obtain ⟨F,x,y,o⟩ := X.frame 0
  exact ⟨F,x.add y,o⟩

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

end
end
-- OAI.NumberTheory.RankCircuits.Flags.Supermodular

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open HX NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

set_option synthInstance.maxSize 2048 in
def Supermodular {α β : Type*} [Lattice α] [Add β] [LE β] (h : α → β) : Prop :=
  ∀ a b, h a + h b ≤ h (a ⊓ b) + h (a ⊔ b)

set_option synthInstance.maxSize 2048 in
def Submodular {α β : Type*} [Lattice α] [Add β] [LE β] (h : α → β) : Prop :=
  ∀ a b, h (a ⊓ b) + h (a ⊔ b) ≤ h a + h b

namespace HX.Obj.Flag

variable (X Y : V.Flag) (h : V.Sub → G.R)

set_option synthInstance.maxSize 2048 in
theorem lift_nonneg (k : ∀ a, 0 ≤ h a) (bot : h ⊥ = 0) (top : h ⊤ = 0)
    (l : Legal h := by assumption) : 0 ≤ X.lift h := by
  rw [lift_layer _ _ l,← Piece.integral_zero]
  apply Piece.integral_le
  intro t
  rw [Piece.zero_val,density_val,cut_zero]; split <;> simpa [bot,top] using k (X.cut t)

set_option synthInstance.maxSize 2048 in
theorem lift_scale (a) (ma : G.Mod a := by assumption) (l : Legal h := by assumption) :
    (X.scale a ma).lift h = max (G.res a) 0 * X.lift h := by
  obtain ⟨F,x,o⟩ := X.ordered_frame
  rw [(o.scale a ma).lift h l,o.lift h l,← Scale.sum_mul _
    (legal_bin Scale.legal_mul x.legal_res (F.legal_step.app l))]
  apply congrArg Scale.sum
  funext i
  rw [Frame.Code.res_scale,mul_assoc]

set_option synthInstance.maxSize 2048 in
theorem lift_shift (a) (ma : G.Mod a := by assumption) (l : Legal h := by assumption) :
    (X.shift a ma).lift h = X.lift h + G.res a * (h ⊤ - h ⊥) := by
  obtain ⟨F,x,o⟩ := X.ordered_frame
  have k := F.legal_step.app l
  rw [(o.shift a ma).lift h l,o.lift h l,← F.sum_step h l,← Scale.sum_mul _ k,
    ← Scale.sum_add (legal_bin Scale.legal_mul x.legal_res k)
      (legal_bin Scale.legal_mul (legalK _) k)]
  apply congrArg Scale.sum
  funext i
  rw [Frame.Code.res_shift,add_mul]

set_option synthInstance.maxSize 2048 in
@[simp] theorem tr_shift (a ma) :
    (X.shift a ma).tr = X.tr + G.res a * V.dim := by
  rw [tr,X.lift_shift Sub.dim a ma (Sub.legal_dim.app (legal_auto V)),Sub.dim_bot,sub_zero]
  rfl

set_option synthInstance.maxSize 2048 in
@[simp] theorem tr_scale (a ma) : (X.scale a ma).tr = max (G.res a) 0 * X.tr :=
  X.lift_scale Sub.dim a ma (Sub.legal_dim.app (legal_auto V))

set_option synthInstance.maxSize 2048 in
@[simp] theorem tr_add : (X + Y).tr = X.tr + Y.tr := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [(x.add y).tr,x.tr,y.tr,← Scale.sum_add
    (legal_bin Scale.legal_mul x.legal_res F.legal_mass)
    (legal_bin Scale.legal_mul y.legal_res F.legal_mass)]
  apply congrArg Scale.sum
  funext i
  rw [Frame.Code.res_add,add_mul]

end HX.Obj.Flag

variable {h : V.Sub → G.R}

set_option synthInstance.maxSize 2048 in
theorem Submodular.neg (s : Submodular h) : Supermodular (fun a => -h a) :=
  fun a b => by linarith [s a b]

set_option synthInstance.maxSize 2048 in
theorem Supermodular.neg (s : Supermodular h) : Submodular (fun a => -h a) :=
  fun a b => by linarith [s a b]

set_option synthInstance.maxSize 2048 in
theorem Supermodular.lift (s : Supermodular h) (l : Legal h := by assumption) :
    Supermodular (fun X : V.Flag => X.lift h) := by
  intro X Y
  simp only [Obj.Flag.lift_layer _ h l,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,Obj.Flag.density_val,Obj.Flag.cut_inf,Obj.Flag.cut_sup]
  linarith [s (X.cut t) (Y.cut t)]

set_option synthInstance.maxSize 2048 in
theorem Submodular.lift (s : Submodular h) (l : Legal h := by assumption) :
    Submodular (fun X : V.Flag => X.lift h) := by
  intro X Y
  simp only [Obj.Flag.lift_layer _ h l,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,Obj.Flag.density_val,Obj.Flag.cut_inf,Obj.Flag.cut_sup]
  linarith [s (X.cut t) (Y.cut t)]

set_option synthInstance.maxSize 2048 in
theorem Supermodular.defect (s : Supermodular h) (F : V.Frame) (a)
    (l : Legal h := by assumption) : 0 ≤ F.defect h a := by
  unfold Obj.Frame.defect
  refine Scale.sum_nonneg ?_ ?_
  · exact legal_fun fun P _ i =>
      (((Obj.Frame.legal_gap.map (legal_auto V P)).app (l P)).app
        (F.legal_pre.map i)).app (((Obj.Sub.legal_inf.map (legal_auto V P)).app
          (F.legal_post.map i)).app (legal_auto a P))
  intro i; unfold Obj.Frame.gap
  linarith [s (F.pre i) (F.post i ⊓ a)]

set_option synthInstance.maxSize 2048 in
theorem Supermodular.lift_add (s : Supermodular h) (X Y : V.Flag)
    (l : Legal h := by assumption) :
    X.lift h + Y.lift h ≤ (X+Y).lift h := by
  obtain ⟨F,x,y,o⟩ := X.frame Y
  have p (Z : V.Flag) : 0 ≤ Z.lift (F.defect h) :=
    Z.lift_nonneg _ (fun a => s.defect F a l) (F.defect_bot h l) (F.defect_top h l) (F.legal_defect.app l)
  rw [x.lift_add y o h l]; linarith [p X,p Y]

set_option synthInstance.maxSize 2048 in
theorem Submodular.lift_add (s : Submodular h) (X Y : V.Flag)
    (l : Legal h := by assumption) :
    (X+Y).lift h ≤ X.lift h + Y.lift h := by
  simpa only [Obj.Flag.lift_neg _ _ l,← neg_add,neg_le_neg_iff] using s.neg.lift_add X Y
    (legal_fun fun _ _ p => Scale.legal_neg.map (l.map p))

set_option synthInstance.maxSize 2048 in
theorem Supermodular.lift_seg (s : Supermodular h) (X Y : V.Flag) {t : (fixed Real)}
    (lo : 0 ≤ t) (hi : t ≤ 1) (l : Legal h := by assumption) :
    (1 - G.res t) * X.lift h + G.res t * Y.lift h ≤ (X.seg Y t).lift h := by
  unfold Obj.Flag.seg
  have m : G.Mod t := Scale.Mod.of_between G.mod_one lo hi
  have u : 0 ≤ G.res t := by
    simpa only [Scale.res_zero] using Piece.resMonoSand G.mod_zero m lo
  have v : G.res t ≤ 1 := by
    simpa only [Scale.res_one] using Piece.resMonoSand m G.mod_one hi
  refine le_trans ?_ (s.lift_add _ _ l)
  rw [X.lift_scale h _ _ l,Y.lift_scale h _ _ l,max_eq_left lo,min_eq_left hi,
    Scale.res_sub G.mod_one m,Scale.res_one,max_eq_left (sub_nonneg.mpr v),max_eq_left u]

set_option synthInstance.maxSize 2048 in
theorem Submodular.lift_seg (s : Submodular h) (X Y : V.Flag) {t : (fixed Real)}
    (lo : 0 ≤ t) (hi : t ≤ 1) (l : Legal h := by assumption) :
    (X.seg Y t).lift h ≤ (1 - G.res t) * X.lift h + G.res t * Y.lift h := by
  simpa only [Obj.Flag.lift_neg _ _ l,mul_neg,← neg_add,neg_le_neg_iff]
    using s.neg.lift_seg X Y lo hi (legal_fun fun _ _ p => Scale.legal_neg.map (l.map p))

end OAI.NumberTheory.RankCircuits

end
end
