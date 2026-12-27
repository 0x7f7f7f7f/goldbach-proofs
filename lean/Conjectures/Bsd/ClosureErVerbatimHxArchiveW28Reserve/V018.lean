import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V017

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/

-- OAI.NumberTheory.RankCircuits.Rectangle.DigitPage
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
variable {plain:Bool}
class DigitPage (z:Plates plain):Prop where
  cut_vy {p x y} :
    z.Has p → z.Width x → z.Width y → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (x) (y)) →
    (z.cut p y x).comp (z.vy p x y 1) = Hom.id _
  cut_comp {p x y w} :
    z.Has p → z.Width x → z.Width y → z.Width w →
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (x) (y)) → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (y) (w)) →
    (z.cut p y x).comp (z.cut p w y) = z.cut p w x
  arc_on {p x a} :
    z.Has p → z.Width x → 0 < a →
    (z.arc p x a).On a (a*p.num)
  arc_step {p x a b c} :
    z.Has p → z.Width x → 0 < a → a ≤ b → b ≤ c → c ≤ a*p.num →
    (z.arc p x a).slice b c = z.arc p x b c
  arc_shift {p x a} :
    z.Has p → z.Width x → 0 < a → ∀ b (k:(fixed ℤ)),
    z.arc p x (a * p.num ^ k) (b * p.num ^ k) = z.arc p x a b
  arc_free_mass {p x a b} :
    z.Has p → z.Width x → 0 < a → a ≤ b → b ≤ a*p.num →
    (z.arc p x a b).range.Free z.B ((z.unit * z.G.res (x * (hlog (b/a) / p.log))))
  cut_arc {p x y a} :
    z.Has p → z.Width x → z.Width y → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (x) (y)) → 0 < a → ∀ b,
    (z.cut p y x).comp (z.arc p y a b) = (z.arc p x a b).comp (z.cut p y x)
  arc_vy {p x A a} :
    z.Has p → z.Pass x x A → 0 < a → ∀ b,
    (z.arc p x a b).comp (z.vy p x x A) = (z.vy p x x A).comp (z.arc p x a b)
  arc_shift_vy {p x y e a} :
    z.Has p → z.Width x → z.Width y → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.sharp.v) (x + z.fare p (e:(fixed ℕ))) (y)) →
    0 < a → ∀ b,
    (z.arc p y a b).comp (z.vy p x y (z.powMat p e)) =
      (z.vy p x y (z.powMat p e)).comp (z.arc p x a b)
  cut_shift_zero {p x y e b} :
    z.Has p → z.Width x → z.Width y →
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (x + z.fare p (e:(fixed ℕ))) (y)) → z.Width b → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (b) (z.fare p e)) →
    (z.cut p y b).comp (z.vy p x y (z.powMat p e)) = 0
  ey_arc_surj {s p x} :
    z.Live s → z.Has p → z.Width x → (s.t * p.log = x) →
    ((z.ey s p x).comp (z.arc p x s.a s.b)).Surjective
  ey_prefix_eq {s p x b e h} :
    z.Live s → z.Has p → z.Width x →
    z.Width b → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (b) (x)) → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.sharp.v) (b) (z.fare p (e:(fixed ℕ)))) →
    z.G.Mod h → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (b + h * s.b) (s.t * p.log)) →
    (z.ey s p x).preimage
      ((z.powY s p .canon e).range ⊔ (z.Y s p .canon).rollIm (z.G.res h)) =
      ((z.arc p b s.a s.b).comp (z.cut p x b)).preimage
        ((z.Vy b p).rollIm (z.G.res h))
  prefix_le_ey {s p x b h} :
    z.Live s → z.Has p → z.Width x →
    z.Width b → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (b) (x)) →
    z.G.Mod h → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (s.t * p.log + h * s.b) (b)) →
    ((z.arc p b s.a s.b).comp (z.cut p x b)).preimage
      ((z.Vy b p).rollIm (z.G.res h)) ≤
      (z.ey s p x).preimage ((z.Y s p .canon).rollIm (z.G.res h))
namespace Plates
export DigitPage (cut_vy cut_comp arc_on arc_step arc_shift arc_free_mass cut_arc arc_vy
  arc_shift_vy cut_shift_zero ey_arc_surj ey_prefix_eq prefix_le_ey)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.HX.BarDepth
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} [C.Rolls]
variable {X Y:C.Obj} {U V:X.Sub} {B m n k:G.R}
private theorem exists_min {a b:G.R} (ab:a ≤ b)
    {f:G.R → G.R} (h:Legal f) :
    ∃ x,a ≤ x ∧ x ≤ b ∧ ∀ y,a ≤ y → y ≤ b → f x ≤ f y:= by
  simpa using Legal.max_interval (f:= fun x => -f x) (legal_fun fun _ _ h₁ => Scale.legal_neg.map (h.map h₁)) ab
namespace Obj.Sub
variable {s t:G.R}
theorem depth_mono (e:U ≤ V) (t:G.R):U.depth t ≤ V.depth t:= by
  rw [depth_ker,depth_ker]
  exact dim_mono (inf_le_inf_right _ e)
theorem depth_mono_time (U:X.Sub) (e:s ≤ t):U.depth s ≤ U.depth t :=
  sub_le_sub le_rfl (dim_mono (U.roll_anti e))
theorem depth_nonneg (U:X.Sub) (t:G.R):0 ≤ U.depth t:= by rw [depth_ker]; exact dim_nonneg _
theorem depth_le (U:X.Sub) (t:G.R):U.depth t ≤ U.dim :=
  sub_le_self _ (dim_nonneg _)
theorem depth_zero (U:X.Sub):U.depth 0 = 0:= by simp [depth]
theorem depth_roll (U:X.Sub) (s0:0 ≤ s) (t0:0 ≤ t) :
    (U.roll s).depth t = U.depth (s+t) - U.depth s:= by
  simp [depth,roll_roll _ s0 t0]
private theorem half (U:X.Sub) {a x b:G.R}
    (a0:0 ≤ a) (ax:a ≤ x) (e:a+b = 2*x) :
    U.depth a + U.depth b ≤ 2 * U.depth x:= by
  have h:= depth_mono (U.roll_anti ax) (x-a)
  rw [depth_roll _ (a0.trans ax) (sub_nonneg.mpr ax),
    depth_roll _ a0 (sub_nonneg.mpr ax),
    show x+(x-a) = b by linarith,add_sub_cancel] at h
  linarith
theorem depth_concave (U:X.Sub) {a b x:G.R}
    (a0:0 ≤ a) (ax:a ≤ x) (xb:x ≤ b) :
    (b-x)*U.depth a + (x-a)*U.depth b ≤ (b-a)*U.depth x:= by
  obtain ⟨y,ay,yb,f⟩ := exists_min (ax.trans xb)
    (show Legal (fun y => (b-a)*U.depth y - ((b-y)*U.depth a + (y-a)*U.depth b)) by
      refine legal_fun fun I x d => ?_
      have h := ((Obj.Sub.legal_depth.map (legal_auto X I)).app (legal_auto U I)).app d
      exact (Scale.legal_sub.map ((Scale.legal_mul.map (legal_auto (b-a) I)).app h)).app
        ((Scale.legal_add.map ((Scale.legal_mul.map ((Scale.legal_sub.map (legal_auto b I)).app d)).app
          (legal_auto (U.depth a) I))).app
          ((Scale.legal_mul.map ((Scale.legal_sub.map d).app (legal_auto a I))).app (legal_auto (U.depth b) I))))
  rcases le_total (2*y) (a+b) with h|h
  · have g:= U.half (x:=y) (a:=a) (b:=2*y-a) a0 ay (by linarith)
    have v:= f (2*y-a) (by linarith) (by linarith)
    nlinarith [f x ax xb,mul_le_mul_of_nonneg_left g (sub_nonneg.mpr (ax.trans xb))]
  · have g:= U.half (x:=y) (a:=2*y-b) (b:=b) (by linarith) (by linarith) (by linarith)
    have v:= f (2*y-b) (by linarith) (by linarith)
    nlinarith [f x ax xb,mul_le_mul_of_nonneg_left g (sub_nonneg.mpr (ax.trans xb))]
theorem depth_ratio (U:X.Sub) (s0:0 ≤ s) (st:s ≤ t) :
    s * U.depth t ≤ t * U.depth s:= by
  simpa only [depth_zero,mul_zero,zero_add,sub_zero] using U.depth_concave le_rfl s0 st
theorem depth_image_le (f:HX.Hom X Y) (U:X.Sub) (t:G.R) :
    (f.image U).depth t ≤ U.depth t:= by
  have:= f.leak_image_le U (U.roll t)
  rw [f.image_roll,leak,inf_eq_right.mpr (roll_le_self ..),leak,
    inf_eq_right.mpr (roll_le_self ..)] at this
  exact this
theorem eq_bot_of_full_roll (nilp:U.roll B = ⊥) (pos:0 < s)
    (full:U ≤ U.roll s):U = ⊥ := by
  rcases le_total B s with e|e
  · exact bot_unique (full.trans ((roll_anti U e).trans (le_of_eq nilp)))
  rw [← dim_eq_zero]
  have h:= U.depth_ratio pos.le e
  rw [depth,nilp,dim_bot,depth,(roll_le_self ..).antisymm full] at h
  nlinarith [U.dim_nonneg]
theorem le_of_full_roll (nilp:U.roll B ≤ V) (pos:0 < s)
    (full:U ≤ U.roll s ⊔ V):U ≤ V:= by
  rw [← V.proj_ker,← Hom.preimage_bot,← Hom.image_le]
  apply le_of_eq (eq_bot_of_full_roll (B:=B) ?_ pos ?_)
  · rw [← Hom.image_roll]
    apply bot_unique
    simpa only [Hom.image_le,Hom.preimage_bot,proj_ker] using nilp
  · rw [← Hom.image_roll,Hom.image_le,Hom.preimage_image,proj_ker,sup_comm]
    exact full
theorem free_of_interval (b:0 ≤ B) (h: ∀ t,0 ≤ t → t ≤ B →
    (U.roll t).dim = (B - t) * m):U.Free B m:= by
  have e:U.roll B = ⊥ := dim_eq_zero.mp (by rw [h B b le_rfl]; ring)
  refine ⟨b,?_⟩
  intro t
  rcases le_total t 0 with ht|ht
  · rw [max_eq_right ht,sub_zero,max_eq_left b,roll_nonpos _ ht]
    simpa using h 0 le_rfl b
  rw [max_eq_left ht]
  rcases le_total t B with g|g
  · rw [max_eq_left (sub_nonneg.mpr g)]; exact h t ht g
  rw [max_eq_right (sub_nonpos.mpr g),bot_unique ((roll_anti U g).trans (le_of_eq e))]
  simp
theorem roll_chord (e:U.roll B = ⊥) (dim:U.dim = B * m)
    (t0:0 ≤ t) (tb:t ≤ B) :
    (U.roll t).dim ≤ (B - t) * m:= by
  rcases (t0.trans tb).eq_or_lt with h|h
  · have:t = B:= by linarith
    rw [this,e]; simp
  have g:= U.depth_ratio t0 tb
  rw [depth,depth,e,dim_bot] at g
  apply (mul_le_mul_iff_right₀ h).mp
  rw [dim] at g
  nlinarith
theorem free_of_lower (b:0 ≤ B) (dim:U.dim = B * m) (e:U.roll B = ⊥)
    (h: ∀ t,0 ≤ t → t ≤ B → (B - t) * m ≤ (U.roll t).dim) :
    U.Free B m:= free_of_interval b fun t ht tb => (roll_chord e dim ht tb).antisymm (h t ht tb)
theorem free_of_one (dim:U.dim = B * m) (e:U.roll B = ⊥)
    (s0:0 < s) (sb:s < B)
    (h:(B-s)*m ≤ (U.roll s).dim) :
    U.Free B m:= by
  have b:= s0.trans sb
  have lo (t) (st:s ≤ t):U.depth t ≤ t*m:= by
    have r:= U.depth_ratio s0.le st
    have a:U.depth s ≤ s*m:= by unfold depth; linarith
    apply (mul_le_mul_iff_right₀ s0).mp
    nlinarith [mul_le_mul_of_nonneg_left a (s0.le.trans st)]
  apply free_of_lower b.le dim e
  intro t ht tb
  rcases le_total s t with st|ts
  · have v:= lo t st; unfold depth at v; linarith
  have g:= U.depth_concave ht ts sb.le
  have dB:U.depth B = B*m:= by simp [depth,dim,e]
  have k:= mul_le_mul_of_nonneg_left (lo s le_rfl) (sub_nonneg.mpr tb)
  rw [dB] at g
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr sb)).mp
  unfold depth at g k
  nlinarith
theorem free_of_ker (dim:U.dim = B * m) (e:U.roll B = ⊥)
    (s0:0 < s) (sb:s < B)
    (h:U ⊓ X.rollKer s ≤ U.roll (B-s)) :
    U.Free B m:= by
  have n:B-s < B:= by linarith
  have p:0 < B-s:= by linarith
  apply free_of_one dim e s0 sb
  rw [dim_roll]
  linarith [dim_mono h,roll_chord e dim p.le n.le]
end Obj.Sub
namespace Obj
variable {s t:G.R}
theorem depth_mono (X:C.Obj) (e:s ≤ t):X.depth s ≤ X.depth t :=
  Sub.depth_mono_time ⊤ e
theorem depth_nonneg (X:C.Obj) (t:G.R):0 ≤ X.depth t:= Sub.depth_nonneg ⊤ _
theorem depth_le (X:C.Obj) (t:G.R):X.depth t ≤ X.dim:= Sub.depth_le ⊤ _
theorem depth_zero (X:C.Obj):X.depth 0 = 0:= Sub.depth_zero ⊤
theorem depth_concave (X:C.Obj) {a b x:G.R}
    (a0:0 ≤ a) (ax:a ≤ x) (xb:x ≤ b) :
    (b-x)*X.depth a + (x-a)*X.depth b ≤ (b-a)*X.depth x :=
  Sub.depth_concave ⊤ a0 ax xb
theorem depth_ratio (X:C.Obj) (s0:0 ≤ s) (st:s ≤ t) :
    s * X.depth t ≤ t * X.depth s:= Sub.depth_ratio ⊤ s0 st
end Obj
end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.HX.BarExact
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} [C.Rolls]
variable {X Y:C.Obj} {U V:X.Sub} {B m n k:G.R}
namespace Obj.Sub
theorem depth_image (f:HX.Hom X Y) (U:X.Sub) (t:G.R) :
    (f.image U).depth t = U.leak (f.ker ⊔ U.roll t):= by
  rw [← Hom.preimage_image,← Hom.leak_image,Hom.image_roll,leak,
    inf_eq_right.mpr (roll_le_self ..)]
  rfl
theorem dim_roll_image (f:HX.Hom X Y) (U:X.Sub) (t:G.R) :
    ((f.image U).roll t).dim = (U.roll t).leak f.ker:= by
  rw [← Hom.image_roll,← leak_bot,Hom.leak_image,Hom.preimage_bot]
theorem Free.inf_roll (u:U.Free B m) (v:V.Free B k) (h:U ≤ V) (t:G.R) :
    U ⊓ V.roll t = U.roll t:= by
  have e:= u.inf_ker (B-t)
  have e' := v.inf_ker (B-t)
  rw [sub_sub_cancel] at e e'
  rw [← e',← inf_assoc,inf_eq_left.mpr h,e]
theorem free_of_ker_image (f:HX.Hom X Y) (u:(U ⊓ f.ker).Free B m)
    (v:(f.image U).Free B k) (e:U.roll B = ⊥) :
    U.Free B (m+k):= by
  apply free_of_lower u.nonneg _ e
  · intro t ht tb
    have h:= dim_mono (show (U ⊓ f.ker).roll t ≤ U.roll t ⊓ f.ker from
      le_inf (roll_mono _ inf_le_left) ((roll_le_self ..).trans inf_le_right))
    rw [u.dim_roll] at h
    have d:= v.dim_roll t
    rw [dim_roll_image,leak] at d
    simp only [max_eq_left ht,max_eq_left (sub_nonneg.mpr tb)] at *; linarith
  · rw [mul_add,← u.dim,← v.dim,f.dim_inf_ker_add_image]
theorem Free.image (u:U.Free B m) (f:HX.Hom X Y) (v:(U ⊓ f.ker).Free B k) :
    (f.image U).Free B (m-k) where
  nonneg:= u.nonneg
  dim_roll t:= by
    have e:(U ⊓ f.ker).roll t = U.roll t ⊓ f.ker:= by
      rw [← v.inf_roll u inf_le_left,inf_comm U,inf_assoc,
        inf_eq_right.mpr (roll_le_self ..),inf_comm]
    rw [dim_roll_image,leak,← e,v.dim_roll,u.dim_roll]
    ring
theorem Free.roll_inf_ker (u:U.Free B m) (f:HX.Hom X Y)
    (w:(f.image U).Free B k) (t:G.R) :
    U.roll t ⊓ f.ker = (U ⊓ f.ker).roll t:= by
  apply le_antisymm _ (le_inf (roll_mono _ inf_le_left) ((roll_le_self ..).trans inf_le_right))
  intro s x hx'
  obtain ⟨rx,kx⟩ := mem_inf.mp hx'
  obtain ⟨x,hx,rfl⟩ := mem_roll.mp rx
  have e:(f.image (U ⊓ X.rollKer t)).contains (f x):= by
    rw [u.inf_ker,f.image_roll,← w.inf_ker,mem_inf]
    exact ⟨f.mem_image_of_mem hx,by rwa [mem_rollKer,← Hom.apply_roll,← Hom.mem_ker]⟩
  obtain ⟨y,hy,g⟩ := Hom.mem_image.mp e
  obtain ⟨hy,hk⟩ := mem_inf.mp hy
  exact mem_roll.mpr ⟨x-y,mem_inf.mpr ⟨U.sub_mem hx hy,by simp [g]⟩,
    by simp [mem_rollKer.mp hk]⟩
theorem Free.kernel (u:U.Free B m) (f:HX.Hom X Y) (w:(f.image U).Free B k) :
    (U ⊓ f.ker).Free B (m-k) where
  nonneg:= u.nonneg
  dim_roll t:= by
    have e:= dim_roll_image f U t
    rw [w.dim_roll,leak,u.dim_roll,u.roll_inf_ker _ w] at e
    linarith
theorem free_image_iff {f:HX.Hom X Y} (h:f.Injective) :
    (f.image U).Free B m ↔ U.Free B m:= by
  have eq (t:G.R):((f.image U).roll t).dim = (U.roll t).dim:= by
    rw [← f.image_roll,h.dim_image]
  constructor <;> intro e <;> refine ⟨e.nonneg,fun t => ?_⟩
  · rw [← eq,e.dim_roll]
  · rw [eq,e.dim_roll]
theorem free_obj:U.obj.Free B m ↔ U.Free B m:= by
  rw [Obj.Free,← free_image_iff U.inc_injective,Hom.image_top,inc_range]
theorem depth_obj (U:X.Sub) (t:G.R):U.obj.depth t = U.depth t:= by
  rw [Obj.depth,← U.inc_injective.dim_image,Hom.image_rollIm,inc_range,dim_obj]; rfl
theorem depth_quo (U:X.Sub) (t:G.R) :
    U.quo.depth t = (⊤: X.Sub).leak (U ⊔ X.rollIm t):= by
  have:= depth_image U.proj ⊤ t
  rwa [Hom.image_top,U.proj_surjective.range,proj_ker] at this
theorem Free.quo (u:U.Free B m) (h:X.Free B k):U.quo.Free B (k-m):= by
  have:= h.image U.proj (k:=m) (by simpa)
  rwa [Hom.image_top,U.proj_surjective.range] at this
theorem Free.mass_eq (u:U.Free B m) (h:U.dim = B * k):U.Free B k:= by
  apply free_of_interval u.nonneg
  intro t t0 tb
  rw [u.dim_roll]
  rw [max_eq_left t0,max_eq_left (sub_nonneg.mpr tb)]
  by_cases e:B = 0
  · have:t = 0:= by linarith
    simp [e,this]
  rw [mul_left_cancel₀ e (u.dim.symm.trans h)]
theorem Free.div (u:U.Free B m):U.Free B (U.dim/B) :=
  u.mass_eq (by rw [u.dim]; by_cases e:B = 0 <;> simp [e])
theorem free_of_summand (w:(U ⊔ V).Free B k) (disj:U ⊓ V = ⊥) (dim:U.dim = B*m) :
    U.Free B m:= by
  have z:((U ⊔ V).roll B) = ⊥ := w.kill
  rw [roll_sup,sup_eq_bot_iff] at z
  apply free_of_lower w.nonneg dim z.1
  intro t t0 tb
  have d:V.dim = B*(k-m):= by
    have:= dim_inf_add_sup U V
    rw [disj,dim_bot,w.dim] at this
    linarith
  have h:= w.dim_roll t
  rw [roll_sup] at h
  simp only [max_eq_left t0,max_eq_left (sub_nonneg.mpr tb)] at h; linarith [roll_chord z.2 d t0 tb,dim_inf_add_sup (U.roll t) (V.roll t),
    dim_nonneg (U.roll t ⊓ V.roll t)]
theorem Free.image_prefix (u:U.Free B m) {t:G.R} (t0:0 ≤ t) (tb:t ≤ B)
    (f:HX.Hom X Y) (e:U ⊓ f.ker = U.roll t) :
    (f.image U).Free t m:= by
  apply free_of_interval t0
  intro r r0 rt
  have eq:U.roll r ⊓ f.ker = U.roll t :=
    le_antisymm ((inf_le_inf_right _ (roll_le_self ..)).trans (le_of_eq e))
      (le_inf (roll_anti U rt) (by rw [← e]; exact inf_le_right))
  rw [dim_roll_image,leak,eq,u.dim_roll,u.dim_roll]
  rw [max_eq_left t0,max_eq_left r0,max_eq_left (sub_nonneg.mpr tb),
    max_eq_left (sub_nonneg.mpr (rt.trans tb))]
  ring
theorem Free.proj_prefix (u:U.Free B m) (h:X.Free B k)
    {t:G.R} (t0:0 ≤ t) (tb:t ≤ B) :
    ((X.rollIm t).proj.image U).Free t m :=
  u.image_prefix t0 tb _ (by rw [proj_ker,u.inf_rollIm h])
end Obj.Sub
theorem Obj.Free.quo_prefix (h:X.Free B m) {t:G.R} (t0:0 ≤ t) (tb:t ≤ B) :
    (X.rollIm t).quo.Free t m:= by
  have:= h.proj_prefix h t0 tb
  rwa [Hom.image_top,(X.rollIm t).proj_surjective.range] at this
end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Crop
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} [C.Rolls] {X Y Z:C.Obj} (a b:G.R)
namespace Obj
abbrev crop (X:C.Obj) (a b:G.R):= ((X.rollIm a).obj.rollIm b).quo
theorem legal_crop:Legal (@crop G kx C _):= by unfold crop; rename_i hx1; exact (fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Sub.legal_quo J_2) (Plot.app (Plot.app (Sub.legal_obj J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_rollIm J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (legal_rollIm J_2) (Plot.app (Plot.app (Sub.legal_obj J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_rollIm J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) a_2))
abbrev cropProj (X:C.Obj) (a b:G.R):= ((X.rollIm a).obj.rollIm b).proj
theorem Free.crop {a b B m} (h:X.Free B m)
    (ha:0 ≤ a) (hb:0 ≤ b) (e:a+b ≤ B):(X.crop a b).Free b m:= by
  exact (Sub.free_obj.mpr (Sub.Free.roll h a)).quo_prefix hb
    (le_max_of_le_left (by rw [max_eq_left ha]; linarith))
end Obj
namespace Hom
theorem carries_rollIm (f:HX.Hom X Y) (t):f.image (X.rollIm t) ≤ Y.rollIm t:= by
  rw [image_rollIm]
  apply Obj.Sub.roll_le_rollIm
abbrev onCrop (f:HX.Hom X Y):= f.subMap _ _ (f.carries_rollIm a)
def crop (f:HX.Hom X Y):HX.Hom (X.crop a b) (Y.crop a b) :=
  (f.onCrop a).quoMap _ _ ((f.onCrop a).carries_rollIm b)
theorem legal_crop:Legal (@crop G kx C _):= by unfold crop onCrop; rename_i hx1; exact (fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_quoMap J_4) (Plot.app (Plot.app (Obj.Sub.legal_obj J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app (Obj.legal_rollIm J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app (Obj.Sub.legal_obj J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Obj.legal_rollIm J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_subMap J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) a_4) (Plot.app (Plot.app (Obj.legal_rollIm J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Obj.legal_rollIm J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_proof fun i => carries_rollIm (x_4 i) (x_2 (ieval r_2 (ieval r_3 i)))))) (Plot.app (Plot.app (Obj.legal_rollIm J_4) (Plot.app (Plot.app (Obj.Sub.legal_obj J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app (Obj.legal_rollIm J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Obj.legal_rollIm J_4) (Plot.app (Plot.app (Obj.Sub.legal_obj J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Obj.legal_rollIm J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (plot_proof fun i => crop._proof_1 (x_2 (ieval r_2 (ieval r_3 i))) (x_3 (ieval r_3 i)) (x_4 i)))
theorem crop_proj {s} (f:HX.Hom X Y) (x:(X.rollIm a).obj.El s) :
    f.crop a b (X.cropProj a b x) = Y.cropProj a b (f.onCrop a x):= by
  exact quoMap_proj ..
theorem crop_ext {f g:HX.Hom (X.crop a b) Z}
    (h: ∀ x:(X.rollIm a).obj.El ⊤,f (X.cropProj a b x) = g (X.cropProj a b x)) :
    f = g:= by
  apply Hom.ext
  intro y
  obtain ⟨x,rfl⟩ := ((X.rollIm a).obj.rollIm b).proj_surjective y
  exact h x
theorem crop_comp (f:HX.Hom Y Z) (g:HX.Hom X Y) :
    (f.comp g).crop a b = (f.crop a b).comp (g.crop a b):= by
  apply crop_ext
  intro x
  rw [comp_apply,crop_proj,crop_proj,crop_proj]
  apply congrArg
  apply (Z.rollIm a).inc_injective
  simp [onCrop]
theorem crop_add (f g:HX.Hom X Y) :
    (f+g).crop a b = f.crop a b + g.crop a b:= by
  apply crop_ext
  intro x
  rw [add_apply,crop_proj,crop_proj,crop_proj,← apply_add]
  apply congrArg
  apply (Y.rollIm a).inc_injective
  simp [onCrop]
theorem crop_zero:(0:HX.Hom X Y).crop a b = 0:= by
  simpa using crop_add a b (0:HX.Hom X Y) 0
theorem crop_neg (f:HX.Hom X Y):(-f).crop a b = -(f.crop a b):= by
  rw [eq_neg_iff_add_eq_zero,← crop_add,neg_add_cancel,crop_zero]
theorem crop_id (X:C.Obj):(Hom.id X).crop a b = Hom.id _:= by
  apply crop_ext
  intro x
  rw [id_apply,crop_proj]
  apply congrArg
  apply (X.rollIm a).inc_injective
  simp [onCrop]
theorem Injective.quo_prefix {B m n} {f:HX.Hom X Y} (hf:f.Injective)
    (hx:X.Free B m) (hy:Y.Free B n) :
    (f.quoMap _ _ (f.carries_rollIm b)).Injective:= by
  intro s x y e
  obtain ⟨x,rfl⟩ := (X.rollIm b).proj_surjective x
  obtain ⟨y,rfl⟩ := (X.rollIm b).proj_surjective y
  rw [quoMap_proj,quoMap_proj,Obj.Sub.proj_eq,hy.im,Obj.mem_rollKer,
    ← apply_sub,← apply_roll] at e
  rw [Obj.Sub.proj_eq,hx.im,Obj.mem_rollKer]
  exact hf (e.trans (apply_zero _).symm)
theorem Injective.crop {B m n} {f:HX.Hom X Y} (hf:f.Injective)
    (hx:X.Free B m) (hy:Y.Free B n) :
    (f.crop a b).Injective:= by
  refine Injective.quo_prefix _ ?_ (Obj.Sub.free_obj.mpr (Obj.Sub.Free.roll hx _))
    (Obj.Sub.free_obj.mpr (Obj.Sub.Free.roll hy _))
  intro s x y e
  apply (X.rollIm a).inc_injective
  apply hf
  simpa only [onCrop,inc_subMap] using congrArg (fun x => (Y.rollIm a).inc x) e
theorem Surjective.crop {f:HX.Hom X Y} (hf:f.Surjective):(f.crop a b).Surjective:= by
  intro s y
  obtain ⟨y,rfl⟩ := ((Y.rollIm a).obj.rollIm b).proj_surjective y
  have e:(f.image (X.rollIm a)).contains ((Y.rollIm a).inc y):= by
    rw [image_rollIm,hf.range]
    exact (Y.rollIm a).inc_mem _
  obtain ⟨x,hx,g⟩ := mem_image.mp e
  refine ⟨X.cropProj a b ((X.rollIm a).inObj x hx),?_⟩
  rw [crop_proj]
  apply congrArg
  apply (Y.rollIm a).inc_injective
  simpa [onCrop]
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Film
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
namespace Params
variable (z:Params)
theorem B_pos:0 < z.B:= by
  unfold B
  have q:= z.gaps.2.2.1
  have m:= z.gaps.2.2.2.1.mono (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2).le
  rw [← Scale.res_zero (G:=z.G)]
  refine lt_of_le_of_ne (Piece.resMonoSand z.G.mod_zero m q.le) ?_
  intro e
  have a:= (Scale.res_eq_iff z.G.mod_zero m).mp e
  have k:= z.gaps.2.1.abs_lt
  rw [abs_one] at k
  simpa [Growth.AlmostEq] using lt_irrefl _ (k.trans (by simpa using a.abs_lt))
end Params
theorem Chassis.free_red₂ (z:Chassis) {p A} (hp:z.Has p) (U:z.C.Zone A) :
    (z.red₂ p U).obj.Free (2*z.B) U.dim :=
  z.Q.free_red hp _
namespace Sheets
section
variable {plain:Bool} (z:Sheets plain)
theorem free_V₂_dim {p} (hp:z.Has p) (x) :
    (z.V₂ x p).Free (2*z.B) (z.V x).dim:= by
  let D:(z.red₂ p (z.v x)).obj.Sub:= ⟨z.den₂ p,bot_le,z.den₂_le p x⟩
  have d:D.obj.Free (2*z.B) z.den.dim:= by
    change (z.den₂ p).obj.Free (2*z.B) _
    rw [← z.red_den p]
    exact z.free_red₂ hp _
  exact (Obj.Sub.free_obj.mp d).quo (z.free_red₂ hp _)
theorem free_Vy_dim {p} (hp:z.Has p) (x) :
    (z.Vy x p).Free z.B (z.V x).dim :=
  (z.free_V₂_dim hp x).crop (half_pos z.B_pos).le z.B_pos.le (show z.B/2 + z.B ≤ 2*z.B by linarith [z.B_pos])
theorem slice_surj (x p):(z.slice x p).Surjective :=
  Obj.Sub.proj_surjective _
end
variable (z:Sheets true)
theorem free_V₂' {p} (hp:z.Has p) (x) :
    (z.V₂ x p).Free (2*z.B) (z.v x).dim :=
  z.free_red₂ hp _
theorem free_Vy' {p} (hp:z.Has p) (x) :
    (z.Vy x p).Free z.B (z.v x).dim :=
  (z.free_V₂' hp x).crop (half_pos z.B_pos).le z.B_pos.le (show z.B/2 + z.B ≤ 2*z.B by linarith [z.B_pos])
end Sheets
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.FlightPage
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth NSA.Transfer NSA.Transfer.Prog
open HX
variable {plain:Bool}
namespace NF

def coherentCore (k : NF) {p : HPrime} {I : NSA.Obj.{0}} (A : Arr (k.fin p) (Arr k.Gal (k.mat I I))) : Prop :=
  readProp ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Nat.Primes))) × (Type 0))) × (FinEmb ρ.1.1.2.K ρ.1.2 → (ρ.1.1.2.K ≃ₐ[ℚ] ρ.1.1.2.K) → Matrix ρ.2 ρ.2 ρ.1.1.2.K)) (fun ρ => ∀ (v : FinEmb ρ.1.1.1.2.K ρ.1.1.2) g σ, IsInertia v g → ρ.2 v (g * σ) = ρ.2 v σ) (push _ _ (Arr (fin k p) (Arr (Gal k) (mat k I I))) (push _ _ (fixed (Type 0)) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p) I) A)

end NF
namespace Params
variable (z:Params)
def Coherent {p:HPrime} (A:z.localMat p):Prop :=
  NF.coherentCore z.k A
def sepBill (s:Slot) (p:HPrime):(fixed ℕ) :=
  2 * s.m z.n * hnceil (z.k.diff p / p.log)
def ratioBill (s:Slot):(fixed ℕ):= s.m z.n
end Params
class FlightPage (z:Plates plain):Prop where
  flies_zero (s p m n):z.Flies s p m n 0
  flies_add {s p m n A B} :
    z.Flies s p m n A → z.Flies s p m n B → z.Flies s p m n (A+B)
  flies_neg {s p m n A} :
    z.Flies s p m n A → z.Flies s p m n (-A)
  flies_mul {s p m n o A B} :
    z.Flies s p n o A → z.Flies s p m n B → z.Flies s p m o (A*B)
  flies_res {s t p m n A} :
    z.Live s → t ≤ s → z.Flies s p m n A → z.Flies t p m n A
  flies_ok {s p m n A} :
    z.Flies s p m n A → z.OkLocal (z.vertical p (z.powMat p (m.shift-n.shift)) * A)
  flies_sep {p:HPrime} {m n:Mode} {A:z.localMat p} :
    z.OkLocal A → m.shape ≤ n.shape → n.IsSep → n.shift ≤ m.shift →
      ∀ s,z.Flies s p m n A
  flies_coherent {p:HPrime} {m n:Mode} {A:z.localMat p} :
    z.OkLocal A → z.Coherent A → m.shape ≤ n.shape → n.shift ≤ m.shift →
      ∀ s,z.Flies s p m n A
  flies_twist (s p m e):z.FliesV s p m (m.twist e) (z.powMat p e)
  sub_shape {m n:Mode} :
    m.shape ≤ n.shape → n.shift ≤ m.shift → ∀ s p,z.Sub s p m n
  sub_sep (s p) :
    z.Sub s p (Mode.sep.twist (z.sepBill s p)) .canon
  sub_ratio (s p) :
    z.Sub s p (Mode.ratio.twist (z.ratioBill s)) .sep
namespace Plates
export FlightPage (flies_zero flies_add flies_neg flies_mul flies_res flies_ok flies_sep
  flies_coherent flies_twist sub_shape sub_sep sub_ratio)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.LensPage
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
variable {plain:Bool}
class LensPage (z:Plates plain):Prop where
  lo_surj {s t p k} :
    z.Pairing s t p k → (z.lo s t p).Surjective
  hi_surj {s t p k} :
    z.Pairing s t p k → (z.hi s t p).Surjective
  dim_Lens_mass {s t p k} :
    z.Pairing s t p k → (z.Lens s t p).dim = (z.unit * z.G.res (s.t * t.nu * p.log))
  lo_ey {s t p k x} :
    z.Pairing s t p k → z.Width x →
    (z.lo s t p).comp (z.ey s p x) = (z.hi s t p).comp (z.ey t p x)
  ey_joint {s t p k x} :
    z.Pairing s t p k → z.Width x →
    ((s.t + t.t) * p.log = x) →
    ((z.ey s p x).pair (z.ey t p x)).image (z.arc p x s.a s.b).range =
      ((z.lo s t p).copair (-(z.hi s t p))).ker
  le_lo_ker {s t p k} :
    z.Pairing s t p k →
    (z.Y s p .canon).rollIm (z.G.res ((t.t + s.t) * p.log / t.a)) ≤
      (z.lo s t p).ker
  lo_ker_le {s t p k} :
    z.Pairing s t p k →
    (z.lo s t p).ker ≤ (z.Y s p .canon).rollIm (z.G.res ((t.t - s.t) * p.log / t.b))
  le_hi_ker {s t p k e} :
    z.Pairing s t p k →
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) ((s.t + t.t / (p.num ^ k)) * p.log) (z.fare p (e:(fixed ℕ)))) →
    (z.powY t p .canon e).range ≤ (z.hi s t p).ker
  hi_ker_le {s t p k e} :
    z.Pairing s t p k →
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (z.fare p (e:(fixed ℕ))) ((s.t - t.t / (p.num ^ k)) * p.log)) →
    (z.hi s t p).ker ≤ (z.powY t p .canon e).range
  lo_ker_layer {s t p k w} :
    z.Pairing s t p k →
    w ≤ s → w.I = s.I →
    (z.lo s t p).ker ⊓ (z.resY s w p .canon).ker ≤
      (z.Y s p .canon).rollIm (z.G.res ((t.t - (s.t - w.t)) * p.log / t.b))
  focus_comm {s t p k r u} :
    z.Pairing s t p k →
    r ≤ s → u ≤ t → z.Pairing r u p k →
    (z.focus s t r u p).comp (z.lo s t p) = (z.lo r u p).comp (z.resY s r p .canon) ∧
    (z.focus s t r u p).comp (z.hi s t p) = (z.hi r u p).comp (z.resY t u p .canon)
  beam_comm {s t p k A B} :
    z.Pairing s t p k →
    z.OkLocal A → z.OkLocal B → z.Coherent A → z.Coherent B →
    (∀ v σ,A v σ = B v (z.k.asHigh v k σ)) →
    (z.beam s t p A B).comp (z.lo s t p) =
      (z.lo s t p).comp (z.fly s p .canon .canon A) ∧
    (z.beam s t p A B).comp (z.hi s t p) =
      (z.hi s t p).comp (z.fly t p .canon .canon B)
namespace Plates
export LensPage (lo_surj hi_surj dim_Lens_mass lo_ey ey_joint le_lo_ker lo_ker_le le_hi_ker
  hi_ker_le lo_ker_layer focus_comm beam_comm)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.TrayPage
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
variable {plain:Bool}
namespace Params
open Classical
variable (z:Params)
def Seat (q:(fixed ℕ)):= z.d.Mod (z.load q)
def unwind (p:HPrime) (q:(fixed ℕ)) (m:Mode) :=
  if p = z.q then m.twist (-(q:(fixed ℤ))) else m
end Params
def Mounts {G:Scale} {kx:Sig G} {C:HX G kx} {X X' Y Y': C.Obj} {Z:X.Sub} {Z': X'.Sub}
    (f:HX.Hom X X') (g:HX.Hom Y Y') (π:HX.Hom Z.obj Y) (π': HX.Hom Z'.obj Y') :=
  ∃ h:f.image Z ≤ Z',π'.comp (f.subMap Z Z' h) = g.comp π
open Classical
class TrayPage (z:Plates plain):Prop where
  free_Y₂_mass {s p} :
    z.Live s → z.Has p → (z.Y₂ s p).Free (2*z.B) (z.unit * z.G.res s.mu)
  ey₂_wide {s p x} :
    z.Live s → z.Has p → z.Wide x →
    (z.ey₂ s p x).Surjective ∧
      (z.ey₂ s p x).ker.zone = z.red₂ p (z.ev s x).ker.zone
  roll_le_tray {s p q} :
    z.Live s → z.Has p → z.Seat q → ∀ m,(z.Y₂ s p).rollIm z.B ≤ z.tray s p q m
  pour_surj {s p q} :
    z.Live s → z.Has p → z.Seat q → ∀ m,(z.pour s p q m).Surjective
  pour_ker {s p q} :
    z.Live s → z.Has p → z.Seat q → ∀ m,(z.pour s p q m).ker = (z.tray s p q m).obj.rollIm z.B
  tray_unwind {s p q} :
    z.Live s → z.Has p → z.Seat q →
    z.tray s p q (z.unwind p q .canon) = (z.Y₂ s p).rollIm (z.B/2)
  tray_dim_mass {s p q m} :
    z.Live s → z.Has p → z.Seat q → z.Valid m →
    (z.tray s p q m).dim = (3*z.B/2) * (z.unit * z.G.res s.mu) +
      z.cost s p m - (if p = z.q then (z.unit * z.G.res (z.fare z.q q * s.nu)) else 0)
  pour_sub {s p q m n} :
    z.Live s → z.Has p → z.Seat q → z.Valid m → z.Valid n → z.Sub s p m n →
    Mounts (Hom.id _) (z.changeY s p m n) (z.pour s p q m) (z.pour s p q n)
  ey₂_vy₂ {s p x y A} :
    z.Live s → z.Has p → z.Pass x y A →
    (z.ey₂ s p y).comp (z.vy₂ p x y A) = (z.ver₂ s p A).comp (z.ey₂ s p x)
  res₂_ey₂ {s t p x} :
    z.Live s → t ≤ s → z.Has p → z.Width x →
    (z.res₂ s t p).comp (z.ey₂ s p x) = z.ey₂ t p x
  pour_res {s t p q m} :
    z.Live s → t ≤ s → z.Has p → z.Seat q → z.Valid m →
    Mounts (z.res₂ s t p) (z.resY s t p m) (z.pour s p q m) (z.pour t p q m)
  pour_ver {s p q m n A} :
    z.Live s → z.Has p → z.Seat q → z.Valid m → z.Valid n →
    z.OK A → z.FliesV s p m n A →
    Mounts (z.ver₂ s p A) (z.verY s p m n A) (z.pour s p q m) (z.pour s p q n)
  pour_ey {s p q x} :
    z.Live s → z.Has p → z.Seat q → z.Width x →
    Mounts ((z.ver₂ s p (z.powMat z.q q)).comp (z.ey₂ s p x)) (z.ey s p x)
      (z.slice x p) (z.pour s p q .canon)
  pour_more {s p q q' m} :
    z.Live s → z.Has p → z.Seat q → z.Seat q' → z.Valid m → q ≤ q' →
    Mounts (z.ver₂ s p (z.powMat z.q ((q':(fixed ℤ))-(q:(fixed ℤ))))) (Hom.id _)
      (z.pour s p q m) (z.pour s p q' m)
namespace Plates
export TrayPage (free_Y₂_mass ey₂_wide roll_le_tray pour_surj pour_ker tray_unwind tray_dim_mass
  pour_sub ey₂_vy₂ res₂_ey₂ pour_res pour_ver pour_ey pour_more)
end Plates
namespace Plates
variable (z:Plates plain)
def edge (s t:Slot) (p:HPrime) (m:Mode):(z.Y s p m).Sub :=
  (z.pour s p 0 m).image ((z.tray s p 0 m).inc.preimage (z.res₂ s t p).ker)
theorem legal_edge:Legal z.edge:= by unfold edge; exact (fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_3) (Plot.app (Plot.app (Obj.Sub.legal_obj J_3) (Plot.app (Plot.app (legal_Y₂ z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (legal_auto 0 J_3)) a_3))) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pour z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (legal_auto 0 J_3)) a_3)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_3) (Plot.app (Plot.app (Obj.Sub.legal_obj J_3) (Plot.app (Plot.app (legal_Y₂ z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (legal_auto 0 J_3)) a_3))) (Plot.app (Plot.app (legal_Y₂ z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Obj.Sub.legal_inc J_3) (Plot.app (Plot.app (legal_Y₂ z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (legal_auto 0 J_3)) a_3))) (Plot.app (Plot.app (Plot.app (Hom.legal_ker J_3) (Plot.app (Plot.app (legal_Y₂ z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (legal_Y₂ z J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_res₂ z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))))
end Plates
class EdgePage (z:Plates plain):Prop where
  fly_edge_cleared {s t p m n A} :
    z.Live s → t ≤ s → z.Has p → z.Valid m → z.Valid n →
    z.Flies s p m n A → z.Flies s p .canon .canon A →
    (z.fly s p m n A).image (z.edge s t p m) ≤ z.edge s t p n
namespace Plates
export EdgePage (fly_edge_cleared)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.MaskPage
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth NSA.Transfer NSA.Transfer.Prog
open HX
variable {plain:Bool}
namespace Plates
variable (z:Plates plain)
def MM (s:Slot) (x y:(fixed ℝ)) (A:z.branch):z.C.Zone (Knobs.prod z.w z.w) :=
  (((z.ev s x).prod (z.ev s y)).preimage (z.br s A).graph).zone
def escape (s:Slot) (p:HPrime) (q:(fixed ℕ)) (A:z.branch) :=
  let c:= z.unwind p q .canon
  let m:= z.unwind p q .sep
  let U:= (z.changeY s p c m).range
  ((z.brY s p m m A).image U).leak U
def emit (s:Slot) (p:HPrime) (q:(fixed ℕ)) (x y:(fixed ℝ)) (m n:Mode)
    (U:z.C.Zone (Knobs.prod z.w z.w)):(HX.Obj.prod (z.Y s p m) (z.Y s p n)).Sub :=
  ((z.pour s p q m).prod (z.pour s p q n)).image <|
  ((z.tray s p q m).inc.prod (z.tray s p q n).inc).preimage <|
  ((z.ey₂ s p x).prod (z.ey₂ s p y)).image <|
  (HX.Obj.prod (z.V₂ x p) (z.V₂ y p)).hull (z.red₂ p U)
set_option maxHeartbeats 950000 in
theorem legal_MM:Legal z.MM:= by
  refine legal_fun fun _ s₀ hs₀=> plot_fun fun _ R1 x₀ hx₀ =>
    plot_fun fun _ R2 y₀ hy₀=> plot_fun fun P R3 a₀ ha₀=> ?_
  have hs := (((hs₀.reindex R1).reindex R2).reindex R3)
  have hx := ((hx₀.reindex R2).reindex R3)
  have hy := (hy₀.reindex R3)
  have ha := ha₀
  have X:=z.toSheets.legal_X.map hs
  have A:=z.toSheets.legal_V.map hx
  have B:=z.toSheets.legal_V.map hy
  have AB:=(Obj.legal_prod.map A).app B
  have XX:=(Obj.legal_prod.map X).app X
  have E:=(((((Hom.legal_prod.map A).app X).app B).app X).app ((z.legal_ev.map hs).app hx)).app ((z.legal_ev.map hs).app hy)
  have F:=((Hom.legal_graph.map X).app X).app ((z.legal_br.map hs).app ha)
  exact (Obj.Sub.legal_zone.map AB).app ((((Hom.legal_preimage.map AB).app XX).app E).app F)
theorem plotMode {I:Probe} {p:I→ HPrime} {q:I→ fixed ℕ} (a:Plot p) (b:Plot q) (m:Mode):
    Plot (fun i=> z.unwind (p i) (q i) m) := by
  classical
  unfold Params.unwind Mode.twist
  refine plot_ite (((legal_internal_eq.map (legal_auto (fixed Nat.Primes) I)).app a).app (legal_auto z.q I)) ?_ (legal_auto m I)
  exact Lift.plot_map₂ Mode.shiftGauge (legal_auto m I)
    (Lift.plot_map (Neg.neg : ℤ → ℤ) (Lift.plot_map (fun k : ℕ => (k:ℤ)) b))
set_option maxHeartbeats 1100000 in
theorem legal_escape:Legal z.escape:= by
  refine legal_fun fun _ s₀ hs₀=> plot_fun fun _ R1 p₀ hp₀ =>
    plot_fun fun _ R2 q₀ hq₀=> plot_fun fun P R3 a₀ ha₀=> ?_
  have hs := (((hs₀.reindex R1).reindex R2).reindex R3)
  have hp := ((hp₀.reindex R2).reindex R3)
  have hq := (hq₀.reindex R3)
  have ha := ha₀
  have c:=z.plotMode hp hq .canon
  have m:=z.plotMode hp hq .sep
  have y:=(z.legal_Y.map hs).app hp
  have C:=y.app c
  have M:=y.app m
  have f:=(((z.legal_changeY.map hs).app hp).app c).app m
  have w:=((Hom.legal_range.map C).app M).app f
  have b:=((((z.legal_brY.map hs).app hp).app m).app m).app ha
  exact ((Obj.Sub.legal_leak.map M).app ((((Hom.legal_image.map M).app M).app b).app w)).app w
set_option maxHeartbeats 1600000 in
theorem legal_emit:Legal z.emit:= by
  refine legal_fun fun _ s₀ hs₀=> plot_fun fun _ R1 p₀ hp₀ =>
    plot_fun fun _ R2 q₀ hq₀=> plot_fun fun _ R3 x₀ hx₀ =>
    plot_fun fun _ R4 y₀ hy₀=> plot_fun fun _ R5 m₀ hm₀ =>
    plot_fun fun _ R6 n₀ hn₀=> plot_fun fun P R7 u₀ hu₀=> ?_
  have hs := (((((((hs₀.reindex R1).reindex R2).reindex R3).reindex R4).reindex R5).reindex R6).reindex R7)
  have hp := ((((((hp₀.reindex R2).reindex R3).reindex R4).reindex R5).reindex R6).reindex R7)
  have hq := (((((hq₀.reindex R3).reindex R4).reindex R5).reindex R6).reindex R7)
  have hx := ((((hx₀.reindex R4).reindex R5).reindex R6).reindex R7)
  have hy := (((hy₀.reindex R5).reindex R6).reindex R7)
  have hm := ((hm₀.reindex R6).reindex R7)
  have hn := (hn₀.reindex R7)
  have hu := hu₀
  have A:=(z.toSheets.legal_V₂.map hx).app hp
  have B:=(z.toSheets.legal_V₂.map hy).app hp
  have AB:=(Obj.legal_prod.map A).app B
  have W:=(z.legal_Y₂.map hs).app hp
  have WW:=(Obj.legal_prod.map W).app W
  have y:=(z.legal_Y.map hs).app hp
  have M:=y.app hm
  have N:=y.app hn
  have MN:=(Obj.legal_prod.map M).app N
  have t:=((z.legal_tray.map hs).app hp).app hq
  have r:=t.app hm
  have s:=t.app hn
  have R:=(Obj.Sub.legal_obj.map W).app r
  have S:=(Obj.Sub.legal_obj.map W).app s
  have RS:=(Obj.legal_prod.map R).app S
  have o:=((z.legal_pour.map hs).app hp).app hq
  have f:=(((((Hom.legal_prod.map R).app M).app S).app N).app (o.app hm)).app (o.app hn)
  have e:=(z.legal_ey₂.map hs).app hp
  have d:=(((((Hom.legal_prod.map A).app W).app B).app W).app (e.app hx)).app (e.app hy)
  have i:=(((((Hom.legal_prod.map R).app W).app S).app W).app
    ((Obj.Sub.legal_inc.map W).app r)).app ((Obj.Sub.legal_inc.map W).app s)
  have a:=((z.toChassis.legal_red₂.map hp).app (legal_auto (Knobs.prod z.w z.w) P)).app hu
  have b:=(Obj.legal_hull.map AB).app a
  have g:=(((Hom.legal_image.map AB).app WW).app d).app b
  have h:=(((Hom.legal_preimage.map RS).app WW).app i).app g
  exact (((Hom.legal_image.map RS).app MN).app f).app h
end Plates
class MaskPage (z:Plates plain):Prop where
  emit_MM {s p q x y m n A} :
    z.Live s → z.Has p → z.Seat q → z.Width x → z.Width y → z.Valid m → z.Valid n →
    z.CheapB A → z.FliesB s p m n A →
    z.emit s p q x y m n (z.MM s x y A) ≤ (z.brY s p m n A).graph
namespace Plates
export MaskPage (emit_MM)
end Plates
namespace Params
variable (z:Params)
def booking:(fixed ℕ) :=
  hnceil (z.floorWide * z.n)

def bookCore (e : Hy ℕ) (ps : HFinset hPrimes) : fixed Nat :=
  Prog.read ((_ : ((_ : PUnit.{1}) × (Nat))) × (Finset Nat.Primes)) (fun ρ => Nat) (fun ρ => ∏ p ∈ ρ.2,p.val ^ ρ.1.2) (push _ _ (HFinset hPrimes) (push _ _ (fixed Nat) empty e) ps) (fixed Nat) (by
    obtain ⟨j, ae, he⟩ := exists_rep_hy e
    obtain ⟨r1, aps, hps⟩ := (rep_hFinset (rep_std j Nat.Primes)).exists_rep ps
    exact NSA.Transfer.Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (he.reidx r1)) hps) (rep_std r1.stage Nat))

def bookingNum : Hy ℕ := bookCore z.booking z.primes
def booked (A:z.branch):z.branch :=
  z.vert (z.natMat z.bookingNum) * A
end Params
class PricePage (z:Plates true):Prop where
  ht_ev {s x} :
    z.Live s → z.Wide x →
    z.height (z.ev s x).ker.zone ≤ z.G.res (x*s.nu + z.K0 * s.self)
  ht_MM {s x y A} :
    z.Live s → z.Wide x → z.Wide y →
    z.Dyad s → z.OkB A → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (x + z.htB A + z.logSize z.bookingNum) (y)) →
    z.height (z.MM s x y (z.booked A)) ≤ z.G.res (y*s.nu + z.K0 * s.self)
namespace Plates
export PricePage (ht_ev ht_MM)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.SectionPage
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
variable {plain:Bool}
class SectionPage (z:Plates plain):Prop where
  unit_nonneg:0 ≤ z.unit
  dim_V_mass {x} :
    z.Width x → (z.V x).dim = z.unit * z.G.res x
  dim_V_bound_mass (x:(fixed ℝ)) :
    (z.V x).dim ≤ z.unit * z.B
  ht_v (x:(fixed ℝ)):z.height (z.v x) = 0
  ht_den:z.height z.den = 0
  vx_desc {x y A}: z.Pass x y A →
    ∃ h:Descends (z.V x) (z.V y) (z.track A),z.vx x y A = h.hom
  vy₂_desc {p x y A}: z.Has p → z.Pass x y A →
    ∃ h:Descends (z.V₂ x p) (z.V₂ y p) (z.track A),z.vy₂ p x y A = h.hom
  slice_vy {p x y A}: z.Has p → z.Pass x y A →
    ∃ h:(z.vy₂ p x y A).image (z.film x p) ≤ z.film y p,
      (z.slice y p).comp ((z.vy₂ p x y A).subMap _ _ h) =
        (z.vy p x y A).comp (z.slice x p)
  vx_radix {x y w} {m:(fixed ℕ)} :
    z.Width x → z.Width y → z.Width w → 0 < m →
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.sharp.v) (x + y) (w)) → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.sharp.v) (z.logSize m) (x)) →
    ((z.vx x w 1).copair (z.vx y w (z.natMat m))).Bijective
namespace Plates
export SectionPage (unit_nonneg dim_V_mass dim_V_bound_mass ht_v ht_den vx_desc vy₂_desc slice_vy
  vx_radix)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Pages
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
class Pages {plain:Bool} (z:Plates plain):Prop extends
  SectionPage z,ColdPage z,FlightPage z,HotPage z,TrayPage z,
  EdgePage z,MaskPage z,DigitPage z,LensPage z
structure Trial (plain:Bool) extends Plates plain where
  pages:Pages toPlates
instance {plain : Bool} (z : Trial plain) : Pages z.toPlates:= z.pages
abbrev Chassis.rate (z:Chassis):= z.Q.δ
structure Factory extends Trial true where
  unit_eq:toChassis.unit = 1
  discount:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (h.v) (toChassis.rate.val) (1)
  price_page:PricePage toPlates
instance (z : Factory) : PricePage z.toPlates:= z.price_page
open HX Classical
namespace Factory
variable (z:Factory)
theorem dim_V {x} :
    z.Width x → (z.V x).dim = z.G.res x:= by
  simpa only [unit_eq,one_mul,mul_one] using z.dim_V_mass (x:= x)
theorem dim_V_bound (x:(fixed ℝ)) :
    (z.V x).dim ≤ z.B:= by
  simpa only [unit_eq,one_mul,mul_one] using z.dim_V_bound_mass x
theorem ev_pi_dim {x} {I:NSA.Obj.{0}} [z.G.Small I] {s:I → Slot} :
    z.Width x → Legal s → (∀ i,z.Live (s i)) → (∀ i j,i ≠ j → (s i).Apart (s j)) →
    (Hom.pi (fun i => z.ev (s i) x)).range.dim =
      min (z.G.res x) (Scale.sum (fun i => z.G.res (s i).mu)):= by
  simpa only [unit_eq,one_mul,mul_one] using z.ev_pi_dim_mass (x:= x) (I:= I) (s:= s)
theorem rad_rank {s l r} :
    z.Live s → s.Cell l r → ((z.rad s).slice l r).rank = z.G.res (s.muOn l r):= by
  simpa only [unit_eq,one_mul,mul_one] using z.rad_rank_mass (s:= s) (l:= l) (r:= r)
theorem free_Y {s p m} :
    z.Live s → z.Has p → z.Valid m → (z.Y s p m).Free z.B (z.G.res s.mu):= by
  simpa only [unit_eq,one_mul,mul_one] using z.free_Y_mass (s:= s) (p:= p) (m:= m)
theorem radY_rank {s p m a b} :
    z.Live s → z.Has p → z.Valid m → s.Cell a b →
    ((z.radY s p m).slice a b).range.dim = z.B * (z.G.res (s.muOn a b)):= by
  simpa only [unit_eq,one_mul,mul_one] using z.radY_rank_mass (s:= s) (p:= p) (m:= m) (a:= a) (b:= b)
theorem cost_twist {s p m e} :
    z.Live s → z.Has p → z.Valid m → z.d.Mod (z.load e) →
    z.cost s p (m.twist e) = z.cost s p m - (z.G.res (z.fare p e * s.nu)):= by
  simpa only [unit_eq,one_mul,mul_one] using z.cost_twist_mass (s:= s) (p:= p) (m:= m) (e:= e)
theorem dim_changeY {s p m n} :
    z.Live s → z.Has p → z.Valid m → z.Valid n → z.Sub s p m n →
    (z.changeY s p m n).range.dim =
      z.B * (z.G.res s.mu) - (z.cost s p n - z.cost s p m):= by
  simpa only [unit_eq,one_mul,mul_one] using z.dim_changeY_mass (s:= s) (p:= p) (m:= m) (n:= n)
theorem free_Y₂ {s p} :
    z.Live s → z.Has p → (z.Y₂ s p).Free (2*z.B) (z.G.res s.mu):= by
  simpa only [unit_eq,one_mul,mul_one] using z.free_Y₂_mass (s:= s) (p:= p)
theorem tray_dim {s p q m} :
    z.Live s → z.Has p → z.Seat q → z.Valid m →
    (z.tray s p q m).dim = (3*z.B/2) * (z.G.res s.mu) +
      z.cost s p m - (if p = z.q then (z.G.res (z.fare z.q q * s.nu)) else 0):= by
  simpa only [unit_eq,one_mul,mul_one] using z.tray_dim_mass (s:= s) (p:= p) (q:= q) (m:= m)
theorem arc_free {p x a b} :
    z.Has p → z.Width x → 0 < a → a ≤ b → b ≤ a*p.num →
    (z.arc p x a b).range.Free z.B ((z.G.res (x * (hlog (b/a) / p.log)))):= by
  simpa only [unit_eq,one_mul,mul_one] using z.arc_free_mass (p:= p) (x:= x) (a:= a) (b:= b)
theorem dim_Lens {s t p k} :
    z.Pairing s t p k → (z.Lens s t p).dim = (z.G.res (s.t * t.nu * p.log)):= by
  simpa only [unit_eq,one_mul,mul_one] using z.dim_Lens_mass (s:= s) (t:= t) (p:= p) (k:= k)
theorem dim_X {s} (hs:z.Live s):(z.X s).dim = z.G.res s.mu :=
  z.dim_V hs.mu
theorem dim_v {x} (hx:z.Width x):(z.v x).dim = z.G.res x :=
  (Zone.dim_obj _).symm.trans (z.dim_V hx)
theorem dim_v_bound (x):(z.v x).dim ≤ z.B :=
  (Zone.dim_obj _).symm.le.trans (z.dim_V_bound x)
theorem free_V₂ {p x} (hp:z.Has p) (hx:z.Width x) :
    (z.V₂ x p).Free (2*z.B) (z.G.res x):= by
  rw [← z.dim_V hx]; exact z.free_V₂_dim hp _
theorem free_Vy {p x} (hp:z.Has p) (hx:z.Width x) :
    (z.Vy x p).Free z.B (z.G.res x):= by
  rw [← z.dim_V hx]; exact z.free_Vy_dim hp _
end Factory
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.EllipticRank.Rebase.Raw
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
namespace Params
variable (z:Params)
def loft:= (z.basic.mid z.bigger).v
def ledge:= (z.basic.mid (z.basic.mid z.bigger)).v
def Extra (s:Slot) :=
  s.t ≤ z.loft ∧ s.a⁻¹ ≤ z.bar^2 ∧ s.b ≤ z.slotCap
end Params
class PlusPage (z:Plates true):Prop where
  plus_ev_self {s}: z.Extra s → z.ev s s.mu = Hom.id (z.X s)
  plus_ev_one {s x y}: z.Extra s → z.Pass x y 1 →
    (z.ev s y).comp (z.vx x y 1) = z.ev s x
  plus_res {s t x}: z.Extra s → t ≤ s → z.Width x →
    (z.res s t).comp (z.ev s x) = z.ev t x
namespace Plates
export PlusPage (plus_ev_self plus_ev_one plus_res)
def onDouble {plain} (z:Plates plain) (p:HPrime) {x} (U:(z.V x).Sub) :
    (z.V₂ x p).Sub:= (z.V₂ x p).hull (z.red₂ p U.zone)
def onMiddle {plain} (z:Plates plain) (p:HPrime) {x} (U:(z.V x).Sub) :
    (z.Vy x p).Sub:= (z.slice x p).image
      ((z.film x p).inc.preimage (z.onDouble p U))
theorem legal_onMiddle {plain} (z:Plates plain) :
    Legal (@onMiddle plain z):= by unfold onMiddle onDouble; exact (fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_2) (Plot.app (Plot.app (Obj.Sub.legal_obj J_2) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Sheets.legal_film z.toSheets J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Sheets.legal_slice z.toSheets J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_2) (Plot.app (Plot.app (Obj.Sub.legal_obj J_2) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Sheets.legal_film z.toSheets J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Obj.Sub.legal_inc J_2) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Sheets.legal_film z.toSheets J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Plot.app (Plot.app (Obj.legal_hull J_2) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Plot.app (Chassis.legal_red₂ z.toChassis J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Obj.legal_wire J_2) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Plot.app (Plot.app (Obj.Sub.legal_zone J_2) (Plot.app (Sheets.legal_V z.toSheets J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2)))))
end Plates
structure Air (z:Plates true) where
  fly₂ (s:Slot) (p:HPrime) (A:z.localMat p):HX.Hom (z.Y₂ s p) (z.Y₂ s p)
  legal_fly₂:Legal fly₂
structure AirPage {z:Plates true} (a:Air z):Prop where
  aux_spec {s p x y h} :
    z.Extra s → z.Has p → x = s.t * p.log → 0 ≤ y → 0 ≤ h →
    h ≤ z.bar → z.G.res (y + h*s.b) < z.G.res x → y ≤ x →
    ((z.arc p y s.a s.b).comp (z.cut p x y)).image
        (z.onMiddle p (z.ev s x).ker) ≤ (z.Vy y p).rollIm (z.G.res h)
  fly₂_one {s p} :
    z.Live s → z.Has p →
    a.fly₂ s p 1 = Hom.id _
  fly₂_add {s p A B} :
    z.Live s → z.Has p →
    z.Flies s p .canon .canon A → z.Flies s p .canon .canon B →
    a.fly₂ s p (A+B) = a.fly₂ s p A + a.fly₂ s p B
  fly₂_mul {s p A B} :
    z.Live s → z.Has p →
    z.Flies s p .canon .canon A → z.Flies s p .canon .canon B →
    a.fly₂ s p (A*B) = (a.fly₂ s p A).comp (a.fly₂ s p B)
  fly₂_res {s t p A} :
    z.Live s → z.Has p → t ≤ s → z.Flies s p .canon .canon A →
    (z.res₂ s t p).comp (a.fly₂ s p A) = (a.fly₂ t p A).comp (z.res₂ s t p)
  fly₂_mask {s p} :
    z.Live s → z.Has p → ∀ U f,(a.fly₂ s p (z.mask f)).image U ≤ U
  pour_fly {s p q m n A} :
    z.Live s → z.Has p → z.Seat q → z.Valid m → z.Valid n →
    z.Flies s p .canon .canon A → z.Flies s p m n A →
    Mounts (a.fly₂ s p A) (z.fly s p m n A) (z.pour s p q m) (z.pour s p q n)
  fly₂_ver {s p A} :
    z.Live s → z.Has p → z.OK A →
    a.fly₂ s p (z.atPrime p (z.vert A)) = z.ver₂ s p A
  emit₂_MM {s p x y A} :
    z.Live s → z.Has p → z.Wide x → z.Wide y →
    z.CheapB A → z.FliesB s p .canon .canon A →
    ((z.ey₂ s p x).prod (z.ey₂ s p y)).image
      ((HX.Obj.prod (z.V₂ x p) (z.V₂ y p)).hull (z.red₂ p (z.MM s x y A))) ≤
        (a.fly₂ s p (z.atPrime p A)).graph
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.EllipticRank.Rebase.Offer
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
abbrev Quota:NSA.Obj:= HFin (EjN 14)
abbrev quoteMesh:(fixed ℝ):= Slack 590000000
structure QuoteData where
  s:Stamp
  x:ℝ
  y:ℝ
abbrev Quotes:= fixed QuoteData
abbrev Quote:= Hy QuoteData
namespace Quote
def s (r:Quote):Slot:= Lift.map QuoteData.s r
def x (r:Quote):(fixed ℝ):= Lift.map QuoteData.x r
def y (r:Quote):(fixed ℝ):= Lift.map QuoteData.y r
def floor (r:Quote):= (r.y - r.s.mu)*r.s.nu
end Quote
namespace Params
variable (z:Params)
def Client (c:Quote) :=
  z.Live c.s ∧ quoteMesh⁻¹ ≤ c.s.mu ∧
  z.floorWide ≤ c.x ∧ c.x ≤ z.ledge ∧ z.floorWide ≤ c.y ∧ c.y ≤ z.ledge
def Buys (c:Quote) (A:z.branch) :=
  A = 0 ∨ ∃ B:z.branch,A = z.booked B ∧ z.Dyad c.s ∧ z.OkB B ∧
    c.x + z.htB B + z.logSize z.bookingNum + (Ej 0)⁻¹ ≤ c.y
def target (c:Quote) :=
  z.K0 / 100 * c.s.self
def cashBound (c:Quote) :=
  c.y*c.s.nu + z.K0/100000000 * c.s.self
abbrev Cart:= Arr Quota z.branch
def Filled (c:Quote) (f:z.Cart) :=
  ∀ i,z.Buys c (f i)
def replace (f:z.Cart) (i:Quota) (A:z.branch):z.Cart :=
  by classical exact opack (Function.update (fun j => f j) i A)
end Params
namespace Plates
variable (z:Plates true) [z.G.Small Quota]
def costCart (c:Quote) (f:z.Cart) (U:z.C.Zone z.w) :=
  z.bill c.s c.x c.y f ((z.X c.s).hull U)
set_option maxHeartbeats 800000 in
theorem legal_costCart : Legal z.costCart := by
  refine legal_fun fun _ c a => plot_fun fun _ r f b => plot_fun fun P q U d => ?_
  have k := (a.reindex r).reindex q
  have s := Lift.plot_map QuoteData.s k
  have x := Lift.plot_map QuoteData.x k
  have y := Lift.plot_map QuoteData.y k
  have v := (Obj.legal_hull.map (z.toSheets.legal_X.map s)).app d
  have u := ((legal_ieval.map (legal_auto Quota P)).app (legal_auto z.branch P)).app (b.reindex q)
  exact ((((((z.legal_bill.map (legal_auto Quota P)).app (plot_proof _)).app s).app x).app y).app u).app v
def Sale :=
  ∀ {c f},z.Client c → z.Filled c f →
    z.costCart c f ⊥ ≤ z.G.res (z.cashBound c) * z.unit
def Saturated (c:Quote) (f:z.Cart) :=
  z.Filled c f ∧ ∃ i:Quota,f i = 0 ∧ ∀ A,z.Buys c A →
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (Ej 12) ((z.costCart c (z.replace f i A) ⊥).val) ((z.costCart c f ⊥).val)
end Plates
structure QuoteSheet where
  J:NSA.Obj.{0}
  [finite:HFinite J]
  [nonempty:Nonempty J]
  ask:Arr J Quotes
  small:(hcard J:(fixed ℝ)) ≤ Slack 580000000
instance (q : QuoteSheet) : HFinite q.J:= q.finite
instance (q : QuoteSheet) : Nonempty q.J:= q.nonempty
namespace Params
def Quoted (z:Params) (q:QuoteSheet) :=
  ∀ j,z.Client (q.ask j)
def Net (z:Params) (q:QuoteSheet) :=
  z.Quoted q ∧ ∀ c:Quote,z.Client c → ∃ j,
    let d:Quote:= q.ask j
    |d.s.a - c.s.a| ≤ quoteMesh⁻¹ ∧
    |d.s.b - c.s.b| ≤ quoteMesh⁻¹ ∧
    |d.s.t - c.s.t| ≤ quoteMesh⁻¹ ∧
    |d.x - c.x| ≤ quoteMesh⁻¹ ∧
    |d.y - c.y| ≤ quoteMesh⁻¹ ∧
    (z.Dyad c.s → z.Dyad d.s)
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.EllipticRank.Rebase.Sync
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA NSA.Transfer Growth HX
namespace Sheets
variable {plain:Bool} (z:Sheets plain)
def restrict (U:z.C.Zone z.w) (x:(fixed ℝ)):(z.V x).Sub :=
  (z.V x).hull U
theorem legal_restrict:Legal z.restrict:= by unfold restrict; exact (fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Obj.legal_hull J_1) (Plot.app (legal_V z J_1) a_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
abbrev mass (U:z.C.Zone z.w):= (z.restrict U 1).dim
end Sheets
structure Sync (z:Plates true) (U:z.C.Zone z.w):Prop where
  ht:z.height U = 0
  track (A):U.image (z.track A) ≤ U
  dim_restrict {x} :
    z.Width x → (z.restrict U x).dim = z.mass U * z.G.res x
  ev {s x} :
    z.Live s → z.Width x →
    (z.ev s x).image (z.restrict U x) ≤ z.restrict U s.mu
  ev_extra {s x} :
    z.Extra s → 0 ≤ x → x ≤ z.loft^2 →
    (z.ev s x).image (z.restrict U x) ≤ z.restrict U s.mu
  br {s A} :
    z.Live s → z.CheapB A →
    (z.br s A).image (z.restrict U s.mu) ≤ z.restrict U s.mu
structure RadixSync {z:Plates true} (g:GridAction z.toSheets)
    (W:(fixed ℕ)) (U:z.C.Zone z.w):Prop extends Sync z U where
  dim:U.dim = z.G.res W * z.mass U
  strut (M):U.image (g.strut M) ≤ U
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.EllipticRank.Rebase.Result
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA NSA.Transfer Growth HX
open ScaleSeq
variable {plain:Bool}
structure GoodCut (z:Plates plain) (g:GridAction z.toSheets) (U:z.C.Zone z.w):Prop where
  den_le:z.den ≤ U
  ht:z.height U = 0
  track (A):U.image (z.track A) ≤ U
  strut (M):U.image (g.strut M) ≤ U
  dim_restrict {x} :
    z.Width x → (z.restrict U x).dim = z.mass U * z.G.res x
  ev {s x} :
    z.Live s → z.Width x →
    (z.ev s x).image (z.restrict U x) ≤ z.restrict U s.mu
  br {s A} :
    z.Live s → z.CheapB A →
    (z.br s A).image (z.restrict U s.mu) ≤ z.restrict U s.mu
  ey_image_dim {s p x} :
    z.Live s → z.Has p → z.Wide x →
    ((z.ey s p x).image (z.onMiddle p (z.restrict U x))).dim =
      z.B * (z.mass U * z.G.res s.mu)
structure Total (z:Plates plain):Prop where
  ey₂_all (s p):(z.ey₂ s p z.floorWide).Surjective
  pour_all {s}: z.Live s → ∀ p m,(z.pour s p 0 m).Surjective
  lo_all (s t p):(z.lo s t p).Surjective
  cost_all (s p m): |z.cost s p m| ≤ z.unit * z.B^2
structure Bounded (z:Plates plain) (g:GridAction z.toSheets) (W:(fixed ℕ))
    (top:z.C.Zone z.w):Prop where
  v_le (x):z.v x ≤ top
  zero:z.height top = 0
  den_track (A):z.den.image (z.track A) ≤ z.den
  top_track (A):top.image (z.track A) ≤ top
  top_strut (M):top.image (g.strut M) ≤ top
  dimension:top.dim - z.den.dim = z.unit * z.G.res W
namespace Params
def limit (z:Params) (c:Quote) :=
  c.y*c.s.nu + z.K0*c.s.self
end Params
def MeshSale (z:Plates plain) (q:QuoteSheet):Prop :=
  ∀ (j:q.J),let c:Quote:= q.ask j;
      z.Wide c.x → z.Wide c.y → ∀ A,z.Buys c A →
      OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (Slack 600000000) ((z.height (z.MM c.s c.x c.y A) / z.unit).val) (z.limit c)
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Flags.Covered
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v
open Function
variable {I J:Obj}
def Covered (α:I→ Type u) {S:Space} [∀ i,Law (α i) S]:Prop :=
  ∃ D:Probe,Nonempty D ∧ ∃ e:∀ i,D→ α i,Legal e ∧ ∀ i,Surjective (e i)
namespace Covered
variable {α:I→ Type u} {β:I→ Type v} {S T:Space}
variable [∀ i,Law (α i) S] [∀ i,Law (β i) T]
theorem nonempty (ha:Covered α) (i:I):Nonempty (α i) :=
  let ⟨_,ne,e,l,_⟩ := ha
  ne.map (e i)
theorem section_exists (ha:Covered α): ∃ x:∀ i,α i,Legal x :=
  let ⟨_,ne,e,l,_⟩ := ha
  ⟨fun i=> e i ne.some,legal_fun fun P _ k=> (l.map k).app (legal_auto ne.some P)⟩
theorem legal_all (ha:Covered α) (i:I) (x:α i):Legal x:= by
  obtain ⟨D,_,e,l,s⟩ := ha
  obtain ⟨d,rfl⟩ := s i x
  exact ((l.app (legal_auto i)).app (legal_auto d))
theorem reindex (ha:Covered α) (r:J→ I) (lr:Legal r) :
    Covered (fun j=> α (r j)) :=
  let ⟨D,ne,e,l,s⟩ := ha
  ⟨D,ne,fun j=> e (r j),legal_fun fun _ _ k=> l.map (lr.map k),fun j=> s (r j)⟩
theorem image (ha:Covered α) (f:∀ i,α i→ β i) (lf:Legal f)
    (sf:∀ i,Surjective (f i)):Covered β :=
  let ⟨D,ne,e,l,s⟩ := ha
  ⟨D,ne,fun i d=> f i (e i d),legal_fun fun _ _ k=> plot_fun fun _ r _ h=> (lf.map (k.reindex r)).app ((l.map (k.reindex r)).app h),fun i=> (sf i).comp (s i)⟩
theorem prod (ha:Covered α) (hb:Covered β) :
    Covered (fun i=> α i × β i):= by
  obtain ⟨D,⟨d⟩,e,l,s⟩ := ha
  obtain ⟨D',⟨d'⟩,e',l',s'⟩ := hb
  refine ⟨⟨ProdObj D D',inferInstance⟩,⟨ipair d d'⟩,fun i x=> (e i (ifst x),e' i (isnd x)),legal_fun fun _ _ k=> plot_fun fun _ r _ h=> plot_pair
    ((l.map (k.reindex r)).app (legal_ifst.map h)) ((l'.map (k.reindex r)).app (legal_isnd.map h)),?_⟩
  rintro i ⟨a,b⟩
  obtain ⟨x,rfl⟩ := s i a
  obtain ⟨y,rfl⟩ := s' i b
  exact ⟨ipair x y,by simp⟩
theorem of_probe [Testable I] (h:∀ (P:Probe) (r:Arr P I),
    Covered (fun i=> α (r i))):Covered α:= by
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A:= I)
  exact Eq.mp (congrArg (fun g:I→ I=> Covered (fun i=> α (g i))) (funext e))
    ((h P r).reindex (fun i=> s i) (legal_ieval_const s))
theorem internal (I J:Obj) [Testable J] (ne:Nonempty J) :
    Covered (fun _:I=> Obj.El J):= by
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A:= J)
  exact ⟨P,⟨s ne.some⟩,fun _ d=> r d,legal_fun fun _ _ _=> plot_fun fun _ _ _ h=> (legal_ieval_const r).map h,fun _ j=> ⟨_,e j⟩⟩
theorem of_token (D:Obj) [Testable D] (ne:Nonempty D)
    (f:∀ i,D→ α i) (lf:Legal f) (sf:∀ i,Surjective (f i)) :
    Covered α :=
  (internal I D ne).image f lf sf
open Growth Transfer Transfer.Prog
theorem exists_tiny_pos (G:Scale): ∃ x,G.Tiny x ∧ 0 < x:= by
  have p:= G.two_le
  have hp:0 < (G.v ^ idx)⁻¹:= by
    apply inv_pos.mpr
    exact (Cash.NSARules.hyper_powFacts G.v idx).2.1.resolve_right (by linarith)
  refine ⟨_,Scale.tiny_iff.mpr fun n=> ?_,hp⟩
  rw [abs_of_pos hp]
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy G.v idx
  apply (inv_lt_inv₀ (inv_pos.mp hp) (pow_pos G.v_pos n)).mpr
  apply (plt (pnp n ha) (ppow ha hb)).mpr
  filter_upwards [(ple (rep_std j (2:ℝ)) ha).mp p,(plt (rep_std j n) hb).mp (std_lt_idx n)] with i A B
  exact pow_lt_pow_right₀ (by linarith) B
variable {G:Scale}
set_option maxHeartbeats 1200000 in
private theorem internal_min {I D:Probe} (ne:Nonempty D)
    (f:I→ D→ G.R) (hf:Legal f) :
    ∃ t:Arr I D,∀ i d,f i (t i) ≤ f i d:= by
  obtain ⟨x,hx⟩ := (show Legal (fun p:ProdObj I D=> f (ifst p) (isnd p)) from legal_fun fun _ _ k=> (hf.map (legal_ifst.map k)).app (legal_isnd.map k)).approxRes
  have h i d:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.v) (x (ipair i d)) ((f i d).val):= by have v:= hx (ipair i d); simp only [ifst_ipair,isnd_ipair] at v; exact v
  obtain ⟨ε,e,p⟩ := exists_tiny_pos G
  have b i d: -ε⁻¹ ≤ x (ipair i d):= by
    have a:G.Tiny (x (ipair i d) - (f i d).val):= h i d
    have m:= a.mod.add (f i d).mod
    rw [sub_add_cancel] at m
    obtain ⟨n,k⟩ := Scale.mod_iff.mp m
    have l:= Scale.tiny_iff.mp e n
    rw [abs_of_pos p] at l
    have q:= inv_strictAnti₀ p l
    rw [inv_inv] at q
    exact neg_le.mpr ((neg_le_abs _).trans (k.trans q.le))
  obtain ⟨t,ht⟩: ∃ t:Arr I D,∀ i z,x (ipair i (t i)) ≤ x (ipair i z) + ε:= by
    obtain ⟨j,a,c,ha,hc⟩ := pair_rep_hy I.obj D.obj
    have v:Rep j (Arr (ProdObj I D) (fixed ℝ)) (fun i=> a i × c i→ ℝ):= 
      rep_arr (rep_prod ha hc) (rep_std j ℝ)
    obtain ⟨r,f,hf⟩ := v.exists_rep x
    obtain ⟨s,u,hu⟩ := (rep_std r.stage ℝ).exists_rep ε
    have ha:= (ha.reidx r).reidx s
    have hc:= (hc.reidx r).reidx s
    have hf:= hf.reidx s
    suffices h:Nonempty D→ 0 < ε→ (∀ i d,-ε⁻¹ ≤ x (ipair i d)) →
        ∃ t:Arr I D,∀ i z,x (ipair i (t i)) ≤ x (ipair i z) + ε from h ne p b
    refine Transfer.finish (j:=s.stage) _ (fun i=> Nonempty (c (r (s i)))→ 0 < u i →
      (∀ j d,-(u i)⁻¹ ≤ f (s i) (j,d)) →
      ∃ t:a (r (s i))→ c (r (s i)),∀ j z,f (s i) (j,t j) ≤ f (s i) (j,z) + u i) ?_ ?_
    · refine tr_arrow _ _ _ _ (tr_nonempty _ _ hc) (tr_arrow _ _ _ _ (plt (pz _) hu)
        (tr_arrow _ _ _ _ ?_ ?_))
      · refine tr_all _ _ _ _ ha fun _ d _ hd=> tr_all _ _ _ _ (hc.reidx d) fun _ t _ ht=> ?_
        have i:=(ha.reidx d).reidx t
        have l:=(hc.reidx d).reidx t
        exact ple (pn (pii ((hu.reidx d).reidx t))) (rep_ieval (rep_prod i l) (rep_std _ ℝ)
          ((hf.reidx d).reidx t) (rep_ipair i l (hd.reidx t) ht))
      · refine tr_ex _ _ _ _ (rep_arr ha hc) fun _ d _ hd=> tr_all _ _ _ _ (ha.reidx d)
          fun _ t _ ht=> tr_all _ _ _ _ ((hc.reidx d).reidx t) fun _ v _ hv=> ?_
        have i:=((ha.reidx d).reidx t).reidx v
        have l:=((hc.reidx d).reidx t).reidx v
        have f:=((hf.reidx d).reidx t).reidx v
        have h:=ht.reidx v
        have w:=rep_ieval i l ((hd.reidx t).reidx v) h
        exact ple (rep_ieval (rep_prod i l) (rep_std _ ℝ) f (rep_ipair i l h w))
          (pa (rep_ieval (rep_prod i l) (rep_std _ ℝ) f (rep_ipair i l h hv))
            (((hu.reidx d).reidx t).reidx v))
    · intro i ne p b
      have select (j:a (r (s i))): ∃ d,∀ z,f (s i) (j,d) ≤ f (s i) (j,z)+u i := by
        obtain ⟨d,hd⟩ := exists_lt_of_ciInf_lt
          (show (⨅ d,f (s i) (j,d)) < _ from lt_add_of_pos_right _ p)
        exact ⟨d,fun z=> hd.le.trans (add_le_add_left
          (ciInf_le ⟨_,by rintro _ ⟨d,rfl⟩; exact b j d⟩ z) _)⟩
      choose t h using select
      exact ⟨t,h⟩
  refine ⟨t,fun i d=> Scale.R.le_iff.mpr ?_⟩
  have a:G.Tiny (x (ipair i (t i)) - (f i (t i)).val):= h i (t i)
  have k:G.Tiny (x (ipair i d) - (f i d).val):= h i d
  apply Scale.tiny_iff.mpr
  intro n
  have v:= Scale.tiny_iff.mp ((a.neg.add k).add e) n
  rw [abs_of_nonneg (le_max_right ..)]
  apply max_lt _ ((abs_nonneg _).trans_lt v)
  exact lt_of_le_of_lt (by linarith [ht i d,le_abs_self (-(x (ipair i (t i)) - (f i (t i)).val)+(x (ipair i d)-(f i d).val)+ε)]) v
variable [Testable I]
theorem min (ha:Covered α)
    (f:∀ i,α i→ G.R) (hf:Legal f) :
    ∃ x:∀ i,α i,Legal x ∧ ∀ i y,f i (x i) ≤ f i y:= by
  obtain ⟨D,ne,e,l,surj⟩ := ha
  obtain ⟨P,r,s,eq⟩ := Testable.exists_retract (A:= I)
  obtain ⟨t,ht⟩ := internal_min ne (fun i d=> f (r i) (e (r i) d)) (legal_fun fun _ _ k=> plot_fun fun _ v _ b =>
    (hf.map ((legal_ieval_const r).map (k.reindex v))).app
      ((l.map ((legal_ieval_const r).map (k.reindex v))).app b))
  refine ⟨fun i=> e i (t (s i)),legal_fun fun _ _ k=> (l.map k).app
    ((legal_ieval_const t).map ((legal_ieval_const s).map k)),fun i y=> ?_⟩
  obtain ⟨d,rfl⟩ := surj i y
  have h:f (r (s i)) (e _ (t (s i))) ≤ f (r (s i)) (e _ d):= ht _ d
  rwa [eq] at h
theorem max (ha:Covered α)
    (f:∀ i,α i→ G.R) (hf:Legal f) :
    ∃ x:∀ i,α i,Legal x ∧ ∀ i y,f i y ≤ f i (x i) :=
  let ⟨x,lx,h⟩ := ha.min (fun i y=> -f i y) (legal_fun fun _ _ k=> plot_fun fun _ v _ b=> Scale.legal_neg.map ((hf.map (k.reindex v)).app b))
  ⟨x,lx,fun i y=> neg_le_neg_iff.mp (h i y)⟩
theorem zeros (ha:Covered α) (f:∀ i,α i→ G.R) (hf:Legal f)
    (ex:∀ i,∃ y,f i y = 0) :
    ∃ x:∀ i,α i,Legal x ∧ ∀ i,f i (x i) = 0:= by
  obtain ⟨x,lx,h⟩ := ha.min (fun i y=> |f i y|) (legal_fun fun _ _ k=> plot_fun fun _ v _ b=> Scale.legal_abs.map ((hf.map (k.reindex v)).app b))
  refine ⟨x,lx,fun i=> ?_⟩
  obtain ⟨y,hy⟩ := ex i
  simpa [hy] using h i y
end Covered
def Detectable (G:Scale) (α:I→ Type u) {S:Space} [∀ i,Law (α i) S]:Prop :=
  ∃ d:∀ i,α i→ α i→ G.R,Legal d ∧ ∀ i x y,d i x y = 0 ↔ x = y
namespace Covered
variable {G:Scale}
theorem lift [Testable I] {α:I→ Type u} {β:I→ Type v} {S T:Space}
    [∀ i,Law (α i) S] [∀ i,Law (β i) T]
    (ha:Covered α) (db:Detectable G β)
    (f:∀ i,α i→ β i) (lf:Legal f) (z:∀ i,β i) (lz:Legal z)
    (ex:∀ i,∃ y,f i y = z i) :
    ∃ x:∀ i,α i,Legal x ∧ ∀ i,f i (x i) = z i:= by
  obtain ⟨d,ld,det⟩ := db
  simpa only [det] using ha.zeros (fun i y=> d i (f i y) (z i)) (legal_fun fun _ _ k =>
    plot_fun fun _ v _ b=> ((ld.map (k.reindex v)).app ((lf.map (k.reindex v)).app b)).app
      (lz.map (k.reindex v)))
    (by simpa only [det] using ex)
end Covered
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.HX.Compact
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
class Compact {G:Scale} {kx:Sig G} (C:HX G kx):Prop extends C.FullStock where
variable {G:Scale} {kx:Sig G} {C:HX G kx} {I:NSA.Obj}
theorem detectable_sub (X:I→ C.Obj) (hX:Legal X:= by assumption) :
    Detectable G (fun i=> (X i).Sub):= by
  refine ⟨fun _ U V=> U.leak V + V.leak U,legal_fun fun _ _ k =>
    plot_fun fun _ r _ a=> plot_fun fun _ v _ b =>
    (Scale.legal_add.map (((Obj.Sub.legal_leak.map (hX.map ((k.reindex r).reindex v))).app (a.reindex v)).app b)).app
      (((Obj.Sub.legal_leak.map (hX.map ((k.reindex r).reindex v))).app b).app (a.reindex v)),fun i U V=> ?_⟩
  rw [add_eq_zero_iff_of_nonneg (U.leak_nonneg V) (V.leak_nonneg U)]
  rw [Obj.Sub.leak_eq_zero,Obj.Sub.leak_eq_zero]
  exact le_antisymm_iff.symm
end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.Flags.GridCompact
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA NSA.Transfer Growth NSA.Transfer.Prog
open Classical
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
abbrev Arrays (V:C.Obj):= {u:(fixed ℝ) → V.Sub // Legal u}
def repair (s:Grain G) (u:Arrays V):V.Flag :=
  span s.weight (fun i => if s.weight i = s.lo then ⊤ else u.1 (s.weight i))
    Grain.weight_mod (by
      rw [← top_le_iff]
      obtain ⟨i,e⟩ := Grain.exists_weight_eq s.lo_mem
      exact le_trans (by rw [ite_eq_left e]) (Sub.le_join _ i))
    s.legal_weight (legal_fun fun P _ k =>
      plot_ite (((legal_internal_eq.map (legal_auto (fixed ℝ) P)).app (s.legal_weight.map k)).app (legal_auto s.lo P))
        (legal_auto (⊤:V.Sub) P) (u.2.map (s.legal_weight.map k)))
set_option maxHeartbeats 950000 in
theorem legal_repair : Legal (@repair G κ C) := by
  unfold repair
  refine legal_fun fun _ _ v => plot_fun fun _ q _ t => plot_fun fun P r _ hu => ?_
  have hv := (v.reindex q).reindex r
  have hs := t.reindex r
  refine (((((((((legal_span.map hv).app (Grain.plot_index hs)).app (plot_proof _)).app
    (plot_proof _)).app ?_).app ?_).app (plot_proof _)).app (plot_proof _)).app (plot_proof _)).app (plot_proof _)
  · exact plot_fun fun _ b _ k => Grain.plot_weight (hs.reindex b) k
  · refine plot_fun fun J b _ k => ?_
    have a := hs.reindex b
    have w := Grain.plot_weight a k
    exact plot_ite (((legal_internal_eq.map (legal_auto (fixed ℝ) J)).app w).app (Grain.legal_lo.map a))
      (Sub.legal_top.map (hv.reindex b)) ((plot_val (hu.reindex b)).app w)
theorem repair_on (s:Grain G) (u:Arrays V):(repair s u).On s:= by
  unfold repair
  exact span_on Grain.weight_mem
theorem On.repair {s:Grain G} {X:V.Flag} (hx:X.On s) :
    repair s ⟨X.cut,X.legal⟩ = X:= by
  unfold Flag.repair
  apply le_antisymm
  · rw [span_le]; intro i
    split
    · rw [hx.low (le_of_eq ‹_›)]
    · exact le_rfl
  · apply hx.le_of
    intro t e
    apply (show ∀ {a b:V.Sub},(∀ p,b ≤ p → a ≤ p) → a ≤ b from fun h => h _ le_rfl)
    intro p h
    rw [cut_span_le] at h
    obtain ⟨i,rfl⟩ := Grain.exists_weight_eq e
    refine le_trans ?_ (h i le_rfl)
    split
    · exact le_top
    · exact le_rfl
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
end

-- OAI.NumberTheory.RankCircuits.Flags.Cell
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Grain
open Growth Transfer Transfer.Prog Filter ShelfModel Lift
variable {G:Scale} (s:Grain G) {x t:(fixed ℝ)}

def upperPred (x : Hy ℝ) (p : IPred (fixed ℝ)) : IPred (ISub p) :=
  Prog.read ((_ : ((_ : PUnit.{1}) × (ℝ))) × (ℝ → Prop)) (fun ρ => Subtype ρ.2 → Prop) (fun ρ => fun a : Subtype ρ.2 => ρ.1.2 < a.val) (push _ _ (IPred (fixed ℝ)) (push _ _ (fixed Real) empty x) p) (IPred (ISub p)) (by
    obtain ⟨j, ax, hx⟩ := exists_rep_hy x
    obtain ⟨r1, ap, hp⟩ := (rep_arr (rep_std j ℝ) (rep_std j Prop)).exists_rep p
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hx.reidx r1)) hp) (rep_arr (rep_isubtype (rep_std r1.stage ℝ) hp) (rep_std r1.stage Prop)))

set_option maxHeartbeats 1500000 in
theorem rep_upperPred {j : Stage}
    {x : Hy Real} {ax : (i : Sample) → ℝ} (hx : Rep j x ax)
    {p : IPred (fixed ℝ)} {ap : (i : Sample) → ℝ → Prop} (hp : Rep j p ap) :
    Rep j (upperPred x p) (fun i => fun a : Subtype (ap i) => (ax i) < a.val) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hx) hp)
def cellPred : IPred s.index := upperPred s.lo (HFinset.pred s.points)
theorem mem_cellPred (i:s.index) : i ∈ s.cellPred ↔ s.lo < s.weight i := by
  obtain ⟨j,x,hx⟩ := exists_rep_hy s.lo
  obtain ⟨r,P,hp⟩ := (rep_arr (rep_std j ℝ) (rep_std j Prop)).exists_rep (HFinset.pred s.points)
  have hs := rep_isubtype (rep_std _ ℝ) hp
  obtain ⟨q,I,hi⟩ := hs.exists_rep i
  have a := (hx.reidx r).reidx q
  have b := hp.reidx q
  exact (rep_truth (rep_ieval (hs.reidx q) (rep_std _ Prop) (rep_upperPred a b) hi)).trans
    (plt a (rep_ival (rep_std _ ℝ) b hi)).symm
def cell:= ISub s.cellPred
instance : G.Small s.cell:= by unfold cell; infer_instance
def right (i:s.cell):= s.weight (ival i)
def left (i:s.cell):(fixed ℝ) :=
  Lift.map₂ (fun (p:Finset ℝ) (r:ℝ) => high (p.filter (· < r))) s.pointSet (s.right i)
variable (i:s.cell)
@[simp] theorem right_mem:s.right i ∈ s:= weight_mem _
theorem lo_lt_right:s.lo < s.right i:= (s.mem_cellPred _).mp (ival_mem i)
theorem left_spec:s.left i ∈ s ∧ s.left i < s.right i ∧
    ∀ y ∈ s,y < s.right i → y ≤ s.left i:= by
  obtain ⟨j,X,b⟩ := exists_rep_hy (s.right i)
  obtain ⟨r,S,k⟩ := (rep_hFinset (rep_std j ℝ)).exists_rep s.points
  have p := b.reidx r
  let F (n:Sample) := (S n).filter (· < X (r n))
  have d : Rep r.stage (s.left i) (fun n => high (F n)) :=
    rep_map₂ (fun (u:Finset ℝ) x => high (u.filter (· < x))) (s.point_rep k) p
  have a := rep_map low (s.point_rep k)
  have u : ∀ᶠ n in base r.stage, high (F n) ∈ F n := by
    filter_upwards [(plt a p).mp (s.lo_lt_right i),
      (HFinset.rep_mem (rep_std _ ℝ) k a).mp s.lo_mem] with n e h
    rw [high,dif_pos (show (F n).Nonempty from ⟨_,Finset.mem_filter.mpr ⟨h,e⟩⟩)]
    exact Finset.max'_mem ..
  refine ⟨(HFinset.rep_mem (rep_std _ ℝ) k d).mpr (u.mono fun _ e => (Finset.mem_filter.mp e).1),
    (plt d p).mpr (u.mono fun _ e => (Finset.mem_filter.mp e).2),?_⟩
  intro y hy le
  obtain ⟨o,Y,z⟩ := (rep_std r.stage ℝ).exists_rep y
  apply (ple z (d.reidx o)).mpr
  filter_upwards [(HFinset.rep_mem (rep_std _ ℝ) (k.reidx o) z).mp hy,
    (plt z (p.reidx o)).mp le] with n a c
  have e : Y n ∈ F (o n) := Finset.mem_filter.mpr ⟨a,c⟩
  rw [high,dif_pos ⟨_,e⟩]
  exact Finset.le_max' _ _ e
@[simp] theorem left_mem:s.left i ∈ s:= (s.left_spec i).1
theorem left_lt_right:s.left i < s.right i:= (s.left_spec i).2.1
theorem lo_le_left:s.lo ≤ s.left i:= lo_le (s.left_mem i)
theorem right_le_hi:s.right i ≤ s.hi:= le_hi (s.right_mem i)
theorem left_mod:G.Mod (s.left i):= s.mod (s.left_mem i)
theorem right_mod:G.Mod (s.right i):= s.mod (s.right_mem i)
theorem cell_bounds :
    s.lo ≤ s.left i ∧ s.left i < s.right i ∧ s.right i ≤ s.hi :=
  ⟨s.lo_le_left i,s.left_lt_right i,s.right_le_hi i⟩
theorem right_injective:Function.Injective s.right:= by
  intro a b h
  exact ival_inj (ival_inj h)
def width:= s.right i - s.left i
def mass:G.R:= G.res (s.right i) - G.res (s.left i)
theorem mass_nonneg:0 ≤ s.mass i:= by unfold mass; exact sub_nonneg.mpr (Piece.resMonoSand (s.left_mod i) (s.right_mod i) (s.left_lt_right i).le)
theorem mass_eq:s.mass i = G.res (s.width i):= by unfold mass; exact (Scale.res_sub (s.right_mod i) (s.left_mod i)).symm
theorem plot_cellPred {P:Probe} {s:P → Grain G} (h:Plot s) : Plot (fun i => (s i).cellPred) := by
  unfold cellPred upperPred
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) (legal_lo.map h))
    (plot_pred (legal_auto (fixed ℝ) P) (legal_points.map h)))
theorem plot_cell {P:Probe} {s:P → Grain G} (h:Plot s) : Plot (fun i => (s i).cell) :=
  plot_readType _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) (plot_index h)) (plot_cellPred h))
theorem plot_right {P:Probe} {s:P → Grain G} {i:∀ j,(s j).cell} (h:Plot s) (k:Plot i) :
    Plot (fun j => (s j).right (i j)) :=
  plot_weight h (HMeasure.plot_ival (plot_index h) (plot_cellPred h) k)
theorem plot_left {P:Probe} {s:P → Grain G} {i:∀ j,(s j).cell} (h:Plot s) (k:Plot i) :
    Plot (fun j => (s j).left (i j)) :=
  plot_map₂ (fun (u:Finset ℝ) x => high (u.filter (· < x))) (legal_pointSet.map h) (plot_right h k)
theorem legal_mass:Legal (@mass G):= by
  change Legal (fun (r:Grain G) (j:r.cell) =>
    G.res' _ (r.right_mod j) - G.res' _ (r.left_mod j))
  refine legal_fun fun _ _ h => plot_fun fun P r _ k => ?_
  have a := h.reindex r
  exact (Scale.legal_sub.map ((G.legal_res'.map (plot_right a k)).app (plot_proof _))).app
    ((G.legal_res'.map (plot_left a k)).app (plot_proof _))
def Has (t:(fixed ℝ)):= s.left i < t ∧ t ≤ s.right i
def Inside (t:(fixed ℝ)):= s.lo < t ∧ t ≤ s.hi
@[simp] theorem has_right:s.Has i (s.right i):= ⟨s.left_lt_right i,le_rfl⟩
variable {s i}
theorem le_left (hx:x ∈ s) (h:x < s.right i):x ≤ s.left i :=
  (s.left_spec i).2.2 _ hx h
theorem right_le (hx:x ∈ s) (h:s.left i < x):s.right i ≤ x :=
  le_of_not_gt fun k => not_le.mpr h (le_left hx k)
theorem Has.inside (h:s.Has i t):s.Inside t:= ⟨(s.lo_le_left i).trans_lt h.1,h.2.trans (s.right_le_hi i)⟩
theorem Has.ceil (h:s.Has i t):s.ceil t = s.right i :=
  le_antisymm (ceil_le (s.right_mem _) h.2)
    (right_le (ceil_mem h.inside.2) (h.1.trans_le (le_ceil h.inside.2)))
theorem Has.lt (h:s.Has i t) {j:s.cell} (k:s.Has j x)
    (l:s.right i < s.right j):t < x :=
  (h.2.trans (le_left (s.right_mem i) l)).trans_lt k.1
theorem Has.mono (h:s.Has i t) {j:s.cell} (k:s.Has j x) (l:t ≤ x) :
    s.right i ≤ s.right j:= le_of_not_gt fun r => not_le.mpr (k.lt h r) l
theorem Has.unique (h:s.Has i t) {j:s.cell} (k:s.Has j t) :
    i = j:= s.right_injective (h.ceil.symm.trans k.ceil)
def cellAt (s:Grain G) (t) (h:s.Inside t):s.cell :=
  have w:= ceil_mem h.2
  have r:= h.1.trans_le (le_ceil h.2)
  isub (isub (s.ceil t) (HFinset.mem_pred.mpr w)) ((s.mem_cellPred _).mpr (by simpa [weight,ival_isub] using r))
theorem legal_cellAt:Legal (@cellAt G):= by
  refine legal_fun fun _ _ h => plot_fun fun _ q _ k => plot_fun fun P r _ _ => ?_
  have a := (h.reindex q).reindex r
  unfold cellAt isub
  exact plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (legal_auto empty P) (plot_index a)) (plot_cellPred a))
    (plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
      (legal_auto empty P) (legal_auto (fixed ℝ) P)) (plot_pred (legal_auto (fixed ℝ) P) (legal_points.map a)))
      ((legal_ceil.map a).app (k.reindex r)))))))
theorem right_cellAt (h:s.Inside t):s.right (s.cellAt t h) = s.ceil t:= by
  have b := HFinset.mem_pred.mpr (ceil_mem h.2)
  have c : isub (s.ceil t) b ∈ s.cellPred := (s.mem_cellPred _).mpr (by
    change s.lo < ival (isub (s.ceil t) b)
    rw [ival_isub]
    exact h.1.trans_le (le_ceil h.2))
  exact (congrArg s.weight (ival_isub _ c)).trans (ival_isub _ b)
theorem has_of_right (e:s.right i = s.ceil t) (h:s.Inside t):s.Has i t :=
  ⟨lt_of_not_ge fun r =>
    not_le.mpr (s.left_lt_right i) (e.trans_le (ceil_le (s.left_mem i) r)),
   (le_ceil h.2).trans e.ge⟩
@[simp] theorem has_cellAt (h:s.Inside t):s.Has (s.cellAt t h) t :=
  has_of_right (right_cellAt h) h
theorem Has.cellAt (h:s.Has i t):s.cellAt t h.inside = i :=
  (has_cellAt _).unique h
theorem Inside.exists_has (h:s.Inside t): ∃ i,s.Has i t:= ⟨_,has_cellAt h⟩
theorem cases (s:Grain G) (t:(fixed ℝ)) :
    t ≤ s.lo ∨ s.hi < t ∨ ∃ i,s.Has i t :=
  or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun k =>
    Inside.exists_has ⟨not_le.mp h,not_lt.mp k⟩
end OAI.NumberTheory.RankCircuits.NSA.Grain
end
end

-- OAI.NumberTheory.RankCircuits.Flags.Steps
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA NSA.Transfer Growth Tally
variable {G:Scale} {κ:HX.Sig G}
namespace NSA.Grain
theorem lineInt_cells (s:Grain G) (f:(fixed ℝ) → G.R) (l:Legal f:= by assumption) :
    lineInt s.lo s.hi f s.lo_mod s.hi_mod = Scale.sum (fun i => lineInt (s.left i) (s.right i) f (s.left_mod i) (s.right_mod i)):= by
  classical
  let W (i : s.cell) := Piece.window (s.left i) (s.right i) (s.left_mod i) (s.right_mod i) f l
  have k : Legal W := by
    refine legal_fun fun P _ h => ?_
    have b := legal_auto s P
    exact (((((Piece.legal_window.map (plot_left b h)).app (plot_right b h)).app
      (plot_proof _)).app (plot_proof _)).app (l P)).app (plot_proof _)
  have := G.small_hFinite s.cell
  let μ := HMeasure.count (HFinset.univ s.cell)
  have m : HMeasure.SlimSupport μ := G.count_slim _
  simp only [lineInt_layer _ _ _ _ _ l]
  refine Eq.trans ?_ (Piece.integral_mix μ W k)
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  change Piece.window s.lo s.hi s.lo_mod s.hi_mod f l t = Scale.sum (fun i => W i t)
  simp only [W,Piece.window_val]
  split
  · next h =>
      obtain ⟨i,hi⟩ := Inside.exists_has h
      refine (Scale.sum_spike i (f t)).symm.trans ?_
      refine congrArg Scale.sum (funext ?_)
      intro j
      split
      · next e => cases e; exact (ite_eq_left hi).symm
      · next e => exact (ite_eq_right (fun g => e (hi.unique g))).symm
  · next h =>
      conv_lhs => rw [← mul_zero (G.res (hcard s.cell)),← Scale.sum_const]
      refine congrArg Scale.sum (funext ?_)
      exact fun _ => (ite_eq_right (fun g => h (Has.inside g))).symm
theorem lineInt_step (s:Grain G) (f:(fixed ℝ) → G.R) (g:s.cell → G.R)
    (e: ∀ i t,s.Has i t → f t = g i) (l:Legal f:= by assumption) :
    lineInt s.lo s.hi f s.lo_mod s.hi_mod = Scale.sum (fun i => s.mass i * g i):= by
  rw [lineInt_cells s f l]
  congr 1; funext i
  rw [mass,← lineInt_const (ma:= s.left_mod i) (mb:= s.right_mod i)
    (s.left_lt_right i).le]
  rw [lineInt_layer _ _ _ _ _ l,lineInt_layer _ _ _ _ _ (legalK _)]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp only [Piece.window_val]
  split
  · exact e i t ‹_›
  · rfl
theorem sum_mass (s:Grain G) :
    Scale.sum s.mass = G.res s.hi - G.res s.lo:= by
  simpa [lineInt_const s.lo_le_hi] using
    (s.lineInt_step (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl) (legalK _)).symm
end NSA.Grain
namespace HX.Obj.Flag
variable {C:HX G κ} {κ₁:HX.Sig G} {D:HX G κ₁} {V:C.Obj} {W:D.Obj}
variable {s:Grain G} {X X': V.Flag} {Y:W.Flag}
theorem On.cell (hx:X.On s) {i:s.cell} {t} (h:s.Has i t) :
    X.cut t = X.cut (s.right i):= by
  rw [← h.ceil]
  exact (hx.ceil h.inside.2).symm
theorem On.ext (hx:X.On s) (hx': X'.On s)
    (e: ∀ i,X.cut (s.right i) = X'.cut (s.right i)):X = X' := by
  apply Flag.ext
  intro t
  rcases s.cases t with h | h | ⟨i,h⟩
  · rw [hx.low h,hx'.low h]
  · rw [hx.high h,hx'.high h]
  · rw [hx.cell h,hx'.cell h,e]
theorem On.cross (hx:X.On s) (hy:Y.On s)
    (h:V.Sub → W.Sub → G.R) (l:Legal h:= by assumption) :
    X.cross Y h =
      G.res s.lo * h ⊤ ⊤ - G.res s.hi * h ⊥ ⊥ +
      Scale.sum (fun i => s.mass i * h (X.cut (s.right i)) (Y.cut (s.right i))):= by
  rw [hx.within.cross hy.within s.lo_le_hi h s.lo_mod s.hi_mod l]
  congr 1
  exact s.lineInt_step _ _ (fun _ _ e => by rw [hx.cell e,hy.cell e])
    (legal_fun fun _ _ p => (l.map (X.legal.map p)).app (Y.legal.map p))
theorem On.lift (hx:X.On s)
    (h:V.Sub → G.R) (l:Legal h:= by assumption) :
    X.lift h =
      G.res s.lo * h ⊤ - G.res s.hi * h ⊥ +
      Scale.sum (fun i => s.mass i * h (X.cut (s.right i))) :=
  hx.cross hx (fun x _ => h x) (legal_fun fun _ _ a => plot_fun fun _ r _ _ => (l.map a).reindex r)
def Nested (v:s.cell → V.Sub):Prop :=
  ∀ i j,s.right i < s.right j → v j ≤ v i
variable (s) (v:s.cell → V.Sub)
open Classical in
def stepCuts (t:(fixed ℝ)):V.Sub :=
  if h:s.Inside t then v (s.cellAt t h) else if t ≤ s.lo then ⊤ else ⊥
theorem legal_stepCuts : Legal (@stepCuts G κ C) := by
  classical
  unfold stepCuts
  refine legal_fun fun _ _ a => plot_fun fun _ r _ b =>
    plot_fun fun _ q _ c => plot_fun fun P u _ d => ?_
  have w := ((a.reindex r).reindex q).reindex u
  have k := (b.reindex q).reindex u
  have v' := c.reindex u
  have lo := Grain.legal_lo.map k
  have hi := Grain.legal_hi.map k
  have l := legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x < y) lo d)
  have h := legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x ≤ y) d hi)
  refine plot_dite ((legal_and.map l).app h) ?_ ?_
  · exact plot_fun fun _ e _ m => (v'.reindex e).app
      ((((Grain.legal_cellAt.map k).app d).reindex e).app m)
  · exact plot_fun fun _ e _ _ => (plot_ite
      (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x ≤ y) d lo))
      (Sub.legal_top.map w) (Sub.legal_bot.map w)).reindex e
theorem stepCuts_cell {t i} (h:s.Has i t):stepCuts s v t = v i:= by
  rw [stepCuts,dite_eq_left h.inside,h.cellAt]
theorem stepCuts_low {t} (h:t ≤ s.lo):stepCuts s v t = ⊤ := by
  rw [stepCuts,dif_neg (fun k => h.not_gt k.1),if_pos h]
theorem stepCuts_high {t} (h:s.hi < t):stepCuts s v t = ⊥ := by
  rw [stepCuts,dite_eq_right (fun k => h.not_ge k.2),ite_eq_right (not_le.mpr (s.lo_le_hi.trans_lt h))]
theorem stepCuts_grained (m:Nested v):Grained (stepCuts s v) s where
  full h:= stepCuts_low s v (h _ s.lo_mem)
  empty h:= stepCuts_high s v (h _ s.hi_mem)
  le:= by
    intro t u k
    rcases s.cases t with lo|hi|⟨i,h⟩
    · rw [stepCuts_low _ _ (k _ s.lo_mem lo)]; exact le_top
    · rw [stepCuts_high _ _ hi]; exact bot_le
    · have e:= k _ (s.right_mem i) h.2
      rcases s.cases u with lo|hi|⟨j,g⟩
      · rw [stepCuts_low _ _ lo]; exact le_top
      · exact False.elim (not_le.mpr hi (e.trans (s.right_le_hi i)))
      · rw [stepCuts_cell _ _ h,stepCuts_cell _ _ g]
        rcases (g.mono (s.has_right i) e).lt_or_eq with r|r
        · exact m j i r
        · rw [s.right_injective r]
def steps (m:Nested v) (l:Legal v:= by assumption) :=
  make s (stepCuts s v) (stepCuts_grained s v m) (((legal_stepCuts.app (legal_auto V)).app (legal_auto s)).app l)
theorem legal_steps : Legal (@steps G κ C) := by
  unfold steps
  refine legal_fun fun _ _ a => plot_fun fun _ r _ b => plot_fun fun _ q _ c =>
    plot_fun fun _ u _ h => plot_fun fun P e _ k => ?_
  have w := (((a.reindex r).reindex q).reindex u).reindex e
  have g := ((b.reindex q).reindex u).reindex e
  have d := (c.reindex u).reindex e
  exact ((((legal_make.map w).app g).app (((legal_stepCuts.map w).app g).app d)).app
    (plot_proof _)).app (plot_proof _)
theorem steps_on (m l):(steps s v m l).On s:= stepCuts_grained s v m
theorem steps_cell {t i m l} (h:s.Has i t):(steps s v m l).cut t = v i :=
  stepCuts_cell s v h
@[simp] theorem steps_cut_right {i m l}: (steps s v m l).cut (s.right i) = v i :=
  steps_cell s v (s.has_right i)
end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
end
end

-- OAI.NumberTheory.RankCircuits.Flags.Round
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA NSA.Transfer Growth
variable {G:Scale} {κ:HX.Sig G}
namespace NSA.Grain
structure Pick (s:Grain G) where
  sample:s.cell → (fixed ℝ)
  legal:Legal sample
  has (i):s.Has i (sample i)
namespace Pick
variable {s:Grain G}
instance : Law s.Pick ((internalSpace Dyn.{0}).hom (internalSpace Dyn.{0})) :=
  Law.pull sample
instance : AllLegal s.Pick:= ⟨fun p => p.legal⟩
theorem legal_mk:Legal (@Pick.mk G):= by
  exact legal_fun fun I s' hs => plot_fun fun _ _ f hf => plot_fun fun _ r _ _ => plot_fun fun _ u _ _ => (hf.reindex r).reindex u
theorem legal_sample:Legal (@sample G):= by
  exact legal_fun fun I s' hs => plot_fun fun _ _ f hf => hf
variable (p:s.Pick)
open Classical in
def snap (t:(fixed ℝ)):(fixed ℝ) :=
  if h:s.Inside t then p.sample (s.cellAt t h) else t
theorem legal_snap : Legal (@snap G) := by
  classical
  unfold snap
  refine legal_fun fun _ _ a => plot_fun fun _ q _ c => plot_fun fun P u _ d => ?_
  have k := (a.reindex q).reindex u
  have lo := Grain.legal_lo.map k
  have hi := Grain.legal_hi.map k
  have l := legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x < y) lo d)
  have h := legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x ≤ y) d hi)
  refine plot_dite ((legal_and.map l).app h) ?_ ?_
  · exact plot_fun fun _ e _ m => (((legal_sample.map k).app (c.reindex u)).reindex e).app
      ((((Grain.legal_cellAt.map k).app d).reindex e).app m)
  · exact plot_fun fun _ e _ _ => d.reindex e
theorem snap_cell {t i} (h:s.Has i t):p.snap t = p.sample i:= by
  rw [snap,dite_eq_left h.inside,h.cellAt]
def Minimizes (f:(fixed ℝ) → G.R):Prop :=
  ∀ i t,s.Has i t → f (p.sample i) ≤ f t
theorem Minimizes.snap {p:s.Pick} {f} (m:p.Minimizes f) (t) :
    f (p.snap t) ≤ f t:= by
  rw [Pick.snap]; split
  · exact m _ _ (has_cellAt _)
  · exact le_rfl
end Pick
def ends (s:Grain G):s.Pick :=
  ⟨s.right,legal_fun (fun P _ k => plot_right (legal_auto s P) k),s.has_right⟩
theorem legal_ends : Legal (@ends G) :=
  legal_fun fun _ _ h => plot_fun fun _ r _ k => plot_right (h.reindex r) k
instance {s : Grain G} : Inhabited s.Pick:= ⟨s.ends⟩
universe u
set_option maxHeartbeats 1700000 in
theorem choose_pick {I:Obj.{u}} [Testable I] (s:I → Grain G) (f:I → (fixed ℝ) → G.R)
    (u:I → Grain G) (sub: ∀ i,s i ⊆ u i)
    (hs: ∀ i t,(s i).Inside t → t ≤ (u i).hi → f i ((u i).ceil t) = f i t)
    (ls:Legal s:= by assumption) (lu:Legal u:= by assumption) (lf:Legal f:= by assumption) :
    ∃ p: ∀ i,(s i).Pick,Legal p ∧ ∀ i,(p i).Minimizes (f i):= by
  classical
  let P (i:I) (j:(s i).cell) (t:(fixed ℝ)) :=
    (s i).Has j t ∧ ∀ a,(s i).Has j a → f i t ≤ f i a
  have ex: ∃ t: ∀ i,(s i).cell → (fixed ℝ),Legal t ∧ ∀ i j,P i j (t i j):= by
    letI : ∀ i, Testable (s i).cell := fun i => Scale.Small.testable G _
    refine select2 (J:=fun i => (s i).cell) (legal_fun fun _ _ h => plot_cell (ls.map h)) P ?_
    intro K _ i li j lj
    let g (k:K) (a) :=
      if (s (i k)).Has (j k) a then a else (s (i k)).right (j k)
    have a : Legal (fun k => s (i k)) := legal_fun fun _ _ h => ls.map (li.map h)
    have c : Legal (fun k => u (i k)) := legal_fun fun _ _ h => lu.map (li.map h)
    have lg : Legal g := by
      refine legal_fun fun _ _ w => plot_fun fun _ r _ e => ?_
      have b := a.map (w.reindex r)
      have d := lj.map (w.reindex r)
      have y := plot_right b d
      exact plot_ite ((legal_and.map (legal_truth.map
        (Lift.plot_map₂ (fun x y : ℝ => x < y) (plot_left b d) e))).app
        (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x ≤ y) e y))) e y
    letI : ∀ k, Testable (u (i k)).index := fun k => Scale.Small.testable G _
    obtain ⟨b,lb,r⟩ := Legal.choose_min (J:=fun k => (u (i k)).index)
      (f:= fun k a => f (i k) (g k ((u (i k)).weight a)))
      (legal_fun fun _ _ w => plot_fun fun _ y _ d =>
        (lf.map (li.map (w.reindex y))).app ((lg.map (w.reindex y)).app
          (plot_weight (c.map (w.reindex y)) d)))
      (legal_fun fun _ _ w => plot_index (c.map w))
    refine ⟨fun k => g k ((u (i k)).weight (b k)),legal_fun
      (fun _ _ w => (lg.map w).app (plot_weight (c.map w) (lb.map w))),fun k => ⟨?_,fun a h => ?_⟩⟩
    · dsimp only [g]; split
      · assumption
      · exact has_right ..
    · have m:= sub _ ((s (i k)).right_mem (j k))
      have ah:= h.2.trans (le_hi m)
      obtain ⟨w,e⟩ := exists_weight_eq (ceil_mem ah)
      have gw:g k ((u (i k)).weight w) = (u (i k)).ceil a:= by
        rw [e]
        exact ite_eq_left ⟨h.1.trans_le (le_ceil ah),ceil_le m h.2⟩
      exact (r k w).trans_eq (by rw [gw,hs _ _ h.inside ah])
  obtain ⟨t,lt,r⟩ := ex
  exact ⟨fun i => ⟨t i,lt.app (legal_auto i),fun j => (r i j).1⟩,lt,fun i j => (r i j).2⟩
theorem exists_pick (s:Grain G) (f:(fixed ℝ) → G.R)
    (u:Grain G) (sub:s ⊆ u)
    (hs: ∀ t,s.Inside t → t ≤ u.hi → f (u.ceil t) = f t)
    (lf:Legal f:= by assumption) :
    ∃ p:s.Pick,p.Minimizes f :=
  letI : Testable s.index := Scale.Small.testable G _
  let ⟨p,_,m⟩ := choose_pick (fun _:s.index => s) (fun _ => f)
    (fun _ => u) (fun _ => sub) (fun _ => hs) (legalK _) (legalK _) (legal_fun fun P _ _ => lf P)
  ⟨p Classical.ofNonempty,m _⟩
theorem exists_pick_cut {C:HX G κ} {V:C.Obj} (s:Grain G) (X:V.Flag) (f:V.Sub → G.R)
    (lf:Legal f:= by assumption) :
    ∃ p:s.Pick,p.Minimizes (fun t => f (X.cut t)) :=
  let ⟨r,h⟩ := X.grain
  exists_pick s _ (s ∪ r) subset_union_left
    (fun _ _ ht => congrArg f ((h.mono subset_union_right).ceil ht))
    (legal_fun fun _ _ k => lf.map (X.legal.map k))
def Fine (s:Grain G) (d:(fixed ℝ)):Prop :=
  0 ≤ d ∧ ∀ i,s.width i ≤ d
theorem Pick.snap_bounds {s:Grain G} (p:s.Pick) {d} (h:s.Fine d) (t) :
    t-d ≤ p.snap t ∧ p.snap t ≤ t+d:= by
  rw [snap]; split
  · next e =>
      have k:= h.2 (s.cellAt t e)
      unfold width at k
      have a:= has_cellAt e
      have b:= p.has (s.cellAt t e)
      constructor <;> linarith [a.1,a.2,b.1,b.2]
  · constructor <;> linarith [h.1]
end NSA.Grain
end OAI.NumberTheory.RankCircuits
end
end

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA NSA.Transfer Growth
variable {G:Scale} {κ:HX.Sig G}
namespace HX.Obj.Flag
variable {C:HX G κ} {κ₁:HX.Sig G} {D:HX G κ₁} {V:C.Obj} {W:D.Obj}
variable {s:Grain G} (X:V.Flag) (p:s.Pick)
def round :=
  steps s (fun i => X.cut (p.sample i))
    (fun i j h => X.antitone ((p.has i).lt (p.has j) h).le)
    (legal_fun fun _ _ k => X.legal.map (p.legal.map k))
theorem legal_round : Legal (@round G κ C) := by
  unfold round
  refine legal_fun fun _ _ a => plot_fun fun _ r _ b => plot_fun fun _ u _ c => plot_fun fun P e _ h => ?_
  have v := ((a.reindex r).reindex u).reindex e
  have g := (b.reindex u).reindex e
  have d := (legal_cut.map v).app (c.reindex e)
  have t := (Grain.Pick.legal_sample.map g).app h
  exact ((((legal_steps.map v).app g).app (plot_fun fun _ j _ i =>
    (d.reindex j).app ((t.reindex j).app i))).app (plot_proof _)).app (plot_proof _)
theorem round_on:(X.round p).On s:= steps_on ..
theorem round_cell {i t} (h:s.Has i t) :
    (X.round p).cut t = X.cut (p.sample i):= steps_cell _ _ h
@[simp] theorem round_cut_right (i) :
    (X.round p).cut (s.right i) = X.cut (p.sample i) :=
  X.round_cell p (s.has_right i)
variable {X} {Y:W.Flag}
theorem On.round (hx:X.On s):X.round p = X :=
  (round_on ..).ext hx fun i =>
    (round_cut_right ..).trans (hx.cell (p.has i))
theorem Within.cut_round (hx:X.Within s.lo s.hi) (t) :
    (X.round p).cut t = X.cut (p.snap t):= by
  rw [Grain.Pick.snap]
  split
  · exact X.round_cell p (Grain.has_cellAt _)
  · next h =>
      rcases le_or_gt t s.lo with lo | lo
      · rw [(X.round_on p).low lo,hx.low lo]
      · have hi:s.hi < t:= not_le.mp (mt (And.intro lo) h)
        rw [(X.round_on p).high hi,hx.high hi]
theorem Within.round_cross_le (hx:X.Within s.lo s.hi) (hy:Y.Within s.lo s.hi)
    (h:V.Sub → W.Sub → G.R) (m:p.Minimizes (fun t => h (X.cut t) (Y.cut t)))
    (l:Legal h:= by assumption) :
    (X.round p).cross (Y.round p) h ≤ X.cross Y h:= by
  simp only [cross_layer _ _ _ l]; apply Piece.integral_le; intro t; simp only [crossDensity_val]
  rw [hx.cut_round,hy.cut_round]
  exact sub_le_sub (m.snap t) le_rfl
theorem Within.round_lift_le (hx:X.Within s.lo s.hi)
    (h:V.Sub → G.R) (m:p.Minimizes (fun t => h (X.cut t)))
    (l:Legal h:= by assumption) :
    (X.round p).lift h ≤ X.lift h :=
  hx.round_cross_le p hx (fun x _ => h x) m
    (legal_fun fun _ _ k => plot_fun fun _ r _ _ => (l.map k).reindex r)
theorem Within.round_bounds (hx:X.Within s.lo s.hi)
    {d} (h:s.Fine d) (md:G.Mod d:= by first | assumption | solve_by_elim [Scale.mod_zero,Scale.mod_one,Scale.Mod.neg,Scale.Mod.add,Scale.Mod.max,Scale.Mod.min]) :
    X.shift (-d) md.neg ≤ X.round p ∧ X.round p ≤ X.shift d md:= by
  constructor <;> intro t <;> rw [cut_shift,hx.cut_round] <;>
    exact X.antitone (by linarith [(p.snap_bounds h t).1,(p.snap_bounds h t).2])
theorem round_mono {X': V.Flag} (h:X ≤ X'):X.round p ≤ X'.round p:= by
  intro t
  rcases s.cases t with k | k | ⟨i,k⟩
  · rw [(X'.round_on p).low k]; exact le_top
  · rw [(X.round_on p).high k]; exact bot_le
  · rw [X.round_cell p k,X'.round_cell p k]; exact h _
theorem Within.round {a b} (hx:X.Within a b) (ha:a ∈ s) (hb:b ∈ s) :
    (X.round p).Within a b:= by
  have ma:= s.mod ha
  have mb:= s.mod hb
  obtain ⟨l,r⟩ := (within_iff X a b ma mb).mp hx
  exact (within_iff _ _ _ ma mb).mpr
    ⟨by simpa [(on_const (V:=V) (ma:=ma) ha).round] using round_mono p l,
     by simpa [(on_const (V:=V) (ma:=mb) hb).round] using round_mono p r⟩
theorem round_inf (X X': V.Flag) :
    (X ⊓ X').round p = X.round p ⊓ X'.round p :=
  (round_on ..).ext ((X.round_on p).inf (X'.round_on p)) fun i => by simp
theorem round_sup (X X': V.Flag) :
    (X ⊔ X').round p = X.round p ⊔ X'.round p :=
  (round_on ..).ext ((X.round_on p).sup (X'.round_on p)) fun i => by simp
end HX.Obj.Flag
namespace HX.CutMap
open HX.Obj.Flag
variable {C:HX G κ} {κ₁:HX.Sig G} {D:HX G κ₁} {V:C.Obj} {W:D.Obj}
variable {s:Grain G}
theorem map_round (f:CutMap V W) (X:V.Flag) (p:s.Pick) :
    f.map (X.round p) = (f.map X).round p :=
  ((X.round_on p).map f).ext (round_on ..) fun i => by simp
end HX.CutMap
end OAI.NumberTheory.RankCircuits
end
end

-- OAI.NumberTheory.RankCircuits.Flags.Mesh
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Grain
open Transfer Transfer.Prog Filter ShelfModel Lift
variable {G:Scale}
structure HasMesh (s:Grain G) (a b d e:(fixed ℝ)):Prop where
  lo:s.lo= a
  hi:s.hi= b
  lower (i):d≤ s.width i
  fine:s.Fine e
theorem HasMesh.upper {s:Grain G} {a b d e} (h:s.HasMesh a b d e) (i) :
    s.width i≤ e:= h.fine.2 i

def linePoints (a r : Hy ℝ) (n : Hy ℕ) : HFinset (fixed ℝ) :=
  Prog.read ((_ : ((_ : ((_ : PUnit.{1}) × (ℝ))) × (ℝ))) × (Nat)) (fun ρ => Finset ℝ) (fun ρ => (Finset.range (ρ.2+1)).image (fun k : ℕ => ρ.1.1.2 + k * ρ.1.2)) (push _ _ (fixed Nat) (push _ _ (fixed Real) (push _ _ (fixed Real) empty a) r) n) (HFinset (fixed ℝ)) (by
    obtain ⟨j, aa, ha⟩ := exists_rep_hy a
    obtain ⟨r1, ar, hr⟩ := (rep_std j Real).exists_rep r
    obtain ⟨r2, an, hn⟩ := (rep_std r1.stage Nat).exists_rep n
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((ha.reidx r1).reidx r2)) (hr.reidx r2)) hn) (rep_hFinset (rep_std r2.stage ℝ)))

set_option maxHeartbeats 1500000 in
theorem rep_linePoints {j : Stage}
    {a : Hy Real} {aa : (i : Sample) → ℝ} (ha : Rep j a aa)
    {r : Hy Real} {ar : (i : Sample) → ℝ} (hr : Rep j r ar)
    {n : Hy Nat} {an : (i : Sample) → Nat} (hn : Rep j n an) :
    Rep j (linePoints a r n) (fun i => (Finset.range ((an i)+1)).image (fun k : ℕ => (aa i) + k * (ar i))) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) ha) hr) hn)

theorem linePoints_mem {a r x n} :
    x ∈ linePoints a r n ↔ ∃ i:Hy ℕ,i ≤ n ∧ a + (i:Hy ℝ)*r = x := by
  obtain ⟨j,A,R,ha,hr⟩ := pair_rep_hy a r
  obtain ⟨q,N,hn⟩ := (rep_std j ℕ).exists_rep n
  obtain ⟨z,X,hx⟩ := (rep_std q.stage ℝ).exists_rep x
  have a' := (ha.reidx q).reidx z
  have r' := (hr.reidx q).reidx z
  have n' := hn.reidx z
  refine Transfer.finish (j:=z.stage) _ (fun i =>
    X i ∈ (Finset.range (N (z i)+1)).image (fun k : ℕ => A (q (z i)) + k * R (q (z i))) ↔
    ∃ k : ℕ, k ≤ N (z i) ∧ A (q (z i)) + k * R (q (z i)) = X i) ?_ ?_
  · refine tr_iff _ _ _ _ (HFinset.rep_mem (rep_std _ ℝ) (rep_linePoints a' r' n') hx)
      (tr_ex (fixed ℕ) _ _ _ (rep_std _ ℕ) ?_)
    intro k u K h
    exact tr_and _ _ _ _ (ple h (n'.reidx u))
      ((pa (a'.reidx u) (pm (phnat (α:=ℝ) h) (r'.reidx u))).eq_iff (hx.reidx u))
  · intro i
    simp [Nat.lt_succ_iff]
theorem linePoints_card (a r:Hy ℝ) (n:Hy ℕ) :
    (HFinset.card (linePoints a r n):Hy ℝ) ≤ (n:Hy ℝ)+1 := by
  obtain ⟨j,A,R,ha,hr⟩ := pair_rep_hy a r
  obtain ⟨q,N,hn⟩ := (rep_std j ℕ).exists_rep n
  have m := rep_linePoints (ha.reidx q) (hr.reidx q) hn
  apply (ple (phnat (α:=ℝ) (HFinset.rep_card (rep_std _ ℝ) m))
    (pa (phnat (α:=ℝ) hn) (po _))).mpr
  refine Eventually.of_forall fun i => ?_
  exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range _))
def line (G:Scale) (a r:(fixed ℝ)) (n:(fixed ℕ))
    (ma:G.Mod a:=by assumption) (mr:G.Mod r:=by assumption)
    (mn:G.Mod n:=by assumption):Grain G where
  points:= linePoints a r n
  nonempty:= ⟨_,linePoints_mem.mpr ⟨n,le_rfl,rfl⟩⟩
  light := ⟨(mn.add G.mod_one).of_between (trop_hnatCast _) (linePoints_card a r n)⟩
  mod := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := linePoints_mem.mp hx
    exact ma.add ((mn.of_between (trop_hnatCast i) (hnatCast_le.mpr h)).mul mr)
theorem legal_line : Legal (@line G) := by
  refine legal_fun fun _ aa a => plot_fun fun _ q rr r => plot_fun fun P u nn n =>
    plot_fun fun _ x _ _ => plot_fun fun _ y _ _ => plot_fun fun _ z _ _ => ?_
  have h : Plot (fun j : P => linePoints (aa (q (u j))) (rr (u j)) (nn j)) := by
    unfold linePoints
    exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P)
      ((a.reindex q).reindex u)) (r.reindex u)) n)
  exact ((h.reindex x).reindex y).reindex z
variable {s:Grain G} {a r:(fixed ℝ)} {n:(fixed ℕ)}
theorem line_mem {ma mr mn x} :
    x ∈ line G a r n ma mr mn ↔ ∃ i:(fixed ℕ),i≤ n ∧ a + (i:(fixed ℝ))*r= x :=
  linePoints_mem
theorem line_card {ma mr mn} :
    ((line G a r n ma mr mn).card:(fixed ℝ))≤ (n:(fixed ℝ))+1:=by
  rw [card,index,HFinset.hcard_sub]; exact linePoints_card ..
theorem line_mesh {ma mr mn} (hr:0≤ r) :
    (line G a r n ma mr mn).HasMesh a (a + (n:(fixed ℝ)) * r) r r:=by
  set s:= line G a r n ma mr mn
  have hw (c:s.cell):s.width c= r:=by
    obtain ⟨i,_,ei⟩ := line_mem.mp (s.left_mem c)
    obtain ⟨j,hj,ej⟩ := line_mem.mp (s.right_mem c)
    have t:0 < ((j:(fixed ℝ))-i)*r:=by
      rw [sub_mul,sub_pos]
      simpa using (ei.trans_lt (s.left_lt_right c)).trans_eq ej.symm
    have h:(i:(fixed ℝ)) < j ∧ 0 < r:=by
      have p:= lt_of_le_of_ne hr (by rintro e; rw [← e,mul_zero] at t; exact t.false)
      exact ⟨sub_pos.mp (pos_of_mul_pos_left t p.le),p⟩
    have u:i+1≤ j:=by
      exact hnat_lt.mp ((hnatCast_lt (α:=ℝ)).mp h.1)
    have v:((i+1:(fixed ℕ)):(fixed ℝ))≤ j:=(hnatCast_le (α:=ℝ)).mpr u
    have w:a + ((i+1:(fixed ℕ)):(fixed ℝ)) * r ∈ s :=
      line_mem.mpr ⟨_,u.trans hj,rfl⟩
    rw [hnatCast_add,hnatCast_one] at v w
    have g:= right_le (i:=c) w (by nlinarith [h.2])
    unfold width
    nlinarith [mul_le_mul_of_nonneg_right v hr]
  refine ⟨?_,?_,fun c=>(hw c).ge,hr,fun c=>(hw c).le⟩
  · refine le_antisymm (lo_le (line_mem.mpr ⟨0,by exact (hnatCast_le (α:=ℝ)).mp (by simpa using Cash.NSARules.nat_nonneg n),by simp⟩)) ?_
    obtain ⟨i,_,ei⟩ := line_mem.mp s.lo_mem
    rw [← ei]; exact le_add_of_nonneg_right (mul_nonneg (Cash.NSARules.nat_nonneg _) hr)
  · refine le_antisymm ?_ (le_hi (line_mem.mpr ⟨n,le_rfl,rfl⟩))
    obtain ⟨i,u,ei⟩ := line_mem.mp s.hi_mem
    have v:(i:(fixed ℝ))≤ n:=(hnatCast_le (α:=ℝ)).mpr u
    rw [← ei]; exact add_le_add_right (mul_le_mul_of_nonneg_right v hr) _
def uniform (G:Scale) (a b:(fixed ℝ)) (n:(fixed ℕ))
    (ma:G.Mod a:=by assumption) (mb:G.Mod b:=by assumption)
    (mn:G.Mod n:=by assumption) :=
  line G a ((b-a)/n) n ma (by
    have u:G.Mod (n:(fixed ℝ))⁻¹:=by
      refine Scale.mod_iff.mpr ⟨0,?_⟩
      rw [pow_zero,abs_inv]
      by_cases h:n= 0
      · simp [h]
      have k:(1:(fixed ℝ))≤ n:=by
        have p:0 < n:= lt_of_le_of_ne ((hnatCast_le (α:=ℝ)).mp (by simpa using Cash.NSARules.nat_nonneg n)) (Ne.symm h)
        simpa using (hnatCast_le (α:=ℝ)).mpr (hnat_lt.mp p)
      exact inv_le_one_of_one_le₀ (k.trans (le_abs_self _))
    rw [div_eq_mul_inv]; exact (mb.sub ma).mul u) mn
theorem legal_uniform : Legal (@uniform G) := by
  unfold uniform
  refine legal_fun fun _ a ha =>
    plot_fun fun _ r1 b hb =>
    plot_fun fun _ r2 n hn =>
    plot_fun fun _ r3 m hm =>
    plot_fun fun _ r4 v hv =>
    plot_fun fun P r5 u hu => ?_
  have a' := (((((ha.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)
  have b' := ((((hb.reindex r2).reindex r3).reindex r4).reindex r5)
  have n' := (((hn.reindex r3).reindex r4).reindex r5)
  have d := plot_map₂ (fun x y : ℝ => x / y) (plot_map₂ (fun x y : ℝ => x-y) b' a')
    (plot_map (fun n : ℕ => (n:ℝ)) n')
  exact (((((legal_line.map a').app d).app n').app ((hm.reindex r4).reindex r5)).app (plot_proof _)).app hu
theorem uniform_mesh {b ma mb mn} (ab:a≤ b) (hn:0 < n) :
    (uniform G a b n ma mb mn).HasMesh a b ((b-a)/n) ((b-a)/n):=by
  unfold uniform
  have:0 < (n:(fixed ℝ)):=by simpa using (hnatCast_lt (α:=ℝ)).mpr hn
  conv=>arg 3; rw [show b= a + n * ((b-a)/n) by field_simp; ring]
  exact line_mesh (div_nonneg (sub_nonneg.mpr ab) this.le)
def meshCount (a b d:(fixed ℝ)):= max (hnceil ((b-a)/d)) 1
theorem meshCount_spec {b d:(fixed ℝ)} (ab:a≤ b) (p:0 < d) :
    0 < meshCount a b d ∧
    (meshCount a b d:(fixed ℝ))≤ (b-a)/d + 1 ∧
    min (b-a) (d/2)≤ (b-a) / meshCount a b d ∧
    (b-a) / meshCount a b d≤ d:=by
  let x:= (b-a)/d
  have e:0≤ x:= div_nonneg (sub_nonneg.mpr ab) p.le
  obtain ⟨l,u⟩ := Cash.NSARules.hyper_ceil x
  have w:1≤ meshCount a b d:= le_max_right ..
  have w': (1:(fixed ℝ))≤ meshCount a b d:=by simpa using (hnatCast_le (α:=ℝ)).mpr w
  refine ⟨(hnatCast_lt (α:=ℝ)).mp (by simpa using zero_lt_one.trans_le w'),?_⟩
  have t:(meshCount a b d:(fixed ℝ))= max (hceil x:(fixed ℝ)) 1:=by
    unfold meshCount
    have he : ((max (hnceil x) 1 : Hy ℕ) : Hy ℝ) = max (hnceil x : Hy ℝ) (hnatCast (α:=ℝ) (1:Hy ℕ)) := by
      rcases le_total (hnceil x) 1 with h|h
      · rw [max_eq_right h,max_eq_right ((hnatCast_le (α:=ℝ)).mpr h)]
      · rw [max_eq_left h,max_eq_left ((hnatCast_le (α:=ℝ)).mpr h)]
    rw [he,hnatCast_one,Cash.NSARules.hyper_nceil,max_assoc,max_eq_right zero_le_one]
  rw [t]
  rcases le_total (hceil x:(fixed ℝ)) 1 with h|h
  · rw [max_eq_right h,div_one]
    exact ⟨by change 1≤ x+1; linarith,min_le_left ..,(div_le_one p).mp (l.trans h)⟩
  rw [max_eq_left h]
  have v:= zero_lt_one.trans_le h
  refine ⟨u.le,?_,?_⟩
  · rcases h.eq_or_lt with q|q
    · rw [← q,div_one]; exact min_le_left ..
    have j:(2:(fixed ℝ))≤ hceil x:=by
      have k:(1:(fixed ℤ)) < hceil x:= (hintCast_lt (α:=ℝ)).mp (by simpa using q)
      have w := (hintCast_le (α:=ℝ)).mpr (hint_lt.mp k)
      rw [hintCast_add,hintCast_one] at w
      linarith
    apply le_trans (min_le_right ..)
    rw [le_div_iff₀ v]
    have c:= (le_div_iff₀ p).mp (show (hceil x:(fixed ℝ))/2≤ x by linarith)
    linarith
  · rw [div_le_iff₀ v,mul_comm]; exact (div_le_iff₀ p).mp l
def mesh (G:Scale) (a b d:(fixed ℝ)) (ab:a≤ b) (p:0 < d)
    (ma:G.Mod a:=by assumption) (mb:G.Mod b:=by assumption)
    (md:G.Mod d⁻¹:=by assumption) :=
  uniform G a b (meshCount a b d) ma mb (by
    have h:= (meshCount_spec ab p).2.1
    have u:= ((mb.sub ma).mul md).add G.mod_one
    rw [← div_eq_mul_inv] at u
    apply Growth.Grow.trans _ u
    exact Growth.Grow.of_abs_le (by rw [abs_of_nonneg (Cash.NSARules.nat_nonneg _)]; exact h.trans (le_abs_self _)))
theorem legal_mesh : Legal (@mesh G) := by
  unfold mesh
  refine legal_fun fun _ a ha =>
    plot_fun fun _ r1 b hb =>
    plot_fun fun _ r2 d hd =>
    plot_fun fun _ r3 e he =>
    plot_fun fun _ r4 w hw =>
    plot_fun fun _ r5 m hm =>
    plot_fun fun _ r6 v hv =>
    plot_fun fun P r7 u hu => ?_
  have a' := (((((((ha.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)
  have b' := ((((((hb.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)
  have d' := (((((hd.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)
  refine (((((legal_uniform.map a').app b').app ?_).app ((hm.reindex r6).reindex r7)).app (hv.reindex r7)).app (plot_proof _)
  unfold meshCount hnceil
  exact plot_map₂ (max : ℕ → ℕ → ℕ) (plot_read _ _ _ (plot_push _ _ (legal_auto empty P)
    (plot_map₂ (fun x y : ℝ => x / y) (plot_map₂ (fun x y : ℝ => x-y) b' a') d'))) (legal_auto (1:Hy ℕ) P)
theorem mesh_spec {b d ab p ma mb md} :
    (mesh G a b d ab p ma mb md).HasMesh a b (min (b-a) (d/2)) d:=by
  set s:= mesh G a b d ab p ma mb md
  obtain ⟨pos,_,l,r⟩ := meshCount_spec ab p
  have h:s.HasMesh a b ((b-a)/meshCount a b d) ((b-a)/meshCount a b d):=by
    unfold s mesh; exact uniform_mesh ab pos
  exact ⟨h.lo,h.hi,fun i=>l.trans (h.lower i),p.le,fun i=>(h.upper i).trans r⟩
theorem mesh_card {b d ab p ma mb md} :
    ((mesh G a b d ab p ma mb md).card:(fixed ℝ))≤ (b-a)/d + 2 :=
  by
    unfold mesh uniform
    refine line_card.trans ?_
    linarith [(meshCount_spec ab p).2.1]
theorem exists_fine (G:Scale) (a b d:(fixed ℝ)) (ab:a≤ b) (p:0 < d)
    (ma:G.Mod a:=by assumption) (mb:G.Mod b:=by assumption)
    (md:G.Mod d⁻¹:=by assumption) :
    ∃ s:Grain G,s.lo= a ∧ s.hi= b ∧ s.Fine d :=
  ⟨mesh G a b d ab p ma mb md,mesh_spec.lo,mesh_spec.hi,mesh_spec.fine⟩
end OAI.NumberTheory.RankCircuits.NSA.Grain
end
end

-- OAI.NumberTheory.RankCircuits.Flags.Extract
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G}
namespace NSA.Grain
def MassFloor (s:Grain G) (d:G.R):= ∀ i,d≤ s.mass i
theorem HasMesh.massFloor {s:Grain G} {a b d e} (h:s.HasMesh a b d e)
    (m:G.Mod d:=by assumption):s.MassFloor (G.res d) :=
  fun i=>by rw [mass_eq]; exact Piece.resMonoSand m ((s.right_mod i).sub (s.left_mod i)) (h.lower i)
end NSA.Grain
namespace HX.Obj.Flag
variable {C:HX G κ} {κ₁:HX.Sig G} {D:HX G κ₁} {V:C.Obj} {W:D.Obj} {T:C.Obj}
variable {s:Grain G} {d:G.R} {X:V.Flag} {Y:W.Flag} {Z:T.Flag}
theorem On.mass_le_cross (hx:X.On s) (hy:Y.On s) (floor:s.MassFloor d)
    (h:V.Sub→ W.Sub→ G.R) (top:h ⊤ ⊤= 0) (bot:h ⊥ ⊥= 0)
    (p: ∀ t,0≤ h (X.cut t) (Y.cut t))
    (t:(fixed ℝ)) (l:Legal h:=by assumption) :
    d * h (X.cut t) (Y.cut t)≤ X.cross Y h:=by
  rw [hx.cross hy h l,top,bot,mul_zero,mul_zero,sub_zero,zero_add]
  have pos (i):= mul_nonneg (s.mass_nonneg i) (p (s.right i))
  have law : Legal (fun i => s.mass i * h (X.cut (s.right i)) (Y.cut (s.right i))) := by
    refine legal_fun fun P _ k => ?_
    have b := legal_auto s P
    have w := Grain.plot_right b k
    exact (Scale.legal_mul.map ((Grain.legal_mass.map b).app k)).app ((l.map (X.legal.map w)).app (Y.legal.map w))
  rcases s.cases t with lo | hi | ⟨i,k⟩
  · rw [hx.low lo,hy.low lo,top,mul_zero]; exact Scale.sum_nonneg law pos
  · rw [hx.high hi,hy.high hi,bot,mul_zero]; exact Scale.sum_nonneg law pos
  · rw [hx.cell k,hy.cell k]
    exact (mul_le_mul_of_nonneg_right (floor i) (p _)).trans
      (Scale.single_le_sum law pos i)
theorem On.mass_le_over {Y:V.Flag} (hx:X.On s) (hy:Y.On s) (floor:s.MassFloor d)
    (t:(fixed ℝ)):d * (X.cut t).leak (Y.cut t)≤ X.over Y :=
  hx.mass_le_cross hy floor Sub.leak (by simp) (by simp) (fun _=>Sub.leak_nonneg ..) t (Sub.legal_leak.app (legal_auto V))
theorem On.mass_le_leak (hx:X.On s) (hz:Z.On s) (floor:s.MassFloor d)
    (f:HX.Hom V T) (t:(fixed ℝ)) :
    d * (f.image (X.cut t)).leak (Z.cut t)≤ X.leak f Z :=
  hx.mass_le_cross hz floor (fun x z=>(f.image x).leak z)
    (by simp) (by simp) (fun _=>Sub.leak_nonneg ..) t
    (legal_fun fun P _ k => (Sub.legal_leak.map (legal_auto T P)).app
      ((((Hom.legal_image.map (legal_auto V P)).app (legal_auto T P)).app (legal_auto f P)).app k))
theorem On.mass_le_lift (hx:X.On s) (floor:s.MassFloor d)
    (h:V.Sub→ G.R) (k:G.R) (p: ∀ t,s.Inside t→ k≤ h (X.cut t))
    {t:(fixed ℝ)} (ht:s.Inside t) (l:Legal h:=by assumption) :
    d * (h (X.cut t)-k) ≤
      X.lift h - (G.res s.lo * h ⊤ - G.res s.hi * h ⊥) -
      (G.res s.hi - G.res s.lo) * k:=by
  obtain ⟨i,hi⟩ := ht.exists_has
  rw [hx.within.lift s.lo_le_hi h s.lo_mod s.hi_mod l,add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_right (floor i) (sub_nonneg.mpr (p _ ht))).trans ?_
  rw [Grain.mass,← lineInt_const (ma:= s.left_mod i) (mb:= s.right_mod i)
      (s.left_lt_right i).le,
      ← lineInt_const (ma:= s.lo_mod) (mb:= s.hi_mod) s.lo_le_hi]
  have a : Legal (fun t => h (X.cut t)) := legal_fun fun _ _ b => l.map (X.legal.map b)
  rw [lineInt_layer _ _ _ _ _ (legalK _),lineInt_layer _ _ _ _ _ a,
    lineInt_layer _ _ _ _ _ (legalK _),← Piece.integral_sub]
  apply Piece.integral_le
  intro u
  simp only [Piece.window_val,Piece.sub_val]
  split
  · next e =>
      have eu:s.Has i u:= e
      rw [ite_eq_left (by exact eu.inside),ite_eq_left (by exact eu.inside),hx.cell hi,hx.cell eu]
  · split
    · exact sub_nonneg.mpr (p _ ‹_›)
    · simp
theorem cut_le_over (X Y:V.Flag) (a b)
    (ma:G.Mod a:=by assumption) (mb:G.Mod b:=by assumption) :
    max (G.res b-G.res a) 0 * (X.cut b).leak (Y.cut a)≤ X.over Y:=by
  rw [← Piece.integral_pulse _ _ ma mb]
  rw [over_layer]; apply Piece.integral_le; intro t; simp only [Piece.pulse_val,overDensity_val]
  split
  · next h =>
      exact (Sub.leak_mono_left (X.antitone h.2) _).trans
        (Sub.leak_anti_right _ (Y.antitone h.1.le))
  · exact Sub.leak_nonneg ..
theorem cut_le_leak (X:V.Flag) (f:HX.Hom V T) (Z:T.Flag) (a b)
    (ma:G.Mod a:=by assumption) (mb:G.Mod b:=by assumption) :
    max (G.res b-G.res a) 0 * (f.image (X.cut b)).leak (Z.cut a)≤ X.leak f Z:=by
  rw [← Piece.integral_pulse _ _ ma mb]
  rw [leak_layer]; apply Piece.integral_le; intro t; simp only [Piece.pulse_val,leakDensity_val]
  split
  · next h =>
      exact (Sub.leak_mono_left (f.image_mono (X.antitone h.2)) _).trans
        (Sub.leak_anti_right _ (Z.antitone h.1.le))
  · exact Sub.leak_nonneg ..
end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
end
end
