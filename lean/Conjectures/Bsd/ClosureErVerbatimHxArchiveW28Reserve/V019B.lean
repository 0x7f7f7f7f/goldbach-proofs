import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V019A

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/

-- OAI.NumberTheory.RankCircuits.Flags.Tariff
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Dynamo Tally
variable {g:Scale} {A:Arena g} {V:A.Obj}
section
variable (w:Weights) (X:Pin→ V.Pt) (Y Z:V.Pt)
def fid:= w.E (fun i=>Y.d (X i)^2) / 2
theorem legal_fid : Legal (@fid _ A) := by
  unfold fid
  simp only [div_eq_mul_inv]
  refine legal_fun fun _ _ hv => plot_fun fun _ r _ hw => plot_fun fun _ s _ hX => plot_fun fun I t _ hY => ?_
  refine (Scale.legal_mul.map ((Weights.legal_E.map ((hw.reindex s).reindex t)).app
    (plot_fun fun _ u _ hi => ?_))).app (legal_auto _ I)
  exact (Scale.legal_pow 2).map (((Pt.legal_d.map ((((hv.reindex r).reindex s).reindex t).reindex u)).app
    (hY.reindex u)).app (((hX.reindex t).reindex u).app hi))
theorem fid_nonneg:0≤ fid w X Y:=by
  unfold fid Weights.E; obtain ⟨a,b,c,_⟩ := w.res_spec g; positivity
theorem fid_seg {t:g.R} (p:0≤ t) (q:t≤ 1) :
    fid w X (Y.seg Z t) ≤
      (1-t)*fid w X Y + t*fid w X Z - t*(1-t)*Y.d Z ^ 2/2:=by
  have u: ∀ i,(Y.seg Z t).d (X i)^2≤ (1-t)*Y.d (X i)^2 + t*Z.d (X i)^2 - t*(1-t)*Y.d Z^2:=by
    exact fun i=>Y.d_seg_sq Z (X i) p q
  unfold fid Weights.E
  obtain ⟨a₀,b₀,c₀,e₀⟩ := w.res_spec g
  linarith only [congrArg (fun r => r * (t*(1-t)*Y.d Z^2)) e₀,mul_le_mul_of_nonneg_left (u .a) a₀,mul_le_mul_of_nonneg_left (u .b) b₀,mul_le_mul_of_nonneg_left (u .c) c₀]
@[simp] theorem fid_diag:fid w (fun _=>Z) Y= Y.d Z ^ 2/2:=by
  rw [fid,Weights.E_const]
theorem fid_unary:fid .unary X Y= Y.d (X .a) ^ 2/2:=by
  rw [fid,Weights.E_unary]
end
section
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem le_by_small {a b:K} (c:K) (h: ∀ t,0 < t→ t < 1→ a≤ b + c*t) :
    a≤ b:=by
  by_contra! q
  let t:= (a-b)/(a-b+|c|+1)
  have p:0 < t:= div_pos (sub_pos.mpr q) (by linarith [abs_nonneg c])
  have u:t*(a-b+|c|+1)= a-b:= div_mul_cancel₀ (a-b) (by linarith [abs_nonneg c])
  have k := h t p (by unfold t; rw [div_lt_one (by linarith [abs_nonneg c])]; linarith [abs_nonneg c])
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self c) p.le]
end
structure Tariff (V:A.Obj) where
  rate:V.Pt→ g.R→ Prop
  nonneg {X c}: rate X c→ 0≤ c
  zero:rate 0 0
  shift {X c}: rate X c→ ∀ a,rate (X.shift a) c
  seg {X Y c e}: rate X c→ rate Y e→ ∀ {t:g.R},0≤ t→ t≤ 1 →
    ∃ z,rate (X.seg Y t) z ∧ z≤ (1-t)*c+t*e
  sort {X Y c e}: rate X c→ rate Y e →
    ∃ z w,rate (X ⊓ Y) z ∧ rate (X ⊔ Y) w ∧ z+w≤ c+e
def Loss.tariff (L:Loss V):Tariff V where
  rate X c:= L X= c
  nonneg := by rintro X _ rfl; exact L.nonneg X
  zero:= L.zero
  shift:=by rintro _ _ rfl; exact L.shift _
  seg:=by rintro _ _ _ _ rfl rfl t p q; exact ⟨_,rfl,L.convex _ _ p q⟩
  sort:=by rintro _ _ _ _ rfl rfl; exact ⟨_,_,rfl,rfl,L.sort ..⟩
namespace Tariff
structure Best (L:Tariff V) (w:Weights) (X:Pin→ V.Pt) (Y:V.Pt) (c:g.R):Prop where
  rate:L.rate Y c
  le {Z e}: L.rate Z e→ c + fid w X Y≤ e + fid w X Z
namespace Best
variable {L:Tariff V} {w:Weights} {X X': Pin→ V.Pt} {Y Z:V.Pt} {c e:g.R}
variable (h:L.Best w X Y c)
include h
theorem gap (r:L.rate Z e) :
    c + fid w X Y + Y.d Z ^ 2/2≤ e + fid w X Z:=by
  refine le_by_small (Y.d Z ^ 2/2) fun t p q=>?_
  obtain ⟨z,hz,u⟩ := L.seg h.rate r p.le q.le
  apply le_of_mul_le_mul_left _ p
  nlinarith [h.le hz,fid_seg w X Y Z p.le q.le]
theorem unique (k:L.Best w X Z e):Y= Z ∧ c= e:=by
  have u:= h.gap k.rate
  have v:= k.le h.rate
  have:Y= Z:= (Y.d_eq_zero Z).mp (by nlinarith)
  subst Z; exact ⟨rfl,by nlinarith⟩
theorem tr:Y.tr= w.E (fun i=>(X i).tr):=by
  have u (a):0≤ a*(Y.tr - w.E (fun i=>(X i).tr)):=by
    have b:= h.gap (L.shift h.rate a)
    have m:Y.d (Y.shift a) ^ 2= a^2 * V.mass:=by rw [Pt.d_comm,Pt.d_shift_sq,Pt.d_self]; ring
    unfold fid at b
    simp only [Pt.d_shift_sq] at b
    unfold Weights.E at b ⊢
    have ew:= (w.res_spec g).2.2.2
    rw [m] at b
    linarith only [b,congrArg (fun r => r * (2*a*Y.tr + a^2*V.mass)) ew]
  nlinarith [u 1,u (-1)]
theorem d (k:L.Best w X' Z e):Y.d Z≤ w.E (fun i=>(X i).d (X' i)):=by
  have u:fid w X' Y + fid w X Z≤ fid w X Y + fid w X' Z +
      Y.d Z * w.E (fun i=>(X i).d (X' i)):=by
    have u: ∀ i,Y.d (X' i)^2 + Z.d (X i)^2≤ Y.d (X i)^2 + Z.d (X' i)^2 + 2*(Y.d Z * (X i).d (X' i)):=by
      intro i; nlinarith [Y.d_quad Z (X i) (X' i)]
    unfold fid Weights.E
    obtain ⟨a₀,b₀,c₀,e₀⟩ := w.res_spec g
    nlinarith [mul_le_mul_of_nonneg_left (u .a) a₀,mul_le_mul_of_nonneg_left (u .b) b₀,mul_le_mul_of_nonneg_left (u .c) c₀]
  have v:= k.gap h.rate
  rw [Z.d_comm Y] at v
  have nn:0≤ w.E (fun i=>(X i).d (X' i)):=by unfold Weights.E; obtain ⟨a,b,c,_⟩ := w.res_spec g; exact add_nonneg (add_nonneg (mul_nonneg a (Pt.d_nonneg ..)) (mul_nonneg b (Pt.d_nonneg ..))) (mul_nonneg c (Pt.d_nonneg ..))
  nlinarith [h.gap k.rate]
theorem mono (k:L.Best w X' Z e) (m: ∀ i,X i≤ X' i):Y≤ Z:=by
  obtain ⟨s,t,r,l,u⟩ := L.sort h.rate k.rate
  have v:fid w X (Y ⊓ Z) + fid w X' (Y ⊔ Z)≤ fid w X Y + fid w X' Z:=by
    have u: ∀ i,(Y ⊓ Z).d (X i)^2 + (Y ⊔ Z).d (X' i)^2≤ Y.d (X i)^2 + Z.d (X' i)^2:=by
      intro i
      have b:= Y.d_sort Z (X i) (X' i)
      rw [inf_eq_left.mpr (m i),sup_eq_right.mpr (m i)] at b
      nlinarith
    unfold fid Weights.E
    obtain ⟨a₀,b₀,c₀,e₀⟩ := w.res_spec g
    nlinarith [mul_le_mul_of_nonneg_left (u .a) a₀,mul_le_mul_of_nonneg_left (u .b) b₀,mul_le_mul_of_nonneg_left (u .c) c₀]
  rw [← inf_eq_left,eq_comm,← Pt.d_eq_zero]
  nlinarith [h.gap r,k.le l]
theorem shift (a:g.R):L.Best w (fun i=>(X i).shift a) (Y.shift a) c:=by
  refine ⟨L.shift h.rate a,fun {Z e} r=>?_⟩
  rw [show Z= (Z.shift (-a)).shift a by simp]
  simpa only [fid,Pt.d_shift_shift] using h.le (L.shift r (-a))
end Best
theorem best_zero (L:Tariff V) (w:Weights) :
    L.Best w (fun _=>0) 0 0 :=
  ⟨L.zero,fun {Y c} r => by rw [fid_diag,Pt.d_self]; simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,add_zero]; exact add_nonneg (L.nonneg r) (fid_nonneg ..)⟩
end Tariff
structure Stable (w:Weights) (P:(Pin→ V.Pt)→ V.Pt):Prop where
  zero:P (fun _=>0)= 0
  tr (X):(P X).tr= w.E (fun i=>(X i).tr)
  mono {X Y:Pin→ V.Pt}: (∀ i,X i≤ Y i)→ P X≤ P Y
  d (X Y):(P X).d (P Y)≤ w.E (fun i=>(X i).d (Y i))
namespace Stable
variable {w:Weights} {P:(Pin→ V.Pt)→ V.Pt}
theorem of_best {L:Tariff V} {c:(Pin→ V.Pt)→ g.R}
    (b: ∀ X,L.Best w X (P X) (c X)):Stable w P :=
  ⟨((b _).unique (L.best_zero w)).1,fun _=>(b _).tr,
    (b _).mono (b _),fun _ _=>(b _).d (b _)⟩
variable (h:Stable w P) (X Y:Pin→ V.Pt)
include h
private theorem shift_nn {a:Pin→ g.R} (p: ∀ i,0≤ a i) :
    P (fun i=>(X i).shift (a i))= (P X).shift (w.E a):=by
  let Y i:= (X i).shift (a i)
  let m:= V.mass.sqrt
  have mn:0≤ m:= V.mass.sqrt_props.1
  have mm:m^2= V.mass :=
    V.mass.sqrt_props.2.trans (max_eq_left V.mass_nonneg)
  have b:(P X).d (P Y)≤ w.E a * m:= (h.d X Y).trans (by
    unfold Weights.E
    obtain ⟨a₀,b₀,c₀,_⟩ := w.res_spec g
    have aux (i:Pin):(X i).d (Y i)≤ a i * m:=by
      apply (sq_le_sq₀ (Pt.d_nonneg ..) (mul_nonneg (p _) mn)).mp
      rw [mul_pow,mm]
      unfold Y
      rw [Pt.d_comm,Pt.d_shift_sq,Pt.d_self]
      ring_nf; exact le_rfl
    nlinarith [mul_le_mul_of_nonneg_left (aux .a) a₀,mul_le_mul_of_nonneg_left (aux .b) b₀,mul_le_mul_of_nonneg_left (aux .c) c₀])
  have t:(P Y).tr= (P X).tr + w.E a * V.mass:=by
    rw [h.tr,h.tr]
    unfold Weights.E Y; simp only [Pt.tr_shift]; ring
  have b₂:= pow_le_pow_left₀ (Pt.d_nonneg ..) b 2
  rw [mul_pow,mm] at b₂
  change P Y= _
  rw [eq_comm,← Pt.d_eq_zero]
  apply sq_eq_zero_iff.mp
  rw [Pt.d_shift_sq,t]
  nlinarith [sq_nonneg (((P X).shift (w.E a)).d (P Y)),(P X).d_shift_sq (P Y) (w.E a),congrArg (fun r => (w.E a) * r) t]
theorem shift_var (a:Pin→ g.R) :
    P (fun i=>(X i).shift (a i))= (P X).shift (w.E a):=by
  let b i:= |a i|
  have l:= h.shift_nn (fun i=>(X i).shift (a i))
    (show ∀ i,0≤ b i from fun _=>abs_nonneg _)
  simp only [Pt.shift_shift] at l
  rw [h.shift_nn X (show ∀ i,0≤ a i + b i from fun i => by dsimp [b]; linarith [neg_le_abs (a i)]),
    show w.E (fun i=>a i + b i)= w.E a + w.E b by unfold Weights.E; ring] at l
  simpa using congrArg (fun z=>z.shift (-(w.E b))) l.symm
theorem shift (a:g.R):P (fun i=>(X i).shift a)= (P X).shift a:=by
  rw [h.shift_var,Weights.E_const]
theorem const_var (a:Pin→ g.R):P (fun i=>V.const (a i))= V.const (w.E a):=by
  simpa [h.zero] using h.shift_var (fun _=>0) a
theorem const (a:g.R):P (fun _=>V.const a)= V.const a:=by
  rw [h.const_var,Weights.E_const]
theorem box_var {a:Pin→ g.R} (b: ∀ i,(X i).box (a i)):(P X).box (w.E a):=by
  unfold Pt.box
  rw [show -w.E a= w.E (fun i=> -a i) by unfold Weights.E; ring,← h.const_var,← h.const_var]
  exact ⟨h.mono fun _=>(b _).1,h.mono fun _=>(b _).2⟩
theorem box {a:g.R} (b: ∀ i,(X i).box a):(P X).box a:=by
  simpa [Weights.E_const] using h.box_var X b
theorem owe_var (a:Pin→ g.R) :
    (P X).owe (P Y) (w.E a)≤ w.E (fun i=>(X i).owe (Y i) (a i)):=by
  refine (Pt.owe_bound _ _ (P (fun i=>(X i).shift (a i) ⊔ Y i)) (by
    rw [← h.shift_var]; exact h.mono fun _=>le_sup_left)
    (h.mono fun _=>le_sup_right)).trans ?_
  rw [h.tr,h.tr]
  unfold Weights.E; simp only [Pt.owe_eq]; apply le_of_eq; ring
theorem owe (a:g.R) :
    (P X).owe (P Y) a≤ w.E (fun i=>(X i).owe (Y i) a):=by
  simpa [Weights.E_const] using h.owe_var X Y (fun _=>a)
theorem tail_var (a:Pin→ g.R) :
    (P X).tail (P Y) (w.E a)≤ w.E (fun i=>(X i).tail (Y i) (a i)):=by
  exact (Pt.tail_bound _ _ (P (fun i=>(X i).shift (a i) ⊔ Y i)) (by
    rw [← h.shift_var]; exact h.mono fun _=>le_sup_left)
    (h.mono fun _=>le_sup_right)).trans (h.d ..)
theorem tail (a:g.R) :
    (P X).tail (P Y) a≤ w.E (fun i=>(X i).tail (Y i) a):=by
  simpa [Weights.E_const] using h.tail_var X Y (fun _=>a)
theorem d₁:(P X).d₁ (P Y)≤ w.E (fun i=>(X i).d₁ (Y i)):=by
  unfold Pt.d₁; rw [show w.E (fun i=>(X i).owe (Y i) 0 + (Y i).owe (X i) 0)= w.E (fun i=>(X i).owe (Y i) 0) + w.E (fun i=>(Y i).owe (X i) 0) by unfold Weights.E; ring]
  exact add_le_add (h.owe ..) (h.owe ..)
theorem norm:(P X).norm≤ w.E (fun i=>(X i).norm):=by
  simpa [h.zero] using h.d X (fun _=>0)
end Stable
end OAI.NumberTheory.RankCircuits.Arena
end
end
-- OAI.NumberTheory.RankCircuits.Rich.Box
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
variable {g:Scale} {A:Arena g}
class BoxStock (A:Arena g):Prop where
  box {P:Probe} (v:P→ A.Obj) (b:g.R):Legal v→ 0≤ b →
    Minted (fun i=>{X:(v i).Pt // X.box b})
variable [A.BoxStock] {I:NSA.Obj}
theorem minted_box [Testable I] (v:I→ A.Obj) (a:I→ g.R)
    (lv:Legal v) (la:Legal a) (p: ∀ i,0≤ a i) :
    Minted (fun i=>{X:(v i).Pt // X.box (a i)}):=by
  obtain ⟨b,hb⟩: ∃ b,∀ i,a i≤ b:=by
    by_cases h:Nonempty I
    · obtain ⟨m,_,b⟩ := (Covered.internal I I h).max (fun _ i=>a i) (legal_fun fun J _ _ => la J)
      exact ⟨_,b h.some⟩
    exact ⟨0,fun i=>(h ⟨i⟩).elim⟩
  apply Minted.of_probe
  intro P r
  exact (BoxStock.box (fun i=>v (r i)) (max b 0) (legal_fun fun _ _ l => lv.map ((legal_ieval_const r).map l))
    (le_max_right ..)).retract (fun i X=>⟨_,X.1.clip_box (p (r i))⟩)
    (fun i X=>⟨_,X.2.mono ((hb _).trans (le_max_left ..))⟩)
    (fun _ u h _ q => (Pt.rich_clip q.subtype_val ((la.petit.pull _ (isInternal_arr r)).pull u h) ).subtype (p:=fun j X => X.box (a (r (u j)))) (fun j => Pt.clip_box _ (p _)))
    (fun _ u _ y q => q.subtype_val.subtype (p:=fun j X => X.box (max b 0)) (fun j => (y j).2.mono ((hb _).trans (le_max_left ..))))
    (fun i X=>Subtype.ext X.2.clip)
theorem minted_box_petit (v:I→ A.Obj) (a:I→ g.R)
    (hv:Petit v) (ha:Petit a) (p: ∀ i,0≤ a i) :
    Minted (fun i=>{X:(v i).Pt // X.box (a i)}):=by
  obtain ⟨P,r,f,e⟩ := (hv.small.and ha.small).factor
  rw [show v= fun i=>v (r (f i)) from funext fun i=>(eq_of_heq (e i).1).symm,
    show a= fun i=>a (r (f i)) from funext fun i=>(eq_of_heq (e i).2).symm]
  exact (minted_box (fun i=>v (r i)) (fun i=>a (r i)) (hv.pull r (isInternal_arr r)).legal (ha.pull r (isInternal_arr r)).legal
    (fun _=>p _)).pull f (isInternal_arr f)
theorem stocked_box [Testable I] (v:I→ A.Obj) (a:I→ g.R)
    (lv:Legal v) (la:Legal a) (p: ∀ i,0≤ a i) :
    Stocked (fun i=>{X:(v i).Pt // X.box (a i)}) :=
  (minted_box v a lv la p).stocked
end OAI.NumberTheory.RankCircuits.Arena
end
end
-- OAI.NumberTheory.RankCircuits.Flags.Prox
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Dynamo Tally
variable {g:Scale} {A:Arena g} {V:A.Obj}
class BoxCompact (A:Arena g):Prop extends BoxStock A where
theorem detectable_pt {I:NSA.Obj} (v:I→ A.Obj) (lv:Legal v) :
    Detectable g (fun i=>(v i).Pt) :=
  ⟨fun _ => Pt.d,legal_fun fun _ _ h => Pt.legal_d.map (lv.map h),fun _ => Pt.d_eq_zero⟩
theorem Pt.bounded_pin {I:NSA.Obj} [Testable I]
    {v:I→ A.Obj} {X: ∀ i,Pin→ (v i).Pt}
    (lv:Legal v) (lX:Legal X) :
    ∃ b,0≤ b ∧ ∀ i j,(X i j).box b:=by
  have h j := Pt.bounded (x:=fun i=>X i j) lv (legal_fun fun P _ h => (lX.map h).app (legal_auto j P))
  obtain ⟨a,p,h₁⟩ := h .a
  obtain ⟨b,_,h₂⟩ := h .b
  obtain ⟨c,_,h₃⟩ := h .c
  refine ⟨max a (max b c),p.trans (le_max_left ..),fun i j=>?_⟩
  cases j
  · exact (h₁ _).mono (le_max_left ..)
  · exact (h₂ _).mono ((le_max_left ..).trans (le_max_right ..))
  · exact (h₃ _).mono ((le_max_right ..).trans (le_max_right ..))
theorem twoway_E {I:NSA.Obj} {w:I→ Weights}
    {f:I→ Pin→ g.R} (hw:IsInternal w) (hf: ∀ j,TwoWay (fun i=>f i j)) :
    TwoWay (fun i=>(w i).E (f i)):=by
  have a i:g.Mod (w i).a:= ((w i).mods g).1
  have b i:g.Mod (w i).b:= ((w i).mods g).2.1
  have c i:g.Mod (w i).c:= ((w i).mods g).2.2
  have fa:= hf .a
  have fb:= hf .b
  have fc:= hf .c
  exact ((fa.mul_left (Global.res a (RichMeta.internal_map Distribution.a hw))).add
    (fb.mul_left (Global.res b (RichMeta.internal_map Distribution.b hw)))).add
      (fc.mul_left (Global.res c (RichMeta.internal_map Distribution.c hw)))
theorem twoway_fid {I:NSA.Obj.{3}} {v:I→ A.Obj} {w:I→ Weights}
    {x: ∀ i,Pin→ (v i).Pt} {y: ∀ i,(v i).Pt}
    (hw:IsInternal w) (hx: ∀ j,Richly (fun i=>x i j)) (hy:Richly y) :
    TwoWay (fun i=>fid (w i) (x i) (y i)):=by
  simp only [fid,div_eq_mul_inv]
  exact (twoway_E (f:=fun i j => (y i).d (x i j)^2) hw (fun j => Pt.twoway_d_sq hy (hx j))).mul_right
    (Global.const _)
theorem fid_clip (w:Weights) (X:Pin→ V.Pt) (Y:V.Pt)
    {a:g.R} (h: ∀ i,(X i).box a) :
    fid w X (Y.clip a)≤ fid w X Y:=by
  have u: ∀ i,(Y.clip a).d (X i)^2≤ Y.d (X i)^2:=by
    intro i
    have d:= Y.d_clip (X i) a
    rw [(h i).clip] at d
    exact pow_le_pow_left₀ (Pt.d_nonneg ..) d 2
  unfold fid Weights.E
  obtain ⟨a₀,b₀,c₀,e₀⟩ := w.res_spec g
  nlinarith [mul_le_mul_of_nonneg_left (u .a) a₀,mul_le_mul_of_nonneg_left (u .b) b₀,mul_le_mul_of_nonneg_left (u .c) c₀]
namespace Loss
variable [A.BoxCompact]
private theorem exists_prox_many {I:NSA.Obj} [Testable I]
    (v:I→ A.Obj) (l: ∀ i,Loss (v i)) (w:I→ Weights)
    (x: ∀ i,Pin→ (v i).Pt)
    (lv:Legal v) (ll:Legal l) (lw:Legal w) (lx:Legal x) :
    ∃ y: ∀ i,(v i).Pt,Legal y ∧
      ∀ i,(l i).tariff.Best (w i) (x i) (y i) (l i (y i)):=by
  obtain ⟨a,p,b⟩ := Pt.bounded_pin lv lx
  obtain ⟨y,ly,k⟩ := (stocked_box v (fun _=>a) lv (legal_fun fun P _ _ => legal_auto a P) (fun _=>p)).min
    (fun i Y=>l i Y + fid (w i) (x i) Y) (by
      intro J u h Y q
      refine (penalty_toFun (lv.petit.pull u h) (ll.petit.pull u h) q.subtype_val).add
        (twoway_fid (x:=fun j => x (u j)) (lw.internal.comp h) ?_ q.subtype_val).penalty
      intro j
      apply A.rich_petit (lv.petit.pull u h)
      exact ((show Legal (fun i => x i j) from legal_fun fun P _ p => (lx.map p).app (legal_auto j P)).petit).pull u h)
  refine ⟨fun i=>y i,legal_fun fun _ _ h => ly.map h,fun i=>⟨rfl,?_⟩⟩
  rintro Z _ rfl
  exact (k i ⟨Z.clip a,Z.clip_box p⟩).trans (add_le_add ((l i).clip ..) (fid_clip _ _ _ (b i)))
variable (L:Loss V) (w:Weights) (X:Pin→ V.Pt)
theorem exists_prox: ∃ Y,L.tariff.Best w X Y (L Y) :=
  let ⟨_,_,h⟩ := exists_prox_many (fun _:Probe.solo=>V) (fun _=>L) (fun _=>w)
    (fun _=>X) (legal_fun fun P _ _ => legal_auto V P) (legal_fun fun P _ _ => legal_auto L P)
      (legal_fun fun P _ _ => legal_auto w P) (legal_fun fun P _ _ => legal_auto X P)
  ⟨_,h (std .unit)⟩
def prox:= (exists_prox L w X).choose
theorem prox_best:L.tariff.Best w X (L.prox w X) (L (L.prox w X)):=by
  rw [prox]; exact (exists_prox L w X).choose_spec
theorem stable:Stable w (L.prox w):= Stable.of_best (L.prox_best w)
theorem gap (Y:V.Pt) :
    L (L.prox w X) + fid w X (L.prox w X) + (L.prox w X).d Y ^ 2/2≤ L Y + fid w X Y :=
  (L.prox_best w X).gap rfl
theorem prox_le (Y:V.Pt) :
    L (L.prox w X) + fid w X (L.prox w X)≤ L Y + fid w X Y :=
  (L.prox_best w X).le rfl
theorem prox_eq (Y:V.Pt)
    (h:L Y + fid w X Y≤ L (L.prox w X) + fid w X (L.prox w X)) :
    L.prox w X= Y:=by
  rw [← Pt.d_eq_zero]
  nlinarith [L.gap w X Y]
theorem legal_prox :
    Legal (fun (v:A.Obj) (l:Loss v) (u:Weights)=>l.prox u):=by
  refine legal_fun fun I v hv=>plot_fun fun I r0 l hl=>plot_fun fun I r1 u hu=>plot_fun fun I r2 x hx=>?_
  let v:= fun j=>v (r0 (r1 (r2 (j))))
  let l:= fun j=>l (r1 (r2 (j)))
  let u:= fun j=>u (r2 (j))
  obtain ⟨y,ly,h⟩ := exists_prox_many v l u x (((hv.reindex r0).reindex r1).reindex r2).asLegal
    ((hl.reindex r1).reindex r2).asLegal (hu.reindex r2).asLegal hx.asLegal
  rw [show (fun i=>(l i).prox (u i) (x i))= y from funext (fun i =>
    (((l i).prox_best ..).unique (h i)).1)]
  exact plot_iff_legal.mpr ly
@[simp] theorem prox_const (a:g.R):L.prox w (fun _=>V.const a)= V.const a :=
  (L.stable w).const _
@[simp] theorem prox_zero:L.prox w (fun _=>0)= 0:= (L.stable w).zero
theorem map_prox {B:Arena g} [B.BoxCompact] {U:B.Obj} (M:Loss U)
    (i:V.Iso U) (e: ∀ Y,M (i Y)= L Y) :
    i (L.prox w X)= M.prox w (fun j=>i (X j)):=by
  symm
  apply prox_eq
  generalize M.prox ..= Z
  obtain ⟨Y,rfl⟩ := i.bijective.2 Z
  simpa [fid,e] using L.prox_le w X Y
theorem commute (i:V.Aut) (e: ∀ Y,L (i Y)= L Y) :
    i (L.prox w X)= L.prox w (fun j=>i (X j)) :=
  L.map_prox w X L i e
set_option maxHeartbeats 900000 in
theorem zero_two (t:(fixed ℝ)) (h) :
    (0:Loss V).prox (.two t h) X= (X .a).seg (X .b) (g.res t):=by
  have m:g.Mod t:= Scale.mod_iff.mpr ⟨0,by rw [pow_zero,abs_of_nonneg h.1]; exact h.2⟩
  have p:0≤ g.res t:=by simpa using Piece.resMonoSand g.mod_zero m h.1
  have q:g.res t≤ 1:=by simpa using Piece.resMonoSand m g.mod_one h.2
  apply prox_eq
  generalize (0:Loss V).prox ..= Y
  simp only [zero_apply,zero_add,fid,Weights.E_two,Pt.d_seg_start _ _ p q,Pt.d_seg_end _ _ p q]
  have b:= Pt.d_seg_sq (X .a) (X .b) Y p q
  rw [(X .a).d_comm Y,(X .b).d_comm Y] at b
  linarith [sq_nonneg (((X .a).seg (X .b) (g.res t)).d Y)]
end Loss
end OAI.NumberTheory.RankCircuits.Arena
end
end
-- OAI.NumberTheory.RankCircuits.Rich.Round
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} [C.Wealth] {I:NSA.Obj.{3}}
variable {v:I→ C.Obj} {x y: ∀ i,(v i).Flag}
variable {s:I→ Grain G}
theorem rich_steps {u: ∀ i,(s i).cell→ (v i).Sub} {m: ∀ i,Nested (u i)}
    {l: ∀ i,Legal (u i)} (hv:Petit v) (hs:Petit s) (hu:Richly (fun i k=>u i k)) :
    Richly (fun i=>steps (s i) (u i) (m i) (l i)):=by
  change Richly u at hu
  classical
  unfold steps
  refine rich_make hv hs (Richly.tuple petit_real ?_)
  intro J r hr t ht
  have d := hs.pull r hr
  have e := hv.pull r hr
  have o : Petit (fun i => (s (r i)).lo) :=
    ⟨legal_fun fun _ _ k => Grain.legal_lo.map (d.legal.map k),
      d.small.mp fun _ _ h => by rw [eq_of_heq h]⟩
  have a : IsPredicate (fun i => (s (r i)).Inside (t i)) := by
    apply Petit.predicate
    refine ⟨legal_fun fun _ _ h => ?_,(d.small.and ht.small).mp fun _ _ h => by rw [eq_of_heq h.1,eq_of_heq h.2]⟩
    exact (legal_and.map (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x < y)
      (o.legal.map h) (ht.legal.map h)))).app
      (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x ≤ y) (ht.legal.map h) (Grain.legal_hi.map (d.legal.map h))))
  unfold stepCuts
  refine Richly.difRule (α:=fun i => (v (r i)).Sub) _ _ _ a ?_ ?_
  · intro M z hz h
    apply ((hu.pull _ hr).pull _ hz).eval
    have p := d.pull _ hz
    have q := ht.pull _ hz
    refine ⟨legal_fun fun _ _ k => ((Grain.legal_cellAt.map (p.legal.map k)).app (q.legal.map k)).app (plot_proof _),
      (p.small.and q.small).mp ?_⟩
    have same {x y : Grain G} {a b : fixed ℝ} (hx : x.Inside a) (hy : y.Inside b)
        (e : x=y) (f : a=b) : HEq (x.cellAt a hx) (y.cellAt b hy) := by subst y b; rfl
    exact fun _ _ k => same _ _ (eq_of_heq k.1) (eq_of_heq k.2)
  · intro M z hz _
    exact Richly.ifRule _ _ _ (petit_le (ht.pull z hz) (o.pull z hz)) (Sub.richTop (e.pull z hz)) (Sub.richBot (e.pull z hz))
theorem rich_round {p: ∀ i,(s i).Pick}
    (hs:Petit s) (hx:Richly x) (hp:Petit p) :
    Richly (fun i=>(x i).round (p i)):=by
  have:= petit_ambient hx
  have d : Petit (fun i => (s i).cell) :=
    ⟨legal_fun fun _ _ k => Grain.plot_cell (hs.legal.map k),hs.small.mp fun _ _ e => by rw [eq_of_heq e]⟩
  have p' : Petit (fun i => (p i).sample) := by
    refine ⟨legal_fun fun _ _ k => (Grain.Pick.legal_sample.map (hs.legal.map k)).app (hp.legal.map k),
      (hs.small.and hp.small).mp ?_⟩
    have same {x y : Grain G} {p : x.Pick} {q : y.Pick} (e : x=y) (f : HEq p q) : HEq p.sample q.sample := by
      subst y; rw [eq_of_heq f]
    exact fun _ _ e => same (eq_of_heq e.1) e.2
  unfold round
  refine rich_steps this hs (Richly.tuple d ?_)
  intro J r hr k hk
  exact rich_cut_apply (hx.pull _ hr) (pVal (d.pull _ hr) (p'.pull _ hr) hk)
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
end
-- OAI.NumberTheory.RankCircuits.Rich.TupleMint
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Extend
private theorem boxCast {I : Obj} {D : I → Obj} {i j : I} (e : i = j) (x : D i) :
    ibox (A:=D j) (e ▸ x) = ibox x := by
  cases e
  rfl
open Classical in
private def getAcross {I J T : Obj} {D : I → Obj} (h : IsInternal D)
    (r : Arr J I) (g : IsInternal (fun j => D (r j)))
    (t : Arr (Extend (fun j => D (r j))) T) (x : T) (j : J) (p : Extend D) : T :=
  if e : index p = r j then t (g.pair j (e ▸ h.slot p)) else x
private theorem routeMap {I J T : Obj} {D : I → Obj} (h : IsInternal D)
    (r : Arr J I) (g : IsInternal (fun j => D (r j)))
    (t : Arr (Extend (fun j => D (r j))) T) (x : T) :
    IsInternal (fun z : ProdObj J (Extend D) => getAcross h r g t x (ifst z) (isnd z)) := by
  classical
  apply Boxed.internal
  unfold getAcross
  refine Boxed.difRule (D:=fun _ : ProdObj J (Extend D) => T) _ _ _ ?_ ?_ ?_
  · exact internal_equality (h.index_internal.comp second_internal) ((isInternal_arr r).comp first_internal)
  · intro M a ha e
    apply IsInternal.boxed
    apply (isInternal_arr t).comp
    apply g.pair_internal (first_internal.comp ha)
    unfold Boxed
    simp_rw [boxCast]
    exact h.boxed_slot.pull (second_internal.comp ha)
  · intro M _ _ _
    exact (isInternal_const M x).boxed
private theorem route {I J T:Obj} {D:I→ Obj} (h:IsInternal D)
    (r:Arr J I) (g:IsInternal (fun j=>D (r j)))
    (t:Arr (Extend (fun j=>D (r j))) T) (x:T) :
    ∃ s:Arr J (Arr (Extend D) T),∀ j k,s j (h.pair (r j) k)= t (g.pair j k):=by
  classical
  obtain ⟨m,hm⟩ := routeMap h r g t x
  obtain ⟨s,hs⟩ := curry_arrow m
  refine ⟨s,fun j k => ?_⟩
  have e (p : Extend D) : s j p = getAcross h r g t x j p := by
    rw [hs,← congrFun hm,ifst_ipair,isnd_ipair]
  rw [e,getAcross,dite_eq_left (h.index_pair ..)]
  apply congrArg (fun u => t (g.pair j u))
  exact ibox_inj ((boxCast (D:=D) (h.index_pair (r j) k) (h.slot (h.pair (r j) k))).trans (h.boxed_slot_pair ..))
variable {I:Obj} {α:I→ Type v} {S:Space} [∀ i,Law (α i) S]
    {U:RSpace} [∀ i,RLaw (α i) U]
theorem Minted.maker (T:Obj.{3}) (ne:Nonempty T)
    (get: ∀ i,T→ α i)
    (base: ∀ i (x:α i),Richly (fun _:Probe.solo=>x))
    (rich: ∀ {J:Obj.{3}} (r:J→ I),IsInternal r→ ∀ t:J→ T,IsInternal t →
      Richly (fun j=>get (r j) (t j)))
    (lift: ∀ {J:Obj.{3}} (r:J→ I) (x: ∀ j,α (r j)),
      IsInternal r→ Richly x→ ∃ t:J→ T,IsInternal t ∧ x= fun j=>get (r j) (t j)) :
    Minted α:=by
  refine ⟨⟨T,ne,get,fun r t hr=>rich r hr t,?_⟩,lift⟩
  intro i x
  obtain ⟨t,_,e⟩ := lift (fun _=>i) _ (isInternal_const _ i) (base i x)
  exact ⟨_,(congrFun e (std .unit)).symm⟩
private theorem evAt {M D B : Obj} {f : M → Arr D B} {x : M → D}
    (hf : IsInternal f) (hx : IsInternal x) : IsInternal (fun i => f i (x i)) := by
  obtain ⟨r,rfl⟩ := hf
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨k,X,Y,a,b⟩ := pair_rep_hy D B
  obtain ⟨v,Z,d⟩ := (rep_std k (Type _)).exists_rep M
  obtain ⟨p,F,h⟩ := (rep_arr d (rep_arr (a.reidx v) (b.reidx v))).exists_rep r
  obtain ⟨q,G,g⟩ := (rep_arr (d.reidx p) ((a.reidx v).reidx p)).exists_rep s
  have a := ((a.reidx v).reidx p).reidx q
  have b := ((b.reidx v).reidx p).reidx q
  have d := (d.reidx p).reidx q
  obtain ⟨t,ht⟩ := (rep_arr d b).exists_represented (fun n x => F (q n) x (G n x))
  refine ⟨t,funext fun i => ?_⟩
  obtain ⟨z,W,w⟩ := d.exists_rep i
  have h1 := rep_ieval (d.reidx z) (rep_arr (a.reidx z) (b.reidx z)) ((h.reidx q).reidx z) w
  have h2 := rep_ieval (d.reidx z) (a.reidx z) (g.reidx z) w
  exact (rep_ieval (a.reidx z) (b.reidx z) h1 h2).unique (rep_ieval (d.reidx z) (b.reidx z) (ht.reidx z) w)
private theorem tupAux {I:Probe} {α:I→ Type v} [∀ i,Law (α i) S] [∀ i,RLaw (α i) U]
    {D:I→ Obj.{0}} [∀ i,Testable (D i)] (a:Minted α) (l:Legal D)
    (base: ∀ i (J:Obj.{3}) (x:J→ α i),Petit x→ Richly x) :
    Minted (fun i=>{x:D i→ α i // Legal x}):=by
  obtain ⟨a⟩ := a
  have d:= l.internal
  refine Minted.maker (Arr (Extend D) a.T) ⟨iconst _ a.ne.some⟩
    (fun i t=>⟨fun k=>a.get i (t (d.pair i k)),?_⟩) ?_ ?_ ?_
  · exact legal_fun fun P _ h => (a.legal_get.map (legal_auto i P)).app
      ((legal_ieval_const t).map ((RichRules.pair_at d i).legal.map h))
  · rintro i ⟨x,lx⟩
    apply Richly.of_subtype_val
    apply Richly.tuple (show Petit (fun _ : Probe.solo => D i) from
      ⟨legal_fun fun P _ _ => legal_auto (D i) P,.all fun _ _ => HEq.rfl⟩)
    intro J _ _ k hk
    exact base _ _ _ ⟨legal_fun fun _ _ p => lx.map (hk.legal.map p),
      hk.small.mp fun _ _ e => heq_of_eq (congrArg x (eq_of_heq e))⟩
  · intro J r hr t ht
    apply Richly.of_subtype_val
    apply Richly.tuple (l.petit.pull r hr)
    intro K u hu k hk
    exact a.rich _ _ (hr.comp hu)
      (evAt (ht.comp hu) (d.pair_internal (hr.comp hu) (hk.boxed ((l.petit.pull r hr).pull u hu).small)))
  · intro J r x hr hx
    obtain ⟨r,rfl⟩ := hr
    have g:IsInternal (fun j=>D (r j)):= d.comp (isInternal_arr r)
    have hd := (l.petit.pull r (isInternal_arr r)).pull _ g.index_internal
    have hk : Petit g.slot := g.boxed_slot.petit hd.small
    have hh:= (hx.subtype_val.pull _ g.index_internal).eval hk
    obtain ⟨t,⟨t,rfl⟩,e⟩ := a.lift _ _ ((isInternal_arr r).comp g.index_internal) hh
    obtain ⟨s,es⟩ := route d r g t a.ne.some
    refine ⟨s,isInternal_arr s,funext fun j=>Subtype.ext (funext fun k=>?_)⟩
    dsimp only
    rw [es]
    have u:= (g.forall_slot
      (fun j k=>(x j).1 k= a.get (r j) (t (g.pair j k))))
    exact u.mpr (fun p=>by rw [g.pair_slot]; exact congrFun e p) j k
theorem Minted.tuples [Testable I]
    (a:Minted α) (D:I→ Obj.{0}) [∀ i,Testable (D i)] (l:Legal D)
    (base: ∀ i (J:Obj.{3}) (x:J→ α i),Petit x→ Richly x) :
    Minted (fun i=>{x:D i→ α i // Legal x}) :=
  Minted.of_probe fun _ r=>tupAux (D:= fun j=>D (r j)) (a.pull r (isInternal_arr r)) (plot_iff_legal.mp (l.map (plot_iff_legal.mpr (legal_ieval_const r))))
    (fun j=>base (r j))
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- OAI.NumberTheory.RankCircuits.Rich.Stock
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth Classical
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} [C.Wealth] {I:NSA.Obj.{3}}
variable {v:I→ C.Obj} {x y: ∀ i,(v i).Flag}
private theorem pIndex19 {s:I → Grain G} (hs:Petit s) : Petit (fun i => (s i).index) :=
  ⟨legal_fun fun _ _ q => Grain.plot_index (hs.legal.map q),hs.small.mp fun _ _ e => by rw [eq_of_heq e]⟩
private theorem pWeight19 {s:I → Grain G} (hs:Petit s) : Petit (fun i => (s i).weight) :=
  ⟨legal_fun fun _ _ q => plot_fun fun _ r _ k => Grain.plot_weight ((hs.legal.map q).reindex r) k,
    hs.small.mp fun _ _ e => by rw [eq_of_heq e]⟩
private theorem pLo19 {s:I → Grain G} (hs:Petit s) : Petit (fun i => (s i).lo) :=
  ⟨legal_fun fun _ _ q => Grain.legal_lo.map (hs.legal.map q),hs.small.mp fun _ _ e => by rw [eq_of_heq e]⟩
theorem rich_repair {s:I→ Grain G} {u: ∀ i,Arrays (v i)}
    (hv:Petit v) (hs:Petit s) (hu:Richly u) :
    Richly (fun i=>repair (s i) (u i)):=by
  unfold repair
  refine rich_span hv (pWeight19 hs) (Richly.tuple (pIndex19 hs) ?_)
  intro J r hr k hk
  have a := hs.pull r hr
  have b := pVal (pIndex19 a) (pWeight19 a) hk
  exact Richly.ifRule _ _ _ (internal_equality b.internal (pLo19 a).internal)
    (Sub.richTop (hv.pull r hr)) ((hu.subtype_val.pull r hr).eval b)
section
variable {V:C.Obj}
def slotRepair (s:Grain G) (u: {x:s.index→ V.Sub // Legal x}) :
    {X:V.Flag // X.On s} :=
  ⟨span s.weight (fun i=>if s.weight i= s.lo then ⊤ else u.1 i)
    Grain.weight_mod (by
      rw [← top_le_iff]
      obtain ⟨i,e⟩ := Grain.exists_weight_eq s.lo_mem
      exact le_trans (by rw [ite_eq_left e]) (Sub.le_join _ i))
    s.legal_weight (legal_fun fun P _ k =>
      plot_ite (((legal_internal_eq.map (legal_auto (fixed ℝ) P)).app (s.legal_weight.map k)).app (legal_auto s.lo P))
        (legal_auto (⊤:V.Sub) P) (u.2.map k)),span_on Grain.weight_mem⟩
end
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth Classical
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} [C.FullStock] {I:NSA.Obj}
theorem minted_on [Testable I] (v:I→ C.Obj) (s:I→ Grain G)
    (hv:Legal v:=by assumption) (hs:Legal s:=by assumption) :
    Minted (fun i=>{X:(v i).Flag // X.On (s i)}):=by
  letI : ∀ i, Testable (s i).index := fun i => Scale.Small.testable G _
  have li : Legal (fun i=>(s i).index) := legal_fun fun _ _ k => Grain.plot_index (hs.map k)
  refine ((minted_sub v hv).tuples (fun i=>(s i).index) li
    (fun i _ _ h => Sub.rich_petit (Petit.of_knotted (Knotted.const _) (legalK _)) h)).retract
    (fun i=>slotRepair (s i))
    (fun i X=>⟨fun k=>X.1.cut ((s i).weight k),legal_fun fun _ _ k => X.1.legal.map ((s i).legal_weight.map k)⟩) ?_ ?_ ?_
  · intro J r hr u hu
    have a := hs.petit.pull r hr
    apply Richly.of_subtype_val
    dsimp only [slotRepair]
    refine rich_span (hv.petit.pull r hr) (pWeight19 a) (Richly.tuple (pIndex19 a) ?_)
    intro K f hf k hk
    have q := a.pull f hf
    have b := pVal (pIndex19 q) (pWeight19 q) hk
    exact Richly.ifRule _ _ _ (internal_equality b.internal (pLo19 q).internal)
      (Sub.richTop (hv.petit.pull _ (hr.comp hf))) ((hu.subtype_val.pull f hf).eval hk)
  · intro J r hr u hu
    have a := hs.petit.pull r hr
    apply Richly.of_subtype_val
    refine Richly.tuple (pIndex19 a) ?_
    intro K f hf k hk
    have q := a.pull f hf
    exact rich_cut_apply (hu.subtype_val.pull f hf) (pVal (pIndex19 q) (pWeight19 q) hk)
  · intro i X
    exact Subtype.ext (On.repair X.2)
theorem minted_on_petit (v:I→ C.Obj) (s:I→ Grain G)
    (hv:Petit v) (hs:Petit s) :
    Minted (fun i=>{X:(v i).Flag // X.On (s i)}):=by
  obtain ⟨P,r,f,e⟩ := (hv.small.and hs.small).factor
  rw [show v= fun i=>v (r (f i)) from funext fun i=>(eq_of_heq (e i).1).symm,
    show s= fun i=>s (r (f i)) from funext fun i=>(eq_of_heq (e i).2).symm]
  exact (minted_on (fun i=>v (r i)) (fun i=>s (r i)) (hv.pull r (isInternal_arr r)).legal (hs.pull r (isInternal_arr r)).legal).pull f (isInternal_arr f)
theorem stocked_on [Testable I] (v:I→ C.Obj) (s:I→ Grain G)
    (hv:Legal v:=by assumption) (hs:Legal s:=by assumption) :
    Stocked (fun i=>{X:(v i).Flag // X.On (s i)}) :=
  (minted_on v s).stocked
theorem min_on_stock [Testable I] (v:I→ C.Obj) (s:I→ Grain G)
    (f: ∀ i,(v i).Flag→ G.R)
    (hv:Legal v:=by assumption) (hs:Legal s:=by assumption)
    (hf:PenaltyOn f:=by assumption) :
    ∃ x: ∀ i,(v i).Flag,Legal x ∧ (∀ i,(x i).On (s i)) ∧
      ∀ i (Y:(v i).Flag),Y.On (s i)→ f i (x i)≤ f i Y :=
  let ⟨x,lx,m⟩ := (stocked_on v s).min (fun i X=>f i X.1) (fun _ r hr _ h => hf _ r hr _ h.subtype_val)
  ⟨fun i=>(x i).1,lx,fun i=>(x i).2,fun i Y h=>m i ⟨Y,h⟩⟩
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
end

-- OAI.NumberTheory.RankCircuits.Flags.ViewCompact
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth HX
variable {G g:Scale} {κ:HX.Sig G} {C:HX G κ}
namespace Obj
variable {s:Grain G} {d:(fixed ℝ)} (V:(C.views g).Obj)
theorem project_round {X:V.carrier.Flag} (w:X.Within s.lo s.hi)
    (u:s.Pick) (hd:g.Tiny d) (f:s.Fine d)
    {hx:X.Fits g} {hy:(X.round u).Fits g} :
    V.project (X.round u) hy= V.project X hx:=by
  have m:g.Mod d:= hd.mod
  obtain ⟨l,r⟩ := w.round_bounds u f (V.up m)
  have l' := V.project_mono (hx:= hx.shift m.neg) (hy:= hy) l
  have r' := V.project_mono (hx:= hy) (hy:= hx.shift m) r
  have z : g.res d = 0 := by
    apply Scale.res_eq
    simpa only [AlmostEq,Scale.Tiny,Scale.R.val_zero,sub_zero] using hd
  rw [V.project_shift hx m.neg,Scale.res_neg,z,neg_zero,Pt.shift_zero] at l'
  rw [V.project_shift hx m,z,Pt.shift_zero] at r'
  exact le_antisymm r' l'
theorem exists_project_on {b} (lo:s.lo= -b) (hi:s.hi= b)
    (m:g.Mod b) (hd:g.Tiny d) (f:s.Fine d) {p:V.Pt} (hp:p.box (g.res b)) :
    ∃ X hx,X.On s ∧ V.project X hx= p:=by
  obtain ⟨X,hx,w,rfl⟩ := V.exists_project_box m (by linarith [s.lo_le_hi]) hp
  have u:= X.round_on s.ends
  have r:= u.within.fits (g:= g) (by rw [lo]; exact m.neg) (by rw [hi]; exact m)
  exact ⟨_,r,u,V.project_round (by rw [lo,hi]; exact w) _ hd f⟩
end Obj
end OAI.NumberTheory.RankCircuits.Arena
namespace OAI.NumberTheory.RankCircuits.HX
open Arena NSA Growth
variable {G g:Scale} {κ:HX.Sig G}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
theorem view_stock (C:HX G κ) [C.FullStock] (sep:g < G) :
    BoxStock (C.views g):=by
  constructor
  intro P v a lv p
  obtain ⟨b,m,n,e⟩: ∃ b,g.Mod b ∧ 0≤ b ∧ g.res b= a :=
    ⟨max a.val 0,a.mod.max g.mod_zero,le_max_right ..,by rw [Scale.res_max a.mod g.mod_zero,Scale.res_zero,Scale.res_val,max_eq_left p]⟩
  subst a
  have mb:G.Mod b:= m.mono sep.le
  obtain ⟨s,lo,hi,f⟩ := Grain.exists_fine G (-b) b G.v⁻¹ (neg_le_self n) (inv_pos.mpr (by linarith [G.two_le])) mb.neg mb (by rw [inv_inv]; exact Scale.le_def.mp le_rfl)
  have t:g.Tiny G.v⁻¹:=by
    rw [Scale.tiny_iff]
    intro k
    have p:0 < g.v:=by linarith [g.two_le]
    have q:0 < G.v:=by linarith [G.two_le]
    rw [abs_inv,abs_of_pos q]
    exact inv_strictAnti₀ (pow_pos p k) (lt_of_not_ge fun h =>
      sep.not_ge (Scale.mod_iff.mpr ⟨k,by rwa [abs_of_pos q]⟩))
  have w (i:P) (X:(v i).carrier.Flag) (h:X.On s):X.box b:=by
    simpa only [lo,hi] using h.within
  have lc : Legal (fun i => (v i).carrier) := legal_fun fun _ _ a => Chart.legal_carrier.map (lv.map a)
  refine (Obj.Flag.minted_on (fun i=>(v i).carrier) (fun _=>s) lc (legalK _)).image
    (fun i X=>⟨(v i).project X.1 ((w i _ X.2).fits m),(v i).box_project m (w _ _ X.2)⟩)
    (by
      intro J r hr x hx
      apply Richly.of_subtype_val
      exact Arena.Obj.rich_project (m:=fun j => (w (r j) _ (x j).2).fits m) (lv.petit.pull r hr) hx.subtype_val) ?_ ?_
  · rintro i ⟨Y,h⟩
    obtain ⟨X,_,r,e⟩ := (v i).exists_project_on lo hi m t f h
    exact ⟨⟨X,r⟩,Subtype.ext e⟩
  · intro J r hr y hy
    obtain ⟨x,hx,h,e⟩ := Arena.Obj.rich_projects hy.subtype_val
    refine ⟨fun j=>⟨_,((x j).clip b mb).round_on s.ends⟩,?_,
      funext fun j=>Subtype.ext ?_⟩
    · apply Richly.of_subtype_val
      exact Obj.Flag.rich_round (Petit.of_knotted (Knotted.const _) (legalK _))
        (Obj.Flag.rich_clip hx (Petit.of_knotted (Knotted.const _) (legalK _)))
        (Petit.of_knotted (Knotted.const _) (legalK _))
    symm
    refine ((v _).project_round (by rw [lo,hi]; exact Obj.Flag.clip_box n) _ t f
      (hx:= Obj.Flag.fits_clip m n) (hy:=(w (r j) _ (((x j).clip b mb).round_on s.ends)).fits m)).trans ?_
    rw [(v _).project_clip (h j) m n,←congrFun e j]
    exact (y j).2.clip
end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Port
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
structure Anchorage (z:Factory):Prop where
  solvent:z.Solvent
  pocket:z.G.Pocket
structure Station extends Factory where
  anchor:Anchorage toFactory
  grid:GridAction toFactory.toSheets
instance Station.pocket (z : Station) : z.G.Pocket:= z.anchor.pocket
instance Station.compact (z : Station) : z.C.Compact :=
  { toFullStock:= z.anchor.solvent.stock }
instance Station.box (z : Station) (g : NSA.Scale) [Fact (g < z.G)] :
    Arena.BoxCompact (z.C.views g) :=
  { toBoxStock:= z.C.view_stock Fact.out }
example (z : Station) : z.G.Pocket:= inferInstance
example (z : Station) : z.C.Compact:= inferInstance
instance Station.warm (z : Station) : z.H.Wealth:= z.anchor.solvent.warm
namespace Station
open NSA
theorem penalty_height (z:Station) {I:NSA.Obj.{3}}
    {A:I→ z.sigX.Wire} {U: ∀ i,z.C.Zone (A i)} :
    Petit A→ Richly U→ Penalty (fun i=>z.height (U i)) :=
  z.anchor.solvent.height
theorem rich_red₂ (z:Station) {I:NSA.Obj.{3}}
    {A:I→ z.sigX.Wire} {U: ∀ i,z.C.Zone (A i)} {p:I→ HPrime} :
    Petit A→ Richly U→ Petit p→ Richly (fun i=>z.red₂ (p i) (U i)) :=
  z.anchor.solvent.red₂
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.EllipticRank.Desk.Album
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth ScaleSeq HX
open XTR
structure Album (z:Station) (p:Concert) where
  book:p.Book (z.V 1)
  side:Temp p.I→ Lane p.I lanes→ (fixed ℝ)→ z.C.Zone z.w
  legal_side:Legal side
  good (v l a):GoodCut z.toPlates z.grid (side v l a)
  cut (v l a):z.restrict (side v l a) 1= (book.flag v l).cut a
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.EllipticRank.Down.Fluency
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Plates
open NSA Growth HX
variable {plain:Bool} (z:Plates plain)
variable (s:Slot) (p:HPrime) {I:NSA.Obj.{0}}
def rayCanon (t:Slot) (A:z.localMat p) :
    HX.Hom (z.Y s p .canon) (z.Y t p .canon) :=
  (z.resY s t p .canon).comp (z.fly s p .canon .canon A)
theorem legal_rayCanon:Legal z.rayCanon:=by unfold rayCanon; exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_3) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_resY z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_fly z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Mode.canon J_3)) (legal_auto Mode.canon J_3)) a_3))
variable [z.G.Small I]
def fluency (t:I→ Slot) (A:I→ z.localMat p) :=
  (Hom.pi (fun i=>z.rayCanon s p (t i) (A i))).rank
end OAI.NumberTheory.RankCircuits.Square.Plates
end
end
-- OAI.NumberTheory.EllipticRank.Rebase.Contract
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
structure MeshParameters (z:Params):Prop where
  large:1000000000≤ z.K0
  low_bar:(SlackS 600000000).Mod z.bar
class Rooted (z:Plates true):Prop extends Pages z,PlusPage z where
  mesh:MeshParameters z.toParams
  has_air: ∃ a:Air z,AirPage a
  top: ∃ U,Sync z U ∧ ∀ V,V≤ U
  prime_small {p}: z.Has p→ z.u.Mod p.num
  mid:z.G= EjS 17
  sharp:z.sharp= z.G
  roomy:z.roomy= true
  sharper:z.G≤ EjS 54
  large_n:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much ((EjS 54).v) (1) ((z.T:(fixed ℝ)))) ∧
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much ((EjS 54).v) ((z.T:(fixed ℝ))^4) ((z.n:(fixed ℝ))))
  lanes:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much ((EjS 54).v) (hlog (hcard z.L)) ((z.n:(fixed ℝ)))
structure Watered (z:Plates true) [z.G.Small Quota]:Prop where
  rooted:Rooted z
  unit:z.unit= z.G.res (Ej 12)
  rebate:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (Ej 12) (z.rate.val) (1)
  sale:z.Sale
structure Span (z:Plates true) where
  L:z.C.Zone z.w
  U:z.C.Zone z.w
  le:L≤ U
  syncL:Sync z L
  syncU:Sync z U
namespace Span
variable {z:Plates true} (b:Span z)
def amount:= z.mass b.U - z.mass b.L
def Grid (g:GridAction z.toSheets) :=
  ∀ M,b.L.image (g.strut M)≤ b.L ∧ b.U.image (g.strut M)≤ b.U
section
variable [z.G.Small Quota]
def gain (c:Quote) (f:z.Cart) :=
  z.costCart c f b.L - z.costCart c f b.U - z.G.res c.floor * b.amount
def Paid (c:Quote) :=
  ∃ f,z.Saturated c f ∧
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (Slack 600000000) ((b.gain c f / b.amount).val) ((50 * z.target c))
structure Mint (q:QuoteSheet):Prop where
  quoted:z.Quoted q
  pos:0 < b.amount
  big:OAI.NumberTheory.RankCircuits.Growth.Grow (Ej 12) (1) (b.amount.val)
  paid (j:q.J):b.Paid (q.ask j)
end
def sheets [Rooted z]:Sheets false where
  toAmbient:= z.toAmbient
  toSettings:= { z.toSettings with
    roomy:= false
    sharp:= EjS 54
    sharp_ge:= Rooted.sharper (z:= z)
    bounds:= Rooted.large_n (z:= z) }
  fits:=by
    rcases z.fits with ⟨a,x,c,d⟩
    exact ⟨a,x,c,d⟩
  motor:= {
    sigX:= z.sigX
    Q:= z.Q
    w:= z.w
    track:= z.track
    legal_track:= z.legal_track
    track_one:= z.track_one
    track_mul:= z.track_mul
    track_add:= z.track_add
    unit:= b.amount }
  liner:= {
    v:= fun x=>(b.U ⊓ z.v (min z.ledge (max 0 x))) ⊔ b.L
    legal_v:=by
      change Legal (fun x=>(b.U ⊓ z.v (min z.ledge (max 0 x))) ⊔ b.L)
      refine legal_fun fun P _ h => ?_
      have k := Lift.plot_map₂ (fun a b : ℝ => min a b) (legal_auto z.ledge P)
        (Lift.plot_map₂ (fun a b : ℝ => max a b) (legal_auto 0 P) h)
      exact ((Zone.legal_sup.map (legal_auto z.w P)).app
        (((Zone.legal_inf.map (legal_auto z.w P)).app (legal_auto b.U P)).app (z.legal_v.map k))).app (legal_auto b.L P)
    den:= b.L
    le:= fun _=>le_sup_right }
end Span
structure Rolling (z:Plates true) [Rooted z] where
  printing (b:Span z):Printing b.sheets
  pages (b:Span z):Pages ⟨b.sheets,printing b⟩
  total (b:Span z):Total ⟨b.sheets,printing b⟩
  grid (b:Span z) (g:GridAction z.toSheets) :
    b.Grid g→ GridAction b.sheets
  strut (b g h):(grid b g h).strut= g.strut
namespace Rolling
variable {z:Plates true} [Rooted z] (r:Rolling z)
def trial (b:Span z):Trial false :=
  ⟨⟨b.sheets,r.printing b⟩,r.pages b⟩
structure Sound:Prop where
  bounded {W} {b:Span z} {g} (h:b.Grid g) :
    RadixSync g W b.L→ RadixSync g W b.U →
    Bounded (r.trial b).toPlates (r.grid b g h) W b.U
  cuts {W} {b:Span z} {g U} (h:b.Grid g) :
    RadixSync g W U→ b.L≤ U→ U≤ b.U →
    GoodCut (r.trial b).toPlates (r.grid b g h) U
  price [z.G.Small Quota] {b:Span z} {q} :
    Watered z→ b.Mint q→ MeshSale (r.trial b).toPlates q
end Rolling
def GainLaw (z:Plates true) [z.G.Small Quota] :=
  ∀ (b:Span z) (c:Quote) (f:z.Cart),
    z.Client c→ z.Filled c f →
      OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (Ej 12) (0) ((b.gain c f).val)
structure MeshLaw (z:Params):Prop where
  exists_net: ∃ q:QuoteSheet,z.Net q
  floor {c}: z.Client c→ 0≤ c.floor ∧ c.floor≤ Slack 580000000
  slack {c}: z.Client c→ z.cashBound c≤ c.floor + z.target c / 10000
  target {c}: z.Client c →
    (Slack 580000000)⁻¹≤ z.target c ∧ z.target c≤ Slack 580000000
  width {c}: z.roomy= true→ z.Client c→ z.Wide c.x ∧ z.Wide c.y
  cheap {c A}: z.roomy= true→ z.Client c→ z.Buys c A→ z.CheapB A
def Upgrade (z:Plates true) :=
  ∀ (q:QuoteSheet),z.Net q→ MeshSale z q→ PricePage z
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.EllipticRank.Down.SoundScan
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Rolling
open NSA
variable {z:Plates true} [Rooted z] (r:Rolling z)
def SoundScan :=
  ∀ b:Span z,∃ c d:Span z,
    z.unit= b.amount + c.amount + d.amount ∧
    ∀ (s:Slot),z.Live s→ b.sheets.Live s →
     ∀ (p:HPrime),z.Has p →
      ∀ (I:NSA.Obj.{0}) [h:z.G.Small I]
        (t:I→ Slot) (A:I→ z.localMat p),
        Legal t→ Legal A→ (∀ i,t i≤ s) →
        (∀ i,z.Flies s p .canon .canon (A i)) →
        (∀ e:Span z,∀ i,(r.trial e).Flies s p .canon .canon (A i)) →
        let v (e:Span z):z.G.R :=
          @Plates.fluency _ (r.trial e).toPlates s p I h t A
        v b + v c + v d≤ z.fluency s p t A
end OAI.NumberTheory.RankCircuits.Square.Rolling
end
end
-- OAI.NumberTheory.RankCircuits.Rectangle.Notch
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth NSA.Lift NSA.Transfer Filter
namespace Stamp
def notch (s:Stamp) (n i:ℕ):Stamp :=
  { s with
    t:= min s.t (((max i 1:ℕ):ℝ) / (max n 1:ℕ))
    t_pos:= lt_min s.t_pos (by positivity) }
end Stamp
namespace Params
variable (z:Params)
def notch (s:Slot) (i:fixed ℕ) : Slot :=
  Lift.map₂ (fun p : Stamp × ℕ => p.1.notch p.2) (Lift.map₂ Prod.mk s z.n) i
theorem legal_notch : Legal z.notch :=
  legal_fun fun _ _ h => plot_fun fun W r _ k =>
    plot_map₂ (fun p : Stamp × ℕ => p.1.notch p.2)
      (plot_map₂ Prod.mk (h.reindex r) (legal_auto z.n W)) k
variable (s:Slot) (i:fixed ℕ)
private theorem notch_spec :
    (z.notch s i).I=s.I ∧ (z.notch s i).t=min s.t (max (i:Hy ℝ) 1 / z.n) ∧
    (z.notch s i).m z.n=min (s.m z.n) (max i 1) := by
  obtain ⟨j,S,N,a,b⟩ := pair_rep_hy s z.n
  obtain ⟨r,I,c⟩ := (rep_std j ℕ).exists_rep i
  have a := a.reidx r
  have b := b.reidx r
  have h := rep_map₂ (fun p : Stamp × ℕ => p.1.notch p.2) (rep_map₂ Prod.mk a b) c
  have pos := (plt (pz _) b).mp z.n_pos
  refine ⟨((rep_map Stamp.toBand h).eq_iff (rep_map Stamp.toBand a)).mpr (Eventually.of_forall fun _ => rfl),?_,?_⟩
  · apply ((rep_map Stamp.t h).eq_iff
      (pmin (rep_map Stamp.t a) (pd (pmax (phnat (α:=ℝ) c) (po _)) (phnat (α:=ℝ) b)))).mpr
    filter_upwards [pos] with u hu
    simp [Stamp.notch,max_eq_left (show 1 ≤ N (r u) from hu)]
  · apply ((rep_map₂ Stamp.m h b).eq_iff (pmin (rep_map₂ Stamp.m a b) (pmax c (po _)))).mpr
    filter_upwards [pos] with u hu
    have m : 1 ≤ N (r u) := hu
    have pos' : 0 < (N (r u):ℝ) := by exact_mod_cast (show 0 < N (r u) from m)
    simp only [Stamp.m,Stamp.notch,max_eq_left m]
    rw [mul_min_of_nonneg _ _ pos'.le,mul_div_cancel₀ _ pos'.ne',Monotone.map_min Nat.ceil_mono,Nat.ceil_natCast]
@[simp] theorem notch_I:(z.notch s i).I= s.I:= (z.notch_spec s i).1
theorem notch_t:(z.notch s i).t= min s.t ((max (i:(fixed ℝ)) 1) / z.n):= (z.notch_spec s i).2.1
theorem notch_m:(z.notch s i).m z.n= min (s.m z.n) (max i 1):= (z.notch_spec s i).2.2
theorem notch_le:z.notch s i≤ s:=by
  rw [Slot.le_def,notch_I,HB.subset,notch_t]
  exact ⟨⟨le_rfl,le_rfl⟩,min_le_left ..⟩
theorem notch_mono {i j:(fixed ℕ)} (h:i≤ j):z.notch s i≤ z.notch s j:=by
  rw [Slot.le_def,notch_I,notch_I,HB.subset,notch_t,notch_t]
  exact ⟨⟨le_rfl,le_rfl⟩,min_le_min le_rfl
    (div_le_div_of_nonneg_right (max_le_max ((hnatCast_le (α:=ℝ)).mpr h) le_rfl) z.on_n.1.le)⟩
theorem notch_full {i:(fixed ℕ)} (h:s.m z.n≤ i):z.notch s i= s:=by
  apply Slot.ext (z.notch_I ..)
  rw [notch_t,min_eq_left]
  have n:= z.n_pos
  rw [le_div_iff₀ z.on_n.1,mul_comm]
  exact (s.m_bounds z.n).1.trans (((hnatCast_le (α:=ℝ)).mpr h).trans (le_max_left ..))
theorem notch_zero_mu:z.G.res (z.notch s 0).mu= 0:=by
  unfold Slot.mu Slot.ell
  rw [notch_I,notch_t]
  rw [hnatCast_zero,max_eq_right zero_le_one]
  have q:= z.on_n.1
  have k:z.sharp.Tiny (1/(z.n:(fixed ℝ))):= by
    have t:= z.bounds.1.abs_lt
    rw [abs_one] at t
    have a:= (Growth.Grow.of_abs_le (g:=z.sharp.v) (x:=1) (y:=(z.T:(fixed ℝ))^4)
      (by rw [abs_one,abs_pow]; exact one_le_pow₀ t.le)).trans_much z.bounds.2
    rintro ⟨i,m⟩
    apply a
    refine ⟨i,?_⟩
    rw [abs_one,abs_div,abs_one,← mul_div_assoc,mul_one,le_div_iff₀ (abs_pos.mpr q.ne'),one_mul] at m
    simpa using m
  apply Scale.res_eq
  unfold AlmostEq
  rw [Scale.R.val_zero,sub_zero]
  apply Scale.tiny_iff.mpr
  intro n
  apply lt_of_le_of_lt _ (Scale.tiny_iff.mp (k.mono z.sharp_ge) n)
  rw [abs_of_pos (mul_pos (lt_min s.t_pos (one_div_pos.mpr q)) s.ell_pos),abs_of_pos (one_div_pos.mpr q)]
  exact (mul_le_of_le_one_right (lt_min s.t_pos (one_div_pos.mpr q)).le s.ell_lt.le).trans (min_le_right ..)
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Tail
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
namespace Plates
variable {plain:Bool} (z:Plates plain)
def tailY (s:Slot) (p:HPrime) (m:Mode) (i:(fixed ℕ)):(z.Y s p m).Sub :=
  (z.resY s (z.notch s i) p m).ker
theorem legal_tailY:Legal z.tailY:=by
  refine legal_fun fun _ _ hs => plot_fun fun _ r _ hp => plot_fun fun _ q _ hm => plot_fun fun _ u _ hi => ?_
  have S := ((hs.reindex r).reindex q).reindex u
  have P := (hp.reindex q).reindex u
  have M := hm.reindex u
  have T := (z.legal_notch.map S).app hi
  exact ((Hom.legal_ker.map (((z.legal_Y.map S).app P).app M)).app (((z.legal_Y.map T).app P).app M)).app
    ((((z.legal_resY.map S).app T).app P).app M)
variable [HotPage z] {s:Slot} {p:HPrime} {m:Mode}
variable (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m)
include hs hp hm
theorem tailY_full {i} (h:s.m z.n≤ i):z.tailY s p m i= ⊥ :=by
  rw [tailY,z.notch_full s h,z.resY_self hs hp hm]
  apply eq_bot_iff.mpr
  intro _ x e
  exact Obj.Sub.mem_bot.mpr (by simpa using Hom.mem_ker.mp e)
theorem tailY_anti {i j} (h:i≤ j):z.tailY s p m j≤ z.tailY s p m i:=by
  intro _ x hx
  rw [tailY,← z.resY_comp hs (z.notch_le s j) hp hm (z.notch_mono s h),
    Hom.mem_ker,Hom.comp_apply,Hom.mem_ker.mp hx,Hom.apply_zero]
theorem fly_tailY {n A} (hn:z.Valid n) (h:z.Flies s p m n A) (i) :
    (z.fly s p m n A).image (z.tailY s p m i)≤ z.tailY s p n i:=by
  intro _ x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  rw [tailY,Hom.mem_ker,← Hom.comp_apply,z.resY_fly hs (z.notch_le ..) hp hm hn h,
    Hom.comp_apply,Hom.mem_ker.mp hy,Hom.apply_zero]
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.EllipticRank.Low.Portal
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X Y Z : C.Obj} {x y z : D.Obj}
variable {t : Tune G L}
instance Tune.smallIndex (u : Tune G L) : G.Small u.idx := u.small
namespace Tune
variable (t)
set_option synthInstance.maxSize 2048 in
abbrev film (X : C.Obj) : C.Obj := HX.Obj.pi (fun _ : t.idx => X)
set_option synthInstance.maxSize 2048 in
def cell (U : X.Sub) : (t.film X).Sub := HX.Obj.Sub.pi fun _ => U
set_option synthInstance.maxSize 2048 in
def shot (F : Hom X Y) : Hom (t.film X) (t.film Y) := Hom.block fun _ => F
end Tune
set_option synthInstance.maxSize 2048 in
structure Portal (t : Tune G L) (X : C.Obj) (x : D.Obj) where
  view : ((t.film X).El t.obs) ≃+ x.El ⊤
  mass (U : X.Sub) (u : x.Sub) :
    (∀ p, (t.cell U).contains p ↔ u.contains (view p)) → t.Span U.dim u.dim
theorem Portal.ext {p q : Portal t X x} (h : p.view = q.view) : p = q := by
  cases p
  cases q
  cases h
  rfl
namespace Portal
set_option synthInstance.maxSize 2048 in
def Matches (a : Portal t X x) (U : X.Sub) (u : x.Sub) : Prop :=
  ∀ p, (t.cell U).contains p ↔ u.contains (a.view p)
set_option synthInstance.maxSize 2048 in
def Maps (a : Portal t X x) (b : Portal t Y y) (F : Hom X Y) (f : Hom x y) : Prop :=
  ∀ p, b.view (t.shot F p) = f (a.view p)
variable {a : Portal t X x} {b : Portal t Y y} {c : Portal t Z z}
variable {F : Hom X Y} {f : Hom x y} {U U' : X.Sub} {u u' : x.Sub}
variable {V : Y.Sub} {v : y.Sub}
set_option synthInstance.maxSize 2048 in
theorem Matches.dim (h : a.Matches U u) : t.Span U.dim u.dim :=
  a.mass U u h
set_option synthInstance.maxSize 2048 in
theorem Matches.le (h : a.Matches U u) (h' : a.Matches U' u') (H : U ≤ U') :
    u ≤ u' := by
  have l : t.cell U ≤ t.cell U' := by
    rw [HX.Obj.Sub.le_iff]
    intro x hx
    exact (HX.Obj.Sub.mem_pi (legal_fun fun J _ _ => legal_auto X J) (legal_fun fun J _ _ => legal_auto U' J)).mpr
      fun i => H ((HX.Obj.Sub.mem_pi (legal_fun fun J _ _ => legal_auto X J) (legal_fun fun J _ _ => legal_auto U J)).mp hx i)
  rw [HX.Obj.Sub.le_iff]
  intro p; obtain ⟨p,rfl⟩ := a.view.surjective p
  rw [← h, ← h']; exact fun hp => l hp
set_option synthInstance.maxSize 2048 in
theorem Matches.eq (h : a.Matches U u) (h' : a.Matches U' u') (H : U = U') :
    u = u' := le_antisymm (h.le h' H.le) (h'.le h H.ge)
set_option synthInstance.maxSize 2048 in
theorem top (a : Portal t X x) : a.Matches ⊤ ⊤ := by
  intro p; unfold Tune.cell; rw [HX.Obj.Sub.pi_top (legal_fun fun J _ _ => legal_auto X J)]; simp
set_option synthInstance.maxSize 2048 in
theorem bot (a : Portal t X x) : a.Matches ⊥ ⊥ := by
  intro p; simp [Tune.cell]
set_option synthInstance.maxSize 2048 in
theorem Maps.eq {F' f'} (h : a.Maps b F f) (h' : a.Maps b F' f') (e : F = F') :
    f = f' := by
  apply Hom.ext; intro p; obtain ⟨p,rfl⟩ := a.view.surjective p
  rw [← h, ← h', e]
end Portal
namespace Tune
variable (t)
set_option synthInstance.maxSize 2048 in
@[simp] theorem eval_shot (F : Hom X Y) {s p} {i : t.idx} :
    (t.shot F (p : (t.film X).El s)).eval i = F (p.eval i) :=
  Hom.eval_block (legal_fun fun J _ _ => legal_auto X J) (legal_fun fun J _ _ => legal_auto Y J) (legal_fun fun J _ _ => legal_auto F J)
set_option synthInstance.maxSize 2048 in
theorem shot_comp (F : Hom X Y) (H : Hom Y Z) :
    t.shot (H.comp F) = (t.shot H).comp (t.shot F) := by apply Hom.ext; intro p; apply HX.Obj.El.pi_ext; intro i; simp
set_option synthInstance.maxSize 2048 in
@[simp] theorem shot_id (X : C.Obj) : t.shot (Hom.id X) = Hom.id _ := by apply Hom.ext; intro p; apply HX.Obj.El.pi_ext; intro i; simp
set_option synthInstance.maxSize 2048 in
@[simp] theorem shot_zero : t.shot (0 : Hom X Y) = 0 := by apply Hom.ext; intro p; apply HX.Obj.El.pi_ext; intro i; simp
set_option synthInstance.maxSize 2048 in
theorem shot_add (F H : Hom X Y) :
    t.shot (F + H) = t.shot F + t.shot H := by apply Hom.ext; intro p; apply HX.Obj.El.pi_ext; intro i; simp
set_option synthInstance.maxSize 2048 in
theorem shot_image (F : Hom X Y) (U : X.Sub) :
    (t.shot F).image (t.cell U) = t.cell (F.image U) :=
  Hom.image_block_pi (legal_fun fun J _ _ => legal_auto X J) (legal_fun fun J _ _ => legal_auto Y J) (legal_fun fun J _ _ => legal_auto F J) (legal_fun fun J _ _ => legal_auto U J)
set_option synthInstance.maxSize 2048 in
theorem shot_preimage (F : Hom X Y) (V : Y.Sub) :
    (t.shot F).preimage (t.cell V) = t.cell (F.preimage V) :=
  Hom.preimage_block_pi (legal_fun fun J _ _ => legal_auto X J) (legal_fun fun J _ _ => legal_auto Y J) (legal_fun fun J _ _ => legal_auto F J) (legal_fun fun J _ _ => legal_auto V J)
set_option synthInstance.maxSize 2048 in
theorem shot_ker (F : Hom X Y) :
    (t.shot F).ker = t.cell F.ker :=
  Hom.ker_block (legal_fun fun J _ _ => legal_auto X J) (legal_fun fun J _ _ => legal_auto Y J) (legal_fun fun J _ _ => legal_auto F J)
set_option synthInstance.maxSize 2048 in
theorem shot_range (F : Hom X Y) :
    (t.shot F).range = t.cell F.range :=
  Hom.range_block (legal_fun fun J _ _ => legal_auto X J) (legal_fun fun J _ _ => legal_auto Y J) (legal_fun fun J _ _ => legal_auto F J)
end Tune
namespace Portal
variable {a : Portal t X x} {b : Portal t Y y} {c : Portal t Z z}
variable {F : Hom X Y} {f : Hom x y} {U U' : X.Sub} {u u' : x.Sub}
variable {V : Y.Sub} {v : y.Sub}
set_option synthInstance.maxSize 2048 in
theorem Maps.comp {H g} (k : b.Maps c H g) (h : a.Maps b F f) :
    a.Maps c (H.comp F) (g.comp f) := by
  intro p; rw [Tune.shot_comp, Hom.comp_apply, k, h]; simp
set_option synthInstance.maxSize 2048 in
theorem id (a : Portal t X x) : a.Maps a (Hom.id _) (Hom.id _) := by intro; simp
set_option synthInstance.maxSize 2048 in
theorem zero (a : Portal t X x) (b : Portal t Y y) : a.Maps b 0 0 := by intro; simp
set_option synthInstance.maxSize 2048 in
theorem Maps.add {H g} (h : a.Maps b F f) (k : a.Maps b H g) :
    a.Maps b (F+H) (f+g) := by
  intro p; rw [Tune.shot_add, Hom.add_apply, map_add, h, k]; simp
set_option synthInstance.maxSize 2048 in
theorem Maps.neg (h : a.Maps b F f) : a.Maps b (-F) (-f) := by
  have e : t.shot (-F) = -t.shot F := by apply Hom.ext; intro p; apply HX.Obj.El.pi_ext; intro i; simp
  intro p; rw [e, Hom.neg_apply, map_neg, h]; simp
set_option synthInstance.maxSize 2048 in
theorem Maps.sub {H g} (h : a.Maps b F f) (k : a.Maps b H g) :
    a.Maps b (F-H) (f-g) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add k.neg
set_option synthInstance.maxSize 2048 in
theorem Maps.preimage (h : a.Maps b F f) (k : b.Matches V v) :
    a.Matches (F.preimage V) (f.preimage v) := by
  intro p; rw [← Tune.shot_preimage, Hom.mem_preimage, Hom.mem_preimage, k, h]
set_option synthInstance.maxSize 2048 in
theorem Maps.image (h : a.Maps b F f) (k : a.Matches U u) :
    b.Matches (F.image U) (f.image u) := by
  intro p
  rw [← Tune.shot_image, Hom.mem_image, Hom.mem_image]
  rw [a.view.surjective.exists]
  simp only [k _, ← h _, b.view.injective.eq_iff]
set_option synthInstance.maxSize 2048 in
theorem Maps.ker (h : a.Maps b F f) : a.Matches F.ker f.ker := h.preimage b.bot
set_option synthInstance.maxSize 2048 in
theorem Maps.range (h : a.Maps b F f) : b.Matches F.range f.range := h.image a.top
set_option synthInstance.maxSize 2048 in
theorem Matches.inf (h : a.Matches U u) (k : a.Matches U' u') :
    a.Matches (U ⊓ U') (u ⊓ u') := by
  have e : t.cell (U ⊓ U') = t.cell U ⊓ t.cell U' := by
    unfold Tune.cell; exact HX.Obj.Sub.pi_inf (legal_fun fun J _ _ => legal_auto X J) (legal_fun fun J _ _ => legal_auto U J) (legal_fun fun J _ _ => legal_auto U' J)
  intro p; rw [e, HX.Obj.Sub.mem_inf, HX.Obj.Sub.mem_inf, k, h]
set_option synthInstance.maxSize 2048 in
theorem dim (a : Portal t X x) : t.Span X.dim x.dim := by simpa using a.top.dim
end Portal
end OAI.NumberTheory.EllipticRank.Low
end
end
-- OAI.NumberTheory.EllipticRank.Low.Twin
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X Y Z : C.Obj} {x y z : D.Obj}
variable {t : Tune G L}
set_option synthInstance.maxSize 2048 in
theorem apply_hom {s} {f g : Hom X Y} (h : f = g) (p : X.El s) :
    f p = g p := by rw [h]
namespace Tune
variable (t)
set_option synthInstance.maxSize 2048 in
def splitShot (X Y : C.Obj) : Hom (t.film (HX.Obj.prod X Y)) (HX.Obj.prod (t.film X) (t.film Y)) :=
  (t.shot (Hom.fst X Y)).pair (t.shot (Hom.snd X Y))
set_option synthInstance.maxSize 2048 in
def joinShot (X Y : C.Obj) : Hom (HX.Obj.prod (t.film X) (t.film Y)) (t.film (HX.Obj.prod X Y)) :=
  (t.shot (Hom.inl X Y)).copair (t.shot (Hom.inr X Y))
set_option synthInstance.maxSize 2048 in
theorem split_join (X Y : C.Obj) :
    (t.splitShot X Y).comp (t.joinShot X Y) = Hom.id _ := by
  apply Hom.ext; intro p; apply HX.Obj.El.ext <;> apply HX.Obj.El.pi_ext <;> intro i <;> simp [splitShot,joinShot]
set_option synthInstance.maxSize 2048 in
theorem join_split (X Y : C.Obj) :
    (t.joinShot X Y).comp (t.splitShot X Y) = Hom.id _ := by
  apply Hom.ext; intro p; apply HX.Obj.El.pi_ext; intro i; apply HX.Obj.El.ext <;> simp [splitShot,joinShot]
end Tune
namespace Portal
variable (a : Portal t X x) (b : Portal t Y y)
set_option synthInstance.maxSize 2048 in
def prodView : (t.film (HX.Obj.prod X Y)).El t.obs ≃+ (HX.Obj.prod x y).El ⊤ where
  toFun p := (a.view (t.shot (Hom.fst X Y) p)).pair (b.view (t.shot (Hom.snd X Y) p))
  invFun p := t.joinShot X Y ((a.view.symm p.fst).pair (b.view.symm p.snd))
  left_inv p := by
    simpa [Tune.splitShot] using apply_hom (t.join_split X Y) p
  right_inv p := by
    have h := apply_hom (t.split_join X Y)
      ((a.view.symm p.fst).pair (b.view.symm p.snd))
    simp [Tune.splitShot, HX.Obj.El.ext_iff] at h ⊢
    simp [h]
  map_add' := by intros; apply HX.Obj.El.ext <;> simp
set_option synthInstance.maxSize 2048 in
theorem prodView_apply (p) :
    a.prodView b p = (a.view (t.shot (Hom.fst X Y) p)).pair (b.view (t.shot (Hom.snd X Y) p)) := rfl
set_option synthInstance.maxSize 2048 in
theorem prodView_inr (p) :
    a.prodView b (t.shot (Hom.inr X Y) p) = Hom.inr x y (b.view p) := by
  have l : (Hom.fst X Y).comp (Hom.inr X Y) = 0 := by apply Hom.ext; intro p; simp
  have r : (Hom.snd X Y).comp (Hom.inr X Y) = Hom.id _ := by apply Hom.ext; intro p; simp
  rw [prodView_apply, ← Hom.comp_apply, ← Tune.shot_comp, ← Hom.comp_apply,
    ← Tune.shot_comp, l, r]
  simp
set_option synthInstance.maxSize 2048 in
theorem dim_pair (U : (HX.Obj.prod X Y).Sub) :
    U.dim = ((Hom.inr X Y).preimage U).dim + ((Hom.fst X Y).image U).dim := by
  have p : (Hom.inr X Y).preimage U = U.vert := by apply HX.Obj.Sub.ext; intro p; simp
  have q : (Hom.fst X Y).image U = U.dom := by apply HX.Obj.Sub.ext; intro p; simp [HX.Obj.Sub.mem_relImage, HX.Obj.mem_hull, HX.Hom.mem_image, HX.Descends.mem_push, HX.Obj.Sub.mem_sup, HX.Zone.mem_sup, HX.Obj.Sub.mem_range, HX.Obj.Sub.mem_relPreimage, HX.Hom.mem_range, HX.Obj.Sub.mem_after, HX.Zone.mem_image, HX.Obj.Sub.mem_dom, HX.Obj.El.exists_pair]
  rw [p,q,U.dim_vert_add_dom]
set_option synthInstance.maxSize 2048 in
def prod : Portal t (HX.Obj.prod X Y) (HX.Obj.prod x y) where
  view := a.prodView b
  mass U u h := by
    rw [dim_pair U, dim_pair u]
    apply Tune.Span.add
    · apply b.mass
      intro p
      rw [← Tune.shot_preimage, Hom.mem_preimage, h, prodView_inr, Hom.mem_preimage]
    · apply a.mass
      intro p
      rw [← Tune.shot_image, Hom.mem_image, Hom.mem_image, (a.prodView b).surjective.exists]
      simp [h, prodView_apply]
set_option synthInstance.maxSize 2048 in
theorem prod_view_apply (p) :
    (a.prod b).view p =
     (a.view (t.shot (Hom.fst X Y) p)).pair (b.view (t.shot (Hom.snd X Y) p)) := rfl
set_option synthInstance.maxSize 2048 in
theorem fst : (a.prod b).Maps a (Hom.fst X Y) (Hom.fst x y) := by
  intro p; simp [prod_view_apply]
set_option synthInstance.maxSize 2048 in
theorem snd : (a.prod b).Maps b (Hom.snd X Y) (Hom.snd x y) := by
  intro p; simp [prod_view_apply]
end Portal
namespace Portal
variable {a : Portal t X x} {b : Portal t Y y} {c : Portal t Z z}
variable {F : Hom X Y} {f : Hom x y} {U U' : X.Sub} {u u' : x.Sub}
variable {V : Y.Sub} {v : y.Sub}
set_option synthInstance.maxSize 2048 in
theorem Maps.pair {H g} (h : a.Maps b F f) (k : a.Maps c H g) :
    a.Maps (b.prod c) (F.pair H) (f.pair g) := by
  have l : (Hom.fst Y Z).comp (F.pair H) = F := by apply Hom.ext; intro p; simp
  have r : (Hom.snd Y Z).comp (F.pair H) = H := by apply Hom.ext; intro p; simp
  intro p
  rw [prod_view_apply, ← Hom.comp_apply, ← Tune.shot_comp, ← Hom.comp_apply,
    ← Tune.shot_comp, l, r, h, k]
  simp
set_option synthInstance.maxSize 2048 in
theorem Maps.copair {H g} (h : a.Maps b F f) (k : c.Maps b H g) :
    (a.prod c).Maps b (F.copair H) (f.copair g) :=
  (h.comp (a.fst c)).add (k.comp (a.snd c))
set_option synthInstance.maxSize 2048 in
theorem Maps.prod {W w} {d : Portal t W w} {H g} (h : a.Maps b F f) (k : c.Maps d H g) :
    (a.prod c).Maps (b.prod d) (F.prod H) (f.prod g) :=
  (h.comp (a.fst c)).pair (k.comp (a.snd c))
set_option synthInstance.maxSize 2048 in
theorem Matches.prod (h : a.Matches U u) (k : b.Matches V v) :
    (a.prod b).Matches (U.prod V) (u.prod v) := by
  have e : U.prod V = (Hom.fst X Y).preimage U ⊓ (Hom.snd X Y).preimage V := by apply HX.Obj.Sub.ext; intro p; simp
  have d : u.prod v = (Hom.fst x y).preimage u ⊓ (Hom.snd x y).preimage v := by apply HX.Obj.Sub.ext; intro p; simp
  rw [e,d]
  exact ((a.fst b).preimage h).inf ((a.snd b).preimage k)
set_option synthInstance.maxSize 2048 in
theorem Matches.sup (h : a.Matches U u) (k : a.Matches U' u') :
    a.Matches (U ⊔ U') (u ⊔ u') := by
  have e : U ⊔ U' = (Hom.fst X X + Hom.snd X X).image (U.prod U') := by
    apply HX.Obj.Sub.ext; intro p; simp [HX.Obj.Sub.mem_relImage, HX.Obj.mem_hull, HX.Hom.mem_image, HX.Descends.mem_push, HX.Obj.Sub.mem_sup, HX.Zone.mem_sup, HX.Obj.Sub.mem_range, HX.Obj.Sub.mem_relPreimage, HX.Hom.mem_range, HX.Obj.Sub.mem_after, HX.Zone.mem_image, HX.Obj.Sub.mem_dom,HX.Obj.El.exists_pair, and_assoc, ← exists_and_left]
  have d : u ⊔ u' = (Hom.fst x x + Hom.snd x x).image (u.prod u') := by
    apply HX.Obj.Sub.ext; intro p; simp [HX.Obj.Sub.mem_relImage, HX.Obj.mem_hull, HX.Hom.mem_image, HX.Descends.mem_push, HX.Obj.Sub.mem_sup, HX.Zone.mem_sup, HX.Obj.Sub.mem_range, HX.Obj.Sub.mem_relPreimage, HX.Hom.mem_range, HX.Obj.Sub.mem_after, HX.Zone.mem_image, HX.Obj.Sub.mem_dom,HX.Obj.El.exists_pair, and_assoc, ← exists_and_left]
  rw [e,d]
  exact ((a.fst a).add (a.snd a)).image (h.prod k)
set_option synthInstance.maxSize 2048 in
theorem graph_range (F : Hom X Y) :
    F.graph = ((Hom.id _).pair F).range := by apply HX.Obj.Sub.ext; intro p; simp [HX.Obj.Sub.mem_relImage, HX.Obj.mem_hull, HX.Hom.mem_image, HX.Descends.mem_push, HX.Obj.Sub.mem_sup, HX.Zone.mem_sup, HX.Obj.Sub.mem_range, HX.Obj.Sub.mem_relPreimage, HX.Hom.mem_range, HX.Obj.Sub.mem_after, HX.Zone.mem_image, HX.Obj.Sub.mem_dom,HX.Obj.El.ext_iff]
set_option synthInstance.maxSize 2048 in
theorem Maps.graph (h : a.Maps b F f) :
    (a.prod b).Matches F.graph f.graph := by
  rw [graph_range,graph_range]
  exact (a.id.pair h).range
set_option synthInstance.maxSize 2048 in
theorem Matches.graph_pin {v : (HX.Obj.prod x y).Sub} (h : (a.prod b).Matches F.graph v)
    (q : (HX.Obj.prod x y).El ⊤) :
    v.contains q ↔ ∃ p, (a.view p).pair (b.view (t.shot F p)) = q := by
  obtain ⟨r,rfl⟩ := (a.prod b).view.surjective q
  rw [← h, graph_range, ← Tune.shot_range, Hom.mem_range]
  refine exists_congr fun p => ?_
  rw [← (a.prod b).view.injective.eq_iff]
  have s : (Hom.fst X Y).comp ((Hom.id X).pair F) = Hom.id _ := by apply Hom.ext; intro p; simp
  have t' : (Hom.snd X Y).comp ((Hom.id X).pair F) = F := by apply Hom.ext; intro p; simp
  rw [prod_view_apply, ← Hom.comp_apply, ← Tune.shot_comp, s, ← Hom.comp_apply,
    ← Tune.shot_comp, t', Tune.shot_id, Hom.id_apply]
set_option synthInstance.maxSize 2048 in
theorem Matches.is_graph {v : (HX.Obj.prod x y).Sub} (h : (a.prod b).Matches F.graph v) :
    v.IsGraph ⊤ where
  total := by
    intro p; obtain ⟨p,rfl⟩ := a.view.surjective p
    exact ⟨_, (h.graph_pin _).mpr ⟨p,rfl⟩⟩
  single := by
    intro p; obtain ⟨p,rfl⟩ := a.view.surjective p
    simp [h.graph_pin]
set_option synthInstance.maxSize 2048 in
theorem Matches.maps (h : (a.prod b).Matches F.graph f.graph) :
    a.Maps b F f := by
  intro p
  have m : f.graph.contains ((a.view p).pair (b.view (t.shot F p))) :=
    (h.graph_pin _).mpr ⟨p,rfl⟩
  symm
  simpa using m
end Portal
end OAI.NumberTheory.EllipticRank.Low
end
end
-- OAI.NumberTheory.EllipticRank.Low.Frames
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X Y Z : C.Obj} {x y z : D.Obj}
variable {t : Tune G L}
namespace Tune
set_option synthInstance.maxSize 2048 in
theorem shot_mono (t : Tune G L) {F : Hom X Y} (h : F.Injective) :
    (t.shot F).Injective := by
  rw [← Hom.ker_eq_bot_iff, t.shot_ker, h.ker]
  simp [cell]
set_option synthInstance.maxSize 2048 in
theorem shot_epi (t : Tune G L) {F : Hom X Y} (h : F.Surjective) :
    (t.shot F).Surjective := by
  rw [← Hom.range_eq_top_iff, t.shot_range, h.range]
  unfold cell; exact HX.Obj.Sub.pi_top (legal_fun fun J _ _ => legal_auto Y J)
end Tune
namespace Portal
variable {a : Portal t X x} {b : Portal t Y y} {c : Portal t Z z}
variable {F : Hom X Y} {f : Hom x y} {U U' : X.Sub} {u u' : x.Sub}
variable {V : Y.Sub} {v : y.Sub}
set_option synthInstance.maxSize 2048 in
theorem Maps.mono (h : a.Maps b F f) (k : F.Injective) : f.Injective :=
  Hom.ker_eq_bot_iff.mp (h.ker.eq a.bot k.ker)
set_option synthInstance.maxSize 2048 in
theorem Maps.epi (h : a.Maps b F f) (k : F.Surjective) : f.Surjective :=
  Hom.range_eq_top_iff.mp (h.range.eq b.top k.range)
set_option synthInstance.maxSize 2048 in
theorem Maps.bij (h : a.Maps b F f) (k : F.Bijective) : f.Bijective :=
  ⟨h.mono k.1, h.epi k.2⟩
set_option synthInstance.maxSize 2048 in
theorem Maps.cancel_mono {H : Hom Z X} {g : Hom z x}
    (k : c.Maps b (F.comp H) (f.comp g)) (h : a.Maps b F f) (m : F.Injective) :
    c.Maps a H g := by
  intro p
  apply h.mono m
  rw [← h, ← Hom.comp_apply, ← Tune.shot_comp, k]
  simp
set_option synthInstance.maxSize 2048 in
theorem Maps.cancel_epi {H : Hom Y Z} {g : Hom y z}
    (k : a.Maps c (H.comp F) (g.comp f)) (h : a.Maps b F f) (m : F.Surjective) :
    b.Maps c H g := by
  intro p
  obtain ⟨p,rfl⟩ := t.shot_epi m p
  rw [← Hom.comp_apply, ← Tune.shot_comp, k, h]; simp
set_option synthInstance.maxSize 2048 in
theorem exists_left (m : F.Injective) (n : f.Injective)
    (h : b.Matches F.range f.range) :
    ∃ a, Maps a b F f := by
  have s := t.shot_mono m
  have ex (p) : ∃ q, b.view (t.shot F p) = f q := by
    simpa [eq_comm, ← t.shot_range, s.eq_iff, HX.Obj.Sub.mem_relImage, HX.Obj.mem_hull, HX.Hom.mem_image, HX.Descends.mem_push, HX.Obj.Sub.mem_sup, HX.Zone.mem_sup, HX.Obj.Sub.mem_range, HX.Obj.Sub.mem_relPreimage, HX.Hom.mem_range, HX.Obj.Sub.mem_after, HX.Zone.mem_image, HX.Obj.Sub.mem_dom] using h (t.shot F p)
  choose g hg using ex
  have inj : Function.Injective g := by
    intro p q e
    apply s
    apply b.view.injective; rw [hg,hg,e]
  have sur : Function.Surjective g := by
    intro q
    have r := (h (b.view.symm (f q))).mpr (by simp [HX.Obj.Sub.mem_relImage, HX.Obj.mem_hull, HX.Hom.mem_image, HX.Descends.mem_push, HX.Obj.Sub.mem_sup, HX.Zone.mem_sup, HX.Obj.Sub.mem_range, HX.Obj.Sub.mem_relPreimage, HX.Hom.mem_range, HX.Obj.Sub.mem_after, HX.Zone.mem_image, HX.Obj.Sub.mem_dom])
    rw [← t.shot_range, Hom.mem_range] at r
    obtain ⟨p,hp⟩ := r
    refine ⟨p, n ?_⟩
    rw [← hg, hp]; simp
  have add (p q) : g (p+q) = g p + g q := by
    apply n
    simp [← hg]
  let e : _ ≃+ _ := ⟨Equiv.ofBijective g ⟨inj,sur⟩, add⟩
  refine ⟨⟨e,?_⟩,hg⟩
  intro U u k
  rw [← m.dim_image, ← n.dim_image]
  apply b.mass
  intro p
  rw [← t.shot_image, Hom.mem_image, Hom.mem_image, e.surjective.exists]
  have R (p) : b.view (t.shot F p) = f (e p) := hg p
  simp only [k, ← R, b.view.injective.eq_iff]
set_option synthInstance.maxSize 2048 in
theorem dim_epi (m : F.Surjective) (V : Y.Sub) :
    V.dim = (F.preimage V).dim - F.ker.dim := by
  have k : F.ker ≤ F.preimage V := by intro s p h; simp [Hom.mem_ker.mp h]
  have e := F.dim_inf_ker_add_image (F.preimage V)
  rw [inf_eq_right.mpr k, m.image_preimage] at e
  rw [← e]; abel
set_option synthInstance.maxSize 2048 in
theorem exists_right (m : F.Surjective) (n : f.Surjective)
    (h : a.Matches F.ker f.ker) :
    ∃ b, Maps a b F f := by
  have s := t.shot_epi m
  choose lift sec using show ∀ q : (t.film Y).El t.obs, ∃ p, t.shot F p = q from fun q => s q
  have eqn (p q) : t.shot F p = t.shot F q ↔ f (a.view p) = f (a.view q) := by
    simpa [← t.shot_ker, sub_eq_zero] using h (p-q)
  let g q := f (a.view (lift q))
  have hg (p) : g (t.shot F p) = f (a.view p) := (eqn _ p).mp (sec _)
  have inj : Function.Injective g := by
    intro p q e
    simpa [sec] using (eqn _ _).mpr e
  have sur : Function.Surjective g := by
    intro q
    obtain ⟨q,rfl⟩ := n q
    obtain ⟨p,rfl⟩ := a.view.surjective q
    exact ⟨_,hg p⟩
  have add (p q) : g (p+q) = g p + g q := by
    obtain ⟨p,rfl⟩ := s p
    obtain ⟨q,rfl⟩ := s q
    rw [← Hom.apply_add, hg, hg, hg]; simp
  let e : _ ≃+ _ := ⟨Equiv.ofBijective g ⟨inj,sur⟩, add⟩
  refine ⟨⟨e,?_⟩,hg⟩
  intro V v k
  rw [dim_epi m, dim_epi n]
  refine Tune.Span.sub (a.mass _ _ ?_) h.dim
  intro p
  have hg' : e (t.shot F p) = f (a.view p) := hg p
  rw [← t.shot_preimage, Hom.mem_preimage, k, hg', Hom.mem_preimage]
set_option synthInstance.maxSize 2048 in
theorem Matches.exists_obj (h : a.Matches U u) :
    ∃ c, Maps c a U.inc u.inc :=
  exists_left U.inc_injective u.inc_injective (by simpa using h)
set_option synthInstance.maxSize 2048 in
theorem Matches.exists_quo (h : a.Matches U u) :
    ∃ c, Maps a c U.proj u.proj :=
  exists_right U.proj_surjective u.proj_surjective (by simpa using h)
set_option synthInstance.maxSize 2048 in
def Matches.obj (h : a.Matches U u) : Portal t U.obj u.obj := h.exists_obj.choose
set_option synthInstance.maxSize 2048 in
def Matches.quo (h : a.Matches U u) : Portal t U.quo u.quo := h.exists_quo.choose
set_option synthInstance.maxSize 2048 in
theorem Matches.inc (h : a.Matches U u) : h.obj.Maps a U.inc u.inc := h.exists_obj.choose_spec
set_option synthInstance.maxSize 2048 in
theorem Matches.proj (h : a.Matches U u) : a.Maps h.quo U.proj u.proj := h.exists_quo.choose_spec
set_option synthInstance.maxSize 2048 in
theorem Maps.subMap (h : a.Maps b F f) (s : a.Matches U u) (r : b.Matches V v) (H h') :
    s.obj.Maps r.obj (F.subMap U V H) (f.subMap u v h') := by
  refine Maps.cancel_mono ?_ r.inc V.inc_injective
  rw [show V.inc.comp _ = F.comp U.inc by apply Hom.ext; intro p; simp,
      show v.inc.comp _ = f.comp u.inc by apply Hom.ext; intro p; simp]
  exact h.comp s.inc
set_option synthInstance.maxSize 2048 in
theorem Maps.quoMap (h : a.Maps b F f) (s : a.Matches U u) (r : b.Matches V v) (H h') :
    s.quo.Maps r.quo (F.quoMap U V H) (f.quoMap u v h') := by
  refine Maps.cancel_epi ?_ s.proj U.proj_surjective
  rw [show Hom.comp _ U.proj = V.proj.comp F by apply Hom.ext; intro p; simp,
      show Hom.comp _ u.proj = v.proj.comp f by apply Hom.ext; intro p; simp]
  exact r.proj.comp h
end Portal
end OAI.NumberTheory.EllipticRank.Low
end
end
-- OAI.NumberTheory.EllipticRank.Low.Render
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
open OAI.NumberTheory.RankCircuits.Square
set_option synthInstance.maxSize 2048 in
structure Scope (p : Params) where
  L : Scale
  le : L ≤ p.G
  bigger : p.h < L
set_option synthInstance.maxSize 2048 in
abbrev Scope.drop {p} (r : Scope p) : Params :=
  { p with
    G := r.L
    sharp_ge := le_trans r.le p.sharp_ge
    gaps := by
      rcases p.gaps with ⟨a,b,c,d,e,_⟩
      exact ⟨a,b,c,d,e,r.bigger⟩
    fits := ⟨p.fits.log_dg,p.fits.rd,p.fits.kit,p.fits.ram⟩ }
set_option synthInstance.maxSize 2048 in
structure KitParts (p : Params) where
  engine : Motor p
  paper : Liner true ⟨p, engine⟩
  ink : Printing ⟨⟨p,engine⟩,paper⟩
set_option synthInstance.maxSize 2048 in
abbrev KitParts.out {p} (b : KitParts p) : Plates true :=
  ⟨⟨⟨p,b.engine⟩,b.paper⟩,b.ink⟩
section
variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X Y Z : C.Obj} {x y z : D.Obj}
variable {t : Tune G L}
variable [C.Rolls] [D.Rolls]
set_option synthInstance.maxSize 2048 in
structure Portal.Gentle (a : Portal t X x) : Prop where
  roll {U u T l} : a.Matches U u → t.Fix T l → a.Matches (U.roll T) (u.roll l)
  back {U u T l} : a.Matches U u → t.Fix T l → a.Matches (U.back T) (u.back l)
end
set_option synthInstance.maxSize 2048 in
structure Render (z : Plates false) (r : Scope z.toParams) (b : KitParts r.drop) where
  tune : Tune z.G r.L
  unit : tune.unit = z.unit
  one : b.out.unit = 1
  V (x) : Portal tune (z.V x) (b.out.V x)
  V₂ (x p) : Portal tune (z.V₂ x p) (b.out.V₂ x p)
  gentle_V₂ (x p) : (V₂ x p).Gentle
  Vy (x p) : Portal tune (z.Vy x p) (b.out.Vy x p)
  gentle_Vy (x p) : (Vy x p).Gentle
  Y₂ (s p) : Portal tune (z.Y₂ s p) (b.out.Y₂ s p)
  gentle_Y₂ (s p) : (Y₂ s p).Gentle
  Y (s p m) : Portal tune (z.Y s p m) (b.out.Y s p m)
  gentle_Y (s p m) : (Y s p m).Gentle
  Lens (s t p) : Portal tune (z.Lens s t p) (b.out.Lens s t p)
  gentle_Lens (s t p) : (Lens s t p).Gentle
  tray (s p q m) : (Y₂ s p).Matches (z.tray s p q m) (b.out.tray s p q m)
  film (x p) : (V₂ x p).Matches (z.film x p) (b.out.film x p)
  cost (s p m) : tune.Span (z.cost s p m) (b.out.cost s p m)
  permit : z.permit = b.out.permit
  vx (x y A) : (V x).Maps (V y) (z.vx x y A) (b.out.vx x y A)
  vy (p x y A) : (Vy x p).Maps (Vy y p) (z.vy p x y A) (b.out.vy p x y A)
  vy₂ (p x y A) : (V₂ x p).Maps (V₂ y p) (z.vy₂ p x y A) (b.out.vy₂ p x y A)
  ev (s x) : (V x).Maps (V s.mu) (z.ev s x) (b.out.ev s x)
  br (s A) : (V s.mu).Maps (V s.mu) (z.br s A) (b.out.br s A)
  res (s t) : (V s.mu).Maps (V t.mu) (z.res s t) (b.out.res s t)
  rad (s a) : (V s.mu).Maps (V s.mu) (z.rad s a) (b.out.rad s a)
  ey (s p x) : (Vy x p).Maps (Y s p .canon) (z.ey s p x) (b.out.ey s p x)
  resY (s t p m) : (Y s p m).Maps (Y t p m) (z.resY s t p m) (b.out.resY s t p m)
  radY (s p m a) : (Y s p m).Maps (Y s p m) (z.radY s p m a) (b.out.radY s p m a)
  fly (s p m n A) : (Y s p m).Maps (Y s p n) (z.fly s p m n A) (b.out.fly s p m n A)
  ey₂ (s p x) : (V₂ x p).Maps (Y₂ s p) (z.ey₂ s p x) (b.out.ey₂ s p x)
  ver₂ (s p A) : (Y₂ s p).Maps (Y₂ s p) (z.ver₂ s p A) (b.out.ver₂ s p A)
  res₂ (s t p) : (Y₂ s p).Maps (Y₂ t p) (z.res₂ s t p) (b.out.res₂ s t p)
  pour (s p q m) : ((tray s p q m).obj).Maps (Y s p m) (z.pour s p q m) (b.out.pour s p q m)
  lo (s t p) : (Y s p .canon).Maps (Lens s t p) (z.lo s t p) (b.out.lo s t p)
  hi (s t p) : (Y t p .canon).Maps (Lens s t p) (z.hi s t p) (b.out.hi s t p)
  focus (s t s' t' p) : (Lens s t p).Maps (Lens s' t' p) (z.focus s t s' t' p) (b.out.focus s t s' t' p)
  beam (s t p A B) : (Lens s t p).Maps (Lens s t p) (z.beam s t p A B) (b.out.beam s t p A B)
  cut (p x y) : (Vy x p).Maps (Vy y p) (z.cut p x y) (b.out.cut p x y)
  arc (p x a b') : (Vy x p).Maps (Vy x p) (z.arc p x a b') (b.out.arc p x a b')
  slice (x p) : ((film x p).obj).Maps (Vy x p) (z.slice x p) (b.out.slice x p)
  double (x p) {U u} : (V x).Matches U u →
    (V₂ x p).Matches (z.onDouble p U) (b.out.onDouble p u)
  red_pair (x y p) {U u} : ((V x).prod (V y)).Matches U u →
    ((V₂ x p).prod (V₂ y p)).Matches
      ((HX.Obj.prod (z.V₂ x p) (z.V₂ y p)).hull (z.red₂ p U.zone))
      ((HX.Obj.prod (b.out.V₂ x p) (b.out.V₂ y p)).hull (b.out.red₂ p u.zone))
end OAI.NumberTheory.EllipticRank.Low
end
end
