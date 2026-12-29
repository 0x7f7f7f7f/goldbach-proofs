import Mathlib
import Conjectures.LanglandsBridges.ResidualOutsideOrders.Proof
import Conjectures.LanglandsBridges.ResidualOutsideOrders.Slice

/- Pair -/
section
namespace LiuAOutside.Outside
variable {L : Type} [CommRing L] {a f : R}
set_option maxHeartbeats 1500000 in
theorem rank_factor (_ha : D a a=1) (u : Lˣ) :
    rt a (u:L) = rt (-a) (-↑u⁻¹:L) * repG (-a) u⁻¹ * rt (-a) (-↑u⁻¹:L) := by
  rw [repG,inv_inv,neg_neg,← mul_assoc,← mul_assoc,rt_mul,neg_add_cancel,rt_zero,one_mul,
    mul_assoc,rt_mul,add_neg_cancel,rt_zero,mul_one]
set_option maxHeartbeats 1500000 in
theorem repW (ha : D a a=1) (i : Fin 8) (hi : a i=1) (u : Lˣ) :
    repG (-a) u⁻¹ = repG (-a) 1 * twist u⁻¹ a := by
  have hn : D (-a) (-a)=1 := by rw [Dneg,ha]
  have he : repG (-a) u⁻¹ = twist u (dualRoot i) * (repG (-a) 1 * twist u⁻¹ (dualRoot i)) := by
    apply Equiv.ext;intro v;apply Subtype.ext
    rw [prod_apply,prod_apply,repG_apply _ hn,twist_apply,W_apply _ hn,twist_apply]
    have he' (z : Lˣ) : diagAct (dualRoot i) z = scale i z := by
      funext w;simp [diagAct,scale,Hsymm (dualRoot i),dual_eval]
    rw [he',he']
    simpa only [Function.comp_apply,Pi.neg_apply,hi,zpow_neg,zpow_one] using
      (congrFun (scale_weyl i (-a) u) v.val).symm
  rw [he,W_twist _ _ hn,W_twist _ _ hn,← twist_negi,← mul_assoc,← twist_add,
    refl_negaxis,refl_negaxis,refl_self _ ha,← twist_negi,neg_neg,reflR,dual_eval,hi,one_smul,
    ← sub_eq_add_neg,sub_sub_cancel]
set_option maxHeartbeats 1500000 in
theorem W_cross (h3 : (3:L)=0) (ha : D a a=1) (hf : D f f=1)
    (hd : D (f-a) (f-a)=1) (z : L) :
    rt f z * repG (-a) 1 = repG (-a) 1 * rt (f-a) (z*(-eps L (-a) f)) := by
  have hn : D (-a) (-a)=1 := by rw [Dneg,ha]
  have he : f-a- -a=f := by abel
  have hpair : H (-a) (f-a)=1 := by
    have h := diff (f-a) (-a);rw [he,hf,hn,hd] at h;rw [Hsymm];omega
  obtain ⟨u,hu⟩ := weyl_image (K:=L) _ _ hn hd
  rw [reflR,hpair,one_smul,he] at hu
  have eq := congrFun (congrArg Prod.snd hu) f
  have hp := (pair_action _ _ hn hd (by rw [he,hf]) (rootVec L (f-a))).2
  rw [he] at hp
  change (weyl _ _).2 f = _ at eq
  rw [hp] at eq
  have hv : -eps L (-a) f = (u:L) := by simpa [rootVec] using eq
  have hv' : weyl (-a) (rootVec L (f-a)) = -eps L (-a) f • rootVec L f := by rw [hv,hu]
  apply Equiv.ext;intro v;apply Subtype.ext
  rw [prod_apply,prod_apply,rt_apply _ hf,W_apply _ hn,W_apply _ hn,rt_apply _ hd,
    (weyl_morph h3 _ hn).transport h3 _ _ hd hf _ hv' _ _ v.property]
  unfold eps;split <;> simp
variable {k : Type} [Field k]
set_option maxHeartbeats 1500000 in
theorem eps_integral (a b : R) : integral (eps (K k) a b) := by
  unfold eps;split;exact integral_one;exact integral_one.neg
set_option maxHeartbeats 1500000 in
theorem cpt_WJ (k : Type) [Field k] (ha : D a a=1) (hj : InJ a) :
    Cpt (repG a (1:(K k)ˣ)) := by
  rw [repG,inv_one,Units.val_one]
  exact ((Built.single ha ⟨hj,integral_one⟩ : Cpt (rt a (1:K k))).mul
    (.single (by rw [Dneg,ha]) ⟨hj.minus,integral_one⟩)).mul (.single ha ⟨hj,integral_one⟩)
set_option maxHeartbeats 1500000 in
theorem twist_negative {P : R → Prop} {n : G (K k)} (hn : gen P n) (a : R) (u : (K k)ˣ) :
    ∃ q, gen P q ∧ n * twist u a=twist u a*q := by
  induction hn with
  | one => exact ⟨1,.one,by simp⟩
  | more _ b z hb hj ih =>
    obtain ⟨q,hq,he⟩ := ih
    refine ⟨_,hq.more b (z*↑(u ^ H a b)⁻¹) hb hj,?_⟩
    rw [mul_assoc,he,← mul_assoc,← mul_assoc (twist u a),twist_rt,mul_assoc z,Units.inv_mul,mul_one]
set_option maxHeartbeats 1500000 in
theorem first_pivot (h3 : (3:K k)=0) (ha : D a a=1) (hf : D f f=1)
    (hd : D (f-a) (f-a)=1) (hj : InJ a) (hk : InJ (f-a)) (i : Fin 8) (hi : a i=1)
    (u : (K k)ˣ) (hu : exactOrd (u:K k) (-2)) (w : K k) (hw : exactOrd w (-1)) :
    ∃ x t, Cpt x ∧ exactOrd t (-1) ∧
      rt f w * rt a (u:K k) = x * rt (f-a) t * twist u⁻¹ a * rt (-a) (-↑u⁻¹:K k) := by
  have hn : D (-a) (-a)=1 := by rw [Dneg,ha]
  have hv : exactOrd (↑u⁻¹:K k) 2 := by rw [Units.val_inv_eq_inv_val];simpa using hu.inv
  have hop : f ≠ - -a := by intro e;rw [neg_neg] at e;rw [e,sub_self,zeroD] at hd;omega
  have hs := rt_swap h3 _ _ hn hf hop (↑u⁻¹) w
  rw [show -a+f=f-a by abel,ite_eq_left hd] at hs
  have hz : integral (w*((↑u⁻¹:K k)*eps (K k) (-a) f)) := by
    rw [← mul_assoc];exact ((hw.mul hv).int_iff.mpr (by decide)).mul (eps_integral _ _)
  have hx := ((Built.single hn ⟨hj.minus,(hv.int_iff.mpr (by decide)).neg⟩ :
    Cpt (rt (-a) (-↑u⁻¹:K k))).mul (.single hd ⟨hk,hz⟩)).mul (cpt_WJ k hn hj.minus)
  refine ⟨_,w*(-eps (K k) (-a) f),hx,?_,?_⟩
  · unfold eps;split
    · obtain ⟨v,hv',he⟩ := hw
      exact ⟨-v,hv'.neg,by rw [he,map_neg,mul_neg,mul_one,mul_neg]⟩
    simpa
  apply mul_left_cancel (a:=rt (-a) (↑u⁻¹:K k))
  rw [← mul_assoc,hs,rank_factor ha u]
  simp only [← mul_assoc]
  rw [mul_assoc _ (rt (-a) (↑u⁻¹:K k)),rt_mul,add_neg_cancel,rt_zero,mul_one,
    one_mul,repW ha i hi]
  simp only [mul_assoc]
  rw [← mul_assoc (rt f w),W_cross h3 ha hf hd,mul_assoc]
end LiuAOutside.Outside
end

/- Duo -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {a f : R}
set_option maxHeartbeats 1600000 in
structure Duo (a f : R) : Prop where
  ha : D a a=1
  hf : D f f=1
  hd : D (f-a) (f-a)=1
  hj : InJ a
  hk : InJ (f-a)
  hi : ∃ i, a i=1
  hi' : ∃ i, (f-a) i=1
  hp : 0<ht a
  hp' : 0<ht (f-a)
set_option maxHeartbeats 1600000 in
theorem second_pivot (ha : D a a=1) (hj : InJ a) (i : Fin 8) (hi : a i=1)
    (z : K k) (hz : exactOrd z (-1)) :
    ∃ x, ∃ u : (K k)ˣ, Cpt x ∧ exactOrd (↑u:K k) 1 ∧ rt a z=x*twist u a*rt (-a) (-↑u:K k) := by
  let v := Units.mk0 z hz.ne
  have hv : exactOrd (↑v⁻¹:K k) 1 := by rw [Units.val_inv_eq_inv_val];simpa [v] using hz.inv
  have hn : D (-a) (-a)=1 := by rw [Dneg,ha]
  refine ⟨_,v⁻¹,(Built.single hn ⟨hj.minus,(hv.int_iff.mpr (by decide)).neg⟩ :
    Cpt (rt (-a) (-↑v⁻¹:K k))).mul (cpt_WJ k hn hj.minus),hv,?_⟩
  rw [← show (v:K k)=z from rfl,rank_factor ha v,repW ha i hi,← mul_assoc]
set_option maxHeartbeats 1600000 in
theorem duo_pivot (h3 : (3:K k)=0) (h : Duo a f) (z w : K k)
    (hz : exactOrd z (-2)) (hw : exactOrd w (-1)) :
    ∃ x, ∃ u v : (K k)ˣ, ∃ n, Cpt x ∧ exactOrd (↑u:K k) 1 ∧ exactOrd (↑v:K k) 2 ∧
    gen (fun r => r= -(f-a) ∨ r= -a) n ∧
    rt f w * rt a z=x*twist u (f-a)*twist v a*n := by
  obtain ⟨i,hi⟩ := h.hi
  obtain ⟨j,hj⟩ := h.hi'
  let t := Units.mk0 z hz.ne
  obtain ⟨x,r,hx,hr,he⟩ := first_pivot h3 h.ha h.hf h.hd h.hj h.hk i hi t hz w hw
  obtain ⟨y,u,hy,hu,ey⟩ := second_pivot h.hd h.hk j hj r hr
  have hv : exactOrd (↑t⁻¹:K k) 2 := by rw [Units.val_inv_eq_inv_val];simpa [t] using hz.inv
  have hn : gen (fun r => r= -(f-a) ∨ r= -a) (rt (-(f-a)) (-↑u:K k)) :=
    .single (by rw [Dneg,h.hd]) (.inl rfl)
  obtain ⟨q,hq,eq⟩ := twist_negative hn a t⁻¹
  refine ⟨_,u,t⁻¹,q*rt (-a) (-↑t⁻¹:K k),hx.mul hy,hu,hv,hq.mul (.single (by rw [Dneg,h.ha]) (.inr rfl)),?_⟩
  rw [← show (t:K k)=z from rfl,he,ey]
  simp only [mul_assoc]
  rw [← mul_assoc (rt (-(f-a)) _),eq,mul_assoc]
end LiuAOutside.Outside
end

/- Val -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {g x n : G (K k)} {m l : R}
set_option maxHeartbeats 1300000 in
theorem exactOrd.zp {u : (K k)ˣ} {r : ℤ} (hu : exactOrd (↑u:K k) r) (d : ℤ) :
    exactOrd (↑(u ^ d):K k) (d*r) := by
  have hn (j : ℕ) : exactOrd (↑(u ^ j):K k) ((j:ℤ)*r) := by
    induction j with
    | zero => simpa using (ord_one (k:=k))
    | succ j ih =>
      rw [pow_succ,Units.val_mul,Nat.cast_succ,add_mul,one_mul]
      exact ih.mul hu
  by_cases hd : 0≤d
  · rw [← Int.toNat_of_nonneg hd,zpow_natCast];exact hn _
  have h : d= -((-d).toNat:ℤ) := by omega
  rw [h,zpow_neg,zpow_natCast,Units.val_inv_eq_inv_val,neg_mul]
  exact (hn _).inv
set_option maxHeartbeats 1300000 in
structure Diag (g : G (K k)) (m : R) : Prop where
  cart : ∀ v, (g v).val.1=v.val.1
  roots : ∀ b, ∃ z, exactOrd z (H b m) ∧ ∀ v, (g v).val.2 b=z*v.val.2 b
  pull : ∀ P : R → Prop, ∀ n : G (K k), gen P n → ∃ q, gen P q ∧ n*g=g*q
set_option maxHeartbeats 1300000 in
theorem Diag.mul (hg : Diag g m) (hx : Diag x l) : Diag (g*x) (m+l) where
  cart v := by rw [prod_apply,hg.cart,hx.cart]
  roots b := by
    obtain ⟨u,hu,eu⟩ := hg.roots b;obtain ⟨v,hv,ev⟩ := hx.roots b
    rw [Hsum];exact ⟨_,hu.mul hv,fun w => by rw [prod_apply,eu,ev,mul_assoc]⟩
  pull P n hn := by
    obtain ⟨q,hq,eq⟩ := hg.pull P n hn
    obtain ⟨r,hr,er⟩ := hx.pull P q hq
    exact ⟨_,hr,by rw [← mul_assoc,eq,mul_assoc,er,mul_assoc]⟩
set_option maxHeartbeats 1300000 in
theorem diag_twist (a : R) {u : (K k)ˣ} {r : ℤ} (hu : exactOrd (↑u:K k) r) :
    Diag (twist u a) (r • a) where
  cart v := rfl
  roots b := by
    rw [Hsmul,mul_comm,Hsymm b a];exact ⟨_,hu.zp _,fun _ => rfl⟩
  pull _ _ hn := twist_negative hn a u
set_option maxHeartbeats 1300000 in
theorem diag_T (k : Type) [Field k] (l : R) : Diag (T k l) l where
  cart v := rfl
  roots b := by
    rw [Hsymm];exact ⟨_,ord_power _,fun v => by rw [T,twist_apply];simp only [diagAct,su_val]⟩
  pull _ _ hn := twist_negative hn l _
set_option maxHeartbeats 1300000 in
abbrev NegG (n : G (K k)) := gen (fun a => ht a<0) n
set_option maxHeartbeats 1300000 in
def Iwa (g : G (K k)) (m : R) :=
  ∃ x t n, Cpt x ∧ Diag t m ∧ NegG n ∧ g=x*t*n
set_option maxHeartbeats 1300000 in
theorem Iwa.left (hg : Iwa g m) (hx : Cpt x) : Iwa (x*g) m := by
  obtain ⟨y,t,q,hy,ht,hq,he⟩ := hg
  exact ⟨_,_,_,hx.mul hy,ht,hq,by rw [he,← mul_assoc,← mul_assoc]⟩
set_option maxHeartbeats 1300000 in
theorem Iwa.right (hg : Iwa g m) (hn : NegG n) : Iwa (g*n) m := by
  obtain ⟨y,t,q,hy,ht,hq,he⟩ := hg
  exact ⟨_,_,_,hy,ht,hq.mul hn,by rw [he,mul_assoc]⟩
set_option maxHeartbeats 1300000 in
theorem Iwa.diag (hg : Iwa g m) (hx : Diag x l) : Iwa (g*x) (m+l) := by
  obtain ⟨y,t,q,hy,ht,hq,he⟩ := hg
  obtain ⟨r,hr,er⟩ := hx.pull _ _ hq
  exact ⟨_,_,_,hy,ht.mul hx,hr,by rw [he,mul_assoc,er,← mul_assoc,← mul_assoc]⟩
end LiuAOutside.Outside
end

/- Orth -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {a f b e' : R}
set_option maxHeartbeats 1800000 in
def Ortho (a f b e' : R) := H a b=0 ∧ H a e'=0 ∧ H (f-a) b=0 ∧ H (f-a) e'=0
set_option maxHeartbeats 1800000 in
theorem rt_orth (h3 : (3:K k)=0) (a b : R) (ha : D a a=1) (hb : D b b=1)
    (hh : H a b=0) (x y : K k) : Commute (rt a x) (rt b y) := by
  have hn : b ≠ -a := by intro h;rw [h,Hneg,H,ha] at hh;omega
  have hs : D (a+b) (a+b)≠1 := by rw [plus,ha,hb,hh];decide
  show rt a x * rt b y = _
  rw [rt_swap h3 _ _ ha hb hn,ite_eq_right hs,one_mul]
set_option maxHeartbeats 1800000 in
theorem twist_orth (a b : R) (hh : H a b=0) (u : (K k)ˣ) (z : K k) :
    Commute (twist u a) (rt b z) := by
  show twist u a * rt b z = _
  rw [twist_rt,hh,zpow_zero,Units.val_one,mul_one]
set_option maxHeartbeats 1800000 in
theorem duo_data (h3 : (3:K k)=0) (h : Duo a f) (z w : K k)
    (hz : exactOrd z (-2)) (hw : exactOrd w (-1)) :
    ∃ x t n, Cpt x ∧ Diag t (a+f) ∧ NegG n ∧ rt f w * rt a z=x*t*n ∧
    ∀ r y, D r r=1 → H a r=0 → H (f-a) r=0 → Commute (t*n) (rt r y) := by
  obtain ⟨x,u,v,n,hx,hu,hv,hn,he⟩ := duo_pivot h3 h z w hz hw
  have ht := (diag_twist (f-a) hu).mul (diag_twist a hv)
  rw [one_smul,two_smul,show f-a+(a+a)=a+f by abel] at ht
  have hneg : NegG n := by
    apply hn.mono;intro r _ _ hr
    change r= -(f-a) ∨ r= -a at hr
    rcases hr with rfl|rfl
    · rw [ht_neg];exact neg_neg_of_pos h.hp'
    · rw [ht_neg];exact neg_neg_of_pos h.hp
  refine ⟨_,_,_,hx,ht,hneg,by rw [he,mul_assoc x],?_⟩
  intro r y hr har hfr
  apply Commute.mul_left ((twist_orth _ _ hfr u y).mul_left (twist_orth _ _ har v y))
  clear he hneg
  induction hn with
  | one => exact Commute.one_left _
  | more _ c z hc hj ih =>
    apply Commute.mul_left _ ih
    apply rt_orth h3 _ _ hc hr
    rcases hj with h'|h'
    · rw [h',Hsymm,Hneg,Hsymm,hfr,neg_zero]
    rw [h',Hsymm,Hneg,Hsymm,har,neg_zero]
set_option maxHeartbeats 1800000 in
theorem orth_iwa (h3 : (3:K k)=0) (h : Duo a f) (h' : Duo b e') (ho : Ortho a f b e')
    (z w r s : K k) (hz : exactOrd z (-2)) (hw : exactOrd w (-1))
    (hr : exactOrd r (-2)) (hs : exactOrd s (-1)) :
    Iwa (rt f w * rt a z * (rt e' s * rt b r)) (b+e'+(a+f)) := by
  obtain ⟨x,t,n,hx,ht,hn,he,hh⟩ := duo_data h3 h z w hz hw
  obtain ⟨x',t',n',hx',ht',hn',he',_⟩ := duo_data h3 h' r s hr hs
  have hi : Iwa (rt e' s * rt b r) (b+e') := ⟨_,_,_,hx',ht',hn',he'⟩
  obtain ⟨h1,h2,h3',h4⟩ := ho
  have hc := (hh _ s h'.hf h2 h4).mul_right (hh _ r h'.ha h1 h3')
  rw [he,mul_assoc x,mul_assoc x,hc.eq,← mul_assoc (rt e' s * rt b r)]
  exact ((hi.diag ht).right hn).left hx
end LiuAOutside.Outside
end

/- Collect -/
section
namespace LiuAOutside.Outside
variable {L : Type} [CommRing L]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
def ra : R := ![1,0,1,0,1,1,0,0]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
def rb : R := ![1,0,1,1,1,0,0,0]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
def rc : R := ![1,1,0,0,1,1,0,0]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
def rd : R := ![1,1,1,0,1,0,0,0]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
def re : R := ![1,1,1,1,0,0,0,0]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
def rf : R := ![2,1,1,1,2,1,0,0]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
def rg : R := ![2,1,2,1,1,1,0,0]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
theorem swap_clean (h3 : (3:L)=0) (a b : R) (ha : D a a=1) (hb : D b b=1)
    (hn : b ≠ -a) (hs : D (a+b) (a+b)≠1) (x y : L) (q : G L) :
    rt a x*(rt b y*q) = rt b y*(rt a x*q) := by
  rw [← mul_assoc,rt_swap h3 _ _ ha hb hn,ite_eq_right hs,one_mul,mul_assoc]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
theorem swap_new (h3 : (3:L)=0) (a b c : R) (ha : D a a=1) (hb : D b b=1)
    (hn : b ≠ -a) (hs : D c c=1) (he : a+b=c) (hd : D a b % 2=0)
    (x y : L) (q : G L) :
    rt a x*(rt b y*q) = rt c (y*x)*(rt b y*(rt a x*q)) := by
  rw [← mul_assoc,rt_swap h3 _ _ ha hb hn,he,ite_eq_left hs,eps,ite_eq_left hd,mul_one]
  simp only [mul_assoc]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
theorem fuse (a : R) (x y : L) (q : G L) :
    rt a x*(rt a y*q) = rt a (x+y)*q := by rw [← mul_assoc,rt_mul]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
theorem collect3 (h3 : (3:L)=0) (a b c d e f g : L) :
    rt rg g*(rt rf f*(rt re e*(rt rd d*(rt rc c*(rt rb b*(rt ra a*(1))))))) =
    rt ra a*(rt rc c*(rt rd d*(rt rg (g+a*e)*(rt re e*(rt rf f*(rt rb b*(1))))))) := by
  rw [swap_clean h3 rb ra (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rc ra (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rd ra (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_new h3 re ra rg (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide) (by funext i;fin_cases i <;> decide) (by decide),
    swap_clean h3 rf rg (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    fuse rg,
    swap_clean h3 rf ra (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rg ra (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rd rc (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 re rc (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rf rc (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rg rc (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 re rd (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rf rd (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rg rd (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rf re (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide)]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
theorem collect5 (h3 : (3:L)=0) (a b c d e f g : L) :
    rt rg g*(rt rf f*(rt re e*(rt rd d*(rt rc c*(rt rb b*(rt ra a*(1))))))) =
    rt rb b*(rt rd d*(rt re e*(rt rf (f+b*c)*(rt rc c*(rt rg g*(rt ra a*(1))))))) := by
  rw [swap_new h3 rc rb rf (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide) (by funext i;fin_cases i <;> decide) (by decide),
    swap_clean h3 rd rf (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 re rf (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    fuse rf,
    swap_clean h3 rd rb (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 re rb (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rf rb (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rg rb (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 re rd (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rf rd (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rg rd (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rf re (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rg re (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rg rf (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide),
    swap_clean h3 rg rc (by decide) (by decide) (by intro he;have := congrFun he 0;revert this;decide) (by decide)]
end LiuAOutside.Outside
end

/- Arc -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
noncomputable def arc (u : K k) := wordG (cube.map (letter u))
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem arc_eq (u : K k) :
    arc u=rt rg (-(u^2))*(rt rf (-(u^2))*(rt re (-u)*(rt rd u*(rt rc (-u)*(rt rb u*(rt ra u*1)))))) := by
  simp only [arc,wordG,cube,List.map_cons,List.foldl_cons,List.map_nil,List.foldl_nil,letter,val,
    Int.cast_neg,Int.cast_one,neg_one_mul,one_mul,pow_one]
  rfl
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem arc3 (h3 : (3:K k)=0) (u : K k) :
    arc u=rt ra u*(rt rc (-u)*(rt rd u*(rt rg (u^2)*(rt re (-u)*(rt rf (-(u^2))*(rt rb u*1)))))) := by
  rw [arc_eq,collect3 h3,show -(u^2)+u*(-u)=u^2 by linear_combination -u^2*h3]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem arc5 (h3 : (3:K k)=0) (u : K k) :
    arc u=rt rb u*(rt rd u*(rt re (-u)*(rt rf (u^2)*(rt rc (-u)*(rt rg (-(u^2))*(rt ra u*1)))))) := by
  rw [arc_eq,collect5 h3,show -(u^2)+u*(-u)=u^2 by linear_combination -u^2*h3]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Shape (l : R) (j : Fin 8) := ∀ b, InJ b → H b l = b j
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Flat (l : R) := ∀ b, InJ b → H b l=0
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem possibilities {l : R} (hl : Domin l) (ht : H θ l≤1) : Flat l ∨ Shape l 3 ∨ Shape l 5 := by
  rw [← label_eq hl (by unfold InJ;decide : InJ θ)] at ht
  simp [wtZ,Fin.sum_univ_eight,θ] at ht
  have he (b : R) (hj : InJ b) :
      H b l=b 3*(label l 3:ℤ)+b 5*(label l 5:ℤ) := by
    rw [← label_eq hl hj]
    have h0 : label l 0=0 := by omega
    have h1 : label l 1=0 := by omega
    have h2 : label l 2=0 := by omega
    have h4 : label l 4=0 := by omega
    simp [wtZ,Fin.sum_univ_eight,h0,h1,h2,h4,hj.1,hj.2]
  by_cases h3 : label l 3=1
  · have h5 : label l 5=0 := by omega
    exact Or.inr (.inl (fun b hj => by simp [he b hj,h3,h5]))
  have h3' : label l 3=0 := by omega
  by_cases h5 : label l 5=1
  · exact Or.inr (.inr (fun b hj => by simp [he b hj,h3',h5]))
  have h5' : label l 5=0 := by omega
  exact Or.inl (fun b hj => by simp [he b hj,h3',h5'])
end LiuAOutside.Outside
end

/- Shift -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {g : G (K k)} {l m : R} {u : K k}
set_option maxHeartbeats 1600000 in
def tri (l : R) : R := (-3:ℤ) • l
set_option maxHeartbeats 1600000 in
noncomputable def adj (l a : R) (u : K k) := u*s k ^ (-3*H a l)
set_option maxHeartbeats 1600000 in
theorem shift_head (l a : R) (u : K k) (g : G (K k)) :
    T k (tri l)*(rt a u*g)=rt a (adj l a u)*(T k (tri l)*g) := by
  rw [← mul_assoc,T_rt,tri,Hsmul,mul_assoc];rfl
set_option maxHeartbeats 1600000 in
theorem ord_neg {x : K k} {d : ℤ} (h : exactOrd x d) : exactOrd (-x) d := by
  obtain ⟨v,hv,rfl⟩ := h
  exact ⟨-v,hv.neg,by rw [map_neg,mul_neg]⟩
set_option maxHeartbeats 1600000 in
theorem ord_sq (h : exactOrd u 1) : exactOrd (u^2) 2 := by
  rw [pow_two];exact h.mul h
set_option maxHeartbeats 1600000 in
theorem adj_ord {d t : ℤ} (hu : exactOrd u d) (a : R) (h : d+ -3*H a l=t) :
    exactOrd (adj l a u) t := by rw [← h];exact hu.mul (ord_power _)
set_option maxHeartbeats 1600000 in
theorem adj_cpt {d : ℤ} (hu : exactOrd u d) (hd : 0≤d) (a : R) (ha : D a a=1)
    (hj : InJ a) (h : H a l=0) : Cpt (rt a (adj l a u)) := by
  simp only [adj,h,mul_zero,zpow_zero,mul_one]
  exact .single ha ⟨hj,hu.int_iff.mpr hd⟩
set_option maxHeartbeats 1600000 in
theorem iwa_T (k : Type) [Field k] (l : R) : Iwa (T k l) l :=
  ⟨1,_,1,.one,diag_T k l,.one,by simp⟩
end LiuAOutside.Outside
end

/- Iwa -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {l : R} {u : K k}
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem duo_eg : Duo re rg := by
  refine ⟨by decide,by decide,by decide,?_,?_,⟨0,by decide⟩,⟨0,by decide⟩,?_,?_⟩
  · unfold InJ;decide
  · unfold InJ;decide
  · simp +decide [ht,Fin.sum_univ_eight,re]
  · simp +decide [ht,Fin.sum_univ_eight,re,rg]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem duo_bf : Duo rb rf := by
  refine ⟨by decide,by decide,by decide,?_,?_,⟨0,by decide⟩,⟨0,by decide⟩,?_,?_⟩
  · unfold InJ;decide
  · unfold InJ;decide
  · simp +decide [ht,Fin.sum_univ_eight,rb]
  · simp +decide [ht,Fin.sum_univ_eight,rb,rf]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem duo_cf : Duo rc rf := by
  refine ⟨by decide,by decide,by decide,?_,?_,⟨0,by decide⟩,⟨0,by decide⟩,?_,?_⟩
  · unfold InJ;decide
  · unfold InJ;decide
  · simp +decide [ht,Fin.sum_univ_eight,rc]
  · simp +decide [ht,Fin.sum_univ_eight,rc,rf]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem duo_ag : Duo ra rg := by
  refine ⟨by decide,by decide,by decide,?_,?_,⟨0,by decide⟩,⟨0,by decide⟩,?_,?_⟩
  · unfold InJ;decide
  · unfold InJ;decide
  · simp +decide [ht,Fin.sum_univ_eight,ra]
  · simp +decide [ht,Fin.sum_univ_eight,ra,rg]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem iwa0 (h3 : (3:K k)=0) (hl : Flat l) (hu : exactOrd u 1) :
    Iwa (T k (tri l)*arc u) (tri l) := by
  rw [arc_eq,shift_head,shift_head,shift_head,shift_head,shift_head,shift_head,shift_head,mul_one]
  apply Iwa.left _ (adj_cpt (ord_neg (ord_sq hu)) (by decide) rg (by decide) (by unfold InJ;decide)
    (by rw [hl _ (by unfold InJ;decide)]))
  apply Iwa.left _ (adj_cpt (ord_neg (ord_sq hu)) (by decide) rf (by decide) (by unfold InJ;decide)
    (by rw [hl _ (by unfold InJ;decide)]))
  apply Iwa.left _ (adj_cpt (ord_neg hu) (by decide) re (by decide) (by unfold InJ;decide)
    (by rw [hl _ (by unfold InJ;decide)]))
  apply Iwa.left _ (adj_cpt hu (by decide) rd (by decide) (by unfold InJ;decide)
    (by rw [hl _ (by unfold InJ;decide)]))
  apply Iwa.left _ (adj_cpt (ord_neg hu) (by decide) rc (by decide) (by unfold InJ;decide)
    (by rw [hl _ (by unfold InJ;decide)]))
  apply Iwa.left _ (adj_cpt hu (by decide) rb (by decide) (by unfold InJ;decide)
    (by rw [hl _ (by unfold InJ;decide)]))
  apply Iwa.left _ (adj_cpt hu (by decide) ra (by decide) (by unfold InJ;decide)
    (by rw [hl _ (by unfold InJ;decide)]))
  exact iwa_T k (tri l)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem iwa3 (h3 : (3:K k)=0) (hl : Shape l 3) (hu : exactOrd u 1) :
    Iwa (T k (tri l)*arc u) (rb+rf+(re+rg)+tri l) := by
  rw [arc3 h3,shift_head,shift_head,shift_head,shift_head,shift_head,shift_head,shift_head,mul_one]
  apply Iwa.left _ (adj_cpt hu (by decide) ra (by decide) (by unfold InJ;decide)
    (by rw [hl _ (by unfold InJ;decide)];rfl))
  apply Iwa.left _ (adj_cpt (ord_neg hu) (by decide) rc (by decide) (by unfold InJ;decide)
    (by rw [hl _ (by unfold InJ;decide)];rfl))
  apply Iwa.left _ (adj_cpt hu (by decide) rd (by decide) (by unfold InJ;decide)
    (by rw [hl _ (by unfold InJ;decide)];rfl))
  have ho : Ortho re rg rb rf := by unfold Ortho;decide
  have hi := orth_iwa h3 duo_eg duo_bf ho
    (adj l re (-u))
    (adj l rg (u^2))
    (adj l rb u)
    (adj l rf (-(u^2)))
    (adj_ord (ord_neg hu) _ (by rw [hl _ (by unfold InJ;decide)];decide))
    (adj_ord (ord_sq hu) _ (by rw [hl _ (by unfold InJ;decide)];decide))
    (adj_ord hu _ (by rw [hl _ (by unfold InJ;decide)];decide))
    (adj_ord (ord_neg (ord_sq hu)) _ (by rw [hl _ (by unfold InJ;decide)];decide))
  simpa only [mul_assoc] using hi.diag (diag_T k (tri l))
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem iwa5 (h3 : (3:K k)=0) (hl : Shape l 5) (hu : exactOrd u 1) :
    Iwa (T k (tri l)*arc u) (ra+rg+(rc+rf)+tri l) := by
  rw [arc5 h3,shift_head,shift_head,shift_head,shift_head,shift_head,shift_head,shift_head,mul_one]
  apply Iwa.left _ (adj_cpt hu (by decide) rb (by decide) (by unfold InJ;decide)
    (by rw [hl _ (by unfold InJ;decide)];rfl))
  apply Iwa.left _ (adj_cpt hu (by decide) rd (by decide) (by unfold InJ;decide)
    (by rw [hl _ (by unfold InJ;decide)];rfl))
  apply Iwa.left _ (adj_cpt (ord_neg hu) (by decide) re (by decide) (by unfold InJ;decide)
    (by rw [hl _ (by unfold InJ;decide)];rfl))
  have ho : Ortho rc rf ra rg := by unfold Ortho;decide
  have hi := orth_iwa h3 duo_cf duo_ag ho
    (adj l rc (-u))
    (adj l rf (u^2))
    (adj l ra u)
    (adj l rg (-(u^2)))
    (adj_ord (ord_neg hu) _ (by rw [hl _ (by unfold InJ;decide)];decide))
    (adj_ord (ord_sq hu) _ (by rw [hl _ (by unfold InJ;decide)];decide))
    (adj_ord hu _ (by rw [hl _ (by unfold InJ;decide)];decide))
    (adj_ord (ord_neg (ord_sq hu)) _ (by rw [hl _ (by unfold InJ;decide)];decide))
  simpa only [mul_assoc] using hi.diag (diag_T k (tri l))
end LiuAOutside.Outside
end

/- Extreme -/
section
namespace LiuAOutside.Outside
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def weight14 : R := fun i => ((roots.filter (fun b => b 3 == -2)).map (fun b => b i)).sum
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem fourteen : (roots.filter (fun b => b 3 == -2)).length=14 ∧
    weight14= (-7:ℤ) • dualRoot 3 := by
  constructor
  · decide +kernel
  funext i;fin_cases i <;> decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def lowest : R := -![6,3,4,2,5,4,3,2]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def nextLow : R := -![6,3,4,2,5,4,3,1]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem lowest_id : lowest= -dualRoot 7 ∧ lowest+nextLow= -dualRoot 6 := by
  constructor <;> funext i <;> fin_cases i <;> decide
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def Extreme (l m : R) :=
  H lowest m=3*l 7 ∧ H (lowest+nextLow) m=3*l 6 ∧ H weight14 m=14*l 6
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem extreme_iff (l m : R) : Extreme l m ↔
    m 7= -3*l 7 ∧ m 6= -3*l 6 ∧ m 3= -2*l 6 := by
  rw [Extreme,lowest_id.2,lowest_id.1,fourteen.2,Hsymm _ m,Hsymm _ m,Hsymm _ m,
    Hneg,Hneg,Hsmul,dual_eval,dual_eval,dual_eval]
  omega
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def inside : R := ![6,3,5,4,4,2,0,0]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem inside_id : inside=(3:ℤ) • dualRoot 3 - (2:ℤ) • dualRoot 6 := by
  funext i;fin_cases i <;> decide
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem inside_eval (m : R) : H inside m=3*m 3-2*m 6 := by
  rw [inside_id,Hsymm,Hsub,Hsmul,Hsmul,dual_eval,dual_eval]
variable {k : Type} [Field k] {l : R} {u : K k}
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem arc_extreme (h3 : (3:K k)=0) (hl : Domin l) (ht : H θ l≤1) (hu : exactOrd u 1) :
    ∃ m, Iwa (T k (tri l)*arc u) m ∧ Extreme l m := by
  rcases possibilities hl ht with h|h|h
  · refine ⟨_,iwa0 h3 h hu,?_⟩
    have he := h inside (by unfold InJ;decide)
    rw [inside_eval] at he
    rw [extreme_iff];simp [tri];omega
  · refine ⟨_,iwa3 h3 h hu,?_⟩
    have he := h inside (by unfold InJ;decide)
    rw [inside_eval,show inside 3=4 by rfl] at he
    rw [extreme_iff];simp [tri,rb,rf,re,rg];omega
  · refine ⟨_,iwa5 h3 h hu,?_⟩
    have he := h inside (by unfold InJ;decide)
    rw [inside_eval,show inside 5=2 by rfl] at he
    rw [extreme_iff];simp [tri,ra,rg,rc,rf];omega
end LiuAOutside.Outside
end

/- Weights -/
section
namespace LiuAOutside.Outside
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
def orders (l : R) (i : Fin 8) := if i=6 then 2*l 6-3*l 7 else if i=7 then 6*l 7-3*l 6 else (0:ℤ)
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
def Outer (l : R) := 0≤l 7 ∧ 3*l 7≤2*l 6 ∧ l 6≤2*l 7
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem linear_pair (b m : R) : H b m=∑ i, b i*H (e i) m := by
  simp +decide [H,D,e,Fin.sum_univ_eight];ring
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem inside_zero (m : R) (hn : ∀ i, InJ (e i) → H (e i) m≤0) (he : H inside m=0) :
    ∀ i : Fin 8, i<6 → H (e i) m=0 := by
  rw [linear_pair] at he
  simp [Fin.sum_univ_eight,inside] at he
  have h0 := hn 0 (by unfold InJ;decide)
  have h1 := hn 1 (by unfold InJ;decide)
  have h2 := hn 2 (by unfold InJ;decide)
  have h3 := hn 3 (by unfold InJ;decide)
  have h4 := hn 4 (by unfold InJ;decide)
  have h5 := hn 5 (by unfold InJ;decide)
  intro i hi;fin_cases i <;> simp at hi ⊢ <;> omega
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem pair_weights (l m : R) (he : Extreme l m) (hn : ∀ i, H (-e i) m≥0) :
    Outer l ∧ ∀ i, H (-e i) m=orders l i := by
  obtain ⟨h7,h6,h3⟩ := (extreme_iff _ _).mp he
  have hz := inside_zero m (fun i _ => by have := hn i;rw [Hsymm,Hneg,Hsymm] at this;omega)
    (by rw [inside_eval];omega)
  have hp (j : Fin 8) : m j=dualRoot j 6*H (e 6) m + dualRoot j 7*H (e 7) m := by
    have h := linear_pair (dualRoot j) m
    rw [Hsymm,dual_eval] at h
    simpa [Fin.sum_univ_eight,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide),
      hz 3 (by decide),hz 4 (by decide),hz 5 (by decide)] using h
  have hh6 := hp 6;have hh7 := hp 7
  simp [dualRoot] at hh6 hh7
  have ha := hn 6;have hb := hn 7
  rw [Hsymm,Hneg,Hsymm] at ha hb
  constructor
  · unfold Outer;omega
  intro i;rw [Hsymm,Hneg,Hsymm]
  by_cases hi : i<6
  · rw [hz i hi,orders,ite_eq_right (by omega : i≠6),ite_eq_right (by omega : i≠7),neg_zero]
  have hh : i=6 ∨ i=7 := by omega
  rcases hh with rfl|rfl <;> simp [orders] <;> omega
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem zero_iff {l : R} (hl : Domin l) (ht : H θ l≤1) (ho : Outer l) :
    l 6=0 ↔ l=0 := by
  refine ⟨fun h6 => ?_,by rintro rfl;rfl⟩
  unfold Outer at ho
  have h7 : l 7=0 := by omega
  have hf : Flat l := by
    rcases possibilities hl ht with h|h|h
    · exact h
    · have he := h inside (by unfold InJ;decide)
      rw [inside_eval,show inside 3=4 by rfl] at he;omega
    have he := h inside (by unfold InJ;decide)
    rw [inside_eval,show inside 5=2 by rfl] at he;omega
  have he : H l l=0 := hf l ⟨h6,h7⟩
  by_contra h
  have := dpos l h
  unfold H at he;omega
end LiuAOutside.Outside
end

/- Field -/
section
namespace LiuAOutside.Outside
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1300000 in
noncomputable def extRing (k : Type) [Field k] : O k →+* K k :=
  (inc k).comp (expand 3 (by decide)).toRingHom
set_option maxHeartbeats 1300000 in
theorem extRing_eq (v : O k) : extRing k v=extS v := (ext_eq v).symm
set_option maxHeartbeats 1300000 in
theorem extRing_inj : Function.Injective (extRing k) := by
  intro a b h
  by_contra hn
  have hh := (ord_ext (sub_ne_zero.mpr hn)).ne
  rw [← extRing_eq,map_sub,h,sub_self] at hh;exact hh rfl
set_option maxHeartbeats 1300000 in
noncomputable def up (k : Type) [Field k] : K k →+* K k := IsFractionRing.lift extRing_inj
set_option maxHeartbeats 1300000 in
theorem up_inc (a : O k) : up k (inc k a)=extS a := by
  rw [← extRing_eq];exact IsFractionRing.lift_algebraMap extRing_inj a
set_option maxHeartbeats 1300000 in
theorem up_s : up k (s k)=s k ^ (3:ℤ) := by
  rw [s,up_inc,ext_eq,expand_X,map_pow];rfl
set_option maxHeartbeats 1300000 in
theorem up_ord {x : K k} {d : ℤ} (h : exactOrd x d) : exactOrd (up k x) (3*d) := by
  obtain ⟨u,hu,rfl⟩ := h
  refine ⟨expand 3 (by decide) u,hu.map (expand 3 (by decide)),?_⟩
  rw [map_mul,map_zpow₀,up_s,up_inc,ext_eq,zpow_mul]
set_option maxHeartbeats 1300000 in
theorem up_int (x : K k) : integral (up k x) ↔ integral x := by
  by_cases h : x=0
  · rw [h,map_zero]
  obtain ⟨d,hd⟩ := ord_exists h
  rw [(up_ord hd).int_iff,hd.int_iff];omega
set_option maxHeartbeats 1300000 in
noncomputable def liftUp (v : ValidV (K k)) : ValidV (K k) :=
  ⟨transfer (up k) v.val,transfer_supp _ _ v.property⟩
set_option maxHeartbeats 1300000 in
theorem up_whole (v : ValidV (K k)) : whole (liftUp v).val ↔ whole v.val := by
  simp only [whole,liftUp,transfer,up_int]
set_option maxHeartbeats 1300000 in
theorem up_T (l : R) (v : ValidV (K k)) :
    liftUp (T k (-l) v)=T k (tri l) (liftUp v) := by
  apply Subtype.ext
  change transfer (up k) (diagAct (-l) (su k) v.val) = diagAct (tri l) (su k) (transfer (up k) v.val)
  apply Prod.ext
  · rfl
  funext b
  simp only [transfer,diagAct,su_val,map_mul,map_zpow₀,up_s,← zpow_mul,tri,Hsymm (-l),
    Hsymm ((-3:ℤ) • l),Hneg,Hsmul]
  rw [mul_neg,neg_mul]
set_option maxHeartbeats 1300000 in
theorem up_rt (a : R) (ha : D a a=1) (z : K k) (v : ValidV (K k)) :
    liftUp (rt a z v)=rt a (up k z) (liftUp v) := by
  apply Subtype.ext
  change transfer _ (rt a z v).val = _
  rw [rt_apply _ ha,rt_apply _ ha,trans_step];rfl
set_option maxHeartbeats 1300000 in
theorem up_gen {P : R → K k → Prop} {g : G (K k)} (hg : Built P g)
    (hp : ∀ a z, P a z → P a (up k z)) :
    ∃ q, Built P q ∧ ∀ v, liftUp (g v)=q (liftUp v) := by
  induction hg with
  | one => exact ⟨1,.one,fun _ => rfl⟩
  | more _ a z ha hz ih =>
    obtain ⟨q,hq,he⟩ := ih
    exact ⟨_,hq.more a _ ha (hp a z hz),fun v => by rw [prod_apply,up_rt _ ha,he,prod_apply]⟩
end LiuAOutside.Outside
end

/- Out -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {g n : G (K k)}
set_option maxHeartbeats 1500000 in
def outR (a : R) := a 6≤0 ∧ a 7≤0 ∧ ¬InJ a
set_option maxHeartbeats 1500000 in
theorem out_neg {a : R} (ha : D a a=1) (h : outR a) : ht a<0 := by
  rcases lt_or_gt_of_ne (height_ne _ ha) with hh|hh
  · exact hh
  have hs := sign a ha hh
  exact False.elim (h.2.2 ⟨le_antisymm h.1 (hs 6),le_antisymm h.2.1 (hs 7)⟩)
set_option maxHeartbeats 1500000 in
theorem out_push (h3 : (3:K k)=0) (hg : gen InJ g) (hn : gen outR n) :
    ∃ q, gen outR q ∧ n*g=g*q := by
  induction hg generalizing n with
  | one => exact ⟨_,hn,by simp⟩
  | more r a z ha hj ih =>
    have hop : ∀ b, D b b=1 → outR b → b ≠ -a := by
      intro b _ hb e;subst b;exact hb.2.2 hj.minus
    have hadd : ∀ b, D b b=1 → outR b → D (a+b) (a+b)=1 → outR (a+b) := by
      intro b _ hb _
      simpa only [outR,InJ,Pi.add_apply,hj.1,hj.2,zero_add] using hb
    obtain ⟨q,hq,eq⟩ := push_letter h3 hn ha (-z) hop hadd
    rw [← rt_inv,inv_mul_eq_iff_eq_mul,← mul_assoc] at eq
    obtain ⟨t,ht,et⟩ := ih hq
    refine ⟨_,ht,?_⟩
    rw [eq,mul_assoc (rt a z*q),inv_mul_cancel_left,mul_assoc,et,mul_assoc]
set_option maxHeartbeats 1500000 in
theorem neg_split (h3 : (3:K k)=0) (hg : NegG g) :
    ∃ r n, gen (low 1) r ∧ gen outR n ∧ g=r*n := by
  induction hg with
  | one => exact ⟨1,1,.one,.one,by simp⟩
  | more _ a z ha hh ih =>
    obtain ⟨r,n,hr,hn,he⟩ := ih
    change ht a<0 at hh
    by_cases hj : InJ a
    · exact ⟨_,_,hr.more a z ha ⟨hj,by omega⟩,hn,by rw [he,mul_assoc]⟩
    have hs := sign (-a) (by rw [Dneg,ha]) (by rw [ht_neg];omega)
    have ho : outR a := ⟨by simpa using hs 6,by simpa using hs 7,hj⟩
    obtain ⟨q,hq,eq⟩ := out_push h3 (hr.mono (fun _ _ _ h => h.1)) (Built.single (z:=z) ha ho)
    exact ⟨_,_,hr,hq.mul hn,by rw [he,← mul_assoc,eq,mul_assoc]⟩
set_option maxHeartbeats 1500000 in
theorem part_rad (hn : gen outR n) (v : ValidV (K k)) (hv : cone v.val) :
    cone (n v).val ∧ part (n v).val=part v.val := by
  induction hn with
  | one => exact ⟨hv,rfl⟩
  | @more q _ a z ha ho ih =>
    rw [prod_apply,rt_apply _ ha]
    have h : a 6≤0 ∧ a 7≤0 := ⟨ho.1,ho.2.1⟩
    exact ⟨cone_step ih.1 _ h _,(part_out ih.1 (q v).property _ h ho.2.2 _).trans ih.2⟩
set_option maxHeartbeats 1500000 in
theorem part_levi (hg : gen (low 1) g) (v w : ValidV (K k)) (he : part v.val=part w.val) :
    part (g v).val=part (g w).val := by
  induction hg with
  | one => exact he
  | more _ a z ha hj ih =>
    rw [prod_apply,prod_apply,rt_apply _ ha,rt_apply _ ha,part_step _ _ hj.1,part_step _ _ hj.1,ih]
end LiuAOutside.Outside
end

/- Join -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {g n : G (K k)}
set_option maxHeartbeats 1900000 in
noncomputable def base (k : Type) [Field k] : ValidV (K k) :=
  ⟨(0,datum 0),datum_support _⟩
set_option maxHeartbeats 1900000 in
theorem part_T (l : R) (v : ValidV (K k)) :
    part (T k l v).val=diagAct l (su k) (part v.val) := by
  rw [T,twist_apply];apply Prod.ext
  · rfl
  funext b;simp only [part,diagAct];split <;> simp
set_option maxHeartbeats 1900000 in
theorem start_cone (c : O k) : cone (start c).val := by
  change cone (transfer _ _)
  rw [transfer_initial];exact cone_initial _
set_option maxHeartbeats 1900000 in
theorem arc_gen (u : K k) : gen InJ (arc u) := by
  rw [arc_eq]
  repeat' first | apply Built.more | exact Built.one | unfold InJ;decide | decide
set_option maxHeartbeats 1900000 in
theorem start_arc [IsAlgClosed k] [CharP k 3] (h3 : (3:K k)=0)
    (c : O k) (hc : c.order=1) :
    ∃ u : K k, exactOrd u 1 ∧ liftUp (start c)=arc u (base k) := by
  obtain ⟨u,hu,he⟩ := cleared c hc
  have hz : u≠0 := by intro h;rw [h,PowerSeries.order_zero] at hu;exact ENat.top_ne_natCast 1 hu
  refine ⟨inc k u,by simpa [hu] using ord_inc hz,?_⟩
  apply Subtype.ext
  change transfer (up k) (transfer (inc k) (0,datum c))=_
  rw [transfer_initial,transfer_initial,up_inc,arc,wordG_apply _ (cube_conjugate _ h3).1]
  exact he.symm
set_option maxHeartbeats 1900000 in
theorem assembled [IsAlgClosed k] [CharP k 3] (h3 : (3:K k)=0) (c : O k) (hc : c.order=1)
    (l : R) (hg : NegG g) (h : whole ((T k (-l)*g) (start c)).val) :
    Domin l ∧ H θ l≤1 ∧ ∃ m, ∃ x t n : G (K k), Extreme l m ∧ Cpt x ∧ Diag t m ∧ NegG n ∧
    liftUp ((T k (-l)*g) (start c))=(x*t*n) (base k) := by
  obtain ⟨r,p,hr,hp,rfl⟩ := neg_split h3 hg
  have hJ := whole_j h
  rw [prod_apply,prod_apply,Jwhole,part_T,part_levi hr _ _ (part_rad hp _ (start_cone c)).2,
    ← part_T,← prod_apply] at hJ
  obtain ⟨hl,ht,q,hq,he⟩ := levi_normal h3 c hc hr hJ
  obtain ⟨y,hy,ey⟩ := up_gen hq (fun _ _ hz => ⟨hz.1,(up_int _).mpr hz.2⟩)
  obtain ⟨s,hs,es⟩ := up_gen hp (fun _ _ hz => hz)
  obtain ⟨u,hu,eu⟩ := start_arc h3 c hc
  obtain ⟨d,hd,ed⟩ := out_push h3 (arc_gen u) hs
  obtain ⟨m,hi,hm⟩ := arc_extreme h3 hl ht hu
  obtain ⟨x,t,n,hx,ht',hn,en⟩ := (hi.right (hd.mono (fun _ _ h₁ h₂ => out_neg h₁ h₂))).left hy
  refine ⟨hl,ht,m,x,t,n,hm,hx,ht',hn,?_⟩
  rw [← mul_assoc,he,prod_apply,prod_apply,ey,up_T,es,eu,← prod_apply s,ed,← en]
  simp only [prod_apply]
end LiuAOutside.Outside
end

/- Motion -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k]
set_option maxHeartbeats 1600000 in
theorem ev_cut (z : k) (v : List LiuAOutside.T) (a b : R) (hh : ht a ≤ ht b) :
    ev z (v.filter fun p => ht a ≤ ht p.1) b=ev z v b := by
  induction v with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : ht a ≤ ht p.1
    · simp [h,ev,ih]
    have he : p.1 ≠ b := by intro e;rw [e] at h;exact h hh
    simp [h,ev,ih,term,he]
set_option maxHeartbeats 1600000 in
theorem slice_move [IsAlgClosed k] [CharP k 3] (a : R) (ha : D a a=1) (hh : ht a< -1) (z : k) :
    ∃ w : List (R × k), legal w ∧ (∀ p ∈ w, ht p.1<0) ∧
    ∀ b, ht a≤ht b → (w.foldl step (0,datum (0:k))).2 b=datum 0 b+(if a=b then z else 0) := by
  obtain ⟨w,d,hw⟩ := certificate a ha hh
  simp only [Cert,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hw
  obtain ⟨⟨⟨hd,hc⟩,hn⟩,he⟩ := hw
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq z hd
  have hv : Valid negs := fun x hx => valid_initial x (List.mem_cons_of_mem _ hx)
  have h3 : (3:k)=0 := by simpa using CharP.cast_eq_zero k 3
  obtain ⟨hl,hs⟩ := fold_eq u h3 w negs hv hc
  rw [ev_negs] at hs
  refine ⟨_,hl,?_,?_⟩
  · intro p hp;obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact of_decide_eq_true (List.all_eq_true.mp hn q hq)
  intro b hb
  rw [hs];change ev u _ b=_
  rw [ev_clean,← ev_cut u _ a b hb,he]
  have hn' : (List.finRange 8) = [0,1,2,3,4,5,6,7] := by decide
  rw [← ev_negs u]
  simp [negs,hn',ev,term,val,hu,add_assoc]
set_option maxHeartbeats 1600000 in
theorem align_step {v u : Space k} (hv : Negative v) (hu : Negative u) (a : R)
    (ha : ht a<0) (z : k) (b : R) (hb : D b b=1)
    (he : ∀ c, ht b<ht c → v.2 c=u.2 c) :
    (step v (a,z)).2 b-(step u (a,z)).2 b=v.2 b-u.2 b := by
  have hcart : v.1=u.1 := funext (fun i => (hv.1 i).trans (hu.1 i).symm)
  have hn : v.2 (-a)=u.2 (-a) := by
    have h : 0≤ht (-a) := by rw [ht_neg];omega
    rw [hv.2.1 _ h,hu.2.1 _ h]
  simp only [step,hb,ite_true,hcart,hn,he (b-a) (by rw [ht_sub];omega)]
  ring
set_option maxHeartbeats 1600000 in
theorem align_fold {v u : Space k} (hv : Negative v) (hu : Negative u) (w : List (R × k))
    (hn : ∀ p ∈ w, ht p.1<0) (b : R) (hb : D b b=1)
    (he : ∀ c, ht b<ht c → v.2 c=u.2 c) :
    (w.foldl step v).2 b-(w.foldl step u).2 b=v.2 b-u.2 b := by
  induction w generalizing v u with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,z⟩ := p
    have ha : ht a<0 := hn (a,z) (by simp)
    rw [List.foldl_cons,List.foldl_cons,ih (neg_step _ hv a ha z) (neg_step _ hu a ha z)
      (fun q hq => hn q (List.mem_cons_of_mem _ hq)) _ ,align_step hv hu a ha z b hb he]
    intro c hc
    by_cases hr : D c c=1
    · apply sub_eq_zero.mp
      rw [align_step hv hu a ha z c hr (fun d hd => he d (by omega)),he c hc,sub_self]
    rw [supported_step _ _ c hr,supported_step _ _ c hr]
end LiuAOutside.Outside
end

/- Slice -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k]
set_option maxHeartbeats 1600000 in
theorem legal_app {w t : List (R × k)} (hw : legal w) (ht : legal t) : legal (w++t) := by
  intro p hp;exact (List.mem_append.mp hp).elim (hw p) (ht p)
set_option maxHeartbeats 1600000 in
theorem support_fold (w : List (R × k)) {v : Space k} (hv : Supported v) :
    Supported (w.foldl step v) := by
  induction w generalizing v with
  | nil => exact hv
  | cons _ _ ih => exact ih (supported_step _ _)
variable [IsAlgClosed k] [CharP k 3]
set_option maxHeartbeats 1600000 in
def Slice (h : ℤ) (ls : List R) (v : Space k) :=
  ∀ b, h≤ht b → v.2 b ≠ datum 0 b → ht b=h ∧ b ∈ ls
set_option maxHeartbeats 1600000 in
theorem slice_layer (h : ℤ) (hh : h< -1) (ls : List R) (v : Space k) (hv : Negative v)
    (hs : Supported v) (ha : Slice h ls v) :
    ∃ w : List (R × k), legal w ∧ Negative (w.foldl step v) ∧ Slice h [] (w.foldl step v) := by
  induction ls generalizing v with
  | nil => exact ⟨[],by simp [legal],hv,ha⟩
  | cons a ls ih =>
    by_cases hg : h≤ht a ∧ v.2 a ≠ datum 0 a
    · have he := (ha a hg.1 hg.2).1
      have hr : D a a=1 := by
        by_contra hr
        apply hg.2;rw [hs a hr];exact (datum_support _ a hr).symm
      obtain ⟨w,hw,hn,hm⟩ := slice_move a hr (by omega) (datum 0 a-v.2 a)
      have hs' := support_fold w hs
      have ha' : Slice h ls (w.foldl step v) := by
        intro b hb hne
        have hr' : D b b=1 := by
          by_contra hr'
          apply hne;rw [hs' b hr'];exact (datum_support _ b hr').symm
        have hf := align_fold hv neg_initial w hn b hr' (by
          intro c hc
          change v.2 c=datum 0 c
          by_contra hne';have := (ha c (by omega) hne').1;omega)
        rw [hm b (by omega)] at hf
        change _-_ = _-datum (0:k) b at hf
        by_cases hab : a=b
        · subst b;exfalso;apply hne;rw [ite_eq_left rfl] at hf;linear_combination hf
        rw [ite_eq_right hab,add_zero] at hf
        have e : (w.foldl step v).2 b=v.2 b := by linear_combination hf
        have hh' := ha b hb (e ▸ hne)
        exact ⟨hh'.1,(List.mem_cons.mp hh'.2).resolve_left (Ne.symm hab)⟩
      obtain ⟨t,ht,hv',he'⟩ := ih _ (neg_fold _ hv w hn) hs' ha'
      exact ⟨_,legal_app hw ht,by rw [List.foldl_append];exact hv',by rw [List.foldl_append];exact he'⟩
    apply ih v hv hs
    intro b hb hn
    have hh' := ha b hb hn
    exact ⟨hh'.1,(List.mem_cons.mp hh'.2).resolve_left (by intro e;subst b;exact hg ⟨hb,hn⟩)⟩
set_option maxHeartbeats 1600000 in
theorem slice_all (h : ℤ) (hh : h< -1) (v : Space k) (hv : Negative v) (hs : Supported v)
    (ha : ∀ b, h<ht b → v.2 b=datum 0 b) :
    ∃ w : List (R × k), legal w ∧ w.foldl step v=(0,datum (0:k)) := by
  have hr (b : R) (hb : v.2 b≠datum 0 b) : D b b=1 := by
    by_contra he;apply hb;rw [hs b he];exact (datum_support _ b he).symm
  by_cases h0 : h≤ -30
  · refine ⟨[],by simp [legal],?_⟩
    apply Prod.ext
    · exact funext hv.1
    funext b;change v.2 b=datum 0 b
    by_contra he
    have h1 : ht b≤h := le_of_not_gt (fun h2 => he (ha b h2))
    exact gt29 (-b) (by rw [Dneg,hr b he]) (-ht b-30).toNat (by rw [ht_neg];omega)
  have hc : Slice h roots v := by
    intro b hb he
    exact ⟨le_antisymm (le_of_not_gt (fun h2 => he (ha b h2))) hb,mem_roots b (hr b he)⟩
  obtain ⟨w,hw,hv',ha'⟩ := slice_layer h hh roots v hv hs hc
  obtain ⟨t,ht,he⟩ := slice_all (h-1) (by omega) _ hv' (support_fold w hs) (by
    intro b hb;by_contra hn;exact List.not_mem_nil (ha' b (by omega) hn).2)
  exact ⟨_,legal_app hw ht,by rw [List.foldl_append,he]⟩
termination_by (h+30).toNat
decreasing_by omega
set_option maxHeartbeats 1600000 in
theorem normalized_orbit (v : Space k) (hv : Negative v) (hs : Supported v) :
    ∃ w : List (R × k), legal w ∧ w.foldl step v=(0,datum (0:k)) := by
  apply slice_all (-2) (by decide) v hv hs
  intro b hb
  by_cases h : 0≤ht b
  · exact (hv.2.1 b h).trans (neg_initial.2.1 b h).symm
  by_cases hr : D b b=1
  · have hm := cover1 (-b) (by rw [Dneg,hr]) (by rw [ht_neg];omega)
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hm
    have e : b= -e i := by rw [hi,neg_neg]
    rw [e];exact (hv.2.2 i).trans (neg_initial.2.2 i).symm
  exact (hs b hr).trans (datum_support _ b hr).symm
end LiuAOutside.Outside
end

/- Unique -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k]
set_option maxHeartbeats 1400000 in
def StrictN (v : Space k) := (∀ i, v.1 i=0) ∧ ∀ b, 0≤ht b → v.2 b=0
set_option maxHeartbeats 1400000 in
theorem strict_step (v : Space k) (hv : StrictN v) (a : R) (ha : ht a<0) (z : k) :
    StrictN (step v (a,z)) ∧ ∀ i, (step v (a,z)).2 (-e i)=v.2 (-e i) := by
  have ho := hv.2 (-a) (by rw [ht_neg]; omega)
  have he (b : R) (hb : -1 ≤ ht b) (hr : D b b = 1) :
      (step v (a,z)).2 b = v.2 b := by
    have hz := hv.2 (b-a) (by rw [ht_sub]; omega)
    simp [step,hr,ho,hz,hv.1]
  refine ⟨⟨fun i => by simp [step,ho,hv.1],?_⟩,fun i => he _ (by simp [ht_neg,hte]) (root_neg_i i)⟩
  intro b hb
  by_cases hr : D b b = 1
  · rw [he b (by omega) hr,hv.2 b hb]
  exact supported_step _ _ b hr
variable {x y : SeqV k}
set_option maxHeartbeats 1400000 in
theorem strict_pull (h : NegPath x y) (hx : Good x) (hy : StrictN (y 0)) :
    StrictN (x 0) ∧ ∀ i, (x 0).2 (-e i)=(y 0).2 (-e i) := by
  induction h with
  | start => exact ⟨hy,fun _ => rfl⟩
  | @more v h a z ha hh _ ih =>
    have he := strict_step _ hy a hh (-z)
    rw [actS,undo _ (h.good hx 0) _ ha] at he
    exact ⟨(ih he.1).1,fun i => ((ih he.1).2 i).trans (he.2 i)⟩
set_option maxHeartbeats 1400000 in
theorem bruhat_unique (h : Bruhat x y) (hx : Good x) (hn : Negative (x 0))
    (hy : StrictN (y 0)) (i : Fin 8) : (y 0).2 (-e i)≠0 := by
  obtain ⟨v,w,F,hv,f,hpath⟩ := h
  obtain ⟨hf,he⟩ := strict_pull hpath (good_lift f (hv.good hx)) hy
  have hneg := neg_path_zero hv hn
  have hd (j : Fin 8) : 0 ≤ wtZ (fun _ => 1) (move w (e j)) := by
    by_contra! hh
    have hz := hf.2 (move w (-e j)) (by
      rw [move_neg,ht_neg];simp [wtZ] at hh;unfold ht;omega)
    obtain ⟨u,hu⟩ := f.coord _ (root_neg_i j) (v 0)
    rw [Function.comp_apply,hu,hneg.2.2,mul_one] at hz
    exact u.ne_zero hz
  have hs (b : R) : ht (move w b)=ht b := by simpa [wtZ,ht] using stabilizes _ w hd b
  let b := move w.reverse (e i)
  have hb : D b b=1 := by unfold b;rw [move_norm,root_e]
  have em : move w b=e i := move_back _ _
  have hb' : ht b=1 := by rw [← hs,em,hte]
  obtain ⟨j,_,hj⟩ := List.mem_map.mp (cover1 _ hb hb')
  obtain ⟨u,hu⟩ := f.coord _ (root_neg_i j) (v 0)
  rw [move_neg,hj,em,← hj,hneg.2.2,mul_one] at hu
  rw [← he,Function.comp_apply,hu];exact u.ne_zero
end LiuAOutside.Outside
end

/- Frame -/
section
namespace LiuAOutside.Outside
open PowerSeries
variable {k : Type} [Field k] {g : G (K k)}
set_option maxHeartbeats 1500000 in
abbrev Frame (g : G (K k)) := Built (fun _ z => integral z) g
set_option maxHeartbeats 1500000 in
theorem frame_inv (hg : Frame g) : Frame g⁻¹ := hg.inv (fun _ _ hz => hz.neg)
set_option maxHeartbeats 1500000 in
theorem frame_cpt (hg : Cpt g) : Frame g := hg.mono (fun _ _ _ h => h.2)
set_option maxHeartbeats 1500000 in
theorem frame_word (hg : Frame g) :
    ∃ w : SeriesWord k, validWord w ∧ g=wordG (mword (inc k) w) := by
  induction hg with
  | one => exact ⟨[],by simp [validWord],rfl⟩
  | more _ a z ha hz ih =>
    obtain ⟨w,hw,e⟩ := ih
    obtain ⟨u,rfl⟩ := hz
    refine ⟨w++[(a,u)],?_,?_⟩
    · intro p hp;rcases List.mem_append.mp hp with h|h
      · exact hw p h
      rw [List.mem_singleton.mp h];exact ha
    rw [e];simp [wordG,mword,List.foldl_append]
set_option maxHeartbeats 1500000 in
theorem frame_gen (w : SeriesWord k) (hw : validWord w) :
    Frame (wordG (mword (inc k) w)) := by
  suffices ∀ g : G (K k), Frame g →
    Frame ((mword (inc k) w).foldl (fun r p => rt p.1 p.2*r) g) from this 1 .one
  induction w with
  | nil => exact fun _ h => h
  | cons p ps ih =>
    intro g hg
    exact ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)) _
      (hg.more p.1 _ (hw p (by simp)) (integral_inc p.2))
set_option maxHeartbeats 1500000 in
theorem preimage (v : ValidV (K k)) (hw : whole v.val) :
    ∃ u : Space (O k), Supported u ∧ v.val=transfer (inc k) u := by
  have hr (b : R) : integral (v.val.2 b) := by
    by_cases hb : D b b=1
    · exact hw.2 _ hb
    rw [v.property b hb];exact integral_zero
  choose f hf using hw.1
  choose t ht using hr
  refine ⟨(f,t),?_,Prod.ext (funext hf) (funext ht)⟩
  intro b hb
  apply inc_inj
  change inc k (t b)=_
  rw [← ht,v.property _ hb,map_zero]
set_option maxHeartbeats 1500000 in
theorem red_zero (z : O k) : (∃ p, inc k z=s k*inc k p) ↔ constantCoeff z=0 := by
  have hd : (∃ p, inc k z=s k*inc k p) ↔ X^(1:ℕ) ∣ z := by
    rw [pow_one]
    constructor
    · rintro ⟨p,h⟩;exact ⟨p,inc_inj (by rw [map_mul];exact h)⟩
    rintro ⟨p,rfl⟩;exact ⟨p,map_mul _ _ _⟩
  rw [hd,X_pow_dvd_iff,← coeff_zero_eq_constantCoeff_apply]
  exact ⟨fun h => h 0 (by decide),fun h n hn => by rw [show n=0 by omega,h]⟩
end LiuAOutside.Outside
end

/- Regular -/
section
namespace LiuAOutside.Outside
open PowerSeries
variable {k : Type} [Field k] {v : ValidV (K k)} {g : G (K k)}
set_option maxHeartbeats 1500000 in
def Matches (v : V k) :=
  (∀ i, ∃ p, v.1 i=s k*inc k p) ∧ ∀ b, D b b=1 → ∃ p, v.2 b-datum 0 b=s k*inc k p
set_option maxHeartbeats 1500000 in
def Regular (v : ValidV (K k)) := ∃ g : G (K k), Frame g ∧ Matches (g v).val
set_option maxHeartbeats 1500000 in
theorem transfer_eq {u w : Space (O k)} (h : transfer (inc k) u=transfer (inc k) w) :
    u=w := by
  apply Prod.ext
  · funext i;exact inc_inj (congrFun (congrArg Prod.fst h) i)
  funext b;exact inc_inj (congrFun (congrArg Prod.snd h) b)
set_option maxHeartbeats 1500000 in
theorem matches_iff (u : Space (O k)) (hs : Supported u) :
    Matches (transfer (inc k) u) ↔ red u=(0,datum (0:k)) := by
  have h (b : R) : (∃ p, inc k (u.2 b)-datum 0 b=s k*inc k p) ↔
      (red u).2 b=datum 0 b := by
    have he : inc k (datum 0 b)=datum 0 b := by simp [datum,apply_ite (inc k)]
    rw [← he,← map_sub,red_zero,map_sub,sub_eq_zero]
    simp [red,datum,apply_ite (constantCoeff (R:=k))]
  constructor
  · rintro ⟨hc,hr⟩
    apply Prod.ext
    · funext i;exact (red_zero _).mp (hc i)
    funext b
    by_cases hb : D b b=1
    · exact (h b).mp (hr b hb)
    exact ((red_supp _ hs) b hb).trans (datum_support _ b hb).symm
  intro e
  exact ⟨fun i => (red_zero _).mpr (congrFun (congrArg Prod.fst e) i),
    fun b _ => (h b).mpr (congrFun (congrArg Prod.snd e) b)⟩
set_option maxHeartbeats 1500000 in
theorem act_transfer (w : SeriesWord k) (hw : validWord w) {u : Space (O k)}
    (he : v.val=transfer (inc k) u) :
    (wordG (mword (inc k) w) v).val=transfer (inc k) (w.foldl step u) := by
  rw [wordG_apply _ (legal_map _ hw),he,trans_fold]
set_option maxHeartbeats 1500000 in
theorem reg_pull (hg : Frame g) (hr : Regular (g v)) : Regular v := by
  obtain ⟨t,ht,he⟩ := hr;exact ⟨_,ht.mul hg,he⟩
set_option maxHeartbeats 1500000 in
theorem reg_push (hg : Frame g) (hr : Regular v) : Regular (g v) := by
  apply reg_pull (frame_inv hg)
  rwa [← prod_apply,inv_mul_cancel]
set_option maxHeartbeats 1500000 in
theorem reg_neg [CharP k 3] [IsAlgClosed k] (hw : whole v.val) (hn : Negative v.val) : Regular v := by
  obtain ⟨u,hs,he⟩ := preimage v hw
  rw [he] at hn
  have hv : Negative (red u) := by
    constructor
    · intro i;have e : u.1 i=0 := inc_inj ((hn.1 i).trans (map_zero _).symm)
      simp [red,e]
    constructor
    · intro b hb;have e : u.2 b=0 := inc_inj ((hn.2.1 b hb).trans (map_zero _).symm)
      simp [red,e]
    intro i;have e : u.2 (-e i)=1 := inc_inj ((hn.2.2 i).trans (map_one _).symm)
    simp [red,e]
  obtain ⟨w,hleg,eq⟩ := normalized_orbit _ hv (red_supp _ hs)
  have hl : validWord (mword C w) := legal_map _ hleg
  refine ⟨_,frame_gen _ hl,?_⟩
  rw [act_transfer _ hl he,matches_iff _ (sfold _ _ hs),red_fold]
  have hr : (mword C w).map redp=w := by
    simp [mword,List.map_map,Function.comp_def,redp]
  rwa [hr]
end LiuAOutside.Outside
end

/- RegOrd -/
section
namespace LiuAOutside.Outside
open PowerSeries
variable {k : Type} [Field k] {v : ValidV (K k)} {g : G (K k)}
set_option maxHeartbeats 1500000 in
theorem frame_whole (hg : Frame g) (hw : whole v.val) : whole (g v).val := by
  obtain ⟨u,hs,he⟩ := preimage v hw
  obtain ⟨w,hl,rfl⟩ := frame_word hg
  rw [act_transfer w hl he]
  exact ⟨fun _ => integral_inc _,fun _ _ => integral_inc _⟩
set_option maxHeartbeats 1500000 in
theorem reg_ord [CharP k 3] (hw : whole v.val) (hn : StrictN v.val) (hr : Regular v) (i : Fin 8)
    {d : ℤ} (hd : exactOrd (v.val.2 (-e i)) d) : d=0 := by
  obtain ⟨g,hg,hg'⟩ := hr
  obtain ⟨u,hs,he⟩ := preimage (g v) (frame_whole hg hw)
  rw [he,matches_iff _ hs] at hg'
  obtain ⟨w,hl,ew⟩ := frame_word (frame_inv hg)
  have hv := act_transfer w hl he
  rw [← ew,← prod_apply,inv_mul_cancel] at hv
  change v.val=_ at hv
  rw [hv] at hn hd
  have hneg : StrictN (red (w.foldl step u)) := by
    constructor
    · intro j
      have e : (w.foldl step u).1 j=0 := inc_inj ((hn.1 j).trans (map_zero _).symm)
      simp [red,e]
    intro b hb
    have e : (w.foldl step u).2 b=0 := inc_inj ((hn.2 b hb).trans (map_zero _).symm)
    simp [red,e]
  have h3 : (3:k)=0 := by simpa using CharP.cast_eq_zero k 3
  have hleg : legal (w.map redp) := by
    intro p hp;obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp;exact hl r hr
  have hz : (red (w.foldl step u)).2 (-e i) ≠ 0 := by
    rw [red_fold,hg'] at hneg ⊢
    let x : SeqV k := fun _ => (0,datum 0)
    have hx : Good x := fun _ => datum_support _
    exact bruhat_unique (bru_fold h3 hx _ hleg (Bruhat.refl x)) hx neg_initial hneg i
  have hu : IsUnit ((w.foldl step u).2 (-e i)) := PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr hz)
  exact hd.unique ⟨_,hu,by simp [transfer]⟩
end LiuAOutside.Outside
end

/- Zero -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {g : G (K k)}
set_option maxHeartbeats 1500000 in
theorem T0 : T k 0=1 := by
  have h := twist_add (su k) 0 0
  rw [zero_add] at h
  exact mul_left_cancel (a:=T k 0) (by rw [mul_one];exact h.symm)
set_option maxHeartbeats 1500000 in
theorem neg_base (hg : NegG g) : Negative (g (base k)).val := by
  induction hg with
  | one => exact neg_initial
  | more _ a z ha hh ih =>
    rw [prod_apply,rt_apply _ ha];exact neg_step _ ih a hh z
set_option maxHeartbeats 1500000 in
theorem arc_frame {u : K k} (hu : exactOrd u 1) : Frame (arc u) := by
  rw [arc_eq]
  have h := hu.int_iff.mpr (by decide)
  have h' := (ord_sq hu).int_iff.mpr (by decide)
  repeat' first | apply Built.more | exact Built.one | exact h | exact h.neg | exact h'.neg | decide
set_option maxHeartbeats 1500000 in
theorem zero_reg [IsAlgClosed k] [CharP k 3] (h3 : (3:K k)=0) (c : O k) (hc : c.order=1)
    (hg : NegG g) (h : whole ((T k (-0)*g) (start c)).val) :
    Regular (liftUp ((T k (-0)*g) (start c))) := by
  obtain ⟨r,p,hr,hp,rfl⟩ := neg_split h3 hg
  have hJ := whole_j h
  rw [prod_apply,prod_apply,Jwhole,part_T,part_levi hr _ _ (part_rad hp _ (start_cone c)).2,
    ← part_T,← prod_apply] at hJ
  obtain ⟨_,_,q,hq,he⟩ := levi_normal h3 c hc hr hJ
  obtain ⟨y,hy,ey⟩ := up_gen hq (fun _ _ hz => ⟨hz.1,(up_int _).mpr hz.2⟩)
  obtain ⟨s,hs,es⟩ := up_gen hp (fun _ _ hz => hz)
  obtain ⟨u,hu,eu⟩ := start_arc h3 c hc
  obtain ⟨d,hd,ed⟩ := out_push h3 (arc_gen u) hs
  have hv := (up_whole _).mpr h
  rw [← mul_assoc,he,neg_zero,T0,mul_one,prod_apply,ey,es,eu,← prod_apply s,ed,prod_apply] at hv ⊢
  have hf := (frame_cpt hy).mul (arc_frame hu)
  have hh := frame_whole (frame_inv hf) hv
  change whole (((y*arc u)⁻¹) ((y*arc u) (d (base k)))).val at hh
  rw [← prod_apply,inv_mul_cancel] at hh
  exact reg_push (g:=y*arc u) (v:=d (base k)) hf (reg_neg (v:=d (base k)) hh (neg_base (hd.mono (fun _ _ h₁ h₂ => out_neg h₁ h₂))))
end LiuAOutside.Outside
end

/- Result -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {g : G (K k)} {l : R}
set_option maxHeartbeats 1800000 in
def negRoot (b : R) := D b b=1 ∧ ∀ i, b i≤0
set_option maxHeartbeats 1800000 in
def Output (l : R) (v : V k) :=
  v.1=0 ∧ (∀ b, ¬negRoot b → v.2 b=0) ∧ ∀ i, exactOrd (v.2 (-e i)) (orders l i)
set_option maxHeartbeats 1800000 in
theorem strict_output (v : ValidV (K k)) (hv : StrictN v.val)
    (ho : ∀ i, exactOrd (v.val.2 (-e i)) (orders l i)) : Output l v.val := by
  refine ⟨funext hv.1,?_,ho⟩
  intro b hb
  by_cases hr : D b b=1
  · by_cases ht' : 0≤ht b
    · exact hv.2 _ ht'
    have hs := sign (-b) (by rw [Dneg,hr]) (by rw [ht_neg];omega)
    exact False.elim (hb ⟨hr,fun i => by simpa using hs i⟩)
  exact v.property _ hr
set_option maxHeartbeats 1800000 in
theorem outside_result [IsAlgClosed k] [CharP k 3] (c : O k) (hc : c.order=1)
    (hg : NegG g) (h : whole ((T k (-l)*g) (start c)).val) :
    let v := liftUp ((T k (-l)*g) (start c))
    Outer l ∧ (∃ y : G (K k), Frame y ∧ Output l (y v).val) ∧
      (Regular v ↔ l 6=0) ∧ (l 6=0 ↔ l=0) := by
  have h3 : (3:K k)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (inc k) (charThree : (3:O k)=0)
  obtain ⟨hl,ht,m,x,t,n,he,hx,hm,hn,eq⟩ := assembled h3 c hc l hg h
  let a := n (base k)
  have ha : Negative a.val := neg_base hn
  have hv : StrictN (t a).val := by
    constructor
    · intro i;rw [hm.cart];exact ha.1 i
    intro b hb
    obtain ⟨_,_,hz⟩ := hm.roots b
    rw [hz,ha.2.1 _ hb,mul_zero]
  have hd (i : Fin 8) : exactOrd ((t a).val.2 (-e i)) (H (-e i) m) := by
    obtain ⟨_,ho,hz⟩ := hm.roots (-e i)
    rw [hz,ha.2.2,mul_one];exact ho
  have hh := frame_whole (frame_inv (frame_cpt hx)) ((up_whole _).mpr h)
  rw [eq,← prod_apply,← mul_assoc,inv_mul_cancel_left,prod_apply] at hh
  have hw : whole (t a).val := hh
  obtain ⟨hout,hord⟩ := pair_weights l m he
    (fun i => (hd i).int_iff.mp (hw.2 _ (root_neg_i i)))
  have hz := zero_iff hl ht hout
  dsimp only
  refine ⟨hout,⟨_,frame_inv (frame_cpt hx),?_⟩,⟨?_,?_⟩,hz⟩
  · rw [eq,← prod_apply,← mul_assoc,inv_mul_cancel_left,prod_apply]
    exact strict_output _ hv (fun i => by rw [← hord];exact hd i)
  · intro hr
    rw [eq,mul_assoc,prod_apply,prod_apply] at hr
    have hp : Regular (t a) := reg_pull (frame_cpt hx) hr
    have h6 := reg_ord hw hv hp 6 (hd 6)
    have h7 := reg_ord hw hv hp 7 (hd 7)
    rw [hord] at h6 h7
    simp [orders] at h6 h7;omega
  intro h6
  have := hz.mp h6;subst l
  exact zero_reg h3 c hc hg h
end LiuAOutside.Outside
end

/- Bridge -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k]
set_option maxHeartbeats 1900000 in
noncomputable def word0 (u : List (R × O k × O k)) := u.map fun p => (p.1,inc k p.2.1 / inc k p.2.2)
set_option maxHeartbeats 1900000 in
theorem word0_gen (u : List (R × O k × O k)) (hu : ∀ p ∈ u, negRoot p.1 ∧ p.2.2≠0) :
    legal (word0 u) ∧ NegG (wordG (word0 u)) := by
  constructor
  · intro p hp;obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp;exact (hu q hq).1.1
  suffices ∀ q : G (K k), NegG q → NegG ((word0 u).foldl (fun g p => rt p.1 p.2*g) q) from this _ .one
  induction u with
  | nil => exact fun _ h => h
  | cons p ps ih =>
    intro q hq
    obtain ⟨⟨hr,hn⟩,_⟩ := hu p (by simp)
    have hh : ht p.1 ≤ 0 := Finset.sum_nonpos (fun i _ => hn i)
    exact ih (fun r h => hu r (List.mem_cons_of_mem _ h)) _
      (hq.more p.1 (inc k p.2.1 / inc k p.2.2) hr (lt_of_le_of_ne hh (height_ne _ hr)))
set_option maxHeartbeats 1900000 in
theorem y_eq (u : List (R × O k × O k)) (hu : legal (word0 u)) (c : O k) :
    (liftUp (wordG (word0 u) (start c))).val =
    (u.map fun p => (p.1,extS p.2.1 / extS p.2.2)).foldl step
      (0,fun b => datum (0:K k) b + if b=θ then extS c else 0) := by
  change transfer (up k) _=_
  rw [wordG_apply _ hu,trans_fold]
  change (mword _ _).foldl _ (transfer _ (transfer _ _))=_
  rw [transfer_initial,transfer_initial,up_inc]
  have he : datum (extS c) = fun b => datum (0:K k) b + if b=θ then extS c else 0 := by
    funext b
    by_cases h : b=θ
    · subst b
      have hn : ¬∃ i, θ= -e i := by
        rintro ⟨i,hi⟩;have := congrFun hi 0;simp [θ,e] at this;split at this <;> omega
      simp [datum,hn]
    simp [datum,h]
  rw [he];simp [word0,mword,List.map_map,Function.comp_def,up_inc]
set_option maxHeartbeats 1900000 in
theorem b_eq (l : R) (v : ValidV (K k)) :
    (liftUp (T k (-l) v)).val =
    ((liftUp v).val.1,fun b => s k ^ (-(3*H b l))*(liftUp v).val.2 b) := by
  rw [up_T,T,twist_apply]
  apply Prod.ext
  · rfl
  funext b;simp only [diagAct,su_val,tri,Hsymm ((-3:ℤ) • l),Hsmul,neg_mul]
set_option maxHeartbeats 1900000 in
def regF (v : V k) :=
  ∃ w : SeriesWord k, validWord w ∧ ∀ r, r=(mword (inc k) w).foldl step v → Matches r
set_option maxHeartbeats 1900000 in
theorem reg_eq (v : ValidV (K k)) : regF v.val ↔ Regular v := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨_,frame_gen w hw,h _ (wordG_apply _ (legal_map _ hw) v)⟩
  rintro ⟨g,hg,h⟩
  obtain ⟨w,hw,rfl⟩ := frame_word hg
  rw [wordG_apply _ (legal_map _ hw)] at h
  exact ⟨w,hw,by rintro _ rfl;exact h⟩
set_option maxHeartbeats 1900000 in
theorem bridge [IsAlgClosed k] [CharP k 3] (l : R) (c : O k) (hc : c.order=1)
    (u : List (R × O k × O k)) (hu : ∀ p ∈ u, negRoot p.1 ∧ p.2.2≠0)
    (B : V k) (he : B=(liftUp ((T k (-l)*wordG (word0 u)) (start c))).val) (hw : whole B) :
    0≤l 7 ∧ 3*l 7≤2*l 6 ∧ l 6≤2*l 7 ∧
    (∃ w : SeriesWord k, validWord w ∧ ∀ r, r=(mword (inc k) w).foldl step B → Output l r) ∧
    (regF B ↔ l 6=0) ∧ (l 6=0 ↔ l=0) := by
  subst B
  obtain ⟨⟨h1,h2,h3⟩,⟨y,hy,he⟩,hr,hz⟩ := outside_result c hc (word0_gen u hu).2 ((up_whole _).mp hw)
  obtain ⟨w,hl,rfl⟩ := frame_word hy
  rw [wordG_apply _ (legal_map _ hl)] at he
  exact ⟨h1,h2,h3,⟨w,hl,by rintro _ rfl;exact he⟩,(reg_eq _).trans hr,hz⟩
end LiuAOutside.Outside
end

set_option maxHeartbeats 2500000 in


theorem Conjectures.LanglandsBridges.ResidualOutsideOrders : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3],
      let O := PowerSeries k
      let K := FractionRing O
      let ι := algebraMap O K
      let s := ι (PowerSeries.X : O)
      let extendSeries := fun f : O => ι (PowerSeries.subst ((PowerSeries.X : O) ^ 3) f)
      let R := Fin 8 → ℤ
      let V := (Fin 8 → K) × (R → K)
      let D := fun a b : Fin 8 → ℤ =>
        (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
          a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
      let e := fun (i j : Fin 8) => if i = j then (1 : ℤ) else 0
      let step := fun (v : (Fin 8 → K) × ((Fin 8 → ℤ) → K)) (p : (Fin 8 → ℤ) × K) =>
        let a := p.1
        let z := p.2
        let m := ∑ i : Fin 8, ((D a (e i) + D (e i) a : ℤ) : K) * v.1 i
        ((fun i : Fin 8 => v.1 i - z * v.2 (-a) * (a i : K)),
         (fun b : Fin 8 → ℤ =>
           if D b b = 1 then
             v.2 b + (if b = a then z ^ 2 * v.2 (-a) - z * m else 0) +
               (if D (b - a) (b - a) = 1 then
                 (if D a (b - a) % 2 = 0 then z else -z) * v.2 (b - a)
                else 0)
           else 0))
      let neg := fun b : R => D b b = 1 ∧ ∀ i, b i ≤ 0
      let root := fun b : R => D b b = 1
      let integral := fun v : K => ∃ p : O, v = ι p
      let whole := fun v : V =>
        (∀ i, integral (v.1 i)) ∧ ∀ b, root b → integral (v.2 b)
      let exactOrd := fun (v : K) (r : ℤ) => ∃ p : O, IsUnit p ∧ v = s ^ r * ι p
      let ξ := fun b : R => if ∃ i : Fin 8, b = -(e i) then (1 : K) else 0
      let W := List (R × O)
      let valid := fun w : W => ∀ p ∈ w, root p.1
      let frame := fun (w : W) (v : V) =>
        (w.map (fun p => (p.1, ι p.2))).foldl step v
      ∀ (c : O) (ζ : R) (u : List (R × O × O)),
        PowerSeries.order c = 1 →
        (∀ p ∈ u, neg p.1 ∧ p.2.2 ≠ 0) →
        let A : V := (0, fun b => ξ b + if b = ![3,2,2,1,2,1,0,0] then extendSeries c else 0)
        ∀ Y : V, Y = (u.map (fun p => (p.1, extendSeries p.2.1 / extendSeries p.2.2))).foldl step A →
        ∀ B : V, B = (Y.1, fun b => s ^ (-(3 * (D b ζ + D ζ b))) * Y.2 b) →
        whole B →
        let regular := ∃ w : W, valid w ∧
          ∀ v : V, v = frame w B →
            (∀ i, ∃ p : O, v.1 i = s * ι p) ∧
            (∀ b, root b → ∃ p : O, v.2 b - ξ b = s * ι p)
        0 ≤ ζ 7 ∧ 3 * ζ 7 ≤ 2 * ζ 6 ∧ ζ 6 ≤ 2 * ζ 7 ∧
        (∃ w : W, valid w ∧
          ∀ v : V, v = frame w B →
            v.1 = 0 ∧ (∀ b, ¬ neg b → v.2 b = 0) ∧
            ∀ i : Fin 8, exactOrd (v.2 (-(e i)))
              (if i = 6 then 2 * ζ 6 - 3 * ζ 7
               else if i = 7 then 6 * ζ 7 - 3 * ζ 6 else 0)) ∧
        (regular ↔ ζ 6 = 0) ∧ (ζ 6 = 0 ↔ ζ = 0)) := by
  classical
  intro k _ _ _ O K ι s ext R V D
  have hD : D = LiuAOutside.D := by
    funext a b
    dsimp only [D,LiuAOutside.D]
    rw [Fin.sum_univ_eight]
  rw [hD]
  intro e step neg root integral whole exactOrd ξ
  have hξ : ξ = LiuAOutside.datum (0:K) := by
    funext b
    simp [ξ,LiuAOutside.datum,e];rfl
  rw [hξ]
  intro W valid frame c ζ u hc hu A Y hY B hB h
  apply LiuAOutside.Outside.bridge ζ c hc u hu B _ h
  rw [LiuAOutside.Outside.prod_apply,LiuAOutside.Outside.b_eq,
    LiuAOutside.Outside.y_eq u (LiuAOutside.Outside.word0_gen u hu).1 c]
  rw [hB,hY]
  rfl
