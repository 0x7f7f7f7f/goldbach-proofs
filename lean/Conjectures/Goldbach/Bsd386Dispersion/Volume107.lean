import Conjectures.Goldbach.Bsd386Dispersion.Volume106
import Mathlib.Data.Fin.Tuple.Sort
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open Finset Filter Real
open BSD.H.Mat
namespace BSD.P2.Detection
open Collision
section
structure Groups where
 N:ℕ
 J:ℕ
 enough:J≤N
 many:2≤J
namespace Groups
variable (g:Groups)
abbrev Seat:=Fin g.N
def center (i:g.Seat):=i.val+1
lemma distinct:Function.Injective g.center:=
 fun _ _ h => Fin.ext (Nat.succ.inj h)
lemma J_pos:0<g.J:=lt_of_lt_of_le (by decide) g.many
lemma N_pos:0<g.N:=g.J_pos.trans_le g.enough
def h:ℝ:=(g.J:ℝ)⁻¹
lemma h_bounds:g.h∈Set.Ioc (0:ℝ) (2⁻¹):=
 let h:(2:ℝ)≤g.J:=by exact_mod_cast g.many
 ⟨inv_pos.mpr (zero_lt_two.trans_le h),(inv_anti₀ zero_lt_two h)⟩
def a:ℝ:=1-g.h
lemma h_le:g.h≤g.a:=by unfold a; linarith only [g.h_bounds.2]
lemma a_bounds:g.a∈Set.Icc (0:ℝ) 1:=
 ⟨g.h_bounds.1.le.trans g.h_le,sub_le_self _ g.h_bounds.1.le⟩
end Groups
structure Test (r:Probe) (v:IPlace r.F) (s δ w:ℝ) where
 s_pos:0<s
 target:Valid (r.drop (.infinite v) s δ)
 η:ℚ
 pos:0<η
 g:Groups
 u:ℝ
 narrow:u∈Set.Ioc (0:ℝ) w
 small (i):η*pad (g.center i)≤u^2
 p:BudgetPlan r.F g.Seat
 b:ℕ
 res:Resources p b
 d:p.d=r.price (.infinite v) s
 e_pos:0<p.e.width
 D:Qbar
 D_ne:D≠0
 pay (i):(η:ℝ)•((Pole.growth D)⁺ + pad (g.center i)•Pole.H) ≤
  r.drop (.infinite v) s δ
 collision (i j z) (hz:0<(p.w i j).down r.F (r.image z)):
  (∃ z',z=Place.finite z') ∧
  ∃ t:ℝ,0<t∧t*(Cell.place r.F z).pole.width+η*pad (g.center j)<w ∧
   (p.w i j).down r.F (r.image z)<r.ρ*((g.a-g.h)*t) ∧
   ∀ v:AbsPlace,v.res _=z →
    v.abs (node (g.center i) D-g.center j)≤exp (-(t/η))
def Test.score {r v s δ w} (t:Test r v s δ w):=
 t.g.J*(t.b/(t.g.N:ℝ)+(r.ρ*w)/t.p.e.width)*t.p.d.width +
  (2*t.u*t.p.d.width+t.g.J*(r.ρ*t.u))
end
open CategoryTheory CategoryTheory Limits CurveBSD.BSD.P2.H SharedCat
open scoped Classical
variable {A:Arith} [Shifts A]
private lemma sample {J N:ℕ} (h:J≤N) (f:Fin N → ℝ):
  ∃ j:Fin J → Fin N,Function.Injective j∧N*(∑ i,f (j i))≤J * ∑ i,f i:=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le h
 let t:=Tuple.sort f
 refine ⟨t∘Fin.castAdd n,t.injective.comp (Fin.castAdd_injective ..),?_⟩
 rw [← Equiv.sum_comp t f,Fin.sum_univ_add,Nat.cast_add,add_mul,mul_add]
 refine add_le_add le_rfl ?_
 rw [mul_sum]
 apply le_trans (sum_le_sum (g:=fun _ => ∑ k:Fin n,f (t (Fin.natAdd J k))) ?_)
 · simp
 · intro i _
   have cross (k:Fin n):f (t (Fin.castAdd n i))≤f (t (Fin.natAdd J k)):=
    Tuple.monotone_sort f (Fin.le_def.mpr (by simp; omega))
   simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using!
    (sum_le_sum (s:=univ) fun k _ => cross k)
namespace Test
variable {r:Probe} {v:IPlace r.F} {s δ w:ℝ}
variable (t:Test r v s δ w) {T:Tape A} (G:Lens T t.η)
private def V (i:t.g.Seat):=G.glass w (node (t.g.center i) t.D) t.g.a
private def Y (u) (i:t.g.Seat):=G.glass u (t.g.center i) t.g.h
private def X (_:Test r v s δ w) (T:Tape A):=T.cut w (r.drop (.infinite v) s δ)
include t in
private lemma positive:0<w:=t.narrow.1.trans_le t.narrow.2
variable [T.Good]
private lemma first (i):t.X T≤t.Y G w i⊔t.V G i:=
 G.infinity _ t.D_ne t.target (t.pay i) _
private lemma bridges:r.Bridges t.p (t.V G) (t.Y G w):=by
 rintro i j z c hc
 obtain ⟨⟨z,rfl⟩,a,ha,small,price,meet⟩:=t.collision i j z hc
 let P:=(Cell.place r.F (.finite z)).pole
 have hP:0<P:=Cell.pole_pos _
 have hp:Valid (a•P):=⟨(Cell.isPin_place _ _).smul _,
  (smul_nonneg ha.le hP.le).lt_of_ne (smul_ne_zero ha.ne' hP.ne').symm⟩
 refine ⟨⟨_,rfl⟩,(G.collision _ _ t.g.a_bounds hp
  (by rwa [Pole.width_smul]) ?_ t.g.h_le).trans (sup_le_sup le_rfl ?_)⟩
 · intro v hv
   simp only [P,Pole.smul_apply,Cell.place_pole_inl] at hv ⊢
   split at hv
   · rw [ite_eq_left ‹_›,mul_one]
     exact ⟨AbsPlace.not_isArch_of_res ‹_›, meet _ ‹_›⟩
   · simp at hv
 · rw [smul_smul]
   exact T.cut_antitone _ (smul_nonneg (div_pos hc r.ρ_pos).le hP.le)
    (smul_le_smul_of_nonneg_right ((div_le_iff₀' r.ρ_pos).mpr price.le) hP.le)
private lemma upper (j:Fin t.g.J → t.g.Seat):
  ∑ i,dirDist ⊤ (t.Y G t.u (j i))≤t.u+t.u^2:=by
 have h:t.g.h∈Set.Icc (0:ℝ) 1:=
  ⟨t.g.h_bounds.1.le,t.g.h_le.trans t.g.a_bounds.2⟩
 refine (sum_le_sum (g:=fun _ => t.g.h*(t.u+t.u^2))
  (fun i _ => (G.upper t.narrow.1 _ h).trans
   (mul_le_mul_of_nonneg_left (add_le_add le_rfl (t.small (j i))) h.1))).trans_eq ?_
 simp [Groups.h,mul_inv_cancel_left₀ (show (t.g.J:ℝ)≠0 by have:=t.g.J_pos; positivity)]
private lemma lower (j:Fin t.g.J → t.g.Seat) {n} (hn:r.vol n≤w):
  r.vol n ≤ ∑ i,dirDist ⊤ (r.K T w n⊔t.Y G w (j i)):=by
 have h:t.g.h∈Set.Icc (0:ℝ) 1:=
  ⟨t.g.h_bounds.1.le,t.g.h_le.trans t.g.a_bounds.2⟩
 apply le_trans _ (sum_le_sum (fun i _ =>
  G.lower t.positive (t.g.center (j i)) h (r.tag_nn n) ⟨r.vol_pos n,hn⟩))
 simp [Groups.h,Probe.vol,mul_inv_cancel_left₀ (show (t.g.J:ℝ)≠0 by have:=t.g.J_pos; positivity)]
private def charge (n:ℕ) (i:t.g.Seat):=
 (A.depth t.p.d).leak (r.e T w n ≫ r.readout n (t.Y G w i)) (t.V G i)
variable [Good A]
private lemma packed (data:Data A.depth r.F) {n} (hn:r.vol n≤t.u):
  r.leak T (.infinite v) s δ w n≤t.g.J/(t.g.N:ℝ)*((∑ i,t.charge G n i)/r.vol n) +
   (2*t.u*t.p.d.width+t.g.J*(r.fee T t.u n/r.vol n)):=by
 obtain ⟨q,hq⟩:=Probe.far A _ t.p.d_eff.nonneg t.p.d_eff.valid.1
 obtain ⟨j,inj,avg⟩:=sample t.g.enough (t.charge G n)
 have hd:A.depth t.p.d=r.line A (.infinite v) (r.ρ*s):=by
  rw [t.d]; exact A.depth_place _ _ (mul_pos r.ρ_pos t.s_pos).le
 rw [Probe.leak, ← hd,div_le_iff₀ (r.vol_pos n)]
 have wide:=r.spanning _ hq hn t.narrow.2
  (fun i => t.Y G t.u (j i)) (fun i => t.Y G w (j i))
  (fun _ => G.clear ..) (fun _ => G.clear ..)
  (fun _ => G.push t.narrow.1.le (Pole.radix_drop q t.narrow.2) _ _)
  (G.joint t.g.J_pos _ (t.g.distinct.comp inj))
  (t.upper G j) (t.lower G j (hn.trans t.narrow.2)) (t.X T)
 rw [Fintype.card_fin,data.cost t.p.d_eff] at wide
 have step (i):
   (A.depth t.p.d).leak (r.e T w n ≫ r.readout n (t.Y G w i)) (t.X T)≤t.charge G n i:=by
  have hy:Clear (t.Y G w i):=G.clear ..
  have:=r.read_bundle n hy.rational
  rw [charge,Depth.leak_eq,Depth.leak_eq]
  exact size_mono (Depth.thru_split _ _ hy (G.clear ..) (t.first G i)
   (r.read_kills n hy.rational))
 rw [← le_div_iff₀' (Nat.cast_pos.mpr t.g.N_pos)] at avg
 refine wide.trans ((add_le_add ((sum_le_sum fun i _ => step (j i)).trans avg) le_rfl).trans_eq ?_)
 have:=r.vol_pos n
 field_simp
include G in
lemma bound (data:Data A.depth r.F) (c:ℝ) (h:t.score<c):
  ∀ᶠ n in atTop,r.leak T (.infinite v) s δ w n<c:=by
 let k:=t.g.J/(t.g.N:ℝ)
 let total:=(t.b+t.g.N*(r.ρ*w)/t.p.e.width)*t.p.d.width
 let excess:=2*t.u*t.p.d.width+t.g.J*(r.ρ*t.u)
 have k0:0<k:=div_pos (Nat.cast_pos.mpr t.g.J_pos) (Nat.cast_pos.mpr t.g.N_pos)
 have eq:t.score=k*total+excess:=by
  have:=t.g.N_pos
  dsimp [score,total,k,excess]
  congr 1
  field_simp
 rw [eq, ← lt_sub_iff_add_lt, ← lt_div_iff₀' k0] at h
 obtain ⟨x,hx,h⟩:=exists_between h
 rw [lt_div_iff₀' k0,lt_sub_comm] at h
 have he:=((r.fee_limit T t.u).const_mul (t.g.J:ℝ)).const_add (2*t.u*t.p.d.width)
 obtain ⟨sig⟩:=t.res.exists_signal
 have m : ∀ᶠ n in atTop,(∑ i,t.charge G n i)/r.vol n<x:=
  r.total t.p _ _ (t.bridges G) data (fun _ => G.clear ..) t.d t.s_pos
   (fun _ => G.clear ..) sig t.e_pos t.positive (by rwa [Fintype.card_fin])
 filter_upwards [m,he.eventually (gt_mem_nhds h),r.vol_small t.narrow.1] with n hn he hu
 exact (t.packed G data hu).trans_lt ((add_lt_add (mul_lt_mul_of_pos_left hn k0) he).trans_eq
  (add_sub_cancel _ _))
end Test
end BSD.P2.Detection
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Finset Filter Real Topology
open BSD.H.Mat
open scoped Classical
namespace BSD.P2.Detection
open Collision Pole
section Focus
private structure Aim where
 r:Probe
 v:IPlace r.F
 s:ℝ
 E:ℝ
 hs:0<s
 he:0<E
private def two:Place ℚ := .finite (ratPlace ⟨2,Nat.prime_two⟩)
private lemma not_arch {z:AbsPlace} (h:z.base=two) : ¬ z.IsArch:=by
 rw [AbsPlace.IsArch,h]; exact nofun
namespace Aim
variable (a:Aim)
private def q:=a.s•(Cell.place a.r.F (.infinite a.v)).pole
private lemma valid:a.q.Valid a.r.F:=(Pole.Valid.place ..).smul _
private lemma nn:0≤a.q:=smul_nonneg a.hs.le (Cell.pole_nonneg _)
private lemma small (z:AbsPlace):a.q (.inl z)≤a.s:=by
 rw [q,Pole.smul_apply,Cell.place_pole_inl]; split <;> simp [a.hs.le]
private lemma vanish {z:AbsPlace} (h : ¬ z.IsArch):a.q (.inl z)=0:=by
 simp [q,show z.res a.r.F ≠ .infinite a.v from
  fun e => h (AbsPlace.isArch_of_res e)]
private def cap:=a.s+16*a.E
private def limit:=(a.r.drop (.infinite a.v) a.s (16*a.E)).width
private lemma limit_eq:a.limit=a.q.width+16*a.E:=by simp [limit,q,Probe.drop]
private lemma limit_pos:0<a.limit:=by
 rw [a.limit_eq]
 exact add_pos_of_nonneg_of_pos (width_nonneg a.nn) (mul_pos (by norm_num) a.he)
private lemma grows (c : ℝ) : ∀ᶠ m : ℕ in atTop, c ≤ m*a.E :=
 (tendsto_natCast_atTop_atTop.atTop_mul_const a.he).eventually (eventually_ge_atTop _)
private structure Offset (m:ℕ) where
 D:a.r.F
 ne:(D:Qbar)≠0
 arch (z:AbsPlace) (hz:z.IsArch):
  growth D (.inl z) ∈
   Set.Icc (m*(a.q (.inl z)+7*a.E)) (m*(a.q (.inl z)+9*a.E))
 integral (z:AbsPlace) (hz : ¬ z.IsArch):z.abs D≤1
 low (z:AbsPlace) (hz:z.base=two):z.abs D≤exp (-(m*a.E))
private lemma balanced : ∀ᶠ m in atTop,Nonempty (a.Offset m):=by
 let p:=a.q+(8*a.E)•Pole.H
 have hp:p.Valid a.r.F:=a.valid.add (Pole.Valid.H.smul _)
 have wide:2*a.E≤p.width:=by
  simp [p]; linarith only [a.he,width_nonneg a.nn]
 let u:=p-p.width•atBase two
 have hu:u.Valid a.r.F:=hp.sub (Pole.Valid.smul ⟨isPin_atBase _,atLevel_atBase _ _⟩ _)
 have uf (z:AbsPlace) (hz : ¬ z.IsArch):
   u (.inl z) = -(p.width*atBase two (.inl z)):=by
  simp [u,p,a.vanish hz,H_inl,hz]
 have h:=Count.balance_spec hu (by simp [u])
 obtain ⟨b,_,_,hb⟩:=h.error
 obtain ⟨c,hc⟩:=b.finite_range.bddAbove
 filter_upwards [a.grows c] with m hm
 have err (x):=abs_le.mp ((hb m x).trans ((hc ⟨x,rfl⟩).trans hm))
 refine ⟨⟨⟨_,h.mem m⟩,h.nonzero m,?_,?_,?_⟩⟩
 · intro z hz
   specialize err (.inl z)
   have e:u (.inl z)=a.q (.inl z)+8*a.E:=by
    simp [u,p,H_inl,hz,atBase_inl,show z.base≠two from fun h => not_arch h hz]
   rw [Pole.sub_apply,Pole.smul_apply,e] at err
   constructor <;> dsimp <;> linarith only [err]
 · intro z hz
   exact (h.finite m z hz).1 (by
    rw [uf z hz]; exact neg_nonpos.mpr (mul_nonneg ((mul_nonneg (by norm_num) a.he.le).trans wide) (atBase_nonneg _ _)))
 · intro z hz
   specialize err (.inl z)
   rw [Pole.sub_apply,Pole.smul_apply,uf z (not_arch hz),atBase_inl,ite_eq_left hz] at err
   apply ((Fits.self _ z).trans (exp_le_exp.mpr _))
   dsimp
   linarith only [err,mul_le_mul_of_nonneg_left wide (Nat.cast_nonneg (α:=ℝ) m)]
end Aim
end Focus
private structure Trial (a:Aim) (g:Groups) (b m:ℕ) extends a.Offset m where
 b_pos:0<b
 h_small:4*g.h*a.cap≤a.E
 j_ok:8≤g.J
 pos : 0 < m
 big : 1 ≤ m * a.E
 size (i) : pad (g.center i) ≤ m*a.E
namespace Trial
variable {a:Aim} {g:Groups} {b m:ℕ} (t:Trial a g b m) {z:AbsPlace}
include t
private lemma mp : (0:ℝ) < m := by exact_mod_cast t.pos
private lemma grow_up:
  (growth t.D)⁺ ≤ (m:ℝ)•(a.q+(9*a.E)•Pole.H):=by
 have nn:=smul_nonneg t.mp.le (add_nonneg a.nn
  (smul_nonneg (mul_nonneg (by norm_num:(0:ℝ)≤9) a.he.le) H_nonneg))
 refine sup_le ?_ nn
 rintro (z|x)
 · by_cases h:z.IsArch
   · simpa [H_inl,h,mul_add] using (t.arch z h).2
   · exact le_trans (by rw [growth_inl]; exact log_nonpos (z.abs.nonneg _) (t.integral z h)) (nn _)
 · rw [growth_inr]; exact nn _
private def x (i:g.Seat):a.r.F:=t.D*g.center i
private def y (i j):=1+(t.x i + -t.x j)
private lemma diff (i j):(↑(t.x i + -t.x j):Qbar) =
  (t.D:Qbar)*((g.center i-(g.center j:ℤ):ℤ):Qbar):=by
 simp [x]; ring
private lemma x_grows (i):((m:ℝ)•(a.q+(10*a.E)•Pole.H)).Fits (t.x i):=by
 have hc : log (g.center i) ≤ m*a.E := by
  apply (log_le_self (Nat.cast_nonneg _)).trans
  have h:=t.size i
  unfold pad at h
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (g.center i)]
 have h:=((fits_posPart_growth _).mono t.grow_up).mul (fits_natCast (g.center i))
 unfold x; push_cast
 refine h.mono ?_
 rw [smul_add,smul_add (m:ℝ) a.q,add_assoc,smul_smul,smul_smul,← add_smul]
 exact add_le_add le_rfl (smul_le_smul_of_nonneg_right (by linarith only [hc]) H_nonneg)
private lemma y_coe (i j):(↑(t.y i j):Qbar)=1 + ↑(t.x i + -t.x j):=rfl
private lemma envelope (n:ℝ) (hn:0≤n):
  0≤(m:ℝ)•(a.q+(n*a.E)•Pole.H):=
 smul_nonneg t.mp.le (add_nonneg a.nn (smul_nonneg (mul_nonneg hn a.he.le) H_nonneg))
private lemma y_fit (i j):((m:ℝ)•(a.q+(14*a.E)•Pole.H)).Fits (t.y i j):=by
 have hx:=(t.x_grows i).add (t.x_grows j).neg
 rw [t.y_coe]
 refine ((Fits.one.mono (add_nonneg (t.envelope _ (by norm_num:(0:ℝ)≤10))
  (smul_nonneg (log_nonneg (by norm_num:(1:ℝ)≤2)) H_nonneg))).add hx).mono ?_
 rw [smul_add,smul_add (m:ℝ) a.q,add_assoc,add_assoc,smul_smul,smul_smul,
  ← add_smul, ← add_smul]
 refine add_le_add le_rfl (smul_le_smul_of_nonneg_right ?_ H_nonneg)
 linarith only [log_le_self (by norm_num:(0:ℝ)≤2),t.big]
private lemma far (hz:z.IsArch) {d:ℤ} (hd:d≠0):
  exp (m*(a.q (.inl z)+6*a.E))≤z.abs (1+(t.D:Qbar)*d):=by
 let w:=m*(a.q (.inl z)+6*a.E)
 have w0:0≤w:=mul_nonneg t.mp.le (add_nonneg (a.nn _)
  (mul_nonneg (by norm_num) a.he.le))
 have hd0:exp (w+1)≤z.abs t.D:=by
  rw [← le_log_iff_exp_le (z.abs.pos_iff.mpr t.ne), ← growth_inl]
  exact le_trans (by unfold w; linarith only [t.big]) (t.arch z hz).1
 change exp w≤_
 rw [← add_le_add_iff_right (1:ℝ)]
 calc
  exp w+1≤exp (w+1):=by
   rw [exp_add]
   linarith only [one_le_exp_iff.mpr w0,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos w).le]
  _≤z.abs t.D:=hd0
  _≤z.abs (1+(t.D:Qbar)*d + -1):=by
   rw [add_right_comm,add_neg_cancel,zero_add,map_mul,hz.abs_intCast]
   exact le_mul_of_one_le_right (z.abs.nonneg _) (by exact_mod_cast Int.one_le_abs hd)
  _≤_:=by simpa using z.abs.add_le (1+(t.D:Qbar)*d) (-1)
private lemma far_two (z:AbsPlace):2≤exp (m*(a.q (.inl z)+6*a.E)):=by
 apply (add_one_le_exp _).trans'
 have h : 0 ≤ m * a.q (.inl z) := mul_nonneg t.mp.le (a.nn _)
 linarith only [h,t.big]
private lemma y_far {i j} (ij:i≠j) (hz:z.IsArch):
  exp (m*(a.q (.inl z)+6*a.E))≤z.abs (t.y i j):=by
 rw [t.y_coe,t.diff]
 exact t.far hz (sub_ne_zero.mpr (by exact_mod_cast g.distinct.ne ij))
private lemma y_pos (i j) (z:AbsPlace):0<z.abs (t.y i j):=by
 rcases eq_or_ne i j with rfl|ij
 · simp [y]
 obtain ⟨z',h⟩:=AbsPlace.surjective_res a.r.F (.infinite a.v)
 have hz':=AbsPlace.isArch_of_res h
 exact z.abs.pos_iff.mpr (z'.abs.pos_iff.mp ((exp_pos _).trans_le (t.y_far ij hz')))
private lemma y_diff (hz : ¬ z.IsArch) (i j):
  z.abs ↑(t.x i + -t.x j)≤z.abs t.D:=by
 rw [t.diff,map_mul]
 exact mul_le_of_le_one_right (z.abs.nonneg _) (AbsPlace.abs_intCast_le_one hz _)
private lemma y_one (hz : ¬ z.IsArch) (hz':z.abs t.D<1) (i j):
  z.abs (t.y i j)=1:=by
 rw [t.y_coe,(AbsPlace.nonarch hz).add_eq_left_of_lt z.abs.map_neg,map_one]
 rw [map_one]
 exact (t.y_diff hz i j).trans_lt hz'
private lemma y_two (hz:z.base=two) (i j):
  z.abs (t.y i j)=1:=
 t.y_one (not_arch hz) ((t.low z hz).trans_lt
  (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos t.mp a.he)))) i j
private lemma node_collision (hz : ¬ z.IsArch) {i j} (hy:z.abs (t.y i j)<1):
  z.abs (node (g.center i) t.D-g.center j)=z.abs (t.y i j):=by
 have hd:z.abs t.D=1:=
  (t.integral z hz).eq_or_lt.resolve_right (fun h => hy.ne (t.y_one hz h i j))
 rw [← mul_one (z.abs _), ← hd, ← map_mul,t.y_coe,t.diff]
 congr 1
 unfold node
 rw [sub_mul,add_mul,inv_mul_cancel₀ t.ne]
 push_cast
 ring
private def tick (i j):=growth (t.y i j)
private lemma tick_floor {i j} (ij:i≠j) (hz:z.IsArch):
  m*(a.q (.inl z)+6*a.E)≤t.tick i j (.inl z):=by
 rw [tick,growth_inl]
 exact (le_log_iff_exp_le (t.y_pos i j z)).mpr (t.y_far ij hz)
private lemma tick_arch (hz:z.IsArch) (i j):0≤t.tick i j (.inl z):=by
 rcases eq_or_ne i j with rfl|ij
 · simp [tick,y]
 exact le_trans (mul_nonneg t.mp.le (add_nonneg (a.nn _)
  (mul_nonneg (by norm_num) a.he.le))) (t.tick_floor ij hz)
private lemma tick_finite (hz : ¬ z.IsArch) (i j):t.tick i j (.inl z)≤0:=by
 have h:=(t.y_fit i j).growth_le (t.envelope _ (by norm_num))
 simpa [tick,H_inl,hz,a.vanish hz] using h (.inl z)
private lemma tick_two (hz:z.base=two) (i j):t.tick i j (.inl z)=0:=by
 rw [tick,growth_inl,t.y_two hz,log_one]
omit t in
private lemma endpoint {p:Pole} {F:Level} (hp:p.AtLevel F) (hn:0≤p) (v:Place F):
  p.down F v*(Cell.place F v).pole.width≤p.width:=by
  rw [← width_smul]
  apply width_le_width
  rintro (z|x)
  · rw [Pole.smul_apply,Cell.place_pole_inl]
    split
    · rw [mul_one,← ‹_=v›, hp.down_res]
    · rw [mul_zero]; exact hn _
  · rw [Pole.smul_apply,Cell.isPin_place _ _ x,mul_zero]; exact hn _
omit t in
private lemma valid_loss {F:Level} (x:F):(growth x)⁻.Valid F:=
 (Pole.Valid.neg ⟨isPin_growth _,growth_atLevel x⟩).sup .zero
private lemma depth_limit (i j) (v:Place a.r.F):
  (t.tick i j)⁻.down a.r.F v/m*(Cell.place a.r.F v).pole.width ≤
   a.q.width+14*a.E:=by
 rw [div_mul_eq_mul_div,div_le_iff₀' t.mp]
 apply (endpoint (valid_loss (t.y i j)).2 (negPart_nonneg _) v).trans
 rw [width_negPart_growth]
 simpa [mul_add] using (t.y_fit i j).hgt_le (t.envelope _ (by norm_num))
private lemma h_upper:g.h≤(8:ℝ)⁻¹:=inv_anti₀ (by norm_num) (by exact_mod_cast t.j_ok)
private lemma h_slack:0<1-3*g.h:=by linarith only [t.h_upper]
private lemma arch_num {x r:ℝ} (hx:x≤a.s)
  (hr:m*(x+6*a.E)≤r):
  -(1-5*g.h)*r+(2-7*g.h) ≤ -(m*x):=by
 have h:5*g.h*(x+6*a.E)≤2*a.E:=by
  have h1:x+6*a.E≤a.cap:=add_le_add hx
   (mul_le_mul_of_nonneg_right (by norm_num) a.he.le)
  linarith only [mul_le_mul_of_nonneg_left h1 g.h_bounds.1.le,t.h_small,a.he]
 linarith only [g.h_bounds.1,mul_le_mul_of_nonneg_left h t.mp.le,t.big,
  mul_le_mul_of_nonneg_left hr (show 0≤1-5*g.h by linarith only [t.h_upper])]
private def l (_:Trial a g b m):=g.J-4
private lemma l_mul:g.h*t.l=(1:ℝ)-4*g.h:=by
 rw [l,Nat.cast_sub ((show 4≤8 from by decide).trans t.j_ok),mul_sub,Groups.h,
  inv_mul_cancel₀ (by have:=t.j_ok; positivity)]
 push_cast; ring
private lemma expense {i j} (ij:i≠j) (z:AbsPlace):
  let r:=t.tick i j (.inl z)
  g.h*(|r| - t.l*r+(1+2*t.l)*Pole.H (.inl z)) ≤
   (1-3*g.h)*r⁻-m*a.q (.inl z):=by
 intro r
 rw [mul_add,mul_sub,← mul_assoc _ _ r,t.l_mul]
 rw [H_inl]; split
 · rename_i hz
   have hr:0≤r:=t.tick_arch hz i j
   rw [abs_of_nonneg hr,negPart_eq_zero.mpr hr,mul_zero,zero_sub]
   exact (t.arch_num (a.small z) (r:=r) (t.tick_floor ij hz)).trans'
    (by linarith only [t.l_mul])
 · rename_i hz
   have hr:r≤0:=t.tick_finite hz i j
   rw [abs_of_nonpos hr,show r⁻ = -r from max_eq_left (neg_nonneg.mpr hr),a.vanish hz]
   exact le_of_eq (by ring)
end Trial
private def Probe.Cross (r:Probe) (z z':AbsPlace):Prop:=
 z'.res r.F=r.image (z.res r.F)
namespace Probe.Cross
variable {r:Probe} {z z':AbsPlace}
private lemma av (h:r.Cross z z') (x:r.F):z'.abs (r.g⁻¹ x)=z.abs x:=by
 rw [← AbsPlace.abs_res,h,image,Place.abs_smul,AlgEquiv.symm_apply_apply,AbsPlace.abs_res]
private lemma base (h:r.Cross z z'):z'.base=z.base:=by
 rw [← z'.below r.F,h,image,Place.below_smul,z.below]
private lemma arch (h:r.Cross z z'):z'.IsArch ↔ z.IsArch:=by
 rw [AbsPlace.IsArch,h.base]; rfl
private lemma hh (h:r.Cross z z'):Pole.H (.inl z')=Pole.H (.inl z):=by
 by_cases hz:z.IsArch
 · simp only [H_inl,if_pos hz,if_pos (h.arch.mpr hz)]
 · simp only [H_inl,if_neg hz,if_neg (mt h.arch.mp hz)]
private lemma price {a:Aim} (h:a.r.Cross z z'):
  a.r.price (.infinite a.v) a.s (.inl z')=a.r.ρ*a.q (.inl z):=by
 unfold Cross at h
 simp [Probe.price,Aim.q,Cell.place_pole_inl,h,image]
end Probe.Cross
private lemma Probe.pre (r:Probe) (z':AbsPlace) : ∃ z,r.Cross z z':=by
 obtain ⟨z,hz⟩:=AbsPlace.surjective_res r.F (r.g•z'.res r.F)
 dsimp at hz
 exact ⟨z,by rw [Cross,hz,image,inv_smul_smul]⟩
namespace Trial
variable {a:Aim} {g:Groups} {b m:ℕ} (t:Trial a g b m)
variable {z z':AbsPlace}
private def c (_:Trial a g b m):=a.r.ρ/m
private lemma cp:0<t.c:=div_pos a.r.ρ_pos t.mp
private lemma c_mul:t.c*m=a.r.ρ:=div_mul_cancel₀ _ t.mp.ne'
private def loss (i j):=
 (t.c*(1-3*g.h))•(growth (a.r.g⁻¹ (t.y i j)))⁻
private lemma effective (i j):Effective a.r.F (t.loss i j):=
 Effective.smul ⟨valid_loss _,negPart_nonneg _⟩ (mul_pos t.cp t.h_slack).le
private lemma loss_eval (i j) (h:a.r.Cross z z'):
  t.loss i j (.inl z')=(t.c*(1-3*g.h))*(t.tick i j (.inl z))⁻:=by
 rw [loss,Pole.smul_apply,negPart_apply,growth_inl,h.av,tick,growth_inl]
private def auxiliary (_:Trial a g b m):=a.r.ρ*g.h*a.E*b
private lemma aux_pos:0<t.auxiliary:=
 mul_pos (mul_pos (mul_pos a.r.ρ_pos g.h_bounds.1) a.he) (by exact_mod_cast t.b_pos)
private def plan:BudgetPlan a.r.F g.Seat where
 d:=a.r.price (.infinite a.v) a.s
 e:=t.auxiliary•atBase two
 w:=t.loss
 d_eff:=(Effective.place _ _).smul (mul_pos a.r.ρ_pos a.hs).le
 e_eff:=Effective.smul ⟨⟨isPin_atBase _,atLevel_atBase _ _⟩,atBase_nonneg _⟩ t.aux_pos.le
 w_eff:=t.effective
 w_sep i j:=by
  refine le_antisymm ?_ (le_inf (smul_nonneg t.aux_pos.le (atBase_nonneg _)) (t.effective _ _).nonneg)
  rintro (z'|x)
  · obtain ⟨z,h⟩:=a.r.pre z'
    rw [Pole.inf_apply,t.loss_eval _ _ h,Pole.smul_apply,atBase_inl,h.base]
    split
    · simp [t.tick_two ‹_›]
    · simp
  · simp [isPin_atBase _ x]
private lemma aux_loc (hz:0<t.plan.e (.inl z')):z'.base=two:=by
 by_contra h
 simp [plan,atBase_inl,h] at hz
private lemma crossed_y (i j) (h:a.r.Cross z z'):
  z'.abs ↑(1+(a.r.g⁻¹ (t.x i) + -(a.r.g⁻¹ (t.x j))))=z.abs (t.y i j):=by
 rw [← h.av,y,map_add,map_one,map_add,map_neg]
private def resources:Resources t.plan (b+1) where
 rate:=t.c*g.h
 pos:=mul_pos t.cp g.h_bounds.1
 l:=t.l
 x i:=a.r.g⁻¹ (t.x i)
 far i z' hz:=by
  obtain ⟨z,h⟩:=a.r.pre z'
  have hd : -(g.center i:ℤ)≠0:=by unfold Groups.center; omega
  have hf:=t.far (h.arch.mp hz) hd
  rw [show 1 + -(a.r.g⁻¹ (t.x i))=a.r.g⁻¹ (1 + -t.x i) by rw [map_add,map_one,map_neg],h.av]
  exact (t.far_two z).trans (by simpa [x] using hf)
 expense {i j} hij z':=by
  obtain ⟨z,h⟩:=a.r.pre z'
  refine ⟨t.tick i j (.inl z), ?_, ?_, ?_⟩
  · rw [t.crossed_y _ _ h,tick,growth_inl,exp_log (t.y_pos ..)]
  · intro hz
    exact (t.far_two z).trans (exp_le_exp.mpr (t.tick_floor hij (h.arch.mp hz)))
  · simp only [Pole.sub_apply,plan]
    rw [t.loss_eval _ _ h,h.price,h.hh,mul_assoc, ← t.c_mul,mul_assoc,mul_assoc,← mul_sub]
    exact mul_le_mul_of_nonneg_left (t.expense hij z) t.cp.le
 close z' hz:=by
  obtain ⟨z,h⟩:=a.r.pre z'
  have hh:z.base=two:=h.base ▸ t.aux_loc hz
  refine ⟨not_arch (t.aux_loc hz),m*a.E,mul_pos t.mp a.he, ?_, ?_⟩
  · intro i
    rw [h.av,x]; push_cast
    rw [map_mul]
    exact le_trans (mul_le_of_le_one_right (z.abs.nonneg _)
     (AbsPlace.abs_natCast_le_one (not_arch hh) _)) (t.low z hh)
  · simp [plan,auxiliary,atBase_inl,t.aux_loc hz,← t.c_mul]
    exact le_of_eq (by ring)
private lemma tick_down (i j) (z:AbsPlace):
  (t.tick i j)⁻.down a.r.F (z.res _)=(t.tick i j (.inl z))⁻:=
 (valid_loss (t.y i j)).2.down_res z
private lemma loss_down (i j) (v:Place a.r.F):
  (t.loss i j).down _ (a.r.image v) =
   (t.c*(1-3*g.h))*(t.tick i j)⁻.down a.r.F v:=by
 obtain ⟨z,rfl⟩:=AbsPlace.surjective_res a.r.F v
 obtain ⟨z',hz'⟩:=AbsPlace.surjective_res a.r.F (a.r.image (z.res _))
 dsimp at hz' ⊢
 rw [← hz',(t.effective i j).valid.2.down_res,t.tick_down]
 exact t.loss_eval _ _ hz'
include t in
private lemma tip (i):(m:ℝ)⁻¹*pad (g.center i)≤a.E:=
 (inv_mul_le_iff₀ t.mp).mpr (t.size i)
private lemma pay (i):
  (m:ℝ)⁻¹•((growth t.D)⁺ + pad (g.center i)•Pole.H) ≤
   a.r.drop (.infinite a.v) a.s (16*a.E):=by
 apply (smul_le_smul_of_nonneg_left (add_le_add t.grow_up le_rfl)
  (inv_pos.mpr t.mp).le).trans
 rw [smul_add,inv_smul_smul₀ t.mp.ne',add_assoc,smul_smul,← add_smul]
 exact add_le_add le_rfl (smul_le_smul_of_nonneg_right
  (by linarith only [t.tip i,a.he]) H_nonneg)
private lemma collision {w} (hw:a.limit≤w) (i j) (v:Place a.r.F)
  (hv:0<(t.loss i j).down _ (a.r.image v)):
  (∃ v',v=Place.finite v') ∧
  ∃ u:ℝ,0<u∧u*(Cell.place a.r.F v).pole.width+(m:ℝ)⁻¹*pad (g.center j)<w ∧
   (t.loss i j).down _ (a.r.image v)<a.r.ρ*((g.a-g.h)*u) ∧
   ∀ z:AbsPlace,z.res _=v →
    z.abs (node (g.center i) t.D-g.center j)≤exp (-(u/(m:ℝ)⁻¹)):=by
 rw [t.loss_down] at hv ⊢
 have hp:=pos_of_mul_pos_right hv (mul_pos t.cp t.h_slack).le
 have hu:=div_pos hp t.mp
 have neg (z:AbsPlace) (hz:z.res _=v):t.tick i j (.inl z)<0:=
  negPart_pos_iff.mp (by rw [← t.tick_down,hz]; exact hp)
 have fin (z:AbsPlace) (hz:z.res _=v) : ¬ z.IsArch:=
  fun ha => (neg z hz).not_ge (t.tick_arch ha i j)
 refine ⟨?_,_,hu, ?_, ?_, ?_⟩
 · obtain ⟨z,rfl⟩:=AbsPlace.surjective_res a.r.F v
   exact AbsPlace.finite_of_not_isArch (fin z rfl) _
 · rw [a.limit_eq] at hw
   linarith only [t.depth_limit i j v,t.tip j,hw,a.he]
 · rw [c,mul_assoc,div_mul_eq_mul_div,mul_div_assoc,mul_div_assoc]
   exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    (by unfold Groups.a; linarith only [g.h_bounds.1]) hu) a.r.ρ_pos
 · intro z hz
   have hn:=neg z hz
   have hy:=hn
   rw [tick,growth_inl,log_neg_iff (t.y_pos i j z)] at hy
   rw [t.node_collision (fin z hz) hy,div_inv_eq_mul,div_mul_cancel₀ _ t.mp.ne', ← hz,t.tick_down,
    negPart_eq_neg.mpr hn.le,neg_neg]
   exact Fits.self _ _
end Trial
private lemma valid_smul {p} (hp:Collision.Valid p) {r:ℝ} (hr:0<r):Collision.Valid (r•p):=
 ⟨hp.1.smul _,(smul_nonneg hr.le hp.2.le).lt_of_ne (smul_ne_zero hr.ne' hp.2.ne').symm⟩
private def Aim.d (a:Aim):=(a.r.price (.infinite a.v) a.s).width
private def Aim.cost (a:Aim) (w:ℝ) (J b N:ℕ):ℝ:=
 J*(↑(b+1:ℕ)/N+(a.r.ρ*w)/(a.r.ρ*(J:ℝ)⁻¹*a.E*b))*a.d
private def Aim.supplement (a:Aim) (g:Groups) (u:ℝ):=
 2*u*a.d+g.J*(a.r.ρ*u)
namespace Trial
variable {a:Aim} {g:Groups} {b m:ℕ} (t:Trial a g b m)
variable {w:ℝ} (hw:a.limit≤w) {u:ℝ} (hu:u∈Set.Ioc (0:ℝ) w)
variable (hf : ∀ i,(m:ℝ)⁻¹*pad (g.center i)≤u^2)
private def test:Test a.r a.v a.s (16*a.E) w where
 s_pos:=a.hs
 target:=by
  have h:=valid_smul ⟨isPin_H,H_pos⟩ (mul_pos (by norm_num:(0:ℝ)<16) a.he)
  exact ⟨a.valid.1.add h.1,add_pos_of_nonneg_of_pos a.nn h.2⟩
 η:=(m:ℚ)⁻¹
 pos:=by have:=t.pos; positivity
 g:=g
 u:=u
 narrow:=hu
 small:=by simpa
 p:=t.plan
 b:=b+1
 res:=t.resources
 d:=rfl
 e_pos:=by simpa [plan] using t.aux_pos
 D:=t.D
 D_ne:=t.ne
 pay:=by simpa using t.pay
 collision:=by simpa [plan] using t.collision hw
private lemma score:(t.test hw hu hf).score=a.cost w g.J b g.N+a.supplement g u:=by
 simp [test,Test.score,Aim.cost,Aim.supplement,Aim.d,plan,auxiliary,Groups.h]
end Trial
private lemma cost_small (a:Aim) (w:ℝ) (J:ℕ) (pos:0<J):
  Tendsto (fun b => a.cost w J b ((b+1)^2)) atTop (𝓝 0):=by
 have inv:Tendsto (fun b:ℕ => (↑(b+1:ℕ):ℝ)⁻¹) atTop (𝓝 0):=
  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop
 have pos':0<a.r.ρ*(J:ℝ)⁻¹*a.E:=mul_pos (mul_pos a.r.ρ_pos (by positivity)) a.he
 have k:=((inv.add ((tendsto_natCast_atTop_atTop.const_mul_atTop pos').const_div_atTop
  (a.r.ρ*w))).const_mul (J:ℝ)).mul_const a.d
 rw [add_zero,mul_zero,zero_mul] at k
 refine k.congr (fun b => ?_)
 rw [Aim.cost,Nat.cast_pow,sq,div_mul_eq_div_div (↑(b+1:ℕ):ℝ),
  div_self (by positivity),one_div]
private lemma small_test (a:Aim) {w ε:ℝ} (hw:a.limit≤w) (he:0<ε):
  ∃ t:Test a.r a.v a.s (16*a.E) w,t.score<ε:=by
 have inv:=(tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
 have hj:=(inv.const_mul 4).mul_const a.cap; rw [mul_zero,zero_mul] at hj
 obtain ⟨J,hJ,small⟩:=((eventually_ge_atTop 8).and (hj.eventually (ge_mem_nhds a.he))).exists
 obtain ⟨b,bJ,hb⟩:=((eventually_ge_atTop J).and
  ((cost_small a w J (by omega)).eventually (gt_mem_nhds he))).exists
 have b0:0<b:=by omega
 let g:Groups:=⟨(b+1)^2,J,bJ.trans (by nlinarith),by omega⟩
 change a.cost w g.J b g.N<ε at hb
 have hu:=(((inv.const_mul 2).mul_const a.d).add
  ((inv.const_mul a.r.ρ).const_mul (g.J:ℝ))).const_add (a.cost w g.J b g.N)
 simp only [mul_zero,zero_mul,add_zero] at hu
 obtain ⟨u,hu,cost⟩ : ∃ u∈Set.Ioc (0:ℝ) w,a.cost w g.J b g.N+a.supplement g u<ε:=by
  obtain ⟨n,p,l,c⟩:=((eventually_gt_atTop 0).and
   ((inv.eventually (ge_mem_nhds (a.limit_pos.trans_le hw))).and
    (hu.eventually (gt_mem_nhds hb)))).exists
  exact ⟨(n:ℝ)⁻¹,⟨by positivity,l⟩,c⟩
 have ht : ∀ᶠ m in atTop,Nonempty (Trial a g b m):=by
  filter_upwards [eventually_gt_atTop 0,a.balanced,a.grows 1,
   eventually_all.mpr fun i => a.grows (pad (g.center i))] with m mp hoff big size
  obtain ⟨off⟩:=hoff
  exact ⟨off,b0,small,hJ,mp,big,size⟩
 have hf : ∀ᶠ m:ℕ in atTop, ∀ i,(m:ℝ)⁻¹*pad (g.center i)≤u^2:=by
  refine eventually_all.mpr fun i => ?_
  have h:=inv.mul_const (pad (g.center i))
  rw [zero_mul] at h
  exact h.eventually (ge_mem_nhds (pow_pos hu.1 _))
 obtain ⟨m,⟨t⟩,hf⟩:=(ht.and hf).exists
 exact ⟨t.test hw hu hf,by rw [t.score]; exact cost⟩
lemma detect {A:H.Arith} [H.Shifts A] [H.Good A] (T:Tape A) [T.Good]
  (L : ∀ η,0<η → Lens T η) (M:World A):T.Detection:=by
 apply of_arch
 intro r v s δ hs hd
 let a:Aim:=⟨r,v,s,δ/16,hs,by positivity⟩
 rw [show δ=16*a.E from (show δ=16*(δ/16) from by ring)]
 intro w hw
 apply tendsto_order.2
 constructor
 · intro c hc
   exact .of_forall (fun _ => hc.trans_le (r.leak_nonneg ..))
 · intro c hc
   obtain ⟨t,ht⟩:=small_test a hw.le hc
   exact t.bound (L _ t.pos) (M.data _) _ ht
end BSD.P2.Detection
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter
open scoped Classical
namespace BSD.P2.Assembly
open CurveBSD.BSD.P2.H SharedCat
variable {ι:Type} {P:ι → Pencil} {r:Factorial} {a:ι → ℚ} {t:Tariff}
structure Batch (r:Factorial) (P:ι → Pencil) (a:ι → ℚ) (t:Tariff) (i:Index ι) where
 Ω:Window i
 axes:Finset ι
 includes:i.2.2⊆axes
 s:Station (reference r (P∘(Subtype.val:axes → _)) (a∘Subtype.val)) t Ω.W
 coin:s.A.C
 [neutral:Neutral coin]
 equalize:P2.H.mass coin=(Fintype.card Ω.E:ℝ)⁻¹
noncomputable instance projection2721L41p1:BsdAux.TypeOf (@Batch.neutral) := @Batch.neutral
namespace Batch
variable {i:Index ι} (b:Batch r P a t i)
def seat (v:ℝ) (e:b.Ω.E):Seat:=
 ⟨b.Ω.prior v e,b.Ω.big v e,b.Ω.pin v e⟩
abbrev obj (v:ℝ):b.s.A.C:=
 ⨁ fun e => b.s.obj (b.seat v e) ⊗ b.coin
def tab (v:ℝ):Table (P∘(Subtype.val:b.axes → _)) (Cut (b.obj v)):=
 Table.merge (pack (fun _ => b.coin)) (fun e => b.s.lot (b.seat v e))
lemma width_seat (v e):
  b.Ω.W-(b.seat v e).prior.width=small i v:=by
 dsimp [seat]; rw [b.Ω.width]; ring
lemma deal (v:ℝ):
  Deal (reference r (P∘(Subtype.val:b.axes → _)) (a∘Subtype.val)) t (small i v) (cutTests _) (b.tab v):=by
 refine pack_deal _ ?_ (fun e => ?_)
 · simp [b.equalize]
 · simpa only [b.width_seat] using b.s.deal_lot (b.seat v e)
lemma tab_zero (v:ℝ):(b.tab v).cut 0=⊤:=by
 simp [tab,Table.merge,b.s.zero_lot,pack_top]
lemma mass_obj (v):P2.H.mass (b.obj v)=(small i v)⁺ := by
 have h:=(b.deal v).models.size_eq le_rfl
 rw [tab_zero,size_top,Pole.width_zero,sub_zero] at h
 exact h
variable {u v w:ℝ} {Q D:Pole}
def center (v:ℝ):Cut (b.obj v):=
 pack (fun _ => b.coin) (fun e => if e∈b.Ω.core then ⊤ else ⊥)
lemma size_center (v:ℝ):
  size (b.center v)=(small i v)⁺ * ((b.Ω.core.card:ℝ)/Fintype.card b.Ω.E):=by
 rw [center,size_pack]
 have aux (e:b.Ω.E):
   size (if e∈b.Ω.core then (⊤:Cut (b.s.obj (b.seat v e))) else ⊥) =
    if e∈b.Ω.core then (small i v)⁺ else 0:=by
  split
  · rw [size_top]; exact (b.s.mass_obj _).trans (congrArg _ (b.width_seat ..))
  · exact size_bot
 simp_rw [aux,b.equalize, ← Finset.sum_mul, ← Finset.sum_filter]
 simp
 ring
def Hit (u v:ℝ) (Q:Pole) (e f:b.Ω.E):=
 (b.seat u e).prior=(b.seat v f).prior+Q
def HitCore (u v:ℝ) (Q:Pole):=
 ∀ e∈b.Ω.core, ∃ f,b.Hit u v Q e f
private lemma uniq {e f f':b.Ω.E} (h:b.Hit u v Q e f) (k:b.Hit u v Q e f'):f=f':=
 b.Ω.inj v (add_right_cancel (h.symm.trans k))
abbrev inj (v e):b.s.obj (b.seat v e) ⊗ b.coin ⟶ b.obj v:=
 biproduct.ι (fun j => b.s.obj (b.seat v j) ⊗ b.coin) e
abbrev lane (u v e f):=
 b.s.lane (b.seat u e) (b.seat v f) ▷ b.coin
def incl (u v:ℝ) (Q:Pole):b.obj u ⟶ b.obj v:=
 biproduct.desc (fun e =>
  if h : ∃ f,b.Hit u v Q e f then b.lane u v e h.choose ≫ b.inj v h.choose else 0)
private lemma incl_hit {e f} (h:b.Hit u v Q e f):
  b.inj u e ≫ b.incl u v Q=b.lane u v e f ≫ b.inj v f:=by
 have k : ∃ f,b.Hit u v Q e f:=⟨f,h⟩
 rw [inj,incl,biproduct.ι_desc,dite_eq_left k,b.uniq k.choose_spec h]
lemma incl_zero (u:ℝ):b.incl u u 0=𝟙 _:=by
 refine biproduct.hom_ext' _ _ fun e => ?_
 have h:b.Hit u u 0 e e:=(add_zero _).symm
 rw [b.incl_hit h,lane,b.s.lane_id]
 simp
private lemma pack_low {v} (x : ∀ e,Cut (b.s.obj (b.seat v e))) (e):
  pushCut (b.inj v e) ((BSD.P2.H.tensorCut (x e) ⊤))≤pack (fun _ => b.coin) x:=
 pushCut_le_blocks (X:=fun j => b.s.obj (b.seat v j) ⊗ b.coin) (fun j => (BSD.P2.H.tensorCut (x j) ⊤)) e
private lemma pack_high {v} {x : ∀ e,Cut (b.s.obj (b.seat v e))} {K:Cut (b.obj v)}
  (h : ∀ e,pushCut (b.inj v e) ((BSD.P2.H.tensorCut (x e) ⊤))≤K):
  pack (fun _ => b.coin) x≤K:=
 Finset.sup_le (fun e _ => h e)
private lemma kill {Z:b.s.A.C} (f:b.obj v ⟶ Z)
  (hf : ∀ e∈b.Ω.core,b.inj v e ≫ f=0):
  pushCut f (b.center v)≤⊥:=by
 rw [pushCut_le_iff]
 apply pack_high
 intro e
 rw [← pushCut_le_iff, ← pushCut_comp]
 split
 · rename_i he; rw [hf e he,pushCut_zero]
 · rw [bot_tensorCut,pushCut_bot]
lemma incl_add (hq:0≤Q) (hd:0≤D)
  (h:b.HitCore u v Q) (k:b.HitCore u w (Q+D)):
  pushCut ((b.incl u v Q ≫ b.incl v w D)-b.incl u w (Q+D))
   (b.center u)≤⊥:=by
 apply b.kill
 intro e he
 obtain ⟨f,hf⟩:=h e he
 obtain ⟨z,hz⟩:=k e he
 have mid:b.Hit v w D f z:=by
  apply add_right_cancel (b:=Q)
  rw [← hf,hz]
  abel
 have step:=b.s.lane_add (hf.ge.trans' (le_add_of_nonneg_right hq))
  (mid.ge.trans' (le_add_of_nonneg_right hd))
 rw [Preadditive.comp_sub, ← Category.assoc,b.incl_hit hf,
  Category.assoc,b.incl_hit mid,b.incl_hit hz, ← Category.assoc]
 unfold lane
 rw [← comp_whiskerRight,step,sub_self]
structure Wrap (v:ℝ) (a c:Cut (b.obj v)):Prop where
 le:a≤c
 core:c⊓b.center v≤a
private lemma inch (hback:b.HitCore v u (-Q))
  (x : ∀ e,Cut (b.s.obj (b.seat u e)))
  (y : ∀ f,Cut (b.s.obj (b.seat v f)))
  (walk : ∀ {e f},b.Hit u v Q e f →
   pushCut (b.s.lane (b.seat u e) (b.seat v f)) (x e)=y f):
  b.Wrap v
   (pushCut (b.incl u v Q) (pack (fun _ => b.coin) x))
   (pack (fun _ => b.coin) y):=by
 have on {e f} (h:b.Hit u v Q e f):
   pushCut (b.incl u v Q) (pushCut (b.inj u e) ((BSD.P2.H.tensorCut (x e) ⊤))) =
   pushCut (b.inj v f) ((BSD.P2.H.tensorCut (y f) ⊤)):=by
  rw [← pushCut_comp,b.incl_hit h,pushCut_comp,lane,pushCut_whiskerRight,walk h]
 constructor
 · rw [pushCut_le_iff]
   apply pack_high
   intro e
   rw [← pushCut_le_iff]
   by_cases h : ∃ f,b.Hit u v Q e f
   · obtain ⟨f,hf⟩:=h
     rw [on hf]
     exact b.pack_low y f
   · rw [← pushCut_comp,inj,incl,biproduct.ι_desc,dite_eq_right h,pushCut_zero]
     exact bot_le
 · rw [center,← pack_inf]
   apply pack_high
   intro f
   split
   · rename_i hf
     obtain ⟨e,he⟩:=hback f hf
     have h:b.Hit u v Q e f:=by rw [Hit,he,add_assoc,neg_add_cancel,add_zero]
     rw [inf_top_eq, ← on h]
     exact pushCut_mono _ (b.pack_low x e)
   · rw [inf_bot_eq,bot_tensorCut,pushCut_bot]
     exact bot_le
lemma incl_cut (hq:0≤Q) (hd:0≤D)
  (hback:b.HitCore v u (-Q)):
  b.Wrap v (pushCut (b.incl u v Q) ((b.tab u).cut D)) ((b.tab v).cut (Q+D)):=
 b.inch hback _ _ (fun h => b.s.lane_cut hq h hd)
lemma incl_jet (hq:0≤Q) (hback:b.HitCore v u (-Q)) (j z a):
  b.Wrap v (pushCut (b.incl u v Q) ((b.tab u).jet j z a))
   ((b.tab v).jet j z a⊓(b.tab v).cut Q):=by
 dsimp only [tab,Table.merge]
 rw [← pack_inf]
 exact b.inch hback _ _ (fun h => b.s.lane_jet hq h ..)
def extend (v:ℝ):Table P (Cut (b.obj v)) where
 cut:=(b.tab v).cut
 jet j:=if h:j∈b.axes then (b.tab v).jet ⟨j,h⟩ else fun _ _ => ⊥
lemma jet {v:ℝ} {j} (hj:j∈b.axes):
  (b.extend v).jet j=(b.tab v).jet ⟨j,hj⟩:=dite_eq_left hj
lemma extended [arith : ∀ i,(P i).IsArith] (ha : ∀ i,0<a i) (v)
  {κ:Type} [Finite κ] (f:κ ↪ ι) (hf : ∀ j,f j∈b.axes):
  Deal (reference r (P∘f) (a∘f)) t (small i v) (cutTests _) ((b.extend v).restrict f):=by
 let g:κ ↪ b.axes:=⟨fun j => ⟨f j,hf j⟩,
  fun _ _ h => f.injective (congrArg Subtype.val h)⟩
 have eq:(b.extend v).restrict f=(b.tab v).restrict g:=
  Table.ext rfl (funext fun j => b.jet (hf j))
 rw [eq]
 have h:=b.deal v
 refine ⟨?_,h.price,fun i => h.jet (g i),h.span,h.direct⟩
 refine ⟨h.models.sup,h.models.size_eq,fun i => h.models.jet_le (g i), ?_⟩
 intro p hp
 have l:=h.models.law hp
 have hp : ∀ j,(P∘f) j=(P∘Subtype.val) (g j):=fun _ => rfl
 have hw : ∀ j,(a∘f) j=(a∘Subtype.val) (g j):=fun _ => rfl
 refine ⟨fun m => l.scores (Marker.map g hp m),fun m z => ?_,fun e z => ?_⟩
 · exact (l.level (Marker.map g hp m) z).trans (by cases m <;> rfl)
 · rw [← reference_rename g g.injective hp hw (fun j => arith j) (fun j => ha j),
    ← l.size_eval,Term.eval_rename]
   rfl
end Batch
end BSD.P2.Assembly
end CurveBSD
end
end
namespace CurveBSD.BSD.P2.Assembly
open CurveBSD.BSD.P2.H Gauss Clone
variable {ι:Type} {P:ι → Pencil} {t:Tariff}
private lemma seats {g:Goal P} {W} (s:Station g t W):
  ∃ d:Desk (TensorCat.of s.A.G), ∀ x,
   d.Covers (s.A.η.obj (s.obj x)) (s.lot x).Marked:=by
 obtain ⟨d,h⟩:=s.clone
 refine ⟨d,fun x => ?_⟩
 have top:s.S.Marked (pushCut (s.emb x) ⊤):=
  by rw [s.image]; exact .cut x.big
 apply (h.mono (s.A.η.map (s.emb x)) top).sub
 intro _ m
 cases m with
 | cut hq => exact ⟨_,.cut (add_nonneg x.big hq),rfl⟩
 | jet i y a =>
   refine ⟨_,.jet i y a,?_⟩
   change pullCut (s.emb x) (_⊓s.room x)=pullCut (s.emb x) _
   rw [pullCut_inf, ← s.image,pullCut_pushCut_of_mono,inf_top_eq]
variable {z:Factorial} {a:ι → ℚ} {i:Index ι}
lemma Batch.clones (b:Batch z P a t i):
  ∃ d:Desk (TensorCat.of b.s.A.G), ∀ v,
   d.Covers (b.s.A.η.obj (b.obj v)) (b.tab v).Marked:=by
 obtain ⟨d,h⟩:=seats b.s
 obtain ⟨d',packs⟩:=d.packs
 refine ⟨d',fun v => ?_⟩
 apply (packs _ (fun _ => b.coin) _ (fun e => h (b.seat v e))).sub
 intro _ m
 cases m with
 | cut hp => exact ⟨_,fun _ => .cut hp,rfl⟩
 | jet j x t => exact ⟨_,fun _ => .jet j x t,rfl⟩
end CurveBSD.BSD.P2.Assembly
noncomputable section
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory CategoryTheory MonoidalCategory
variable {P:Places} {G:Rig} {σ:Scale} {B:Anchored P G σ}
lemma exists_realm (Q:Bouquet B) {L:Type*} [Category* L] [Preadditive L]
  (F:L ⥤ Lab σ) [F.Additive]:Nonempty (Realm Q F):=by
 exact Q.exists_realm_aux F
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open CategoryTheory Filter
namespace CurveBSD.BSD.H.Model
open CAT CategoryTheory CategoryTheory H2 P2 Count Filter Filter SharedCat Slot
variable {σ:Scale} {F:Level} {G:Rig}
 {A:Anchored (places F) G σ} {Q:Bouquet A} {v:FPlace F}
abbrev ccTag (D:CountCat σ):=((CC σ).obj D).label
variable {R:Realm Q (CC σ)}
namespace Showing
variable (S:Showing R v) (r:Request σ F) (M:Radix σ) {h:ℝ}
def panel (h:ℝ):(R.atlas.loc v h).Cut (r.reel M):=
 S.cinema.eval h M ((r.wash v).job r.B r.c h)
lemma panel_rank (ha:r.B.Active v.p M.width) (hh:0≤h):
  codim (S.panel r M h)=h*r.rank:=
 S.cinema.codim_basic _ _ _ ha hh
lemma norm (ha:r.B.Active v.p M.width) (hh:0≤h):
  dist 0 (R.stamp v hh (S.panel r M h))^2=h^2*r.rank:=by
 rw [Realm.stamp,Portal.norm_view]
 exact S.screen_norm M ((r.wash v).steep r.B r.c) hh _ (fun _ ht =>
  (S.vol_screen ..).trans (S.panel_rank r M ha ht))
lemma panel_eq (hh:0≤h):
  S.panel r M h=(R.atlas.loc v h).pull (digit _ _ M _ _)
   ((S.film h).draw (r.mask v h)):=
 (S.good hh).eval_of M ((r.wash v).cap ..) ((r.wash v).presents r.B r.c hh le_rfl)
variable {z:A.st (some v) (ccTag (r.reel M))}
lemma writes_iff (hh:0≤h) (hz:z∈Q.set (some v) (ccTag (r.reel M))):
  S.s.Writes r M h z ↔
   (A.send z 0∧A.send z (R.stamp v hh (S.panel r M h))):=by
 have hf:(r.mask v h).Cap h:=(r.wash v).cap ..
 change _∧_ ↔ _
 rw [A.c_zero,S.panel_eq r M hh]
 refine and_congr_right fun lo => ?_
 rw [R.pull_stamp v hh (r.readTag_rep v M h) hz lo,S.stamp_draw hh hf]
 rfl
lemma writes_stamp (hh:0≤h) (Y:(R.atlas.loc v h).Cut (r.reel M)):
  S.s.Writes r M h (R.stamp v hh Y) ↔ Y≤S.panel r M h:=
 (S.writes_iff r M hh (R.stamp_mem ..)).trans (by
  rw [and_iff_right (R.stamp_low ..),R.send_stamp])
lemma support (ha:r.B.Active v.p M.width) (hh:0≤h)
  (hz:z∈Q.set (some v) (ccTag (r.reel M)))
  (w:S.s.Writes r M h z):
  h^2*r.rank+dist z (R.stamp v hh (S.panel r M h))^2≤dist 0 z^2:=by
 rw [← S.norm r M ha hh]
 exact R.norm_test v hh hz _ ((S.writes_iff r M hh hz).mp w).2
lemma norm_le (ha:r.B.Active v.p M.width) (hh:0≤h)
  (hz:z∈Q.set (some v) (ccTag (r.reel M)))
  (w:S.s.Writes r M h z):h^2*r.rank≤dist 0 z^2:=
 (le_add_of_nonneg_right (sq_nonneg _)).trans (S.support r M ha hh hz w)
lemma exact_stamp (ha:r.B.Active v.p M.width) (hh:0≤h)
  (hz:z∈Q.set (some v) (ccTag (r.reel M)))
  (w:S.s.Writes r M h z) (hn:dist 0 z^2≤h^2*r.rank):
  z=R.stamp v hh (S.panel r M h):=by
 have e:=(S.support r M ha hh hz w).trans hn
 rw [add_le_iff_nonpos_right,sq_nonpos_iff,dist_eq_zero] at e
 exact e
lemma flag (ha:r.B.Active v.p M.width) {x}
  (hx:x∈Q.set none (ccTag (r.reel M))) (hf:A.h x≠⊤)
  (hn:dist 0 x^2≤r.rank)
  (hw : ∀ h,0<h → S.s.Writes r M h (A.R v (scale h x))):
  ∃ X:R.atlas.gen.Cut (r.reel M),R.flag X=x∧codim X=r.rank:=by
 have e (h) (hh:0<h):
   A.R v (scale h x)=R.stamp v hh.le (S.panel r M h):=by
  refine S.exact_stamp r M ha hh.le (Q.spec v (Q.scale h hx)) (hw h hh) ?_
  rw [A.norm_R,dist_zero_scale hh.le,mul_pow]
  exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)
 have e₁:=e 1 zero_lt_one
 rw [scale_one] at e₁
 have er:A.coord none x=r.rank:=by
  rw [← A.coord_R v,e₁,R.coord_stamp]
  change codim _=_
  rw [S.panel_rank r M ha zero_le_one,one_mul]
 have en:dist 0 x^2=A.coord none x:=by
  rw [er,← A.norm_R v,e₁,S.norm r M ha zero_le_one]
  ring
 obtain ⟨X,rfl⟩:=R.exists_flag_of_stamp hx hf en v fun h hh => ⟨_,(e h hh).symm⟩
 exact ⟨X,rfl,(R.coord_flag X).symm.trans er⟩
end Showing
variable {S:Set (FPlace F)} {P:Palette A.toBurner S}
namespace Palette.Selected
variable (R) (hp:P.Selected Q)
def showing (v) (hv:v∈S):Showing R v:=⟨_,hp v hv⟩
def venue:Venue R.atlas S:=⟨fun v hv => (hp.showing R v hv).cinema⟩
variable {r:Request σ F} {M:Radix σ} {t:Tariff}
lemma writes_iff (X:R.atlas.gen.Cut (r.reel M)) (hv:v∈S) {h} (hh:0≤h):
  (P.sketch v hv).Writes r M h (A.R v (scale h (R.flag X))) ↔
   R.atlas.red v h X≤(hp.venue R).eval r M v hv h:=
 (iff_of_eq (congrArg _ (R.stamp_red v hh X).symm)).trans
  ((hp.showing R v hv).writes_stamp r M hh _)
lemma wins {x} (hx:x∈Q.set none (ccTag (r.reel M))) (hr:P.Runner t r M x)
  (hv:v∈S) (ha:r.B.Active v.p M.width):
  ∃ X,(hp.venue R).Winner t r M X:=by
 obtain ⟨X,rfl,he⟩:=(hp.showing R v hv).flag r M ha hx hr.finite.ne hr.norm (hr.writes _ hv)
 refine ⟨X,he,?_,?_⟩
 · rw [R.ht,Cost.enn_le_ofReal (r.price_nonneg t M.nonneg)]
   exact hr.height
 intro u hu h hh
 rcases hh.eq_or_lt with rfl|hh
 · have e:(⊥:(R.atlas.loc u 0).Cut (r.reel M))=⊤:=by
    rw [← codim_eq_zero,codim_bot,R.loc_len u le_rfl,zero_mul]
   exact le_top.trans (e.ge.trans bot_le)
 exact (hp.writes_iff R X hu hh.le).mp (hr.writes _ hu h hh)
lemma runs {X} (hw:(hp.venue R).Winner t r M X):
  ∃ x∈Q.set none (tag (r.reel M)),P.Runner t r M x:=by
 have hn:dist 0 (R.flag X)^2=r.rank:=
  (R.flag_norm_sq X).trans ((R.coord_flag X).trans hw.rank)
 have ht:=hw.price
 rw [R.ht,Cost.enn_le_ofReal (r.price_nonneg t M.nonneg)] at ht
 exact ⟨_,R.flag_mem X,Q.centered (R.flag_mem X),hn.le,ht,
  fun u hu _ hh => (hp.writes_iff R X hu hh.le).mpr (hw.red _ hu _ hh.le)⟩
lemma shrink (S':Set (FPlace F)) (h:S'⊆S) (hp:P.Selected Q):
  (P.shrink S' h).Selected Q:=fun _ hu => hp _ (h hu)
end Palette.Selected
namespace Palette
variable (R) {L:Roll F} {t:Tariff}
def Ocean (P:Palette A.toBurner S) (t:Tariff) (Q:Bouquet A):Prop:=
 P.Selected Q ∧ ∀ (r:Request σ F) (w:ℝ), ∃ M:Radix σ,w≤M.width ∧
  ∃ x∈Q.set none (tag (r.reel M)),P.Runner t r M x
include R in
lemma Ocean.finish {P:Palette A.toBurner L.all} (ho:P.Ocean t Q):
  (P.shrink L.core L.core_subset).Finished t Q:=by
 have hc:=ho.1.shrink L.core L.core_subset
 refine ⟨hc,?_⟩
 intro r M hM
 obtain ⟨N,hN,x,hx,hr⟩:=ho.2 r (max (r.B.h*logPeriod L.q) (M.width+1))
 obtain ⟨hN,hlt⟩:=max_le_iff.mp hN
 obtain ⟨v,hv⟩:=L.nonempty
 obtain ⟨Y,hY⟩:=ho.1.wins R hx hr hv (L.active _ _ hN v hv)
 obtain ⟨_,hX⟩:=Venue.adjust hY hM hN ((lt_add_one _).trans_le hlt)
 exact hc.runs R hX
lemma Finished.supply {P:Palette A.toBurner Set.univ} (hf:P.Finished t Q)
  (r:Request σ F) (M:Radix σ) (hM:r.B.h*Real.log 2≤M.width):
  ∃ X,(hf.1.venue R).Winner t r M X:=by
 obtain ⟨v,hv⟩:=place_two F
 obtain ⟨x,hx,hr⟩:=hf.2 r M hM
 exact hf.1.wins R hx hr trivial (active_two _ _ hM hv)
end Palette
variable {J:Rig} {B:Anchored (places F) J σ} (f:H2.Step A B)
namespace Sketch
def step (s:Sketch A.toBurner v):Sketch B.toBurner v where
 mark y:=f.map _ (s.mark y)
 centered y:=f.centered (s.centered y)
 full e _ ht:=by rw [s.full e ht,f.map_c]
 dist_mark y z:=by rw [f.dist_map (s.centered y) (s.centered z),s.dist_mark]
 emits y z d h:=(f.emits (s.centered y) (s.centered z) _).2 (s.emits y z d h)
variable {s:Sketch A.toBurner v} {r:Request σ F} {M:Radix σ} {h:ℝ}
lemma Writes.step {z} (hw:s.Writes r M h z) (hz:Centered z):
  (s.step f).Writes r M h (f.map _ z):=by
 refine ⟨?_,(f.emits hz (s.centered _) _).2 hw.2⟩
 rw [← f.map_c]
 exact (f.emits hz (A.centered_c _ trivial _) _).2 hw.1
end Sketch
def Chosen (Q':Bouquet B):Prop:=
 ∀ j D (x:A.st j D),Centered x → f.map j x∈Q'.set j D
variable {Q':Bouquet B} {f}
lemma Chosen.sketch (hk:Chosen f Q') (s:Sketch A.toBurner v):
  (s.step f).Selected Q':=
 fun y => hk _ _ _ (s.centered y)
lemma Chosen.force (R':Realm Q' (CC σ)) (hk:Chosen f Q')
  {s:Sketch A.toBurner v} {r:Request σ F} {M:Radix σ}
  (ha:r.B.Active v.p M.width) {h:ℝ} (hh:0≤h)
  {z} (hw:s.Writes r M h z) (hz:Centered z):
  h^2*r.rank≤dist 0 z^2:=by
 let T:Showing R' v:=⟨_,hk.sketch s⟩
 rw [← f.norm_map hz]
 exact T.norm_le r M ha hh (hk _ _ _ hz) (hw.step f hz)
namespace Palette
variable (f) {t:Tariff}
def step (P:Palette A.toBurner S):Palette B.toBurner S:=
 ⟨fun v hv => (P.sketch v hv).step f⟩
lemma Runner.step {r M x} (hx:P.Runner t r M x):
  (P.step f).Runner t r M (f.map _ x) where
 centered:=f.centered hx.centered
 norm:=by rw [f.norm_map hx.centered]; exact hx.norm
 height:=(f.h_le hx.centered).trans hx.height
 writes v hv h hh:=by
  rw [← f.map_scale h hx.centered,← f.map_R v (hx.centered.scale _)]
  exact (hx.writes v hv h hh).step f ((A.centered_R ..).2 (hx.centered.scale _))
variable {f}
lemma Complete.finish (hc:P.Complete t) (hk:Chosen f Q'):
  (P.step f).Finished t Q':=
 ⟨fun _ _ => hk.sketch _,fun r M hM =>
  let ⟨_,hx⟩:=hc r M hM; ⟨_,hk _ _ _ hx.centered,hx.step f⟩⟩
lemma Broad.ocean (hc:P.Broad t) (hk:Chosen f Q'):
  (P.step f).Ocean t Q':=
 ⟨fun _ _ => hk.sketch _,fun r w =>
  let ⟨M,hM,_,hx⟩:=hc r w; ⟨M,hM,_,hk _ _ _ hx.centered,hx.step f⟩⟩
end CurveBSD.BSD.H.Model.Palette
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
namespace Problem
variable {ι:Type} [Fintype ι] [DecidableEq ι]
structure Start (p:Problem ι) (a:Addenda) (r:Option Level → ℝ) where
 reg:ℕ → Register p
 grows:Tendsto (fun n ↦ (reg n).F) atTop atTop
 tests (n):a.tests r (reg n).world (reg n).coords p.W
 u:Ultrafilter ℕ
 le:(u:Filter ℕ)≤atTop
 Y:Type
 [lat:CompleteLattice Y]
 [met:MetricSpace Y]
 [ll:LengthLattice Y]
 [cp:CompleteSpace Y]
 tr:Transport u (fun n ↦ (reg n).L) Y
 support:a.support (fun n ↦ (reg n).world) (fun n ↦ (reg n).coords) p.W u Y tr
 jet (i x):tr.Rec (fun n ↦ (reg n).jet i x)
 anchor {d:Pole} (h:d.IsAnchor) (hd:0<d):tr.Rec (fun n ↦ (reg n).depth d)
noncomputable instance projection2072L44p1:BsdAux.TypeOf (@Start.lat) := @Start.lat
noncomputable instance projection2072L44p2:BsdAux.TypeOf (@Start.met) := @Start.met
noncomputable instance projection2072L44p3:BsdAux.TypeOf (@Start.ll) := @Start.ll
noncomputable instance projection2072L44p4:BsdAux.TypeOf (@Start.cp) := @Start.cp
lemma start [Nonempty ι] (p:Problem ι) (hp : ∀ i,(p.P i).Fit)
    (a:Addenda) (r:Option Level → ℝ) (hr:0≤r) (h:a.At r p.W):
    Nonempty (Start p a r):=by
    obtain ⟨reg,grows,tests,u,le,Y,lat,met,ll,cp,tr,support,jet,anchor⟩:=
      kickoff p hp a r hr h
    exact ⟨{ reg:=reg,grows:=grows,tests:=tests,u:=u,le:=le,Y:=Y,tr:=tr,
             support:=support,jet:=jet,anchor:=anchor }⟩
end Problem
end BSD.P2.Primary
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter
namespace BSD.P2.Assembly
open Primary SharedCat
variable {ι:Type} [Fintype ι] [DecidableEq ι] {p:Problem ι}
  {r:Option Level → ℝ}
namespace Lab
open Real
variable (l:Lab p r) {Q A B:Pole} {v:Sector} {d:ℝ}
private lemma pole_resize (D:FreqBox) (i:Tint) {b:ℝ} (hb:0<b*D.h):
  (D.resize _ hb).pole i=b•D.pole i:=by
 cases i <;> rw [FreqBox.pole,FreqBox.pole,smul_smul] <;> rfl
private lemma arc (hq:0≤Q) (hp:Q.IsPin) (h:Direct (p.W-Q.width) v d A B):
  0<d∧0<B∧B.IsAnchor ∧
  ∃ k:ℝ,0<k ∧ ∀ᶠ n in l.u, ∀ t:ℝ,0<t → ∀ b:ℝ,
   0<b → (b-1)*k=d-t →
    (l.reg n).loc.le v t ((l.reg n).cut (Q+A)) ((l.reg n).cut (Q+b•B)):=by
 have pos (b:FreqBox) (i:Tint):0<b.pole i:=by
  apply lt_of_le_of_ne (b.pole_nonneg i)
  intro e
  simpa [← e] using b.width_pole_pos i
 cases h with
 | @cross a i D C u band lt act =>
   have hw:=(mul_pos C.pos (logPeriod_pos _)).trans_le act
   let c:=min (exp D.x) (exp C.x)*logPeriod a.prime
   have hc:0<c:=mul_pos (lt_min (exp_pos _) (exp_pos _)) (logPeriod_pos _)
   refine ⟨mul_pos hc (sub_pos.mpr lt),pos D _,D.isAnchor_pole _,_,mul_pos hc D.pos,?_⟩
   filter_upwards [l.period hq hp hw,l.growsTint a.tint] with n per hn t ht b hb e
   let R:=D.resize _ (mul_pos hb D.pos)
   have eq:R.crossDur a.prime C=t:=by
    change _=c*(C.h-D.h)-t at e
    change c*(C.h-b*D.h)=t
    linarith only [e]
   have hlt:R.h<C.h:=
    sub_pos.mp (pos_of_mul_pos_right (show 0<R.crossDur a.prime C from eq.trans_gt ht) hc.le)
   rw [← eq, ← pole_resize D _ (mul_pos hb D.pos)]
   exact per.cross a i R C u hn band hlt act
 | @digit a x u s hu lt hw =>
   have hn:=hu.trans lt
   refine ⟨mul_pos (exp_pos _) (sub_pos.mpr lt),
    (smul_nonneg hu.le (a.pool_nonneg x)).lt_of_ne
     (smul_ne_zero hu.ne' (a.pool_pos x).ne').symm,
    (a.pool_isAnchor x).smul _,_,mul_pos (exp_pos x) hu,?_⟩
   filter_upwards [l.period hq hp (hn.trans_le hw),l.growsTint a.tint]
    with n per ok t ht b hb e
   have eq:exp x*(s-b*u)=t:=by linarith only [e]
   have hlt:=sub_pos.mp (pos_of_mul_pos_right (eq.trans_gt ht) (exp_pos _).le)
   rw [← eq,smul_smul]
   exact per.digit a x ok (mul_pos hb hu) hlt hw
variable [∀ i,(p.P i).IsArith]
lemma sweep (hq:0≤Q) (hp:Q.IsPin) (h:Direct (p.W-Q.width) v d A B):
  0<d ∧ ∃ z,l.tr.Rec z ∧
   (l.tr.send z).level (-d)⊓l.sheet.cut Q=l.sheet.cut (Q+B) ∧
   ∀ᶠ n in l.u,
    (l.reg n).cut (Q+A)≤(l.reg n).cut Q∧z n≤0 ∧
    ∀ t:ℝ,0<t → (l.reg n).loc.le v t ((l.reg n).cut (Q+A))
     ((z n).level (-t)⊓(l.reg n).cut Q):=by
 obtain ⟨hd,pos,anc,k,hk,arc⟩:=l.arc hq hp h
 have Br:=l.anchor anc pos
 have Bk:=(Br.shift (-1)).scale k
 have hj:=Bk.shift (-d)
 refine ⟨hd,_,hj.inf (.zero _),?_,?_⟩
 · rw [l.tr.send_inf hj (.zero _),l.tr.send_shift Bk.uniform,
    l.tr.send_scale (Br.uniform.shift _),l.tr.send_shift Br.uniform]
   simp [hd.le,Score.level_scale _ hk]
   refine ((l.lever_depth pos Br 1).pair.inf (l.cut_pair hq)).eq
    (l.cut_pair (add_nonneg hq pos.le)) (.of_forall fun n => ?_)
   simp [splitCut _ hp anc,inf_comm]
 · filter_upwards [arc,l.growsPole Q,l.growsPole A,l.growsPole B] with n hn ql al bl
   let R:=l.reg n
   have le:=R.cut_anti hq ql (ql.add al) (le_add_of_nonneg_right h.nn.1)
   refine ⟨le,inf_le_right,fun t ht => ?_⟩
   simp [ht.le,Score.level_scale _ hk, ← sub_eq_neg_add]
   rw [R.depth_level pos bl,inf_comm, ← splitCut _ hp (anc.smul _)]
   let f:=(d-t)/k+1
   rcases le_or_gt f 0 with hf|hf
   · rw [posPart_eq_zero.mpr hf,zero_smul,add_zero]
     exact (l.tests n).le_of_le le
   · rw [posPart_of_nonneg hf.le]
     exact hn t ht f hf (by simp [f,hk.ne'])
end Lab
end BSD.P2.Assembly
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter
namespace BSD.P2.Assembly
open Primary SharedCat
variable {ι:Type} [Fintype ι] [DecidableEq ι] {p:Problem ι}
  {r:Option Level → ℝ}
namespace Lab
open CurveBSD.BSD.P2.H
variable (l:Lab p r)
private abbrev Locations:=(fun n => (l.reg n).loc)
variable {A:Arith.{0}} [Shifts A] {T:A.C}
  (R:l.tr.Realized l.Locations T)
  {B C Q:Pole}
private def board:Table p.P (Cut T):=l.sheet.map R.pick
variable [∀ i,(p.P i).IsArith]
private lemma paid (h:0≤B):l.tr.Priced l.Locations (fun n => (l.reg n).cut B) (l.sheet.cut B):=
 ⟨l.cut_pair h,l.fee h⟩
private lemma rec_cut (h:0≤B):R.R (l.sheet.cut B) ((l.board R).cut B):=
 R.picked (l.paid h)
private lemma rec_jet (i x a):R.R (l.sheet.jet i x a) ((l.board R).jet i x a):=
 R.picked ⟨l.jet_pair i x a,_, .of_forall (fun n => l.cost_jet n i x a)⟩
private lemma jet_free (hq:0≤Q) (hp:Q.IsPin) (i x a):
  (cutTests T).costLe (((l.board R).prior Q).jet i x a) 0:=by
 have pair:=(l.jet_pair i x a).inf (l.cut_pair hq)
 have c (n):=(l.tests n).costLe_inf (l.cost_jet n i x a) (l.cost_pin n hp)
 simp only [add_zero] at c
 have rec':=R.rank.inf (l.rec_jet R i x a) (l.rec_cut R hq)
 have eq:=(R.rank.eq_iff (R.picked ⟨pair,_,.of_forall c⟩) rec').mp rfl
 dsimp [Table.prior]
 rw [← eq]
 exact R.cost pair (.of_forall c)
private lemma see (hq:0≤Q) (hp:Q.IsPin)
  {v d} (h:Direct (p.W-Q.width) v d B C):
  (cutTests T).le v d ((l.board R).cut (Q+B)) ((l.board R).cut (Q+C)):=by
 obtain ⟨hd,z,hz,eq,hz'⟩:=l.sweep hq hp h
 have hr:=R.le v (l.paid (add_nonneg hq h.nn.1)) (l.paid hq) hz hz' hd
  (eq.symm ▸ l.paid (add_nonneg hq h.nn.2))
 rw [eq] at hr
 exact hr
private lemma honors (hq:0≤Q) (hp:Q.IsPin):
  Deal (reference p.u p.P p.a) (tariff r) (p.W-Q.width)
   (cutTests T) ((l.board R).prior Q) where
 models:=(R.rank.models (fun ha => l.rec_cut R ha) (l.rec_jet R) l.sheet_model).prior hq
 price h:=R.cost (l.cut_pair (add_nonneg hq h.nn)) (h.ok.2 l hq hp rfl)
 jet:=l.jet_free R hq hp
 span {_ B C} h:=by
  obtain ⟨hb,hc⟩:=h.nn
  dsimp [Table.prior]
  rw [add_zero]
  refine R.span _ (l.paid hq) (l.paid (add_nonneg hq hb)) (l.paid (add_nonneg hq hc)) ?_
  filter_upwards [l.growsPole Q,l.growsPole (Q+B),l.growsPole (Q+C),
   l.test_span hq hp h] with n h1 h2 h3 h4
  exact ⟨Register.cut_anti _ hq h1 h2 (by simpa),
   Register.cut_anti _ hq h1 h3 (by simpa),h4⟩
 direct h:=l.see R hq hp h
lemma outpost (hA:Provider A) (S:l.tr.Realized (fun n => (l.reg n).loc) T):
  Nonempty (Station (reference p.u p.P p.a) (tariff r) p.W):=by
 refine ⟨{
  A,provider:=hA,T,neutral:=S.neutral,S:=l.board S,
  serve:=l.honors S,clone := ?_}⟩
 obtain ⟨d,h⟩:=S.clone
 refine ⟨d,h.sub ?_⟩
 intro _ m
 cases m with
 | cut hp => exact ⟨_,l.rec_cut S hp⟩
 | jet i x a => exact ⟨_,l.rec_jet S i x a⟩
end Lab
end BSD.P2.Assembly
end CurveBSD
end
end
namespace CurveBSD.BSD.P2.Assembly
open Primary
lemma stations_reference (pkg:specialist.Package)
  (u:Factorial):
  ∃ t, ∀ {ι:Type} [Finite ι]
   (P:ι → Pencil) [∀ i,(P i).IsArith] (_ : ∀ i,(P i).Fit)
   (a:ι → ℚ),(∀ i,0<a i) →
   ∀ j:ι,P j=Pencil.line → ∀ N:ℕ,0<N →
   Nonempty (Station (reference u P a) t N):=by
 obtain ⟨r,hr,h⟩:=pkg
 refine ⟨tariff r, ?_⟩
 intro ι _ P _ fit a ha j hj N hN
 classical
 let:=Fintype.ofFinite ι
 let:Nonempty ι:=⟨j⟩
 let p:Problem ι:=⟨P,a,u,N,ha,by positivity⟩
 let : ∀ i,(p.P i).IsArith:=fun i => inferInstanceAs ((P i).IsArith)
 obtain ⟨s⟩:=p.start fit specialist r hr (h N hN)
 let l:Lab p r:={
  j:=j,line:=hj.symm
  receives:=s.support.1
  reg:=s.reg,tests:=s.tests,u:=s.u,grows:=s.grows.mono_left s.le
  Y:=s.Y,tr:=s.tr,jet:=s.jet,anchor:=s.anchor
 }
 obtain ⟨A,sh,hA,T,⟨S⟩⟩:=s.support.2
 exact l.outpost hA S
end CurveBSD.BSD.P2.Assembly
noncomputable section
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P7.Energy
open P2 H SharedCat Obs MeasureTheory Set
section
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  (f g:Score L)
open Filter in
private lemma opposite (hz:f+g=0):
  ∃ A:Studio L f.law,A.flag id=f:=by
 have line : ∀ᵐ z ∂f.pair g,z.1+z.2=0:=by
  apply (ae_map_iff (p:=fun x => x=0) (f:=fun z:ℝ×ℝ => z.1+z.2) (by fun_prop)
   (measurableSet_singleton (0:ℝ))).mp
  rw [← Score.law_add,hz,Score.zero_eq,Score.law_const]
  rw [ae_iff]; simp
 have ex (s) (hs:MeasurableSet s) : ∃ x,f.Event g x (Prod.fst ⁻¹' s):=by
  let u:Set (ℝ×ℝ):={z | 0<z.1+z.2∨(z.1+z.2=0∧z.1∈s)}
  have e:u =ᵐ[f.pair g] Prod.fst ⁻¹' s:=by
   filter_upwards [line] with z hz
   exact (show z∈u ↔ z.1∈s by simp [u,hz])
  have up:IsUpperSet u:=by
   rintro a b ⟨h,k⟩ (hp | ⟨hz,hs⟩)
   · exact Or.inl (by linarith)
   · rcases h.eq_or_lt with h | h
     · rcases k.eq_or_lt with k | k
       · exact Or.inr ⟨by rw [← h, ← k,hz],h ▸ hs⟩
       · exact Or.inl (by linarith)
     · exact Or.inl (by linarith)
  obtain ⟨x,hx⟩:=Score.Event.exists_of_upper
   ((measurable_fst hs).nullMeasurableSet.congr e.symm) up
  exact ⟨x,hx.congr e⟩
 choose! x hx using ex
 have uniq {s y} (hs:MeasurableSet s) (hy:f.Event g y (Prod.fst ⁻¹' s)):
   x s=y:=((hx s hs).eq_iff hy).mpr .rfl
 let A:Studio L f.law:={
  event:=x
  total:=uniq .univ .univ
  mass:=by
   intro s hs
   rw [← (hx s hs).measure, ← f.pair_fst g]
   simp only [Measure.real,Measure.map_apply measurable_fst hs]
  inter:=fun hs ht => uniq (hs.inter ht) ((hx _ hs).inter (hx _ ht))
  union:=fun hs ht => uniq (hs.union ht) ((hx _ hs).union (hx _ ht)) }
 use A
 apply Score.ext; intro t
 rw [A.level measurable_id]
 exact uniq measurableSet_Ici (.fst _)
omit [CompleteSpace L] in
private lemma singleton_studio {Ω:Type} [MeasurableSpace Ω] [Unique Ω]
  (m:size (⊤:L)=1) (μ:Measure Ω) [IsProbabilityMeasure μ]:
  Nonempty (Studio L μ):=by
 classical
 refine ⟨⟨fun s => if default∈s then ⊤ else ⊥,by simp, ?_, ?_, ?_⟩⟩
 · intro s hs
   rcases s.eq_empty_or_nonempty with rfl | h
   · simp
   · simp [h.eq_univ,m]
 · intro s t _ _; by_cases default∈s <;> simp_all
 · intro s t _ _; by_cases default∈s <;> simp_all
end
open CategoryTheory CategoryTheory MonoidalCategory
open scoped Score
variable {A:Arith}
private lemma slide {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsFiniteMeasure μ]
  {X Y:A.C} (S:Studio (Cut X) μ) (e:X ≅ Y):
  ∃ S':Studio (Cut Y) μ, ∀ {f},Measurable f → S'.flag f=(BSD.P2.Score.slideIso e (S.flag f)):=by
 let b:BoundedLatticeHom (Cut X) (Cut Y):=
  { toFun:=pushCut e.hom
    map_bot':=pushCut_bot _
    map_top':=pushCut_top_of_epi _
    map_inf':=pushCut_inf _
    map_sup':=pushCut_sup _ }
 refine ⟨S.across b (size_pushCut_mono _),fun hf =>
  Score.ext fun t => S.level_across _ _ hf t⟩
variable (D:BitDeck A)
variable {q:ℕ} [NeZero q] {c v:ℝ} (hc:0≤c) (hv:c^2*Real.log q=v)
include hc hv
noncomputable local instance projection2793L106p1:BsdAux.TypeOf (@FinAlphabet.of) := @FinAlphabet.of
private lemma letter:
  ∃ S:Studio (Cut (D.obj (Fin q))) (Gaussian.law v),
   S.flag id=(D.read full).scale c:=by
 have he:((D.read (full (α:=Fin q))).scale c).law=Gaussian.law v:=by
  rw [Score.law_scale _ hc,D.read_law,entropy_full,Nat.card_fin, ← hv]
  exact Gaussian.scale _
 obtain ⟨S,h⟩:=opposite ((D.read (full (α:=Fin q))).scale c)
  ((D.minus _).scale c) (by rw [← Score.scale_add,D.full_add_minus]; simp)
 have hp:MeasurePreserving id _ _:=⟨measurable_id,(Measure.map_id).trans he⟩
 exact ⟨S.via hp,(S.flag_via hp measurable_id).trans h⟩
variable {β:Type} [FinAlphabet β]
private lemma serial (k:ℕ):
  ∀ {α:Type} [FinAlphabet α] (e:DigitCode α (Fin k) q),
  ∃ S:Studio (Cut (D.obj (α×β))) (iid (Fin k) v),
   ∀ s,S.flag (part s)=(D.read (ofCode e s).fst).scale c:=by
 induction k with
 | zero =>
   intro α _ e
   obtain ⟨S⟩:=singleton_studio (L:=Cut (D.obj (α×β))) (by simp) (iid (Fin 0) v)
   refine ⟨S,fun s => ?_⟩
   rw [show part s=fun _ => 0 by ext; exact Finset.sum_eq_zero fun i => Fin.elim0 i,
    show ((ofCode e s).fst:Obs (α×β))=blank by apply Obs.ext; funext u v; apply propext; simp]
   simp [← Score.zero_eq]
 | succ k ih =>
   intro α _ e
   let γ:=Fin k → Fin q
   let idc:DigitCode γ (Fin k) q:=Equiv.refl _
   obtain ⟨S,h⟩:=letter D hc hv
   obtain ⟨T,ih⟩:=ih idc
   obtain ⟨F,fuse⟩:=S.fuse_flag T
   let i:Fin (k+1):=0
   let π:=MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
   have mp:MeasurePreserving π.symm ((Gaussian.law v).prod (iid (Fin k) v))
     (iid (Fin (k+1)) v):=
    (measurePreserving_piFinSuccAbove (fun _ => Gaussian.law v) i).symm
   let d:=e.trans (Fin.insertNthEquiv (fun _ => Fin q) i).symm
   let u:α×β ≃ Fin q×γ×β:=
    (d.prodCongr (Equiv.refl β)).trans (Equiv.prodAssoc ..)
   obtain ⟨A',ha⟩:=slide (F.via mp) (D.pair _ _ ≪≫ D.move u.symm)
   refine ⟨A',fun s => ?_⟩
   let t:=Finset.univ.filter fun j => i.succAbove j∈s
   let f:ℝ → ℝ:=if i∈s then id else fun _ => 0
   let o:Obs (Fin q):=if i∈s then full else blank
   have hf:Measurable f:=by unfold f; split <;> fun_prop
   have sig:S.flag f=(D.read o).scale c:=by
    unfold f o
    split
    · exact h
    · simp [← Score.zero_eq]
   have sum:(fun x => part s (π.symm x))=fun x => f x.1+part t x.2:=by
    funext x
    obtain ⟨y,rfl⟩:=π.surjective x
    rw [π.symm_apply_apply]
    have z:=Fin.sum_univ_succAbove (fun j => if j∈s then y j else 0) i
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
     ← Finset.sum_filter] at z
    change (∑ j∈s,y j)=f (y i) + ∑ j∈t,y (i.succAbove j)
    rw [z]
    unfold f
    split <;> rfl
   rw [ha (part_meas s),F.flag_via mp (part_meas s),sum,fuse hf (part_meas t),
    sig,ih,Score.boxtimes,Score.leftCy_scale,Score.rightCy_scale, ← Score.scale_add,
    ← Score.boxtimes,Score.slideIso_scale,Score.slideIso_trans,D.pair_read,D.move_read,
    Equiv.symm_symm]
   congr 2
   apply Obs.ext; funext a b; apply propext
   simp [u,d,t,idc,i.forall_iff_succAbove]
   refine and_congr ?_ Iff.rfl
   by_cases hi:i∈s <;> simp [o,hi]
lemma flat {ι α:Type} [Fintype ι] [FinAlphabet α] (e:DigitCode α ι q):
  ∃ S:Studio (Cut (D.obj (α×β))) (iid ι v),
   ∀ s,S.flag (part s)=(D.read (ofCode e s).fst).scale c:=by
 let d:=Fintype.equivFin ι
 let e':=e.trans (Equiv.arrowCongr d (Equiv.refl _))
 obtain ⟨S,h⟩:=serial (β:=β) D hc hv _ e'
 have mp:MeasurePreserving (fun y i => y (d i))
   (iid (Fin (Fintype.card ι)) v) (iid ι v):=by
  exact (measurePreserving_piCongrLeft (fun _ => Gaussian.law v) d).symm
 refine ⟨S.via mp,fun s => ?_⟩
 rw [S.flag_via mp (part_meas s),show (fun y => part s (fun i => y (d i))) =
  part (s.map d.toEmbedding) by ext; simp [part],h]
 congr 2
 apply Obs.ext; funext a b; apply propext
 simp [e',d.surjective.forall]
end CurveBSD.BSD.P7.Energy
end
section
open Filter
namespace CurveBSD.BSD.P7.Energy
open SharedCat Filter Topology
universe u
section
open Test
variable (p:Plan)
def gap:=p.σ*(1/(p.N-p.margin/p.σ)-1/p.N)
lemma gap_pos:0<gap p:=by
 have h:=zero_lt_one.trans_le p.margin_bound
 exact mul_pos p.σ_pos (sub_pos.mpr (one_div_lt_one_div_of_lt h
  (sub_lt_self _ (div_pos p.margin_pos p.σ_pos))))
lemma separation {r} (hr:r<gap p):
  ∀ᶠ n in atTop,r<bound p n-idealBound p n:=by
 let w:=p.N-p.margin/p.σ
 have hw:0<w:=zero_lt_one.trans_le p.margin_bound
 have cont:ContinuousAt (fun e => p.σ*(1/(w+e)-1/p.N)) 0:=by
  apply continuousAt_const.mul
  exact ((continuousAt_const.div (continuousAt_const.add continuousAt_id)
   (by change w+(0:ℝ)≠0; rw [add_zero]; exact hw.ne')).sub continuousAt_const)
 obtain ⟨e,he,he'⟩:=((eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)).and
  (cont.continuousWithinAt.tendsto.eventually
   (lt_mem_nhds (a:=r) (by simpa [gap,w] using hr)))).exists
 let c:=1/(w+e)
 have hz:r<2*(p.σ-p.σ)+p.σ*c-p.σ/p.N:=by
  exact he'.trans_eq (by dsimp [c]; ring)
 have lim:=((((p.short_score.sub p.b_score).const_mul 2).add (p.b_score.mul_const c)).sub
  (p.short_score.div_const p.N)).eventually (lt_mem_nhds hz)
 filter_upwards [lim,p.free_bound e he,p.b_tendsto.eventually (eventually_gt_atTop 0)]
  with n hl hb hp
 have hc:c≤omega p n:=by
  have:0<e:=he
  rw [omega,div_le_div_iff₀ (by positivity)
   (by exact_mod_cast hp.trans_le (p.b_le_free n)),one_mul,mul_comm]
  exact hb
 calc
  r<_:=hl
  _≤2*(p.short n/p.score n-p.b n/p.score n) +
    p.b n/p.score n*omega p n-p.short n/p.score n/p.N:=by
     have:=p.score_pos n
     gcongr
  _=_:=by unfold bound idealBound; ring
lemma errors {V} (hv:0≤V) {ε:ℝ} (hε:0<ε):
  ∀ᶠ h in atTop, ∀ᶠ n in atTop,initErr p n V h+preErr p n V h<ε:=by
 let k:=1+(p.r:ℝ)
 let f (a b:ℝ):=k^2*a+2*(k*b)+a
 have step {α:Type} {u v:α → ℝ} {a b} {l:Filter α}
   (hu:Tendsto u l (𝓝 a)) (hv:Tendsto v l (𝓝 b)):
   Tendsto (fun x => f (u x) (v x)) l (𝓝 (f a b)):=
  ((hu.const_mul _).add ((hv.const_mul k).const_mul 2)).add hu
 have tail_lim:Tendsto (tail V) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
 have ht:=(step tail_lim (tail_lim.const_mul 2)).eventually
  (gt_mem_nhds (show f 0 (2*0)<ε by simpa [f]))
 filter_upwards [ht,eventually_ge_atTop 0] with h hh hp
 have hl:=p.nearErr_tendsto
 have pre:Tendsto (fun n => preErr p n V h) atTop (𝓝 (tail V h)):=by
  simpa [preErr,prefixError] using ((hl.const_mul 5).const_mul (10*h^2)).const_add (tail V h)
 have cap:Tendsto (fun n => charge p.q (p.score n) (p.cap n)) atTop (𝓝 0):=p.cap_small
 have agree:Tendsto (fun n => agreeErr p n V h) atTop (𝓝 (2*tail V h)):=by
  have lossLim:=cap.add (cap.sqrt.mul (cap.const_add V).sqrt)
  simpa [agreeErr,pairError,loss] using
   ((hl.const_mul (25*h^2)).add ((lossLim.add_const (tail V h)).const_mul 2)).add
    ((hl.const_mul 2).mul_const V)
 filter_upwards [(step pre agree).eventually (gt_mem_nhds hh)] with n hn
 apply lt_of_le_of_lt _ hn
 have hn₀:=p.nearErr_pos n
 have hl₀:=loss_nonneg V (charge_nonneg (q:=p.q) (d:=p.cap n) (p.score_pos n))
 have ht₀:=tail_nonneg V hp
 have hp₀:0≤preErr p n V h:=by unfold preErr prefixError; positivity
 have ha₀:0≤agreeErr p n V h:=by unfold agreeErr pairError; positivity
 have tk:=total_pos p n
 have tk':total p n≤k:=total_le p n
 unfold f initErr
 gcongr
end
private lemma prices_compare
  {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {I:Type*} [Fintype I] [Nonempty I]
  {h ε:ℝ} (hh:0<h) (E F:Ensemble L I h)
  (hp : ∀ t, |t| ≤ h → |E.price t-F.price t| ≤ ε/(8*h)):
  |E.energy-F.energy| ≤ ε:=by
 have h₁:=E.compare F hp
 have h₂:=F.compare E (fun t ht => (abs_sub_comm _ _).trans_le (hp t ht))
 rw [mul_div_cancel₀ _ (by positivity)] at h₁ h₂
 exact abs_sub_le_iff.mpr ⟨h₁,h₂⟩
lemma positive_gap (p:Plan) {V:ℝ} (hv:0≤V) {r} (hr:r<gap p):
  ∀ᶠ h in atTop, ∀ᶠ n in atTop, ∀ (hh:0<h)
   {Y Z:Type} [Fintype Y] [Fintype Z]
   {s:Source p n Y} {g:Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)} (_:Near s g)
   {X:Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
   (D:Diagram g X) (R:Stage X p n V),
   r<(R.source D hh s.initial).energy-(R.source D hh s.finish).energy:=by
 let ε:=(gap p-r)/5
 have hε:0<ε:=by unfold ε; linarith
 filter_upwards [errors p hv hε,eventually_gt_atTop 0] with h he hh
 filter_upwards [he,separation p (show r+4*ε<gap p by unfold ε; linarith),
  p.b_tendsto.eventually (eventually_gt_atTop 0),p.eventually_good,
  p.nearErr_tendsto.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
  (p.nearErr_tendsto.const_mul (8*h^2)).eventually (gt_mem_nhds (by simpa using hε)),
  shear_transport.{u} p h (ε/(8*h)) hh (by positivity)]
  with n herr hsep hb hg hd copy shear
 intro _ Y Z _ _ s g G X _ _ _ D R
 have h₁:=prices_compare hh (R.source D hh s.finish) (R.source D hh s.reference) (ε:=ε)
  fun t ht => by rw [R.source_price,R.source_price]; exact (shear G D R.arena t ht).1
 have h₂:=(R.refine_energy D 0 hh s.reference).trans copy.le
 have h₃:=prices_compare hh (R.refined D hh 0 s.reference) (R.refined D hh 0 G.ideal) (ε:=ε)
  fun t ht => by rw [R.refined_price,R.refined_price]; exact (shear G D R.arena t ht).2
 have lo:=R.initial D (G.initial_cert hg) hh hd hb
 have hi:=R.ideal D G.ideal_cert hh
 linarith only [lo,hi,(abs_le.mp h₁).2,(abs_le.mp h₂).2,(abs_le.mp h₃).2,herr,hsep]
lemma far_conservation (p:Plan) {ε h:ℝ} (hε:0<ε) (hh:0<h):
  ∀ᶠ n in atTop,
   ∀ {Y Z:Type} [Fintype Y] [Fintype Z]
   {s:Source p n Y} {g:Bip (Fin p.N) (Fin 2) Y Z (p.farErr n)} (_:Far s g)
   {X:Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
   (D:Diagram g X) {V} (R:Stage X p n V),
   |(R.source D hh s.initial).energy-(R.source D hh s.finish).energy| ≤ ε:=by
 filter_upwards [transport.{u} p h (ε/(8*h)) hh (by positivity)] with n tr
 intro Y Z _ _ s g G X _ _ _ D V R
 exact prices_compare hh _ _ fun t ht => by
  rw [R.source_price,R.source_price]; exact tr G D R.arena t ht
lemma exclusion (p:Plan) {V} (hv:0≤V):
  ∀ᶠ n in atTop,
   ∀ {Y Z Z':Type} [Fintype Y] [Fintype Z] [Fintype Z']
   {s:Source p n Y}
   {g:Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
   {g':Bip (Fin p.N) (Fin 2) Y Z' (p.farErr n)}
   (_:Near s g) (_:Far s g')
   {X:Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
   (D:Diagram g X) (D':Diagram g' X) (_:Stage X p n V),
   ¬ D.S≤D'.S:=by
 let ε:=gap p/4
 have hε:0<ε:=by unfold ε; linarith [gap_pos p]
 have hgap:3*ε<gap p:=by unfold ε; linarith [gap_pos p]
 obtain ⟨h,low,hh⟩:=
  ((positive_gap.{u} p hv hgap).and (eventually_gt_atTop 0)).exists
 filter_upwards [low,far_conservation.{u} p hε hh,
  (p.nearErr_tendsto.const_mul (4*h^2)).eventually
   (gt_mem_nhds (by simpa using hε))] with n near far err
 intro Y Z Z' _ _ _ s g g' G G' X _ _ _ D D' R le
 have h₀:=R.compatible D hh D' le s.initial
 have h₁:=R.compatible D hh D' le s.finish
 linarith only [near hh G D R,(abs_le.mp (far G' D' R)).2,(abs_le.mp h₀).2,
  (abs_le.mp h₁).1,err]
end CurveBSD.BSD.P7.Energy
end
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
namespace BSD.P7.Energy
open P2 H SharedCat Obs CategoryTheory CategoryTheory MonoidalCategory
variable {A:Arith} (D:BitDeck A)
variable {X:A.G} {n V:ℝ} {q:ℕ}
variable {α β:Type} [FinAlphabet α] [FinAlphabet β]
include D in
open Real in
private lemma session (hx:size (⊤:Subobject X)=1)
  (hn:0<n) (hq:2≤q) (hr:Obs.Radix (α×β))
  (hv:log (Nat.card (α×β))/(log q*n)≤V):
  Nonempty (Session (Subobject X) α β q n V):=by
 have:NeZero q:=⟨by omega⟩
 have hlog:0<log q:=log_pos (by exact_mod_cast hq)
 let c := √((log q*n)⁻¹)
 have hc:0≤c:=sqrt_nonneg _
 have P (z):c^2*z=z/(log q*n):=by
  rw [sq_sqrt (by positivity:0≤(log q*n)⁻¹)]
  ring
 have Q (k):c^2*(k*log q)=k/n:=by rw [P]; field_simp
 have Q1:c^2*log q=1/n:=by simpa using Q 1
 have rt (z) : √(c^2*z)=c * √z:=by rw [sqrt_mul (sq_nonneg _),sqrt_sq hc]
 have var_le (o:Obs (α×β)):c^2*o.entropy≤V:=by
  rw [P]; exact (div_le_div_of_nonneg_right o.entropy_le (by positivity)).trans hv
 have hy:=D.len_obj (α×β)
 let perm (e:Equiv.Perm (α×β)):=A.η.mapIso (D.move e.symm)
 refine ⟨{
  toPlane:=tensorPlane hx hy
  mosaic:=tensorMosaic hx hy
  q_min:=hq
  n_pos:=hn
  digit:=fun o => (D.read o).scale c
  variance:=fun o => c^2*o.entropy
  var_pos:=fun o => mul_nonneg (sq_nonneg _) o.entropy_nonneg
  var_le:=var_le
  var_digits:=fun h => by rw [h.entropy,Q]
  law:=fun o => by
   rw [Score.law_scale _ hc,D.read_law]
   exact Gaussian.scale _
  flat:=fun e => (flat D hc Q1 e).choose
  flat_part:=fun e => (flat D hc Q1 e).choose_spec
  permY:=fun e => Subobject.pushOrderIso (perm e).hom
  permZ:=fun e => Subobject.pushOrderIso (X ◁ (perm e).hom)
  perm_level := ?_
  perm_size:=fun e z => size_push_of_mono (X ◁ (perm e).hom) z
  perm_block:=fun e => perm_block hx hy (perm e)
  mutual_list := ?_
  list_pair := ?_
 }⟩
 · intro o p d h
   rw [Score.inner_scale _ _ hc,Score.inner_comm,Score.inner_scale _ _ hc,Score.inner_comm,
    ← mul_assoc, ← sq, ← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
   apply (mul_le_mul_of_nonneg_left (D.pairing_list hr h) (sq_nonneg c)).trans
   have hp:c^2*p.entropy≤V+charge q n d:=
    (var_le p).trans (le_add_of_nonneg_right (charge_nonneg hn))
   calc
    _=charge q n d + √(charge q n d) * √(c^2*p.entropy):=by
     rw [charge, ← P,rt,rt]; ring
    _≤_:=by unfold loss; gcongr
 · intro o p d h k
   rw [Score.d₂_scale (D.read_l2 _) (D.read_l2 _) hc,charge, ← P,rt,mul_left_comm 2 c]
   exact mul_le_mul_of_nonneg_left (D.mutual_list hr h k) hc
 · intro e o a
   change (Score.slideIso (D.move e.symm) ((D.read o).scale c)).level a=_
   rw [Score.slideIso_scale,D.move_read,Equiv.symm_symm]
private noncomputable def width (p:Plan):=
 ((p.r:ℝ)+2*p.u+1)*(p.σ+deg p.E*p.K)
private lemma width_nonneg (p:Plan):0≤width p:=by
 have hk:0≤p.K:=by linarith [p.K_ge]
 have hs:=p.σ_pos
 unfold width
 positivity
include D in
private lemma stage (hx:size (⊤:Subobject X)=1) (p:Plan) (m:ℕ):
  Nonempty (Stage (Subobject X) p m (width p)):=by
 have:=FinAlphabet.of (p.Active m)
 have:=FinAlphabet.of (p.W (p.s m))
 refine session D hx (p.score_pos m) p.one_lt_q
  (Obs.Radix.of_prime_pow p.q_primePow (p.card_strings m)) ?_
 rw [p.card_strings,Nat.cast_pow,Real.log_pow,Nat.cast_add,
  div_le_iff₀ (mul_pos p.log_pos (p.score_pos m)),mul_comm (Real.log _), ← mul_assoc,
  mul_le_mul_iff_left₀ p.log_pos]
 unfold Plan.T width
 push_cast
 rw [mul_assoc (_+1)]
 apply le_trans _ (mul_le_mul_of_nonneg_left (p.M_bound m) (by positivity))
 rw [add_mul,add_mul,one_mul]
 gcongr
 · exact p.b_le_M m
 · exact p.s_le_M m
end BSD.P7.Energy
section
namespace BSD.P7
open CategoryTheory CategoryTheory SharedCat Filter Plan
universe u
lemma incompatibility (p:Plan):
  ∀ᶠ n:ℕ in atTop,
   ∀ {Y Z Z':Type} [Fintype Y] [Fintype Z] [Fintype Z']
    {s:Source p n Y}
    {g:Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
    {g':Bip (Fin p.N) (Fin 2) Y Z' (p.farErr n)}
    (_:Near s g) (_:Far s g')
    {A:P2.H.Arith.{u}} (_:Nonempty (P2.H.BitDeck A)) {V:A.G}
    (D:Diagram g (Subobject V)) (D':Diagram g' (Subobject V)),
    ¬ D.S≤D'.S:=by
 filter_upwards [Energy.exclusion.{u} p (Energy.width_nonneg p)] with n gap
 rintro Y Z Z' _ _ _ s g g' G G' A ⟨deck⟩ V D D'
 obtain ⟨R⟩:=Energy.stage deck D.size_top p n
 exact gap G G' D D' R
end BSD.P7
end
end CurveBSD
end
noncomputable section
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
open scoped TensorProduct
namespace BSD.Common
variable {K:Type} [Field K]
instance (p:Nat.Primes) (A:Type*) [AddCommGroup A]
  [Module.Finite ℤ_[p] (Tate p A)]:IsModuleTopology ℤ_[p] (Tate p A):=by
 apply IsModuleTopology.of_compact
instance (p:Nat.Primes) (A:Type*) [AddCommGroup A]
  [Module.Finite ℤ_[p] (Tate p A)]:CompactSpace (Tate p A):=
 Module.Finite.compactSpace ℤ_[p] _
open scoped BSD.ModuleTop in
instance (p:Nat.Primes) (A:Type*) [AddCommGroup A]
  [Module.Finite ℤ_[p] (Tate p A)]:T2Space (ℚ_[p] ⊗[ℤ_[p]] Tate p A):=
 IsModuleTopology.t2Space_of_free ℚ_[p] _
namespace GS
section Integral
variable (G:GS K) [G.LocallyFiniteType] (p:Nat.Primes)
abbrev TpRep:CRep ℤ_[p] (GalAbs K):=
 CRep.of (G.ρT p) (by exact (G.galPts.tate p).cont)
variable {G} {H:GS K} [H.LocallyFiniteType]
def NatHom.onTpRep (f:G ⟶ H):G.TpRep p ⟶ H.TpRep p where
 hom:=f.onTp p
 comm:=onTp_intertwines p f
 cont:=(f.onGalPts.tate p).cont
@[simp] lemma onTpRep_hom (f:G ⟶ H):(f.onTpRep p).hom=f.onTp p:=rfl
end Integral
instance (G:GS K) [G.FiniteType] [G.IsSmooth] (n:ℕ) [NeZero (n:K)]:
  Finite (ntors G.galPts n):=
 inferInstanceAs (Finite (ntors (G.pts (AlgebraicClosure K)) n))
variable (G:GS K) [G.LocallyFiniteType] (p:Nat.Primes)
 [Module.Finite ℤ_[p] (G.Tp p)]
abbrev VpRep:CRep ℚ_[p] (GalAbs K):=
 (G.TpRep p).baseChange ℚ_[p]
variable {G} {H:GS K} [H.LocallyFiniteType] [Module.Finite ℤ_[p] (H.Tp p)]
def NatHom.onVpRep (f:G ⟶ H):G.VpRep p ⟶ H.VpRep p:=
 (f.onTpRep p).baseChange ℚ_[p]
@[simp] lemma onVpRep_hom (f:G ⟶ H):(f.onVpRep p).hom=f.onVp p:=rfl
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
open CAT
open CategoryTheory MonoidalCategory
open P2.Count (Scale)
namespace Sat
variable {P:Places} {G H K:Rig} {σ:Scale}
variable {A B:Label σ} {j:Option P}
variable {X:Anchored P G σ} {Y:Anchored P H σ} {Z:Anchored P K σ}
open Raw Filter Filter Topology Anchored
section Limit
variable {I:Type} [Nonempty I] {D:I → Rig} {B : ∀ i,Anchored P (D i) σ}
variable {l:Ultrafilter I} {f : ∀ i,Step X (B i)}
structure Clear (l:Ultrafilter I) (f : ∀ i,Step X (B i)):Prop where
 fits {A:Label σ} {x:X.st none A}:Centered x → Fits l B (fun i => (f i).map none x)
namespace Clear
variable (h:Clear l f)
include h
lemma slot {x:X.st j A} (hx:Centered x):
  Slot l B (load l B (fun i => (f i).map j x)) (fun i => (f i).map j x):=by
 have hb:UL.Bd l 0 (fun i => (f i).map j x):=
  ⟨_, .of_forall fun i => (dist_comm ..).trans_le ((f i).norm_map hx).le⟩
 cases j
 · exact slot_none l B hb (h.fits hx)
 · exact slot_some l B hb
lemma tuned:Tuned l B:=by
 intro A t
 have hx:=h.fits (X.centered_c none (Set.mem_univ t) A)
 simp only [Step.map_c] at hx
 exact hx
def step:Step X (ul l B h.tuned) where
 map j {_} x:=load l B (fun i => (f i).map j x)
 centered hx:=(h.slot hx).centered (.of_forall fun i => (f i).centered hx)
 dist_map hx hy:=tendsto_nhds_unique_of_eventuallyEq
  ((h.slot hx).dist_lim (h.slot hy)) tendsto_const_nhds
  (.of_forall fun i => (f i).dist_map hx hy)
 map_c j t A:=(h.slot (X.centered_c j (Set.mem_univ t) A)).eq
  (slot_c h.tuned j t A) (.of_forall fun i => (f i).map_c ..)
 map_act e:=fun hx => (h.slot (hx.as_act e)).eq ((h.slot hx).act e)
  (.of_forall fun i => (f i).map_act e hx)
 map_ten hx hy:=(h.slot (hx.as_ten hy)).eq ((h.slot hx).ten (h.slot hy))
  (.of_forall fun i => (f i).map_ten hx hy)
 map_R v {A x} hx:=(h.slot (j:=some v) (A:=A) (x:=X.R v x) ((X.centered_R v _).mpr hx)).eq ((h.slot hx).R v)
  (.of_forall fun i => (f i).map_R v hx)
 h_le hx:=(h.slot hx).h_le (.of_forall fun i => (f i).h_le hx)
end Clear
lemma clear_const (X:Anchored P G σ) (l:Ultrafilter I):
  Clear l (fun _ => Step.id X):=by
 constructor
 intro A x _
 have h:=HSystem.sits_diag_gen (T:=X.toHSystem) l x
 exact h.mem
end Limit
namespace Flight
variable {F:Flight P G σ} {l:Ultrafilter ℕ}
lemma Coasts.misty (hl:(l:Filter ℕ)≤atTop) {k}
  {x:Row F.stop none A} (hx:F.Coasts k x):
  Misty l (fun i => (F.stop i).gen) ((array l F.stop).F.obj A) x:=by
 obtain ⟨r,hd,hμ⟩:=hx.limits
 exact ⟨r,hd.mono_left hl,hμ.mono_left hl⟩
variable (F)
lemma clearFlight (hl:(l:Filter ℕ)≤atTop):Clear l F.step:=
 ⟨fun hx => ((coasts_map 0 hx).misty hl).near⟩
lemma turns (hl:(l:Filter ℕ)≤atTop):
  Turns (F.clearFlight hl).step:=by
 intro A
 refine F.hasDyadic _ (load l F.stop) (fun _ _ => rfl) ?_ ?_
 · intro k x y hx hy
   exact tendsto_nhds_unique_of_eventuallyEq
    ((hx.misty hl).sits.dist_lim (hy.misty hl).sits) tendsto_const_nhds
    (((eventually_ge_atTop k).filter_mono hl).mono fun _ hi => hx.distance hy hi)
 · intro k x hx
   exact (hx.misty hl).sits.fog (hx.misty hl)
end Flight
lemma turning (o:Ornament P) (σ:Scale):HasTurns o σ:=by
 intro G X h
 obtain ⟨F,rfl,hF⟩:=flight o h
 obtain ⟨l,hl⟩ : ∃ l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop:=⟨_,Ultrafilter.of_le _⟩
 exact ⟨_,ul l F.stop (F.clearFlight hl).tuned,Ornament.On.ul l hF,_,F.turns hl⟩
variable {o:Ornament P}
variable {I:Type} [Nonempty I] {l:Ultrafilter I}
lemma phi_lim {D:I → Rig} {B : ∀ i,Anchored P (D i) σ}
  (g:Tuned l B) (s:Finset P)
  {z : ∀ j,(array l B).st j A} {zz : ∀ i j,(B i).st j A}
  {x:(array l B).st none A} {xx:Row B none A}
  (hz : ∀ j,Slot l B (z j) (fun i => zz i j)) (hx:Slot l B x xx):
  ∃ r,phi (ul l B g) s z x≤r ∧
   Tendsto (fun i => phi (B i) s (zz i) (xx i)) l (𝓝 r):=by
 obtain ⟨r,hr,lim⟩:=Sits.aug_lim (T:=fun i => (B i).toHSystem) hx.gen s
  (z:=fun i v => zz i (some v)) (fun v => (hz (some v)).loc)
 refine ⟨_,add_le_add_left (add_le_add_left hr _) _,(lim.add ?_).add ?_⟩
 · exact (WithTop.continuous_coe.tendsto _).comp (hx.pair_lim (hz none)).neg
 · exact (WithTop.continuous_coe.tendsto _).comp ((hx.norm_lim.pow 2).div_const 2)
section
variable {ns:I → Model o X} (h:Clear l (fun i => (ns i).first))
lemma mark (h:Clear l (fun i => (ns i).first)):
  o.On (ul l (fun i => (ns i).world) h.tuned).toHSystem:=
 Ornament.On.ul l fun i => (ns i).mark
abbrev gather:Model o X:=
 ⟨_,_,mark h,h.step⟩
def Pool {s:Site P σ} (x:Point (gather h).world s)
  (xx : ∀ i,Point (ns i).world s):Prop:=
 Slot l (fun i => (ns i).world) x.1 (fun i => (xx i).1)
lemma Pool.slot {h:Clear l (fun i => (ns i).first)} {s:Site P σ}
  {x:Point (gather h).world s} {xx} (hx:Pool h x xx):
  Slot l (fun i => (ns i).world) x.1 (fun i => (xx i).1):=hx
lemma run_pool (t:Build X) (a:Packet (gather h).world t.args)
  (aa : ∀ i,Packet (ns i).world t.args)
  (ha : ∀ j,Pool h (a j) (fun i => aa i j)):
  Pool h (t.run (gather h) a) (fun i => t.run (ns i) (aa i)):=by
 cases t with
 | copy _ x => exact h.slot x.2
 | move _ e => exact (ha ()).slot.act e
 | tensor => exact (ha false).slot.ten (ha true).slot
 | specialize v => exact (ha ()).slot.R v
 | blend _ r => exact (ha false).slot.mix (ha true).slot r
 | dilate _ r => exact (ha ()).slot.scale r
lemma score_gather (t:Request X)
  (a:Packet (gather h).world t.args) (b:Packet (gather h).world t.outs)
  (aa : ∀ i,Packet (ns i).world t.args) (bb : ∀ i,Packet (ns i).world t.outs)
  (ha : ∀ j,Pool h (a j) (fun i => aa i j))
  (hb : ∀ j,Pool h (b j) (fun i => bb i j))
  {v:EReal} (hv : ∀ᶠ i in (l:Filter I),score (ns i) t (aa i) (bb i)≤v):
  score (gather h) t a b≤v:=by
 cases t with
 | build t =>
   exact le_of_tendsto (EReal.tendsto_coe.mpr
    ((hb ()).slot.dist_lim (run_pool h t a aa ha).slot)) hv
 | close _ r =>
   rw [score]
   simp only [score] at hv
   exact iSup_le fun n => le_of_tendsto
    (EReal.tendsto_coe.mpr (((hb ()).slot.dist_lim (ha n).slot).sub_const (r n)))
    (hv.mono fun i hi => (le_iSup _ n).trans hi)
 | split =>
   exact le_of_tendsto (EReal.tendsto_coe.mpr
    ((ha ()).slot.dist_lim ((hb false).slot.ten (hb true).slot))) hv
 | opt A s =>
   obtain ⟨_,hr,lim⟩:=phi_lim h.tuned s (zz:=fun i j => (aa i j).1)
    (fun j => (ha j).slot) (hb ()).slot
   exact ((ext_le_ext ..).mpr hr).trans
    (le_of_tendsto ((continuous_ext.tendsto _).comp lim) hv)
end
lemma ballot {ms ns:I → Model o X}
  (h:Clear l (fun i => (ns i).first))
  (q : ∀ i,(tableau o X).Map (ms i) (ns i))
  (fog : ∀ i A (x:Point (ms i).world (none,A)),Fog ((q i).send x).1):
  Nonempty ((tableau o X).Limit l ms):=by
 have ready (s:Site P σ) (xx : ∀ i,Point (ms i).world s):
   ∃ x:Point (gather h).world s,(tableau o X).Bd xx →
    Pool h x (fun i => (q i).send (xx i)):=by
  rcases s with ⟨j,A⟩
  by_cases hb:(tableau o X).Bd xx
  swap
  · exact ⟨⟨0,centered_zero⟩,fun k => (hb k).elim⟩
  obtain ⟨n,hn⟩:=hb
  let B:=fun i => (ns i).world
  let z:Row B j A:=fun i => ((q i).send (xx i)).1
  have hz:UL.Bd l 0 z:=
   ⟨n,.of_forall fun i => (dist_comm ..).trans_le ((q i).small (hn i))⟩
  have k:Slot l B (load l B z) z:=by
   cases j
   · have mist:Misty l (fun i => (B i).gen) ((array l B).F.obj A) z:=
      .of_fog hz (.of_forall fun i => fog i A (xx i))
     exact mist.sits
   · exact slot_some l B hz
  exact ⟨⟨_,k.centered (.of_forall fun i => ((q i).send (xx i)).2)⟩,fun _ => k⟩
 choose lim hl using ready
 exact ⟨{
  target:=gather h
  lim:=lim _
  small _ hx:=le_of_tendsto (hl _ _ ⟨_,hx⟩).slot.norm_lim
   (.of_forall fun i => (q i).small (hx i))
  cost_le t a b ha hb _ hv:=score_gather h t _ _
   (fun i j => (q i).send (a i j)) (fun i j => (q i).send (b i j))
   (fun j => hl _ _ (ha j)) (fun j => hl _ _ (hb j))
   (hv.mono fun i hi => ((q i).cost_le t _ _).trans hi) }⟩
lemma clear_of_fog {D:I → Rig} {B : ∀ i,Anchored P (D i) σ}
  (l:Ultrafilter I) (f : ∀ i,Step X (B i))
  (hf : ∀ i A (x:X.st none A),Centered x → Fog ((f i).map none x)):
  Clear l f:=by
 constructor
 intro A x hx
 have h:Misty l (fun i => (B i).gen) ((array l B).F.obj A) (fun i => (f i).map none x):=
  .of_fog ⟨_, .of_forall fun i => (dist_comm ..).trans_le ((f i).norm_map hx).le⟩
   (.of_forall fun i => hf i A x hx)
 exact h.near
lemma compact (o:Ornament P) (X:Anchored P G σ):Compact o X:=by
 intro I _ l ms
 have (i:I) : ∃ (N:Model o X) (q:(tableau o X).Map (ms i) N),
   (∀ A (x:X.st none A),Centered x → Fog (N.first.map none x)) ∧
   (∀ A (x:Point (ms i).world (none,A)),Fog (q.send x).1):=by
  obtain ⟨_,_,h,f,t⟩:=turning o σ (ms i).world (ms i).mark
  exact ⟨(ms i).more f h,advance _ f h,
   fun _ _ hx => t.fog ((ms i).first.centered hx),fun _ x => t.fog x.2⟩
 choose ns q first fog using this
 exact ballot (ns:=ns) (clear_of_fog l _ first) q fog
end Sat
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
open CAT
open CategoryTheory MonoidalCategory
open P2.Count (Scale)
open Device Stab Sat
open Functor.Monoidal
variable {P:Places} {G:Rig} {σ:Scale} {A B C:Label σ} {S:Allows G}
namespace Stab.Growth
variable {U V:Raw G} (g:Growth S U V) (F:Assignment G σ)
variable {Z:G}
lemma drift_map (x:U.pt (Z ⊗ F.F.obj A)) (f:Label.Map A B) (y:F.point U B):
  drift F (g.map x) f (g.map y)=drift F x f y:=by
 unfold drift frame
 rw [← map_ten, ← map_act, ← map_act, ← map_act,dist_map]
lemma label_ten (x:F.point U A) (y:F.point U B):
  g.map (F.ten x y)=F.ten (g.map x) (g.map y):=by
 simp only [Assignment.ten,map_act,map_ten]
variable [U.Geo] [V.Geo]
lemma map_mix (t:ℝ) (x y:U.pt Z):
  g.map (mix t x y)=mix t (g.map x) (g.map y):=
 g.base.map_mix ..
lemma echo_map (q t:ℝ) (a:ℝ → U.pt Z) (x:U.pt Z):
  echo q t (fun s => g.map (a s)) (g.map x)=echo q t a x:=by
 unfold echo
 rw [← g.dist_map (arc _ _ a x)]
 simp only [arc,map_mix,map_zero]
variable {c:ℝ → ∀ A,F.point U A}
variable (h : ∀ Z,S.ok Z → Durable F U c Z)
include h
lemma bounces (A:Label σ):
  Bounces (fun s => g.map (c s A)):=by
 intro q hq t x
 obtain ⟨Z,r,y,e⟩:=g.owns x
 have hy:Sat.gap y=0:=by
  rw [Sat.gap,dist_eq_zero]
  apply (g.agree_map ..).mp
  rw [← e]
  exact slots_cyl ..
 refine le_antisymm ?_ dist_nonneg
 rw [← echo_cyl _ _ _ _ Z,e]
 have hm (s):(Device.ten _ (g.map (c s A)) (0:V.pt Z))=g.map ((Device.ten _ (c s A) 0)):=by simp
 simp only [hm]
 rw [echo_map]
 exact ((h Z r).echo_le hq t y).trans (by rw [hy,mul_zero])
omit [V.Geo] in
lemma ea (t:ℝ):EA (X:=F.dev V) (fun A => g.map (c t A)):=by
 intro A B C f k x
 obtain ⟨Z,r,y,e⟩:=g.owns (show V.pt (F.F.obj A) from x)
 have e':(Device.ten _ (0:V.pt Z) ((show V.pt (F.F.obj A) from x)))=g.map ((Device.act _ (β_ _ _) y)):=by
  rw [map_act, ← e,act_braid]
 erw [← drift_cyl _ _ _ _ Z, ← drift_cyl _ _ f _ Z,e',drift_map,drift_map]
 exact (h Z r).ea _ _ _ _
omit [V.Geo] in
lemma coil (hc:Coil (X:=F.dev U) Set.univ c):
  Coil (X:=F.dev V) Set.univ (fun t A => g.map (c t A)) where
 coherent t ht:=by
  constructor
  · intro A B e
    exact (g.map_act (F.F.mapIso e) _).symm.trans (congrArg g.map ((hc.coherent t ht).act e))
  · intro A B
    exact (congrArg g.map ((hc.coherent t ht).tensor A B)).trans (g.label_ten F _ _)
 control hs ht he:=by
  intro A B e
  rename_i s t
  change (Device.act _ (F.F.mapIso _) (F.ten (g.map (c s A)) (g.map (c t B)))) =
   F.ten (g.map (c s A)) (g.map (c t B))
  rw [← g.label_ten, ← g.map_act]
  exact congrArg g.map (hc.control hs ht he e)
 ea t _:=g.ea F h t
omit h
lemma label_split (ample:Ample S U) (p : ∀ A,S.ok (F.F.obj A))
  {x:F.point U (A ⊗ B)} (cx:Centered x)
  (k:F.act (flipSnd A B) (F.ten x x)=F.ten x x):
  ∃ (u:F.point V A) (v:F.point V B),Centered u∧Centered v∧g.map x=F.ten u v:=by
 let e:=μIso F.F A B
 have w:Swap ((Device.act _ e.symm x)):=by
  apply (pull_swap F.F _).mp
  change Swap (X:=F.dev U) (U.act e ((Device.act _ e.symm x)))
  rw [act_symm_act]
  exact k
 obtain ⟨u,v,hu,hv,d⟩:=g.split ample (p A) (p B) (cx.act _) w
 refine ⟨u,v,hu,hv,?_⟩
 change _=(Device.act _ e _)
 rw [← d,g.map_act,act_symm_act]
end Stab.Growth
namespace Sat
structure Shell (X:Anchored P G σ) where
 allows:Allows G
 ok (A:Label σ):allows.ok (X.F.obj A)
 hard (j Z):allows.ok Z → Hard X j Z
 room:Room allows X.toSystem
namespace Shell
variable {X:Anchored P G σ} (s:Shell X)
lemma ample (j:Option P):Ample s.allows (X.site j):=by
 cases j
 · exact s.room.gen
 · exact s.room.loc _
variable {V:HSystem P G} (g:Crown s.allows X.toHSystem V)
def growAt:(j:Option P) → Growth s.allows (X.site j) (V.site j)
 | none => g.gen
 | some v => g.loc v
def c' (j:Option P) (t:ℝ) (A:Label σ):=
 (s.growAt g j).map (X.c j t A)
lemma c'_zero (j A):s.c' g j 0 A=0:=by
 simp [c']
lemma c'_dist (j A t u):
  dist (s.c' g j t A) (s.c' g j u A) = |t-u| * √A.rate:=by
 simp only [c',Growth.dist_map]
 exact X.dist_c ..
lemma spin (j A):
  ∃ d:Splitter ((V.site j).pt (X.F.obj A)), ∀ t,d.shift t 0=s.c' g j t A:=
 ((s.growAt g j).bounces X.toAssignment (s.hard j) A).split
  (s.c'_zero g j A) (s.c'_dist g j A)
abbrev after:Anchored P G σ where
 toHSystem:=V
 toAssignment:=X.toAssignment
 c:=s.c' g
 c_zero:=s.c'_zero g
 coil j:=(s.growAt g j).coil X.toAssignment (s.hard j) (X.coil j)
 ray_c j A:=by
  intro t u _ _
  exact s.c'_dist g j A t u
 centered_c j {_} ht A:=((s.growAt g j).centered_map _).mpr (X.centered_c j ht A)
 h_c ht A:=(g.h_map _).trans (X.h_c ht A)
 R_c v t A:=(g.map_R ..).symm.trans (congrArg (g.loc v).map (X.R_c ..))
 spin j A:=(s.spin g j A).choose
 spin_zero j A:=(s.spin g j A).choose_spec
def step:Step X (s.after g) where
 map j:=(s.growAt g j).map
 centered {j _ x}:=((s.growAt g j).centered_map x).mpr
 dist_map {j _ x y} _ _:=(s.growAt g j).dist_map x y
 map_c _ _ _:=rfl
 map_act {j _ _} e:=fun _ => (s.growAt g j).map_act (X.F.mapIso e) _
 map_ten {j _ _}:=fun _ _ => (s.growAt g j).label_ten X.toAssignment _ _
 map_R v:=fun _ => g.map_R v _
 h_le _:=g.h_le _
lemma mark {o:Ornament P} (h:o.On X.toHSystem):o.On (s.after g).toHSystem:=
 ⟨o.embed g.embed h.1,fun L a => g.law L (h.2 L a)⟩
end Shell
lemma hasSplits_of_shell (o:Ornament P) (σ:Scale)
  (hy : ∀ {G} (X:Anchored P G σ),o.On X.toHSystem →
   ∃ (H:Rig) (Y:Anchored P H σ),o.On Y.toHSystem∧Nonempty (Step X Y)∧Nonempty (Shell Y)):
  HasSplits o σ:=by
 intro G X h j A B x hx k
 obtain ⟨_,Y,hy,⟨f⟩,⟨s⟩⟩:=hy X h
 obtain ⟨V,⟨g⟩⟩:=crown s.room
 refine ⟨_,s.after g,s.mark g hy,f.trans (s.step g), ?_⟩
 apply (s.growAt g j).label_split Y.toAssignment (s.ample j) s.ok (f.centered hx)
 rw [← f.map_ten hx hx, ← f.map_act _ (hx.as_ten hx),k]
open Raw Filter Filter Topology
variable {I:Type} [Nonempty I] {R:I → Rig} {l:Ultrafilter I}
abbrev fan (F : ∀ i,Assignment (R i) σ):Assignment (piRig R) σ where
 F:=piLabel (fun i => (F i).F) (fun i => (F i).count)
 count A:=(F _).count A
section
variable {U : ∀ i,Raw (R i)} {p:(piAmbient l U).Region} {D Z:piRig R}
lemma gap_lim {a:p.raw.pt (D ⊗ Z)} {x} (h:Sits a x):
  Tendsto (fun i => gap (x i)) l (𝓝 (gap a)):=
 ((h.ten sits_zero).act (slots D (β_ Z Z))).dist_lim (h.ten sits_zero)
variable (F : ∀ i,Assignment (R i) σ)
lemma drift_lim {a:p.raw.pt (Z ⊗ (fan F).F.obj A)}
  {b:(fan F).point p.raw B} {x y} (h:Sits a x) (k:Sits b y)
  (f:Label.Map A B):
  Tendsto (fun i => drift (F i) (x i) f (y i)) l (𝓝 (drift (fan F) a f b)):=by
 have w:Sits (frame (fan F) a b) (fun i => frame (F i) (x i) (y i)):=
  ((h.ten k).act (α_ _ _ _)).act (Z ◁ᵢ μIso (fan F).F A B)
 exact (w.act (Z ◁ᵢ (fan F).F.mapIso (Label.S f))).dist_lim w
variable [∀ i,(U i).Geo] [p.raw.Geo]
lemma echo_lim (q t:ℝ) {c:ℝ → p.raw.pt D} {cc : ∀ i,ℝ → (U i).pt (D i)}
  {a:p.raw.pt D} {x} (hc : ∀ s,Sits (c s) (fun i => cc i s)) (h:Sits a x):
  Tendsto (fun i => echo q t (cc i) (x i)) l (𝓝 (echo q t c a)):=
 ((h.mix (hc _) _).mix (hc _) _).dist_lim ((h.mix sits_zero _).mix sits_zero _)
lemma durable_lim
  {c:ℝ → ∀ A,(fan F).point p.raw A}
  {cc : ∀ i,ℝ → ∀ A,(F i).point (U i) A}
  (hc : ∀ s A,Sits (c s A) (fun i => cc i s A))
  (h : ∀ i,Durable (F i) (U i) (cc i) (Z i)):
  Durable (fan F) p.raw c Z where
 echo_le {A q} hq t x:=by
  exact le_of_tendsto_of_tendsto'
   (echo_lim q t (D:=(fan F).F.obj A ⊗ Z) (c:=fun s => (Device.ten _ (c s A) 0))
    (cc:=fun i s => (Device.ten _ (cc i s A) 0))
    (fun s => (hc s A).ten sits_zero) (sits x))
   ((gap_lim (sits x)).const_mul 2)
   (fun i => (h i).echo_le (A:=A) hq t (piRow x i))
 ea {A B C} t f g x:=by
  exact le_of_tendsto_of_tendsto'
   (drift_lim F (A:=A) (Z:=Z) (sits x) (hc t C) (fun n => g n∘f n))
   ((drift_lim F (sits x) (hc t B) f).const_mul 4)
   (fun i => (h i).ea t f g (piRow x i))
end
open Anchored
lemma hard_ul {M : ∀ i,Anchored P (R i) σ} (g:Tuned l M)
  {j:Option P} {Z:piRig R} (h : ∀ i,Hard (M i) j (Z i)):
  Hard (ul l M g) j Z:=by
 cases j with
 | none =>
   exact durable_lim (fun i => (M i).toAssignment) (cc:=fun i => (M i).c none)
    (fun t A => (slot_c g none t A).gen) h
 | some v =>
   exact durable_lim (fun i => (M i).toAssignment) (cc:=fun i => (M i).c (some v))
    (fun t A => (slot_c g (some v) t A).loc) h
def tagged (X:Anchored P G σ):Allows G where
 ok Z := ∃ A,Nonempty (Z ≅ X.F.obj A)
 unit:=⟨_,⟨εIso _⟩⟩
 ten:=by
  rintro _ _ ⟨A,⟨e⟩⟩ ⟨B,⟨f⟩⟩
  exact ⟨A ⊗ B,⟨(e ⊗ᵢ f) ≪≫ μIso ..⟩⟩
def shell {R:ℕ → Rig} {l:Ultrafilter ℕ} (hl:(l:Filter ℕ)≤atTop)
  {M : ∀ i,Anchored P (R i) σ} (g:Tuned l M):
  Shell (ul l M g) where
 allows := .pi (fun i => tagged (M i))
 ok A i:=⟨A,⟨Iso.refl _⟩⟩
 hard j Z k:=hard_ul g (fun i => by
  obtain ⟨_,⟨e⟩⟩:=k i
  exact hard (M i) j e)
 room:=room_ul (S:=fun i => tagged (M i)) hl (by
  rintro i _ ⟨_,⟨e⟩⟩
  exact (cnt_iso e).trans ((M i).count _)) (fun i => (M i).toSystem)
lemma splits (o:Ornament P) (σ:Scale):HasSplits o σ:=by
 apply hasSplits_of_shell
 intro G X h
 obtain ⟨l,hl⟩ : ∃ l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop:=⟨_,Ultrafilter.of_le _⟩
 let g:=clear_const X l
 exact ⟨_,ul l _ g.tuned,Ornament.On.ul l (fun _ => h),⟨g.step⟩,⟨shell hl g.tuned⟩⟩
end Sat
end CurveBSD.BSD.H2
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open CategoryTheory MonoidalCategory
open P2.Count (Scale)
variable {P:Places} {G:Rig} {σ:Scale}
lemma saturate (o:Ornament P) (X:Anchored P G σ) (h:o.On X.toHSystem):
  ∃ (H:Rig) (Y:Anchored P H σ),o.On Y.toHSystem ∧
   ∃ q:Bouquet Y,
    (∀ A,HasDyadic (q.set none A)) ∧
    ∃ f:Step X Y, ∀ j A (x:X.st j A),Centered x → f.map j x∈q.set j A:=by
 exact Sat.dispatch h (Sat.splits o σ) (Sat.turning o σ) (Sat.compact o X)
end CurveBSD.BSD.H2
end
end
section
open Filter
namespace CurveBSD
noncomputable section
open Set Filter Filter Topology
namespace BSD.H.Restrict.Microscope
open P2 P2.H Primary SharedCat
open Score OrderDual
variable {u:Ultrafilter ℕ} {π:Plate u}
variable {Y:ℕ → Type} [∀ n,CompleteLattice (Y n)] [∀ n,MetricSpace (Y n)]
 [∀ n,LengthLattice (Y n)]
variable {M:Microscope Y π}
 {K:ℕ → Level}
def orbit {s:Sector} (h : ∀ᶠ n in u,s.Here (K n)):Orbit u (fun n => shares (K n)) where
 s n:=s.district (K n)
 ω:=s.pole.width
 weight:=tendsto_const_nhds.congr' (h.mono fun _ hn => hn.weight.symm)
section
variable {s:Sector} {h : ∀ᶠ n in u,s.Here (K n)}
 {B : ∀ n,Body (Y n) (shares (K n))}
 {F:M.Film} {D t:ℝ}
 (Z:Zone F B (orbit h) D)
lemma Zone.tendsto_miss (ht:t∈Icc 0 D) (k a b):
  Tendsto (M.miss B s t k a b) ↑π.v
   (𝓝 (dirDist (Z.mesh.r t (F.q a)⊓Z.mesh.r t (F.q b)) (Z.mesh.r t (F.q k)))):=by
 rw [dirDist_eq_size_sup_sub,Z.red ht,Z.red ht,Z.red ht, ← InfHomClass.map_inf,
  ← SupHomClass.map_sup]
 refine ((Z.size_limit _).sub (Z.size_limit _)).congr fun i => ?_
 simp only [Lens.valn, ← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
 rfl
def Cross (F:M.Film) (B : ∀ n,Body (Y n) (shares (K n)))
  {s:Sector} (h : ∀ᶠ n in u,s.Here (K n)) (t:ℝ) (k a b:F.T):Prop:=
 ∀ ⦃D⦄ (Z:Zone F B (orbit h) D),t∈Icc 0 D →
  Z.mesh.r t a⊓Z.mesh.r t b≤Z.mesh.r t k
lemma Zone.cross (ht:t∈Icc 0 D) {k a b}
  (hx:Z.mesh.r t a⊓Z.mesh.r t b≤Z.mesh.r t k):Cross F B h t k a b:=by
 intro D' Z' ht'
 obtain ⟨k,rfl⟩:=F.surj k
 obtain ⟨a,rfl⟩:=F.surj a
 obtain ⟨b,rfl⟩:=F.surj b
 rw [← dirDist_eq_zero,tendsto_nhds_unique
  (Z'.tendsto_miss ht' k a b) (Z.tendsto_miss ht k a b),dirDist_eq_zero]
 exact hx
def Paid (F:M.Film) (B : ∀ n,Body (Y n) (shares (K n))) (x:F.T):=
 ∃ c,F.Good (fun n => (B n).cost) x c
lemma realize (m:F.Monitor B) (ht:0≤t)
  {k a b} (hk:Paid F B k) (ha:Paid F B a) (hb:Paid F B b)
  (hx:Cross F B h t k a b):
  sat (m.pick k) ≤ sat (m.pick a) ⊔ sat (m.pick b) ⊔ (m.A.sector s t).down m.T := by
 obtain ⟨Z⟩:=F.zone B (orbit h) ht
 obtain ⟨_,k,rfl,hk⟩:=hk
 obtain ⟨_,a,rfl,ha⟩:=ha
 obtain ⟨_,b,rfl,hb⟩:=hb
 rw [← Depth.miss_zero,tendsto_nhds_unique
  (m.gap hk ha hb s ht) (Z.tendsto_miss ⟨ht,le_rfl⟩ k a b),dirDist_eq_zero]
 exact hx Z ⟨ht,le_rfl⟩
end
variable {X:ℕ → Type} [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
 [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
 [∀ n,CompleteSpace (Y n)]
namespace Frame
variable {A : ∀ n,Body (X n) (shares (K n))}
 {B : ∀ n,Body (Y n) (shares (K n))}
 {T : ∀ n,Twin (A n) (B n)}
 (D:Base u (fun n => (A n).cost))
 (F:M.Frame (fun n => (T n).G) (fun n => (B n).cost))
def Tested (f:Score D.T) (g:Score F.T):Prop:=
 ∃ z,(D.transport F).Rec z∧(∀ᶠ n in u,z n≤0) ∧
  f=D.record (emit z)∧g=F.record (emit z)
structure Exhibited (x:D.T) (y:F.T):Prop where
 test : ∃ f g,Tested D F f g∧f.strict 0=x∧g.strict 0=y
 paid:Paid D.toFilm A x
variable {D F} {x:D.T} {y:F.T} {f:Score D.T} {g:Score F.T}
lemma Exhibited.matching (hx:Exhibited D F x y):FiniteMatch D F x y:=
 let ⟨_,_,⟨z,hz,_,hf,hg⟩,e,e'⟩:=hx.test
 ⟨⟨emit z,0,D.agrees F hz,hf ▸ e.symm,hg ▸ e'.symm⟩,hx.paid⟩
lemma Exhibited.paid₂ (hx:Exhibited D F x y):Paid F.toFilm B y:=
 let ⟨_,hp⟩:=hx.paid
 ⟨_,(transfer_heights D F x y hx.matching.agree _).mp hp⟩
lemma Tested.trial (ht:Tested D F f g):Trial D F f g:=by
 obtain ⟨z,hz,hn,rfl,rfl⟩:=ht
 have ag:=D.agrees F hz
 obtain ⟨_,b,hb⟩:=ag.uniform
 let r:=max b 0
 let f n:=clip 0 r (emit z n)
 have he : ∀ᶠ n in u,emit z n=f n:=by
  filter_upwards [hb,hn] with n hb hn
  refine (clip_eq ⟨?_,hb.2.trans (const_mono (le_max_left ..))⟩).symm
  simpa [emit] using! (op_le_op ..).mpr hn
 exact ⟨f,r,le_max_right ..,fun _ => clip_bounds (le_max_right ..) _,
  ag.congr he,(D.record_congr he).symm,(F.record_congr he).symm⟩
lemma Tested.bound (ht:Tested D F f g) (t:ℝ):
  ∃ b,t≤b∧f≤const b∧g≤const b:=by
 obtain ⟨_,_,_,hf,_,rfl,rfl⟩:=ht.trial
 exact ⟨_,le_max_left ..,(D.bounds hf).2.trans (const_mono (le_max_right ..)),
  (F.bounds hf).2.trans (const_mono (le_max_right ..))⟩
lemma Tested.scale (ht:Tested D F f g) (c:ℝ):Tested D F (f.scale c) (g.scale c):=by
 obtain ⟨z,hz,hn,rfl,rfl⟩:=ht
 refine ⟨_,hz.scale c,hn.mono (fun _ h => (scale_mono c h).trans (by simp)),?_⟩
 rw [show emit (fun n => (z n).scale c)=fun n => (emit z n).scale c from
   funext fun n => op_scale (z n) c,D.record_scale (emit_uniform hz.uniform),
  F.record_scale (emit_uniform hz.uniform)]
 exact ⟨rfl,rfl⟩
private lemma op_injective {L:Type} [CompleteLattice L]:
  Function.Injective (fun f:Score L => f.op):=
 Function.LeftInverse.injective (g:=fun f:Score Lᵒᵈ => f.op) op_op
lemma Tested.sup {f' g'} (ht:Tested D F f g) (ht':Tested D F f' g'):
  Tested D F (f⊔f') (g⊔g'):=by
 obtain ⟨z,hz,hn,rfl,rfl⟩:=ht
 obtain ⟨w,hw,_,rfl,rfl⟩:=ht'
 refine ⟨_,hz.inf hw,hn.mono (fun _ => inf_le_of_left_le),?_,?_⟩
 · apply op_injective
   dsimp only
   rw [op_sup]
   exact ((D.transport F).bar_inf hz.uniform hw.uniform).symm
 · apply op_injective
   dsimp only
   rw [op_sup]
   exact ((D.transport F).send_inf hz hw).symm
variable {k:D.T} {j:F.T} {b:ℝ}
lemma net {S:Orbit u (fun n => shares (K n))}
  (Z:Zone D.toFilm A S b) (W:Zone F.toFilm B S b)
  (hk:Exhibited D F k j) (hx:Exhibited D F x y)
  (hl:k≤x) (hl':j≤y)
  (ht:Tested D F f g) (hf:f≤const b) (hg:g≤const b):
  Z.mesh.net b k x f=W.mesh.net b j y g:=
 let ⟨_,_,hp,e,e'⟩:=hk.test
 charge_net Z W hk.matching hx.matching hl hl' hf hg e e'
  (fun c _ => ((hp.scale c).sup ht).trial)
variable {s:Sector} (h : ∀ᶠ n in u,s.Here (K n))
lemma zero {x' y'} (hk:Exhibited D F k j) (hx:Exhibited D F x y) (hx':Exhibited D F x' y')
  (hl:k≤x) (hl':j≤y) (hle:k≤x')
  (hc : ∀ t:ℝ,0<t → Cross D.toFilm A h t k x x')
  (t:ℝ) (ht:0<t):Cross F.toFilm B h t j y y':=by
 obtain ⟨f,g,hf,e,e'⟩:=hx'.test
 intro a V ha
 have lim:=g.tendsto_strict_right 0
 rw [e'] at lim
 refine le_of_tendsto (tendsto_const_nhds.inf_nhds
  (((V.mesh.continuous ha).tendsto _).comp lim)) ?_
 filter_upwards [self_mem_nhdsWithin] with r hr
 let c:=t/r
 have cp:0<c:=div_pos ht hr
 obtain ⟨b,hb,h1,h2⟩:=(hf.scale c).bound t
 obtain ⟨Z⟩:=D.zone A (orbit h) (ht.le.trans hb)
 obtain ⟨W⟩:=F.zone B (orbit h) (ht.le.trans hb)
 have eq:W.mesh.net b j y (g.scale c)=0:=by
  rw [← net Z W hk hx hl hl' (hf.scale c) h1 h2]
  exact Z.mesh.zero_net ⟨Z.dur,le_rfl⟩ hl hle _
   (by rw [strict_scale _ cp,zero_div,e]) (hc b (ht.trans_le hb) Z ⟨Z.dur,le_rfl⟩)
 refine W.cross ⟨ht.le,hb⟩ ?_ V ha
 have z:=W.mesh.of_zero ⟨W.dur,le_rfl⟩ hl' eq ⟨ht,hb⟩
 rw [strict_scale _ cp,show t/c=r from div_div_cancel₀ ht.ne'] at z
 exact (inf_le_inf le_rfl (W.mesh.mono ⟨ht.le,hb⟩ le_sup_right)).trans z
lemma full (all:Exhibited D F ⊤ ⊤)
  (hk:Exhibited D F k j) (hx:Exhibited D F x y)
  (hl:k≤x) (hl':j≤y) (hf:Tested D F f g)
  (hc : ∀ {b} (Z:Zone D.toFilm A (orbit h) b),
   ∀ t∈Ioc 0 b,Z.mesh.r t (k⊔f.strict t)≤Z.mesh.r t x)
  {t:ℝ} (ht:0<t):
  Cross F.toFilm B h t y (j⊔g.strict t) (j⊔g.strict t):=by
 obtain ⟨b,hb,h1,h2⟩:=hf.bound t
 obtain ⟨Z⟩:=D.zone A (orbit h) (ht.le.trans hb)
 obtain ⟨W⟩:=F.zone B (orbit h) (ht.le.trans hb)
 refine W.cross ⟨ht.le,hb⟩ ?_
 rw [inf_idem]
 refine (W.mesh.full ⟨W.dur,le_rfl⟩ hl' g).mp ?_ t ⟨ht,hb⟩
 rw [← net Z W hk hx hl hl' hf h1 h2, ← net Z W hk all le_top le_top hf h1 h2,
  Z.mesh.full ⟨Z.dur,le_rfl⟩ hl]
 exact hc Z
section
variable (D F)
abbrev edge (x : ∀ n,(X n)ᵒᵈ):=D.cut fun n => ofDual (x n)
variable {D F}
lemma primary {t} {k a b : ∀ n,(X n)ᵒᵈ}
  (hc : ∀ᶠ n in u, ∀ v∈s.district (K n),
   (A n).red v t (ofDual (a n))⊓(A n).red v t (ofDual (b n)) ≤
    (A n).red v t (ofDual (k n))):
  Cross D.toFilm A h t (D.edge k) (D.edge a) (D.edge b):=by
 intro d Z hd
 rw [← dirDist_eq_zero]
 apply tendsto_nhds_unique (Z.tendsto_miss hd _ _ _)
 refine tendsto_const_nhds.congr' (hc.mono fun n hn => ?_)
 have e:(A n).miss (s.district (K n)) t (ofDual (k n)) (ofDual (a n)) (ofDual (b n))=0:=
  Finset.sum_eq_zero fun v hv => by rw [H2.gap,sup_eq_right.mpr (hn v hv),sub_self,mul_zero]
 simpa only [miss,pack,unit,page,id_eq,oneLens,one_mul,mul_one,div_one] using! e.symm
variable (D F)
lemma strict₂ (z t):
  (F.record (emit z)).strict t=ofDual (((D.transport F).send z).level (-t)):=by
 have he:=level_op (F.record (emit z)) (-t)
 rw [neg_neg] at he
 exact congrArg ofDual he.symm
lemma witness {x y} (hx:(D.transport F).Pair x y) {c:ℝ}
  (hc : ∀ᶠ n in u,(A n).cost (ofDual (x n)) ≤ ↑c):
  Exhibited D F (D.edge x) (ofDual y) ∧
  F.Good (fun n => (B n).cost) (ofDual y) c:=by
 have hp:=D.cut_good (fun n => ofDual (x n)) c
  (fun _ hd => hc.mono fun _ hn => hn.trans (WithTop.coe_le_coe.mpr hd.le))
 suffices Exhibited D F (D.edge x) (ofDual y) from
  ⟨this,(transfer_heights D F _ _ this.matching.agree _).mp hp⟩
 obtain ⟨z,hz,hn,e,e'⟩:=hx
 refine ⟨⟨_,_,⟨z,hz,hn.mono fun _ => And.left,rfl,rfl⟩,?_,?_⟩,_,hp⟩
 · have he:=level_op (D.record (emit z)) 0
   rw [neg_zero] at he
   exact congrArg ofDual (he.symm.trans e)
 · rw [D.strict₂ F,neg_zero,e']
lemma exhibited_top:Exhibited D F ⊤ ⊤:=by
 rw [← TopHomClass.map_top D.cut]
 exact (witness D F (Transport.Pair.bot _) (.of_forall fun n => (A n).cost_top.le)).1
variable {L : ∀ n,LocTests (X n)ᵒᵈ} {D F}
 (m:F.toFilm.Monitor B)
 (checked : ∀ n,(A n).Checked (L n))
include checked
lemma shows {x y} (hx:(D.transport F).Priced L x y):
  Exhibited D F (D.edge x) (ofDual y):=
 let ⟨_,hc⟩:=hx.cost
 (witness D F hx.pair (hc.mono fun n hn => (checked n).cost hn)).1
include h
lemma span {k a b j u' v}
  (hk:(D.transport F).Priced L k j)
  (ha:(D.transport F).Priced L a u')
  (hb:(D.transport F).Priced L b v)
  (hl : ∀ᶠ n in u,a n≤k n∧b n≤k n∧(L n).span s (k n) (a n) (b n)):
  (cutTests m.T).span s (m.pick (ofDual j)) (m.pick (ofDual u')) (m.pick (ofDual v)):=by
 intro d
 rcases le_or_gt d 0 with hd | hd
 · rw [Shift.of_nonpos _ hd,Depth.zero_down,sup_top_eq]
   exact le_top
 have sk:=shows checked hk
 have sa:=shows checked ha
 have sb:=shows checked hb
 have le:=hl.mono fun _ hn => hn.1
 refine realize m hd.le sk.paid₂ sa.paid₂ sb.paid₂
  (zero h sk sa sb (D.cut_mono le) (ha.pair.le hk.pair le)
   (D.cut_mono (hl.mono fun _ hn => hn.2.1)) ?_ d hd)
 intro t ht
 apply primary h
 filter_upwards [hl,h] with n hl hn p hp
 exact (checked n).span hn hl.2.2 p hp t ht.le
lemma curve {x y} (hx:(D.transport F).Priced L x y)
  {k j} (hk:(D.transport F).Priced L k j)
  {z} (hr:(D.transport F).Rec z)
  (hl : ∀ᶠ n in u,x n≤k n∧z n≤0 ∧
   ∀ t:ℝ,0<t → (L n).le s t (x n) ((z n).level (-t)⊓k n))
  {d} (hd:0<d)
  {b} (hb:(D.transport F).Priced L b ((((D.transport F).send z).level (-d))⊓j)):
  (cutTests m.T).le s d (m.pick (ofDual y))
   (m.pick (ofDual ((((D.transport F).send z).level (-d))⊓j))):=by
 have g:Tested D F _ _:=⟨z,hr,hl.mono fun _ hn => hn.2.1,rfl,rfl⟩
 have sk:=shows checked hk
 have sx:=shows checked hx
 have bp:=(shows checked hb).paid₂
 have le:=hl.mono fun _ hn => hn.1
 have p:=full h (D.exhibited_top F) sk sx (D.cut_mono le) (hx.pair.le hk.pair le) g ?_ hd
 · rw [D.strict₂ F,sup_comm (ofDual j)] at p
   have q:=realize m hd.le sx.paid₂ bp bp p
   rw [sup_idem] at q
   exact q
 · intro c Z t ht
   let r n:=(z n).level (-t)
   have cross:Cross D.toFilm A h t (D.edge x)
     (D.edge fun n => r n⊓k n) (D.edge fun n => r n⊓k n):=by
    apply primary h
    filter_upwards [hl,h] with n hl hn v hv
    rw [inf_idem]
    exact (checked n).le hn ht.1 (hl.2.2 t ht.1) v hv
   have hi:t∈Icc 0 c:=⟨ht.1.le,ht.2⟩
   have q:=cross Z hi
   rw [inf_idem] at q
   refine (Z.mesh.mono hi ?_).trans q
   rw [sup_comm]
   have hz:=(D.transport F).cut_le_level_bar hr.uniform (-t)
   change _≤(D.record (emit z)).op.level (-t) at hz
   rw [level_op,neg_neg] at hz
   change (D.record (emit z)).strict t≤D.edge r at hz
   exact (sup_le_sup hz le_rfl).trans (D.cut.map_sup' _ _).ge
omit h in
lemma realized (hf:Tendsto K ↑u atTop):
  Nonempty ((D.transport F).Realized L m.T):=by
 refine ⟨{
  neutral:=m.neutral
  R:=fun y => m.cast (ofDual y)
  pick:=fun y => m.pick (ofDual y)
  clone:=m.clone
  rank:=m.rank
  top:=m.empty
  picked := ?_
  cost := ?_
  span:=fun t => span (hf.eventually t.eventually_here) m checked
  le:=fun t => curve (hf.eventually t.eventually_here) m checked
 }⟩
 · intro x y hx
   obtain ⟨_,k,e,p⟩:=(shows checked hx).paid₂
   exact e ▸ (m.sells p).1
 · intro x y c hx hc
   obtain ⟨k,e,p⟩:=(witness D F hx (hc.mono fun n hn => (checked n).cost hn)).2
   exact e ▸ (m.sells p).2
end
end Frame
end BSD.H.Restrict.Microscope
end
section
open Set Filter Filter Topology
namespace BSD.H.Restrict
open P2 Primary Score SharedCat OrderDual
variable {s:Sector}
section
variable {K:Level} {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
 [CompleteSpace X]
 {B:Body X (shares K)}
 {L:LocTests Xᵒᵈ}
private lemma solid (v:FPlace K) {f:Score X} (hf:0≤f∧f≤const 1):
  H2.Solid 1 (fun t => B.red v 1 (f.strict t)) (B.spec v f):=by
 have h:=(B.solid_point hf.1 hf.2).spec (B.R v) zero_le_one
 rw [CAT.scale_one (B.point f)] at h
 exact h
private noncomputable abbrev flip (z:Score Xᵒᵈ):Score X:=z.op
private lemma emit_eq {z d:Score Xᵒᵈ} (he : ∀ t,size (z.level t)=size (d.level t)):
  (flip z).law=(flip d).law:=by
 apply law_op_eq_iff.mp
 erw [op_op z,op_op d]
 exact law_eq_iff_level.mpr he
private lemma layer (hs:s.Here K) (checked:B.Checked L)
  {d z:Score Xᵒᵈ} (h:Transport.TwinTest L s d z):
  (0≤z.op∧z.op≤const 1)∧(0≤d.op∧d.op≤const 1) ∧
  B.h (B.point d.op)=0 ∧
  ∀ v∈s.district K,B.spec v z.op=B.spec v d.op:=by
 have hz:0≤z.op∧z.op≤const 1:=by simpa using! Microscope.Frame.op_bounds h.bounds.2.2
 have hd:0≤d.op∧d.op≤const 1:=by
  simpa using! Microscope.Frame.op_bounds (show _≤d∧_ from ⟨h.bounds.1,h.bounds.2.1⟩)
 have e:=emit_eq (fun r => (h.sizes r).symm)
 refine ⟨hz,hd,?_,?_⟩
 · have q:=B.cheap_of_levels hd.1 hd.2 (C:=0) (fun t _ => by
    rw [mul_zero]
    erw [strict_op d t]
    exact checked.cost (h.cost _))
   unfold Body.Cheap at q
   rw [mul_zero,WithTop.coe_zero] at q
   exact q.antisymm (B.ar.nonneg _)
 · intro v hv
   have n:=(B.spec_near v z.op).symm.trans (B.spec_near v d.op)
   refine n.eq_of_vol ((solid (B:=B) v hz).compare (solid (B:=B) v hd) ?_) ?_
   · intro t r hr hrt ht
     apply B.clip_le_pad v zero_le_one hr hrt.le ht
     rw [one_mul]
     erw [strict_op z t,strict_op d r]
     exact checked.le hs (sub_pos.mpr hrt) (h.le hr hrt ht) v hv
   · rw [B.vol_spec _ (Bounded.l2 ⟨_,_,hz⟩),B.vol_spec _ (Bounded.l2 ⟨_,_,hd⟩)]
     erw [trace,trace,e]
end
namespace Microscope.Frame
variable {u:Ultrafilter ℕ} {π:Plate u}
 {X:ℕ → Type} [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
 [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
 {K:ℕ → Level}
 {A : ∀ n,Body (X n) (shares (K n))}
 (D:Base u (fun n => (A n).cost))
private lemma bar_call {f : ∀ n,Score (X n)} (hf:Uniform u f) (t):
  Tendsto (fun n => (f n).call t) ↑u (𝓝 ((D.record f).call t)):=by
 have h:=(D.cut_tracks hf).sup (.const t)
 obtain ⟨_,b,hb⟩:=hf
 exact (h.tendsto_trace D.cut_size (a:=t) (b:=max b t)
  (hb.mono fun _ hn => ⟨le_sup_right,sup_le (hn.2.trans (const_mono (le_max_left ..)))
   (const_mono (le_max_right ..))⟩)).sub (D.rank.const_mul t)
variable {Y:ℕ → Type} [∀ n,CompleteLattice (Y n)] [∀ n,MetricSpace (Y n)]
 [∀ n,LengthLattice (Y n)] [∀ n,CompleteSpace (Y n)]
 {M:Microscope Y π}
 {B : ∀ n,Body (Y n) (shares (K n))}
 {T : ∀ n,Twin (A n) (B n)}
 (F:M.Frame (fun n => (T n).G) (fun n => (B n).cost))
 {L : ∀ n,LocTests (X n)ᵒᵈ}
lemma receives (hf:Tendsto K ↑u atTop) (checked : ∀ n,(A n).Checked (L n)):
  (D.transport F).Receives L:=by
 intro s d z hz h
 have ud:Uniform u d:=⟨_,_,h.mono fun _ hn => ⟨hn.bounds.1,hn.bounds.2.1⟩⟩
 refine ⟨ud,?_,fun hx => (D.transport F).send_mono hx ud (h.mono fun _ hn => hn.split)⟩
 change (F.record (emit d)).op.law=(D.record (emit d)).op.law
 apply law_op_eq_iff.mpr
 have p:=emit_uniform ud
 have ag:=D.agrees F hz
 have e:(D.record (emit z)).law=(D.record (emit d)).law:=by
  refine (law_eq_iff_call (D.bounded ag.uniform).l1 (D.bounded p).l1).mpr fun t =>
   tendsto_nhds_unique_of_eventuallyEq (D.bar_call ag.uniform t) (D.bar_call p t) ?_
  exact h.mono fun _ hn =>
   call_congr (emit_eq (fun r => (hn.sizes r).symm)) _
 rw [← e,ag.law]
 symm
 have hs:=hf.eventually s.eventually_here
 refine recognition (S:=orbit hs) ?_ zero_le_one (hs.mono fun _ hn => hn.weight) ag ?_
 · suffices 0<s.pole.width from this
   cases s
   · rw [Sector.pole,Pole.width_atBase]; exact zero_lt_one
   · rw [Sector.pole,Cell.width_pole]; exact Cell.mass_pos _
 · exact (hs.and h).mono fun n hn => layer hn.1 (checked n) hn.2
end Microscope.Frame
end BSD.H.Restrict
end
end CurveBSD
end
noncomputable section
section
open CategoryTheory
open CategoryTheory Filter
namespace CurveBSD.BSD.H.Model
open CAT CategoryTheory CategoryTheory H2 P2 Count Filter Filter SharedCat Slot
variable {σ:Scale} {F:Level} {G:Rig}
 {A:Anchored (places F) G σ} {Q:Bouquet A} {v:FPlace F}
variable {I J:Rig} {B:PRE (places F) I σ}
variable {S:Set (FPlace F)} {t:Tariff}
def Sketch.thin (s:Sketch B v):Sketch B.thin v where
 mark y:=s.mark y
 centered y:=s.centered y
 full e _ ht:=(s.full e ht).trans (B.thin_c_loc v ht _).symm
 dist_mark y z:=s.dist_mark y z
 emits y z d:=s.emits y z d
namespace Palette
def thin (P:Palette B S):Palette B.thin S:=
 ⟨fun v hv => (P.sketch v hv).thin⟩
lemma Broad.thin {P:Palette B S} (hp:P.Broad t):
  P.thin.Broad t:=by
 intro r w
 obtain ⟨M,hM,x,hx⟩:=hp r w
 obtain ⟨y,rfl⟩:=B.exists_inflate hx.finite.ne
 refine ⟨M,hM,y,hx.centered,hx.norm,hx.height,?_⟩
 intro v hv h hh
 rw [B.thin_R_scale,Sketch.Writes,B.thin_c_loc v le_rfl]
 exact hx.writes v hv h hh
end Palette
variable (e:Recenter B A)
lemma emit_pi {j:Option (FPlace F)} {L M:H2.Label (some σ)}
  {x:B.st j L} {y:B.st j M} {d}
  (h:B.emits x d y):A.emits (e.pi j x) d (e.pi j y):=by
 unfold Assignment.emits
 rw [← e.pi_ten, ← e.pi_act,h]
namespace Sketch
def ride (s:Sketch B v):Sketch A.toBurner v where
 mark y:=e.pi _ (s.mark y)
 centered y:=e.centered _ (s.centered y)
 full h _ ht:=by rw [s.full h ht,e.pi_anchor _ _ ht]
 dist_mark y z:=by
  have h:=e.dist_limit _ (s.mark y) (s.mark z)
  rw [tendsto_nhds_unique h (tendsto_const_nhds.congr'
   ((eventually_ge_atTop 0).mono fun _ ht => (s.hot_dist y z ht).symm)),s.dist_mark]
 emits y z d h:=emit_pi e (s.emits y z d h)
lemma Writes.ride {s:Sketch B v} {r M h z}
  (hw:s.Writes r M h z):(s.ride e).Writes r M h (e.pi _ z):=by
 refine ⟨?_,emit_pi e hw.2⟩
 rw [← e.pi_anchor _ _ le_rfl]
 exact emit_pi e hw.1
end Sketch
namespace Palette
def ride (P:Palette B S):Palette A.toBurner S:=
 ⟨fun v hv => (P.sketch v hv).ride e⟩
variable {A':Anchored (places F) J σ} {Q':Bouquet A'} {f:H2.Step A A'}
variable (R':Realm Q' (CC σ)) (hk:Chosen f Q')
include R' hk
lemma Runner.pi_norm {P:Palette B S} {r M x} (hx:P.Runner t r M x)
  (hv:v∈S) (ha:r.B.Active v.p M.width) (h:ℝ) (hh:0<h):
  dist 0 (e.pi (some v) (B.R v (scale h x)))=dist 0 (B.R v (scale h x)):=by
 apply le_antisymm
 · rw [← e.pi_zero (some v) (tag (r.reel M))]
   exact e.dist_le ..
 apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
 refine le_trans ?_ (hk.force R' ha hh.le ((hx.writes _ hv h hh).ride e)
  (e.centered _ ((B.centered_R ..).2 (hx.centered.scale _))))
 rw [B.norm_R,dist_zero_scale hh.le,mul_pow]
 exact mul_le_mul_of_nonneg_left hx.norm (sq_nonneg _)
lemma Runner.ride {P:Palette B S} {r M x} (hx:P.Runner t r M x)
  (ha : ∀ v∈S,r.B.Active v.p M.width):
  (P.ride e).Runner t r M (e.pi _ x) where
 centered:=e.centered _ hx.centered
 norm:=by rw [e.norm]; exact hx.norm
 height:=(e.height _).trans hx.height
 writes v hv h hh:=by
  rw [← e.pi_scale,← e.pi_special]
  · exact (hx.writes _ hv h hh).ride e
  intro s hs
  rw [scale_scale hs.le hh.le]
  exact hx.pi_norm e R' hk hv (ha _ hv) _ (mul_pos hs hh)
lemma Broad.ride {L:Roll F} {P:Palette B L.all} (hp:P.Broad t):
  (P.ride e).Broad t:=by
 intro r w
 obtain ⟨M,hM,x,hx⟩:=hp r (max w (r.B.h*logPeriod L.q))
 obtain ⟨hw,hq⟩:=max_le_iff.mp hM
 exact ⟨M,hw,_,hx.ride e R' hk (L.active _ _ hq)⟩
end Palette
structure Encore (t:Tariff) (σ:Scale) (F:Level) (S:Set (FPlace F)) where
 G:Rig
 A:Anchored (places F) G σ
 Q:Bouquet A
 dyadic (D):HasDyadic (Q.set none D)
 P:Palette A.toBurner S
 finished:P.Finished t Q
variable {o:Ornament (places F)}
lemma FD.finish {L:Roll F} (hfd:FD t σ F L.all o):
  ∃ E:Encore t σ F L.core,o.On E.A.toHSystem:=by
 obtain ⟨_,B,ho,P,hp⟩:=hfd
 obtain ⟨_,A,⟨e⟩⟩:=recenter B.thin B.thin_dense
 obtain ⟨_,A',ho',Q',hd,f,hk⟩:=saturate o A (e.ornament o ho.dense)
 change Chosen f Q' at hk
 obtain ⟨R'⟩:=exists_realm Q' (CC σ)
 exact ⟨⟨_,A',Q',hd,_,((hp.thin.ride e R' hk).ocean hk).finish R'⟩,ho'⟩
lemma Palette.Complete.finishUp {P:Palette A.toBurner S}
  (hp:P.Complete t) (ho:o.On A.toHSystem):
  ∃ E:Encore t σ F S,o.On E.A.toHSystem:=by
 obtain ⟨_,A',ho',Q',hd,f,hk⟩:=saturate o A ho
 change Chosen f Q' at hk
 exact ⟨⟨_,A',Q',hd,_,hp.finish hk⟩,ho'⟩
end CurveBSD.BSD.H.Model
end
section
open Filter
namespace CurveBSD
namespace BSD.H.Restrict.Move
open Real SharedCat P2 Primary
variable {ι:Type} [Fintype ι] {r:Round ι}
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
variable {V:Type} {wt:V → ℝ} {A:Body X wt} {B:Body Y wt}
namespace Mint
def Fin (B:Body Y wt) (x:Y):=B.cost x≠⊤
def cost (B:Body Y wt) (d:ℝ) (x:Y):=(B.cost x).untopD 0/d
variable {x y:Y} {d:ℝ}
lemma eqn (hd:0<d) (hx:Fin B x):B.cost x=((cost B d x*d:ℝ):WithTop ℝ):=by
 rw [cost,div_mul_cancel₀ _ hd.ne']
 generalize h:B.cost x=u
 cases u
 · exact (hx h).elim
 · rfl
lemma bounds (hd:0<d) {b:ℝ} (h:B.cost x≤((b*d:ℝ):WithTop ℝ)):
  Fin B x∧cost B d x≤b:=by
 have hx:Fin B x:=(h.trans_lt (WithTop.coe_lt_top _)).ne
 rw [eqn hd hx,WithTop.coe_le_coe] at h
 exact ⟨hx,le_of_mul_le_mul_right h hd⟩
lemma bot:Fin B ⊥:=by simp [Fin]
lemma zero:cost B d ⊥=0:=by simp [cost]
lemma nonneg (hd:0<d) (hx:Fin B x):0≤cost B d x:=by
 have h:=B.cost_nonneg x
 rw [eqn hd hx,← WithTop.coe_zero,WithTop.coe_le_coe] at h
 exact nonneg_of_mul_nonneg_left h hd
lemma closed (hx:Fin B x) (hy:Fin B y):Fin B (x⊓y)∧Fin B (x⊔y):=
 WithTop.add_ne_top.mp ((B.cost_submod x y).trans_lt
  (lt_top_iff_ne_top.mpr (WithTop.add_ne_top.mpr ⟨hx,hy⟩))).ne
lemma cutback (hd:0<d) (hx:Fin B x) (hy:Fin B y) {b:ℝ}
  (h:B.cost (x⊓y)+B.cost (x⊔y) + ↑(b*d)≤B.cost x+B.cost y):
  cost B d (x⊔y)+cost B d (x⊓y)≤cost B d x+cost B d y-b:=by
 obtain ⟨hi,hs⟩:=closed hx hy
 rw [eqn hd hx,eqn hd hy,eqn hd hi,eqn hd hs,← WithTop.coe_add,← WithTop.coe_add,
  ← WithTop.coe_add,WithTop.coe_le_coe] at h
 apply le_of_mul_le_mul_right _ hd
 linear_combination h
lemma submod (hd:0<d) (hx:Fin B x) (hy:Fin B y):
  cost B d (x⊔y)+cost B d (x⊓y)≤cost B d x+cost B d y:=by
 rw [← sub_zero (cost B d x+_)]
 apply cutback hd hx hy
 simpa using B.cost_submod x y
variable {l h:ℝ}
lemma gap (g:Score Y) (y:Y) (l:ℝ) (hh:0<h):
  (∫ t in l..l+h,size (g.level t⊓y)) =
   h*(size y - ∫ t in (0:ℝ)..1,dirDist y (g.level (l+h*t))):=by
 have e:=intervalIntegral.integral_comp_add_mul (a:=0) (b:=1)
  (fun t => size (g.level t⊓y)) hh.ne' l
 rw [smul_eq_mul,mul_zero,add_zero,mul_one,eq_inv_mul_iff_mul_eq₀ hh.ne'] at e
 rw [← e]
 have sp (t:ℝ):size (g.level t⊓y)=size y-dirDist y (g.level t):=by
  rw [inf_comm,eq_sub_iff_add_eq,size_inf_add_dirDist]
 simp_rw [sp]
 rw [intervalIntegral.integral_sub intervalIntegrable_const
  (gap_integrable y g (fun _ _ e => add_le_add le_rfl (mul_le_mul_of_nonneg_left e hh.le)))]
 simp
variable [CompleteSpace Y] (T:Twin A B)
  (hr:r.Ready) (hm:size (⊤:X)=r.W) {s:Stage r}
include hr
lemma zoom_large (s : Stage r) : √r.W ≤ s.Δ := by
 rw [Stage.Δ]
 apply le_mul_of_one_le_right (sqrt_nonneg _)
 exact (one_le_pow₀ hr.one_le_N).trans (hr.Λ_ten s)
include hm
lemma one {f g:Score X} {α b:ℝ} {v:V}
  (ha:0<α) (hs:A.Similar f g v α r.tiny) (hh:0<h)
  (hb:dirDist ((s.zoom T.G f).level l) x +
   (∫ t in (0:ℝ)..1,dirDist y ((s.zoom T.G g).level (l+h*t)))≤b):
  ∃ d:ℝ,0≤d ∧
   α*(s.Δ*(h*(dirDist y x-b)-r.tiny))≤B.bonus v d x y:=by
 have t:=T.bonus_similar (hr.Δ_pos s) ha (le_add_of_nonneg_right (a:=l) hh.le) hs x y
 rw [add_sub_cancel_left,gap _ _ _ hh,inf_comm x,hm] at t
 refine ⟨_,mul_nonneg (mul_nonneg ha.le (hr.Δ_pos s).le) hh.le,le_trans ?_ t⟩
 have e:=mul_le_mul_of_nonneg_left (zoom_large hr s) (mul_nonneg ha.le r.tiny_pos.le)
 rw [← size_inf_add_dirDist y x]
 unfold Stage.zoom at hb
 have dh:=hr.Δ_pos s
 linear_combination e+α*s.Δ*h*hb
lemma rebate {jump:V → ℝ} {M:ℝ} (p:0<M) (hx:Fin B x) (hy:Fin B y)
  {q R} (offer:Offer r (A.effects jump) (M*q) R) (hq:0≤q)
  (l:ℝ) {h} (hh:0<h) (b)
  (hb : ∀ f g,R f g →
   dirDist ((s.zoom T.G f).level l) x +
   (∫ t in (0:ℝ)..1,dirDist y ((s.zoom T.G g).level (l+h*t)))≤b):
  cost B (M*s.Δ) (x⊔y)+cost B (M*s.Δ) (x⊓y) ≤
   cost B (M*s.Δ) x+cost B (M*s.Δ) y-q*(h*(dirDist y x-b)-r.tiny):=by
 set z:=h*(dirDist y x-b)-r.tiny
 have pd:=mul_pos p (hr.Δ_pos s)
 rcases le_total z 0 with hz | hz
 · rw [le_sub_iff_add_le]
   exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hq hz)).trans (submod pd hx hy)
 obtain ⟨S,α,hα,use⟩:=offer
 simp only [Body.effects_weight] at hα
 simp only [Body.effects_similar] at use
 apply cutback pd hx hy
 refine le_trans ?_ (B.excess_of S (fun v => α v*(s.Δ*z)) x y ?_)
 · refine add_le_add le_rfl (WithTop.coe_le_coe.mpr ?_)
   simp_rw [← mul_assoc (wt _) _ (s.Δ*z)]
   rw [← Finset.sum_mul]
   apply le_trans _ (mul_le_mul_of_nonneg_right hα (mul_nonneg (hr.Δ_pos s).le hz))
   exact le_of_eq (by ring)
 · intro v hv
   obtain ⟨ha,f,g,hfg,hs⟩:=use v hv
   exact one T hr hm ha (hs.elim id Body.Similar.symm) hh (hb f g hfg)
variable [CompleteSpace X]
omit [CompleteSpace Y] in
lemma cheap {M:ℝ} (p:0<M) {f:Score X} (hf:f.Bounded)
  (hc:A.Cheap f (M*r.tiny)) (l:ℝ):
  Fin B ((s.zoom T.G f).level l) ∧
   cost B (M*s.Δ) ((s.zoom T.G f).level l)≤r.tiny:=by
 rw [Stage.zoom,Score.level_scale _ (inv_pos.mpr (hr.Δ_pos s))]
 apply bounds (mul_pos p (hr.Δ_pos s))
 have nn:=mul_nonneg p.le r.tiny_pos.le
 refine (T.cost_high_crude hf hc nn _).trans (WithTop.coe_le_coe.mpr ?_)
 rw [hm]
 apply (mul_le_mul_of_nonneg_right (zoom_large hr s) nn).trans
 exact le_of_eq (by ring)
omit hm in
lemma fee_product:(1+1/r.N)*(1+r.fee)≤1+2*r.fee:=by
 have q:2/(r.N:ℝ)≤r.fee:=
  (div_le_div_of_nonneg_right (by linarith only [hr.one_le_L]) hr.N_pos.le).trans hr.fee_n
 have h:1+r.fee≤2:=by linarith only [hr.less_fee]
 have:=hr.N_pos
 have t:=div_le_div_of_nonneg_right h this.le
 linear_combination q+t
omit hm in
lemma high {M:ℝ} (p:0<M) (ht:s.Tails T.G)
  {F:Score X} (hF:s.Standard F) (hc:A.Cheap F (M*(1+r.fee))) {j} (hj : |j| ≤ log r.L):
  Fin B (s.hi T.G F j) ∧
  cost B (M*s.Δ) (s.hi T.G F j)≤(1+2*r.fee)*size (s.hi T.G F j)+2*s.τ:=by
 apply bounds (mul_pos p (hr.Δ_pos s))
 set y:=s.hi T.G F j
 have e:y=(T.G F).level (s.threshold j/s.Δ⁻¹):=
  Score.level_scale _ (inv_pos.mpr (hr.Δ_pos s)) _
 have hp:0<F.inner F:=by rw [hF.inner]; exact mul_pos hr.W_pos (pow_pos (hr.σ_pos _) _)
 have c:=T.cost_high hF.bounded hc hp (s.threshold j/s.Δ⁻¹)
 rw [← e] at c
 refine c.trans (WithTop.coe_le_coe.mpr ?_)
 calc
  _=((T.G F).deg y/(√r.W*s.σ*s.T)*(1+r.fee))*(M*s.Δ):=by
   obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
   rw [hF.inner,hF.trace,Stage.T,Stage.Δ]
   field_simp
  _≤_:=by
   apply mul_le_mul_of_nonneg_right _ (mul_nonneg p.le (hr.Δ_pos s).le)
   apply (mul_le_mul_of_nonneg_right (ht.degree hF hj)
    (add_nonneg zero_le_one hr.fee_pos.le)).trans
   rw [add_mul,mul_right_comm _ (size _),mul_comm (s.τ)]
   exact add_le_add (mul_le_mul_of_nonneg_right (fee_product hr) (size_nonneg _))
    (mul_le_mul_of_nonneg_right (by linarith only [hr.less_fee]) (hr.τ_nn _))
variable {jump:V → ℝ}
def ledger (ht:s.Tails T.G) {M:ℝ} (p:0<M):
  Ledger s (A.effects jump) T.G M where
 finite:=Fin B
 cost:=cost B (M*s.Δ)
 bot:=bot
 sup hx hy:=(closed hx hy).2
 inf hx hy:=(closed hx hy).1
 nonneg:=nonneg (mul_pos p (hr.Δ_pos s))
 zero:=zero
 submod:=submod (mul_pos p (hr.Δ_pos s))
 rebate hx hy _ _ offer:=rebate T hr hm p hx hy offer
 cheap lo hi:=cheap T hr hm p ⟨_,_,lo,hi⟩
 high:=high T hr p ht
lemma trusted (ht:s.Tails T.G):
  Trusted s (A.effects jump) T.G:=by
 refine ⟨ht,?_,fun _ p => ⟨ledger T hr hm ht p⟩⟩
 intro f g hf hg
 rw [Stage.zoom,T.G_add hf.l2 hg.l2,Score.scale_add]
 rfl
end Mint
end BSD.H.Restrict.Move
namespace BSD.H.Restrict.Move
open Real SharedCat P2 Primary Filter Filter
section
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable {V:Type} {wt:V → ℝ} {A:Body X wt} {B:Body Y wt}
variable {ι:Type} [Fintype ι] [LinearOrder ι] {r:Round ι}
variable {I:P2.Primary.Ink ι} {g:P2.Primary.Layout I X} {w:Showcase I}
variable {jump:V → ℝ} {η:ℝ}
namespace Court
variable (hp:Court r g w (A.effects jump) η) (T:Twin A B)
omit [CompleteSpace Y] in
lemma permit {s:Stage r} {f:Score X} (hf:f∈(hp.bank s Finset.univ).set):
  r.Permit T.G (fun s => hp.cut s T.G) s (f.scale s.σ⁻¹):=by
 have hf':=((hp.bank_good s _).std hf).bounded
 refine ⟨hf'.scale _,fun j => ?_⟩
 change _≤hp.cut s T.G j
 rw [cut,Bank.join]
 apply le_iSup₂_of_le f hf
 rw [T.G_scale hf'.l2,Score.level_scale _ (inv_pos.mpr (sqrt_pos_of_pos hp.W_pos)),
  Score.level_scale _ (inv_pos.mpr (hp.σ_pos s)),
  Stage.hi,Stage.zoom,Score.level_scale _ (inv_pos.mpr (hp.Δ_pos s))]
 apply le_of_eq; congr 1
 have:=hp.Λ_pos s
 rw [Stage.threshold,Stage.Δ]
 simp only [div_inv_eq_mul]; field_simp
lemma search (hs:r.slack≤1/2):r.Search T.G (fun s => hp.cut s T.G):=by
 apply Round.search_of_cert hp.toOk hs hp.mass T.size_target T.broad
 apply Round.certificate hp.toOk (hs.trans (by norm_num)) hp.layout hp.tint.symm
  hp.good.qty_lo hp.good.inj_low hp.good.high_low
 intro s e b c a h hx hl hh hk
 exact hp.permit T (hp.start s e b c ⟨hh,hl,h.tint.symm ▸ hp.tint,hk⟩ h hx)
include hp
lemma tails (s:Stage r):s.Tails T.G:=by
 exact hp.toOk.tails s hp.mass T.broad
lemma endgame (s:Stage r):hp.Endgame s T.G:=by
 intro b z hz
 refine hp.toOk.bin_mass s hp.mass T.broad hp.layout b (w.zone-s.ℓ/2) (hp.finish s b)
  (fun _ => hp.seed_shape ..) (fun _ _ => rfl) (fun _ _ => rfl)
  ?_ hz
 intro c
 change w.zone+(r.center b c-1/2)*s.ℓ=_
 ring
lemma row (hs:r.slack≤1/2):
  Focus r g w T.G B.cost (fun s => hp.cut s T.G) (fun s => hp.path s T.G):=by
 apply hp.focus (fun s => Mint.trusted T hp.toReady hp.mass (hp.tails T s)) (hp.endgame T)
  (hp.search T hs) (fun _ f => (T.G_l2 f).scale _)
  (fun s => Mint.ledger T hp.toReady hp.mass (hp.tails T s) zero_lt_one)
 intro s x hx
 change B.cost x ≤ ↑(Mint.cost B (1*s.Δ) x*s.Δ)
 rw [one_mul]
 exact (Mint.eqn (hp.Δ_pos s) hx).le
end Court
end
variable {X:ℕ → Type} [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
 [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
variable {Y:ℕ → Type} [∀ n,CompleteLattice (Y n)] [∀ n,MetricSpace (Y n)]
 [∀ n,LengthLattice (Y n)] [∀ n,CompleteSpace (Y n)]
variable {V:ℕ → Type} {wt : ∀ n,V n → ℝ}
 {A : ∀ n,Body (X n) (wt n)} {B : ∀ n,Body (Y n) (wt n)}
variable {ι:Type} [Fintype ι] [LinearOrder ι] {I:ℕ → P2.Primary.Ink ι}
 {g : ∀ n,P2.Primary.Layout (I n) (X n)} {s : ∀ n,Showcase (I n)}
 {jump : ∀ n,V n → ℝ}
lemma assemble (T : ∀ n,Twin (A n) (B n))
  {W δ:ℝ} (hδ:0<δ) (hm : ∀ n,size (⊤:X n)=W)
  (h : ∀ᶠ n in atTop,(g n).Good W ∧
   (s n).Good (g n) ((A n).effects (jump n)) W n δ)
  {u:Ultrafilter ℕ} (hu : ↑u≤(atTop:Filter ℕ)):
  Nonempty (Scope W (fun n => Round.sample ι n W ((I n).frac (s n).star))
   s g (fun n => (T n).G) (fun n => (B n).cost) u):=by
 let r n:=Round.sample ι n W ((I n).frac (s n).star)
 have hr:Pace r W:=⟨fun _ => rfl,fun _ => rfl,Round.sample_k ..⟩
 refine Scope.make hr hu ?_ (fun n => (B n).cost_nonneg)
 obtain ⟨_,h0⟩:=h.exists
 filter_upwards [h,Round.sample_ok ι h0.1.pos,hr.ready,hr.rel hδ,
  (Round.tendsto_slack hr.k).eventually (ge_mem_nhds (by norm_num:(0:ℝ)<1/2))]
  with n hn ok ready rel slack
 have hp:Court (r n) (g n) (s n) ((A n).effects (jump n)) δ:=
  ⟨ready (ok _ hn.2.star ((I n).frac_le_one _)),hn.1,hm n,rfl,hn.2,rel⟩
 exact ⟨_,_,hp.row (T n) slack⟩
end BSD.H.Restrict.Move
end CurveBSD
end
end
