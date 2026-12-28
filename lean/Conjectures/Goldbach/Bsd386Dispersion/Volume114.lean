import Conjectures.Goldbach.Bsd386Dispersion.Volume090
import Conjectures.Goldbach.Bsd386Dispersion.Volume113
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P1.Bands.Prefix
open H Ink Twist NumberField
section Mat
variable (p:Nat.Primes) {K:Type} [Field K] [NumberField K] {I:Type}
 (b:Module.Basis I ℤ (𝓞 K))
omit [NumberField K] in
def row (i:I) (k:ℕ):DRow p (𝓞 K):=
 DRow.linear k (coeff b i)
omit [NumberField K] in
lemma read (i:I) (k:ℕ) (x:𝓞 K):
  (row p b i k).read x=b.repr x i:=coeff_inc b i x
variable (T:ℝ) (n:I → ℕ)
def etch:Etch p (𝓞 K) where
 ι:=I
 finite:=Module.Finite.finite_basis b
 row i:=row p b i (n i)
 threshold _ _:=T
def mat:Submodule (Ink p) (Twist (Ink p) K):=
 ⨅ i,Submodule.comap (coeff b i) (panel p (n i) T)
lemma kernel (q:Plane):(etch p b T n).kernel q=mat p b T n:=by
 simp only [etch,Tests.kernel,row,DRow.ker_linear]
 rfl
omit [NumberField K] in
lemma mem_mat {x:Twist (Ink p) K}:
  x∈mat p b T n ↔ ∀ i,coeff b i x∈panel p (n i) T:=by
 simp [mat]
omit [NumberField K] in
lemma mat_zero:mat p b T 0=⊤:=by simp [mat]
lemma mat_const (k:ℕ):mat p b T (fun _ => k)=twPanel p K k T:=by
 ext
 simp only [mem_mat,Ink.mem_panel,mem_twPanel b]
variable {p b T n} {z:ℝ} {J:Submodule (Ink p) (Twist (Ink p) K)}
omit [NumberField K]
def Covers (J:Submodule (Ink p) (Twist (Ink p) K)) (z:ℝ):Prop:=
 ∀ x∈panel p 1 z, ∃ y:Ink p,(p:Ink p)∣x-y ∧ ∀ w,y•w∈J
private lemma cancel (k:ℕ) {x:Ink p} (h:(p:Ink p)^k*x∈panel p (k+1) z):
  x∈panel p 1 z:=by
 induction k with
 | zero => simpa using h
 | succ k ih => rw [pow_succ',mul_assoc,p_mul_mem_panel_iff] at h; exact ih h
private lemma split (hz:z≤T) {k:ℕ} {x:Ink p}
  (h:x∈panel p k T) (h':x∈panel p (k+1) z)
  (hc:Covers J z):
  ∃ y:Ink p,x-y∈panel p (k+1) T ∧ ∀ w,y•w∈J:=by
 rw [panel_pair,mem_pair] at h
 obtain ⟨a,ha⟩:=h
 have ea:x-(p:Ink p)^k*a∈panel p (k+1) T:=by
  obtain ⟨_,ha⟩:=ha
  rw [ha]
  exact Ideal.mul_mem_right _ _ shade_mem_panel
 have an:=sub_mem h' (panel_mono le_rfl hz ea)
 rw [sub_sub_cancel] at an
 obtain ⟨y,⟨b,hb⟩,hy⟩:=hc a (cancel k an)
 refine ⟨(p:Ink p)^k*y, ?_,fun w => by rw [mul_smul]; exact J.smul_mem _ (hy w)⟩
 rw [panel_pair,mem_pair]
 refine ⟨b, ?_⟩
 convert ha using 1
 rw [pow_succ,mul_assoc, ← hb,mul_sub]
 abel
def Step (n:I → ℕ) (j:I) (n':I → ℕ):Prop:=
 n' j=n j+1 ∧ ∀ i,i≠j → n' i=n i
variable {j:I} {n':I → ℕ}
lemma split_vec (s:Step n j n') (hz:z≤T) (hc:Covers J z):
  mat p b T n⊓Submodule.comap (coeff b j) (panel p (n j+1) z) ≤
   mat p b T n'⊔J:=by
 rintro x ⟨hx,hx'⟩
 have hx:=(mem_mat p b T n).mp hx
 obtain ⟨y,hy,h⟩:=split hz (hx j) hx' hc
 refine Submodule.mem_sup.mpr ⟨_, ?_,_,h (inc _ (b j)),sub_add_cancel x _⟩
 rw [mem_mat]
 intro i
 rw [map_sub,map_smul,coeff_inc]
 classical
 by_cases e:i=j
 · subst i; simpa [s.1] using hy
 simpa [Finsupp.single_apply,Ne.symm e,s.2 i e] using hx i
lemma coordinate (hz:z≤T):
  len (mat p b T n) (Submodule.comap (coeff b j) (panel p (n j+1) z))≤z⁺ := by
 rw [← len_map]
 have thin:=thin_panel p (n j+1) z
 have eq:len (panel p (n j) z) (panel p (n j+1) z)=z⁺ := by
  have h:=len_top_add thin (panel_mono (Nat.le_succ _) le_rfl)
  rw [len_panel,len_panel,Nat.cast_add,Nat.cast_one] at h
  linarith
 rw [← eq]
 refine len_mono thin ?_ le_rfl
 rintro _ ⟨x,hx,rfl⟩
 exact panel_mono le_rfl hz ((mem_mat p b T n).mp hx j)
lemma deduct (s:Step n j n') (hz:z≤T) (h:Thin J) (hc:Covers J z):
  len (mat p b T n⊓J) ((row p b j (n j+1)).ker z) ≤
   z⁺ + len (mat p b T n') J-len (mat p b T n) J:=by
 have thin:=(thin_panel p (n j+1) z).comap (coeff b j)
 rw [row,DRow.ker_linear,le_sub_iff_add_le',len_inf_add _ h thin,inf_comm,
  ← len_inf_add _ thin h]
 refine add_le_add (coordinate hz) ((len_mono h (split_vec s hz hc) le_rfl).trans_eq ?_)
 exact len_sup_right _ _
end Mat
open MeasureTheory Filter
variable (p:Nat.Primes)
def digit (k:ℕ) (x:ℤ):ℤ:=(x/p.val^k) % p.val
lemma digit_mem (k:ℕ) (x:ℤ):digit p k x∈Set.Ico 0 (p:ℤ):=by
 have hp:0<(p:ℤ):=by exact_mod_cast p.2.pos
 exact ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩
lemma emod_next (k:ℕ) (x:ℤ):
  x % p.val^(k+1)=x % p.val^k+p.val^k*digit p k x:=by
 have h:=Int.emod_add_mul_ediv (x/p.val^k) p
 rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_succ] at h
 unfold digit
 have h₂:=Int.emod_add_mul_ediv x (p.val^(k+1))
 rw [pow_succ] at h h₂ ⊢
 linear_combination h₂-Int.emod_add_mul_ediv x (p.val^k)-(p.val:ℤ)^k*h
lemma congr_digit (k:ℕ) {x y:ℤ}
  (h:(x:ZMod (p.val^(k+1)))=y):digit p k x=digit p k y:=by
 rw [ZMod.intCast_eq_intCast_iff',Nat.cast_pow] at h
 have h':=congrArg (· % (p.val:ℤ)^k) h
 simp only [Int.emod_emod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ k))] at h'
 rw [emod_next,emod_next,h',add_right_inj] at h
 exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)) h
lemma decode (k:ℕ) (x:ℤ):
  x % p.val^k = ∑ d∈Finset.range k,p.val^d*digit p d x:=by
 induction k <;> simp_all [Finset.sum_range_succ,emod_next]
variable {K:Type} [Field K] [NumberField K] [Places K]
 {I A:Type} (b:Module.Basis I ℤ (𝓞 K))
omit [NumberField K] [Places K] in
def letter (x:A → 𝓞 K) (j:I) (k:ℕ):A → ℤ:=
 fun a => digit p k (b.repr (x a) j)
variable {e:Axis} {X:Stock K A} {x:A → 𝓞 K}
lemma entropy_letter (e:Axis) (X:Stock K A) (x:A → 𝓞 K) (j:I) (k:ℕ):
  (X.map (letter p b x j k)).entropy e.val≤Real.log p:=by
 let r:=Finset.Ico 0 (p:ℤ)
 apply ((X.map _).entropy_le_of_values r.finite_toSet _ e.val).trans
 · simp [r,Int.card_Ico,e.prop]
 rw [Stock.values_map]
 rintro _ ⟨_,_,rfl⟩
 exact Finset.mem_Ico.mpr (digit_mem ..)
def Opened (e:Axis) (X:Stock K A) (x:A → 𝓞 K) (n:I → ℕ):Prop:=
 ∀ j k,k<n j → (X.map (letter p b x j k)).Also e.val
variable {p b} {j:I} {n n':I → ℕ}
lemma Opened.persist (h:Opened p b e X x n) (W):
  Opened p b e (X.adjoin W) x n:=by
 intro j k hk
 obtain ⟨r,a⟩:=h j k hk
 refine ⟨r,fun s => (a s).mono ?_⟩
 change X.state.eval s≤(X.adjoin _).state.eval s
 rw [Stock.eval_adjoin]
 exact Multiset.le_add_right ..
lemma Opened.next (h:Opened p b e X x n) (s:Step n j n'):
  Opened p b e (X.adjoin {Obs.record e.val.place (letter p b x j (n j))}) x n':=by
 intro i k hk
 by_cases eq:i=j
 · subst i
   rw [s.1,Nat.lt_succ_iff] at hk
   rcases hk.eq_or_lt with rfl|hk
   · exact X.also_record ..
   exact h.persist _ _ _ hk
 rw [s.2 i eq] at hk
 exact h.persist _ _ _ hk
lemma Opened.free {k:ℕ} (h:Opened p b e X x (fun _ => k)):
  (X.map (Front.residue b (p.val^k)∘x)).entropy e.val=0:=by
 let:=Module.Finite.finite_basis b
 let:=Fintype.ofFinite I
 apply X.free_tuple
 intro i
 have h:=X.free_tuple (fun a (j:Fin k) => letter p b x i j a) e.val
  (fun j => Stock.entropy_zero_of_also _ (h i j j.2))
 refine le_antisymm ((X.entropy_mono ?_ _).trans_eq h) (Stock.entropy_nonneg ..)
 intro a _ a' _ eq
 simp only [Function.comp_apply,Front.residue,ZMod.intCast_eq_intCast_iff',
  Nat.cast_pow,decode]
 exact Finset.sum_congr rfl fun j hj => congrArg (_ * ·) (congrFun eq ⟨j,Finset.mem_range.mp hj⟩)
variable {v:FPlace K} {P:Page}
lemma Opened.pass (h:Opened v.p b e X x n) {q:Plane}
  (hq:0<horizontal e q) (T:ℝ):
  (etch v.p b T n).Pass P q ((X.mic v).comp x):=by
 obtain ⟨B,m⟩ : ∃ B:Band,q∈B.cell e:=
  ⟨⟨horizontal e q/2,horizontal e q+1,by linarith,by linarith⟩,
   Band.mem_cell.mpr ⟨by dsimp; linarith,by dsimp; linarith⟩⟩
 intro i
 apply BandAlg.GDepth.of m
 change I at i
 dsimp only [etch]
 rw [Listener.comp_font,funext (read v.p b i (n i))]
 let y a:=b.repr (x a) i
 let d a:=y a/(v.p:ℤ)^(n i)
 have eq:y=(∑ k∈Finset.range (n i),(v.p:ℤ)^k•letter v.p b x i k) +
   (v.p:ℤ)^(n i)•d:=by
  ext a
  simpa only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
   decode,letter,d] using
   (Int.emod_add_mul_ediv (y a) ((v.p:ℤ)^(n i))).symm
 rw [← (X.mic v).readZ_eq y,eq,map_add,map_add,map_sum,map_sum,Finset.sum_eq_zero,
  zero_add,map_zsmul,map_zsmul,zsmul_eq_mul]
 · rw [Font.Depth.iff_panel,Int.cast_pow,Int.cast_natCast]
   exact Ideal.mul_mem_right _ _ pow_mem_panelOn
 · intro k hk
   have hh:=(h i k (Finset.mem_range.mp hk)).page P
   rw [map_zsmul,map_zsmul,hh.readZ B.pos (fun _ g => (Band.mem_cell.mp g).1.le),smul_zero]
lemma through_letter (b:Module.Basis I ℤ (𝓞 K)) (v:FPlace K)
  (X:Stock K A) (x:A → 𝓞 K) (j:I) (k:ℕ)
  (P:Page) (s:Shell v.p) (u:Base)
  {g:Plane → ℝ} (hi:Integrable g s.μ)
  (hg : ∀ q, ∃ o:Etch v.p (𝓞 K),o.Pass P q ((X.mic v).comp x) ∧
   len (o.kernel q) ((row v.p b j (k+1)).ker (pitch u q))≤g q):
  X.through (some (.full v)) {Obs.record u.place (letter v.p b x j k)} ≤
   ∫ q,g q ∂s.μ:=by
 let r (a:A):ZMod (v.p.val^(k+1)):=b.repr (x a) j
 refine le_trans (b:=X.through (some (.full v)) {Obs.record u.place r}) ?_ ?_
 · refine le_of_tendsto_of_tendsto' (X.tendsto_through ..) (X.tendsto_through ..)
    (fun _ => sub_le_sub_right ?_ _)
   simp only [Config.pull_singleton,Obs.pull_record,Config.plus_singleton]
   exact Config.price_det _ _ _ (fun _ _ => congr_digit _ k)
 rw [← (X.range _ _).eq,Config.reel_record,Reel.pull_record]
 have fee:=Detector.fee (f:=id) (c:=0)
  (Detector.int (k+1) P s u (b.coord j).toAddMonoidHom _ rfl (read v.p b j (k+1)))
  (fun _ => (continuous_pitch u).continuousOn.lowerSemicontinuousOn)
  (X.good (.full v)) ((X.held v).comp x) hi
 rw [Zoom.play_record,add_zero] at fee
 refine fee (.of_forall fun q => ?_)
 rw [Tests.kernel_single]
 exact hg q
end CurveBSD.BSD.P1.Bands.Prefix
end
section
open Filter
namespace CurveBSD.BSD.H
open NumberField MeasureTheory Filter
def SectorMass (e:Axis) (T:Finset Base) (ω:ℝ):Prop:=
 ∀ b:Band,
  (∫ q in {q | horizontal e q∈b.range ∧ ∀ d∈T,pitch d q≤0},
   horizontal e q ∂Lam)=ω*b.len
variable {e:Axis} {T:Finset Base} {ω:ℝ}
 {p:Nat.Primes}
namespace SectorMass
lemma empty (e:Axis):SectorMass e ∅ 1:=by
 intro b
 simp only [Finset.notMem_empty,IsEmpty.forall_iff,implies_true,and_true,one_mul]
 have mp:=(Shell.mp_horizontal e).restrict_preimage (measurableSet_Ioc (a:=b.a) (b:=b.b))
 rw [← b.lam_len, ← mp.map_eq,integral_map mp.measurable.aemeasurable (by fun_prop)]
 rw [Measure.restrict_congr_set ?_]
 filter_upwards [Shell.ae_horizontal e b.b] with q h
 exact and_congr_right fun _ => lt_iff_le_and_ne.trans (and_iff_left h)
private def wedge (e:Axis) (T:Finset Base) (b:Band):Set Plane:=
 {q | horizontal e q∈b.range ∧ ∀ d∈T,pitch d q≤0}
private lemma mw (b:Band):MeasurableSet (wedge e T b):=by
 unfold wedge
 rw [Set.ofPred_and]
 apply MeasurableSet.inter (measurableSet_Ioo.preimage (by fun_prop))
 simp only [Set.ofPred_forall]
 exact T.finite_toSet.measurableSet_biInter (fun d _ =>
  measurableSet_le (continuous_pitch d).measurable measurable_const)
variable (s:Shell p)
private def whole:Band:=⟨s.a,s.b,s.pos,s.lt⟩
private lemma sub {b:Band} (hb:b.range⊆(whole s).range):
  wedge s.axis T b⊆s.region:=by
 intro q h
 obtain ⟨lo,hi⟩:=hb h.1
 rw [s.mem,abs_of_pos (s.pos.trans lo)]
 exact ⟨lo,hi⟩
private def w (s:Shell p) (T:Finset Base) (b:Band):Plane → ℝ:=
 (wedge s.axis T b).indicator (horizontal s.axis)
private lemma iw (b:Band):Integrable (w s T b) s.μ:=
 (s.integrable_horizontal _).indicator (mw _)
private lemma nw (b:Band) (q):0≤w s T b q:=by
 unfold w
 apply Set.indicator_nonneg
 intro y h
 exact le_of_lt (b.pos.trans h.1.1)
private lemma integral_w (h:SectorMass s.axis T ω) {b:Band} (hb:b.range⊆(whole s).range):
  (∫ q,w s T b q ∂s.μ)=ω*b.len:=by
 rw [w,integral_indicator (mw _),s.μ_def,Measure.restrict_restrict (mw _),
  Set.inter_eq_left.mpr (sub s hb)]
 exact h b
private def stain (s:Shell p) (T:Finset Base) (b:Band):Stain:=
 let h:=(horizontal s.axis:Plane → ℝ)-w s T (whole s)
 ⟨h,h+w s T b⟩
private lemma fit (b:Band):(stain s T b).Fit s:=
 have i:=(s.integrable_horizontal s.axis).sub (iw s (T:=T) (whole s))
 ⟨i,i.add (iw s b), .of_forall fun q => le_add_of_nonneg_right (nw s b q)⟩
variable {K:Type} [Field K] [NumberField K]
private lemma len_whole:(whole s).len=Real.log p:=by
 simp [whole,Band.len,Shell.b,s.pos.ne']
private lemma diff (a:BoxShape p K) (h:SectorMass a.shell.axis T ω)
  {b:Band} (hb:b.range⊆(whole a.shell).range)
  (N:ℕ):
  a.diff N (stain a.shell T b) (.linear a.shell.axis.val) =
   ω*(Module.finrank ℚ K * Real.log N-a.m*b.len):=by
 let r:=a.shell
 have le q:w r T b q≤w r T (whole r) q:=by
  by_cases m:q∈wedge r.axis T b
  · exact le_of_eq ((Set.indicator_of_mem m _).trans
     (Set.indicator_of_mem (show q∈wedge r.axis T (whole r) from ⟨hb m.1,m.2⟩) _).symm)
  rw [w,Set.indicator_of_notMem m]; exact nw ..
 have price:a.diff N (stain r T b) (.linear r.axis.val) =
   ∫ q,(a.γ N+a.m)*w r T (whole r) q-a.m*w r T b q ∂r.μ:=by
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [Stain.linear_h,Stain.linear_j,stain,pitch_axis,Pi.sub_apply,Pi.add_apply,
   sub_sub_cancel,max_eq_left (nw ..)]
  rw [max_eq_left (by linarith [le q])]
  ring
 rw [price,a.gamma_add,integral_sub ((iw _ _).const_mul _) ((iw _ _).const_mul _),
  integral_const_mul,integral_const_mul,integral_w r h (Set.Subset.refl _),
  integral_w r h hb,len_whole]
 have lp:=(Ink.logp_pos p).ne'
 field_simp
private lemma clear (a:BoxShape p K) {b:Band}
  {A:BandAlg (CPlus p)} {z:Twist (Font p A) K}
  {q:Plane} (qmem:q∈a.shell.region)
  (gone : ∀ d∈T,0<pitch d q →
   ∃ U:Cell,q∈U∧A.twistProj a.page U z=0)
  (tag:horizontal a.shell.axis q∈b.range → ∀ t,
   A.GTint a.page q 0 a.σ a.m t z):
  a.Clear q ((stain a.shell T b).h q) ((stain a.shell T b).j q) z:=by
 by_cases h : ∀ d∈T,pitch d q≤0
 swap
 · push Not at h
   obtain ⟨d,m,pos⟩:=h
   obtain ⟨U,qu,zero⟩:=gone d m pos
   constructor
   · intro i M j k
     exact .of qu (by rw [← BandAlg.coeff_twistProj,zero,map_zero]; exact .zero)
   · exact .of qu (zero ▸ Twist.Tint.zero)
 have np:horizontal a.shell.axis q-w a.shell T (whole a.shell) q≤0:=by
  rcases le_or_gt (horizontal a.shell.axis q) 0 with l|l
  · exact sub_nonpos.mpr (l.trans (nw ..))
  rw [a.shell.mem,abs_of_pos l] at qmem
  exact sub_nonpos.mpr (Set.indicator_of_mem (show q∈wedge a.shell.axis T (whole a.shell) from ⟨qmem,h⟩) _).ge
 refine ⟨fun _ _ _ _ => .nonpos np, ?_⟩
 by_cases qb:q∈wedge a.shell.axis T b
 · exact tag qb.1 _
 exact .nonpos (add_nonpos np (Set.indicator_of_notMem qb _).le)
end SectorMass
namespace Stock
variable {F K:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
 {b:Band} {g:K →ₐ[ℚ] F} {m N:ℕ} {I A:Type}
 {M:Module.Basis I ℤ (𝓞 K)}
open SectorMass
private lemma sector_ready {X:Stock F (𝓞 K)}
  (r:X.Ready e) (free : ∀ d∈T,X.Also d)
  (cube : ∀ x∈X.values,InCube M N x) (tag:X.Tagged e g b m id)
  (mass:SectorMass e T ω) (hN:0<N) (div:p.val^m∣N)
  (le:b.b≤p.val*b.a):
  X.entropy e.val≤ω*(Module.finrank ℚ K * Real.log N-m*b.len):=by
 obtain ⟨v,hv⟩:=FPlace.below_surjective ℚ F (ratPlace p)
 have vp:v.p=p:=by rw [← v.p_below ℚ,hv]; rfl
 subst p
 let s:Shell v.p:=⟨e,b.a,b.pos⟩
 have sub:b.range⊆(whole s).range:=
  fun _ h => ⟨h.1,h.2.trans_le le⟩
 let a:BoxShape v.p K:=⟨s,default,hue v g,m⟩
 have reads:a.Reads ((X.mic v).readK id) 0 (stain s T b):=by
  filter_upwards [s.ae_region] with q qm
  simp only [pitch_zero,Pi.zero_apply,sub_zero]
  refine clear a qm (fun d dm pos => ?_) (fun qb => tag.gTint qb v a.page)
  obtain ⟨δ,hδ,lt⟩:=exists_between pos
  let U:Cell := .cut (-Base.plane d) (-δ)
  have mem {q}:q∈U ↔ δ<pitch d q:=by
   rw [Cell.mem_cut (neg_ne_zero.mpr hδ.ne'),inner_neg_left,neg_lt_neg_iff,pitch]
  exact ⟨U,mem.mpr lt,
   ((free d dm).page a.page).zero_readK hδ (fun _ m => (mem.mp m).le) id⟩
 have old:DeskZoom.Bounds (X.reel v) 0 X.sym a (stain s T b):=by
  apply Zoom.Bounds.of_center (c:=0) (X.live v) (X.held v)
  simpa [Stock.mic,Zoom.mic_readK] using reads
 have width:a.Width N:=⟨hN,div⟩
 have ub:=(BoxOp.record (a:=a) Function.injective_id e.val).fee
  (X.good (.full v)) old (fit s _) width (fun i => cube _ (X.sym_mem i))
 have exact_price:=(r.range_copy (.full v) zero_le_one).eq
 rw [one_mul,one_smul] at exact_price
 rw [Zoom.play_record,add_zero] at ub
 exact exact_price.ge.trans (ub.trans (diff a mass sub N).le)
variable {X:Stock F A} {z:A → 𝓞 K}
lemma Tagged.sector
  (tag:X.Tagged e g b m z)
  (free : ∀ d∈T,X.entropy d=0)
  (cube : ∀ x∈X.values,InCube M N (z x))
  (mass:SectorMass e T ω) (hN:0<N) (div:p.val^m∣N)
  (le:b.b≤p.val*b.a):
  (X.map z).entropy e.val≤ω*(Module.finrank ℚ K * Real.log N-m*b.len):=by
 have cp:=(X.map z).continues_promote e
 obtain ⟨Y,cy,ey,_,ry,also⟩:=((X.map z).promote e).enforce_all (fun d:T => d.val)
  (fun d => cp.free (X.free_mapped (free _ d.2) z))
 have c:=cp.trans (cy e)
 have before:(X.map z).Tagged e g b m id:=by rw [tagged_map]; exact tag
 have cubeY : ∀ y∈Y.values,InCube M N y:=by
  rw [c.values,values_map]
  rintro _ ⟨x,m,rfl⟩; exact cube x m
 rw [← entropy_promote, ← ey]
 exact sector_ready (ry _ (ready_promote ..)) (fun d m => also ⟨d,m⟩)
  cubeY (before.continues c) mass hN div le
variable {L:Type} [Finite L] {x:L → A → 𝓞 K}
lemma sector_cap
  (sep:X.values.InjOn (fun a i => x i a))
  (free : ∀ d∈T,X.entropy d=0)
  (cube : ∀ i, ∀ a∈X.values,InCube M N (x i a))
  (tag : ∀ i,X.Tagged e g b m (x i))
  (mass:SectorMass e T ω) (hN:0<N) (div:p.val^m∣N)
  (le:b.b≤p.val*b.a):
  X.entropy e.val≤Nat.card L*(ω*(Module.finrank ℚ K * Real.log N-m*b.len)):=by
 let:Fintype L:=Fintype.ofFinite _
 rw [← X.entropy_map_eq _ sep,Nat.card_eq_fintype_card, ← nsmul_eq_mul,
  ← Finset.card_univ, ← Finset.sum_const]
 exact (X.entropy_tuple ..).trans (Finset.sum_le_sum fun i _ =>
  (tag i).sector free (cube i) mass hN div le)
lemma sector_cube (g:K →ₐ[ℚ] F)
  (sep:X.values.InjOn (fun a i => x i a))
  (free : ∀ d∈T,X.entropy d=0)
  (cube : ∀ i, ∀ a∈X.values,InCube M N (x i a))
  (mass:SectorMass e T ω) (hN:0<N):
  X.entropy e.val≤Nat.card L*(ω*(Module.finrank ℚ K * Real.log N)):=by
 let p:Nat.Primes:=⟨2,Nat.prime_two⟩
 let s:=Shell.std p e
 simpa using sector_cap (g:=g) (p:=p) (b:=whole s) sep free cube
  (fun _ => .zero_order) mass hN (by simp) le_rfl
end Stock
namespace SectorMass
end SectorMass
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open NumberField Filter
open Module (finrank)
open scoped Topology
variable {F K:Type} [Field F] [NumberField F] [Places F]
 [Field K] [NumberField K] {A:Type} {e:Axis} {X:Stock F A}
def Stock.profit (X:Stock F A) (e:Axis) (c:ℝ):ℝ:=
 c*X.entropy e.val-X.height
namespace Harvest
section
variable (z:A → 𝓞 K) (g:K →ₐ[ℚ] F) {B:ℝ}
private def Bound (B:ℝ):Prop := ∀ a (v:IPlace F),v.abs (g (z a))≤Real.exp B
private def probe (h:Bound z g B) (e:Axis) (i:Band):Sensor F A where
 I:=Unit
 z _ a:=g (z a)
 integral _ a v:=v.abs_le_one ⟨_,IsIntegral.map g (z a).property⟩
 axis:=e
 band _:=i
 certs b:=Sensor.vanilla b (fun _ _ => B) (fun _ => h) (fun _ => 0)
private lemma ceiling (h:Bound z g B) (e:Axis) (i:Band):
  (probe z g h e i).ceiling≤(|B|+1)/i.a:=by
 simp [Sensor.ceiling,Sensor.slack,Sensor.fee,Sensor.cert,probe,Sensor.vanilla,arch_const]
 have hc:(Finset.univ:Finset (probe z g h e i).I).card=1:=by
  change (Finset.univ:Finset Unit).card=1
  simp
 erw [hc]
 simp only [Nat.cast_one,one_mul]
 rw [add_div]
 gcongr
 · rw [← mul_one_div]
   exact mul_le_mul_of_nonneg_left (sub_le_self _ (one_div_pos.mpr i.pos_b).le) (abs_nonneg _)
 · exact (one_div _).symm.le
end
variable [IsGalois ℚ F] {J:Type} [Fintype J] {f:Fleet F K J} {B c:ℝ}
namespace Fleet
private lemma once {z:A → 𝓞 K} {g:K →ₐ[ℚ] F} (hc:0≤c) (h:Bound z g B) {i:Band}
  (many:f.Plenty c i) (r:X.Ready e)
  (tags : ∀ j,X.Tagged e (f.g j) (f.b j) (f.m j) z):
  ∃ Y,X.Continues e Y∧Y.Ready e∧Y.Tagged e g i 1 z ∧
   X.profit e c≤Y.profit e c+(|B|+1)/i.a:=by
 classical
 let s:=probe z g h e i
 have:Subsingleton s.I:=inferInstanceAs (Subsingleton Unit)
 refine ⟨X.install id s,X.continues_install id s,X.ready_install id s,
  Stock.tagged_install id s () (fun _ _ => rfl), ?_⟩
 let α:=s.actMinus (X.installTariff id s) ()
 obtain ⟨V,picks,weight⟩:=many g
 let S:=Finset.univ.biUnion V
 have adm:=X.install_adm id s
 have gain:c*i.b*α ≤ ∑ v∈S,wf v*X.installGain id s v:=by
  apply (mul_le_mul_of_nonneg_right weight (adm.actMinus_nonneg ())).trans
  rw [Finset.sum_biUnion (fun _ _ _ _ ne => picks.disjoint ne),Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun v m => ?_
  rw [mul_left_comm _ (wf v),mul_assoc (wf v)]
  apply mul_le_mul_of_nonneg_left _ (by unfold wf; positivity)
  obtain ⟨safe,eq,band⟩:=picks j v m
  obtain ⟨b,sub,big⟩:=band.between
  exact X.probe_gain id s v default () (mul_nonneg (Nat.cast_nonneg _) (Ink.logp_pos _).le)
   sub ((tags j).reach safe eq big)
 have ent : X.entropy e.val - (X.install id s).entropy e.val ≤ i.b * α :=
  X.entropy_install_single id s r ()
 have bill:=(le_abs_self _).trans (adm.charge_le.trans (ceiling z g h e i))
 unfold Stock.profit
 linarith only [mul_le_mul_of_nonneg_left ent hc,bill,gain,X.height_install_le id s S]
private lemma sweep {z:A → 𝓞 K} {g:K →ₐ[ℚ] F} (hc:0≤c) (h:Bound z g B)
  {R L s:ℝ} (hs:1<s) (hR:s<R)
  (many : ∀ i : Band, L ≤ i.a → i.b ≤ R * i.a → f.Plenty c i)
  (n : ℕ) (i : Band) (hi : L ≤ i.a) (endpt : i.b ≤ s^n * i.a)
  (r:X.Ready e) (tags : ∀ j,X.Tagged e (f.g j) (f.b j) (f.m j) z):
  ∃ Y,X.Continues e Y∧Y.Ready e∧Y.Tagged e g i 1 z ∧
   X.profit e c≤Y.profit e c+n*((|B|+1)/i.a):=by
 induction n generalizing X i with
 | zero =>
   rw [pow_zero,one_mul] at endpt
   exact (i.lt.not_ge endpt).elim
 | succ n ih =>
   rcases le_or_gt i.b (R*i.a) with le | gt
   · obtain ⟨Y,xy,ry,tag,val⟩:=once hc h (many i hi le) r tags
     refine ⟨Y,xy,ry,tag,val.trans (add_le_add le_rfl ?_)⟩
     have:=i.pos
     exact le_mul_of_one_le_left (by positivity) (by simp)
   have l:=lt_mul_of_one_lt_left i.pos hs
   have overlap:=mul_lt_mul_of_pos_right hR i.pos
   let j:Band:=⟨i.a,R*i.a,i.pos,l.trans overlap⟩
   let k:Band:=⟨s*i.a,i.b,i.pos.trans l,overlap.trans gt⟩
   obtain ⟨Y,xy,ry,ty,vy⟩:=once hc h (many j hi le_rfl) r tags
   rw [pow_succ,mul_assoc] at endpt
   obtain ⟨Z,yz,rz,tz,vz⟩:=ih k (hi.trans l.le) endpt ry
    (fun t => (tags t).continues xy)
   refine ⟨Z,xy.trans yz,rz,(ty.continues yz).stitch tz le_rfl le_rfl overlap,
    vy.trans ((add_le_add vz le_rfl).trans ?_)⟩
   rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
   exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) i.pos l.le) (Nat.cast_nonneg _))) le_rfl
variable {L:Type} {x:L → A → 𝓞 K}
private lemma jobs (hc:0≤c) (h : ∀ l (g:K →ₐ[ℚ] F),Bound (x l) g B)
  {R L₀ s:ℝ} (hs:1<s) (hR:s<R)
  (many : ∀ i : Band, L₀ ≤ i.a → i.b ≤ R * i.a → f.Plenty c i)
  (n : ℕ) (i : Band) (hi : L₀ ≤ i.a) (endpt : i.b ≤ s^n * i.a)
  (r:X.Ready e) (tags : ∀ j l,X.Tagged e (f.g j) (f.b j) (f.m j) (x l))
  (S:Finset (L×(K →ₐ[ℚ] F))):
  ∃ Y,X.Continues e Y∧Y.Ready e ∧
   (∀ p∈S,Y.Tagged e p.2 i 1 (x p.1)) ∧
   X.profit e c≤Y.profit e c+S.card*(n*((|B|+1)/i.a)):=by
 classical
 induction S using Finset.induction_on with
 | empty => exact ⟨_,.refl ..,r,by simp,by simp⟩
 | @insert p S notin ih =>
   obtain ⟨Y,xy,ry,ty,vy⟩:=ih
   obtain ⟨Z,yz,rz,tz,vz⟩:=sweep hc (h p.1 p.2) hs hR many n i hi endpt ry
    (fun j => (tags j p.1).continues xy)
   refine ⟨Z,xy.trans yz,rz,fun q m => ?_, ?_⟩
   · rcases Finset.mem_insert.mp m with rfl|m
     · exact tz
     · exact (ty q m).continues yz
   · rw [Finset.card_insert_of_notMem notin,Nat.cast_add,Nat.cast_one]
     linarith only [vy,vz]
end Fleet
namespace Finish
private abbrev Ix (F:Type) [Field F] [NumberField F]:=Module.Free.ChooseBasisIndex ℤ (𝓞 F)
private def push (g:K →ₐ[ℚ] F) (a:𝓞 K):𝓞 F:=⟨g a,IsIntegral.map g a.property⟩
private def signal (g:K →ₐ[ℚ] F) (l:Ix F) (a:𝓞 K):𝓞 ℚ:=
 ((RingOfIntegers.basis F).repr (push g a) l:ℤ)
omit [Places F] [IsGalois ℚ F] in
private lemma separates (g:K →ₐ[ℚ] F) {a b:𝓞 K}
  (h : ∀ l,signal g l a=signal g l b):a=b:=by
 have eq:push g a=push g b:=
  (RingOfIntegers.basis F).repr.injective (Finsupp.ext fun l => Int.cast_injective (h l))
 exact Subtype.ext (g.injective (congrArg Subtype.val eq))
private lemma signal_tag (g:K →ₐ[ℚ] F) {z:A → 𝓞 K} {i:Band}
  (tags : ∀ u,X.Tagged e u i 1 z)
  (l:Ix F):
  X.Tagged e (Algebra.ofId ℚ F) i 1 (fun a => signal g l (z a)):=by
 classical
 refine Stock.tagged_one_iff.mpr fun v P b bi => ?_
 let m:=CPlus.embed v
 let u (τ:Gal(F/ℚ)):=τ.toAlgHom.comp g
 let d:=(integralBasis F).traceDual l
 have expand (a:𝓞 K):
   Algebra.ofId ℚ F (signal g l a) = ∑ τ:Gal(F/ℚ),τ d*u τ a:=by
  have eq:=(integralBasis F).traceDual.traceDual_repr_apply (algebraMap _ _ (push g a)) l
  rw [Module.Basis.traceDual_traceDual,integralBasis_repr_apply,Algebra.traceForm_apply,
   mul_comm] at eq
  have eq':(signal g l a:ℚ)=Algebra.trace ℚ F (d*g a):=by simpa [signal,push,d] using! eq
  rw [eq']
  exact (trace_eq_sum_automorphisms _).trans (Finset.sum_congr rfl fun τ _ => map_mul τ _ _)
 have eq:(fun a => m (Algebra.ofId ℚ F (signal g l (z a)))) =
   ∑ τ:Gal(F/ℚ),m (τ d)•(fun a => m (u τ (z a))):=by
  funext a
  rw [expand,map_sum,Finset.sum_apply]
  simp only [map_mul,Pi.smul_apply,smul_eq_mul]
 erw [eq]
 rw [map_sum,map_sum]
 refine Finset.sum_eq_zero fun τ _ => ?_
 rw [map_smul,BandAlg.proj_smul,Stock.tagged_one_iff.mp (tags (u τ)) v P b bi,smul_zero]
variable {L:Type} [Finite L] {x:L → A → 𝓞 K}
private lemma shift_cube [Finite A] (z:L → A → 𝓞 K):
  ∃ (p:Nat.Primes) (t:𝓞 K), ∀ j a,
   InCube (RingOfIntegers.basis K) p.val (z j a+t):=by
 let M:=RingOfIntegers.basis K
 obtain ⟨N,bd⟩:=(Set.finite_range (fun s:L×A×Ix K =>
  (M.repr (z s.1 s.2.1) s.2.2).natAbs)).bddAbove
 obtain ⟨p,hp,prime⟩:=Nat.exists_infinite_primes (2*N+1)
 let t:=M.equivFun.symm (fun _ => (N:ℤ))
 refine ⟨⟨p,prime⟩,t,fun j a l => ?_⟩
 have lo:(M.repr (z j a) l).natAbs≤N:=bd ⟨(j,a,l),rfl⟩
 have eq:M.repr t l=N:=by rw [← M.equivFun_apply]; exact congrFun (M.equivFun.apply_symm_apply _) l
 rw [map_add,Finsupp.add_apply,eq]
 unfold M at lo
 exact ⟨by omega,show _<(p:ℤ) by omega⟩
private lemma terminal [Finite A] (g:K →ₐ[ℚ] F) (e:Axis)
  (sep:Function.Injective (fun a j => x j a)):
  ∃ p:Nat.Primes, ∀ (i:Band),i.b=p.val*i.a →
   ∀ X:Stock F A,(∀ j u,X.Tagged e u i 1 (x j)) → X.entropy e.val=0:=by
 let z (k:L×Ix F) a:=signal g k.2 (x k.1 a)
 obtain ⟨p,t,cube⟩:=shift_cube z
 let y k a:=z k a+t
 have inj:Function.Injective (fun a k => y k a):=fun _ _ h =>
  sep (funext fun j => separates g (fun l => add_right_cancel (congrFun h (j,l))))
 refine ⟨p,fun i eq X tags => ?_⟩
 have yt (k):X.Tagged e (Algebra.ofId ℚ F) i 1 (y k):=
  (signal_tag g (tags k.1) k.2).add (.const t)
 have bound:=Stock.sector_cap inj.injOn (by simp) (fun k a _ => cube k a)
  yt (.empty e) p.2.pos (by simp) eq.le
 apply le_antisymm _ (X.entropy_nonneg _)
 simpa [Band.len,eq,i.pos.ne'] using bound
end Finish
namespace Fleet
variable {L:Type} [Finite L] {x:L → A → 𝓞 K}
private lemma bounded (F:Type) [Field F] [NumberField F] [Places F] [Finite A]
  (x:L → A → 𝓞 K):
  ∃ B, ∀ j (g:K →ₐ[ℚ] F),Bound (x j) g B:=by
 obtain ⟨B,h⟩:=(Set.finite_range (fun s:L×(K →ₐ[ℚ] F)×A×IPlace F =>
  s.2.2.2.abs (s.2.1 (x s.1 s.2.2.1)))).bddAbove
 exact ⟨B,fun j g a v => (h ⟨(j,g,a,v),rfl⟩).trans (by linarith [Real.add_one_le_exp B])⟩
private lemma before [Finite A] (g:K →ₐ[ℚ] F) (hc:0≤c) (lt:c<f.rate)
  (sep:Function.Injective (fun a j => x j a))
  (r:X.Ready e) (tags : ∀ j l,X.Tagged e (f.g j) (f.b j) (f.m j) (x l)):
  X.profit e c≤0:=by
 obtain ⟨p,hp⟩:=Finish.terminal g e sep
 obtain ⟨B,hB⟩:=bounded F x
 obtain ⟨R,hR,L₀,many⟩:=f.plenty lt
 obtain ⟨s,hs,hs'⟩:=exists_between hR
 obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (p:ℝ) hs
 let:Fintype L:=Fintype.ofFinite L
 let S:Finset (L×(K →ₐ[ℚ] F)):=Finset.univ
 have tend:Tendsto (fun t:ℝ => S.card*(n*((|B|+1)/t))) atTop (𝓝 0):=by
  simpa using (((tendsto_const_nhds (x := |B|+1)).div_atTop tendsto_id)
   |>.const_mul (n:ℝ) |>.const_mul (S.card:ℝ))
 refine ge_of_tendsto tend ?_
 filter_upwards [eventually_ge_atTop L₀,eventually_gt_atTop 0] with t ht pos
 let i:Band:=⟨t,p.val*t,pos,lt_mul_of_one_lt_left pos (Ink.p_one_lt p)⟩
 obtain ⟨Y,_,_,yt,val⟩:=jobs hc hB hs hs' many n i ht
  (mul_le_mul_of_nonneg_right hn.le pos.le) r tags S
 have zero:=hp i rfl Y (fun j u => yt (j,u) (Finset.mem_univ _))
 have cash:Y.profit e c≤0:=by
  rw [Stock.profit,zero,mul_zero]
  exact sub_nonpos.mpr Y.height_nonneg
 exact val.trans (add_le_of_nonpos_left cash)
private lemma finite [Finite A] (sep:Function.Injective (fun a j => x j a))
  (tags : ∀ j l,X.Tagged e (f.g j) (f.b j) (f.m j) (x l)):
  f.rate*X.entropy e.val≤X.height:=by
 cases isEmpty_or_nonempty J
 · simp [rate,X.height_nonneg]
 obtain ⟨j⟩ := ‹Nonempty J›
 have lim:Tendsto (fun s => s*X.entropy e.val) (𝓝[<] f.rate) (𝓝 _):=
  tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
 refine le_of_tendsto lim ?_
 filter_upwards [self_mem_nhdsWithin] with s hs
 rcases le_total s 0 with h|h
 · exact (mul_nonpos_of_nonpos_of_nonneg h (X.entropy_nonneg _)).trans X.height_nonneg
 rw [← X.entropy_promote e]
 exact (sub_nonpos.mp (before (f.g j) h hs sep (X.ready_promote e)
  (fun j l => (tags j l).continues (X.continues_promote e)))).trans (X.height_promote e)
private lemma arbitrary (sep:X.values.InjOn (fun a j => x j a))
  (tags : ∀ j l,X.Tagged e (f.g j) (f.b j) (f.m j) (x l)):
  f.rate*X.entropy e.val≤X.height:=by
 have:=Set.nonempty_coe_sort.mpr X.nonempty_values
 let:=X.finite_values.fintype
 let r:A → X.values:=Function.invFun Subtype.val
 have eq (a) (m:a∈X.values):(r a).val=a:=
  congrArg Subtype.val (Function.leftInverse_invFun Subtype.val_injective (⟨a,m⟩:X.values))
 have inj:X.values.InjOn r:=fun a ma b mb h => by rw [← eq a ma,h,eq b mb]
 rw [← X.entropy_map_eq r inj, ← X.height_map_eq r inj]
 refine finite (x:=fun l a => x l a.val) (fun a b h => Subtype.ext (sep a.2 b.2 h)) ?_
 intro j l
 rw [Stock.tagged_map]
 exact (tags j l).congr (fun _ m => congrArg _ (eq _ m).symm)
end Fleet
end Harvest
namespace Stock
variable [IsGalois ℚ F] {J L:Type} [Finite L] {x:L → A → 𝓞 K}
lemma harvest (S:Finset J) {g:J → K →ₐ[ℚ] F} {b:J → Band} {m:J → ℕ}
  (sep:X.values.InjOn (fun a l => x l a))
  (disj:(S:Set J).PairwiseDisjoint (fun j => (b j).range))
  (tag : ∀ j∈S, ∀ l,X.Tagged e (g j) (b j) (m j) (x l)):
  (∑ j∈S,m j*(b j).mass)/finrank ℚ K * X.entropy e.val≤X.height:=by
 let f:Harvest.Fleet F K S:=
  ⟨fun j => b j,fun j => m j,fun j => g j,
   fun j k ne => disj j.2 k.2 (mt Subtype.ext ne)⟩
 rw [← Finset.sum_attach]
 exact Harvest.Fleet.arbitrary (f:=f) sep (fun j => tag j j.2)
lemma harvest_band {g:K →ₐ[ℚ] F} {b:Band} {m:ℕ}
  (sep:X.values.InjOn (fun a l => x l a))
  (tag : ∀ l,X.Tagged e g b m (x l)):
  m*b.mass/finrank ℚ K * X.entropy e.val≤X.height:=by
 simpa using harvest {()} (g:=fun _ => g) (b:=fun _ => b) (m:=fun _ => m)
  sep (fun _ _ _ _ h => (h rfl).elim) (fun _ _ => tag)
end Stock
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.P1.Bands
open Common H NumberField MeasureTheory Filter
open Real (exp log)
variable (K:Type) [Field K] [NumberField K] [Places K]
def clean:Set Nat.Primes:=
 {p | ∀ v:FPlace K,v.p=p → v.ramificationIdx ℚ=1}
def cut:Set PrimeIndex:={j | j.1∈clean K}
lemma tail:
  Summable (fun j : ↥((cut K)ᶜ) => primeWeight j):=by
 apply summable_primeWeight_of_finite
  ((show {v:FPlace K | v.ramificationIdx ℚ=1}ᶜ |>.Finite from unram_places K).image FPlace.p)
 intro j m _
 by_contra out
 exact m (fun v vp => by_contra fun bad => out ⟨v,bad,vp⟩)
variable {K}
namespace Slot
variable (u:Slot K)
omit [Places K]
def widthLog:ℝ:=log u.band.b/log 2
def powers:Finset ℕ+ :=
 (Finset.range ⌊u.widthLog⌋₊).map ⟨Nat.succPNat,Nat.succPNat_injective⟩
lemma in_powers {j:ℕ+} (le:j≤u.widthLog):j∈u.powers:=by
 have le':(j:ℕ) ≤ ⌊u.widthLog⌋₊ := Nat.le_floor le
 obtain ⟨(_ | j),hj⟩:=j
 · exact False.elim ((lt_irrefl _) hj)
 exact Finset.mem_map.mpr ⟨j,Finset.mem_range.mpr le',rfl⟩
end Slot
structure Round (K:Type) [Field K] [NumberField K] where
 L:Plan K
 s:Finset ℝ
 t:ℝ
namespace Round
variable (r:Round K)
section
omit [Places K]
abbrev u:Slot K:=r.L r.t
def Meets (j:PrimeIndex):Prop:=
 ∃ t∈r.s, ∃ x,exp x∈(r.L t).band.range ∧
  exp (x+primeTime j)∈r.u.band.range
variable {r}
lemma Meets.le {j} (hj:r.Meets j):primeTime j≤log r.u.band.b:=by
 obtain ⟨t,_,x,a,b⟩:=hj
 rw [Real.le_log_iff_exp_le r.u.band.pos_b]
 apply (le_mul_of_one_le_left (Real.exp_pos _).le ((r.L t).start.trans a.1.le)).trans
 rw [← Real.exp_add]
 exact b.2.le
lemma Meets.log_le {j} (hj:r.Meets j):log j.1≤log r.u.band.b:=
 (log_le_primeTime _).trans hj.le
lemma Meets.power {j} (hj:r.Meets j):j.2∈r.u.powers:=by
 apply r.u.in_powers
 rw [Slot.widthLog,le_div_iff₀ (Real.log_pos (by norm_num))]
 exact (mul_le_mul_of_nonneg_left (log_two_le_log_prime j.1) (by positivity)).trans hj.le
end
lemma finite_pool:{p∈clean K | ∃ j,r.Meets (p,j)}.Finite:=
 (finite_log_prime_le (log r.u.band.b)).subset fun _ ⟨_,_,h⟩ => h.log_le
def pool:=r.finite_pool.toFinset
lemma mem_pool {p}:p∈r.pool ↔ p∈clean K ∧ ∃ j,r.Meets (p,j):=
 r.finite_pool.mem_toFinset
def old := ∑ t∈r.s,(r.L t).m
def k:=r.u.m*r.old
def modulus := ∏ p∈r.pool,p.val^r.k
lemma modulus_pos:0<r.modulus:=
 Finset.prod_pos fun p _ => pow_pos p.2.pos _
def α (p:Nat.Primes):=2*r.u.m*exp (-r.t)*log p
omit [Places K] in
lemma α_pos (p):0<r.α p:=
 mul_pos (mul_pos (mul_pos (by norm_num) r.u.mpos) (Real.exp_pos _)) (Ink.logp_pos p)
structure Valid:Prop where
 spaced:r.L.Spaced r.s
 starts:exp r.t/2≤r.u.band.a
omit [Places K] in
lemma Valid.fits {r:Round K} (h:r.Valid) (p:Nat.Primes) {w}
  (m:w∈r.u.band.range):
  r.u.m*log p≤r.α p*w:=by
 suffices r.u.m*log p=r.α p*(exp r.t/2) by
  exact this.le.trans (mul_le_mul_of_nonneg_left (h.starts.trans m.1.le) (r.α_pos p).le)
 rw [α,Real.exp_neg]
 field_simp
variable [IsGalois ℚ K]
section
variable (v:FPlace K)
def want (j:ℕ):Gal(K/ℚ):=(v.frobOver ℚ ^ j)⁻¹*r.u.color
def score (j:ℕ):ℝ:=
 log v.p*exp (-(j*log v.p)/2) *
  ∫ x,r.L.test r.s (r.want v j) (x-j*log v.p)*r.u.test r.u.color x
def hit (j:ℕ) (w:ℝ):=r.L.part r.s (r.want v j) (w/v.p^j)
lemma measurable_hit (j:ℕ):Measurable (r.hit v j):=by
 unfold hit
 exact (r.L.measurable_part r.s (r.want v j)).comp (show Measurable (fun w:ℝ => w/v.p^j) by fun_prop)
def price (j:ℕ) (w:ℝ):ℝ:=
 log v.p*(r.u.part r.u.color w*r.hit v j w)
lemma measurable_price (j:ℕ):Measurable (r.price v j):=by
 unfold price
 have h:Measurable (fun n:ℕ => (n:ℝ)):=measurable_of_countable _
 exact measurable_const.mul ((h.comp (r.u.measurable_part r.u.color)).mul (h.comp (r.measurable_hit v j)))
lemma outside (j:ℕ) {w:ℝ} (h:w∉r.u.band.range):
  r.price v j w=0:=by simp [price,Slot.part,h]
def shell (p:Nat.Primes) (e:Axis):Shell p:=
 ⟨e,r.u.band.a,r.u.band.pos⟩
variable (e:Axis)
lemma score_eq (j:ℕ):
  (∫ q,r.price v j (horizontal e q) ∂(r.shell v.p e).μ) =
   r.score v j:=by
 calc
  _=(∫ w in Set.Ioi 0,r.price v j w ∂Lam):=by
   refine ((r.shell v.p e).integral_positive (measurable_price ..)
    (fun w m => outside _ _ _ (fun hr => (r.u.band.pos.trans hr.1).not_gt m))).trans ?_
   rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
   refine integral_congr_ae (.of_forall fun w => ?_)
   by_cases mem:w∈r.u.band.range
   · have le:(2:ℝ)≤v.p:=by exact_mod_cast v.p.2.two_le
     rw [Set.indicator_of_mem,Set.indicator_of_mem (Set.mem_Ioi.mpr (r.u.band.pos.trans mem.1))]
     exact ⟨mem.1,mem.2.le.trans (r.u.width.trans
      (mul_le_mul_of_nonneg_right le r.u.band.pos.le))⟩
   simp [Set.indicator,outside _ _ _ mem]
  _=_:=by
   rw [setIntegral_Lam measurableSet_Ioi, ← Real.range_exp,
    ← Set.image_univ,integral_image_eq_integral_abs_deriv_smul
     MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
     Real.exp_injective.injOn,setIntegral_univ,score, ← integral_const_mul]
   refine integral_congr_ae (.of_forall fun x => ?_)
   simp only [smul_eq_mul,abs_of_pos (Real.exp_pos _),price,hit,Plan.apply,Slot.test]
   rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log (Ink.p_pos _)]
   have a (w:ℝ):
     exp (-w/2)*exp (-(x-w)/2)*exp (-x/2)=exp x/exp x^2:=by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1; ring
   linear_combination -log v.p*r.u.part r.u.color (exp x) *
    (r.L.part r.s (r.want v j) (exp x/v.p^j))*a (j*log v.p)
lemma hit_bound (w:ℝ) (J:Finset ℕ+) : ∑ j∈J,r.hit v j w≤r.old:=by
 simp only [hit,Plan.part]
 rw [Finset.sum_comm]
 refine Finset.sum_le_sum fun t _ => ?_
 by_cases h : ∃ j∈J,w/(v.p:ℝ)^(j:ℕ)∈(r.L t).band.range
 swap
 · push Not at h
   rw [Finset.sum_eq_zero (fun j hj => by simp [Slot.part,h j hj])]
   exact Nat.zero_le _
 obtain ⟨j,hj,m⟩:=h
 have hp:(2:ℝ)≤v.p:=by exact_mod_cast v.p.2.two_le
 have neq (i k:ℕ)
   (hi:w/(v.p:ℝ)^i∈(r.L t).band.range)
   (hk:w/(v.p:ℝ)^k∈(r.L t).band.range) (lt:i<k):False:=by
  have pow (n:ℕ):=pow_pos (Ink.p_pos v.p) n
  apply ((lt_div_iff₀ (pow k)).mp hk.1).not_ge
  calc
   w≤(r.L t).band.b*v.p^i:=((div_lt_iff₀ (pow i)).mp hi.2).le
   _≤(2*(r.L t).band.a)*v.p^i:=
    mul_le_mul_of_nonneg_right (r.L t).width (pow i).le
   _≤_:=by
    rw [mul_comm 2,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (r.L t).band.pos.le
    refine (mul_le_mul_of_nonneg_right hp (pow i).le).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith) lt
 rw [Finset.sum_eq_single_of_mem j hj]
 · unfold Slot.part; split <;> omega
 intro i _ ij
 rw [Slot.part,ite_eq_right]
 rintro ⟨_,hm⟩
 exact (lt_or_gt_of_ne ij).elim (neq _ _ hm m) (neq _ _ m hm)
lemma integrable (j:ℕ+):
  Integrable (fun q => r.price v j (horizontal e q)) (r.shell v.p e).μ:=by
 refine .of_bound (Measurable.aestronglyMeasurable ((r.measurable_price v j).comp (horizontal e).continuous.measurable))
  (log v.p*(r.u.m*(r.old:ℝ))) ?_
 refine .of_forall fun q => ?_
 have lp:=(Ink.logp_pos v.p).le
 rw [price,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
 gcongr
 · unfold Slot.part; split <;> simp
 · simpa using r.hit_bound v (horizontal e q) {j}
end
lemma corr_zero {j} (h : ¬ r.Meets j):
  pCorr K j (r.L.test r.s) r.u.test=0:=by
 refine pCorr_zero fun _ _ _ hx => ?_
 obtain ⟨t,m,_,xm⟩:=Plan.loc hx
 by_contra hy
 exact h ⟨t,m,_,xm,(r.u.loc hy).2⟩
variable {p:Nat.Primes}
def point (v:FPlace K):=
 ∑ j∈r.u.powers,r.score v j
lemma corr_clean (hp:p∈clean K) (j:ℕ+):
  dg K * pCorr K (p,j) (r.L.test r.s) r.u.test =
   ∑ v:AbovePrime K p,wf v.val*r.score v.val j:=by
 rw [pCorr,corr_def,frobLaw_places,Finset.mul_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl fun v _ => ?_
 rw [frobDist_unram _ (hp _ (place_above v)),zpow_natCast,Law.expect_point,
  IsGalois.card_aut_eq_finrank,Finset.sum_eq_single (r.want v.val j)]
 · rw [score,place_above v]
   have eq:(FPlace.frobOver ℚ v.val)^j.val*r.want v.val j=r.u.color:=
    mul_inv_cancel_left ..
   rw [eq]
   conv_rhs =>
    rw [← integral_add_right_eq_self _ (j*log p)]
    simp only [add_sub_cancel_right]
   change dg K * (primeWeight (p,j)*(wf v.val*((dg K)⁻¹*_))) =
    wf v.val*(primeWeight (p,j) *
     ∫ x,r.L.test r.s (r.want v.val j) x*r.u.test r.u.color (x+primeTime (p,j)))
   have:0<dg K:=dg_pos
   field_simp
 · intro g _ ne
   apply integral_eq_zero_of_ae
   refine .of_forall fun x => mul_eq_zero_of_right _ ?_
   by_contra nz
   apply ne; rw [want, ← (r.u.loc nz).1,inv_mul_cancel_left]
 · simp
def gain (p:Nat.Primes) := ∑ v:AbovePrime K p,wf v.val*r.point v.val
lemma gain_total:
  ∑ p∈r.pool,r.gain p=dg K * pSum K (cut K) (r.L.test r.s) r.u.test:=by
 rw [pSum,tsum_subtype _ (fun j => pCorr K j (r.L.test r.s) r.u.test),
  tsum_eq_sum (s:=r.pool ×ˢ r.u.powers),Finset.sum_product,Finset.mul_sum]
 · refine Finset.sum_congr rfl fun p m => ?_
   have hp:=((r.mem_pool).mp m).1
   simp only [gain,point,Finset.mul_sum]
   rw [Finset.sum_comm]
   refine Finset.sum_congr rfl fun j _ => ?_
   rw [Set.indicator_of_mem (show (p,j)∈cut K from hp),corr_clean r hp]
 · rintro ⟨p,j⟩ out
   by_cases m:(p,j)∈cut K
   swap; · exact Set.indicator_of_notMem m _
   rw [Set.indicator_of_mem m]
   apply corr_zero
   intro meets
   exact out (Finset.mem_product.mpr ⟨r.mem_pool.mpr ⟨m,_,meets⟩,meets.power⟩)
end Round
end CurveBSD.BSD.P1.Bands
end
namespace CurveBSD.BSD.P1.Bands.Collision
open H Ink
variable {p:Nat.Primes}
private lemma det {a b c d:Ink p} (hd:d≠0) (reg : ∀ x,d∣c*x → d∣x)
  (h:pair p c d≤pair p a b):
  ∃ y:Ink p, ∀ x,y*x∈pair p c d ↔ x∈pair p a b:=by
 obtain ⟨s,t,hc⟩:=mem_pair.mp (h (left_mem_pair dvd_rfl))
 obtain ⟨u,v,he⟩:=mem_pair.mp (h (right_mem_pair dvd_rfl))
 let y:=s*v-u*t
 have ya:y*a=c*v-d*t:=by
  unfold y; linear_combination -v*hc+t*he
 have yb:y*b=d*s-c*u:=by
  unfold y; linear_combination u*hc-s*he
 refine ⟨y,fun x => ?_⟩
 rw [mem_pair,mem_pair]
 constructor
 · rintro ⟨f,g,m⟩
   obtain ⟨z,hz⟩:d∣v*x-a*f:=by
    refine reg _ ⟨t*x+a*g, ?_⟩
    linear_combination a*m-x*ya
   obtain ⟨w,hw⟩:d∣u*x+b*f:=by
    refine reg _ ⟨s*x-b*g, ?_⟩
    linear_combination x*yb-b*m
   refine ⟨w,z,mul_left_cancel₀ hd ?_⟩
   linear_combination x*he+a*hw+b*hz
 · rintro ⟨w,z,m⟩
   refine ⟨v*w-u*z,s*z-t*w, ?_⟩
   linear_combination y*m+w*ya+z*yb
private lemma shade_pow (k:ℕ) (b:ℝ) (x:Ink p) (h:shade p b∣p.val^k*x):
  shade p b∣x:=by
 induction k with
 | zero => simpa using h
 | succ k ih => rw [pow_succ',mul_assoc] at h; exact ih (shade_dvd_of_p _ h)
private lemma det_panel {k:ℕ} {t:ℝ} {a b:Ink p}
  (h:panel p k t≤pair p a b):
  ∃ y, ∀ x,y*x∈panel p k t ↔ x∈pair p a b:=by
 rw [panel_pair] at h ⊢
 exact det (shade_ne_zero p t) (shade_pow k t) h
variable {A:BandAlg (CPlus p)}
private lemma depth {a y:Ink p} {k:ℕ} {t:ℝ} {x:Font p A}
  (h:y*a∈panel p k t) (dvd:algebraMap _ _ a∣x):
  Font.Depth k t (y•x):=by
 obtain ⟨x,rfl⟩:=dvd
 rw [Font.Depth.iff_panel, ← Algebra.smul_def a,smul_smul]
 rw [← panelOn_self] at h
 exact panelOn_map p (LinearMap.toSpanSingleton (Ink p) _ x) h
open NumberField Twist
variable {K:Type} [Field K] [NumberField K] {σ:K →+* CPlus p} (h:Unram σ)
 {L:Type} (l:Listener L A)
private lemma listen (x:L → Twist (Ink p) K):
  unscrew h (l.twist x)=l.font (fun i => unscrew h (x i)):=by
 induction x using Twist.family_induction with
 | zero =>
   simp only [map_zero,Pi.zero_apply]
   exact (map_zero l.font).symm
 | add x y hx hy =>
   simp only [map_add,hx,hy,Pi.add_apply]
   exact (map_add _ _ _).symm
 | simple r x =>
   rw [Listener.twist_simple,unscrew_smul,unscrew_inc, ← Listener.font_const,
    ← map_mul]
   simp only [unscrew_smul,unscrew_inc,Algebra.algebraMap_self_apply]
   rfl
private def row (k:ℕ) (y:Ink p):DRow p (𝓞 K):=
 DRow.linear k (y•(unscrewLinear h (A:=CPlus p)))
variable {k:ℕ} {y:Ink p}
private lemma ker {t:ℝ} {a b:Ink p}
  (det : ∀ x,y*x∈panel p k t ↔ x∈pair p a b):
  (row h k y).ker t=Submodule.comap (unscrewLinear h (A:=CPlus p)) (pair p a b):=by
 rw [row,DRow.ker_linear]
 ext x
 exact det _
private lemma read (P:Page) (U:Cell) (x:L → 𝓞 K):
  A.fontProj P U ((l.comp x).font (row h k y).read) =
   y•unscrew h (A.twistProj P U (l.readK x)):=by
 rw [BandAlg.twistProj,unscrew_linear,Listener.readK_eq,listen, ← map_smul,
  ← map_smul,Listener.comp_font]
 rfl
private lemma neg (j:ℕ+) : -(j:ℤ)<0:=neg_neg_of_pos (Int.natCast_pos.mpr j.2)
variable {m:ℕ} {s:Finset ℕ+} {n:ℕ+ → ℕ}
private def other (p:Nat.Primes) (s:Finset ℕ+) (n:ℕ+ → ℕ):Ink p:=
 ∏ j∈s,Ink.xi p (-j)^n j
private lemma ghost:
  ‖Font.ghost 0 (other p s n)‖ =
   Real.exp (-((∑ j∈s,n j:ℕ)*Real.log p)):=by
 simp only [other,map_prod,norm_prod,map_pow,norm_pow,norm_ghost_xi p (neg _)]
 rw [Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul,mul_neg]
private lemma layers:
  pair p (Ink.xi p 0) (other p s n)=pair p (Ink.xi p 0) ((p:Ink p) ^ ∑ j∈s,n j):=by
 ext
 rw [(xi_die p 0).mem,(xi_die p 0).mem,ghost,map_pow,map_natCast,norm_pow,
  CPlus.norm_p, ← mul_neg,Real.exp_nat_mul,exp_neg_logp]
private lemma single:
  pair p (p:Ink p) (Ink.xi p 0)=panel p 1 (Real.log p):=by
 rw [panel_pair,pow_one,Ink.xi,zpow_zero,div_one]
 apply le_antisymm <;> refine pair_le (left_mem_pair dvd_rfl) ?_
 · exact sub_mem (left_mem_pair dvd_rfl) (right_mem_pair dvd_rfl)
 nth_rw 2 [← sub_sub_cancel (p:Ink p) (shade p (Real.log p))]
 exact sub_mem (left_mem_pair dvd_rfl) (right_mem_pair dvd_rfl)
private lemma length:
  len ⊤ (pair p (Ink.xi p 0^m) (other p s n)) =
   Real.log p*(m*((∑ j∈s,n j:ℕ):ℝ)):=by
 have go:Font.ghost 0 (other p s n)≠0:=
  norm_pos_iff.mp (by rw [ghost]; positivity)
 have gp:Font.ghost 0 (p:Ink p)≠0:=by
  rw [map_natCast]; exact_mod_cast p.prop.ne_zero
 rw [len,col_pair_pow _ _ _ ((xi_die p 0).regular_r go),layers,pair_comm,
  col_pair_pow _ _ _ ((xi_die p 0).regular_l gp),single,col_panel_one,
  ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
  ENNReal.toReal_natCast,ENNReal.toReal_ofReal (logp_pos p).le]
 ring
private lemma joint {x:Font p A} (dvd : ∀ j∈s,algebraMap _ _ (Ink.xi p (-j))^n j∣x):
  algebraMap _ _ (other p s n)∣x:=by
 induction s using Finset.induction_on with
 | empty => simp [other]
 | @insert j s m ih =>
   obtain ⟨z,rfl⟩:=ih (fun i hi => dvd i (Finset.mem_insert_of_mem hi))
   rw [other,Finset.prod_insert m,map_mul,map_pow,mul_comm]
   refine mul_dvd_mul_left _ (xi_pow_dvd_of_mul _ ?_ (dvd j (Finset.mem_insert_self ..)))
   rw [other,map_prod]
   refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
   rw [map_pow]
   exact pow_ne_zero _ (ghost_xi_ne p fun eq =>
    m ((Subtype.ext <| Int.ofNat_inj.mp (neg_injective eq)) ▸ hi))
private lemma panel_inside (hk:m*(∑ j∈s,n j)≤k):
  panel p k (k*Real.log p)≤pair p (Ink.xi p 0^m) (other p s n):=
 panel_le_xi m _ ghost.ge hk
def J (m:ℕ) (s:Finset ℕ+) (n:ℕ+ → ℕ):
  Submodule (Ink p) (Twist (Ink p) K):=
 Submodule.comap (unscrewLinear h (A:=CPlus p)) (pair p (Ink.xi p 0^m) (other p s n))
lemma contains (hk:m*(∑ j∈s,n j)≤k) {T:ℝ} (hT:k*Real.log p≤T):
  twPanel p K k T≤J h m s n:=by
 intro x hx
 apply panel_inside hk
 rw [← panelOn_self]
 exact panelOn_map _ _ (twPanel_anti hT hx)
lemma thin:Thin (J h m s n):=
 (thin_twPanel p K _ _).mono (contains h le_rfl le_rfl)
lemma colength:
  len ⊤ (J h m s n)=Real.log p*(m*((∑ j∈s,n j:ℕ):ℝ)):=by
 have surj:Function.Surjective (unscrewLinear h (A:=CPlus p)):=
  fun x => ⟨_,unscrew_left h x⟩
 rw [J,len_top_comap_surj surj,length]
lemma covers {z:ℝ} (hz:m*Real.log p≤z):Prefix.Covers (J h m s n) z:=by
 have hlow:panel p 1 z≤pair p (Ink.xi p 0^m) (p:Ink p):=by
  apply (panel_mono le_rfl hz).trans
  rw [panel_pair,pow_one,shade_nat_mul]
  refine pair_le (right_mem_pair dvd_rfl) (pow_mem_pair ?_ m)
  rw [pair_comm,single]
  exact shade_mem_panel
 intro x hx
 obtain ⟨a,ha⟩:=mem_pair.mp (hlow hx)
 refine ⟨_,ha,fun w => ?_⟩
 rw [J,Submodule.mem_comap,map_smul,smul_eq_mul]
 exact left_mem_pair (by rw [mul_assoc]; apply dvd_mul_right)
lemma test
  {P:Page} {U:Cell} {q:Plane} (mem:q∈U)
  {new old:L → 𝓞 K}
  (dn:algebraMap _ _ (Ink.xi p 0)^m ∣
   unscrew h (A.twistProj P U (l.readK new)))
  (ds : ∀ j∈s,algebraMap _ _ (Ink.xi p (-j))^n j ∣
   unscrew h (A.twistProj P U (l.readK old))):
  ∃ o:Etch p (𝓞 K),o.Pass P q (l.comp (old-new)) ∧
   o.kernel q=J h m s n:=by
 let k:=m*(∑ j∈s,n j)
 obtain ⟨y,det⟩:=det_panel (panel_inside (p:=p) (m:=m) (s:=s) (n:=n) le_rfl)
 refine ⟨.single (row h k y) (fun _ => k*Real.log p), ?_, ?_⟩
 · rw [Tests.pass_single]
   apply BandAlg.GDepth.of mem
   rw [read,map_sub,map_sub,map_sub,smul_sub]
   rw [← map_pow] at dn
   apply Font.Depth.sub
   · exact depth ((det _).mpr (right_mem_pair dvd_rfl)) (joint ds)
   · exact depth ((det _).mpr (left_mem_pair dvd_rfl)) dn
 rw [Tests.kernel_single,J]
 exact ker h det
end CurveBSD.BSD.P1.Bands.Collision
section
open Filter
namespace CurveBSD.BSD.P1.Bands
open NumberField H MeasureTheory Filter Prefix
open Real (exp log)
variable {K:Type} [Field K] [NumberField K] [Places K]
abbrev Slot.Tag (u:Slot K) {A:Type} (X:Stock K A) (e:Axis) (x:A → 𝓞 K):Prop:=
 X.Tagged e u.color.toAlgHom u.band u.m x
namespace Round
variable [IsGalois ℚ K] (r:Round K) {I:Type}
section
structure Pair (e:Axis) {A:Type} (X:Stock K A) (x y:A → 𝓞 K):Prop where
 incoming:r.u.Tag X e x
 prior (t):t∈r.s → (r.L t).Tag X e y
omit [IsGalois ℚ K] in
lemma Pair.continues {r:Round K} {e:Axis} {A} {X Y:Stock K A} {x y}
  (p:r.Pair e X x y) (s:X.Continues e Y):r.Pair e Y x y:=
 ⟨p.incoming.continues s,fun t m => (p.prior t m).continues s⟩
structure Certificate (p:Nat.Primes) (v:FPlace K) (e:Axis)
  (b:Module.Basis I ℤ (𝓞 K)) (φ:(I → ℕ) → ℝ):Prop where
 start:φ 0=r.point v
 stop:φ (fun _ => r.k)=0
 fee {A} {X:Stock K A} {x y n j n'}:r.Pair e X x y → Opened p b e X (y-x) n →
  Step n j n' →
  X.through (some (.full v))
    {Obs.record (r.α p•e.val).place (letter p b (y-x) j (n j))} ≤
   r.α p*log p+φ n'-φ n
end
variable {r} {v:FPlace K} {e:Axis}
section
variable {A} {X:Stock K A} {y:A → 𝓞 K} {P:Page} (h:r.Valid)
 (prior : ∀ t∈r.s,(r.L t).Tag X e y)
 (ur:v.ramificationIdx ℚ=1)
include h prior ur
private lemma band (j:ℕ) {i:Band} {base:ℝ} (ri:base∈i.range):
  ∃ w:Band,base∈w.range∧w.Inside i ∧
   ∀ w':Band,w'.sub w →
    algebraMap _ _ (Ink.xi v.p (-j))^r.hit v j base ∣
     Twist.unscrew (hue_unram ur r.u.color.toAlgHom)
      ((X.alg v).twistProj P (w'.cell e) ((X.mic v).readK y)):=by
 unfold hit
 by_cases hz:r.L.part r.s (r.want v j) (base/v.p^j)=0
 · obtain ⟨w,a,b⟩:=Band.exists_mem_inside ri
   exact ⟨w,a,b,fun _ _ => by rw [hz,pow_zero]; exact one_dvd _⟩
 obtain ⟨t,m,want',rt,eq⟩:=Plan.unique h.spaced hz
 let b:=(r.L t).band.up (pow_pos (Ink.p_pos v.p) j)
 have rb:base∈b.range:=(Band.mem_up _).mpr rt
 obtain ⟨a,lo,ar⟩:=exists_between (max_lt ri.1 rb.1)
 obtain ⟨d,rd,hi⟩:=exists_between (lt_min ri.2 rb.2)
 obtain ⟨ia,ba⟩:=max_lt_iff.mp lo
 obtain ⟨di,db⟩:=lt_min_iff.mp hi
 rw [eq]
 refine ⟨⟨a,d,i.pos.trans ia,ar.trans rd⟩,⟨ar,rd⟩,⟨ia,di⟩,fun w hw => ?_⟩
 have color:v.frobOver ℚ ^ j*(r.L t).color=r.u.color:=by
  rw [← want',want,mul_inv_cancel_left]
 exact (prior t m).echo ur j (fun x => DFunLike.congr_fun color x)
  (show w.Inside b from ⟨ba.trans_le hw.1,hw.2.trans_lt db⟩)
private lemma many (J:Finset ℕ+) {i:Band} {base:ℝ} (ri:base∈i.range):
  ∃ w:Band,base∈w.range∧w.Inside i ∧
   ∀ j∈J,algebraMap _ _ (Ink.xi v.p (-(j:ℤ)))^r.hit v j base ∣
    Twist.unscrew (hue_unram ur r.u.color.toAlgHom)
     ((X.alg v).twistProj P (w.cell e) ((X.mic v).readK y)):=by
 induction J using Finset.induction_on generalizing i with
 | empty =>
   obtain ⟨w,a,b⟩:=Band.exists_mem_inside ri
   exact ⟨w,a,b,fun _ m => (Finset.notMem_empty _ m).elim⟩
 | @insert j J _ ih =>
   obtain ⟨z,rz,zi,d⟩:=band h (P:=P) prior ur j ri
   obtain ⟨w,rw',wz,ds⟩:=ih rz
   refine ⟨w,rw',wz.trans zi,fun l m => ?_⟩
   rcases Finset.mem_insert.mp m with rfl | m
   · exact d w ⟨wz.1.le,wz.2.le⟩
   · exact ds l m
end
variable (r v)
open Collision
private def fill (x:(↥r.u.powers) → ℕ) (j:ℕ+):=
 if m:j∈r.u.powers then x ⟨j,m⟩ else 0
private def loads (w:ℝ):ℕ+ → ℕ:=
 r.fill fun j => r.hit v j.val w
private lemma loads_eq (w:ℝ) {j} (m:j∈r.u.powers):r.loads v w j=r.hit v j w:=
 dite_eq_left m
private lemma span (w:ℝ):r.u.m * ∑ j∈r.u.powers,r.loads v w j≤r.k:=by
 rw [Finset.sum_congr rfl (fun _ m => r.loads_eq v w m)]
 exact Nat.mul_le_mul_left _ (r.hit_bound ..)
private def depth:=max (r.k*log v.p) (r.α v.p*r.u.band.b)
variable {v} (ur:v.ramificationIdx ℚ=1)
private def condition (m:ℕ+ → ℕ):=J (hue_unram ur r.u.color.toAlgHom) r.u.m r.u.powers m
variable (b:Module.Basis I ℤ (𝓞 K))
open Classical in
private def rem (n:I → ℕ) (w:ℝ):=
 if w∈r.u.band.range then
  Ink.len (mat v.p b (r.depth v) n) (r.condition ur (r.loads v w))
 else 0
private lemma measurable_rem (n):Measurable (r.rem ur b n):=by
 unfold rem
 apply Measurable.ite measurableSet_Ioo _ measurable_const
 exact (measurable_of_countable
  (fun x => Ink.len (mat v.p b (r.depth v) n) (r.condition ur (r.fill x)))).comp
  (Measurable.of_eval (fun _ => r.measurable_hit v _))
private lemma rem_start (w):
  r.rem ur b 0 w = ∑ j∈r.u.powers,r.price v j w:=by
 unfold rem
 split
 · rename_i m
   rw [mat_zero,condition,colength,Nat.cast_sum,Finset.mul_sum,Finset.mul_sum]
   refine Finset.sum_congr rfl fun j hj => ?_
   simp [Round.price,Slot.part,m,r.loads_eq v w hj]
 · rename_i m
   exact (Finset.sum_eq_zero (fun _ _ => outside _ _ _ m)).symm
private lemma rem_stop (w):r.rem ur b (fun _ => r.k) w=0:=by
 unfold rem
 split
 · rw [mat_const]
   exact Ink.len_zero (contains _ (r.span v w) (le_max_left ..))
 · rfl
private lemma integrable_rem (n) (e:Axis):
  Integrable (fun q => r.rem ur b n (horizontal e q)) (r.shell v.p e).μ:=by
 have h:=integrable_finsetSum r.u.powers (fun j _ => r.integrable v e j)
 refine h.mono' ((r.measurable_rem ur b n).comp (by fun_prop)).aestronglyMeasurable
  (.of_forall fun q => ?_)
 rw [← r.rem_start ur b]
 unfold rem
 split
 · rw [Real.norm_of_nonneg (Ink.len_nonneg ..),mat_zero]
   exact Ink.len_le_top _ (thin _)
 · simp
variable {r b}
private lemma saving (h:r.Valid) {A} {X:Stock K A} {x y} (pair:r.Pair e X x y)
  {n j n'} (h₀:Opened v.p b e X (y-x) n) (step:Step n j n')
  (P:Page) (q:Plane):
  ∃ o:Etch v.p (𝓞 K),o.Pass P q ((X.mic v).comp (y-x)) ∧
   Ink.len (o.kernel q) ((row v.p b j (n j+1)).ker (pitch (r.α v.p•e.val) q)) ≤
    (pitch (r.α v.p•e.val) q)⁺ + r.rem ur b n' (horizontal e q) -
     r.rem ur b n (horizontal e q):=by
 rw [pitch_smul,pitch_axis]
 unfold rem
 split
 next m =>
  let w:=horizontal e q
  obtain ⟨B,mB,hi,ds⟩:=many h (P:=P) pair.prior ur r.u.powers m
  obtain ⟨o,pass,val⟩:=test (hue_unram ur r.u.color.toAlgHom) (X.mic v)
   (s:=r.u.powers) (n:=r.loads v w) (old:=y)
   (Band.mem_cell.mpr mB) ((pair.incoming v P B hi).unscrew _)
   (fun j hj => by rw [r.loads_eq v w hj]; exact ds j hj)
  refine ⟨(etch v.p b (r.depth v) n).concat o, ?_, ?_⟩
  · rw [Tests.pass_concat]
    exact ⟨h₀.pass (r.u.band.pos.trans m.1) _,pass⟩
  rw [Tests.kernel_concat,kernel,val]
  have hz:r.α v.p*w≤r.depth v:=
   le_max_of_le_right (mul_le_mul_of_nonneg_left m.2.le (r.α_pos v.p).le)
  exact deduct step hz (thin _) (covers _ (h.fits v.p m))
 rcases lt_or_ge 0 (horizontal e q) with hm|hm
 · refine ⟨etch v.p b (r.α v.p*horizontal e q) n,h₀.pass hm _, ?_⟩
   rw [kernel,Prefix.row,DRow.ker_linear,add_zero,sub_zero]
   exact coordinate le_rfl
 · have hz:=mul_nonpos_of_nonneg_of_nonpos (r.α_pos v.p).le hm
   refine ⟨Tests.empty,Tests.pass_empty, ?_⟩
   simp [Prefix.row,DRow.ker_linear,Ink.panel_nonpos hz]
include ur in
lemma certificate (h:r.Valid) (e:Axis) (b:Module.Basis I ℤ (𝓞 K)):
  ∃ φ,r.Certificate v.p v e b φ:=by
 let s:=r.shell v.p e
 let u:=r.α v.p•e.val
 have hp:=(s.integrable_pitch u).pos_part
 have hr n:=r.integrable_rem ur b n e
 refine ⟨fun n => ∫ q,r.rem ur b n (horizontal e q) ∂s.μ, ?_, ?_, ?_⟩
 · simp_rw [rem_start]
   rw [integral_finsetSum _ (fun j _ => r.integrable v e j)]
   exact Finset.sum_congr rfl fun j _ => r.score_eq v e j
 · simp [rem_stop]
 · intro A X x y n j n' pair ho step
   have fee:=through_letter b v X (y-x) j (n j) default s u
    ((hp.add (hr n')).sub (hr n)) (saving ur h pair ho step default)
   rw [integral_sub' (hp.add (hr n')) (hr n),integral_add' hp (hr n'),
    s.integral_pitch_pos,show ‖u‖ = r.α v.p from by
     rw [norm_smul,e.prop,mul_one,Real.norm_of_nonneg (r.α_pos v.p).le]] at fee
   rw [mul_comm]
   exact fee
end Round
end CurveBSD.BSD.P1.Bands
end
namespace CurveBSD.BSD.P1.Bands
section
open NumberField H Prefix
open Real (log)
variable {K:Type} [Field K] [NumberField K] [Places K] {e:Axis}
 {A B:Type}
variable {X Y:Stock K A} {c:ℝ}
private lemma step_gain (e:Axis) (X:Stock K A) (v:FPlace K) (hc:0≤c)
  (f:A → B) {t:ℝ}
  (fee:X.through (some (.full v)) {Obs.record (c•e.val).place f}≤t):
  c*(X.map f).entropy e.val-t≤deficit (reveal e X f) v-deficit X v:=by
 let W:Config K A:={Obs.record e.val.place f}
 have wd:W.dilate ⟨c,hc⟩={Obs.record (c•e.val).place f}:=by
  simp [W,Config.dilate,Obs.dilate,Pose.dilate,Obs.record,Base.place]
  exact ⟨rfl,mul_zero _⟩
 have h:=X.le_gap_adjoin (.full v) W ⟨c,hc⟩
 rw [wd,X.through_record,Stock.entropy_smul _ hc] at h
 exact (sub_le_sub le_rfl fee).trans h
namespace Round
open Common
variable {I J:Type} [Fintype I] [Fintype J]
private def count (n:I → J → ℕ):ℝ := ∑ i, ∑ j,n i j
private lemma change_one {f g:I → ℝ} {i}
  (h : ∀ l,l≠i → g l=f l):
  ∑ l,g l - ∑ l,f l=g i-f i:=by
 rw [← Finset.sum_sub_distrib]
 exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
  (fun _ _ ne => sub_eq_zero.mpr (h _ ne))
private lemma count_next {n n':I → J → ℕ} {i j}
  (step:Step (n i) j (n' i)) (same : ∀ l,l≠i → n' l=n l):
  count n'=count n+1:=by
 rw [← sub_eq_iff_eq_add',count,count,
  change_one (fun l h => by rw [same l h]),
  change_one (fun l h => by rw [step.2 l h]),step.1]
 push_cast; ring
variable [IsGalois ℚ K] (r:Round K) (p:Nat.Primes) (e)
 (b:Module.Basis J ℤ (𝓞 K)) (X)
 (x y:I → A → 𝓞 K)
 (φ:AbovePrime K p → (J → ℕ) → ℝ)
private def Tally (n:I → J → ℕ):Prop:=
 ∃ Y R,Path e X Y R ∧
  (∀ i,Opened p b e Y (y i-x i) (n i)) ∧
  R≤count n*log p ∧
  ∀ v,(∑ i,(r.point v.val-φ v (n i)))-r.α p*(count n*log p-R) ≤
   deficit Y v.val-deficit X v.val
variable {r p e b X x y φ}
 (cert : ∀ v,r.Certificate p v.val e b (φ v))
 (pair : ∀ i,r.Pair e X (x i) (y i))
include cert in
private lemma zero:Tally e X r p b x y φ 0:=
 ⟨X,0, .nil _,fun _ _ k hk => (Nat.not_lt_zero k hk).elim,by simp [count],
  fun v => by simp [count,(cert v).start]⟩
include cert pair in
private lemma Tally.next {n n'} (h:Tally e X r p b x y φ n) {i j}
  (step:Step (n i) j (n' i)) (same : ∀ l,l≠i → n' l=n l):
  Tally e X r p b x y φ n':=by
 obtain ⟨Y,R,path,opened,le,gain⟩:=h
 let f:=letter p b (y i-x i) j (n i j)
 refine ⟨_,_,path.join (.one Y f), ?_, ?_,fun v => ?_⟩
 · intro l
   rcases eq_or_ne l i with rfl|ne
   · exact (opened l).next step
   rw [same _ ne]
   exact (opened l).persist _
 · rw [count_next step same,add_mul,one_mul]
   exact add_le_add le (entropy_letter ..)
 · have g:=step_gain e Y v.val (r.α_pos p).le f
    ((cert v).fee ((pair i).continues path.continues) (opened i) step)
   have s:=change_one (g:=fun l => r.point v.val-φ v (n' l))
    (f:=fun l => r.point v.val-φ v (n l)) (fun _ ne => by rw [same _ ne])
   rw [count_next step same]
   linear_combination gain v+g+s
open Classical in
private def layer (d:ℕ) (s:Finset (I×J)):=
 fun (i:I) (j:J) => if (i,j)∈s then d+1 else d
include cert pair in
private lemma tally [LinearOrder (I×J)] (d:ℕ):
  Tally e X r p b x y φ (fun _ _ => d):=by
 induction d with
 | zero => exact zero cert
 | succ d ih =>
   suffices ∀ s,Tally e X r p b x y φ (layer d s) by
    convert this Finset.univ using 1; ext; simp [layer]
   intro s
   induction s using Finset.induction_on_max with
   | empty => convert ih using 1; ext; simp [layer]
   | insert a s lt prev =>
     obtain ⟨i,j⟩:=a
     have ni:(i,j)∉s:=fun m => (lt _ m).false
     refine prev.next cert pair (i:=i) (j:=j) ⟨by simp [layer,ni], ?_⟩ ?_
     · exact fun _ ne => by simp [layer,ne]
     · exact fun _ ne => funext fun _ => by simp [layer,ne]
private lemma wf_total (K:Type) [Field K] [NumberField K] [Places K] [IsGalois ℚ K]
  (p:Nat.Primes):
  ∑ v:AbovePrime K p,wf v.val=1:=by
 change ∑ v:AbovePrime K p,degWeight v.val=1
 simp only [degWeight_above,Nat.card_eq_fintype_card,Finset.sum_const,Finset.card_univ,
  nsmul_eq_mul]
 exact mul_inv_cancel₀ (by positivity)
variable {R:ℝ}
private lemma aggregate (h:Path e X Y R) {n z:ℝ}
  (g : ∀ v:AbovePrime K p,
   n*r.point v.val-z≤deficit Y v.val-deficit X v.val):
  n*r.gain p-z≤total Y-total X:=by
 let val:AbovePrime K p ↪ FPlace K:=⟨Subtype.val,Subtype.val_injective⟩
 apply le_trans _ (h.link.gain (Finset.univ.map val))
 rw [gain,Finset.sum_map,Finset.mul_sum, ← one_mul z, ← wf_total K p,Finset.sum_mul,
  ← Finset.sum_sub_distrib]
 refine Finset.sum_le_sum fun v _ => ?_
 rw [mul_left_comm, ← mul_sub]
 exact mul_le_mul_of_nonneg_left (g v) (degWeight_pos _).le
variable (b)
include pair in
lemma digits (h:r.Valid) (mem:p∈r.pool):
  ∃ Y R,Path e X Y R ∧
   (∀ i,(Y.map (Front.residue b (p.val^r.k)∘(y i-x i))).entropy e.val=0) ∧
   let δ:=Fintype.card I*dg K * (r.k*log p)-R
   0≤δ∧Fintype.card I*r.gain p-r.α p*δ≤total Y-total X:=by
 let order:=Fintype.equivFin (I×J)
 let:=LinearOrder.lift' order order.injective
 choose φ cert using show ∀ v:AbovePrime K p, ∃ φ,r.Certificate p v.val e b φ from by
  intro v
  have hv:=certificate ((r.mem_pool.mp mem).1 _ (place_above v)) h e b
  rwa [place_above v] at hv
 obtain ⟨Y,R,path,opened,le,gain⟩:=tally cert pair r.k
 have cnt:count (I:=I) (J:=J) (fun _ _ => r.k)*log p =
   Fintype.card I*dg K * (r.k*log p):=by
  simp [count,dg, ← RingOfIntegers.rank,Module.finrank_eq_card_basis b,mul_assoc]
 rw [cnt] at le gain
 refine ⟨Y,R,path,fun i => (opened i).free,sub_nonneg.mpr le,
  aggregate path (fun v => ?_)⟩
 simpa [(cert v).stop] using gain v
end Round
namespace Round
variable {I J:Type} {r:Round K} {M N Q:ℕ}
 (b:Module.Basis J ℤ (𝓞 K))
section
variable {x y:A → 𝓞 K}
private lemma remainder (e:Axis)
  (size:M+N≤r.modulus*Q)
  (xb : ∀ a∈X.values,InCube b M (x a))
  (yb : ∀ a∈X.values,InCube b N (y a))
  (free : ∀ p∈r.pool,(X.map (Front.residue b (p.val^r.k)∘(x-y))).entropy e.val=0):
  (X.map (x-y)).entropy e.val≤dg K * log Q:=by
 have:=Module.Finite.finite_basis b
 let R a i:=b.repr ((x-y) a) i+N
 let z a:=b.equivFun.symm (fun i => R a i/r.modulus)
 have small:(X.map z).values⊆{a | InCube b Q a}:=by
  rw [Stock.values_map]
  rintro _ ⟨a,m,rfl⟩ i
  have rr:R a i∈Set.Ico 0 ((Q:ℤ)*r.modulus):=by
   rcases xb a m i with ⟨lo,hi⟩
   rcases yb a m i with ⟨lo',hi'⟩
   simp only [R,Pi.sub_apply,map_sub,Finsupp.sub_apply]
   rw [mul_comm, ← Nat.cast_mul]
   constructor <;> omega
  rw [← b.equivFun_apply]
  simp only [z,LinearEquiv.apply_symm_apply]
  have pos:0<(r.modulus:ℤ):=Int.natCast_pos.mpr r.modulus_pos
  exact ⟨Int.ediv_nonneg rr.1 pos.le,Int.ediv_lt_of_lt_mul pos rr.2⟩
 have budget:=(X.map z).entropy_le_of_values (InCube.finite ..) small e.val
 have card:Nat.card {x | InCube b Q x}=_:=InCube.card b Q
 rw [card,e.2,one_mul,Nat.cast_pow,Real.log_pow] at budget
 let w a (p:r.pool):=Front.residue b (p.val.val^r.k) ((x-y) a)
 have pair:=X.entropy_pair z w e.val
 rw [X.free_tuple w _ (fun p => free p.val p.2),add_zero] at pair
 refine (X.entropy_mono ?_ e.val).trans (pair.trans budget)
 intro a _ a' _ eq
 obtain ⟨ze,we⟩:=Prod.mk.inj eq
 apply b.repr.injective
 ext i
 have qeq:R a i/r.modulus=R a' i/r.modulus:=
  congrFun (b.equivFun.symm.injective ze) i
 have req:R a i ≡ R a' i [ZMOD r.modulus]:=by
  apply Int.modEq_iff_dvd.mpr
  rw [modulus,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p _ q _ ne
    have hp:p.val.Coprime q.val:=(Nat.coprime_primes p.2 q.2).mpr (mt Subtype.ext ne)
    exact Nat.Coprime.isCoprime (hp.pow _ _)
  · intro p m
    unfold R
    rw [add_sub_add_right_eq_sub, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact congrFun (congrFun we ⟨p,m⟩) i
 apply add_right_cancel (b:=(N:ℤ))
 exact (Int.emod_add_mul_ediv ..).symm.trans
  ((congrArg₂ (· + _ * ·) (show _=_ from req) qeq).trans (Int.emod_add_mul_ediv ..))
end
private lemma log_modulus:
  log r.modulus = ∑ p∈r.pool,r.k*log p:=by
 rw [modulus,Nat.cast_prod,Real.log_prod (fun p _ => by have:=p.2.pos; positivity)]
 simp [Real.log_pow]
variable [IsGalois ℚ K] [Fintype I] {x y:I → A → 𝓞 K}
 (h:r.Valid) (pay : ∀ p∈r.pool,r.α p≤c)
 (pair : ∀ i,r.Pair e X (x i) (y i))
include h pay pair
private lemma digits_pool (P:Finset Nat.Primes) (sub:P⊆r.pool):
  ∃ Y R,Path e X Y R ∧
   (∀ i, ∀ p∈P,(Y.map (Front.residue b (p.val^r.k)∘(y i-x i))).entropy e.val=0) ∧
   let δ:=Fintype.card I*dg K * (∑ p∈P,r.k*log p)-R
   0≤δ∧Fintype.card I*(∑ p∈P,r.gain p)-c*δ≤total Y-total X:=by
 have:=Module.Finite.finite_basis b
 let:=Fintype.ofFinite J
 induction P using Finset.induction_on with
 | empty => exact ⟨_,_, .nil X,by simp,by simp⟩
 | @insert p P hp ih =>
   obtain ⟨Y,_,path,free,nn,gain⟩:=ih ((Finset.subset_insert ..).trans sub)
   have m:=sub (Finset.mem_insert_self ..)
   obtain ⟨_,_,path',free',nn',gain'⟩:=
    digits b (fun i => (pair i).continues path.continues) h m
   refine ⟨_,_,path.join path',fun i q mem => ?_, ?_⟩
   · rcases Finset.mem_insert.mp mem with rfl|mem
     · exact free' i
     · exact (path'.continues.map _).free (free i _ mem)
   rw [Finset.sum_insert hp,Finset.sum_insert hp]
   constructor
   · linear_combination nn+nn'
   · linear_combination gain+gain'+(mul_le_mul_of_nonneg_right (pay p m) nn')
lemma charge
  (xb : ∀ i, ∀ a∈X.values,InCube b N (x i a))
  (yb : ∀ i, ∀ a∈X.values,InCube b M (y i a)):
  ∃ Y R δ,Path e X Y R ∧
   (Y.map (fun a i => y i a-x i a)).entropy e.val=0 ∧
   (∀ i,r.u.Tag Y e (y i)) ∧
   0≤δ ∧
   R+δ≤Fintype.card I*dg K * log (M+N+(r.modulus:ℝ)) ∧
   Fintype.card I*dg K * pSum K (cut K) (r.L.test r.s) r.u.test-c*δ ≤
    total Y-total X:=by
 obtain ⟨Z,R,path,free,nn,gain⟩:=
  digits_pool b h pay pair _ (Finset.Subset.refl _)
 let w a i:=y i a-x i a
 let Y:=reveal e Z w
 have also:(Y.map w).Also e.val:=Z.also_record ..
 have last:=Path.one (e:=e) Z w
 have all:=path.join last
 refine ⟨Y,_,_,all,Stock.entropy_zero_of_also _ also,fun i => ?_,nn, ?_, ?_⟩
 · have lane:(Y.map (y i-x i)).Also e.val:=by
    have lane:=also.map (fun t => t i)
    rw [Stock.map_map] at lane
    exact lane
   rw [← sub_add_cancel (y i) (x i)]
   exact lane.tagged.add ((pair i).incoming.continues all.continues)
 · let Q:=(M+N)/r.modulus+1
   have lo:M+N≤r.modulus*Q:=by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul r.modulus_pos |>.mp (Nat.lt_succ_self _)).le
   have hi:r.modulus*Q≤M+N+r.modulus:=by
    simpa [Q,mul_add] using Nat.mul_div_le (M+N) r.modulus
   have rem:=(Z.entropy_tuple w e.val).trans (Finset.sum_le_sum (fun i _ =>
    remainder b e lo
     (by rw [path.continues.values]; exact yb i)
     (by rw [path.continues.values]; exact xb i) (free i)))
   rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at rem
   have mp:(0:ℝ)<r.modulus:=Nat.cast_pos.mpr r.modulus_pos
   apply le_trans (b:=Fintype.card I*dg K * log (r.modulus*(Q:ℝ))) _
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast hi))
     (mul_nonneg (by positivity) dg_pos.le))
   rw [Real.log_mul mp.ne' (by positivity),log_modulus]
   linear_combination rem
 · rw [mul_assoc, ← r.gain_total]
   exact gain.trans (by gcongr; exact last.link.mono)
end Round
end
section
open NumberField H
open Real (exp log)
variable {K:Type} [Field K] [NumberField K] [Places K]
 {b:Packet.Basis K} {e:Axis}
 {L:Plan K} {S s:Finset ℝ}
 {A I:Type} {N:ℕ}
section
def Slot.Ready (u:Slot K) (e:Axis) (b:Packet.Basis K) (D B:ℝ):Prop:=
 ∀ n:ℕ,0<n →
  ∃ q,Packet.Possible b u.color.toAlgHom ⟨.full e,⟨u.band,u.m⟩,n⟩ q ∧
   dg K * log n-u.ell-D≤q.E ∧
   q.h-(u.μ/dg K)*q.E≤B
omit [Places K] in
def Plan.rate (L:Plan K) (s:Finset ℝ):=
 (∑ t∈s,(L t).μ)/dg K
omit [Places K] in
lemma Plan.rate_nn (L:Plan K) (s):0≤L.rate s:=
 div_nonneg (Finset.sum_nonneg fun _ _ => (Slot.μ_pos _).le) dg_pos.le
omit [Places K] in
lemma Plan.le_rate (L:Plan K) {t} (ht:t∈s):(L t).μ/dg K≤L.rate s:=
 div_le_div_of_nonneg_right (Finset.single_le_sum (f:=fun t => (L t).μ)
  (fun _ _ => (Slot.μ_pos _).le) ht) dg_pos.le
def friction (t:ℝ):=if t=0 then 0 else 3*exp (-2*t)
def Slot.pole (u:Slot K) (c:ℝ):=
 (c-u.μ/dg K)*u.ell
def Slot.excess (u:Slot K) (q:Packet.Quote):=
 q.h-(u.μ/dg K)*q.E
def Slot.error (u:Slot K) (t c D:ℝ):=
 (c-u.μ/dg K)*D+u.μ*(2*t)+c*dg K * friction t
structure Plan.Ready (L:Plan K) (S:Finset ℝ) (e:Axis) (b:Packet.Basis K)
  (D B:ℝ → ℝ):Prop where
 zero:0∈S
 nn : ∀ t∈S,0≤t
 slot : ∀ t∈S,(L t).Ready e b (D t) (B t)
 pair : ∀ t∈S, ∀ t'∈S,t<t' →
  (L t).band.b≤(L t').band.a
 starts : ∀ t∈S,0<t → exp t/2≤(L t).band.a
 pay : ∀ t∈S,0<t →
  2*(L t).m*exp (-t)*log (L t).band.b≤(L 0).μ/dg K
variable {D B:ℝ → ℝ}
lemma Plan.Ready.spaced (h:L.Ready S e b D B):L.Spaced S:=by
 intro t m t' m' ne
 refine Set.disjoint_left.mpr fun r rt rt' => ?_
 rcases lt_or_gt_of_ne ne with lt|gt
 · exact rt'.1.not_ge (rt.2.le.trans (h.pair _ m _ m' lt))
 · exact rt.1.not_ge (rt'.2.le.trans (h.pair _ m' _ m gt))
end
namespace Stream
variable {D B:ℝ → ℝ}
def width (N:ℕ) (t:ℝ) := ⌈N*exp (2*t)⌉₊
private lemma width_zero (N):width N 0=N:=by simp [width]
private lemma width_pos (pos:0<N) (t):0<width N t:=
 Nat.ceil_pos.mpr (by positivity)
private lemma width_log (pos:0<N) (t):log N+2*t≤log (width N t):=by
 have h:=Real.log_le_log (by positivity) (Nat.le_ceil (N*exp (2*t)))
 rwa [Real.log_mul (by positivity) (by positivity),Real.log_exp] at h
private def fee (N:ℕ) (t:ℝ):=log N+2*t+friction t
private lemma fee_zero (N):fee N 0=log N:=by simp [fee,friction]
private lemma le_fee (pos:0<N) {t:ℝ} (tp:0<t) {M:ℕ} (le:M≤N):
  log (N+width N t+(M:ℝ))≤fee N t:=by
 have n:(1:ℝ)≤N:=Nat.one_le_cast.mpr pos
 have fw:0≤friction t:=by rw [friction,ite_eq_right tp.ne']; positivity
 have eq:N*exp (2*t)*friction t=3*N:=by
  rw [friction,ite_eq_right tp.ne',neg_mul,Real.exp_neg]
  field_simp
 calc
  _≤log (N*exp (2*t)*(1+friction t)):=by
   apply Real.log_le_log (by positivity)
   rw [mul_add,mul_one,eq,width]
   linarith only [n,(Nat.cast_le (α:=ℝ)).mpr le,
    Nat.ceil_lt_add_one (show 0≤N*exp (2*t) from by positivity)]
  _≤_:=by
   rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,fee]
   linarith only [Real.log_le_sub_one_of_pos (show 0<1+friction t from by positivity)]
private def round (L:Plan K) (S:Finset ℝ) (t:ℝ):Round K:=
 ⟨L,S.filter (· < t),t⟩
private structure Wide (L:Plan K) (S:Finset ℝ) (N:ℕ):Prop where
 pos:0<N
 enough : ∀ t∈S,(round L S t).modulus≤N
private lemma wide (L:Plan K) (S) : ∃ N,Wide L S N:=
 ⟨S.sup (fun t => (round L S t).modulus)+1,Nat.succ_pos _,
  fun _ m => Nat.le_succ_of_le (Finset.le_sup (f:=fun t => (round L S t).modulus) m)⟩
private structure Bulk (L:Plan K) (S:Finset ℝ) (e:Axis) (b:Packet.Basis K)
  (N:ℕ) (q:ℝ → Packet.Quote)
  (X:Stock K A) (x:ℝ → A → I → 𝓞 K):Prop where
 ready:X.Ready e
 knows {a a'}:(∀ t∈S,x t a=x t a') → a=a'
 tag : ∀ t∈S, ∀ i,(L t).Tag X e (fun a => x t a i)
 cube : ∀ t∈S, ∀ i, ∀ a∈X.values,InCube b (width N t) (x t a i)
 split:X.entropy e.val=Nat.card I * ∑ t∈S,(q t).E
 inputs : ∃ U,X=U.promote e ∧
  ∃ k r,Account k r (Nat.card I*(∑ t∈S,(q t).h)+total U) U
structure Terms (L:Plan K) (S:Finset ℝ)
  (e:Axis) (b:Packet.Basis K) (D B:ℝ → ℝ)
  (N:ℕ) (q:ℝ → Packet.Quote):Prop where
 elev : ∀ t∈S,dg K * log (width N t)-(L t).ell-D t≤(q t).E
 ht : ∀ t∈S,(L t).excess (q t)≤B t
 pos:0<N
 possible : ∀ t∈S,Packet.Possible b (L t).color.toAlgHom
  ⟨.full e,⟨(L t).band,(L t).m⟩,width N t⟩ (q t)
private lemma prepare (h:L.Ready S e b D B) (pos:0<N):
  ∃ q,Terms L S e b D B N q ∧
  ∃ (A I:Type) (_:Fintype I) (_:Nonempty I)
   (X:Stock K A) (x:ℝ → A → I → 𝓞 K),Bulk L S e b N q X x:=by
 have:Nonempty Packet.Quote:=⟨⟨0,0⟩⟩
 choose! q possible elev ht using (fun t m => h.slot t m _ (width_pos pos t))
 refine ⟨q,⟨elev,ht,pos,possible⟩, ?_⟩
 choose pack fits eq using (fun t:S => possible _ t.prop)
 let lane (t:S):=(pack t).Lane
 let I := ∀ t,lane t
 let rep (t:S):=(t':{t' // t'≠t}) → lane t'
 let cut (t:S):I ≃ lane t×rep t:=Equiv.piSplitAt t lane
 let inst t:=Fintype.ofFinite (rep t)
 let Y:=fun z:Sigma rep => (pack z.1).stock
 let X:=(align Y).promote e
 let A:=(z:Sigma rep) → lane z.1 → 𝓞 K
 let xt (t:S) (a:A) (i:I):=a ⟨t,(cut t i).2⟩ (cut t i).1
 let x (t:ℝ):=if m:t∈S then xt ⟨t,m⟩ else 0
 have cont z:(Y z).Continues e (X.map (fun a => a z)):=
  (continues_align ..).trans (((align Y).continues_promote e).map _)
 have bill (f:S → ℝ) (g:ℝ → ℝ)
   (hg : ∀ t,f t/Nat.card (lane t)=g t):
   (∑ z:Sigma rep,f z.1)=Nat.card I*(∑ t∈S,g t):=by
  rw [Fintype.sum_sigma, ← S.sum_attach g, ← Finset.attach_eq_univ,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  rw [← hg t,Nat.card_congr (cut t),Nat.card_prod,Nat.cast_mul,Finset.sum_const,
   Finset.card_univ, ← Nat.card_eq_fintype_card,nsmul_eq_mul]
  have:(0:ℝ)<Nat.card (lane t):=Nat.cast_pos.mpr Nat.card_pos
  field_simp
 refine ⟨A,I,Fintype.ofFinite _,inferInstance,X,x,
  Stock.ready_promote .., ?_, ?_, ?_, ?_, ?_⟩
 · intro a a' eq
   funext ⟨t,r⟩ j
   have eq:=congrFun (eq t t.prop) ((cut t).symm (j,r))
   change (fun w:lane t×rep t => a ⟨t,w.2⟩ w.1=a' ⟨t,w.2⟩ w.1) (j,r)
   rw [← (cut t).apply_symm_apply (j,r)]
   simp only [x,dite_eq_left t.prop] at eq
   exact eq
 · intro t m i
   let u:S:=⟨t,m⟩
   have hi:=((fits u).tagged (cut u i).1).continues (cont ⟨u,(cut u i).2⟩)
   rw [Stock.tagged_map] at hi
   simp only [x,dite_eq_left m]
   exact hi
 · intro t m i a ha
   let u:S:=⟨t,m⟩
   have hz (z):a z∈(Y z).values:=by
    rw [← (cont z).values,Stock.values_map]
    exact ⟨a,ha,rfl⟩
   simp only [x,dite_eq_left m]
   exact (fits u).cube _ (hz ⟨u,(cut u i).2⟩) (cut u i).1
 · unfold X
   rw [Stock.entropy_promote,entropy_align]
   exact bill (fun t => (pack t).stock.entropy e.val) _ (fun t => congrArg Packet.Quote.E (eq t))
 · refine ⟨align Y,rfl, ?_⟩
   rw [← bill (fun t => (pack t).stock.height) (fun t => (q t).h)
    (fun t => congrArg Packet.Quote.h (eq t))]
   exact account_align Y
variable [IsGalois ℚ K] [Fintype I] {X Y:Stock K A}
 {x:ℝ → A → I → 𝓞 K} {q:ℝ → Packet.Quote}
 (h:L.Ready S e b D B) (w:Wide L S N) (bulk:Bulk L S e b N q X x)
private def score (L:Plan K) (s):=dg K * pSum K (cut K) (L.test s) (L.test s)
private def allowance (N:ℕ) (s:Finset ℝ):=(∑ t∈s,fee N t)-log N
include h w bulk in
private lemma accumulate (sub:s⊆S) (zero:0∈s)
  (low : ∀ t∈s, ∀ u∈S,u<t → u∈s):
  ∃ Y R δsum,Path e X Y R ∧
   (∀ t∈s,t≠0 → (Y.map (x 0-x t)).entropy e.val=0) ∧
   (∀ t∈s, ∀ i,(L t).Tag Y e (fun a => x 0 a i)) ∧
   0≤δsum ∧
   R+δsum≤Fintype.card I*dg K * allowance N s ∧
   Fintype.card I*score L s-((L 0).μ/dg K)*δsum≤total Y-total X:=by
 induction s using Finset.induction_on_max with
 | empty => simp at zero
 | insert t s lt ih =>
   have mt:=sub (Finset.mem_insert_self ..)
   have sub':=(Finset.subset_insert t s).trans sub
   rcases Finset.mem_insert.mp zero with rfl|zero
   · have eq:s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun t m => (lt t m).not_ge (h.nn _ (sub' m)))
     subst s
     refine ⟨X,0,0, .nil _,by simp, ?_,le_rfl,by simp [allowance,fee_zero], ?_⟩
     · simpa using bulk.tag 0 mt
     · rw [score,Finset.insert_empty,Plan.test_singleton,Slot.prime_down _ _ _ le_rfl]
       simp
   have prev u (m:u∈S) (hu:u<t):u∈s:=
    (Finset.mem_insert.mp (low t (Finset.mem_insert_self ..) u m hu)).resolve_left hu.ne
   obtain ⟨Y,R,δsum,path,free,tag,nn,allow,gain⟩:=
    ih sub' zero (fun v m u n l => prev u n (l.trans (lt v m)))
   let r:Round K:=⟨L,s,t⟩
   have tp:=lt 0 zero
   have valid:r.Valid:=⟨h.spaced.subset sub',h.starts _ mt tp⟩
   have pay p (m:p∈r.pool):r.α p≤(L 0).μ/dg K:=by
    obtain ⟨_,_,meet⟩:=r.mem_pool.mp m
    exact (mul_le_mul_of_nonneg_left meet.log_le (by positivity)).trans (h.pay _ mt tp)
   have pair i:r.Pair e Y (fun a => x t a i) (fun a => x 0 a i):=
    ⟨(bulk.tag t mt i).continues path.continues,fun u m => tag u m i⟩
   have cube u (m:u∈S) i : ∀ a∈Y.values,InCube b (width N u) (x u a i):=by
    rw [path.continues.values]; exact bulk.cube u m i
   obtain ⟨Z,T,δ,next,tfree,ttag,nn',allow',gain'⟩:=
    Round.charge b valid pay pair (cube t mt) (cube 0 h.zero)
   have ni:t∉s:=fun m => (lt t m).false
   refine ⟨Z,_,_,path.join next, ?_, ?_,add_nonneg nn nn', ?_, ?_⟩
   · intro u m ne
     rcases Finset.mem_insert.mp m with rfl|m
     · exact tfree
     exact (next.continues.map _).free (free u m ne)
   · intro u m i
     rcases Finset.mem_insert.mp m with rfl|m
     · exact ttag i
     exact (tag u m i).continues next.continues
   · have enough:r.modulus≤N:=by
      have eq:S.filter (· < t)=s:=by
       ext
       rw [Finset.mem_filter]
       exact ⟨fun ⟨m,l⟩ => prev _ m l,fun m => ⟨sub' m,lt _ m⟩⟩
      simpa [round,eq] using w.enough t mt
     rw [width_zero] at allow'
     rw [allowance,Finset.sum_insert ni,add_sub_assoc, ← allowance]
     have p:0≤Fintype.card I*dg K:=mul_nonneg (by positivity) dg_pos.le
     linear_combination allow+allow'+(mul_le_mul_of_nonneg_left (le_fee w.pos tp enough) p)
   · rw [score,Plan.prime_insert _ _ ni (fun u m =>
      (L u).band.lt.le.trans (h.pair _ (sub' m) _ mt (lt _ m))),mul_add, ← score]
     linear_combination gain+gain'
private def output (e:Axis) (Y:Stock K A) (f:A → I → 𝓞 K):=
 (Y.map f).promote e
include bulk in
omit [Fintype I] [IsGalois ℚ K] in
private lemma split {R} (path:Path e X Y R)
  (free : ∀ t∈S,t≠0 → (Y.map (x 0-x t)).entropy e.val=0):
  R+(output e Y (x 0)).entropy e.val =
   Nat.card I*(∑ t∈S,(q t).E):=by
 let Z:=reveal e Y (x 0)
 have last:Path e Y Z ((Y.map (x 0)).entropy e.val) := .one ..
 have anchor:(Z.map (x 0)).entropy e.val=0:=
  Stock.entropy_zero_of_also _ (Y.also_record ..)
 let diff (a:A) (t:(S.erase 0:Finset ℝ)):=(x 0-x t) a
 have ds:(Z.map diff).entropy e.val=0:=Z.free_tuple _ _ (fun t =>
  (last.continues.map (x 0-x t)).free
   (free t (Finset.mem_erase.mp t.prop).2 (Finset.mem_erase.mp t.prop).1))
 have h:=Z.entropy_pair (x 0) diff e.val
 rw [anchor,ds,add_zero,Z.entropy_map_eq] at h
 · rw [← bulk.split, ← (path.join last).split bulk.ready,le_antisymm h (Z.entropy_nonneg _), add_zero,output,Stock.entropy_promote]

 · intro a _ a' _ eq
   obtain ⟨same,diff⟩:=Prod.mk.inj eq
   refine bulk.knows (fun t m => ?_)
   rcases eq_or_ne t 0 with rfl|ne
   · exact same
   have eq:x 0 a-x t a=x 0 a'-x t a':=
    congrFun diff ⟨t,Finset.mem_erase.mpr ⟨ne,m⟩⟩
   rwa [same,sub_right_inj] at eq
include h w bulk in
private lemma accounting:
  ∃ R out δ,0≤δ ∧
   R+δ≤Fintype.card I*dg K * allowance N S ∧
   R+out=Fintype.card I*(∑ t∈S,(q t).E) ∧
   L.rate S*out≤Fintype.card I*(∑ t∈S,(q t).h) -
    Fintype.card I*score L S+((L 0).μ/dg K)*δ:=by
 obtain ⟨Y,R,δ,path,free,tag,nn,allow,gain⟩:=
  accumulate h w bulk (Finset.Subset.refl _) h.zero (fun _ _ _ m _ => m)
 let f:=x 0
 let Z:=output e Y f
 refine ⟨R,Z.entropy e.val,δ,nn,allow,
  by rw [← Nat.card_eq_fintype_card]; exact split bulk path free, ?_⟩
 have lower:L.rate S*Z.entropy e.val≤Z.height:=
  Stock.harvest (X:=Z) (e:=e) (x:=fun i a => a i) S (fun _ _ _ _ => id) h.spaced
   (g:=fun t => (L t).color.toAlgHom) (m:=fun t => (L t).m) (fun t m i =>
    ((Stock.tagged_map (X:=Y) f (fun a => a i)).mpr (tag t m i)).continues
     ((Y.map f).continues_promote _))
 obtain ⟨U,eq,k,r,acc⟩:=bulk.inputs
 have toX:Link U X:=eq.symm ▸ link_promote U e
 have toZ:Link Y Z:=(link_map Y f).trans (link_promote ..)
 let Δ:=total Z-total U
 have upper:Z.height≤Fintype.card I*(∑ t∈S,(q t).h)-Δ:=by
  unfold Δ
  rw [sub_sub_eq_add_sub, ← Nat.card_eq_fintype_card]
  exact (((toX.trans path.link).trans toZ).carry acc).close
 have kept:=gain.trans (sub_le_sub toZ.mono toX.mono)
 exact (lower.trans upper).trans (by unfold Δ; linear_combination kept)
include h w bulk in
private lemma compare [Nonempty I]:
  score L S ≤
   (∑ t∈S,(q t).h)-L.rate S*(∑ t∈S,(q t).E) +
    L.rate S*dg K * allowance N S:=by
 obtain ⟨R,out,δ,nn,allow,split,budget⟩:=accounting h w bulk
 apply le_of_mul_le_mul_left _ (show 0<(Fintype.card I:ℝ) by positivity)
 linear_combination budget-L.rate S*split
  + (mul_le_mul_of_nonneg_left allow (L.rate_nn _))
  + (mul_le_mul_of_nonneg_right (L.le_rate h.zero) nn)
omit [IsGalois ℚ K] in
private lemma pointwise (tq:Terms L S e b D B N q) {t} (m:t∈S):
  (q t).h-L.rate S*(q t).E+L.rate S*dg K * fee N t ≤
   (L t).μ*log N +
    (L t).pole (L.rate S)+(L t).excess (q t)+(L t).error t (L.rate S) (D t):=by
 have low:
   dg K * (log N+2*t)-(L t).ell-D t≤(q t).E:=
  (sub_le_sub (sub_le_sub
   (mul_le_mul_of_nonneg_left (width_log tq.pos t) dg_pos.le) le_rfl) le_rfl).trans (tq.elev t m)
 rw [Slot.pole,Slot.excess,Slot.error,fee]
 linear_combination (mul_le_mul_of_nonneg_left low (sub_nonneg.mpr (L.le_rate m)))
  + (log N+2*t)*(div_mul_cancel₀ (L t).μ (dg_pos (K:=K)).ne')
end Stream
open CurveBSD.BSD.P1.Bands.Stream
variable [IsGalois ℚ K] {D B:ℝ → ℝ}
lemma Plan.Ready.bound (h:L.Ready S e b D B):
  ∃ N q,Terms L S e b D B N q ∧
   dg K * pSum K (cut K) (L.test S) (L.test S) ≤
    (∑ t∈S,(L t).pole (L.rate S)) +
    (∑ t∈S,(L t).excess (q t)) +
    ∑ t∈S,(L t).error t (L.rate S) (D t):=by
 obtain ⟨N,w⟩:=wide L S
 obtain ⟨q,tq,A,I,_,_,X,x,bulk⟩:=prepare h w.pos
 refine ⟨N,q,tq, ?_⟩
 apply (Stream.compare h w bulk).trans
 have sum:=Finset.sum_le_sum (fun _ m => pointwise tq m)
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
  ← Finset.mul_sum, ← Finset.sum_mul] at sum
 unfold allowance
 have cancel:L.rate S*dg K=_:=div_mul_cancel₀ _ dg_pos.ne'
 linear_combination sum-log N*cancel
end
section
open H
open Real (exp log)
structure Window where
 t:ℝ
 m:ℕ
 θ:ℝ
 small:θ∈Set.Icc (0:ℝ) (1/100)
 tiny:θ<exp (-5*t)
 pos : 0 < m
 size:m*exp (-t/2)≤2
 profile:(t=0∧m=1∧θ=0)∨3≤t
variable {K:Type} [Field K] [NumberField K]
namespace Window
def anchor:Window:=
 ⟨0,1,0,⟨le_rfl,by norm_num⟩,Real.exp_pos _,Nat.one_pos,by norm_num,
  .inl ⟨rfl,rfl,rfl⟩⟩
variable (w:Window)
def amp:=w.m*exp (-w.t/2)
lemma anchor_amp:anchor.amp=1:=by simp [anchor,amp]
lemma nn:0≤w.t:=by
 rcases w.profile with h|h
 · exact le_of_eq h.1.symm
 · linarith
lemma moving (ht:0<w.t):3≤w.t:=
 w.profile.resolve_left (fun h => ht.ne' h.1)
lemma mpos:0<(w.m:ℝ):=Nat.cast_pos.mpr w.pos
lemma amp_le:w.amp≤2:=w.size
def loss:=if w.t=0 then 0 else exp (-w.t)
def cost:=max 1 w.t*w.amp^2
lemma cost_nn:0≤w.cost:=mul_nonneg (by positivity) (sq_nonneg _)
lemma anchor_cost:anchor.cost=1:=by norm_num [cost,anchor_amp,show anchor.t=0 from rfl]
lemma later_cost (ht:0<w.t):w.cost=w.t*w.amp^2:=by
 rw [cost,max_eq_right (by linarith only [w.moving ht])]
lemma sq_cost:w.amp^2≤w.cost:=
 le_mul_of_one_le_left (sq_nonneg _) (le_max_left ..)
lemma pos_a:0<1-w.θ:=by linarith only [w.small.2]
lemma pos_b:0<3/2+w.θ:=by linarith only [w.small.1]
def band:Band:=
 ⟨exp w.t*(1-w.θ),exp w.t*(3/2+w.θ),
  mul_pos (Real.exp_pos _) w.pos_a,
  mul_lt_mul_of_pos_left (by linarith only [w.small.1]) (Real.exp_pos _)⟩
lemma a:exp w.t*(1/2)≤w.band.a:=
 mul_le_mul_of_nonneg_left (by linarith only [w.small.2]) (Real.exp_pos _).le
lemma b:w.band.b≤exp w.t*2:=
 mul_le_mul_of_nonneg_left (by linarith only [w.small.2]) (Real.exp_pos _).le
lemma anchor_a:anchor.band.a=1:=by simp [anchor,band]
lemma anchor_b:anchor.band.b=3/2:=by simp [anchor,band]
lemma sep (w':Window) (h:w.t+3≤w'.t):w.band.b≤w'.band.a:=by
 calc
  _≤exp w.t*2:=w.b
  _≤exp (w.t+3)*(1/2):=by
   rw [Real.exp_add,mul_assoc]
   exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 3]) (Real.exp_pos _).le
  _≤_:=(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (by norm_num)).trans w'.a
variable (g:Gal(K/ℚ))
def slot:Slot K where
 band:=w.band
 m:=w.m
 color:=g
 start:=by
  rcases w.profile with h|h
  · simp [band,h.1,h.2.2]
  exact (by linarith only [h,Real.add_one_le_exp w.t]:1≤exp w.t*(1/2)).trans w.a
 width:=by
  dsimp [band]
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith only [w.small.2]) (Real.exp_pos _).le
 pos:=w.pos
lemma test:(w.slot g).test=w.amp•unitBand w.θ w.t g:=by
 funext g' x
 have mem:exp x∈w.band.range ↔ x-w.t∈bandSet w.θ:=by
  rw [bandSet,Set.mem_Ioo,Real.log_lt_iff_lt_exp w.pos_a,Real.lt_log_iff_exp_lt w.pos_b,
   Real.exp_sub,lt_div_iff₀' (Real.exp_pos _),div_lt_iff₀' (Real.exp_pos _)]
  rfl
 simp only [Slot.test,Slot.part,slot,unitBand,Pi.smul_apply,smul_eq_mul]
 by_cases e:g'=g
 · subst g'
   rw [Set.indicator_of_mem (Set.mem_singleton _)]
   by_cases m:x-w.t∈bandSet w.θ
   · rw [Set.indicator_of_mem m]
     erw [if_pos (show g=g∧exp x∈w.band.range from ⟨rfl,mem.mpr m⟩)]
     rw [amp,mul_assoc, ← Real.exp_add]
     ring_nf
   · rw [Set.indicator_of_notMem m]
     erw [if_neg (show ¬(g=g∧exp x∈w.band.range) from fun h => m (mem.mp h.2))]
     simp
 · simp [e]
lemma anchor_μ:(anchor.slot g).μ=1/3:=by
 simp only [Slot.μ,slot,Band.mass,anchor_a,anchor_b]
 norm_num [anchor]
lemma ell:(w.slot g).ell≤w.m:=by
 apply mul_le_of_le_one_right w.mpos.le
 refine (Real.log_le_sub_one_of_pos (div_pos w.band.pos_b w.band.pos)).trans ?_
 rw [sub_le_iff_le_add,div_le_iff₀ w.band.pos,one_add_one_eq_two]
 exact (w.slot g).width
lemma μ:(w.slot g).μ≤2*w.amp*exp (-w.t/2):=calc
 _≤w.m*(1/w.band.a):=
  mul_le_mul_of_nonneg_left (by
   dsimp [slot,Band.mass]
   linarith only [one_div_pos.mpr w.band.pos_b]) w.mpos.le
 _≤w.m*(exp w.t*(1/2))⁻¹:=
  mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) w.a |>.trans_eq
   (one_div _)) w.mpos.le
 _=_:=by
  rw [amp,mul_assoc 2,mul_assoc (w.m:ℝ) (exp _), ← Real.exp_add,
   show -w.t/2 + -w.t/2 = -w.t by ring,Real.exp_neg]
  ring
lemma mμ_sq:w.m*(w.slot g).μ≤2*w.amp^2:=
 (mul_le_mul_of_nonneg_left (w.μ g) w.mpos.le).trans (le_of_eq (by rw [amp]; ring))
lemma l2:w.m*((w.slot g).μ/dg K)≤2*w.cost:=by
 rw [← mul_div_assoc]
 exact (div_le_self (mul_pos w.mpos (w.slot g).μ_pos).le one_le_dg).trans
  ((w.mμ_sq g).trans (mul_le_mul_of_nonneg_left w.sq_cost (by norm_num)))
lemma μ_decay:(w.slot g).μ≤4*exp (-w.t/2):=
 (w.μ g).trans (mul_le_mul_of_nonneg_right (by linarith only [w.amp_le]) (Real.exp_pos _).le)
private lemma extra {z t} (hz:0<z) (h:z≤exp t*2):log z≤t+1:=by
 refine (Real.log_le_log hz h).trans ?_
 rw [Real.log_mul (by positivity) (by norm_num),Real.log_exp]
 linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
lemma error {c:ℝ} (hc:c*dg K≤8) (ht:0<w.t):
  (w.slot g).error w.t c w.loss≤80*exp (-w.t/3):=by
 have le:c≤8:=(mul_le_mul_iff_left₀ (dg_pos (K:=K))).mp
  (hc.trans (le_mul_of_one_le_right (by norm_num) one_le_dg))
 have le':c-(w.slot g).μ/dg K≤8:=
  (sub_le_self _ (div_nonneg (w.slot g).μ_pos.le dg_pos.le)).trans le
 have stretch:(w.slot g).μ*(2*w.t)≤48*exp (-w.t/3):=by
  calc
   _≤(4*exp (-w.t/2))*(12*exp (w.t/6)):=
    mul_le_mul (w.μ_decay g) (by linarith only [Real.add_one_le_exp (w.t/6)])
     (by positivity) (by positivity)
   _=_:=by rw [show -w.t/3 = -w.t/2+w.t/6 by ring,Real.exp_add]; ring
 have loss':exp (-w.t)≤exp (-w.t/3):=by gcongr; linarith
 have f:3*exp (-2*w.t)≤3*exp (-w.t/3):=by gcongr; linarith
 rw [Slot.error,friction,loss,ite_eq_right ht.ne',ite_eq_right ht.ne']
 linear_combination (mul_le_mul le' loss' (by positivity) (by norm_num))
  + stretch+(mul_le_mul hc f (by positivity) (by norm_num))
private lemma log_b (ht:0<w.t):log (w.slot g).band.b≤2*w.t:=
 (extra w.band.pos_b w.b).trans (by linarith only [w.moving ht])
lemma pay (ht:1536*dg K≤w.t):
  2*w.m*exp (-w.t)*log (w.slot g).band.b≤(1/3)/dg K:=by
 have d:0<dg K:=dg_pos
 have tp:0<w.t:=by linarith only [d,ht]
 calc
  _≤2*w.m*exp (-w.t)*(2*w.t):=by
   gcongr; exact w.log_b g tp
  _=(2*w.amp)*exp (-w.t/2)*(2*w.t):=by
   rw [amp,show exp (-w.t)=exp (-w.t/2)*exp (-w.t/2) by
    rw [← Real.exp_add,add_halves]]
   ring
  _≤(2*2)*exp (-w.t/2)*(2*w.t):=by gcongr; exact w.amp_le
  _≤_:=by
   rw [neg_div,Real.exp_neg]
   field_simp
   rw [show w.t/2=w.t/4+w.t/4 by ring,Real.exp_add]
   apply le_trans _ (mul_self_le_mul_self (by positivity) (Real.add_one_le_exp (w.t/4)))
   nlinarith only [tp,ht]
def narrow:Window where
 t:=w.t
 m:=w.m
 θ:=0
 small:=⟨le_rfl,by norm_num⟩
 tiny:=Real.exp_pos _
 pos:=w.pos
 size:=w.size
 profile:=w.profile.imp_left (fun h => ⟨h.1,h.2.1,rfl⟩)
lemma narrow_amp:w.narrow.amp=w.amp:=rfl
lemma narrow_test:(w.narrow.slot g).test≤(w.slot g).test:=by
 have a:w.band.a≤w.narrow.band.a:=
  mul_le_mul_of_nonneg_left (sub_le_sub le_rfl w.small.1) (Real.exp_pos _).le
 have b:w.narrow.band.b≤w.band.b:=
  mul_le_mul_of_nonneg_left (add_le_add le_rfl w.small.1) (Real.exp_pos _).le
 intro g' x
 apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
 rw [Nat.cast_le,Slot.part]
 split
 next h =>
  rw [Slot.part,ite_eq_left ⟨h.1,a.trans_lt h.2.1,h.2.2.trans_le b⟩]
  exact le_rfl
 exact Nat.zero_le _
lemma len:w.band.len=log ((3/2+w.θ)/(1-w.θ)):=by
 unfold Band.len; dsimp [band]
 rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']
lemma narrow_ell:
  (w.slot g).ell-(w.narrow.slot g).ell≤w.m*(2*w.θ):=by
 have h:w.band.len-w.narrow.band.len≤2*w.θ:=by
  have a:=w.pos_a
  have b:=w.pos_b
  rw [len,len,show w.narrow.θ=0 from rfl,add_zero,sub_zero,div_one,
   ← Real.log_div (by positivity) (by norm_num)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  field_simp
  nlinarith only [w.small.1,mul_nonneg w.small.1 (sub_nonneg.mpr w.small.2)]
 simpa only [mul_sub] using! mul_le_mul_of_nonneg_left h w.mpos.le
private lemma shrink {a b:ℝ} (ha:1≤a) (hb:a≤b):
  1/a-1/b≤log b-log a:=by
 have ap:=zero_lt_one.trans_le ha
 have bp:=ap.trans_le hb
 calc
  _=(1-a/b)/a:=by field_simp
  _≤1-a/b:=div_le_self (sub_nonneg.mpr ((div_le_one bp).mpr hb)) ha
  _≤_:=by
   have:=Real.log_le_sub_one_of_pos (div_pos ap bp)
   rw [Real.log_div ap.ne' bp.ne'] at this
   linarith only [this]
lemma narrow_μ:(w.slot g).μ-(w.narrow.slot g).μ≤w.m*(2*w.θ):=by
 refine le_trans ?_ (w.narrow_ell g)
 have ha:w.band.a≤w.narrow.band.a:=
  mul_le_mul_of_nonneg_left (sub_le_sub le_rfl w.small.1) (Real.exp_pos _).le
 have hb:w.narrow.band.b≤w.band.b:=
  mul_le_mul_of_nonneg_left (add_le_add le_rfl w.small.1) (Real.exp_pos _).le
 suffices h:w.band.mass-w.narrow.band.mass≤w.band.len-w.narrow.band.len by
  simpa only [mul_sub] using! mul_le_mul_of_nonneg_left h w.mpos.le
 unfold Band.mass Band.len
 have h:1≤w.band.a:=(w.slot g).start
 rw [Real.log_div w.band.pos_b.ne' w.band.pos.ne',
  Real.log_div w.narrow.band.pos_b.ne' w.narrow.band.pos.ne']
 linarith only [shrink h ha,shrink ((h.trans ha).trans w.narrow.band.lt.le) hb]
end Window
end
end CurveBSD.BSD.P1.Bands
section
namespace CurveBSD.BSD.H.Packet.Spin
open NumberField
variable {F K A B L:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {β:Basis K} {g:K →ₐ[ℚ] F} {C:ℕ} {R:ℝ} {v:FPlace F}
variable (w:Spin C R)
structure Tape (β:Basis K) (g:K →ₐ[ℚ] F) (v:FPlace F) (L:Type) where
 Card:Type
 X:Stock F Card
 tape:Card → L → 𝓞 K
 shows:Shows β g (w.target.resize ((w.Q+2)*w.side)) X tape
 multiple {B:Type} {Z:Stock F B} {q:B → Card}:
  X.Yields w.e Z q →
  ∀ (u:Z.QuietPair w.e v) (l), ↑w.M∣tape (q u.a) l-tape (q u.b) l
 recover {B:Type} {Z:Stock F B} {q:B → Card}:
  X.Yields w.e Z q → Z.Agree w.e v (tape∘q) → Z.Agree w.e v q
 pay:w.Payback X v (size L*Module.finrank ℚ K * w.n*w.ticket)
section
variable {w} {I:Type} {D:I → Type} {X : ∀ i,Stock F (D i)} {t:I → ℝ}
private lemma Payback.several (p : ∀ i,w.Payback (X i) v (t i))
  {Z:Stock F B} (r:Z.Ready w.e) (q:B → ∀ i,D i)
  (d : ∀ i,(X i).Yields w.e Z (fun b => q b i))
  (s:Finset I):
  ∃ Y,Z.Yields w.e Y id ∧
   (∀ {A:Type} {U:Stock F A} {f:A → B},Y.Yields w.e U f →
    ∀ i∈s,U.Agree w.e v (fun a => q (f a) i)) ∧
   w.later Y + ∑ i∈s,w.now (X i)≤w.later Z + ∑ i∈s,t i:=by
 classical
 induction s using Finset.induction_on with
 | empty => exact ⟨_,r.self,by simp,by simp⟩
 | @insert i s hi ih =>
   obtain ⟨Y,y,a,c⟩:=ih
   obtain ⟨U,u,b,k⟩:=p i ((d i).trans y)
   refine ⟨U,y.trans u,?_,?_⟩
   · intro _ _ _ h j hj
     rcases Finset.mem_insert.mp hj with rfl|hj
     · exact b h
     · exact a (u.trans h) j hj
   · rw [Finset.sum_insert hi,Finset.sum_insert hi]
     linarith only [c,k]
lemma Payback.aggregate [Fintype I] (p : ∀ i,w.Payback (X i) v (t i)):
  ∃ T:Stock F (∀ i,D i),
   (∀ i,(X i).Yields w.e T (fun a => a i)) ∧
   w.Payback T v (∑ i,t i):=by
 let T:=(Stock.pi X).promote w.e
 have y i:(X i).Yields w.e T (fun a => a i):=
  ⟨(Stock.continues_pi ..).trans ((Stock.continues_promote ..).map _),Stock.ready_promote ..⟩
 refine ⟨T,y,?_⟩
 have low:w.now T ≤ ∑ i,w.now (X i):=by
  simp only [now,Stock.pot,T,Stock.entropy_promote,Stock.entropy_pi,Finset.sum_sub_distrib,
   ← Finset.mul_sum]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
   ((Stock.height_promote ..).trans (Stock.height_pi X)) w.pos.le) le_rfl
 intro B Z q d
 obtain ⟨Y,k,a,c⟩:=several p d.ready q (fun i => (y i).trans d) Finset.univ
 exact ⟨Y,k,fun h u => funext fun i => a h i (Finset.mem_univ _) u,
  (add_le_add le_rfl low).trans c⟩
end
namespace Tape
variable {n:ℕ}
private def digits (x:Fin n → ℤ):ℤ:=
 ∑ i,2^i.val*x i
private lemma succ (x:Fin (n+1) → ℤ):
  digits x=x 0+2*digits (fun i => x i.succ):=by
 simp only [digits,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,
  pow_succ',mul_assoc,← Finset.mul_sum]
private lemma inj (x y:Fin n → Fin 2)
  (h:digits (fun i => (x i).val)=digits (fun i => (y i).val)) : ∀ i,x i=y i:=by
 induction n with
 | zero => exact fun i => i.elim0
 | succ n ih =>
   rw [succ,succ] at h
   exact Fin.cases (by omega) (ih (fun i => x i.succ) (fun i => y i.succ) (by omega))
private lemma sub (x y b c:Fin n → ℤ) (M:ℤ)
  (h : ∀ i,x i-M*b i=y i-M*c i):
  digits x-digits y=M*(digits b-digits c):=by
 rw [digits,digits,digits,digits,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
  Finset.mul_sum]
 exact Finset.sum_congr rfl fun i _ => by linear_combination 2^i.val*h i
private lemma range (x:Fin n → ℤ) (L U:ℝ) (h : ∀ i,L≤x i∧(x i:ℝ)≤U):
  (2^n-1)*L≤digits x∧(digits x:ℝ)≤(2^n-1)*U:=by
 induction n with
 | zero => simp [digits]
 | succ n ih =>
   have t:=ih (fun i => x i.succ) (fun i => h _)
   rw [succ,pow_succ]
   push_cast
   constructor <;> linarith [h 0]
private lemma width (x:Fin w.n → ℤ) (b:Fin w.n → Fin 2)
  (h : ∀ i, |(x i:ℝ)-w.M*(b i).val| ≤ w.M/(w.Q:ℝ)):
  digits x+w.side∈Set.Ico (0:ℤ) ↑((w.Q+2)*w.side):=by
 have mp:=Nat.cast_pos (α:=ℝ) |>.mpr w.M_pos
 have span:2^w.n*w.M≤w.Q*(w.side:ℝ):=by
  rw [M,Q,Spool.side]
  push_cast
  rw [← pow_add, ← pow_add,Nat.mul_add]
  exact pow_le_pow_right₀ (by norm_num) (by have:=w.limit; omega)
 have margin:(2^w.n-1)*(w.M/(w.Q:ℝ))<w.side:=by
  rw [← mul_div_assoc,div_lt_iff₀' w.Qpos]
  linarith only [span,mp]
 have r:=range x (-(w.M/(w.Q:ℝ))) (w.M+w.M/(w.Q:ℝ)) (fun i => by
  have bound:((b i).val:ℝ)≤1:=by exact_mod_cast (show (b i).val≤1 by omega)
  have lb:=mul_nonneg mp.le (Nat.cast_nonneg (b i).val)
  have ub:=mul_le_of_le_one_right mp.le bound
  constructor <;> linarith only [abs_le.mp (h i),lb,ub])
 constructor
 · exact_mod_cast (show (0:ℝ)≤digits x+w.side by linarith only [r,margin])
 · exact_mod_cast (show (digits x:ℝ)+w.side<(w.Q+2)*w.side by
    linarith only [r,margin,span,mp])
private lemma tag_sum {w:Spin C R} {T:Stock F A} (β:Basis K)
  (x:A → Coord K → Fin w.n → ℤ)
  (h : ∀ i j,T.Tagged w.e g w.J w.m (fun a => x a i j)):
  T.Tagged w.e g w.J w.m
   (fun a => β.equivFun.symm (fun i => digits (x a i)+w.side)):=by
 have tag i:T.Tagged w.e g w.J w.m (fun a => digits (x a i)):=
  (Stock.Tagged.sum (S:=Finset.univ) (fun j _ =>
   (h i j).smul (2^j.val))).congr (by intro; simp [digits])
 exact (Stock.Tagged.sum (S:=Finset.univ) (fun i _ =>
  ((tag i).add (.const (w.side:𝓞 K))).smul (β i))).congr (by
   intro; simp [Module.Basis.equivFun_symm_apply,zsmul_eq_mul,mul_comm,add_mul])
private def word (β:Basis K) (x:Coord K → Fin w.n → ℤ):𝓞 K:=
 β.equivFun.symm (fun i => digits (x i)+w.side)
private lemma diff (β:Basis K) (x y:Coord K → Fin w.n → ℤ)
  (b c:Coord K → Fin w.n → Fin 2)
  (h : ∀ i j,x i j-w.M*(b i j).val=y i j-w.M*(c i j).val):
  (w.M:𝓞 K)∣word w β x-word w β y ∧
  (word w β x=word w β y → ∀ i j,b i j=c i j):=by
 have eq i:=sub _ _ _ _ _ (h i)
 constructor
 · refine ⟨β.equivFun.symm (fun i => digits (fun j => (b i j).val) -
     digits (fun j => (c i j).val)),?_⟩
   rw [word,word,← map_sub,← nsmul_eq_mul,← map_nsmul]
   apply congrArg
   funext i
   rw [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul,add_sub_add_right_eq_sub]
   exact eq i
 · intro e i
   apply inj
   have k:digits (x i)=digits (y i):= add_right_cancel (congrFun (β.equivFun.symm.injective e) i)

   exact sub_eq_zero.mp ((mul_eq_zero.mp ((eq i).symm.trans
    (sub_eq_zero.mpr k))).resolve_left (by exact_mod_cast w.M_pos.ne'))
lemma exists_tape (β:Basis K) (g:K →ₐ[ℚ] F) (hv:v.p.val=2)
  (hc:markerCost≤C) (L:Type) [Finite L]:
  Nonempty (w.Tape β g v L):=by
 let:=Fintype.ofFinite L
 let P:=L×Coord K×Fin w.n
 let m (p:P):=(w.marker g hv hc (Nat.zero_le _ |>.trans_lt p.2.2.isLt)).some
 let Card := ∀ p,(m p).Card
 obtain ⟨T,y,pay⟩:=Payback.aggregate (fun p => (m p).pay)
 let x (a:Card) l i j:=(m (l,i,j)).t (a (l,i,j))
 let b (a:Card) l i j:=(m (l,i,j)).bit (a (l,i,j))
 let tape (a:Card) l:=word w β (x a l)
 have info {B} {Z:Stock F B} {q:B → Card} (d:T.Yields w.e Z q)
   (u:Z.QuietPair w.e v) (l):=
  diff w β (x (q u.a) l) (x (q u.b) l) (b (q u.a) l) (b (q u.b) l)
   (fun i j => (m (l,i,j)).quiet ((y (l,i,j)).trans d) u)
 refine ⟨⟨Card,T,tape,?_,fun d u l => (info d u l).1,?_,?_⟩⟩
 · refine ⟨fun _ h => (Finset.notMem_empty _ h).elim,?_,?_⟩
   · intro a ha l i
     change β.equivFun (word w β _) i∈_
     rw [word,LinearEquiv.apply_symm_apply]
     exact width w _ (b a l i) (fun j => (m (l,i,j)).width _ ((y _).mem ha))
   · intro l
     change T.Tagged w.e g w.J (w.m*1) _
     rw [mul_one]
     exact tag_sum β (fun a => x a l)
      (fun i j => (m (l,i,j)).tag.yields (y _))
 · intro B Z q d eq u
   funext p
   exact (m p).recover ((y p).trans d)
    (fun u => (info d u p.1).2 (congrFun (eq u) p.1) p.2.1 p.2.2) u
 · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,P,Fintype.card_prod,
    Fintype.card_fin,card_coord,Nat.cast_mul,← mul_assoc] at pay
   rw [size_card]
   exact pay
end CurveBSD.BSD.H.Packet.Spin.Tape
end
section
namespace CurveBSD.BSD.H.Packet
open NumberField
variable {F K A B L:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {β:Basis K} {g:K →ₐ[ℚ] F} {C:ℕ} {R:ℝ} {v:FPlace F}
lemma exists_fplace (F:Type) [Field F] [NumberField F] [Places F]
  {p:ℕ} (hp:p.Prime):
  ∃ v:FPlace F,v.p.val=p:=by
 obtain ⟨v,hv⟩:=FPlace.below_surjective ℚ F (ratPlace ⟨p,hp⟩)
 exact ⟨v,by rw [← v.p_below ℚ,hv]; rfl⟩
lemma carries {X:Stock F A} {e:Axis} (r:X.Ready e) (x:A → B) (v:FPlace F)
  (recovers : ∀ {Y:Stock F A},X.Yields e Y id →
   Y.Agree e v x → Y.Agree e v id):
  X.entropy e.val=(X.map x).entropy e.val:=by
 have h:=(X.continues_adjoin _ _).yields (X.ready_residual r x)
 have fixed:=recovers h ((X.also_record _ x).yields_agree h.ready.self v)
 have zero:=fixed.exhaust h.ready
 rw [X.entropy_residual r x] at zero
 exact sub_eq_zero.mp zero
lemma Box.tuck (β:Basis K) {n:ℕ} (hn:0<n):
  ∃ w, ∀ x,Box β x (n/4) → InCube β n (x+w):=by
 refine ⟨β.equivFun.symm (fun _ => (n:ℤ)/2),fun x h i => ?_⟩
 have w:4 * |β.equivFun x i| ≤ n:=by
  have h' : |(β.equivFun x i:ℝ)| ≤ n/4:=h i
  exact_mod_cast (le_div_iff₀' (by norm_num)).mp h'
 change β.equivFun _ i∈_
 rw [map_add,LinearEquiv.apply_symm_apply,Pi.add_apply]
 have:=abs_le.mp (le_refl |β.equivFun x i|)
 constructor <;> omega
variable {p s:ℕ}
structure Coil (w:Spool C R p s) (β:Basis K) (g:K →ₐ[ℚ] F) (v:FPlace F) (L:Type) where
 A:Type
 stock:Stock F A
 ready:stock.Ready w.e
 slot:A → Fin w.m×L → 𝓞 K
 out:A → L → 𝓞 K
 inputs:Shows β g w.slot stock slot
 shows:Shows β g w.target stock out
 recover : ∀ {B:Type} {Y:Stock F B} {q:B → A},stock.Yields w.e Y q →
  Y.Agree w.e v (slot∘q) → Y.Agree w.e v q
 decode : ∀ {B:Type} {Y:Stock F B} {q:B → A},stock.Yields w.e Y q →
  (∀ l, ∀ u:Y.QuietPair w.e v,
   (p:𝓞 K)^(w.m*w.v)∣out (q u.a) l-out (q u.b) l) →
  Y.Agree w.e v q
open Gates PrefixGate
namespace Spool
variable (w:Spool C R p s)
private lemma feed (h:1000≤w.N):
  ∃ K,w.J.sub (band w.N w.m K)∧(band w.N 1 K).Inside w.I:=by
 have mp:=w.m_pos
 have mp':(0:ℝ)<w.m:=by positivity
 have np:0<w.N:=by linarith
 have ip:=inv_pos.mpr mp'
 refine ⟨stretch (w.m:ℝ)⁻¹ w.J, ?_, ?_⟩
 · rw [Band.sub,band_a h mp,band_b h mp,stretch_a ip,stretch_b ip]
   rw [← mul_assoc, ← mul_assoc]
   constructor
   · refine mul_le_of_le_one_left w.J.pos.le ?_
     rw [← div_eq_mul_inv]
     exact (div_le_one mp').mpr (sub_le_self _ (by positivity))
   · refine le_mul_of_one_le_left w.J.pos_b.le ?_
     rw [← div_eq_mul_inv]
     exact (one_le_div mp').mpr (by simp [np.le])
 · rw [Band.Inside,band_a h Nat.one_pos,band_b h Nat.one_pos,
    stretch_a ip,stretch_b ip,Nat.cast_one]
   constructor
   · rw [mul_left_comm,lt_inv_mul_iff₀ mp']
     exact w.left
   · rw [mul_left_comm,inv_mul_lt_iff₀ mp']
     exact w.right
private lemma fits (h:1≤w.N) (hc:prefixCost+2≤C):
  p^(w.m*w.v)*w.N^(w.m*(prefixCost+2))≤w.side/4:=by
 rw [side,Nat.cast_pow,Nat.mul_add _ w.v,pow_add,mul_div_assoc]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 rw [mul_comm w.m,mul_comm w.m,pow_mul,pow_mul,le_div_iff₀' (by norm_num)]
 have np:0<w.N:=by linarith
 calc
  _≤(4:ℝ)^w.m*(w.N^C)^w.m:=by
   apply mul_le_mul _ _ (by positivity) (by positivity)
   · exact le_self_pow₀ (by norm_num) w.m_pos.ne'
   · gcongr
  _≤_:=by
   rw [← mul_pow]
   exact pow_le_pow_left₀ (by positivity) w.width _
lemma coil [Finite L] (hc:prefixCost+2≤C)
  (gr:Grain β R) (hv:v.p.val=p)
  {X:Stock F (L → 𝓞 K)} (hx:Fits β g w.slot X):
  ∃ c:Coil w β g v L,
   c.stock.height≤w.m*X.height ∧
   w.m*X.entropy w.e.val≤c.stock.entropy w.e.val+size L*(w.m/w.N):=by
 let:=Fintype.ofFinite L
 let U:=Stock.pi (fun _:Fin w.m => X)
 let T:=U.promote w.e
 have cont (i:Fin w.m):X.Continues w.e (T.map fun a => a i):=
  (Stock.continues_pi (fun _ => X) i w.e).trans ((U.continues_promote _).map _)
 have inputs:Shows β g w.slot T (fun a (il:Fin w.m×L) => a il.1 il.2):=
  Shows.stack (fun i => hx.shows.pull (cont i))
 have large:1000≤w.N:=by linarith [w.base,Real.one_le_exp gr.pos.le]
 obtain ⟨K',cover,feed⟩:=w.feed large
 have paid:prefixCost≤w.N:=
  (Nat.cast_le.mpr (by omega:prefixCost≤C)).trans w.cost
 have r:T.Ready w.e:=U.ready_promote _
 obtain ⟨B,Y,f,y,up,box,tag,val⟩:=
  Stock.unlock (x:=fun l i (a:Fin w.m → L → 𝓞 K) => a i l) r gr w.prime w.power hv w.base paid w.ternary
   (fun l i _ ha => inputs.cube _ ha (i,l)) cover feed (fun l i => inputs.tag (i,l))
 obtain ⟨z,hz⟩:=Box.tuck β w.side_pos
 refine ⟨{
  A:=B
  stock:=Y
  ready:=up.ready
  slot a il:=f a il.1 il.2
  out a l:=y l a+z
  inputs:=inputs.pull up.cont
  shows:={
   free:=fun _ h => (Finset.notMem_empty _ h).elim
   cube a _ l:=hz _ ((box l a).mono (w.fits (by linarith) hc))
   tag l:=(tag l).add (.const z)
  }
  recover := ?_
  decode := ?_
 }, ?_, ?_⟩
 · intro D Z q k h
   apply up.recover k
   intro u
   exact funext fun i => funext fun l => congrFun (h u) (i,l)
 · intro D Z q k h
   apply up.recover k
   intro u
   funext i l
   exact val k l (fun u => by simpa using h l u) i u
 · apply up.height.trans
   apply (U.height_promote _).trans
   simpa using Stock.height_pi (fun _:Fin w.m => X)
 · rw [size_card]
   have step:=up.entropy
   have eq:T.entropy w.e.val=w.m*X.entropy w.e.val:=by
    simp [T,U,Stock.entropy_promote,Stock.entropy_pi]
   exact eq.symm.trans_le step
lemma raise (hc:prefixCost+2≤C) (gr:Grain β R) {q}
  (hq:Possible β g w.slot q):
  ∃ t,Possible β g w.target t ∧
   t.h≤w.m*q.h∧w.m*q.E-w.m/w.N≤t.E:=by
 obtain ⟨slot,hx,rfl⟩:=hq
 obtain ⟨v,hv⟩:=exists_fplace F (PrimeChoice.prime w.prime)
 obtain ⟨c,hc,ec⟩:=w.coil hc gr hv hx
 obtain ⟨t,ht,eq,hh⟩:=c.shows.possible
 have all:=carries c.ready c.out v (fun via asc => c.decode via (fun l u => by
  have e:c.out u.a l=c.out u.b l:=congrFun (asc u) l
  simp [e]))
 change _=(c.stock.map _).entropy w.e.val at eq
 rw [← all] at eq
 refine ⟨t,ht,le_of_mul_le_mul_left ?_ (size_pos slot.Lane),
  le_of_mul_le_mul_left ?_ (size_pos slot.Lane)⟩
 · rw [mul_left_comm (size _),size_mul_h]
   exact hh.trans hc
 · rw [mul_sub,mul_left_comm,size_mul_E,eq,sub_le_iff_le_add]
   exact ec
end CurveBSD.BSD.H.Packet.Spool
end
section
namespace CurveBSD.BSD.H.Packet
lemma Sector.mass (s:Sector):SectorMass s.axis s.dirs s.share:=by
 intro I
 have eq:{q | horizontal s.axis q∈I.range ∧ ∀ d∈s.dirs,pitch d q≤0} =
   s.region∩horizontal s.axis ⁻¹' I.range:=by
  ext q
  exact ⟨fun h => ⟨⟨I.pos.trans h.1.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
 rw [eq,s.share_formula,mul_comm]
open NumberField
variable {F K A B L:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
 {b:Basis K} {g:K →ₐ[ℚ] F} {r:Request}
namespace Possible
variable {q:Quote}
lemma E_nonneg (h:Possible b g r q):0≤q.E:=by
 obtain ⟨p,_,rfl⟩:=h
 exact div_nonneg (p.stock.entropy_nonneg _) (Nat.cast_nonneg _)
lemma E_le (h:Possible b g r q) (hn:0<r.side):
  q.E≤r.sector.share*((Module.finrank ℚ K:ℝ)*r.width):=by
 obtain ⟨p,hp,rfl⟩:=h
 apply (div_le_iff₀' (size_pos p.Lane)).2
 exact Stock.sector_cube (x:=fun i a => a i) g (fun _ _ _ _ h => h)
  hp.free (fun i a ha => hp.cube a ha i) r.sector.mass hn
lemma D_nonneg (h:Possible b g r q) (hr:r.Regular):
  0≤r.D (Module.finrank ℚ K) q:=by
 obtain ⟨p,hp,rfl⟩:=h
 obtain ⟨hn,k,hk,hd,hle⟩:=hr
 apply sub_nonneg.mpr
 apply (div_le_iff₀' (size_pos p.Lane)).2
 exact Stock.sector_cap (x:=fun i a => a i) (p:=⟨k,hk⟩) (fun _ _ _ _ h => h)
  hp.free (fun i a ha => hp.cube a ha i) hp.tagged r.sector.mass hn hd hle
lemma restamp (h:Possible b g r q) {s:Stamp} (hs:s.Sub r.stamp):
  Possible b g {r with stamp:=s} q:=by
 obtain ⟨p,hp,rfl⟩:=h
 exact ⟨p,⟨hp.ready,hp.free,hp.cube,
  fun i => ((hp.tagged i).order hs.2).narrow hs.1.1 hs.1.2⟩,rfl⟩
lemma enlarge (h:Possible b g r q) {N} (hN:r.side≤N):
  Possible b g (r.resize N) q:=by
 obtain ⟨p,hp,rfl⟩:=h
 exact ⟨p,⟨hp.ready,hp.free,fun a ha i => (hp.cube a ha i).mono hN,hp.tagged⟩,rfl⟩
lemma restrict_wide (h:Possible b g r q) {s:Sector} (he:s.axis=r.sector.axis)
  (hdirs : ∀ v∈s.dirs,v≠0 → v∈r.sector.dirs):
  Possible b g {r with sector:=s} q:=by
 rcases s with ⟨e,T⟩
 change e=_ at he
 subst e
 obtain ⟨p,hp,rfl⟩:=h
 refine ⟨p,⟨hp.ready, ?_,hp.cube,hp.tagged⟩,rfl⟩
 intro v hv
 by_cases z:v=0
 · exact z.symm ▸ p.stock.entropy_zero
 exact hp.free v (hdirs v hv z)
lemma h_nonneg (h:Possible b g r q):0≤q.h:=by
 obtain ⟨p,_,rfl⟩:=h
 exact div_nonneg p.stock.height_nonneg (Nat.cast_nonneg _)
lemma zero (r:Request) (h:0<r.side):Possible b g r ⟨0,0⟩:=by
 let X:=Stock.full F Unit
 let x (_ _:Unit):𝓞 K:=0
 have free d:(X.map x).entropy d=0:=X.free_mapped (X.entropy_eq_zero _) _
 have k:Shows b g r X x:=
  ⟨fun d _ => free d,fun _ _ _ => InCube.zero _ _ h,fun _ => .const _⟩
 obtain ⟨q,hq,hE,hH⟩:=k.possible
 have:size Unit=1:=by simp [size]
 rw [free,this,one_mul] at hE
 rw [this,one_mul,show X.height=0 from Stock.height_full] at hH
 have z:q=⟨0,0⟩:=Quote.ext hE (hH.antisymm hq.h_nonneg)
 exact z ▸ hq
private lemma show_cut {X:Stock F A} {x:A → L → 𝓞 K} {v}
  (h:Shows b g r X x) (hv:X.entropy v=0):
  Shows b g (r.cut v) X x:=by
 refine ⟨?_,h.cube,h.tag⟩
 intro d hd
 rcases (Sector.mem_dirs_cut _ _ _).mp hd with rfl | hd
 · exact X.free_mapped hv _
 · exact h.free _ hd
lemma cut (h:Possible b g r q) (v) {ε:ℝ} (hε:0<ε):
  ∃ q₁ q₂,Possible b g (r.cut v) q₁∧Possible b g (r.cut (-v)) q₂ ∧
   q₁.E+q₂.E=q.E∧q₁.h+q₂.h≤q.h+ε:=by
 obtain ⟨p,hp,rfl⟩:=h
 obtain ⟨Y,I,_,_,Z,_,_,c,c',hv,hv',hE,hH⟩:=
  p.stock.cut r.sector.axis v (mul_pos (size_pos p.Lane) hε)
 obtain ⟨q₁,h₁,hE₁,hH₁⟩:=(show_cut (hp.shows.continues c) hv).possible
 obtain ⟨q₂,h₂,hE₂,hH₂⟩:=Shows.replicas Z
  (fun i => show_cut (hp.shows.via (c' i)) hv')
 rw [size_card (L:=I)] at hE₂ hH₂
 refine ⟨_,_,h₁,h₂,mul_left_cancel₀ (size_pos p.Lane).ne' ?_,
  (mul_le_mul_iff_right₀ (size_pos p.Lane)).mp ?_⟩
 · rw [mul_add,hE₁,hE₂,size_mul_E]
   exact hE
 · rw [mul_add,mul_add,size_mul_h]
   exact (add_le_add hH₁ hH₂).trans hH
end CurveBSD.BSD.H.Packet.Possible
end
section
namespace CurveBSD.BSD.H.Packet
open NumberField
variable {F K A B L:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
 {b:Basis K} {g:K →ₐ[ℚ] F} {r:Request}
namespace Carry
def acc (d:ℕ) {k:ℕ} (x:Fin k → 𝓞 K):ℕ → 𝓞 K
 | 0 => 0
 | i+1 => d•acc d x i+if h:i<k then x ⟨i,h⟩ else 0
def quo (b:Basis K) (d:ℕ) (z:𝓞 K):=
 b.equivFun.symm (fun j => b.repr z j/d)
def digit (b:Basis K) (d:ℕ) {k:ℕ} (x:Fin k → 𝓞 K) (i:ℕ):=
 (quo b d)^[k-i] (acc d x k)-acc d x i
variable {d N n k:ℕ} {x:Fin k → 𝓞 K}
@[simp] lemma digit_last:digit b d x k=0:=by simp [digit]
lemma repr_quo (z) (j):
  b.repr (quo b d z) j=b.repr z j/d:=by
 change b.equivFun _ _=_
 rw [quo,b.equivFun.apply_symm_apply]
lemma repr_digit (hd:0<d) {i} (h:i<k) (j):
  b.repr (digit b d x i) j =
   (b.repr (digit b d x (i+1)) j+b.repr (x ⟨i,h⟩) j)/d:=by
 have eq:(quo b d)^[k-(i+1)] (acc d x k) =
   digit b d x (i+1)+x ⟨i,h⟩+d•acc d x i:=by
  rw [digit,acc,dite_eq_left h]
  abel
 rw [digit,show k-i=k-(i+1)+1 by omega,Function.iterate_succ_apply',eq]
 simp only [map_sub,Finsupp.sub_apply,repr_quo,map_add,Finsupp.add_apply,
  map_nsmul,Finsupp.smul_apply]
 rw [nsmul_eq_mul,Int.add_mul_ediv_left _ _ (by positivity),add_sub_cancel_right]
lemma cube_digit (hd:0<d) (hn:0<n) (hN:N+n≤d*n)
  (hx : ∀ i,InCube b N (x i)) {i} (hi:i≤k):
  InCube b n (digit b d x i):=by
 induction hi using Nat.decreasingInduction with
 | self => rw [digit_last]; exact InCube.zero _ _ hn
 | of_succ i hi ih =>
   intro j
   rw [repr_digit hd hi]
   constructor
   · exact Int.ediv_nonneg (add_nonneg (ih j).1 (hx _ _).1) (by omega)
   · apply (Int.ediv_lt_iff_lt_mul (by positivity)).2
     have hz:(N:ℤ)+n≤(d:ℤ)*n:=by exact_mod_cast hN
     linarith [(ih j).2,(hx ⟨i,hi⟩ j).2]
lemma cube_acc (hn:0<n) (hN:N+n≤d*n)
  (hx : ∀ i,InCube b N (x i)):
  InCube b (d^k*n) (acc d x k):=by
 intro j
 have aux (i:ℕ) (hi:i≤k):b.repr (acc d x i) j ∈
   Set.Icc 0 ((d:ℤ)^i*n-n):=by
  induction i with
  | zero => simp [acc]
  | succ i ih =>
    obtain ⟨lo,up⟩:=ih (by omega)
    rw [acc,dite_eq_left (show i<k from hi),map_add,map_nsmul,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg (by omega) lo) (hx _ _).1, ?_⟩
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left up (by omega)) (hx _ _).2.le)
    have hz:(N:ℤ)+n≤(d:ℤ)*n:=by exact_mod_cast hN
    rw [pow_succ]
    linarith
 obtain ⟨lo,up⟩:=aux _ le_rfl
 refine ⟨lo,up.trans_lt ?_⟩
 push_cast
 omega
lemma separate {y:Fin k → 𝓞 K}
  (eq:acc d x k=acc d y k)
  (he : ∀ i,i<k → digit b d x i=digit b d y i):
  x=y:=by
 have h (i) (hi:i≤k):acc d x i=acc d y i:=by
  rcases hi.eq_or_lt with rfl|hi
  · exact eq
  · simpa only [digit,eq,sub_right_inj] using he i hi
 funext i
 simpa only [acc,dite_eq_left i.isLt,h _ i.isLt.le,add_right_inj] using h _ i.isLt
lemma tag_acc {X:Stock F A} {e I m} {x:A → Fin k → 𝓞 K}
  (hx : ∀ j,X.Tagged e g I m (fun a => x a j)) (i):
  X.Tagged e g I m (fun a => acc d (x a) i):=by
 induction i with
 | zero => exact .const _
 | succ i ih =>
   simp only [acc,nsmul_eq_mul]
   by_cases hi:i<k
   · simp only [dite_eq_left hi]
     exact (ih.smul d).add (hx ⟨i,hi⟩)
   · simp only [dite_eq_right hi,add_zero]
     exact ih.smul d
def total (d:ℕ) (a:(Fin k → L → 𝓞 K)):=fun i => acc d (fun j => a j i) k
def carries (b:Basis K) (d:ℕ) (a:(Fin k → L → 𝓞 K)) (p:Fin k×L):=
 digit b d (fun j => a j p.2) p.1.val
lemma separate':Function.Injective (fun a:(Fin k → L → 𝓞 K) => (carries b d a,total d a)):=by
 intro a a' h
 obtain ⟨hc,ht⟩:=Prod.mk.inj h
 funext j i
 have eq:(fun j => a j i)=(fun j => a' j i):=
  separate (b:=b) (congrFun ht i) (fun j hj => congrFun hc (⟨j,hj⟩,i))
 exact congrFun eq j
variable {X:Stock F (Fin k → L → 𝓞 K)}
variable (hd:0<d) (hn:0<n) (hN:r.side+n≤d*n)
variable (h : ∀ j,Shows b g r X (fun a => a j))
include h
lemma free (v) (hv:v∈r.sector.dirs):X.entropy v=0:=
 X.free_tuple id v (fun j => (h j).free v hv)
include hn hN
lemma shows_total:Shows b g (r.resize (d^k*n)) X (total d) where
 free v hv:=X.free_mapped (free h v hv) _
 cube a ha i:=cube_acc hn hN (fun j => (h j).cube a ha i)
 tag i:=tag_acc (fun j => (h j).tag i) k
include hd
lemma shows_carries
  (hRecall:(X.map (total d)).Also r.sector.axis.val):
  Shows b g (r.resize n) X (carries b d) where
 free v hv:=X.free_mapped (free h v hv) _
 cube a ha p:=cube_digit hd hn hN (fun j => (h j).cube a ha _) p.1.isLt.le
 tag p:=(tagged_revealed hRecall (fun z => (quo b d)^[k-p.1.val] (z p.2))).sub
  (tag_acc (fun j => (h j).tag p.2) p.1.val)
end Carry
namespace Possible
private lemma split_width {d n k:ℕ} {q}
  (hd:0<d) (hn:0<n) (hN:r.side+n≤d*n) (hk:0<k)
  (hq:Possible b g r q) {ε:ℝ} (hε:0<ε):
  ∃ p s,Possible b g (r.resize n) p∧Possible b g (r.resize (d^k*n)) s ∧
   k*p.E+s.E=k*q.E∧k*p.h+s.h≤k*q.h+ε:=by
 have:NeZero k:=⟨hk.ne'⟩
 obtain ⟨Y,hY,rfl⟩:=hq
 let e:=r.sector.axis
 let U:=Stock.pi (fun _:Fin k => Y.stock)
 let V:=U.promote e
 have hv (j):Shows b g r V (fun a => a j):=
  (hY.shows.via (Stock.continues_pi (fun _ => Y.stock) j e)).continues (U.continues_promote e)
 obtain ⟨s,Z,hs,_,c,hRecall,_,he,hh⟩:=
  (Carry.shows_total hn hN hv).reveal (U.ready_promote e) (mul_pos (size_pos Y.Lane) hε)
 obtain ⟨p,hp,hE,hH⟩:=
  (Carry.shows_carries hd hn hN (fun j => (hv j).continues c) hRecall).possible
 rw [size_prod,size_card (L:=Fin k),Fintype.card_fin] at hE hH
 have hE:=hE.trans (entropy_with_free Z _
  (Stock.entropy_zero_of_also _ hRecall) Carry.separate'.injOn)
 refine ⟨p,s,hp,hs,mul_left_cancel₀ (size_pos Y.Lane).ne' ?_,
  (mul_le_mul_iff_right₀ (size_pos Y.Lane)).mp ?_⟩
 · rw [mul_add,mul_left_comm _ (k:ℝ), ← mul_assoc,hE]
   refine he.trans ?_
   change V.entropy e.val=_
   rw [mul_left_comm (size _) (k:ℝ),size_mul_E]
   simp [V,U,e,Stock.entropy_promote,Stock.entropy_pi]
 · rw [mul_add,mul_left_comm _ (k:ℝ), ← mul_assoc]
   refine (add_le_add hH le_rfl).trans (hh.trans ?_)
   rw [mul_add,mul_left_comm (size _) (k:ℝ),size_mul_h]
   refine add_le_add ((U.height_promote e).trans ((Stock.height_pi _).trans ?_)) le_rfl
   simp
lemma descend
  (pos : ∀ r q,Possible b g r q → 0≤r.X (Module.finrank ℚ K:ℝ) q)
  {q} (h:Possible b g r q) {d n:ℕ} (hd:2≤d)
  (hr:0<r.side) (hn:r.side≤(d-1)*n)
  {ε:ℝ} (hε:0<ε):
  ∃ p,Possible b g (r.resize n) p ∧
   (r.resize n).X (Module.finrank ℚ K:ℝ) p≤r.X (Module.finrank ℚ K:ℝ) q+ε ∧
   q.E≤p.E+r.sector.share*((Module.finrank ℚ K:ℝ)*Real.log d)+ε:=by
 obtain ⟨k,hk⟩:=exists_nat_gt (max 0 (r.sector.share*((Module.finrank ℚ K:ℝ)*Real.log n)/ε))
 rw [max_lt_iff,div_lt_iff₀ hε] at hk
 have npos:=Nat.pos_of_mul_pos_left (hr.trans_le hn)
 have dpos:0<d:=by omega
 have bound:r.side+n≤d*n:=by
  calc
   _≤(d-1)*n+n:=by gcongr
   _=_:=by rw [← add_one_mul,Nat.sub_add_cancel (show 1≤d from dpos)]
 obtain ⟨p,s,hp,hs,hE,hH⟩:=
  split_width dpos npos bound (Nat.cast_pos.mp hk.1) h (mul_pos hk.1 hε)
 refine ⟨p,hp,(mul_le_mul_iff_right₀ hk.1).mp ?_,(mul_le_mul_iff_right₀ hk.1).mp ?_⟩
 · have x:=pos _ _ hs
   change 0≤r.X (Module.finrank ℚ K:ℝ) s at x
   change _*r.X (Module.finrank ℚ K:ℝ) p≤_
   unfold Request.X at x ⊢
   linear_combination hH-(r.stamp.mass/(Module.finrank ℚ K:ℝ))*hE+x
 · have le:=hs.E_le (show 0<d^k*n from by positivity)
   change s.E≤r.sector.share*((Module.finrank ℚ K:ℝ)*Real.log (d^k*n:ℕ)) at le
   rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at le
   linear_combination le-hE+hk.2.le
end CurveBSD.BSD.H.Packet.Possible
end
namespace CurveBSD.BSD.H.Packet
section
variable {F K:Type} [Field F] [NumberField F] [Places F] [IsGalois ℚ F]
 [Field K] [NumberField K]
lemma Possible.X_nonneg {b:Basis K} {g:K →ₐ[ℚ] F} {r q} (h:Possible b g r q):
  0≤r.X (Module.finrank ℚ K) q:=by
 obtain ⟨p,hp,rfl⟩:=h
 have hh:=Stock.harvest_band (X:=p.stock) (x:=fun l a => a l)
  (fun _ _ _ _ t => t) hp.tagged
 simp only [Request.X,Stamp.mass,val,sub_nonneg]
 exact (mul_div_assoc ..).symm.trans_le (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _))
def market (b:Basis K) (g:K →ₐ[ℚ] F):Surface where
 d:=Module.finrank ℚ K
 feasible:=Possible b g
 one_le_d:=by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K))
 zero:=by exact Possible.zero
 E_nonneg:=by exact Possible.E_nonneg
 E_le:=by exact Possible.E_le
 X_nonneg:=by exact Possible.X_nonneg
 D_nonneg:=by exact Possible.D_nonneg
 restamp:=by exact Possible.restamp
 enlarge:=by exact Possible.enlarge
 restrict_wide:=by exact Possible.restrict_wide
 cut:=by exact Possible.cut
 merge_cut:=by exact Possible.merge_cut
 descend:=by exact Possible.descend (fun _ _ => Possible.X_nonneg)
 merge_band:=by exact Possible.merge_band
 turn:=by exact Possible.turn
open NumberField
lemma cross_market (b b':Basis K) (g:K →ₐ[ℚ] F):
  ∃ c:ℕ,0<c ∧ ∀ {r q},(market b g).feasible r q → 0<r.side →
   ∃ q',(market b' g).feasible (r.resize (c*r.side)) q'∧q'.E=q.E∧q'.h≤q.h:=by
 obtain ⟨C,hC⟩:=InCube.bound b b'.equivFun.toLinearMap.toAddMonoidHom
 refine ⟨2*C.toNat+1,by omega,?_⟩
 rintro r q ⟨p,hp,rfl⟩ hr
 let w:=b'.equivFun.symm (fun _ => C.toNat*(r.side:ℤ))
 let f (a:p.Lane → 𝓞 K):=a+(fun _ => w)
 have s:Shows b' g (r.resize ((2*C.toNat+1)*r.side)) p.stock f:={
  free d hd:=p.stock.free_mapped (hp.free d hd) f
  tag i:=(hp.tagged i).add (.const w)
  cube a ha i j:=by
   change b'.equivFun (a i+b'.equivFun.symm _) j∈Set.Ico 0
    (((2*C.toNat+1)*r.side:ℕ):ℤ)
   rw [map_add,LinearEquiv.apply_symm_apply,Pi.add_apply]
   have h : |b'.equivFun (a i) j| ≤ C*r.side:=hC _ _ (hp.cube a ha i) j
   rw [abs_le] at h
   push_cast
   have hs:(0:ℤ)<r.side:=by exact_mod_cast hr
   have hs':=mul_le_mul_of_nonneg_right (show C≤C.toNat by omega) hs.le
   constructor <;> linarith only [h,hs,hs']
 }
 have inj:Set.InjOn f p.stock.values:=fun _ _ _ _ h => add_right_cancel h
 obtain ⟨q,hq,hE,hH⟩:=s.possible
 rw [p.stock.entropy_map_eq _ inj] at hE
 refine ⟨q,hq,mul_left_cancel₀ (size_pos p.Lane).ne' ?_,
  le_of_mul_le_mul_left ?_ (size_pos p.Lane)⟩
 · rw [size_mul_E]; exact hE
 · rw [size_mul_h]; exact hH
end
section
open NumberField
variable {F K A B L:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {β:Basis K} {g:K →ₐ[ℚ] F} {C:ℕ} {R:ℝ} {v:FPlace F}
private lemma Shows.sell [Finite L] [Nonempty L]
  {r:Request} {X:Stock F A} {x:A → L → 𝓞 K} (h:Shows β g r X x)
  (ready:X.Ready r.sector.axis) {a ε:ℝ} (ha:0<a) (he:0<ε) (p:ℝ):
  ∃ q Y,Possible β g r q∧X.Yields r.sector.axis Y id ∧
   (Y.map x).Also r.sector.axis.val ∧
   size L*Φ a p q+Y.pot r.sector.axis a p≤X.pot r.sector.axis a p+ε:=by
 obtain ⟨q,Y,b,r,c,f,-,en,ht⟩:=h.reveal ready (div_pos he ha)
 refine ⟨q,Y,b,c.yields r,f,?_⟩
 have s:=mul_le_mul_of_nonneg_left ht ha.le
 rw [mul_add _ X.height,mul_div_cancel₀ _ ha.ne'] at s
 unfold Stock.pot Φ
 linear_combination s-p*en
namespace Spin
variable (w:Spin C R)
private lemma joint (X:Stock F A) (Y:Stock F B):
  ∃ Z:Stock F (A×B),X.Yields w.e Z Prod.fst∧Y.Yields w.e Z Prod.snd ∧
   w.now Z≤w.now X+w.now Y:=by
 let T:=X.prod Y
 have d:=T.continues_promote w.e
 have r:=T.ready_promote w.e
 refine ⟨_,⟨(X.continues_prod_left ..).trans (d.map _),r⟩,
  ⟨(X.continues_prod_right ..).trans (d.map _),r⟩,?_⟩
 unfold now Stock.pot T
 rw [Stock.entropy_promote,Stock.entropy_prod]
 linear_combination mul_le_mul_of_nonneg_left
  ((T.height_promote w.e).trans (X.height_prod Y)) w.pos.le
private lemma shift (X:Stock F A) (Y:Stock F B)
  (h:Y.entropy w.e.val≤X.entropy w.e.val):
  w.now X-w.now Y≤w.later X-w.later Y:=by
 unfold now later Stock.pot
 linear_combination mul_le_mul_of_nonneg_left h (sub_nonneg.mpr w.prices.2)
variable {w} (c:Coil w.toSpool β g v L) (t:w.Tape β g v L)
 {X:Stock F (L → 𝓞 K)}
private def sum (a:((L → 𝓞 K)×c.A×t.Card)):L → 𝓞 K:=a.1+c.out a.2.1+t.tape a.2.2
private def slotOut (a:((L → 𝓞 K)×c.A×t.Card)):=c.slot a.2.1
private structure Linked (X:Stock F (L → 𝓞 K)) (Y:Stock F ((L → 𝓞 K)×c.A×t.Card)):Prop where
 prior:X.Yields w.e Y Prod.fst
 coil:c.stock.Yields w.e Y (fun a => a.2.1)
 tape:t.X.Yields w.e Y (fun a => a.2.2)
variable {c t} {Y:Stock F ((L → 𝓞 K)×c.A×t.Card)}
namespace Linked
variable (h:Linked c t X Y)
include h
private lemma yields {Z} (d:Y.Yields w.e Z id):Linked c t X Z:=
 ⟨h.prior.trans d,h.coil.trans d,h.tape.trans d⟩
private lemma shows (fit:Fits β g w.target X):
  Shows β g w.enlarged Y (sum c t):=by
 have p:=fit.shows.pull h.prior.cont
 have q:=c.shows.pull h.coil.cont
 have r:=t.shows.pull h.tape.cont
 refine ⟨fun _ m => (Finset.notMem_empty _ m).elim,?_,fun l =>
  ((p.tag l).add (q.tag l)).add (r.tag l)⟩
 intro a ha l i
 have x:=p.cube a ha l i
 have y:=q.cube a ha l i
 have z:=r.cube a ha l i
 simp only [Function.comp_apply,id_eq,enlarged,Spool.target,Request.resize,
  sum,Pi.add_apply,map_add,Finsupp.add_apply,Set.mem_Ico] at x y z ⊢
 have n:w.side+w.side+(w.Q+2)*w.side≤(w.Q+10)*w.side:=by
  rw [Nat.add_mul,Nat.add_mul]
  omega
 constructor <;> omega
private lemma decode (total:Y.Agree w.e v (sum c t)) (prior:Y.Agree w.e v Prod.fst):
  Y.Agree w.e v id:=by
 have dif (u:Y.QuietPair w.e v):
   c.out u.a.2.1-c.out u.b.2.1 = -(t.tape u.a.2.2-t.tape u.b.2.2):=by
  have e:=total u
  rw [sum,sum,prior u,add_assoc,add_assoc] at e
  rw [neg_sub,sub_eq_sub_iff_add_eq_add]
  exact (add_left_cancel e).trans (add_comm ..)
 have coil:Y.Agree w.e v (fun a => a.2.1):=by
  apply c.decode h.coil
  intro l u
  rw [← Pi.sub_apply,dif,Pi.neg_apply,dvd_neg]
  have m:=t.multiple h.tape u l
  rw [M,Nat.cast_pow] at m
  exact m
 have tape:Y.Agree w.e v (fun a => a.2.2):=by
  apply t.recover h.tape
  intro u
  have e:=dif u
  have k:=coil u
  dsimp only at k
  simpa [k,eq_comm,sub_eq_zero] using e
 exact fun u => Prod.ext (prior u) (Prod.ext (coil u) (tape u))
private lemma shift_price (fixed:(Y.map (sum c t)).Also w.e.val):
  w.now X-w.now Y≤w.later X-w.later Y:=by
 apply shift
 rw [carries h.prior.ready _ v
  (fun d => (h.yields d).decode (fixed.yields_agree d v))]
 exact h.prior.cont.entropy_le _
private lemma close (total:Y.Agree w.e v (sum c t)) (slots:Y.Agree w.e v (slotOut c t))
  (tape:Y.Agree w.e v (fun a => a.2.2)):0≤w.later Y:=by
 have all:Y.Agree w.e v id:=by
  intro u
  have c':u.a.2.1=u.b.2.1:=c.recover h.coil slots u
  have t':u.a.2.2=u.b.2.2:=tape u
  refine Prod.ext ?_ (Prod.ext c' t')
  have e:=total u
  rw [sum,sum,c',t'] at e
  exact add_right_cancel (add_right_cancel e)
 rw [later,Stock.pot,all.exhaust h.prior.ready,mul_zero,sub_zero]
 exact mul_nonneg w.pos.le Y.height_nonneg
end Linked
variable (c t) [Finite L] [Nonempty L]
include t in
private lemma compare (fit:Fits β g w.target X) {ε:ℝ} (he:0<ε):
  ∃ y z,Possible β g w.enlarged y∧Possible β g w.slot z ∧
   size L*(Φ w.a w.P' y+w.m*Φ w.a w.P z) ≤
    w.later X+w.now c.stock+size L*(Module.finrank ℚ K:ℝ)*w.n*w.ticket+ε:=by
 obtain ⟨ct,hc,ht,bc⟩:=w.joint c.stock t.X
 obtain ⟨U,x,gap,bu⟩:=w.joint X ct
 have h:Linked c t X U:=⟨x,hc.trans gap,ht.trans gap⟩
 obtain ⟨y,Y,hy,yield,total,first⟩:=
  (h.shows fit).sell x.ready w.pos (half_pos he) w.P'
 have k:=h.yields yield
 have sh:=k.shift_price total
 have slot:Shows β g w.slot Y (slotOut c t):=c.inputs.pull k.coil.cont
 have:Nonempty (Fin w.m):=Fin.pos_iff_nonempty.mp w.m_pos
 obtain ⟨z,Z,hz,d,slots,second⟩:=
  slot.sell k.prior.ready w.pos (half_pos he) w.P
 obtain ⟨W,w',agree,last⟩:=t.pay (k.yields d).tape
 have low:=(k.yields (d.trans w')).close
  (total.yields_agree (d.trans w') v) (slots.yields_agree w' v) (agree w'.ready.self)
 refine ⟨y,z,hy,hz,?_⟩
 change _+w.now Y≤w.now U+_ at first
 change _+w.later Z≤w.later Y+_ at second
 rw [size_prod,size_card,Fintype.card_fin] at second
 linarith only [bc,bu,first,second,sh,last,low]
omit [NumberField K] in
private lemma scaled (w:Spin C R)
  (X:Stock F (L → 𝓞 K)) {q:Quote}
  (en:(val w.e X).E=q.E) (ht:(val w.e X).h≤q.h) (P:ℝ):
  X.pot w.e w.a P ≤ size L * Φ w.a P q := by
 rw [Φ,mul_sub,← en,mul_left_comm _ P,size_mul_E]
 refine sub_le_sub ?_ le_rfl
 rw [mul_left_comm,← size_mul_h w.e X]
 exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (size_pos L).le) w.pos.le
variable (w)
private lemma loss_tally (hc:1≤C) (d:ℝ):
  w.P'*(w.m/w.N)+d*w.n*w.ticket+w.m/(w.Q:ℝ) ≤
   w.loss d-w.saving d:=by
 have hp:=w.prices.1.trans w.prices.2
 have cost:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg w.m)
  w.Qpos (w.qval.trans_le w.precision)) hp
 have bound:=div_le_div_of_nonneg_right (le_mul_of_one_le_left
  (show 0≤w.m*(1+w.P') by positivity) (show (1:ℝ)≤C by exact_mod_cast hc)) w.Qpos.le
 unfold loss saving ticket
 linear_combination cost+bound
private lemma round (gr:Grain β R) (hc:1≤C)
  (hprefix:Gates.prefixCost+2≤C) (hmarker:markerCost≤C)
  {q t} (hq:Possible β g w.slot q) (ht:Possible β g w.target t):
  ∃ y z,Possible β g w.enlarged y∧Possible β g w.slot z ∧
   Φ w.a w.P' y+w.m*Φ w.a w.P z ≤
    Φ w.a w.P t+w.m*Φ w.a w.P' q+w.loss (Module.finrank ℚ K:ℝ)-w.saving (Module.finrank ℚ K:ℝ):=by
 obtain ⟨L,_,_,S,X,slot,target,se,sh,xe,xh⟩:=hq.two ht
 obtain ⟨v,hv⟩:=exists_fplace F Nat.prime_two
 obtain ⟨c,ch,ce⟩:=w.coil hprefix gr hv slot
 have spend:w.now c.stock≤w.m*S.pot w.e w.a w.P'+size L*(w.P'*(w.m/w.N)):=by
  unfold now Stock.pot
  linarith only [mul_le_mul_of_nonneg_left ch w.pos.le,
   mul_le_mul_of_nonneg_left ce (w.prices.1.trans w.prices.2)]
 obtain ⟨tape⟩:=Tape.exists_tape w β g hv hmarker L
 obtain ⟨y,z,hy,hz,h⟩:=compare c tape target (mul_pos (size_pos L)
  (div_pos (Nat.cast_pos.mpr w.m_pos) w.Qpos))
 refine ⟨y,z,hy,hz,le_of_mul_le_mul_left (h.trans ?_) (size_pos L)⟩
 unfold later
 linear_combination spend+scaled w X xe xh w.P +
  mul_le_mul_of_nonneg_left (scaled w S se sh w.P') (Nat.cast_nonneg w.m) +
  mul_le_mul_of_nonneg_left (w.loss_tally hc (Module.finrank ℚ K:ℝ)) (size_pos L).le
end Spin
def rigCost:ℕ:=max 10000 (max (Gates.prefixCost+2) Spin.markerCost)
lemma market_rig [IsGalois ℚ F] (g:K →ₐ[ℚ] F)
  (gr:Grain β R) (hc:rigCost≤C):Rig (market β g) C R:=by
 rw [rigCost,max_le_iff,max_le_iff] at hc
 exact ⟨hc.1,gr.one_le,ordinary g gr,
  (fun w => w.raise hc.2.1 gr),
  (fun w => w.round gr ((by decide:1≤10000).trans hc.1) hc.2.1 hc.2.2)⟩
end
end CurveBSD.BSD.H.Packet
end
