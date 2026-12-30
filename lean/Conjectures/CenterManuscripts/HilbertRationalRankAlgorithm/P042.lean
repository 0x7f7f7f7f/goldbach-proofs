import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P023
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P035
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P040
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open OAI.NumberTheory.RankCircuits.Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
  {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
open Module
variable (w:World S p α) (E:Frame S) (c:Band)
def wave:(α→𝓞 K) →+ Over K (W p w.M.A) :=
  (w.M.oe E (E.slab c)).comp w.signal.toAddMonoidHom
open scoped Pointwise in
lemma slab_scale {t:ℝ} (ht:0<t) :
    E.slab (c.scale t)=t•E.slab c:=by
  ext q
  obtain ⟨q,rfl⟩:∃ r,q=t•r:=⟨_,(smul_inv_smul₀ ht.ne' q).symm⟩
  rw [Set.smul_mem_smul_set_iff₀ ht.ne']
  exact c.mul_mem_scale ht q.fst
lemma wave_tag [IsGalois ℚ K] (i:Node K J) (n:ℕ) (f:α→𝓞 K) :
    P.overMap _ (P.β i^n) ∣ wave w E c f ↔
    w.Tag E (E.slab (c.scale (rho p i.1.val))) (color ν i) n f:=by
  rw [map_pow, ← P.mem_branch_pow,slab_scale _ _ (rho_pos ..)]
  exact (w.tag_iff_shift E (E.slab_cell c) _ _ _ _).symm
variable {L:Type}
def waves (x:α→L→𝓞 K):L→Over K (W p w.M.A) :=
  fun l=>wave w E c (fun a=>x a l)
namespace Ray
variable (R:Ray P S) {h:ℝ}
variable (b:Basis ι ℤ (𝓞 K))
lemma waves_xray (x:α→L→𝓞 K) :
    xray b (waves w R.E R.c x)=R.imageTone w (stave b ∘ x):=by
  funext j
  rw [xray_apply,waves]
  unfold wave;rw [AddMonoidHom.comp_apply,Model.coord_oe]
  exact congrArg (w.M.wact.e R.E (R.E.slab R.c)) (w.coord_signal b j.2 (fun a=>x a j.1))
lemma hear_extended [Fintype L] (fit:R.Fits h)
    {x:α→L→𝓞 K} {X:Plane P L}
    (mem:waves w R.E R.c x∈extend X w.M.A) :
    R.D.dual (flat b X)≤R.hears h w (stave b ∘ x):=by
  intro r hr
  refine R.hear_of_proj fit ?_
  rw [← R.waves_xray]
  exact extended_dot b R.D mem hr
end Ray
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open OAI.NumberTheory.RankCircuits.Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
  {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
open Module
def Value (D:P.Pane) (w:World S p α) (E:Frame S) (c:Band) {L:Type}
    (f:α→L→𝓞 K) (r:ℝ):Prop :=
  ∃ X:Plane P L,D.plinth L≤X∧waves w E c f∈extend X w.M.A∧r≤P.len X ⊤
namespace Mesh
variable (g:Mesh p)
def Coupon (P:WPrism ν J) (w:World S p α) (k:ℕ) (h:ℝ) {L:Type}
    (f:α→L→𝓞 K) (r:ℝ):Prop :=
  ∃ (E:Frame S) (a:g.Tile→ℝ),
    (∀ i,Value ((g.scanner P E k h).pane i) w E (g.cell i) f (a i)) ∧
    r ≤ ∑ i,(g.cell i).mu*a i
variable {F:Type} [Field F] [NumberField F] {G:Setup F S}
  {C:Ctx G.flow} {v:FinEmb F p}
variable [Flow.Laws G.flow] [Probing G]
  {L:Type} [Fintype L] (b:Basis ι ℤ (𝓞 K)) (x:Desk G α)
  {k:ℕ} {h:ℝ} {f:α→L→𝓞 K}
lemma price {r} (hs:0≤h) (c:g.Coupon P (x.world ⟨p,v⟩) k h f r) :
    Pays x.ctx v 0 (.exact h (digit p k ∘ (stave b ∘ f)))
      (Nat.card (L×ι)*k*(ell p*(h*(1+g.err))+P.μ) - r):=by
  obtain ⟨E,a,values,le⟩:=c
  choose X floor ext gain using values
  let M:=g.scanner P E k h
  have fit:M.Fits h:=g.scanner_fits _ _ _ _
  let Y:=fun i=>flat b (X i)
  have floorY:M.floor _≤Y:=fun i =>
    ((M.pane i).flat_plinth b).ge.trans ((flat_le b).mpr (floor i))
  have reads:M.Reads h (x.world ⟨p,v⟩) (stave b ∘ f) Y :=
    fun i=>(M.ray i).hear_extended _ b (fit i) (ext i)
  refine (M.rebate x (stave b ∘ f) fit hs floorY reads).relax (sub_le_sub ?_ ?_)
  · rw [M.total]
    exact mul_le_mul_of_nonneg_left (g.depth_total P hs) (by positivity)
  · exact le.trans (Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
      ((gain i).trans (colength_flat b _).ge) (g.cell i).mu_pos.le)
private lemma absorb {d t r s e μ h l c n:ℝ}
    (hl:0≤l) (hn:0≤n) (hs:0≤h) (he:0≤e)
    (small:e ≤ s) (small':μ ≤ s)
    (pay:d≤t+(n*(l*(h*(1+e))+μ) - (r - e*c))) :
    d≤t+(n*(l*h) - r)+s*(1+n*(l*h+1) + |c|):=by
  have p:=calc
    d≤t+(n*(l*(h*(1+e))+μ) - (r - e*c)):=pay
    _≤t+(n*(l*(h*(1+s))+s) - (r - s*|c|)):=by
      have m:e*c ≤ s*|c| := (mul_le_mul_of_nonneg_left (le_abs_self _) he).trans
        (mul_le_mul_of_nonneg_right small (abs_nonneg _))
      gcongr
  linarith
lemma limit [IsGalois ℚ K] [PrismAPI] (hs:0≤h) {r} (ν:FinEmb K p)
    (J:ℤ) (c:ℝ)
    (all:∀ (g:Mesh p) (P:WPrism ν J),
      g.Coupon P (x.world ⟨p,v⟩) k h f (r - g.err*c)) :
    Pays x.ctx v 0 (.exact h (digit p k ∘ (stave b ∘ f)))
      (Nat.card (L×ι)*k*(ell p*h) - r):=by
  intro z
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have d:0<1+(Nat.card (L×ι)*(k:ℝ))*(ell p*h+1) + |c| := by
    have:=ell_pos p;positivity
  obtain ⟨g,ge⟩:=Mesh.fine p (div_pos hε d)
  obtain ⟨P,pe⟩:=PrismAPI.fine ν J _ (div_pos hε d)
  have a:=absorb (ell_pos p).le (by positivity) hs g.err_pos.le ge pe.le
    (g.price b x hs (all g P) z)
  rwa [div_mul_cancel₀ _ d.ne'] at a
end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open OAI.NumberTheory.RankCircuits.Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
lemma hasColor (ν:FinEmb K p):Function.Surjective (PrismRaw.changeColor ν):=by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ?_).2
  constructor
  · intro σ τ e
    exact AlgEquiv.ext (fun x=>ν.injective (DFunLike.congr_fun e x))
  · rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
    exact (Embeddings.card _ _).symm
lemma contact_one (P:WPrism ν J) (hu:Unram K p)
    (i:Node K J) (j:Shift J) {n:ℕ} (hn:0<n) (e:j.val=i.1.val+n)
    (hit:∀ x:𝓞 K, ‖ν x - color ν i x^(p.val^n)‖ < 1) :
    P.c (j,1) i=P.e j:=by
  let τ:=frobeniusAt ν^n*i.2
  have lt:i.1<j:=Subtype.coe_lt_coe.mp (by omega)
  have c:P.c i (j,τ)=P.e j:=P.c_unram_lt hu lt n e i.2
  have pos:0<P.c i (j,τ):=c.symm ▸ P.e_pos j
  suffices τ=1 by rw [P.c_symm, ← this];exact c
  apply (unram_iff_inertia ν).mp hu
  have r (x:𝓞 K) : ‖ν (τ x) - ν x‖ < 1:=by
    rw [← sub_add_sub_cancel (ν (τ x)) (color ν i x^(p.val^n)) (ν x)]
    apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
    apply max_lt
    · exact P.c_residue pos n e x (finEmb_norm_le_one (color ν i) x)
    · rw [norm_sub_rev];exact hit x
  intro x hx
  have:=padCongr_ext (w:=padTwist ν τ) (n:=1) one_ne_zero
    (fun x=>by rw [pow_one];exact r x) x hx
  rwa [pow_one] at this
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open OAI.NumberTheory.RankCircuits.Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
variable {F:Type} [Field F] [NumberField F] {G:Setup F S}
  {C:Ctx G.flow} {v:FinEmb F p}
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
open Module Analytic Sharp
def solo (f:α→𝓞 K):α→Unit→𝓞 K:=fun a _=>f a
variable {D:P.Pane} {w:World S p α} {E:Frame S} {c:Band}
  {f:α→𝓞 K}
omit [IsGalois ℚ K] in
lemma solo_box {x y:P.T}
    (slab:D.slab≤box x y) {n:ℕ} (vol:mult x y=P.q^n)
    (waveform:∃ a b,wave w E c f=P.overMap _ x*a+P.overMap _ y*b) :
    Value D w E c (solo f) (n*P.μ):=by
  refine ⟨lanes Unit (box x y),lanes_mono Unit slab, ?_, ?_⟩
  · obtain ⟨a,b,h⟩:=waveform
    have e:waves w E c (solo f) =
        a•(P.overMap _ ∘ fun _=>x)+b•(P.overMap _ ∘ fun _=>y):=by
      funext
      exact h.trans (congrArg₂ _ (mul_comm ..) (mul_comm ..))
    rw [e]
    exact add_mem
      (Submodule.smul_mem _ a (extend_of (mem_lanes.mpr fun _=>box_left _ _)))
      (Submodule.smul_mem _ b (extend_of (mem_lanes.mpr fun _=>box_right _ _)))
  · have e:lanes Unit (⊤ : Ideal P.T) = ⊤ := Submodule.pi_top _
    rw [← e]
    rw [P.len_lanes,P.len_pow vol];simp
omit [IsGalois ℚ K] in
lemma solo_zero :
    Value D w E c (solo f) 0:=by
  rw [show (0:ℝ)=(0:ℕ)*P.μ by simp]
  refine solo_box (x:=0) (y:=1) (fun _ _=>box_of_dvd_right _ (one_dvd _))
    (by rw [mult_one,pow_zero]) ⟨0,wave w E c f,?_⟩
  simp
lemma solo_limit [PrismAPI] [Flow.Laws G.flow] [Probing G]
    (x:Desk G α) {h:ℝ} (hs:0≤h) (f:α→𝓞 K)
    (ν:FinEmb K p) (J:ℤ) (loss:ℝ) {k:ℕ} {r:ℝ}
    (all:∀ (g:Mesh p) (P:WPrism ν J),
      g.Coupon P (x.world ⟨p,v⟩) k h (solo f) (r - g.err*loss)) :
    Local.AddBound x ⟨p,v⟩ k h f (finrank ℚ K*k*(ell p*h) - r):=by
  have pay:=Mesh.limit (RingOfIntegers.basis K) x hs ν J loss all
  rw [Nat.card_prod,Nat.card_unique,one_mul,
    ← finrank_eq_nat_card_basis (RingOfIntegers.basis K),RingOfIntegers.rank] at pay
  let t:Sheet S p α:=Test.exact h (Local.mod (p.val^k) ∘ f)
  have pay':=pay.smaller (a:=t) (by
    apply Test.exact_le.mpr
    intro _ _ ag
    have e:=ag.eq le_rfl
    funext i
    exact congrFun e ((),i))
  intro z
  have zpay:=pay' z
  rw [zero_add] at zpay
  exact zpay
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open OAI.NumberTheory.RankCircuits.Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
variable {F:Type} [Field F] [NumberField F] {G:Setup F S}
  {C:Ctx G.flow} {v:FinEmb F p}
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
open Module Analytic Sharp
omit [IsGalois ℚ K] in
lemma e_rate (P:WPrism ν J) (j:Shift J) :
    P.e j*P.μ=ell p/rho p j.val:=by
  rw [P.e_mul,zpow_neg,mul_comm,div_eq_mul_inv];rfl
variable (v:FinEmb F p)
lemma at_tag (x:Desk G α) {g:Mesh p} {i:g.Tile} {I:Band}
    (node:Node K J) (active:g.At I i node.1.val)
    (E:Frame S) {m} {ι:K →+* F} {f}
    (h:PowerTag ι I m x f) (color:color ν node=v.comp ι) :
    P.overMap _ (P.β node^m) ∣ wave (x.world ⟨p,v⟩) E (g.cell i) f:=by
  rw [wave_tag,color]
  exact h ⟨p,v⟩ _ _ active
lemma active_single (x:Desk G α) {g:Mesh p} {I:Band} {m} {ι:K →+* F}
    {f} (tag:PowerTag ι I m x f)
    (E:Frame S) {i:g.Tile} (node:Node K J) (active:g.At I i node.1.val)
    (color:color ν node=v.comp ι)
    {s:ℝ} (hs:0 ≤ s) (small:s*I.b≤ell p) :
    Value ((g.scanner P E m s).pane i) (x.world ⟨p,v⟩) E (g.cell i) (solo f)
      ((m*g.depth P s i:ℕ)*P.μ):=by
  have d:g.depth P s i≤P.e node.1:=by
    rw [Mesh.depth,ceilDepth_le,P.e_rate,le_div_iff₀ (rho_pos ..),
      mul_comm (g.cell i).b,mul_assoc,mul_comm (g.cell i).b]
    exact (mul_le_mul_of_nonneg_left active.right.le hs).trans small
  apply solo_box (x:=P.β node^m) (y:=P.U^g.depth P s i)
  · apply box_le _ (box_right _ _)
    have hp:P.pi∈box (P.β node) (P.U^P.e node.1):=by
      rw [← P.box_switch (P.beta_dvd_X node)]
      exact box_right _ _
    have b:=box_pow hp (Nat.le_refl (m+1))
    rw [pow_one] at b
    exact box_mono (dvd_refl _) (pow_dvd_pow _ d) b
  · rw [(P.beta_U node).mult_powers,P.mult_beta_U]
  · obtain ⟨a,e⟩:=at_tag (P:=P) v x node active E tag color
    exact ⟨a,0,by rw [mul_zero,add_zero];exact e⟩
omit [IsGalois ℚ K] in
lemma solo_coupon (g:Mesh p) {w:World S p α} {k h} {f:α→𝓞 K} {r}
    (E:Frame S) (s:Finset g.Tile) (a:g.Tile→ℝ)
    (hval:∀ i∈s,Value ((g.scanner P E k h).pane i) w E (g.cell i) (solo f) (a i))
    (gain:r ≤ ∑ i∈s,(g.cell i).mu*a i) :
    g.Coupon P w k h (solo f) r:=by
  classical
  refine ⟨E,fun i=>if i∈s then a i else 0,fun i => ?_,gain.trans ?_⟩
  · dsimp only;split
    · exact hval _ ‹_›
    · exact solo_zero
  · simp [mul_ite]
variable [PrismAPI] [Flow.Laws G.flow] [Probing G]
lemma tag_rebate (x:Desk G α) {I:Band} (slim:Slim p I) {m} {ι:K →+* F}
    {f} (tag:PowerTag ι I m x f)
    {s:ℝ} (hs:0 ≤ s) (small:s*I.b≤ell p) :
    Local.AddBound x ⟨p,v⟩ m s f (s*(finrank ℚ K*m*ell p - m*I.ell)):=by
  obtain ⟨J,b⟩:=rho_high p I.b
  rw [show s*(finrank ℚ K*m*ell p - m*I.ell) =
    finrank ℚ K*m*(ell p*s) - I.ell*(s*m) by ring]
  apply solo_limit x hs f (v.comp ι) J (2*(s*m))
  intro g P
  let E:=Classical.ofNonempty (α:=Frame S)
  refine solo_coupon g E (g.active I) (fun i=>(m*g.depth P s i:ℕ)*P.μ) ?_ ?_
  · intro i mem
    have a:=Mesh.lap_at mem
    let node:Node K J:=(⟨_,a.bound b⟩,1)
    exact active_single v x tag E node a (RingHom.ext (fun _=>rfl)) hs small
  · calc
      _=(I.ell - 2*g.err)*(s*m):=by ring
      _≤(∑ i∈g.active I,(g.cell i).ell)*(s*m) :=
        mul_le_mul_of_nonneg_right (by linarith [(g.clip_ell slim).2,g.δ_err]) (by positivity)
      _≤_:=by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← mul_assoc,Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_right (g.weighted_depth P hs i) (by positivity)).trans
          (by apply le_of_eq;ring)
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open OAI.NumberTheory.RankCircuits.Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {L:Type} [Fintype L]
section
variable {A:Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
lemma over_dvd {φ:L→Node K J} (inj:Function.Injective φ)
    {m:L→ℕ} {x:Over K (W p A)}
    (h:∀ i,P.overMap A (P.β (φ i)^m i) ∣ x) :
    P.overMap A (∏ i,P.β (φ i)^m i) ∣ x:=by
  let q:=Function.extend φ m (fun _=>0)
  let f:L ↪ Node K J:=⟨φ,inj⟩
  have e (i):q (f i)=m i:=inj.extend_apply ..
  simp_rw [map_pow] at h
  have d:=(P.prod_overMap_beta_dvd (Finset.univ.map f) q x).mpr (by
    intro j mj
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp mj
    rw [e]
    exact h i)
  simp_rw [Finset.prod_map,e] at d
  simp_rw [map_prod,map_pow]
  exact d
end
lemma value_stack {D:P.Pane} {w:World S p α} {E:Frame S} {c:Band}
    (j:Node K J) (φ:L→Node K J) (inj:Function.Injective φ)
    (hit:∀ i,P.c j (φ i)=P.e j.1)
    {n:ℕ} {m:L→ℕ} (kn:n + ∑ i,m i≤D.k)
    (deep:P.e j.1*D.k≤D.d)
    {f g:α→𝓞 K}
    (low:∀ i,P.overMap _ (P.β (φ i)^m i) ∣ wave w E c f)
    (high:P.overMap _ (P.β j^n) ∣ wave w E c g) :
    Value D w E c (solo (f-g)) (((P.e j.1*n * ∑ i,m i:ℕ):ℝ)*P.μ):=by
  let x:=P.β j^n
  let y := ∏ i,P.β (φ i)^m i
  have ne (i):j≠φ i:=fun e =>
    (P.e_pos j.1).ne ((P.c_self j).symm.trans ((congrArg (P.c j) e).trans (hit i)))
  have eq (i):box (P.β j) (P.β (φ i))=box (P.β j) (P.U^P.e j.1):=by
    rw [P.box_beta (ne i),hit]
  have into {z} (hz:z∈box (P.β j) (P.U^P.e j.1)):z^D.k∈box x y :=
    coat_prod (s:=Finset.univ) (f:=fun i=>P.β (φ i))
      (fun i _=>(eq i).symm ▸ hz) m n D.k (kn.trans (Nat.le_succ _))
  refine solo_box (x:=x) (y:=y) (box_le (into ?_) ?_) ?_ ?_
  · rw [← P.box_switch (P.beta_dvd_X j)]
    exact box_right _ _
  · obtain ⟨a,e⟩:=pow_dvd_pow P.U deep
    rw [e,pow_mul]
    exact Ideal.mul_mem_right _ _ (into (box_right _ _))
  · dsimp only [x,y]
    rw [mult_prod (fun i _=>(P.beta_beta (ne i)).powers n _),
      Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [(P.beta_beta (ne i)).mult_powers,P.mult_beta_beta (ne i),hit,
      ← pow_mul,mul_assoc]
  · obtain ⟨a,ha⟩:=high
    obtain ⟨b,hb⟩:=over_dvd inj low
    refine ⟨-a,b,?_⟩
    rw [map_sub,hb,ha]
    exact (sub_eq_neg_add _ _).trans (congrArg₂ _
      (mul_neg (P.overMap _ x) a).symm rfl)
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open OAI.NumberTheory.RankCircuits.Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
variable {F:Type} [Field F] [NumberField F] {G:Setup F S}
  {C:Ctx G.flow} {v:FinEmb F p}
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
open Module Analytic Sharp
variable {L:Type} [Fintype L] {A:L→Band} {B:Band}
  {m:L→ℕ} {n k:ℕ} {s:ℝ} {x:Desk G α}
  {ι:L→K →+* F} {κ:K →+* F} {f y:α→𝓞 K} {Q:L→Finset ℕ}
lemma active_multi
    (ui:Unram K p)
    (sep:Pairwise (fun j l=>(A j).b<(A l).a∨(A l).b<(A j).a))
    (low:∀ j,PowerTag (ι j) (A j) (m j) x f) (high:PowerTag κ B n x y)
    (hk:k=n + ∑ j,m j) (hs:0 ≤ s) (big:k*ell p ≤ s*B.a)
    (pos:∀ j, ∀ q∈Q j,0<q)
    (hit:∀ j, ∀ q∈Q j, ∀ a:𝓞 K, ‖v (κ a) - v (ι j a)^(p.val^q)‖ < 1)
    (b:B.b≤rho p J) (P:WPrism (v.comp κ) J)
    (g:Mesh p) (E:Frame S) {i:g.Tile} (ia:i∈g.active B) :
    Value ((g.scanner P E k s).pane i) (x.world ⟨p,v⟩) E (g.cell i) (solo (f-y))
      (n*ell p/rho p (g.lap B i) * ∑ j∈g.hooks B A Q i,(m j:ℝ)):=by
  let t:=g.hooks B A Q i
  let z:Shift J:=⟨g.lap B i,(Mesh.lap_at ia).bound b⟩
  let highNode:Node K J:=(z,1)
  have active:g.At B i z.val:=Mesh.lap_at ia
  have lowNode (j:t):∃ d:Node K J,g.At (A j) i d.1.val ∧
      color (v.comp κ) d=v.comp (ι j)∧P.c highNode d=P.e z:=by
    obtain ⟨q,mq,lo⟩:=g.hooked j.prop
    obtain ⟨σ,e⟩:=hasColor (v.comp κ) (v.comp (ι j))
    let d:Node K J:=(⟨z.val - q,(sub_le_self _ (by positivity)).trans z.prop⟩,σ)
    change color (v.comp κ) d=_ at e
    refine ⟨d,lo,e,P.contact_one ui d z (pos _ q mq) (sub_add_cancel ..).symm ?_⟩
    rw [e]
    exact hit j q mq
  choose φ inside eq contact using lowNode
  have inj:Function.Injective φ:=by
    intro j l e
    by_contra ne
    have a:=inside j
    have d:=inside l
    rw [e] at a
    exact (sep (fun h=>ne (Subtype.ext h))).elim (fun h=>(a.sep d h.le).false)
      (fun h=>(d.sep a h.le).false)
  have val:(((P.e z*n * ∑ j:t,m j:ℕ):ℝ)*P.μ) =
      n*ell p/rho p (g.lap B i) * ∑ j∈t,(m j:ℝ):=by
    push_cast
    rw [mul_div_assoc, ← P.e_rate z,(show Finset.univ=t.attach from rfl),Finset.sum_attach t (fun j=>(m j:ℝ))]
    ring
  rw [← val]
  refine value_stack highNode φ inj contact ?_ ?_
    (fun j=>at_tag v x _ (inside j) E (low j) (eq j))
    (at_tag v x _ active E high (RingHom.ext fun _=>rfl))
  · change n + ∑ j:t,m j≤k
    rw [hk,(show Finset.univ=t.attach from rfl),Finset.sum_attach t m]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) n
  · change P.e z*k≤g.depth P s i
    have mul:(k*(P.e z:ℝ))*P.μ≤(g.depth P s i)*P.μ:=calc
      _=k*ell p/rho p z.val:=by rw [mul_assoc,P.e_rate,mul_div_assoc]
      _ ≤ s*(g.cell i).a:=by
        rw [div_le_iff₀ (rho_pos ..),mul_assoc,mul_comm (g.cell i).a]
        exact big.trans (mul_le_mul_of_nonneg_left active.left.le hs)
      _≤(g.cell i).b*s:=(mul_comm ..).le.trans
        (mul_le_mul_of_nonneg_right (g.cell i).lt.le hs)
      _≤_:=g.depth_fit ..
    rw [mul_comm]
    exact_mod_cast (le_of_mul_le_mul_right mul P.μ_pos)
variable [PrismAPI] [Flow.Laws G.flow] [Probing G]
lemma multi_rebate (slim:∀ j,Slim p (A j)) (slim':Slim p B)
    (ui:Unram K p)
    (sep:Pairwise (fun j l=>(A j).b<(A l).a∨(A l).b<(A j).a))
    (low:∀ j,PowerTag (ι j) (A j) (m j) x f) (high:PowerTag κ B n x y)
    (hk:k=n + ∑ j,m j) (hs:0 ≤ s) (big:k*ell p ≤ s*B.a)
    (pos:∀ j, ∀ q∈Q j,0<q)
    (hit:∀ j, ∀ q∈Q j, ∀ a:𝓞 K, ‖v (κ a) - v (ι j a)^(p.val^q)‖ < 1) :
    Local.AddBound x ⟨p,v⟩ k s (f-y)
      (s*(finrank ℚ K*k*ell p) - n*ell p *
        ∑ j,(m j:ℝ) * ∑ q∈Q j,(A j).overlapMu B ((p.val:ℝ)^q)):=by
  obtain ⟨J,b⟩:=rho_high p B.b
  rw [mul_comm s,mul_assoc _ (ell p) s]
  apply solo_limit x hs (f-y) (v.comp κ) J
    (n*ell p * ∑ j,(m j:ℝ) * ∑ _q∈Q j,(2/B.a))
  intro g P
  let E:=Classical.ofNonempty (α:=Frame S)
  refine solo_coupon g E (g.active B) _
    (fun i a=>active_multi ui sep low high hk hs big pos hit b P g E a) ?_
  rw [mul_left_comm g.err, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left (g.gathered A slim slim' Q m)
    (mul_nonneg (by positivity) (ell_pos _).le)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _=>le_of_eq ?_)
  rw [Mesh.dropWeight]
  ring
lemma rebates:Rebates G where
  rebate _ _ _ _ _ ui v :=
    { tag:=fun x _ slim _ _ _ tag _ h small =>
        tag_rebate v x (slim_two _ slim) tag h.le small.le
      multi:=fun _ _ _ slim sl sep _ _ _ _ _ _ _ low high _ hk _ h big _ pos hit =>
        multi_rebate (fun j=>slim_two _ (slim j)) (slim_two _ sl)
          ui sep low high hk h.le big.le pos hit }
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open OAI.NumberTheory.RankCircuits.Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
  {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
lemma Pane.turn (D:P.Pane) {X Y H:Subspace P ι}
    (x:D.floor ι≤X) (h:D.floor ι≤H) (a:P.R)
    (e:∀ z,z∈Y↔a•z∈X) :
    D.dual Y≤H ↔ ∀ r∈D.dual X,a•r∈H:=by
  constructor
  · intro l r hr
    refine l (fun y hy => ?_)
    rw [smul_dotProduct, ← dotProduct_smul]
    exact hr _ ((e y).mp hy)
  · intro l
    rw [← D.dual_dual h,D.dual_flip]
    refine le_trans ?_ (D.dual_flip.mpr le_rfl:Y≤D.dual (D.dual Y))
    intro y hy
    rw [e, ← D.dual_dual x]
    intro r hr
    rw [smul_dotProduct, ← dotProduct_smul]
    exact hy _ (l _ hr)
namespace Ray
variable (R:Ray P S) {h:ℝ}
variable {w:World S p α} {x:α→ι→ℤ}
lemma heard_u (d:ℕ) (r:ι→P.R) :
    P.u^d•r∈R.hears h w x ↔
      w.Hit R.label (0-d*P.μ) h (P.tone x r):=by
  rw [R.heard,tone_smul,map_pow,hit_teich (P.teich.power d)
    (by rw [map_pow,norm_pow,P.teich_norm, ← Real.exp_nat_mul,mul_neg])]
variable {t:ℝ} {d:ℕ} {r:ι→P.R}
lemma played_lo (ht:0≤t) (l:t*R.c.b≤d*P.μ) :
    r∈R.hears (h-t) w x→P.u^d•r∈R.hears h w x:=by
  rw [R.heard_u,R.heard,hit_def,hit_def]
  intro hit V c s b k
  exact hit V c s b (fun q m=>by
    linarith [k q m,mul_le_mul_of_nonneg_left (s m).2.le ht])
lemma played_hi (ht:0≤t) (l:d*P.μ≤t*R.c.a) :
    P.u^d•r∈R.hears h w x → r∈R.hears (h-t) w x:=by
  rw [R.heard_u,R.heard,hit_def,hit_def]
  intro hit V c s b k
  exact hit V c s b (fun q m=>by
    linarith [k q m,mul_le_mul_of_nonneg_left (s m).1.le ht])
end Ray
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tint
open W NumberField
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K] {p:Nat.Primes}
  {A:Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
def noise:Ideal (W p A) := ⨅ k,hush k
def Q (p:Nat.Primes) (A:Type*) [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A] :=
  W p A ⧸ noise
instance:CommRing (Q p A):=inferInstanceAs (CommRing (W p A ⧸ noise))
def reduce:W p A →+* Q p A:=Ideal.Quotient.mk _
lemma reduce_surj:Function.Surjective (reduce (A:=A) (p:=p)):=Ideal.Quotient.mk_surjective
lemma reduce_zero (x:W p A):reduce x=0 ↔ ∀ k,x∈hush k :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_iInf
lemma regular_p:IsRegular (p.val:Q p A):=by
  rw [Commute.isRegular_iff (Commute.all _),isLeftRegular_iff_right_eq_zero_of_mul]
  intro x
  obtain ⟨y,rfl⟩:=reduce_surj x
  change _*reduce y=0 → reduce y=0
  rw [← map_natCast reduce, ← map_mul,reduce_zero,reduce_zero]
  intro h k
  obtain ⟨g,hg,e⟩:=mem_hush.mp (h (k+1))
  exact mem_hush.mpr ⟨g,hg,deep_p_mul.mp e⟩
lemma reduce_dvd (k) (x:W p A) :
    (p.val:Q p A)^k ∣ reduce x↔x∈hush k:=by
  constructor
  · rintro ⟨b,e⟩
    obtain ⟨y,rfl⟩:=reduce_surj b
    have h:reduce (x - (p.val:W p A)^k*y)=0:=by
      rw [map_sub,e,map_mul,map_pow,map_natCast];exact sub_self _
    rw [← sub_add_cancel x ((p.val:W p A)^k*y)]
    exact add_mem ((reduce_zero _).mp h k)
      (mem_hush.mpr ⟨1,one_pos,deep_of_p_pow_dvd (dvd_mul_right ..)⟩)
  · intro hx
    obtain ⟨g,hg,h⟩:=mem_hush.mp hx
    obtain ⟨c,hc,hcg,t,ht,he⟩:=exists_teich_between p le_rfl hg
    have hz:reduce (scalar A t)=0 :=
      (reduce_zero _).mpr (fun k=>mem_hush.mpr ⟨c,hc,deep_teich ht he⟩)
    obtain ⟨y,z,rfl⟩:=deep_factor ht he (h.mono hcg.le)
    simp [hz]
def shift (i:ℤ):Q p A →+* Q p A :=
  Ideal.Quotient.lift noise (reduce.comp (phi i).toRingHom) (by
    intro x hx
    apply (reduce_zero _).mpr
    intro k
    obtain ⟨g,hg,h⟩:=mem_hush.mp (Ideal.mem_iInf.mp hx k)
    exact mem_hush.mpr ⟨_,mul_pos (qpow_pos _ _) hg,(deep_phi i).mpr h⟩)
lemma shift_reduce (i) (x:W p A):shift i (reduce x)=reduce (phi i x):=by rfl
lemma shift_neg_shift (i) (x:Q p A):shift (-i) (shift i x)=x:=by
  obtain ⟨y,rfl⟩:=reduce_surj x
  rw [shift_reduce,shift_reduce,phi_phi,neg_add_cancel,phi_zero]
lemma shift_residue (n:ℕ) (x:Q p A) :
    (p.val:Q p A) ∣ x^p.val^n - shift n x:=by
  obtain ⟨y,rfl⟩:=reduce_surj x
  rw [shift_reduce]
  rw [← map_pow,← map_sub,← map_natCast reduce]
  apply map_dvd reduce
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [pow_succ,pow_mul,
      ← sub_add_sub_cancel _ (phi n y^p.val)]
    apply dvd_add (ih.trans (sub_dvd_pow_sub_pow ..))
    apply dvd_sub_comm.mpr
    have e:=D_spec (phi (n+1) y)
    rw [phi_phi,show (-1:ℤ)+(n+1)=n by ring] at e
    rw [Nat.cast_succ,← e]
    exact dvd_mul_right ..
omit [IsGalois ℚ K] in
lemma regular_p_over:IsRegular (p.val:(Over K (Q p A))):=by
  rw [← map_natCast (Over.ofL K)]
  exact Over.regular_ofL K regular_p
omit [IsGalois ℚ K] in
lemma dvd_over (a b:𝓞 K) (ha:(a:K)≠0)
    (h:∀ v:FinEmb K p, ‖v b‖ ≤ ‖v a‖) :
    ((Over.ofR (Q p A) (K:=K))) a ∣ ((Over.ofR (Q p A) (K:=K))) b:=by
  obtain ⟨z,hz,hx⟩:=clear_p ((b:K)/a) (p:=p) (by
    intro v;rw [map_div₀,norm_div,div_le_one (norm_pos_iff.mpr ((map_ne_zero v).mpr ha))]
    exact h v)
  have hu:IsUnit (z:(Over K (Q p A))):=by
    rw [← map_intCast (Over.ofL K (R:=Q p A)),← map_intCast reduce,← map_intCast (scalar A)]
    exact ((((unit_ghost _ 0).mpr (by rwa [map_intCast])).map _).map _).map _
  apply hu.dvd_mul_left.mp
  rw [← map_intCast ((Over.ofR (Q p A) (K:=K))),← map_mul]
  apply map_dvd
  exact ⟨⟨_,hx⟩,by
    apply Subtype.ext
    change (z:K)*(b:K)=(a:K)*((z:K)*((b:K)/(a:K)))
    field_simp [ha]⟩
omit [IsGalois ℚ K] in
lemma regular_nat_over (n:ℕ) (hn:0<n):IsRegular (n:(Over K (Q p A))):=by
  have h0:0 < ‖(n:Cp p)‖ := norm_pos_iff.mpr (by exact_mod_cast hn.ne')
  obtain ⟨k,hk⟩:=((W.inv_pow_tendsto p).eventually (gt_mem_nhds h0)).exists
  have h:((Over.ofR (Q p A) (K:=K))) n ∣ ((Over.ofR (Q p A) (K:=K))) ((p.val:𝓞 K)^k):=dvd_over _ _ (by simpa using hn.ne') (by
    intro v;simpa [cp_norm_p] using (show (p.val:ℝ)⁻¹^k<_ from hk).le)
  rw [map_natCast,map_pow,map_natCast] at h
  obtain ⟨z,e⟩:=h
  exact ((e ▸ regular_p_over.pow k):IsRegular ((n:(Over K (Q p A)))*z)).of_mul_left
def Uniform (p:Nat.Primes) (ϖ:𝓞 K):Prop :=
  ∀ v:FinEmb K p, ‖v ϖ‖ = padRadius K p
namespace Uniform
variable {ϖ:𝓞 K} (h:Uniform p ϖ)
include h
omit [IsGalois ℚ K] in
lemma ne:(ϖ:K)≠0:=by
  intro e
  obtain ⟨v⟩:=(inferInstance:Nonempty (FinEmb K p))
  exact padRadius_pos.ne (by rw [← h v,e,map_zero,norm_zero])
lemma pow_dvd_p:((Over.ofR (Q p A) (K:=K))) ϖ^padE K p ∣ (p.val:(Over K (Q p A))):=by
  rw [← map_pow,← map_natCast ((Over.ofR (Q p A) (K:=K)))]
  exact dvd_over _ _ (by simp [h.ne]) (by intro v;simp [h v,padRadius_pow])
lemma p_dvd_pow:(p.val:(Over K (Q p A))) ∣ ((Over.ofR (Q p A) (K:=K))) ϖ^padE K p:=by
  rw [← map_pow,← map_natCast ((Over.ofR (Q p A) (K:=K)))]
  exact dvd_over _ _ (by simp [p.prop.ne_zero]) (by intro v;simp [h v,padRadius_pow])
lemma dvd_p:((Over.ofR (Q p A) (K:=K))) ϖ ∣ (p.val:(Over K (Q p A))) :=
  (dvd_pow_self _ padE_pos.ne').trans h.pow_dvd_p
lemma regular:IsRegular (((Over.ofR (Q p A) (K:=K))) ϖ):=by
  obtain ⟨z,e⟩:=h.dvd_p (A:=A)
  exact ((e ▸ regular_p_over):IsRegular (((Over.ofR (Q p A) (K:=K))) ϖ*z)).of_mul_left
lemma dvd_residue (b:𝓞 K):((Over.ofR (Q p A) (K:=K))) ϖ ∣ ((Over.ofR (Q p A) (K:=K))) (b^p.val^padF K p - b):=by
  apply dvd_over _ _ h.ne
  intro v
  rw [h v]
  apply le_padRadius_int
  let k:=𝓞 K ⧸ padCenter v
  let:Field k:=Ideal.Quotient.field _
  let:Fintype k:=Fintype.ofFinite _
  rw [← Ideal.Quotient.eq,map_pow,← padCenter_card v,Nat.card_eq_fintype_card]
  exact FiniteField.pow_card (K:=k) _
lemma dvd_shift (x:(Over K (Q p A))) :
    ((Over.ofR (Q p A) (K:=K))) ϖ ∣ x^p.val^padF K p - Over.map (Tint.shift (padF K p)) x:=by
  induction x using TensorProduct.inductionWithZero with
  | zero=>simp [p.prop.ne_zero]
  | add x y hx hy =>
    obtain ⟨z,e⟩:=exists_add_pow_prime_pow_eq p.prop x y (padF K p)
    rw [e,map_add,add_sub_right_comm,add_sub_add_comm]
    exact dvd_add (dvd_add hx hy) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left h.dvd_p _) _) _)
  | tmul a b =>
    rw [← Over.ofL_mul_ofR,map_mul,Over.map_ofL,Over.map_ofR,mul_pow]
    rw [← sub_add_sub_cancel _ (Over.ofL K a^p.val^padF K p*((Over.ofR (Q p A) (K:=K))) b),
      ← mul_sub, ← sub_mul, ← map_pow, ← map_pow, ← map_sub, ← map_sub]
    exact dvd_add (dvd_mul_of_dvd_right (h.dvd_residue b) _)
      (dvd_mul_of_dvd_left (h.dvd_p.trans (by
        simpa using map_dvd (Over.ofL K) (shift_residue (padF K p) a))) _)
lemma dvd_of_sq (x:(Over K (Q p A))) (hx:((Over.ofR (Q p A) (K:=K))) ϖ ∣ x^2):((Over.ofR (Q p A) (K:=K))) ϖ ∣ x:=by
  have h1:=hx.trans (pow_dvd_pow x (one_lt_pow₀ p.prop.one_lt
    (padF_pos (K:=K) (p:=p)).ne'))
  have h2:=dvd_sub h1 (h.dvd_shift x)
  rw [sub_sub_cancel] at h2
  have h3:=map_dvd (Over.map (Tint.shift (-(padF K p:ℤ)))) h2
  have e:(Tint.shift (-(padF K p:ℤ))).comp (Tint.shift (padF K p)) =
      RingHom.id (Q p A):=by ext;exact shift_neg_shift ..
  rwa [Over.map_ofR,Over.map_map,e,Over.map_id] at h3
lemma cancel (n:ℕ) (x y:(Over K (Q p A))) :
    ((Over.ofR (Q p A) (K:=K))) ϖ^n*x ∣ ((Over.ofR (Q p A) (K:=K))) ϖ^n*y↔x ∣ y:=by
  simp only [dvd_def,mul_assoc,(h.regular.pow n).left.eq_iff]
lemma step (n:ℕ) (x:(Over K (Q p A))):((Over.ofR (Q p A) (K:=K))) ϖ^(n+1) ∣ ((Over.ofR (Q p A) (K:=K))) ϖ*x↔((Over.ofR (Q p A) (K:=K))) ϖ^n ∣ x:=by
  rw [pow_succ']
  simpa using h.cancel 1 (((Over.ofR (Q p A) (K:=K))) ϖ^n) x
lemma strict (n:ℕ) (x:(Over K (Q p A))) (hx:((Over.ofR (Q p A) (K:=K))) ϖ^n ∣ x)
    (hxx:((Over.ofR (Q p A) (K:=K))) ϖ^(2*n+1) ∣ x^2):((Over.ofR (Q p A) (K:=K))) ϖ^(n+1) ∣ x:=by
  obtain ⟨y,rfl⟩:=hx
  rw [mul_comm 2 n,pow_succ,mul_pow, ← pow_mul,h.cancel] at hxx
  rw [pow_succ,h.cancel]
  exact h.dvd_of_sq _ hxx
end Uniform
end OAI.NumberTheory.RankCircuits.Tint
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tint
open W NumberField
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K] {p:Nat.Primes}
section
variable {A:Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
def layer (ϖ:𝓞 K) (n:ℕ):Ideal (Over K (W p A)) :=
  (Ideal.span {Over.ofR _ ϖ^n}).comap ((Over.map reduce (K:=K) (R:=W p A)))
variable {ϖ:𝓞 K}
omit [IsGalois ℚ K] in
section
omit [NumberField K] in
lemma mem_layer (n:ℕ) (x:(Over K (W p A))):x∈layer ϖ n↔Over.ofR _ ϖ^n ∣ ((Over.map reduce (K:=K) (R:=W p A))) x :=
  Ideal.mem_span_singleton
lemma surj_over:Function.Surjective ((Over.map reduce (K:=K) (R:=W p A))):=by
  let b:=RingOfIntegers.basis K
  intro y
  choose a ha using fun i=>reduce_surj (Over.coord b i y)
  obtain ⟨x,e⟩:=Over.surj b a
  exact ⟨x,Over.ext b fun i=>by rw [Over.coord_map,e,ha]⟩
lemma zero_coords (x:(Over K (W p A))) :
    ((Over.map reduce (K:=K) (R:=W p A))) x=0 ↔ ∀ i k,Over.coord (RingOfIntegers.basis K) i x∈hush k:=by
  simp_rw [← reduce_zero, ← Over.coord_map]
  constructor
  · intro h;simp [h]
  · intro h;exact Over.ext (RingOfIntegers.basis K) (fun i=>by simp [h])
omit [NumberField K] in
lemma layer_mul (m n:ℕ) :
    (layer ϖ m:Ideal (Over K (W p A)))*layer ϖ n≤layer ϖ (m+n):=by
  rw [Ideal.mul_le]
  simp only [mem_layer,map_mul,pow_add]
  exact fun _ h _ g=>mul_dvd_mul h g
end
namespace Uniform
variable (h:Uniform p ϖ)
include h
lemma level (x:(Over K (W p A))) (k:ℕ) :
    x∈layer ϖ (k*padE K p) ↔
      ∀ i,Over.coord (RingOfIntegers.basis K) i x∈hush k:=by
  rw [mem_layer,Nat.mul_comm,pow_mul]
  trans (p.val:Over K (Q p A))^k ∣ ((Over.map reduce (K:=K) (R:=W p A))) x
  · exact ⟨dvd_trans (pow_dvd_pow_of_dvd h.p_dvd_pow _),
        dvd_trans (pow_dvd_pow_of_dvd h.pow_dvd_p _)⟩
  rw [← map_natCast (Over.ofL K),← map_pow,Over.ofL_dvd (RingOfIntegers.basis K)]
  simp only [Over.coord_map,reduce_dvd]
lemma all_layer (x:(Over K (W p A))):(∀ n,x∈layer ϖ n)↔((Over.map reduce (K:=K) (R:=W p A))) x=0:=by
  constructor
  · intro g;exact (zero_coords x).mpr fun i k=>(h.level x k).mp (g _) i
  · intro g;simp [mem_layer,g]
lemma saturated (x:(Over K (W p A))) (n:ℕ) (hn:0<n) :
    (∀ i,(n:(Over K (W p A)))*x∈layer ϖ i) → ∀ i,x∈layer ϖ i:=by
  rw [h.all_layer,h.all_layer,map_mul,map_natCast]
  intro g
  exact (regular_nat_over n hn).left (by simpa)
end Uniform
end
open Spectrum
variable {S:Scene} {α:Type} {ϖ:𝓞 K}
omit [IsGalois ℚ K] in
lemma stable (M:Model S (Cp p)) (n) (F:Frame S) (U)
    (x:Over K (W p M.A)) (hx:x∈layer ϖ n) :
    M.oe F U x∈layer ϖ n:=by
  rw [mem_layer] at *
  obtain ⟨y,e⟩:=hx
  obtain ⟨z,rfl⟩:=surj_over y
  have d:Over.map reduce (x - Over.ofR _ (ϖ^n)*z)=0:=by simp [e]
  have g:Over.map reduce (M.oe F U (x - Over.ofR _ (ϖ^n)*z))=0:=by
    rw [zero_coords] at d ⊢
    intro i k
    rw [Model.coord_oe]
    exact Model.e_hush F U (d i k)
  rw [map_sub,M.oe_ofR_mul,map_sub,sub_eq_zero,map_mul,Over.map_ofR,map_pow] at g
  exact ⟨_,g⟩
variable [Finite α]
variable {w:World S p α}
lemma quiet_pi (hw:w.Forward) {I:Type} {σ:I→Type} (f:α → ∀ i,σ i)
    (h:∀ i,w.Quiet (fun a=>f a i)):w.Quiet f:=by
  classical
  apply World.quiet_of_separation hw
  intro a b hne
  obtain ⟨i,e⟩:=Function.ne_iff.mp hne
  exact ⟨_,h i (fun x=>if x=f a i then 1 else 0) 1,by simp [Ne.symm e]⟩
namespace Uniform
lemma decode (h:Uniform p ϖ) (hw:w.Forward) (k:ℕ) (f:α→𝓞 K)
    (hf:∀ F U,IsCell U→PosBand U →
      w.M.oe F U (w.signal f)∈layer ϖ (k*padE K p))
    (hd:∀ a r,(p.val:𝓞 K)^k ∣ f a - f r→f a=f r) :
    w.Quiet f:=by
  apply World.quiet_residue_tuple hw (fun i a=>((RingOfIntegers.basis K)).repr (f a) i) (fun _=>k)
  · intro i
    refine World.quiet_iff_hush.mpr (fun F U hu hb => ?_)
    have e:=(h.level _ _).mp (hf F U hu hb) i
    rw [Model.coord_oe,World.coord_signal] at e
    exact e
  · intro a r he
    symm
    apply hd
    rw [← ((RingOfIntegers.basis K)).sum_repr (_ - _)]
    apply Finset.dvd_sum
    intro i _
    rw [zsmul_eq_mul]
    apply dvd_mul_of_dvd_left
    rw [map_sub,Finsupp.sub_apply]
    simpa using map_dvd (Int.castRingHom (𝓞 K)) (Int.modEq_iff_dvd.mp (he i))
lemma silence (h:Uniform p ϖ) (hw:w.Forward) (f:α→𝓞 K) :
    (∀ n F U,IsCell U→PosBand U→w.M.oe F U (w.signal f)∈layer ϖ n) ↔
      w.Quiet f:=by
  constructor
  · intro hf
    apply World.quiet_residue_tuple hw (fun ik:_×ℕ=>fun a=>((RingOfIntegers.basis K)).repr (f a) ik.1) Prod.snd
    · rintro ⟨i,k⟩
      refine World.quiet_iff_hush.mpr (fun F U hu hb => ?_)
      have e:=(h.level _ k).mp (hf _ F U hu hb) i
      rw [Model.coord_oe,World.coord_signal] at e
      exact e
    · intro a r he
      apply ((RingOfIntegers.basis K)).ext_elem
      intro i
      let z:=((RingOfIntegers.basis K)).repr (f r) i - ((RingOfIntegers.basis K)).repr (f a) i
      obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt z.natAbs p.prop.one_lt
      have hz:p.val^n ∣ z.natAbs:=by
        simpa using Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp (he (i,n)))
      by_contra ne
      exact hn.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne))) hz)
  · intro hf n F U hu hb
    refine (h.all_layer _).mpr ((zero_coords _).mpr (fun i k => ?_)) n
    rw [Model.coord_oe,World.coord_signal]
    exact World.quiet_iff_hush.mp (hf (fun x=>(((RingOfIntegers.basis K)).repr x i:Ainf p)) k) F U hu hb
end Uniform
open Set
open scoped Pointwise
omit [Finite α] in
lemma hush_shell (g:α→Ainf p) (hg:∀ i a,phi i (g a)=g a)
    (k:ℕ) (b:Band) (hb:(p.val:ℝ)*b.a≤b.b)
    (h:∀ F:Frame S,w.proj F (F.slab b) g∈hush k) :
    w.QuietThrough g k:=by
  rw [World.quiet_iff_hush]
  intro F U hu hp
  change w.M.wact.e F U (w.x.wval g)∈hush k
  apply w.M.wact.shell_glue b.pos (q_gt p) hu hp _ (· ∈ hush k) (fun _ _=>add_mem)
  intro V hv _ j sh
  have t:=Model.scale_pos p j
  have sv:V ⊆ ((p.val:ℝ)^j)•F.slab b:=by
    intro q hq
    obtain ⟨r,rfl⟩:∃ r,((p.val:ℝ)^j)•r=q :=
      ⟨_,smul_inv_smul₀ t.ne' _⟩
    obtain ⟨g,g'⟩:=sh hq
    rw [zpow_add_one₀ (q_pos p).ne',mul_assoc] at g'
    exact smul_mem_smul_set ⟨(mul_lt_mul_iff_right₀ t).mp g,
      ((mul_lt_mul_iff_right₀ t).mp g').trans_le hb⟩
  rw [← w.M.wact.e_subset F hv ((F.slab_cell b).smul t) sv]
  apply Model.e_hush
  obtain ⟨d,hd,e⟩:=mem_hush.mp (h F)
  change Deep k d (w.M.wact.e F _ (w.x.wval g)) at e
  exact mem_hush.mpr ⟨_,mul_pos t hd,by simpa [w.M.phi_e F (F.slab_cell b),w.x.phi_wval,hg] using (deep_phi j).mpr e⟩
lemma Uniform.pad (h:Uniform p ϖ) (hw:w.Forward) (f bit:α→𝓞 K)
    (hf:∀ a,ϖ ∣ f a∨(p.val:𝓞 K) ∣ f a)
    (binary:∀ a,bit a=0∨bit a=1)
    (v:FinEmb K p) (b:Band) (hb:(p.val:ℝ)*b.a≤b.b)
    (ht:∀ F:Frame S,w.Tag F (F.slab b) v 1 (f+bit)) :
    w.Quiet bit:=by
  classical
  let g:α→Ainf p:=fun a=>if bit a=0 then 0 else 1
  have he:(fun a=>ghost 0 (g a))=fun a=>v (bit a):=by
    funext a;rcases binary a with h|h <;> simp [g,h]
  have hg:w.QuietThrough g 1:=by
    apply hush_shell g (by intro i a;simp only [g];split <;> simp) 1 b hb
    intro F
    rw [hush_one]
    change ‖ghost 0 (w.M.wact.e _ _ (w.x.wval g))‖ < 1
    rw [w.M.ghost_e F (F.slab_cell b),w.x.ghost_wval,he,zpow_zero,one_smul]
    have hit:=(w.tag_one F (F.slab_cell b) v _).mp (ht F)
    have e:(fun a=>v ((f+bit) a))=(fun a=>v (f a))+(fun a=>v (bit a)):=by
      ext;simp
    rw [e,map_add,map_add] at hit
    rw [eq_neg_of_add_eq_zero_right hit,norm_neg]
    refine ((w.M.contraction F (F.slab_cell b) _).trans
      (w.x.bound _ padRadius_pos.le (fun a=>le_padRadius v ?_))).trans_lt padRadius_lt
    apply (mem_padCenter ..).mp
    rcases hf a with ⟨x,e⟩|⟨x,e⟩ <;> rw [e] <;>
      apply Ideal.mul_mem_right <;> rw [mem_padCenter]
    · rw [h v];exact padRadius_lt
    · simpa using cp_p_lt p
  apply World.quiet_of_separation hw
  intro a b h
  refine ⟨g,hg,?_⟩
  rcases binary a with ha|ha <;> rcases binary b with hb|hb <;> simp [g,ha,hb] at *
open Sharp.Encoder
def layers (w:World S two α) (hw:w.Forward) (h:Uniform two ϖ) :
    Layers ϖ (padE K two) w where
  layer:=layer ϖ
  top:=top_unique (by intro x _;simp [mem_layer])
  anti _ _ le _ hx:=(mem_layer ..).mpr ((pow_dvd_pow _ le).trans ((mem_layer ..).mp hx))
  mul:=layer_mul
  stable n F U _:=stable w.M n F U
  step n x:=by
    rw [mem_layer,map_mul,Over.map_ofR,mem_layer,h.step]
  two_mem:=by
    rw [mem_layer,map_ofNat]
    simpa [two] using h.pow_dvd_p (A:=w.M.A)
  strict n x:=by
    rw [mem_layer,mem_layer,mem_layer,map_pow]
    exact h.strict n _
  saturated:=h.saturated
  silence:=h.silence hw
  quiet_const _ _:=World.quiet_of_separation hw _ (by simp)
  quiet_pi:=quiet_pi hw
  decode k f:=by simpa [two] using h.decode hw k f
  pad f bit hf binary v b hb:=h.pad hw f bit (by simpa [two]) binary v b (by simpa [two] using hb.le)
lemma encoderLocal:Local:=by
  intro K _ _ _
  obtain ⟨ϖ,h⟩:=exists_uniform_all K two
  exact ⟨ϖ,padE K two,padE_pos,fun w hw=>⟨layers w hw h⟩⟩
end OAI.NumberTheory.RankCircuits.Tint
end
section
namespace OAI.NumberTheory.RankCircuits.NSA
lemma portableHoist1 {α:Sort*} {P:α→Prop}
    (x x':α) (ex:x' ≍ x) (h:P x'):P x:=by
  obtain rfl:=eq_of_heq ex
  exact h
lemma portableHoist2 {α:Sort*} (β:α→Sort*) {P:∀ a,β a→Prop}
    (x:α) (y:β x) (x':α) (y':β x')
    (ex:x' ≍ x) (ey:y' ≍ y) (h:P x' y'):P x y:=by
  obtain rfl:=eq_of_heq ex
  obtain rfl:=eq_of_heq ey
  exact h
lemma portableHoist3 {α:Sort*} (β:α→Sort*) (γ:∀ a,β a→Sort*)
    {P:∀ a b,γ a b→Prop}
    (x:α) (y:β x) (z:γ x y) (x':α) (y':β x') (z':γ x' y')
    (ex:x' ≍ x) (ey:y' ≍ y) (ez:z' ≍ z) (h:P x' y' z'):P x y z:=by
  obtain rfl:=eq_of_heq ex
  obtain rfl:=eq_of_heq ey
  obtain rfl:=eq_of_heq ez
  exact h
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} [C.Wealth] {I:NSA.Obj.{3}}
namespace Zone
variable {A B:I→κ.Wire} {U V:∀ i,C.Zone (A i)} {W:∀ i,C.Zone (B i)}
    {f:∀ i,κ.Arr (A i) (B i)}
lemma rich_petit (ha:Petit A) (hu:Petit U) :
    Richly U:=by
  obtain ⟨P,r,g,hh⟩:=OnKernel.factor (OnKernel.and (Petit.knotted ha) (OnKernel.and (Petit.knotted hu) (OnKernel.all (R:=fun _ _=>True) (fun _ _=>trivial))))
  refine @(portableHoist2 (P:=fun A U=>Richly U) (fun A=>∀ i,C.Zone (A i)) A U (fun i=>A (r (g i))) (fun i=>U (r (g i))) (hoistAux (fun i=>(hh i).1)) (hoistAux (fun i=>(hh i).2.1)) ?_)
  have h:Richly (fun j=>U (r j)) :=
    rich_zone_iff.mpr ⟨by (exact (Petit.pull ha (ieval r) (Boxed.internal (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (isInternal_const (↑P) (Transfer.Prog.push ((_:(_:PUnit.{1})×Type 3)×Type 3) (fun ρ=>ρ.1.2→ρ.2) (NSA.Arr P.obj I) (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty ↑P) I) r)) (IsInternal.boxed IsInternal.id)))))),(Wealth.probe (by (exact (fun I_1=>plot_fun fun J r_1 x a=>Plot.app (ha.legal J) (Plot.app (legal_ieval_const r J) a))))).mpr (by (exact (fun I_1=>plot_fun fun J r_1 x a=>Plot.app (hu.legal J) (Plot.app (legal_ieval_const r J) a))))⟩
  exact h.pull g (by (exact (Boxed.internal (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (isInternal_const I (Transfer.Prog.push ((_:(_:PUnit.{1})×Type 3)×Type 3) (fun ρ=>ρ.1.2→ρ.2) (NSA.Arr I P.obj) (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) ↑P) g)) (IsInternal.boxed IsInternal.id))))))
lemma twoway_dim (hu:Richly U):TwoWay (fun i=>(U i).dim):=by
  obtain ⟨ha,hu⟩:=rich_zone_iff.mp hu
  revert U
  obtain ⟨P,r,g,hh⟩:=OnKernel.factor (OnKernel.and (Petit.knotted ha) (OnKernel.all (R:=fun _ _=>True) (fun _ _=>trivial)))
  refine @(portableHoist1 (P:=fun A=>∀ ⦃U:∀ i,C.Zone (A i)⦄, Richly U→(@HX.rplot G κ C I A U)→TwoWay (fun i=>(U i).dim))  A (fun i=>A (r (g i))) (hoistAux (fun i=>(hh i).1)) ?_)
  exact fun {_} _ h=>Wealth.length (a:=fun j=>A (r j)) g (by (exact (Boxed.internal (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (isInternal_const I (Transfer.Prog.push ((_:(_:PUnit.{1})×Type 3)×Type 3) (fun ρ=>ρ.1.2→ρ.2) (NSA.Arr I P.obj) (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) ↑P) g)) (IsInternal.boxed IsInternal.id)))))) (by (exact (fun I_1=>plot_fun fun J r_1 x a=>Plot.app (ha.legal J) (Plot.app (legal_ieval_const r J) a)))) h
lemma rich_prod (hu:Richly U) (hw:Richly W) :
    Richly (fun i=>(U i).prod (W i)):=by
  obtain ⟨ha,hu⟩:=rich_zone_iff.mp hu
  obtain ⟨hb,hw⟩:=rich_zone_iff.mp hw
  refine rich_zone_iff.mpr ⟨by (exact (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted ha)) (Petit.knotted hb)) fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Knobs.Coherent.legal_prod J) (Plot.app (ha.legal J) a)) (Plot.app (hb.legal J) a))),?_⟩
  revert U W
  obtain ⟨P,r,g,hh⟩:=OnKernel.factor (OnKernel.and (Petit.knotted ha) (OnKernel.and (Petit.knotted hb) (OnKernel.all (R:=fun _ _=>True) (fun _ _=>trivial))))
  refine @(portableHoist2 (P:=fun A B=>∀ ⦃U:∀ i,C.Zone (A i)⦄ ⦃W:∀ i,C.Zone (B i)⦄, Richly U→Richly W→(@HX.rplot G κ C I A U)→(@HX.rplot G κ C I B W)→C.rplot (fun i=>(U i).prod (W i))) (fun _=>I→κ.Wire) A B (fun i=>A (r (g i))) (fun i=>B (r (g i))) (hoistAux (fun i=>(hh i).1)) (hoistAux (fun i=>(hh i).2.1)) ?_)
  intros
  exact Wealth.prod (a:=fun j=>A (r j)) (b:=fun j=>B (r j))
    g (by (exact (Boxed.internal (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (isInternal_const I (Transfer.Prog.push ((_:(_:PUnit.{1})×Type 3)×Type 3) (fun ρ=>ρ.1.2→ρ.2) (NSA.Arr I P.obj) (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) ↑P) g)) (IsInternal.boxed IsInternal.id)))))) (by (exact (fun I_1=>plot_fun fun J r_1 x a=>Plot.app (ha.legal J) (Plot.app (legal_ieval_const r J) a)))) (by (exact (fun I_1=>plot_fun fun J r_1 x a=>Plot.app (hb.legal J) (Plot.app (legal_ieval_const r J) a)))) (by assumption) (by assumption)
lemma rich_both (hu:Richly U) (hb:Petit B) (hf:Petit f) :
    Richly (fun i=>(U i).image (f i))∧Richly (fun i=>(U i).ker (f i)):=by
  obtain ⟨ha,h⟩:=rich_zone_iff.mp hu
  rw [rich_zone_iff,rich_zone_iff]
  simp only [ha,hb,true_and]
  clear hu
  revert U
  obtain ⟨P,r,g,hh⟩:=OnKernel.factor (OnKernel.and (Petit.knotted ha) (OnKernel.and (Petit.knotted hb) (OnKernel.and (Petit.knotted hf) (OnKernel.all (R:=fun _ _=>True) (fun _ _=>trivial)))))
  refine @(portableHoist3 (P:=fun A B f=>∀ ⦃U:∀ i,C.Zone (A i)⦄, (@HX.rplot G κ C I A U)→C.rplot (fun i=>(U i).image (f i))∧(@HX.rplot G κ C I A (fun i=>(U i).ker (f i)))) (fun _=>I→κ.Wire) (fun A B=>∀ i,κ.Arr (A i) (B i)) A B f (fun i=>A (r (g i))) (fun i=>B (r (g i))) (fun i=>f (r (g i))) (hoistAux (fun i=>(hh i).1)) (hoistAux (fun i=>(hh i).2.1)) (hoistAux (fun i=>(hh i).2.2.1)) ?_)
  exact fun {_} h=>Wealth.imageKer g (fun j=>f (r j))
    (by (exact (Boxed.internal (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (isInternal_const I (Transfer.Prog.push ((_:(_:PUnit.{1})×Type 3)×Type 3) (fun ρ=>ρ.1.2→ρ.2) (NSA.Arr I P.obj) (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) ↑P) g)) (IsInternal.boxed IsInternal.id)))))) (by (exact (fun I_1=>plot_fun fun J r_1 x a=>Plot.app (ha.legal J) (Plot.app (legal_ieval_const r J) a)))) (by (exact (fun I_1=>plot_fun fun J r_1 x a=>Plot.app (hb.legal J) (Plot.app (legal_ieval_const r J) a)))) (by (exact (fun I_1=>plot_fun fun J r_1 x a=>Plot.app (hf.legal J) (Plot.app (legal_ieval_const r J) a)))) h
lemma rich_image (hu:Richly U) (hb:Petit B) (hf:Petit f) :
    Richly (fun i=>(U i).image (f i)):=(rich_both hu hb hf).1
lemma rich_ker (hu:Richly U) (hb:Petit B) (hf:Petit f) :
    Richly (fun i=>(U i).ker (f i)):=(rich_both hu hb hf).2
lemma rich_inf (hu:Richly U) (hv:Richly V) :
    Richly (fun i=>U i⊓V i):=by
  have:=(rich_zone_iff.mp hu).1
  change Richly (fun i=>(((U i).prod (V i)).ker (Knobs.sub _)).image (Knobs.fst ..))
  (exact (rich_image (rich_ker (rich_prod hu hv) this (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted this)) fun I_1=>plot_fun fun J r x a=>Plot.app (Knobs.legal_sub J) (Plot.app (this.legal J) a))) this (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted this)) fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Knobs.Coherent.legal_fst J) (Plot.app (this.legal J) a)) (Plot.app (this.legal J) a))))
lemma rich_sup (hu:Richly U) (hv:Richly V) :
    Richly (fun i=>U i⊔V i):=by
  have:=(rich_zone_iff.mp hu).1
  change Richly (fun i=>((U i).prod (V i)).image (Knobs.add _))
  (exact (rich_image (rich_prod hu hv) this (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted this)) fun I_1=>plot_fun fun J r x a=>Plot.app (Knobs.legal_add J) (Plot.app (this.legal J) a))))
end Zone
namespace Obj.Sub
variable {X:I→C.Obj} {U V:∀ i,(X i).Sub} {W:∀ i,C.Zone (X i).wire}
lemma rich_petit (hx:Petit X) (hu:Petit U) :
    Richly U:=rich_sub_iff.mpr (by (exact (Zone.rich_petit (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hx)) fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hx.legal J) a)) (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hx)) (Petit.knotted hu)) fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (legal_zone J) (Plot.app (hx.legal J) a)) (Plot.app (hu.legal J) a)))))
omit [C.Wealth] in
lemma rich_zone (hu:Richly U):Richly (fun i=>(U i).zone) :=
  rich_sub_iff.mp hu
omit [C.Wealth] in
lemma rich_mk (hw:Richly W) (lo:∀ i,(X i).den≤W i)
    (hi:∀ i,W i≤(X i).num) :
    Richly (fun i=>(⟨W i,lo i,hi i⟩:(X i).Sub)):=rich_sub_iff.mpr hw
lemma rich_inf (hu:Richly U) (hv:Richly V) :
    Richly (fun i=>U i⊓V i) :=
  rich_sub_iff.mpr (Zone.rich_inf (rich_zone hu) (rich_zone hv))
lemma rich_sup (hu:Richly U) (hv:Richly V) :
    Richly (fun i=>U i⊔V i) :=
  rich_sub_iff.mpr (Zone.rich_sup (rich_zone hu) (rich_zone hv))
lemma rich_hull (hx:Petit X) (hw:Richly W) :
    Richly (fun i=>(X i).hull (W i)):=by unfold hull;(exact (rich_mk (Zone.rich_sup (Zone.rich_inf hw (Zone.rich_petit (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hx)) fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hx.legal J) a)) (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hx)) fun I_1=>plot_fun fun J r x a=>Plot.app (legal_num J) (Plot.app (hx.legal J) a)))) (Zone.rich_petit (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hx)) fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hx.legal J) a)) (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hx)) fun I_1=>plot_fun fun J r x a=>Plot.app (legal_den J) (Plot.app (hx.legal J) a)))) (fun i=>hull._proof_1 (X i) (W i)) fun i=>hull._proof_2 (X i) (W i)))
lemma twoway_dim (hx:Petit X) (hu:Richly U) :
    TwoWay (fun i=>(U i).dim):=by unfold dim;(exact (TwoWay.sub (Zone.twoway_dim (rich_zone hu)) (Zone.twoway_dim (Zone.rich_petit (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hx)) fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hx.legal J) a)) (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hx)) fun I_1=>plot_fun fun J r x a=>Plot.app (legal_den J) (Plot.app (hx.legal J) a))))))
lemma twoway_leak (hx:Petit X) (hu:Richly U) (hv:Richly V) :
    TwoWay (fun i=>(U i).leak (V i)):=by unfold leak;(exact (TwoWay.sub (twoway_dim hx hu) (twoway_dim hx (rich_inf hu hv))))
end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} [C.Wealth] {I:NSA.Obj.{3}}
variable {X Y Z:I→C.Obj} {U:∀ i,(X i).Sub} {V:∀ i,(Y i).Sub}
variable (hx:Petit X) (hy:Petit Y) (hz:Petit Z) (hu:Richly U) (hv:Richly V)
namespace Descends
variable {f:∀ i,κ.Arr (X i).wire (Y i).wire}
    (hf:Petit f) (q:∀ i,Descends (X i) (Y i) (f i))
include hx hy hf
include hu in
lemma rich_push:Richly (fun i=>(q i).push (U i)):=by unfold push;(exact (Obj.Sub.rich_mk (Zone.rich_sup (Zone.rich_image (Obj.Sub.rich_zone hu) (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hy)) fun I_1=>plot_fun fun J r x a=>Plot.app (Obj.legal_wire J) (Plot.app (hy.legal J) a)) hf) (Zone.rich_petit (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hy)) fun I_1=>plot_fun fun J r x a=>Plot.app (Obj.legal_wire J) (Plot.app (hy.legal J) a)) (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hy)) fun I_1=>plot_fun fun J r x a=>Plot.app (Obj.legal_den J) (Plot.app (hy.legal J) a)))) (fun i=>push._proof_1 (U i)) fun i=>push._proof_2 (q i) (U i)))
end Descends
namespace Obj.Sub
include hu hv in
lemma rich_prod:Richly (fun i=>(U i).prod (V i)):=by unfold prod;(exact (rich_mk (Zone.rich_prod (rich_zone hu) (rich_zone hv)) (fun i=>prod._proof_1 (U i) (V i)) fun i=>prod._proof_2 (U i) (V i)))
variable {R:∀ i,((HX.Obj.prod (X i) (Y i))).Sub} (hr:Richly R)
include hx hy hr
lemma rich_dom:Richly (fun i=>(R i).dom):=by unfold dom;(exact (Descends.rich_push (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hx)) (Petit.knotted hy)) fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J) (Plot.app (legal_wire J) (Plot.app (hx.legal J) a))) (Plot.app (legal_wire J) (Plot.app (hy.legal J) a)))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_prod J) (Plot.app (legal_wire J) (Plot.app (hx.legal J) a))) (Plot.app (legal_wire J) (Plot.app (hy.legal J) a))) (Plot.app (legal_num J) (Plot.app (hx.legal J) a))) (Plot.app (legal_num J) (Plot.app (hy.legal J) a)))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_prod J) (Plot.app (legal_wire J) (Plot.app (hx.legal J) a))) (Plot.app (legal_wire J) (Plot.app (hy.legal J) a))) (Plot.app (legal_den J) (Plot.app (hx.legal J) a))) (Plot.app (legal_den J) (Plot.app (hy.legal J) a)))) (plot_proof fun i=>Obj.prod._proof_1 (X (x i)) (Y (x i)))) hx hr (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hx)) (Petit.knotted hy)) fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Knobs.Coherent.legal_fst J) (Plot.app (legal_wire J) (Plot.app (hx.legal J) a))) (Plot.app (legal_wire J) (Plot.app (hy.legal J) a))) fun i=>Descends.fst (X i) (Y i)))
lemma rich_range:Richly (fun i=>(R i).range):=by unfold range;(exact (Descends.rich_push (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hx)) (Petit.knotted hy)) fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J) (Plot.app (legal_wire J) (Plot.app (hx.legal J) a))) (Plot.app (legal_wire J) (Plot.app (hy.legal J) a)))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_prod J) (Plot.app (legal_wire J) (Plot.app (hx.legal J) a))) (Plot.app (legal_wire J) (Plot.app (hy.legal J) a))) (Plot.app (legal_num J) (Plot.app (hx.legal J) a))) (Plot.app (legal_num J) (Plot.app (hy.legal J) a)))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_prod J) (Plot.app (legal_wire J) (Plot.app (hx.legal J) a))) (Plot.app (legal_wire J) (Plot.app (hy.legal J) a))) (Plot.app (legal_den J) (Plot.app (hx.legal J) a))) (Plot.app (legal_den J) (Plot.app (hy.legal J) a)))) (plot_proof fun i=>Obj.prod._proof_1 (X (x i)) (Y (x i)))) hy hr (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hx)) (Petit.knotted hy)) fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Knobs.Coherent.legal_snd J) (Plot.app (legal_wire J) (Plot.app (hx.legal J) a))) (Plot.app (legal_wire J) (Plot.app (hy.legal J) a))) fun i=>Descends.snd (X i) (Y i)))
include hu in
lemma rich_relImage:Richly (fun i=>(R i).relImage (U i)):=by unfold relImage;(exact (rich_range hx hy (rich_inf hr (rich_prod hu (rich_petit hy (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hy)) fun I_1=>plot_fun fun J r x a=>Plot.app (legal_top J) (Plot.app (hy.legal J) a)))))))
include hv in
lemma rich_relPreimage:Richly (fun i=>(R i).relPreimage (V i)):=by
  unfold relPreimage;(exact (rich_dom hx hy (rich_inf hr (rich_prod (rich_petit hx (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hx)) fun I_1=>plot_fun fun J r x a=>Plot.app (legal_top J) (Plot.app (hx.legal J) a))) hv))))
include hz
end Obj.Sub
namespace Hom
variable {f:∀ i,(HX.Hom (X i) (Y i))} (hf:Richly (fun i=>(f i).graph))
include hx hy hf
include hu in
lemma rich_image:Richly (fun i=>(f i).image (U i)):=by unfold image;(exact (Obj.Sub.rich_relImage hx hy hu hf))
include hv in
lemma rich_preimage:Richly (fun i=>(f i).preimage (V i)):=by unfold preimage;(exact (Obj.Sub.rich_relPreimage hx hy hv hf))
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
section
section
section
namespace OAI.NumberTheory.RFS
private lemma cyclic_power {r x:ℝ} (hx:0<x)
    (hm:x∈AddSubgroup.closure ({r}:Set ℝ)) :
    ∃ n:ℕ,0<n∧x=n * |r| := by
  rw [← AddSubgroup.zmultiples_eq_closure] at hm
  obtain ⟨k,rfl⟩:=hm
  change 0<k•r at hx
  have e:k•r=k.natAbs * |r| := by
    rw [← abs_of_pos hx,zsmul_eq_mul,abs_mul]
    simp
  refine ⟨k.natAbs, ?_,e⟩
  exact_mod_cast pos_of_mul_pos_left (e ▸ hx) (abs_nonneg _)
private lemma two_logs {p q:Nat.Primes} (hne:p.val<q.val)
    (H:AddSubgroup ℝ) (hp:Real.log p.val∈H) (hq:Real.log q.val∈H) :
    Dense (H:Set ℝ):=by
  have casesH:=H.dense_or_isCyclic
  simp_rw [H.isAddCyclic_iff_exists_zmultiples_eq,AddSubgroup.zmultiples_eq_closure] at casesH
  rcases casesH with h|⟨r,rfl⟩
  · exact h
  have hp1:(1:ℝ)<p.val:=by exact_mod_cast p.prop.one_lt
  have hq1:(1:ℝ)<q.val:=by exact_mod_cast q.prop.one_lt
  obtain ⟨m,hm,em⟩:=cyclic_power (Real.log_pos hp1) hp
  obtain ⟨n, -, en⟩:=cyclic_power (Real.log_pos hq1) hq
  have e:(p.val:ℝ)^n=(q.val:ℝ)^m:=by
    apply Real.log_injOn_pos (pow_pos (zero_lt_one.trans hp1) _) (pow_pos (zero_lt_one.trans hq1) _)
    change Real.log ((p.val:ℝ)^n)=Real.log ((q.val:ℝ)^m)
    rw [Real.log_pow,Real.log_pow,em,en]
    ring
  have E:p.val^n=q.val^m:=by exact_mod_cast e
  have h:q.val ∣ p.val^n:=E.symm ▸ dvd_pow_self _ hm.ne'
  exact (hne.not_ge (Nat.le_of_dvd p.prop.pos (q.prop.dvd_of_dvd_pow h))).elim
lemma dense_differences (P:ℝ→Prop) (nn:∀ {x},P x→0≤x)
    (sub:∀ {x y},P x→P y→y≤x→P (x-y))
    (logs:∀ n:ℕ, ∃ p:Nat.Primes,n<p.val∧P (Real.log p.val))
    {x:ℝ} (hx:0≤x) :
    x∈closure {z | x≤z∧P z}:=by
  obtain ⟨p, -, hp⟩:=logs 0
  obtain ⟨q,hne,hq⟩:=logs p.val
  have zero:P 0:=by simpa using sub hp hp le_rfl
  have add {y z} (hy:P y) (hz:P z):P (y+z):=by
    obtain ⟨n,hn⟩:=exists_nat_gt (Real.exp (y+z))
    obtain ⟨r,hg,hr⟩:=logs n
    have h:y+z<Real.log r.val:=Real.lt_log_iff_exp_lt (by exact_mod_cast r.prop.pos) |>.mpr
      (hn.trans (by exact_mod_cast hg))
    have k:=sub (sub hr hy (by linarith [nn hz])) hz (by linarith)
    have e:=sub hr k (by linarith [nn hy,nn hz])
    rwa [sub_sub,sub_sub_cancel] at e
  let H:AddSubgroup ℝ :=
    { carrier:={z | ∃ a b,P a∧P b∧z=a - b}
      zero_mem':=⟨0,0,zero,zero,(sub_self _).symm⟩
      neg_mem':=by
        rintro _ ⟨a,b,ha,hb,rfl⟩
        exact ⟨b,a,hb,ha,neg_sub ..⟩,add_mem':=by
        rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
        exact ⟨a+c,b+d,add ha hc,add hb hd,by ring⟩ }
  have dense:=two_logs hne H ⟨_,_,hp,zero,(sub_zero _).symm⟩ ⟨_,_,hq,zero,(sub_zero _).symm⟩
  refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
  obtain ⟨z,hz,h₁,h₂⟩:=dense.exists_between (show x<x+ε by linarith)
  refine ⟨z,⟨h₁.le, ?_⟩,by rw [Real.dist_eq,abs_lt];constructor <;> linarith⟩
  obtain ⟨a,b,ha,hb,rfl⟩:=hz
  exact sub ha hb (by linarith)
end OAI.NumberTheory.RFS
end
end
end
section
section
section
namespace OAI.NumberTheory.RFS.Menu
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square
variable {M:Menu} {t x y z:ℝ} {l l':List M}
def Path (t x y:ℝ) (l:List M):Prop :=
  Stamp.Tiles t (Real.exp x) (Real.exp y) (l.map Subtype.val)
lemma path_nil:Path t x y ([]:List M)↔x=y:=Real.exp_eq_exp
lemma path_cons {s:M} :
    Path t x y (s :: l)↔s.val.t=t∧s.val.a=Real.exp x ∧
      Path t (x+s.val.ell) y l:=by
  rw [Path,List.map_cons,Stamp.Tiles,Path]
  refine and_congr_right (fun _=>and_congr_right (fun ha => ?_))
  rw [Real.exp_add,Band.ell,Real.exp_log (div_pos s.val.pos' s.val.pos),
    ← ha,mul_div_cancel₀ _ s.val.pos.ne']
lemma Path.append (h:Path t x y l) (k:Path t y z l') :
    Path t x z (l ++ l'):=by
  induction l generalizing x with
  | nil =>
    rw [List.nil_append,path_nil.mp h]
    exact k
  | cons s l ih =>
    obtain ⟨ht,ha,hl⟩:=path_cons.mp h
    exact path_cons.mpr ⟨ht,ha,ih hl⟩
lemma Path.width (h:Path t x y l) :
    (l.map (fun s=>s.val.width)).sum=t*(y-x):=by
  induction l generalizing x with
  | nil=>simp [path_nil.mp h]
  | cons s l ih =>
    obtain ⟨ht, -, hl⟩:=path_cons.mp h
    rw [List.map_cons,List.sum_cons,ih hl,Stamp.width,ht]
    ring
private lemma short (all:∀ s,s∈M) (ht:0<t)
    (h:x<y) (he:y≤x+Real.log 2) :
    ∃ l:List M,Path t x y l:=by
  let s:Stamp :=
    { a:=Real.exp x
      b:=Real.exp y
      pos:=Real.exp_pos _
      lt:=Real.exp_lt_exp.mpr h
      t:=t
      t_pos:=ht
      b_le:=by simpa [Real.exp_add,Real.exp_log (by norm_num:(0:ℝ)<2),mul_comm] using Real.exp_le_exp.mpr he }
  exact ⟨[⟨s,all s⟩],by rw [Path,List.map_cons,Stamp.Tiles];exact ⟨rfl,rfl,rfl⟩⟩
lemma exists_path (all:∀ s,s∈M) (ht:0<t) (h:x≤y) :
    ∃ l:List M,Path t x y l:=by
  have pos:0<Real.log 2:=Real.log_pos (by norm_num)
  obtain ⟨n,hn⟩:=exists_nat_gt ((y-x)/Real.log 2)
  rw [div_lt_iff₀ pos] at hn
  induction n generalizing x with
  | zero=>push_cast at hn;linarith
  | succ n ih =>
    push_cast at hn
    rcases h.eq_or_lt with he|he
    · exact ⟨[],path_nil.mpr he⟩
    by_cases k:y≤x+Real.log 2
    · exact short all ht he k
    obtain ⟨l,hl⟩:=short all ht (show x<x+Real.log 2 by linarith) le_rfl
    obtain ⟨q,hq⟩:=ih (le_of_not_ge k) (by linarith)
    exact ⟨_,hl.append hq⟩
def Exact (t:ℝ) (f:M→ℝ) (r z:ℝ):Prop :=
  ∀ (x:ℝ) (l:List M),Path t x (x+z) l→(l.map f).sum=t*z*r
private lemma exact_sub (all:∀ s,s∈M) (ht:0<t)
    {f:M→ℝ} {r:ℝ} (hy:Exact t f r y) (hz:Exact t f r z) (hz0:0≤z) :
    Exact t f r (y-z):=by
  intro x l hl
  obtain ⟨q,hq⟩:=exists_path all ht (show x+(y-z)≤x+(y-z)+z by linarith)
  have k:=hl.append hq
  rw [show x+(y-z)+z=x+y by ring] at k
  have e:=hy _ _ k
  rw [List.map_append,List.sum_append,hz _ _ hq] at e
  linarith
lemma lock (all:∀ s,s∈M) (s:M)
    (f:M→ℝ) (nn:∀ s,0≤f s) (bd:∀ s,f s ≤ s.val.width)
    (r:ℝ) (logs:∀ n:ℕ, ∃ p:Nat.Primes,n<p.val ∧
      Exact s.val.t f r (Real.log p.val)) :
    f s=s.val.width*r:=by
  let t:=s.val.t
  have ht:0<t:=s.val.t_pos
  let P:=fun z=>0≤z∧Exact t f r z
  have d:s.val.ell∈closure {z | s.val.ell≤z∧P z}:=by
    refine dense_differences P (fun h=>h.1)
      (fun h k e=>⟨sub_nonneg.mpr e,exact_sub all ht h.2 k.2 k.1⟩) ?_ s.val.ell_pos.le
    intro n
    obtain ⟨p,hp,e⟩:=logs n
    exact ⟨p,hp,Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le),e⟩
  let G:={z | f s≤t*z*r} ∩ {z | t*z*r≤f s+t*(z-s.val.ell)}
  have c:IsClosed G:=(isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_le (by fun_prop) (by fun_prop))
  suffices e:{z | s.val.ell≤z∧P z} ⊆ G by
    obtain ⟨h1,h2⟩:=closure_minimal e c d
    exact le_antisymm h1 (by simpa [Stamp.width,t] using h2)
  rintro z ⟨hz, -, he⟩
  let x:=Real.log s.val.a
  obtain ⟨l,h⟩:=exists_path all ht (add_le_add_right hz x)
  have w:=he x (s :: l)
    (path_cons.mpr ⟨rfl,(Real.exp_log s.val.pos).symm,h⟩)
  rw [List.map_cons,List.sum_cons] at w
  constructor
  · rw [Set.mem_ofPred, ← w]
    exact le_add_of_nonneg_right (List.sum_nonneg (by
      intro y hy;obtain ⟨i, -, rfl⟩:=List.mem_map.mp hy;exact nn _))
  · rw [Set.mem_ofPred, ← w, ← add_sub_add_left_eq_sub z s.val.ell x, ← h.width]
    exact add_le_add le_rfl (List.sum_le_sum (fun i _=>bd i))
end OAI.NumberTheory.RFS.Menu
end
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g:Scale} {A:Arena g} {V:A.Obj}
namespace Pt
variable (X Y Z W:V.Pt)
@[simp] theorem d_shift_shift (a:g.R):(X.shift a).d (Y.shift a)=X.d Y:=by
  apply (sq_eq_sq₀ (d_nonneg ..) (d_nonneg ..)).mp
  let apt0:=X.joint Y
  refine Joint.stat_eq apt0 (Joint.stat_d apt0 (Joint.rep_shift apt0 a apt0.rep_X) (Joint.rep_shift apt0 a apt0.rep_Y)) (Joint.stat_d apt0 apt0.rep_X apt0.rep_Y) (Joint.last apt0 _ ?_)
  intro x y;norm_num
@[simp] theorem d_smul (t:g.R):(t•X).d (t•Y)=max t 0*X.d Y:=by
  apply (sq_eq_sq₀ (d_nonneg ..) (mul_nonneg (le_max_right ..) (d_nonneg ..))).mp
  rw [mul_pow]
  let apt0:=X.joint Y
  refine Joint.stat_eq apt0 (Joint.stat_d apt0 (apt0.rep_smul t apt0.rep_X) (apt0.rep_smul t apt0.rep_Y)) (apt0.stat_mul (max t 0^2) (Joint.stat_d apt0 apt0.rep_X apt0.rep_Y)) (Joint.last apt0 _ ?_)
  intro x y;ring
@[simp] theorem norm_smul (t:g.R):(t•X).norm=max t 0*X.norm:=by
  simpa using X.d_smul 0 t
lemma norm_add_sq :
    (X+Y).norm^2=X.norm^2+Y.norm^2+2*X.pair Y:=by
  let apt0:=X.joint Y
  refine Joint.stat_eq apt0 (Joint.stat_norm apt0 (apt0.rep_add apt0.rep_X apt0.rep_Y)) (apt0.stat_add (apt0.stat_add (Joint.stat_norm apt0 apt0.rep_X) (Joint.stat_norm apt0 apt0.rep_Y)) (apt0.stat_mul 2 (apt0.stat_pair apt0.rep_X apt0.rep_Y))) (Joint.last apt0 _ ?_)
  intro x y;ring
lemma pair_superadd_right :
    X.pair Y+X.pair Z≤X.pair (Y+Z):=by
  simpa only [pair_comm] using Y.pair_superadd Z X
lemma d_add_sq :
    (X+Z).d (Y+W)^2≤X.d Y^2+Z.d W^2 +
      2*(X.pair Z+Y.pair W - X.pair W - Y.pair Z):=by
  simp only [d_sq,norm_add_sq]
  linarith [X.pair_superadd Z (Y+W),X.pair_superadd_right Y W,Z.pair_superadd_right Y W,Y.pair_comm Z]
lemma pair_diff_cs :
    X.pair Z+Y.pair W - X.pair W - Y.pair Z≤X.d Y*Z.d W:=by
  rcases (X.d_nonneg Y).eq_or_lt with h|h
  · rw [(d_eq_zero ..).mp h.symm,d_self];norm_num
  rcases (Z.d_nonneg W).eq_or_lt with k|k
  · rw [(d_eq_zero ..).mp k.symm,d_self];norm_num
  have f:=(sq_nonneg _).trans
    (d_add_sq (Z.d W•X) (Z.d W•Y) (X.d Y•W) (X.d Y•Z))
  simp only [d_smul,pair_smul,smul_pair,max_eq_left h.le,max_eq_left k.le,W.d_comm Z] at f
  (apply le_of_mul_le_mul_left _ (mul_pos h k);linarith only [f])
lemma d_quad :
    X.d W^2+Y.d Z^2≤X.d Z^2+Y.d W^2+2*X.d Y*Z.d W:=by
  simp only [d_sq]
  linarith [X.pair_diff_cs Y Z W]
lemma d_triangle:X.d Z≤X.d Y+Y.d Z:=by
  (apply le_of_sq_le_sq _ (add_nonneg (X.d_nonneg Y) (Y.d_nonneg Z));linarith [X.d_quad Y Y Z,sq_nonneg (Y.d Y)])
lemma d_add:(X+Z).d (Y+W)≤X.d Y+Z.d W:=by
  (apply le_of_sq_le_sq _ (add_nonneg (X.d_nonneg Y) (Z.d_nonneg W));linarith [X.d_add_sq Y Z W,X.pair_diff_cs Y Z W])
lemma abs_pair_diff :
    |X.pair Z+Y.pair W - X.pair W - Y.pair Z| ≤ X.d Y*Z.d W:=by
  have h:=X.pair_diff_cs Y W Z
  rw [W.d_comm Z] at h
  (simp only [abs_le,abs_lt] at *; constructor <;> linarith [X.pair_diff_cs Y Z W])
lemma abs_pair_sub :
    |X.pair Z - Y.pair Z| ≤ X.d Y*Z.norm:=by
  simpa using X.abs_pair_diff Y Z 0
lemma abs_pair :
    |X.pair Y| ≤ X.norm*Y.norm:=by simpa using X.abs_pair_sub 0 Y
lemma abs_d_sub : |X.d Z - Y.d Z| ≤ X.d Y:=by
  (simp only [abs_le,abs_lt] at *; constructor <;> linarith [X.d_triangle Y Z,Y.d_triangle X Z,Y.d_comm X])
lemma d_le:X.d Y≤X.norm+Y.norm:=by simpa using X.d_triangle 0 Y
lemma norm_add:(X+Y).norm≤X.norm+Y.norm:=by simpa using X.d_add 0 Y 0
lemma d_add_right:(X+Z).d (Y+Z)≤X.d Y:=by simpa using X.d_add Y Z Z
section
variable {t:g.R} (h:0≤t) (k:t≤1)
include h k
lemma pair_seg :
    (1-t)*X.pair Z+t*Y.pair Z≤(X.seg Y t).pair Z:=by
  rw [seg_eq X Y h k]
  simpa [max_eq_left h,max_eq_left (sub_nonneg.mpr k)] using
    pair_superadd ((1-t)•X) (t•Y) Z
lemma norm_seg_sq :
    (X.seg Y t).norm^2=(1-t)*X.norm^2+t*Y.norm^2 - t*(1-t)*X.d Y^2:=by
  let apt0:=X.joint Y
  refine Joint.stat_eq apt0 (Joint.stat_norm apt0 (Joint.rep_seg apt0 t apt0.rep_X apt0.rep_Y)) (Joint.stat_sub apt0 (apt0.stat_add (apt0.stat_mul (1 - t) (Joint.stat_norm apt0 apt0.rep_X)) (apt0.stat_mul t (Joint.stat_norm apt0 apt0.rep_Y))) (apt0.stat_mul (t*(1 - t)) (Joint.stat_d apt0 apt0.rep_X apt0.rep_Y))) (Joint.last apt0 _ ?_)
  intro x y
  rw [max_eq_left h,min_eq_left k]
  ring
lemma d_seg_sq :
    (X.seg Y t).d Z^2≤(1-t)*X.d Z^2+t*Y.d Z^2 - t*(1-t)*X.d Y^2:=by
  rw [d_sq,norm_seg_sq _ _ h k,d_sq X Z,d_sq Y Z]
  linarith [X.pair_seg Y Z h k]
lemma d_seg_same {s:g.R} (p:0 ≤ s) (q:s≤1) :
    (X.seg Y t).d (X.seg Y s) = |t-s| * X.d Y:=by
  apply (sq_eq_sq₀ (d_nonneg ..) (by exact mul_nonneg (abs_nonneg _) (X.d_nonneg Y))).mp
  rw [mul_pow,sq_abs]
  let apt0:=X.joint Y
  refine Joint.stat_eq apt0 (Joint.stat_d apt0 (Joint.rep_seg apt0 t apt0.rep_X apt0.rep_Y) (Joint.rep_seg apt0 s apt0.rep_X apt0.rep_Y)) (apt0.stat_mul ((t - s)^2) (Joint.stat_d apt0 apt0.rep_X apt0.rep_Y)) (Joint.last apt0 _ ?_)
  intro x y
  rw [max_eq_left h,min_eq_left k,max_eq_left p,min_eq_left q]
  ring
lemma d_seg_start:(X.seg Y t).d X=t*X.d Y:=by
  simpa [abs_of_nonneg h] using X.d_seg_same Y h k (s:=0) le_rfl zero_le_one
lemma d_seg_diag_sq_gap :
    (X.seg Y t).d (Z.seg W t)^2 ≤
      (1-t)*X.d Z^2+t*Y.d W^2 - t*(1-t)*(X.d Y - Z.d W)^2:=by
  have f :=
    X.d_seg_sq Y (Z.seg W t) h k
  have f₁:=mul_le_mul_of_nonneg_left (Z.d_seg_sq W X h k) (sub_nonneg.mpr k)
  have f₂:=mul_le_mul_of_nonneg_left (Z.d_seg_sq W Y h k) h
  have f₃:=mul_le_mul_of_nonneg_left (X.d_quad Y Z W) (mul_nonneg h (sub_nonneg.mpr k))
  simp only [d_comm] at f f₁ f₂ f₃ ⊢
  linarith only [f,f₁,f₂,f₃]
lemma d_seg_diag_sq :
    (X.seg Y t).d (Z.seg W t)^2≤(1-t)*X.d Z^2+t*Y.d W^2 :=
  (d_seg_diag_sq_gap X Y Z W h k).trans
    (sub_le_self _ (mul_nonneg (mul_nonneg h (sub_nonneg.mpr k)) (sq_nonneg _)))
end
lemma d_sort :
    (X⊓Y).d (Z⊓W)^2+(X⊔Y).d (Z⊔W)^2≤X.d Z^2+Y.d W^2:=by
  have aux (U U':V.Pt) :
      (U⊓U').norm^2+(U⊔U').norm^2=U.norm^2+U'.norm^2:=by
    let apt0:=U.joint U'
    refine Joint.stat_eq apt0 (apt0.stat_add (Joint.stat_norm apt0 (apt0.rep_inf apt0.rep_X apt0.rep_Y)) (Joint.stat_norm apt0 (apt0.rep_sup apt0.rep_X apt0.rep_Y))) (apt0.stat_add (Joint.stat_norm apt0 apt0.rep_X) (Joint.stat_norm apt0 apt0.rep_Y)) (Joint.last apt0 _ ?_)
    intro x y
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,add_comm]
  simp only [d_sq]
  linarith [aux X Y,aux Z W,pair_sort X Z Y W]
lemma d_sup:(X⊔Z).d (Y⊔Z)≤X.d Y:=by
  have h:=d_sort X Z Y Z
  rw [d_self] at h
  (apply le_of_sq_le_sq _ (X.d_nonneg Y);linarith [sq_nonneg ((X⊓Z).d (Y⊓Z))])
lemma d_inf:(X⊓Z).d (Y⊓Z)≤X.d Y:=by
  have h:=d_sort X Z Y Z
  rw [d_self] at h
  (apply le_of_sq_le_sq _ (X.d_nonneg Y);linarith [sq_nonneg ((X⊔Z).d (Y⊔Z))])
end Pt
end OAI.NumberTheory.RankCircuits.Arena
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open scoped BigOperators
open Gems OAI.NumberTheory.EllipticRank.Inv Arrow
namespace Combo
structure Mix (a b:ℝ):Prop where
  ha:0≤a
  hb:0≤b
  sum:a+b=1
def Reading (a b x y z:ℝ):=z=a*x+b*y
variable {a b:ℝ} {x y z x' y' z':ℝ}
namespace Reading
lemma add (h:Reading a b x y z) (h':Reading a b x' y' z') :
    Reading a b (x+x') (y+y') (z+z'):=by
  unfold Reading at *
  rw [h,h']
  ring
lemma sub (h:Reading a b x y z) (h':Reading a b x' y' z') :
    Reading a b (x-x') (y-y') (z-z'):=by
  unfold Reading at *
  rw [h,h']
  ring
lemma mul (h:Reading a b x y z) (c:ℝ) :
    Reading a b (c*x) (c*y) (c*z):=by
  unfold Reading at *
  rw [h]
  ring
lemma expect {ι:Type} [Fintype ι] {x y z:ι→ℝ}
    (h:∀ i,Reading a b (x i) (y i) (z i)) :
    Reading a b (𝔼 i,x i) (𝔼 i,y i) (𝔼 i,z i):=by
  unfold Reading at *
  simp_rw [h,Finset.expect_add_distrib,Finset.mul_expect]
end Reading
namespace Mix
lemma const (w:Mix a b):Reading a b x x x:=by
  unfold Reading
  rw [← add_mul,w.sum,one_mul]
lemma le (w:Mix a b) (hx:x≤x') (hy:y≤y')
    (h:Reading a b x y z) (h':Reading a b x' y' z'):z≤z':=by
  unfold Reading at *
  rw [h,h']
  exact add_le_add (mul_le_mul_of_nonneg_left hx w.ha) (mul_le_mul_of_nonneg_left hy w.hb)
end Mix
end Combo
open Combo
section direct
variable {a b:ℝ} {t:Script} {r:Shard} {x:Cast t r} {p q:t.Price r}
private lemma direct_mix (w:Combo.Mix a b) (hp:x.Direct p) (hq:x.Direct q) :
    x.Direct (a•p+b•q) where
  plain t h good:=by
    change a*p _+b*q _=_
    rw [hp.plain _ h good,hq.plain _ h good, ← add_mul,w.sum,one_mul]
  winner j:=by
    refine w.le (hp.winner j) (hq.winner j) w.const ?_
    apply Reading.add _ w.const
    apply Reading.sub
    · apply Reading.add w.const
      apply Reading.mul
      rfl
    · apply Reading.mul
      apply Reading.expect
      intro;rfl
end direct
private lemma echo_mix {a b:ℝ} {t:Script} {r:Shard} {p q:t.Price r}
    (w:Combo.Mix a b) {L:Lyric (t.S r)} {X Y A B C D:t.Mark} {i j k:ℝ}
    (hp:L.Echo (t.lyr r p) i X Y A B C D)
    (hq:L.Echo (t.lyr r q) j X Y A B C D) (h:Reading a b i j k) :
    L.Echo (t.lyr r (a•p+b•q)) k X Y A B C D:=by
  unfold Lyric.Echo at *
  refine w.le hp hq ?_ ?_
  · rfl
  · apply Reading.add _ h
    apply Reading.add w.const
    rfl
private lemma voice_mix {a b:ℝ} {t:Script} {r:Shard} {p q:t.Price r}
    (w:Combo.Mix a b) (hp:t.Voice r p) (hq:t.Voice r q) :
    t.Voice r (a•p+b•q) where
  graph x hx:=by
    constructor
    · refine w.le (hp.graph _ hx).1 (hq.graph _ hx).1 ?_ w.const
      rfl
    · refine w.le (hp.graph _ hx).2 (hq.graph _ hx).2 w.const ?_
      apply Reading.add _ w.const
      rfl
  playAdd x y hx hy h :=
    echo_mix w (hp.playAdd x y hx hy h)
      (hq.playAdd x y hx hy h) w.const
  lane x L hx :=
    echo_mix w (hp.lane x L hx)
      (hq.lane x L hx) w.const
  post s x hs hx h :=
    echo_mix w (hp.post s x hs hx h)
      (hq.post s x hs hx h) w.const
  pre s x hs hx h :=
    echo_mix w (hp.pre s x hs hx h)
      (hq.pre s x hs hx h) w.const
  missing x hx h :=
    echo_mix w (hp.missing x hx h)
      (hq.missing x hx h) w.const
  square x y z n hx hy hz hn h :=
    echo_mix w (hp.square x y z n hx hy hz hn h)
      (hq.square x y z n hx hy hz hn h) w.const
  keeps x hx u n h:=by
    refine echo_mix w (hp.keeps x hx u n h) (hq.keeps x hx u n h) ?_
    apply Reading.add _ w.const
    apply Reading.sub w.const
    rfl
  keepsSlot s hs u n h:=by
    refine w.le (hp.keepsSlot s hs u n h) (hq.keepsSlot s hs u n h) ?_ w.const
    rfl
  active x e nn h:=by
    unfold Active
    refine w.le (hp.active x e nn h) (hq.active x e nn h) w.const ?_
    apply Reading.add _ w.const
    rfl
namespace Cast
variable {t:Script} {r:Shard} {x:Cast t r} {m:x.Meets}
lemma convex_extra (menu:(x.palette m).Menu) :
    Convex ℝ (x.extra m menu):=by
  rintro p ⟨A,C⟩ q ⟨a,c⟩ u v hu hv huv
  have w:Combo.Mix u v:=⟨hu,hv,huv⟩
  exact ⟨direct_mix w A a,voice_mix w C c⟩
lemma unwrap {menu:(x.palette m).Menu} {p:(x.palette m).Table}
    (h:Palette.Prices (x.extra m) menu p) :
    x.Direct p∧t.Voice r p :=
  convexHull_min (le_refl _) (convex_extra menu) h.extra
end Cast
end Gate
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth HMeasure
variable {G:Scale}
lemma reval_support_congr {A:Obj} (μ:HMeasure A) [G.ModMass μ]
    {f g:A→G.R} (e:∀ i∈supp μ,f i=g i) :
    reval μ f=reval μ g:=by
  let val (p:(A→(fixed ℝ))→Prop) :=
    open Classical in if h:∃ x,p x then G.res (heval μ h.choose) else 0
  exact congrArg val (by
    funext x;congr! 1;exact (forall_congr' fun i=>forall_congr' fun h=>by rw [e i h]))
namespace Mask
open Classical
variable {I:Obj.{u}} {D:I→Obj.{v}} {μ:∀ i,HMeasure (D i)}
    [∀ i,G.ModMass (μ i)] [∀ i,SlimSupport (μ i)] {f:∀ i,D i→G.R}
def OverPetit (f:∀ i,D i→G.R)
    (P:∀ J:Obj.{max u v},(J→G.R)→Prop) :=
  ∀ (J:Obj.{max u v}) (r:J→I),IsInternal r →
    ∀ k:∀ j,D (r j),Petit k→P J (fun j=>f (r j) (k j))
lemma reduce (hd:Petit D) (hm:Petit μ) {P}
    (hf:OverPetit f P)
    (split:∀ J:Obj.{max u v},RichRules.DifRule (fun _:J=>G.R) (fun K _=>P K))
    (z:∀ K,P K (fun _=>0)) :
    ∃ g,UnderBox D g P ∧
      (fun i=>reval (μ i) (f i))=(fun i=>reval (μ i) (g i)):=by
  refine ⟨fun i k=>if h:k∈HFinset.pred (supp (μ i)) then
    f i (ival (isub k h)) else 0, ?_,funext fun i=>reval_support_congr _ (fun k h => ?_)⟩
  · intro J r hr k hk
    refine split J _ _ _ (by (exact (RichMeta.predicate_truth (Boxed.internal (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type v)×Type)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type v)×Type)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (RichMeta.internal_push ((_:(_:PUnit.{1})×Type v)×Type) (fun ρ=>ρ.1.2→ρ.2) (RichMeta.internal_push ((_:PUnit.{1})×Type v) (fun ρ=>Type) (RichMeta.internal_push PUnit.{1} (fun ρ=>Type v) (isInternal_const J Transfer.Prog.empty) (Petit.boxed (Petit.pull hd r hr) (OnKernel.all (by intros;grind)))) (IsInternal.boxed (isInternal_const J (fixed Prop)))) (RichMeta.boxed_read ((ρ:(_:PUnit.{1})×Type v)×Finset ρ.2) (fun ρ=>ρ.1.2→Prop) (fun ρ i=>i∈ρ.2) (RichMeta.internal_push ((_:PUnit.{1})×Type v) (fun ρ=>Finset ρ.2) (RichMeta.internal_push PUnit.{1} (fun ρ=>Type v) (isInternal_const J Transfer.Prog.empty) (Petit.boxed (Petit.pull hd r hr) (OnKernel.all (by intros;grind)))) (RichMeta.boxed_read ((ρ:(_:PUnit.{1})×Type v)×FMeasure ρ.2) (fun ρ=>Finset ρ.1.2) (fun ρ=>ρ.2.supp) (RichMeta.internal_push ((_:PUnit.{1})×Type v) (fun ρ=>FMeasure ρ.2) (RichMeta.internal_push PUnit.{1} (fun ρ=>Type v) (isInternal_const J Transfer.Prog.empty) (Petit.boxed (Petit.pull hd r hr) (OnKernel.all (by intros;grind)))) (Petit.boxed (Petit.pull hm r hr) (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted (Petit.pull hd r hr))))))))) hk)))))) ?_ (fun _ _ _ _=>z _)
    intro K s hs h
    refine hf K (fun j=>r (s j)) (by (exact (IsInternal.comp hr hs))) _ ?_
    have inst:∀ j,Testable (SupportObj (μ (r (s j)))):=fun _=>SlimSupport.test
    (exact (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intro i j a b c;exact (show ∀ (A B:Obj.{v}) (u:HMeasure A) (v:HMeasure B) (x:SupportObj u) (y:SupportObj v),A ≍ B→u ≍ v→x ≍ y→ival x ≍ ival y from (by intro A B u v x y d m e;obtain rfl:=eq_of_heq d;obtain rfl:=eq_of_heq m;obtain rfl:=eq_of_heq e;rfl)) (D (r (s i))) (D (r (s j))) (μ (r (s i))) (μ (r (s j))) (isub (k (s i)) (h i)) (isub (k (s j)) (h j)) a b c)) (Petit.knotted (Petit.pull hd (fun i=>r (s i)) (IsInternal.comp hr hs)))) (Petit.knotted (Petit.pull hm (fun i=>r (s i)) (IsInternal.comp hr hs)))) (Petit.knotted (Boxed.petit (RichMeta.boxed_read { ρ:((ρ:(ρ:(_:PUnit.{1})×Type v)×(ρ.2→Prop))×ρ.1.2) // ρ.1.2 ρ.2 } (fun ρ=>Subtype ρ.1.1.2) (fun ρ=>⟨ρ.1.2,ρ.property⟩) (RichMeta.internal_assumeProof ((ρ:(ρ:(_:PUnit.{1})×Type v)×(ρ.2→Prop))×ρ.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:PUnit.{1})×Type v)×(ρ.2→Prop)) (fun ρ=>ρ.1.2) (RichMeta.internal_push ((_:PUnit.{1})×Type v) (fun ρ=>ρ.2→Prop) (RichMeta.internal_push PUnit.{1} (fun ρ=>Type v) (isInternal_const K Transfer.Prog.empty) (Petit.boxed (Petit.pull hd (fun i=>r (s i)) (IsInternal.comp hr hs)) (OnKernel.all (by intros;grind)))) (RichMeta.boxed_read ((ρ:(_:PUnit.{1})×Type v)×Finset ρ.2) (fun ρ=>ρ.1.2→Prop) (fun ρ i=>i∈ρ.2) (RichMeta.internal_push ((_:PUnit.{1})×Type v) (fun ρ=>Finset ρ.2) (RichMeta.internal_push PUnit.{1} (fun ρ=>Type v) (isInternal_const K Transfer.Prog.empty) (Petit.boxed (Petit.pull hd (fun i=>r (s i)) (IsInternal.comp hr hs)) (OnKernel.all (by intros;grind)))) (RichMeta.boxed_read ((ρ:(_:PUnit.{1})×Type v)×FMeasure ρ.2) (fun ρ=>Finset ρ.1.2) (fun ρ=>ρ.2.supp) (RichMeta.internal_push ((_:PUnit.{1})×Type v) (fun ρ=>FMeasure ρ.2) (RichMeta.internal_push PUnit.{1} (fun ρ=>Type v) (isInternal_const K Transfer.Prog.empty) (Petit.boxed (Petit.pull hd (fun i=>r (s i)) (IsInternal.comp hr hs)) (OnKernel.all (by intros;grind)))) (Petit.boxed (Petit.pull hm (fun i=>r (s i)) (IsInternal.comp hr hs)) (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted (Petit.pull hd (fun i=>r (s i)) (IsInternal.comp hr hs)))))))))) (Boxed.pull hk hs)))) (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intro i j a b;exact (show ∀ (A B:Obj.{v}) (u:HMeasure A) (v:HMeasure B),A ≍ B→u ≍ v→SupportObj u ≍ SupportObj v from (by intro A B u v d m;obtain rfl:=eq_of_heq d;obtain rfl:=eq_of_heq m;rfl)) (D (r (s i))) (D (r (s j))) (μ (r (s i))) (μ (r (s j))) a b)) (Petit.knotted (Petit.pull hd (fun i=>r (s i)) (IsInternal.comp hr hs)))) (Petit.knotted (Petit.pull hm (fun i=>r (s i)) (IsInternal.comp hr hs))))))) fun I_1=>plot_fun fun J_1 r_1 x a=>Transfer.Prog.plot_read ((ρ:(ρ:(_:PUnit.{1})×Type v)×(ρ.2→Prop))×Subtype ρ.2) (fun ρ=>ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Type v)×(ρ.2→Prop)) (fun ρ=>Subtype ρ.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×Type v) (fun ρ=>ρ.2→Prop) (Transfer.Prog.plot_push PUnit.{1} (fun ρ=>Type v) (legal_auto Transfer.Prog.empty J_1) (Plot.app (hd.legal J_1) (Plot.app (IsInternal.legal hr J_1) (Plot.app (IsInternal.legal hs J_1) a)))) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×Type v)×Finset ρ.2) (fun ρ=>ρ.1.2→Prop) (fun ρ i=>i∈ρ.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×Type v) (fun ρ=>Finset ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ=>Type v) (legal_auto Transfer.Prog.empty J_1) (Plot.app (hd.legal J_1) (Plot.app (IsInternal.legal hr J_1) (Plot.app (IsInternal.legal hs J_1) a)))) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×Type v)×FMeasure ρ.2) (fun ρ=>Finset ρ.1.2) (fun ρ=>ρ.2.supp) (Transfer.Prog.plot_push ((_:PUnit.{1})×Type v) (fun ρ=>FMeasure ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ=>Type v) (legal_auto Transfer.Prog.empty J_1) (Plot.app (hd.legal J_1) (Plot.app (IsInternal.legal hr J_1) (Plot.app (IsInternal.legal hs J_1) a)))) (Plot.app (hm.legal J_1) (Plot.app (IsInternal.legal hr J_1) (Plot.app (IsInternal.legal hs J_1) a)))))))) (Transfer.Prog.plot_read { ρ:((ρ:(ρ:(_:PUnit.{1})×Type v)×(ρ.2→Prop))×ρ.1.2) // ρ.1.2 ρ.2 } (fun ρ=>Subtype ρ.1.1.2) (fun ρ=>⟨ρ.1.2,ρ.property⟩) (Transfer.Prog.plot_assumeProof ((ρ:(ρ:(_:PUnit.{1})×Type v)×(ρ.2→Prop))×ρ.1.2) (fun ρ=>ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Type v)×(ρ.2→Prop)) (fun ρ=>ρ.1.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×Type v) (fun ρ=>ρ.2→Prop) (Transfer.Prog.plot_push PUnit.{1} (fun ρ=>Type v) (legal_auto Transfer.Prog.empty J_1) (Plot.app (hd.legal J_1) (Plot.app (IsInternal.legal hr J_1) (Plot.app (IsInternal.legal hs J_1) a)))) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×Type v)×Finset ρ.2) (fun ρ=>ρ.1.2→Prop) (fun ρ i=>i∈ρ.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×Type v) (fun ρ=>Finset ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ=>Type v) (legal_auto Transfer.Prog.empty J_1) (Plot.app (hd.legal J_1) (Plot.app (IsInternal.legal hr J_1) (Plot.app (IsInternal.legal hs J_1) a)))) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×Type v)×FMeasure ρ.2) (fun ρ=>Finset ρ.1.2) (fun ρ=>ρ.2.supp) (Transfer.Prog.plot_push ((_:PUnit.{1})×Type v) (fun ρ=>FMeasure ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ=>Type v) (legal_auto Transfer.Prog.empty J_1) (Plot.app (hd.legal J_1) (Plot.app (IsInternal.legal hr J_1) (Plot.app (IsInternal.legal hs J_1) a)))) (Plot.app (hm.legal J_1) (Plot.app (IsInternal.legal hr J_1) (Plot.app (IsInternal.legal hs J_1) a)))))))) (Plot.app (Boxed.legal hk J_1) (Plot.app (IsInternal.legal hs J_1) a))))))))
  · simp only [dite_eq_left (show k∈HFinset.pred (supp (μ i)) by exact HFinset.mem_pred.mpr h),ival_isub]
lemma reval_reward (hd:Petit D) (hm:Petit μ)
    (hf:OverPetit f (fun _=>Reward)) :
    Reward (fun i=>reval (μ i) (f i)):=by
  obtain ⟨g,h,e⟩:=reduce hd hm hf (fun _=>Reward.difRule) (by (exact (fun K=>TwoWay.reward (TwoWay.const 0))))
  rw [e]
  exact RichRules.reval_reward (by (exact (Boxed.internal (Petit.boxed hd (OnKernel.all (by intros;grind)))))) (by (exact (Petit.boxed hm (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hd))))) h
lemma reval_penalty (hd:Petit D) (hm:Petit μ)
    (hf:OverPetit f (fun _=>Penalty)) :
    Penalty (fun i=>reval (μ i) (f i)):=by
  obtain ⟨g,h,e⟩:=reduce hd hm hf (fun _=>Penalty.difRule) (by (exact (fun K=>TwoWay.penalty (TwoWay.const 0))))
  rw [e]
  exact RichRules.reval_penalty (by (exact (Boxed.internal (Petit.boxed hd (OnKernel.all (by intros;grind)))))) (by (exact (Petit.boxed hm (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hd))))) h
lemma reval_twoway (hd:Petit D) (hm:Petit μ)
    (hf:OverPetit f (fun _=>TwoWay)) :
    TwoWay (fun i=>reval (μ i) (f i)):=by
  obtain ⟨g,h,e⟩:=reduce hd hm hf (fun _=>TwoWay.difRule) (by (exact (fun K=>TwoWay.const 0)))
  rw [e]
  exact RichRules.reval_twoway (by (exact (Boxed.internal (Petit.boxed hd (OnKernel.all (by intros;grind)))))) (by (exact (Petit.boxed hm (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hd))))) h
end Mask
end OAI.NumberTheory.RankCircuits.NSA
end
section
section
open OAI.NumberTheory.RankCircuits.NSA
universe ua ub uc ud
variable {A:Type ua} {B:A→Type ub} {S T U V:Space}
  [Law A S] [∀ a,Law (B a) T]
private lemma richCoreLegalTwo {C:∀ a,B a→Type uc} [∀ a b,Law (C a b) U] {f:∀ a b,C a b}
    (h:∀ (I:Probe) (a:I→A),Plot a → ∀ (b:∀ i,B (a i)),Plot b →
      Plot (fun i=>f (a i) (b i))):Legal f :=
  legal_fun fun _ _ ha=>plot_fun fun J r b hb=>h J _ (ha.reindex r) b hb
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open ShelfModel
private lemma tupleProjection {I:Obj} (p:IPred I) :
    IsInternal (fun x:ISub p=>ival x):=by
  obtain ⟨j,A,a⟩:=exists_rep_hy I
  obtain ⟨r,P,b⟩:=(rep_arr a (rep_std j Prop)).exists_rep p
  have h:=a.reidx r
  have d:=rep_isubtype h b
  obtain ⟨g,t⟩:=(rep_arr d h).exists_represented (fun i x=>x.1)
  refine ⟨g,funext fun x => ?_⟩
  obtain ⟨q,X,u⟩:=d.exists_rep x
  exact (rep_ival (h.reidx q) (b.reidx q) u).unique
    (rep_ieval (d.reidx q) (h.reidx q) (t.reidx q) u)
private lemma tupleLift {I J:Obj} {p:IPred I} {f:J→I}
    (h:IsInternal f) (u:∀ j,f j∈p):IsInternal (fun j=>isub _ (u j)):=by
  obtain ⟨f,rfl⟩:=h
  exact predicate_lift f u
lemma split_after {I J:Obj.{3}} (p:IPred I) {M:∀ {K:Obj.{3}},(K→I)→Prop}
    (l:∀ {K:Obj.{3}} (r:K→ISub p),IsInternal r→M (fun k=>ival (r k)))
    (r:∀ {K:Obj.{3}} (r:K→ISub (otherSide p)),IsInternal r→M (fun k=>ival (r k)))
    {f:J→I} (hf:IsInternal f) :
    ∃ q:IPred J,M (fun k:ISub q=>f (ival k)) ∧
                    M (fun k:ISub (otherSide q)=>f (ival k)):=by
  obtain ⟨f,rfl⟩:=hf
  refine ⟨icomp p f,?_,?_⟩
  · have y:∀ j:ISub (icomp p f),f (ival j)∈p:=by
      intro j
      have h:=ival_mem j
      change Truth (icomp p f (ival j)) at h
      rw [icomp_apply] at h
      exact h
    simpa only [ival_isub] using l _ (tupleLift ((isInternal_arr f).comp (tupleProjection _)) y)
  · have y:∀ j:ISub (otherSide (icomp p f)),f (ival j)∈otherSide p:=by
      intro j
      apply mem_other.mpr
      have h:=mem_other.mp (ival_mem j)
      change ¬ Truth (icomp p f (ival j)) at h
      rw [icomp_apply] at h
      exact h
    simpa only [ival_isub] using r _ (tupleLift ((isInternal_arr f).comp (tupleProjection _)) y)
def RSpace.tuple (U:RSpace.{v}):RSpace where
  carrier:=Σ D:Obj.{u},D→U.carrier
  live x:=Petit (fun i=>(x i).1) ∧
    ∀ {J:Obj.{3}} (r:J→_) (_:IsInternal r) (k:∀ j,(x (r j)).1),
      Petit k→U.live (fun j=>(x (r j)).2 (k j))
  pull f h hf:=⟨h.1.pull f hf,fun _ hr=>h.2 _ (IsInternal.comp hf hr)⟩
  split p x l r:=by
    refine ⟨Petit.split p l.1 r.1, ?_⟩
    intro J f hf k hk
    obtain ⟨q,a,b⟩:=split_after (M:=fun g =>
      ∀ k:∀ j,(x (g j)).1,Petit k→U.live (fun j=>(x (g j)).2 (k j))) p l.2 r.2 hf
    exact U.split q (a _ (hk.pull _ (tupleProjection _))) (b _ (hk.pull _ (tupleProjection _)))
instance {D:Obj} {α:D→Type v} {U:RSpace} [∀ k,RLaw (α k) U] :
    RLaw (∀ k,α k) U.tuple:=⟨fun x=>⟨D,fun k=>RLaw.mark (x k)⟩⟩
variable {I:Obj.{3}} {D:I→Obj} {α:∀ i,D i→Type v}
    {S:Space} [∀ i k,Law (α i k) S] {U:RSpace} [∀ i k,RLaw (α i k) U]
    {x:∀ i k,α i k}
lemma Richly.tuple (hd:Petit D)
    (h:∀ (J:Obj.{3}) (r:J→I),IsInternal r → ∀ k:∀ j,D (r j),
       Petit k→Richly (fun j=>x (r j) (k j))) :
    Richly (fun i k=>x i k):=by
  refine ⟨?_,hd,fun _ hr _ hk=>(h _ _ hr _ hk).live⟩
  refine richCoreLegalTwo fun P r hr k hk => ?_
  exact plot_iff_legal.mpr (h _ _ hr.internal k (by (exact (Legal.petit fun I=>Plot.asLegal hk I)))).legal
lemma Richly.petit_index (hx:Richly x):Petit D:=hx.live.1
lemma Richly.eval (hx:Richly x) {k} (hk:Petit k) :
    Richly (fun i=>x i (k i)) :=
  ⟨by (exact (fun I_1=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (hx.legal J) a) (Plot.app (hk.legal J) a))),hx.live.2 (fun i=>i) (by (exact (IsInternal.id))) _ hk⟩
end OAI.NumberTheory.RankCircuits.NSA
end
section
section
open OAI.NumberTheory.RankCircuits.NSA
universe ua ub uc ud
variable {A:Type ua} {B:A→Type ub} {S T U V:Space}
  [Law A S] [∀ a,Law (B a) T]
private lemma rSFRichSupplyLegalTwo {C:∀ a,B a→Type uc} [∀ a b,Law (C a b) U] {f:∀ a b,C a b}
    (h:∀ (I:Probe) (a:I→A),Plot a → ∀ (b:∀ i,B (a i)),Plot b →
      Plot (fun i=>f (a i) (b i))):Legal f :=
  legal_fun fun _ _ ha=>plot_fun fun J r b hb=>h J _ (ha.reindex r) b hb
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
def RSpace.prod (U V:RSpace):RSpace where
  carrier:=U.carrier×V.carrier
  live x:=U.live (fun i=>(x i).1)∧V.live (fun i=>(x i).2)
  pull f h hf:=⟨U.pull f h.1 hf,V.pull f h.2 hf⟩
  split p _ l r:=⟨U.split p l.1 r.1,V.split p l.2 r.2⟩
instance {α:Type u} {β:Type v} {U V:RSpace} [RLaw α U] [RLaw β V] :
    RLaw (α×β) (U.prod V) :=
  ⟨fun x=>(RLaw.mark x.1,RLaw.mark x.2)⟩
section
variable {I:Obj.{3}}
    {α:I→Type u} {β:I→Type v}
    {S:Space} [∀ i,Law (α i) S] {T:Space} [∀ i,Law (β i) T]
    {U:RSpace} [∀ i,RLaw (α i) U] {V:RSpace} [∀ i,RLaw (β i) V]
lemma Richly.pair {a:∀ i,α i} {b:∀ i,β i} (ha:Richly a) (hb:Richly b) :
    Richly (fun i=>(a i,b i)) :=
  ⟨legal_fun (fun _ _ h=>plot_pair (ha.legal.map h) (hb.legal.map h)),ha.live,hb.live⟩
variable {x:∀ i,α i×β i}
lemma Richly.fst (hx:Richly x):Richly (fun i=>(x i).1) :=
  ⟨legal_fun (fun _ _ h=>plot_fst (hx.legal.map h)),hx.live.1⟩
lemma Richly.snd (hx:Richly x):Richly (fun i=>(x i).2) :=
  ⟨legal_fun (fun _ _ h=>plot_snd (hx.legal.map h)),hx.live.2⟩
end
variable {I:Obj}
    {α:I→Type u} {β:I→Type v}
    {S:Space} [∀ i,Law (α i) S] {T:Space} [∀ i,Law (β i) T]
    {U:RSpace} [∀ i,RLaw (α i) U] {V:RSpace} [∀ i,RLaw (β i) V]
lemma TokenRack.legal_get (a:TokenRack α):Legal a.get:=by
  refine rSFRichSupplyLegalTwo fun P r hr t ht => ?_
  exact plot_iff_legal.mpr (a.rich _ _ hr.internal ht.internal).legal
def SendsRich (f:∀ i,α i→β i) :=
  ∀ (J:Obj.{3}) (r:J→I),IsInternal r → ∀ x:∀ j,α (r j),Richly x →
    Richly (fun j=>f (r j) (x j))
def TokenRack.image (a:TokenRack α) (f:∀ i,α i→β i) (hf:SendsRich f)
    (s:∀ i,Function.Surjective (f i)):TokenRack β where
  T:=a.T
  ne:=a.ne
  get i t:=f i (a.get i t)
  rich _ _ hr ht:=hf _ _ hr _ (a.rich _ _ hr ht)
  surj i:=(s i).comp (a.surj i)
lemma Stocked.image (a:Stocked α) (f:∀ i,α i→β i) (hf:SendsRich f)
    (s:∀ i,Function.Surjective (f i)):Stocked β :=
  Nonempty.map (fun t=>t.image f hf s) a
lemma Minted.image (a:Minted α) (f:∀ i,α i→β i) (hf:SendsRich f)
    (s:∀ i,Function.Surjective (f i))
    (l:∀ (J:Obj.{3}) (r:J→I),IsInternal r → ∀ y:∀ j,β (r j),Richly y →
      ∃ x:∀ j,α (r j),Richly x∧y=fun j=>f (r j) (x j)) :
    Minted β:=by
  obtain ⟨t⟩:=a
  refine ⟨t.image f hf s, ?_⟩
  intro J r y hr hy
  obtain ⟨x,hx,rfl⟩:=l J r hr y hy
  obtain ⟨_,h,rfl⟩:=t.lift _ _ hr hx
  exact ⟨_,h,rfl⟩
def TokenRack.prod (a:TokenRack α) (b:TokenRack β):TokenRack (fun i=>α i×β i) where
  T:=(ProdObj a.T b.T)
  ne:=⟨ipair a.ne.some b.ne.some⟩
  get i t:=(a.get i (ifst t),b.get i (isnd t))
  rich:=by
    intro J f t hf ht
    exact (a.rich _ _ hf (first_internal.comp ht)).pair (b.rich _ _ hf (second_internal.comp ht))
  surj:=by
    rintro i ⟨x,y⟩
    obtain ⟨t,rfl⟩:=a.surj i x
    obtain ⟨s,rfl⟩:=b.surj i y
    exact ⟨ipair t s,by simp⟩
lemma Stocked.prod (a:Stocked α) (b:Stocked β):Stocked (fun i=>α i×β i) :=
  let ⟨a⟩:=a;let ⟨b⟩:=b;⟨a.prod b⟩
lemma Minted.prod (a:Minted α) (b:Minted β):Minted (fun i=>α i×β i):=by
  obtain ⟨a⟩:=a;obtain ⟨b⟩:=b
  refine ⟨a.prod b.toTokenRack, ?_⟩
  intro J r x hr hx
  obtain ⟨s,hs,es⟩:=a.lift _ _ hr hx.fst
  obtain ⟨t,ht,et⟩:=b.lift _ _ hr hx.snd
  refine ⟨fun j=>ipair (s j) (t j),?_,?_⟩
  · change IsInternal (fun j=>ipair (s j) (t j))
    obtain ⟨u,rfl⟩:=hs
    obtain ⟨v,rfl⟩:=ht
    exact pair_internal u v
  · exact funext fun j=>by simp [TokenRack.prod,←congrFun es j,←congrFun et j]
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
lemma reunite {I:Obj} (A:I→Sort u) (p:IPred I)
    (l:∀ i:ISub p,A (ival i))
    (r:∀ i:ISub (otherSide p),A (ival i)) :
    ∃ x:∀ i,A i,
      (fun i=>x (ival i))=l∧(fun i=>x (ival i))=r:=by
  classical
  have back (p:IPred I) (l:∀ i:ISub p,A (ival i)) :
      ∃ y:∀ i,i∈p→A i, ∀ j h,y (ival j) h=l j:=by
    refine ⟨fun i h=>(ival_isub i h) ▸ l (isub i h),fun j h => ?_⟩
    have e:isub _ h=j:=ival_inj (ival_isub _ _)
    refine eq_of_heq ((eqRec_heq _ _).trans ?_)
    rw [e]
  obtain ⟨y,ey⟩:=back p l
  obtain ⟨z,ez⟩:=back _ r
  refine ⟨fun i=>if h:i∈p then y i h else z i (mem_other.mpr h),
    funext fun i => ?_,funext fun i => ?_⟩
  · have h:ival i∈p:=ival_mem i
    simp only [dite_eq_left h,ey]
  · have h:ival i∉p:=mem_other.mp (ival_mem i)
    simp only [dite_eq_right h,ez]
lemma ival_cover {I:Obj} {R:I→Prop} (p:IPred I)
    (l:∀ i:ISub p,R (ival i))
    (r:∀ i:ISub (otherSide p),R (ival i)) :
    ∀ i,R i:=by
  intro i
  by_cases h:i∈p
  · rw [←ival_isub _ h];apply l
  · rw [←ival_isub _ (mem_other.mpr h)];apply r
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {I:NSA.Obj.{3}}
variable {v:I→C.Obj} {x y:∀ i,(v i).Flag}
def rspace (C:HX G κ):RSpace where
  carrier:=Σ V:C.Obj,V.Flag
  live z:=Petit (fun i=>(z i).1)∧Richly (fun i=>(z i).2.cut) ∧
    ∃ s,Petit s ∧ ∀ i,(z i).2.On (s i)
  pull f h hf :=
    let ⟨ha,hx,s,hs,e⟩:=h
    ⟨ha.pull f hf,hx.pull f hf,_,hs.pull f hf,fun i=>e _⟩
  split p z l r:=by
    obtain ⟨a,c,s,hs,es⟩:=l;obtain ⟨b,d,t,ht,et⟩:=r
    obtain ⟨_,rfl,rfl⟩:=reunite (fun _=>Grain G) p s t
    exact ⟨.split p a b, .split p c d,_,.split p hs ht,ival_cover p es et⟩
instance {V:C.Obj}:RLaw V.Flag (rspace C):=⟨fun x=>⟨_,x⟩⟩
lemma petit_ambient (h:Richly x):Petit v:=h.live.1
lemma rich_cut (h:Richly x):Richly (fun i=>(x i).cut) :=
  h.live.2.1
lemma rich_cut_apply {t} (h:Richly x) (ht:Petit t) :
    Richly (fun i=>(x i).cut (t i)):=(rich_cut h).eval ht
lemma petit_grain (h:Richly x) :
    ∃ s,Petit s ∧ ∀ i,(x i).On (s i):=h.live.2.2
lemma rich_of (s:I→Grain G) (on:∀ i,(x i).On (s i))
    (hx:Richly (fun i t=>(x i).cut t))
    (hv:Petit v:=by assumption) (hs:Petit s:=by assumption) :
    Richly x:=by
  change Richly (fun i=>(x i).cut) at hx
  refine ⟨legal_fun fun P r hr => ?_,hv,hx,s,hs,on⟩
  exact plot_of _ (fun i=>on (r i)) (hx.legal.map hr) (hs.pull _ hr.internal).legal
lemma rich_make {s:I→Grain G} {f:∀ i,(fixed ℝ)→(v i).Sub}
    {h:∀ i,Grained (f i) (s i)} {l:∀ i,Legal (f i)}
    (hv:Petit v) (hs:Petit s) (hf:Richly (fun i t=>f i t)) :
    Richly (fun i=>make (s i) (f i) (h i) (l i)) :=
  rich_of s (fun i=>h i) hf
lemma rich_petit [C.Wealth] (hv:Petit v) (hx:Petit x) :
    Richly x:=by
  obtain ⟨P,r,f,hh⟩:=OnKernel.factor (OnKernel.and (Petit.knotted hv) (OnKernel.and (Petit.knotted hx) (OnKernel.all (R:=fun _ _=>True) (fun _ _=>trivial))))
  refine @(portableHoist2 (P:=fun (v:I→C.Obj) (x:∀ i,(v i).Flag)=>Richly x) (fun v=>∀ i,(v i).Flag) v x (fun i=>v (r (f i))) (fun i=>x (r (f i))) (hoistAux (fun i=>(hh i).1)) (hoistAux (fun i=>(hh i).2.1)) ?_)
  obtain ⟨s,ls,h⟩:=grains (x:=fun j=>x (r j)) (by (exact (fun I_1=>plot_fun fun J r_1 x_1 a=>Plot.app (hx.legal J) (Plot.app (legal_ieval_const r J) a))))
  exact rich_of _ (fun i=>h (f i)) (by (exact (Richly.tuple (Petit.of_knotted (α:=fun _=>(fixed (Type 0)).El) (Knotted.const (fixed ℝ)) (isInternal_const _ (B:=fixed (Type 0)) (fixed ℝ)).legal) fun J r_1 a k a_1=>Sub.rich_petit (Petit.pull hv (fun i=>ieval r (ieval f (r_1 i))) (Boxed.internal (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (isInternal_const J (Transfer.Prog.push ((_:(_:PUnit.{1})×Type 3)×Type 3) (fun ρ=>ρ.1.2→ρ.2) (NSA.Arr P.obj I) (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty ↑P) I) r)) (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (isInternal_const J (Transfer.Prog.push ((_:(_:PUnit.{1})×Type 3)×Type 3) (fun ρ=>ρ.1.2→ρ.2) (NSA.Arr I P.obj) (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) ↑P) f)) (IsInternal.boxed a))))))) (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted (Petit.pull hv (fun i=>ieval r (ieval f (r_1 i))) (Boxed.internal (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (isInternal_const J (Transfer.Prog.push ((_:(_:PUnit.{1})×Type 3)×Type 3) (fun ρ=>ρ.1.2→ρ.2) (NSA.Arr P.obj I) (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty ↑P) I) r)) (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (isInternal_const J (Transfer.Prog.push ((_:(_:PUnit.{1})×Type 3)×Type 3) (fun ρ=>ρ.1.2→ρ.2) (NSA.Arr I P.obj) (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) ↑P) f)) (IsInternal.boxed a))))))))) (Petit.knotted (Petit.pull hx (fun i=>ieval r (ieval f (r_1 i))) (Boxed.internal (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (isInternal_const J (Transfer.Prog.push ((_:(_:PUnit.{1})×Type 3)×Type 3) (fun ρ=>ρ.1.2→ρ.2) (NSA.Arr P.obj I) (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty ↑P) I) r)) (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (isInternal_const J (Transfer.Prog.push ((_:(_:PUnit.{1})×Type 3)×Type 3) (fun ρ=>ρ.1.2→ρ.2) (NSA.Arr I P.obj) (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) ↑P) f)) (IsInternal.boxed a))))))))) (Petit.knotted a_1)) fun I_1=>plot_fun fun J_1 r_2 x_1 a_2=>Plot.app (Plot.app (Plot.app (legal_cut J_1) (Plot.app (hv.legal J_1) (Plot.app (legal_ieval_const r J_1) (Plot.app (legal_ieval_const f J_1) (Plot.app (IsInternal.legal a J_1) a_2))))) (Plot.app (hx.legal J_1) (Plot.app (legal_ieval_const r J_1) (Plot.app (legal_ieval_const f J_1) (Plot.app (IsInternal.legal a J_1) a_2))))) (Plot.app (a_1.legal J_1) a_2))))) (hv.pull _ ((isInternal_arr r).comp (isInternal_arr f))) (ls.petit.pull _ (isInternal_arr f))
lemma petit_common (hx:Richly x) (hy:Richly y) :
    ∃ s,Petit s∧(∀ i,(x i).On (s i))∧(∀ i,(y i).On (s i)):=by
  obtain ⟨s,_,a⟩:=petit_grain hx
  obtain ⟨t,_,b⟩:=petit_grain hy
  exact ⟨fun i=>s i ∪ t i,by focus (rename_i _mi0 _mi1;exact (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted _mi0)) (Petit.knotted _mi1)) fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Grain.legal_union J) (Plot.app (_mi0.legal J) a)) (Plot.app (_mi1.legal J) a))),fun i=>(a i).mono Grain.subset_union_left,
    fun i=>(b i).mono Grain.subset_union_right⟩
set_option maxHeartbeats 420000 in
lemma rich_boxes (hx:Richly x):∃ b,G.Mod b∧0≤b ∧ ∀ i,(x i).box b:=by
  obtain ⟨s,hs,h⟩:=petit_grain hx
  obtain ⟨P,r,s,l,rfl⟩:=hs.factor
  obtain ⟨b,m,p,k⟩:=Legal.exists_mod_bound (f:=fun i=>max (-(s i).lo) (s i).hi)
    (legal_fun fun _ _ z=>Lift.plot_map₂ (max:ℝ→ℝ→ℝ)
      (Lift.plot_map (fun t:ℝ => -t) (Grain.legal_lo.map (l.map z))) (Grain.legal_hi.map (l.map z)))
    (fun i=>(s i).lo_mod.neg.max (s i).hi_mod)
  exact ⟨b,m,by (assumption),fun i=>(h i).box.mono (le_of_abs_le (k _))⟩
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
open scoped Pointwise
abbrev Lattice:=Submodule P.T P.F
variable {P} {L M:P.Lattice} {a z:P.F}
def scale (a:P.F) (L:P.Lattice):P.Lattice:=a•L
def move (u:P.Fˣ) (L:P.Lattice):P.Lattice:=u•L
lemma mem_scale:z∈(OAI.NumberTheory.RankCircuits.WPrism.scale a L) ↔ ∃ x∈L,a*x=z :=
  Submodule.mem_smul_pointwise_iff_exists ..
lemma in_scale (a:P.F) (h:z∈L):a*z∈(OAI.NumberTheory.RankCircuits.WPrism.scale a L) :=
  mem_scale.mpr ⟨_,h,rfl⟩
lemma scale_le:(OAI.NumberTheory.RankCircuits.WPrism.scale a L)≤M ↔ ∀ x∈L,a*x∈M:=by
  refine ⟨fun h _ k=>h (in_scale a k),fun h x k => ?_⟩
  obtain ⟨_,hz,rfl⟩:=mem_scale.mp k
  exact h _ hz
lemma mem_mul_ι (x:P.T) (h:z∈L):P.ι x*z∈L:=by
  rw [ι, ← Algebra.smul_def]
  exact L.smul_mem _ h
lemma scale_ι (x:P.T) (L:P.Lattice):(OAI.NumberTheory.RankCircuits.WPrism.scale (P.ι x) L)≤L :=
  scale_le.mpr fun _=>mem_mul_ι x
lemma unit_scale (u:P.Fˣ) (L:P.Lattice):(OAI.NumberTheory.RankCircuits.WPrism.scale ((u:P.F)) L)=(OAI.NumberTheory.RankCircuits.WPrism.move u L):=rfl
lemma mem_shift {u:P.Fˣ}:z∈(OAI.NumberTheory.RankCircuits.WPrism.move u L) ↔ ∃ x∈L,(u:P.F)*x=z :=
  mem_scale
lemma in_shift (u:P.Fˣ) (h:z∈L):(u:P.F)*z∈(OAI.NumberTheory.RankCircuits.WPrism.move u L):=in_scale _ h
lemma shift_le {u:P.Fˣ}:(OAI.NumberTheory.RankCircuits.WPrism.move u L)≤M ↔ ∀ x∈L,(u:P.F)*x∈M:=scale_le
section
variable {X Y:P.Lattice}
lemma scale_mono (a:P.F) (h:X≤Y):(OAI.NumberTheory.RankCircuits.WPrism.scale a X)≤(OAI.NumberTheory.RankCircuits.WPrism.scale a Y) :=
  Submodule.map_mono h
lemma shift_mono (u:P.Fˣ) (h:X≤Y):(OAI.NumberTheory.RankCircuits.WPrism.move u X)≤(OAI.NumberTheory.RankCircuits.WPrism.move u Y) :=
  scale_mono _ h
lemma shift_mul (u v':P.Fˣ) (X:P.Lattice) :
    (OAI.NumberTheory.RankCircuits.WPrism.move ((u*v')) X)=(OAI.NumberTheory.RankCircuits.WPrism.move u ((OAI.NumberTheory.RankCircuits.WPrism.move v' X))):=mul_smul u v' X
lemma shift_one (X:P.Lattice):(OAI.NumberTheory.RankCircuits.WPrism.move ((1:P.Fˣ)) X)=X:=one_smul P.Fˣ X
lemma shift_inv (u:P.Fˣ) (X:P.Lattice):(OAI.NumberTheory.RankCircuits.WPrism.move (u⁻¹) ((OAI.NumberTheory.RankCircuits.WPrism.move u X)))=X :=
  inv_smul_smul u X
lemma scale_mul (a b:P.F) (X:P.Lattice) :
    (OAI.NumberTheory.RankCircuits.WPrism.scale ((a*b)) X)=(OAI.NumberTheory.RankCircuits.WPrism.scale a ((OAI.NumberTheory.RankCircuits.WPrism.scale b X))):=mul_smul a b X
lemma shift_comm (u v':P.Fˣ) (X:P.Lattice) :
    (OAI.NumberTheory.RankCircuits.WPrism.move u ((OAI.NumberTheory.RankCircuits.WPrism.move v' X)))=(OAI.NumberTheory.RankCircuits.WPrism.move v' ((OAI.NumberTheory.RankCircuits.WPrism.move u X))):=by rw [← shift_mul,mul_comm,shift_mul]
lemma scale_shift (a:P.F) (u:P.Fˣ) (X:P.Lattice) :
    (OAI.NumberTheory.RankCircuits.WPrism.scale a ((OAI.NumberTheory.RankCircuits.WPrism.move u X)))=(OAI.NumberTheory.RankCircuits.WPrism.move u ((OAI.NumberTheory.RankCircuits.WPrism.scale a X))):=by
  change (OAI.NumberTheory.RankCircuits.WPrism.scale a ((OAI.NumberTheory.RankCircuits.WPrism.scale ((u:P.F)) X)))=(OAI.NumberTheory.RankCircuits.WPrism.scale ((u:P.F)) ((OAI.NumberTheory.RankCircuits.WPrism.scale a X)))
  rw [← scale_mul,mul_comm,scale_mul]
lemma shift_le_shift (u:P.Fˣ):(OAI.NumberTheory.RankCircuits.WPrism.move u X)≤(OAI.NumberTheory.RankCircuits.WPrism.move u Y)↔X≤Y :=
  ⟨fun h=>by simpa only [shift_inv] using shift_mono u⁻¹ h,shift_mono _⟩
lemma shift_inf (u:P.Fˣ) (X Y:P.Lattice) :
    (OAI.NumberTheory.RankCircuits.WPrism.move u ((X⊓Y)))=(OAI.NumberTheory.RankCircuits.WPrism.move u X)⊓(OAI.NumberTheory.RankCircuits.WPrism.move u Y):=by
  let e:P.Lattice ≃o P.Lattice :=
    ⟨MulAction.toPerm u,shift_le_shift _⟩
  exact e.map_inf X Y
lemma scale_sup (a:P.F) (X Y:P.Lattice) :
    (OAI.NumberTheory.RankCircuits.WPrism.scale a ((X⊔Y)))=(OAI.NumberTheory.RankCircuits.WPrism.scale a X)⊔(OAI.NumberTheory.RankCircuits.WPrism.scale a Y) :=
  Submodule.smul_sup' _ _ _
lemma scale_iSup {I:Type} (a:P.F) (X:I→P.Lattice) :
    (OAI.NumberTheory.RankCircuits.WPrism.scale a ((⨆ i,X i))) = ⨆ i,(OAI.NumberTheory.RankCircuits.WPrism.scale a (X i)) :=
  Submodule.smul_iSup' _ _
lemma shift_sup (u:P.Fˣ) (X Y:P.Lattice) :
    (OAI.NumberTheory.RankCircuits.WPrism.move u ((X⊔Y)))=(OAI.NumberTheory.RankCircuits.WPrism.move u X)⊔(OAI.NumberTheory.RankCircuits.WPrism.move u Y) :=
  scale_sup _ _ _
lemma cancel_shift (u:P.Fˣ):(u:P.F)*z∈(OAI.NumberTheory.RankCircuits.WPrism.move u X)↔z∈X:=by
  refine ⟨fun h => ?_,in_shift _⟩
  obtain ⟨x,k,e⟩:=mem_shift.mp h
  exact u.isRegular.left e ▸ k
lemma scale_one (X:P.Lattice):(OAI.NumberTheory.RankCircuits.WPrism.scale ((1:P.F)) X)=X:=one_smul P.F X
lemma rix_shift (u:P.Fˣ) (X Y:P.Lattice) :
    rix ((OAI.NumberTheory.RankCircuits.WPrism.move u X)) ((OAI.NumberTheory.RankCircuits.WPrism.move u Y))=rix X Y :=
  rix_map _ (MulAction.injective u) X Y
lemma Linked.shift (h:Linked X Y) (u:P.Fˣ):Linked ((OAI.NumberTheory.RankCircuits.WPrism.move u X)) ((OAI.NumberTheory.RankCircuits.WPrism.move u Y)):=by
  simpa only [Linked,rix_shift] using h
variable (P)
lemma len_shift (u:P.Fˣ) (X Y:P.Lattice) :
    P.len ((OAI.NumberTheory.RankCircuits.WPrism.move u X)) ((OAI.NumberTheory.RankCircuits.WPrism.move u Y))=P.len X Y:=by simp [len,rix_shift]
lemma gap_shift (u:P.Fˣ) (X Y:P.Lattice) :
    P.gap ((OAI.NumberTheory.RankCircuits.WPrism.move u X)) ((OAI.NumberTheory.RankCircuits.WPrism.move u Y))=P.gap X Y:=by simp [gap,len_shift]
end
def StepCost (u:P.Fˣ) (L:P.Lattice) (t:ℝ):Prop :=
  Linked ((OAI.NumberTheory.RankCircuits.WPrism.move u L)) L∧P.gap ((OAI.NumberTheory.RankCircuits.WPrism.move u L)) L=t
namespace StepCost
variable {u v':P.Fˣ} {t s:ℝ}
lemma of_link (h:StepCost u L t) (e:Linked L M):StepCost u M t:=by
  refine ⟨(e.symm.shift u).trans (h.1.trans e), ?_⟩
  rw [← P.gap_add (e.symm.shift u) (h.1.trans e), ← P.gap_add h.1 e,h.2,
    P.gap_shift,P.gap_symm M L]
  ring
lemma one (L:P.Lattice):StepCost 1 L 0:=by
  rw [StepCost,shift_one]
  exact ⟨.refl _,P.gap_self _⟩
lemma mul (h:StepCost u L t) (k:StepCost v' L s):StepCost (u*v') L (t+s):=by
  rw [StepCost,shift_mul, ← P.gap_add (k.1.shift u) h.1,P.gap_shift,h.2,k.2,add_comm]
  exact ⟨(k.1.shift u).trans h.1,rfl⟩
lemma inv (h:StepCost u L t):StepCost u⁻¹ L (-t):=by
  rw [StepCost,P.gap_symm, ← P.gap_shift u, ← shift_mul,mul_inv_cancel,shift_one,h.2]
  exact ⟨by simpa only [shift_inv] using h.1.symm.shift u⁻¹,rfl⟩
lemma pow (h:StepCost u L t) (n:ℕ):StepCost (u^n) L (n*t):=by
  induction n with
  | zero=>simpa using one L
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h
lemma zpow (h:StepCost u L t) (n:ℤ):StepCost (u^n) L (n*t):=by
  cases n with
  | ofNat n=>simpa using h.pow n
  | negSucc n =>
    change StepCost (u^(-((n+1:ℕ):ℤ))) L (((-((n+1:ℕ):ℤ):ℤ):ℝ)*t)
    rw [zpow_neg,zpow_natCast,Int.cast_neg,neg_mul,Int.cast_natCast]
    exact (h.pow (n+1)).inv
end StepCost
variable (P)
def pp:P.Fˣ:=P.pi_unit.unit
def uu:P.Fˣ:=P.U_unit.unit
lemma pp_val:(P.pp:P.F)=P.ι P.pi:=rfl
lemma uu_val:(P.uu:P.F)=P.ι P.U:=rfl
lemma pp_pow (n:ℕ):(↑(P.pp^n):P.F)=P.ι (P.pi^n):=(map_pow ..).symm
lemma uu_pow (n:ℕ):(↑(P.uu^n):P.F)=P.ι (P.U^n):=(map_pow ..).symm
lemma pp_le (L:P.Lattice) (n:ℕ):(OAI.NumberTheory.RankCircuits.WPrism.move ((P.pp^n)) L)≤L:=by
  rw [← unit_scale,P.pp_pow]
  exact scale_ι _ _
lemma uu_le (L:P.Lattice) (n:ℕ):(OAI.NumberTheory.RankCircuits.WPrism.move ((P.uu^n)) L)≤L:=by
  rw [← unit_scale,P.uu_pow]
  exact scale_ι _ _
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g:Scale} {A:Arena g} {V:A.Obj}
namespace Pt
variable (X Y Z W:V.Pt)
lemma owe_bound {a:g.R} (hx:X.shift a≤Z) (hy:Y≤Z) :
    X.owe Y a≤Z.tr - Y.tr :=
  sub_le_sub (tr_mono (sup_le hx hy)) le_rfl
lemma tail_bound {a:g.R} (hx:X.shift a≤Z) (hy:Y≤Z) :
    X.tail Y a≤Z.d Y:=by
  rw [tail_eq]
  simpa only [inf_eq_right.mpr (sup_le hx hy),
      inf_eq_left.mpr (le_sup_right:Y≤X.shift a⊔Y)]
    using Z.d_inf Y (X.shift a⊔Y)
lemma owe_add (a b:g.R) :
    (X+Z).owe (Y+W) (a+b)≤X.owe Y a+Z.owe W b:=by
  refine ((X+Z).owe_bound _ ((X.shift a⊔Y)+(Z.shift b⊔W)) ?_
    (add_le_add_pt le_sup_right le_sup_right)).trans ?_
  · rw [show (X+Z).shift (a+b)=X.shift a+Z.shift b by let aptq:=X.joint Z;refine (Joint.rep_eq aptq (Joint.rep_shift aptq (a+b) (aptq.rep_add aptq.rep_X aptq.rep_Y)) (aptq.rep_add (Joint.rep_shift aptq a aptq.rep_X) (Joint.rep_shift aptq b aptq.rep_Y))).mpr (Joint.last aptq _ ?_);intro x y;ring]
    exact add_le_add_pt le_sup_left le_sup_left
  · rw [tr_add,tr_add,owe_eq,owe_eq];linarith
lemma tail_add (a b:g.R) :
    (X+Z).tail (Y+W) (a+b)≤X.tail Y a+Z.tail W b:=by
  refine ((X+Z).tail_bound _ ((X.shift a⊔Y)+(Z.shift b⊔W)) ?_
    (add_le_add_pt le_sup_right le_sup_right)).trans (d_add ..)
  rw [show (X+Z).shift (a+b)=X.shift a+Z.shift b by let aptq:=X.joint Z;refine (Joint.rep_eq aptq (Joint.rep_shift aptq (a+b) (aptq.rep_add aptq.rep_X aptq.rep_Y)) (aptq.rep_add (Joint.rep_shift aptq a aptq.rep_X) (Joint.rep_shift aptq b aptq.rep_Y))).mpr (Joint.last aptq _ ?_);intro x y;ring]
  exact add_le_add_pt le_sup_left le_sup_left
lemma owe_smul (a:g.R) {t:g.R} (h:0≤t) :
    (t•X).owe (t•Y) (t*a)=t*X.owe Y a:=by
  let aptq:=X.joint Y;refine Joint.stat_eq aptq (Joint.stat_owe aptq (t*a) (aptq.rep_smul t aptq.rep_X) (aptq.rep_smul t aptq.rep_Y)) (aptq.stat_mul t (Joint.stat_owe aptq a aptq.rep_X aptq.rep_Y)) (Joint.last aptq _ ?_);intro x y
  rw [max_eq_left h]
  rw [mul_max_of_nonneg _ _ h,mul_zero,mul_add,mul_sub]
lemma tail_smul (a:g.R) {t:g.R} (h:0≤t) :
    (t•X).tail (t•Y) (t*a)=t*X.tail Y a:=by
  have e:(t•X).shift (t*a)⊔t•Y=t•(X.shift a⊔Y):=by
    let aptq:=X.joint Y;refine (Joint.rep_eq aptq (aptq.rep_sup (Joint.rep_shift aptq (t*a) (aptq.rep_smul t aptq.rep_X)) (aptq.rep_smul t aptq.rep_Y)) (aptq.rep_smul t (aptq.rep_sup (Joint.rep_shift aptq a aptq.rep_X) aptq.rep_Y))).mpr (Joint.last aptq _ ?_);intro x y
    rw [max_eq_left h];(simp only [max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> nlinarith )
  rw [tail_eq,tail_eq,e,d_smul,max_eq_left h]
lemma owe_seg_var (a b:g.R) {t:g.R} (h:0≤t) (k:t≤1) :
    (X.seg Z t).owe (Y.seg W t) ((1-t)*a+t*b)≤(1-t)*X.owe Y a+t*Z.owe W b:=by
  rw [seg_eq _ _ h k,seg_eq _ _ h k,← owe_smul X Y a (sub_nonneg.mpr k),← owe_smul _ _ _ h]
  exact owe_add ..
lemma owe_seg (a:g.R) {t:g.R} (h:0≤t) (k:t≤1) :
    (X.seg Z t).owe (Y.seg W t) a≤(1-t)*X.owe Y a+t*Z.owe W a:=by
  simpa only [show (1-t)*a+t*a=a by ring] using owe_seg_var X Y Z W a a h k
lemma owe_sort (a:g.R) :
    (X⊓Y).owe (Z⊓W) a+(X⊔Y).owe (Z⊔W) a≤X.owe Z a+Y.owe W a:=by
  have h₁:=(X⊓Y).owe_bound (Z⊓W) ((X.shift a⊔Z)⊓(Y.shift a⊔W)) (a:=a)
    (le_inf ((shift_mono inf_le_left le_rfl).trans le_sup_left)
      ((shift_mono inf_le_right le_rfl).trans le_sup_left))
    (inf_le_inf le_sup_right le_sup_right)
  have h₂:=(X⊔Y).owe_bound (Z⊔W) ((X.shift a⊔Z)⊔(Y.shift a⊔W)) (a:=a)
    (by rw [show (X⊔Y).shift a=X.shift a⊔Y.shift a by let aptq:=X.joint Y;refine (Joint.rep_eq aptq (Joint.rep_shift aptq a (aptq.rep_sup aptq.rep_X aptq.rep_Y)) (aptq.rep_sup (Joint.rep_shift aptq a aptq.rep_X) (Joint.rep_shift aptq a aptq.rep_Y))).mpr (Joint.last aptq _ ?_);intro x y;grind]
        exact sup_le_sup le_sup_left le_sup_left)
    (sup_le_sup le_sup_right le_sup_right)
  calc
    _≤_:=add_le_add h₁ h₂
    _=_:=by
      rw [owe_eq,owe_eq]
      linarith [Z.tr_inf_add_tr_sup W,(X.shift a⊔Z).tr_inf_add_tr_sup (Y.shift a⊔W)]
lemma owe_antitone (h:Y≤Z) (a:g.R):X.owe Z a≤X.owe Y a:=by
  rw [owe_eq,owe_eq]
  have u:X.shift a⊔Z≤(X.shift a⊔Y)⊔Z:=sup_le_sup le_sup_left le_rfl
  linarith [tr_mono u,tr_mono (show Y≤(X.shift a⊔Y)⊓Z from le_inf le_sup_right h),(X.shift a⊔Y).tr_inf_add_tr_sup Z]
lemma tail_antitone (h:Y≤Z) (a:g.R):X.tail Z a≤X.tail Y a:=by
  have d:=(X.shift a⊔Y).d_sup Y Z
  rw [sup_eq_right.mpr h] at d
  exact le_trans (tail_bound _ _ _ (le_sup_left.trans le_sup_left) le_sup_right) d
lemma tail_shift (a b:g.R):(X.shift b).tail Y a=X.tail Y (a+b):=by
  rw [add_comm,tail_eq,shift_shift,tail_eq]
@[simp] theorem tail_shift_shift (a b:g.R) :
    (X.shift b).tail (Y.shift b) a=X.tail Y a:=by
  have e:(X.shift b).shift a⊔Y.shift b=(X.shift a⊔Y).shift b:=by let aptq:=X.joint Y;refine (Joint.rep_eq aptq (aptq.rep_sup (Joint.rep_shift aptq a (Joint.rep_shift aptq b aptq.rep_X)) (Joint.rep_shift aptq b aptq.rep_Y)) (Joint.rep_shift aptq b (aptq.rep_sup (Joint.rep_shift aptq a aptq.rep_X) aptq.rep_Y))).mpr (Joint.last aptq _ ?_);intro x y;grind
  rw [tail_eq,e,d_shift_shift,tail_eq]
lemma owe_triangle (a b:g.R) :
    X.owe Z (a+b)≤X.owe Y a+Y.owe Z b:=by
  rw [← owe_shift,← owe_shift_shift X Y a b]
  let U:=Y.shift b⊔Z
  have t:=(X.shift b).owe_antitone _ U le_sup_left a
  have h:=(X.shift b).owe_bound Z ((X.shift b).shift a⊔U) le_sup_left
    (le_sup_right.trans le_sup_right)
  rw [owe_eq] at t
  change _≤_+(U.tr - Z.tr)
  linarith
lemma tail_triangle (a b:g.R) :
    X.tail Z (a+b)≤X.tail Y a+Y.tail Z b:=by
  rw [← tail_shift,← tail_shift_shift X Y a b]
  let U:=Y.shift b⊔Z
  exact ((X.shift b).tail_bound Z ((X.shift b).shift a⊔U) le_sup_left
    (le_sup_right.trans le_sup_right)).trans
      ((d_triangle _ U Z).trans (add_le_add ((X.shift b).tail_antitone _ U le_sup_left a) le_rfl))
lemma owe_mono (h:X≤Z) (k:W≤Y) {a b:g.R} (m:a≤b) :
    X.owe Y a≤Z.owe W b :=
  (owe_antitone _ _ _ k a).trans
    (owe_bound _ _ _ ((shift_mono h m).trans le_sup_left) le_sup_right)
lemma tail_mono (h:X≤Z) (k:W≤Y) {a b:g.R} (m:a≤b) :
    X.tail Y a≤Z.tail W b :=
  (tail_antitone _ _ _ k a).trans
    (tail_bound _ _ _ ((shift_mono h m).trans le_sup_left) le_sup_right)
lemma d₁_triangle:X.d₁ Z≤X.d₁ Y+Y.d₁ Z:=by
  unfold d₁
  have h:=X.owe_triangle Y Z 0 0
  have k:=Z.owe_triangle Y X 0 0
  simp only [add_zero] at h k
  linarith
lemma tail_le_d:X.tail Y 0≤X.d Y:=by
  have h:=X.tail_sum Y 0
  rw [shift_zero] at h
  (apply le_of_sq_le_sq _ (X.d_nonneg Y);linarith [sq_nonneg (Y.tail X (-0))])
lemma owe_lipschitz_one_side (a:g.R) :
    X.owe Y a≤Z.owe W a+(X.owe Z 0+W.owe Y 0):=by
  have h:=X.owe_triangle Z Y 0 a
  have k:=Z.owe_triangle W Y a 0
  simp only [add_zero,zero_add] at h k
  linarith
lemma tail_lipschitz_one_side (a:g.R) :
    X.tail Y a≤Z.tail W a+(X.tail Z 0+W.tail Y 0):=by
  have h:=X.tail_triangle Z Y 0 a
  have k:=Z.tail_triangle W Y a 0
  simp only [add_zero,zero_add] at h k
  linarith
lemma abs_tail_sub (a:g.R) :
    |X.tail Y a - Z.tail W a| ≤ X.d Z+Y.d W:=by
  (simp only [abs_le,abs_lt] at *; constructor <;> linarith [X.tail_lipschitz_one_side Y Z W a,Z.tail_lipschitz_one_side W X Y a,X.tail_le_d Z,Z.tail_le_d X,X.d_comm Z,W.tail_le_d Y,Y.tail_le_d W,Y.d_comm W])
end Pt
end OAI.NumberTheory.RankCircuits.Arena
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} [C.Wealth] {I:NSA.Obj.{3}}
variable {v:I→C.Obj} {x y:∀ i,(v i).Flag}
variable {κ':HX.Sig G} {D:HX G κ'} [D.Wealth] {w:I→D.Obj} {z:∀ i,(w i).Flag}
    {f:∀ i,(v i).Sub→(w i).Sub→G.R}
private lemma cross_repr (hx:Richly x) (hz:Richly z)
    (hf:∀ (J:NSA.Obj.{3}) (r:J→I),IsInternal r → ∀ u y,
      Richly u→Richly y→Legal (fun j=>f (r j) (u j) (y j))) :
    ∃ b, ∃ m:G.Mod b,(fun i=>(x i).cross (z i) (f i)) =
      fun i=>G.res (-b)*f i ⊤ ⊤ - G.res b*f i ⊥ ⊥ +
        reval (G.line (-b) b m.neg m) (fun t=>f i ((x i).cut t) ((z i).cut t)):=by
  obtain ⟨a,m,_,h⟩:=rich_boxes hx
  obtain ⟨b,n,_,k⟩:=rich_boxes hz
  refine ⟨max a b,m.max n,funext fun i =>
    Within.cross ((h i).mono (le_max_left ..)) ((k i).mono (le_max_right ..))
      (by (grind)) _ _ _ ?_⟩
  refine richCoreLegalTwo fun P u hu y hy => ?_
  exact plot_iff_legal.mpr (hf _ (fun _=>i) (by (exact (isInternal_const (↑P) i))) u y (by (exact (Sub.rich_petit (Legal.petit fun I=>plot_fun fun J r x a=>legal_auto (v i) J) (Legal.petit fun I=>Plot.asLegal hu I)))) (by (exact (Sub.rich_petit (Legal.petit fun I=>plot_fun fun J r x a=>legal_auto (w i) J) (Legal.petit fun I=>Plot.asLegal hy I)))))
lemma reward_cross (hx:Richly x) (hz:Richly z)
    (hf:∀ (J:NSA.Obj.{3}) (r:J→I),IsInternal r → ∀ u y,
      Richly u→Richly y→Reward (fun j=>f (r j) (u j) (y j)))
    (hi:TwoWay (fun i=>f i ⊤ ⊤)) (lo:TwoWay (fun i=>f i ⊥ ⊥)) :
    Reward (fun i=>(x i).cross (z i) (f i)):=by
  obtain ⟨_,_,e⟩:=cross_repr (f:=f) hx hz
    (fun _ _ h _ _ k l=>(hf _ _ h _ _ k l).legal)
  rw [e]
  focus (rename_i _mi0 _mi1 _mi2 _mi3;exact (Reward.add (Reward.sub_penalty (TwoWay.reward (RichRules.mul_twoway_left (Global.const (G.res (-_mi2))) hi)) (TwoWay.penalty (RichRules.mul_twoway_left (Global.const (G.res _mi2)) lo))) (Mask.reval_reward (Petit.of_knotted (α:=fun _=>(fixed (Type 0)).El) (Knotted.const (fixed ℝ)) (isInternal_const _ (B:=fixed (Type 0)) (fixed ℝ)).legal) (Petit.of_knotted (Knotted.const (G.line (-_mi2) _mi2 (Scale.Mod.neg _mi3) _mi3)) fun I_1=>plot_fun fun J r x a=>legal_auto (G.line (-_mi2) _mi2 (Scale.Mod.neg _mi3) _mi3) J) fun J r a k a_1=>hf J r a (fun i=>(x (r i)).cut (k i)) (fun i=>(z (r i)).cut (k i)) (rich_cut_apply (Richly.pull hx r a) a_1) (rich_cut_apply (Richly.pull hz r a) a_1))))
lemma penalty_cross (hx:Richly x) (hz:Richly z)
    (hf:∀ (J:NSA.Obj.{3}) (r:J→I),IsInternal r → ∀ u y,
      Richly u→Richly y→Penalty (fun j=>f (r j) (u j) (y j)))
    (hi:TwoWay (fun i=>f i ⊤ ⊤)) (lo:TwoWay (fun i=>f i ⊥ ⊥)) :
    Penalty (fun i=>(x i).cross (z i) (f i)):=by
  obtain ⟨_,_,e⟩:=cross_repr (f:=f) hx hz
    (fun _ _ h _ _ k l=>(hf _ _ h _ _ k l).legal)
  rw [e]
  focus (rename_i _mi0 _mi1 _mi2 _mi3;exact (Penalty.add (Penalty.sub_reward (TwoWay.penalty (RichRules.mul_twoway_left (Global.const (G.res (-_mi2))) hi)) (TwoWay.reward (RichRules.mul_twoway_left (Global.const (G.res _mi2)) lo))) (Mask.reval_penalty (Petit.of_knotted (α:=fun _=>(fixed (Type 0)).El) (Knotted.const (fixed ℝ)) (isInternal_const _ (B:=fixed (Type 0)) (fixed ℝ)).legal) (Petit.of_knotted (Knotted.const (G.line (-_mi2) _mi2 (Scale.Mod.neg _mi3) _mi3)) fun I_1=>plot_fun fun J r x a=>legal_auto (G.line (-_mi2) _mi2 (Scale.Mod.neg _mi3) _mi3) J) fun J r a k a_1=>hf J r a (fun i=>(x (r i)).cut (k i)) (fun i=>(z (r i)).cut (k i)) (rich_cut_apply (Richly.pull hx r a) a_1) (rich_cut_apply (Richly.pull hz r a) a_1))))
lemma twoway_cross (hx:Richly x) (hz:Richly z)
    (hf:∀ (J:NSA.Obj.{3}) (r:J→I),IsInternal r → ∀ u y,
      Richly u→Richly y→TwoWay (fun j=>f (r j) (u j) (y j))) :
    TwoWay (fun i=>(x i).cross (z i) (f i)):=by
  have hv:=petit_ambient hx
  have hw:=petit_ambient hz
  have hi:TwoWay (fun i=>f i ⊤ ⊤):=hf _ (fun i=>i) (by (exact (IsInternal.id))) _ _ (by (exact (Sub.rich_petit hv (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hv)) fun I_1=>plot_fun fun J r x a=>Plot.app (Sub.legal_top J) (Plot.app (hv.legal J) a))))) (by (exact (Sub.rich_petit hw (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hw)) fun I_1=>plot_fun fun J r x a=>Plot.app (Sub.legal_top J) (Plot.app (hw.legal J) a)))))
  have lo:TwoWay (fun i=>f i ⊥ ⊥):=hf _ (fun i=>i) (by (exact (IsInternal.id))) _ _ (by (exact (Sub.rich_petit hv (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hv)) fun I_1=>plot_fun fun J r x a=>Plot.app (Sub.legal_bot J) (Plot.app (hv.legal J) a))))) (by (exact (Sub.rich_petit hw (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hw)) fun I_1=>plot_fun fun J r x a=>Plot.app (Sub.legal_bot J) (Plot.app (hw.legal J) a)))))
  constructor <;> (first | (exact (reward_cross hx hz (fun J r a u y a_1 a_2=>TwoWay.reward (hf J r a u y a_1 a_2)) hi lo)) | (exact (penalty_cross hx hz (fun J r a u y a_1 a_2=>TwoWay.penalty (hf J r a u y a_1 a_2)) hi lo)))
variable {g:∀ i,(v i).Sub→G.R}
lemma twoway_lift (hx:Richly x)
    (hg:∀ (J:NSA.Obj.{3}) (r:J→I),IsInternal r →
      ∀ u,Richly u→TwoWay (fun j=>g (r j) (u j))) :
    TwoWay (fun i=>(x i).lift (g i)):=by unfold lift;(exact (twoway_cross hx hx fun J r a u y a_1 a_2=>hg J r a u a_1))
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.StagePortal
open Stage Stage.Obj
variable {I:Type} {s:ScoreScale I} {C:I→Stage}
open Topology
variable {D:Stage}
lemma full_of_free (P:StagePortal s C D) [D.Strict] (hs:s.Free):D.Full where
  complete x:=by
    apply UniformSpace.complete_of_cauchySeq_tendsto
    intro u hu
    obtain ⟨X,⟨l⟩⟩:=P.lift x
    choose U hU using fun k=>l.cut_surj (u k)
    let f (k:ℕ) (i:I) (V:(X i).Cut):=d1 (U k i) V
    have read k (V:X.Cuts) :
        s.Reads (fun i=>f k i (V i)) (dist (u k) (l.cut V)):=by
      rw [← hU k]
      exact (l.reads_gap (U k) V).add (l.reads_gap V (U k))
    have c k:CauchySeq (fun n=>dist (u k) (u n)) :=
      ((uniformContinuous_const (b:=u k)).dist uniformContinuous_id).comp_cauchySeq hu
    choose t ht using fun k=>cauchySeq_tendsto_of_complete (c k)
    obtain ⟨V,-,hV⟩:=s.diagonal hs f t (fun _ _=>True) (by
      intro F ε hε
      obtain ⟨n,hn⟩:=(F.eventually_all.mpr fun k _=>Metric.tendsto_nhds.mp (ht k) ε hε).exists
      refine ⟨U n,Eventually.of_forall fun _=>trivial,fun k hk => ?_⟩
      have r:=read k (U n)
      rw [hU] at r
      exact r.tendsto.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (hn k hk))))
    refine ⟨l.cut V,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hu (ε/2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [(read k V).unique (hV k)]
    refine lt_of_le_of_lt (le_of_tendsto (ht k) ?_) (half_lt_self hε)
    exact (eventually_ge_atTop N).mono fun n hn=>(hN k hk n hn).le
namespace Forest
variable (F:Forest s C)
lemma strict:F.D.Strict:=by
  refine ⟨fun x=>⟨?_⟩⟩
  intro A B h
  obtain ⟨X,⟨l⟩⟩:=F.portal.lift x
  obtain ⟨U,rfl⟩:=l.cut_surj A
  obtain ⟨V,rfl⟩:=l.cut_surj B
  refine lt_of_le_of_ne (len_mono h.le) fun e=>h.not_ge ?_
  have hv:=l.reads_gap V U
  rw [gap_of_ge h.le,e,sub_self] at hv
  exact l.iso.symm.hom.comap_mono (F.cut_le hv)
lemma bounded:F.D.Bounded:=by
  refine ⟨{j // s.Fits (F.S j)},fun j=>F.portal.base _ j.property,fun x => ?_⟩
  obtain ⟨X,⟨l⟩⟩:=F.portal.lift x
  obtain ⟨j,⟨e⟩⟩:=F.cover X
  have h:s.Fits (F.S j):=l.bound.congr fun i=>(e i).vol_eq.symm
  exact ⟨⟨j,h⟩,⟨((F.portal.root h).mapIso l e).symm⟩⟩
end Forest
instance theory:StagePortalTheory where
  motion s _ _ M u hu:=by
    obtain ⟨F,rfl⟩:=Forest.exists_of_bounded s M
    have:=F.strict
    exact ⟨F.D,F.portal,F.motion u hu,F.bounded,F.strict,F.portal.full_of_free,
      rfl,⟨F.swing u hu⟩⟩
end OAI.NumberTheory.RFS.StagePortal
end
