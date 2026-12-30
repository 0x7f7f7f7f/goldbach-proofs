import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P002
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P003
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P005
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P009
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P010
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P015
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P057
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P059
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P060
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P061
import Mathlib
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Convex.Jensen
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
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
variable [Fintype α] {L:Type} [Fintype L]
open Classical
namespace Ray
variable (R:Ray P S) {h:ℝ}
def flare (w:World S p α):=R.imageTone w (fun a=>Pi.single a (1:ℤ))
lemma palette_ideal (fit:R.Fits h) {w:World S p α} {c} (hc:c∈R.palette h w)
    {x:α→P.R}
    (mem : ∑ a,(P.wmap w.M.A) (x a)*R.flare w a∈R.D.ideal.map (P.wmap w.M.A)) :
    ∑ a,c a*x a∈R.D.ideal :=
  hc _ (R.hear_of_proj fit mem)
lemma palette_plane (fit:R.Fits h) {w:World S p α} {c} (hc:c∈R.palette h w)
    {X:Plane P L} (hx:R.D.plinth L≤X) {x:α→L→P.T}
    (mem : ∑ a,R.flare w a•(P.overMap w.M.A ∘ x a)∈extend X w.M.A) :
    ∑ a,c a•x a∈X:=by
  let b:=RingOfIntegers.basis K
  have xf:=(flat_le b).mpr hx
  rw [Pane.flat_plinth] at xf
  rw [← xray_flat b, ← R.D.dual_dual xf]
  intro r hr
  simp only [map_sum,map_smul,sum_dotProduct,smul_dotProduct,smul_eq_mul]
  refine R.palette_ideal fit hc ?_
  have:=extended_dot b R.D mem hr
  simp only [map_sum,map_smul,xray_over,dotProduct_sum,dotProduct_smul,smul_eq_mul] at this
  convert! this using 2
  apply W.ext
  intro a
  simp [mul_comm,dotProduct]
def overcast (w:World S p α) (x:α→P.T) :=
  ∑ a,R.flare w a•P.overMap w.M.A (x a)
def undercast (c:α→P.R) (x:α→P.T):=P.ι (∑ a,c a•x a)
lemma of_wave (w:World S p α) (x:α→𝓞 K) :
    R.overcast w (Over.ofR P.R ∘ x)=wave w R.E R.c x:=by
  let b:=RingOfIntegers.basis K
  refine Over.ext b (fun i => ?_)
  simp only [overcast,Function.comp_apply,oveR,map_sum,map_smul,Over.coord_ofR,
    smul_eq_mul,wave,AddMonoidHom.comp_apply,Model.coord_oe]
  refine Eq.trans ?_ (congrArg (w.M.wact.e R.E (R.E.slab R.c)) (w.coord_signal b i x).symm)
  change _=w.proj R.E (R.E.slab R.c) (fun a=>(b.repr (x a) i:Ainf p))
  rw [show (fun a=>(b.repr (x a) i:Ainf p)) =
      ∑ a,b.repr (x a) i•(fun d=>((Pi.single d 1:α→ℤ) a:Ainf p)) by
    funext;simp [Pi.single_apply]]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [map_zsmul,zsmul_eq_mul,mul_comm]
  rfl
omit [Fintype L] in
lemma of_blend (c:α→P.R) (x:α→L→𝓞 K) (i:L) :
    undercast c (fun a=>Over.ofR _ (x a i))=P.blend c x i:=by
  change _=P.ι (P.ink c x i)
  rw [ink,Finset.sum_apply];rfl
lemma hue_cast (fit:R.Fits h) {w:World S p α} {c} (hc:c∈R.palette h w)
    {x:α→P.T} {d:P.T} (div:P.overMap w.M.A d ∣ R.overcast w x) :
    undercast c x∈P.I d⊔P.crate R.D.k R.D.d:=by
  let X:=P.trace (lanes Unit (P.I d⊔P.crate R.D.k R.D.d))
  have lo:R.D.plinth Unit≤X:=by
    rw [←P.trace_crate]
    exact Submodule.comap_mono (lanes_mono _ le_sup_right)
  let v:Unit→P.T:=fun _=>d
  have vX:v∈X:=mem_lanes.mpr fun _ =>
    Submodule.mem_sup_left (P.mem_I.mpr (P.atX_self d))
  have m : ∑ a,c a•(fun _:Unit=>x a)∈X:=by
    refine R.palette_plane fit hc lo ?_
    obtain ⟨b,e⟩:=div
    convert! Submodule.smul_mem _ b (extend_of vX) using 1
    funext
    rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    exact e
  rw [show undercast c x=P.push (∑ a,c a•(fun _:Unit=>x a)) () by
    change _=P.ι ((∑ a,c a•(fun _:Unit=>x a)) ())
    rw [Finset.sum_apply];rfl]
  exact mem_lanes.mp m _
end Ray
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
def clearance (K:Type) [Field K] [NumberField K] (p:Nat.Primes):ℕ :=
  ⌈diffLog K p/Real.log p.val⌉₊
variable (j:Shift J) (m:ℕ)
lemma conduct_c (σ:Gal(K/ℚ)) :
    (∑ τ,P.c (j,σ) (j,τ))≤P.e j*clearance K p:=by
  rw [← Nat.cast_le (α:=ℝ), ← mul_le_mul_iff_left₀ P.μ_pos,Nat.cast_sum,P.c_sum,
    Nat.cast_mul,mul_right_comm (P.e j:ℝ),P.e_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm]
  exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast p.property.one_lt))).mp (Nat.le_ceil _)
open Classical
lemma conduct_single (σ) :
    P.pi^clearance K p∈box (P.β (j,σ)) (P.other j 1 σ):=by
  let x:=P.β (j,σ)
  have h:P.U^(∑ τ,P.c (j,σ) (j,τ))∈box x (P.other j 1 σ):=by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ),P.c_self,zero_add,
      ← Finset.prod_pow_eq_pow_sum]
    apply box_prod
    intro τ hτ
    have ne:(j,σ)≠(j,τ):=fun e=>(Finset.mem_erase.mp hτ).1 (congrArg Prod.snd e.symm)
    rw [B,pow_one]
    change _∈box (P.β (j,σ)) _
    rw [P.box_beta ne]
    exact box_right _ _
  have h':P.pi∈box x (P.U^P.e j):=by
    have u:=P.box_switch (P.beta_dvd_X (j,σ))
    exact u ▸ box_right _ _
  apply box_le (box_left x _) (Ideal.mem_of_dvd _ (pow_dvd_pow P.U (P.conduct_c j σ)) h)
  simpa only [pow_one,← pow_mul] using
    box_pow h' (show 1+clearance K p≤clearance K p+1 by omega)
lemma conduct_many (σ) :
    P.pi^(2*m*clearance K p)∈box (P.B j m σ) (P.other j m σ):=by
  rw [mul_comm,pow_mul,
    show P.other j m σ=P.other j 1 σ^m by simp [other,B,Finset.prod_pow]]
  exact box_pow (P.conduct_single j σ) (by omega)
lemma conduct :
    (OAI.NumberTheory.RankCircuits.WPrism.move (P.pp^(2*m*clearance K p)) (P.sep j m))≤P.lat (P.X j^m):=by
  rw [← unit_scale,P.pp_pow,scale_le]
  intro a ha
  obtain ⟨r,e⟩:=(P.sep_iff j m).mp ha
  refine (P.on_lat _).of_eq (b:=P.ι (P.pi^(2*m*clearance K p)) *
    P.stitch j m (fun σ=>P.ι (r σ))) (by rw [map_mul,e,← map_mul]) ?_
  rw [P.stitch_eq,Finset.mul_sum]
  apply Submodule.sum_mem
  intro σ _
  rw [← P.mul_other j m σ,mul_left_comm]
  apply (P.fork_other j m σ).lands.mpr
  rw [← map_mul,P.ι_cut (P.clean_B ..)]
  exact Ideal.mul_mem_right _ _ (P.conduct_many j m σ)
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable (j:Shift J) (m:ℕ)
def rat:=P.pp*P.uu^(-(P.e j:ℤ))
def ratio:P.Lattice := ⨆ k:ℤ,(OAI.NumberTheory.RankCircuits.WPrism.move (P.rat j^k) (P.sep j m))
lemma ratio_base (k:ℤ):(OAI.NumberTheory.RankCircuits.WPrism.move (P.rat j^k) (P.sep j m))≤P.ratio j m :=
  le_iSup (fun k:ℤ=>(OAI.NumberTheory.RankCircuits.WPrism.move (P.rat j^k) (P.sep j m))) k
lemma sep_ratio:P.sep j m≤P.ratio j m:=by
  simpa [shift_one] using P.ratio_base j m 0
lemma on_ratio:P.On (P.X j^m) (P.ratio j m) :=
  (P.on_sep j m).mono (P.sep_ratio j m)
lemma shift_iSup {A:Type} (u:P.Fˣ) (L:A→P.Lattice) :
    (OAI.NumberTheory.RankCircuits.WPrism.move u ((⨆ i,L i))) = ⨆ i,(OAI.NumberTheory.RankCircuits.WPrism.move u (L i)) :=
  scale_iSup (u:P.F) _
lemma ratio_rat (k:ℤ) :
    (OAI.NumberTheory.RankCircuits.WPrism.move (P.rat j^k) (P.ratio j m))≤P.ratio j m:=by
  rw [ratio,P.shift_iSup]
  exact iSup_le fun i=>by rw [← shift_mul, ← zpow_add];exact P.ratio_base j m _
lemma ratio_clear :
    (OAI.NumberTheory.RankCircuits.WPrism.move (P.pp^m) (P.ratio j m))≤P.sep j m:=by
  rw [ratio,P.shift_iSup]
  refine iSup_le fun i => ?_
  rw [← shift_mul,rat,mul_zpow,← zpow_mul, ← mul_assoc, ← zpow_natCast P.pp m,
    ← zpow_add]
  exact P.pp_uu (P.on_sep j m) (by rw [mul_add,neg_mul,add_neg_cancel_right])
lemma ratio_scale {a:P.F} (ha:a∈P.sep j m) :
    (OAI.NumberTheory.RankCircuits.WPrism.scale a (P.ratio j m))≤P.ratio j m:=by
  rw [ratio,scale_iSup]
  refine iSup_mono fun k => ?_
  rw [scale_shift]
  exact shift_mono _ (P.sep_scale _ _ ha)
lemma ratio_pad {n} (h:m≤n) :
    P.ratio j n⊔P.I (P.X j^m)=P.ratio j m:=by
  apply le_antisymm
  · refine sup_le ?_ (P.on_ratio ..)
    unfold ratio
    exact iSup_mono fun k=>shift_mono _ (le_sup_left.trans_eq (P.sep_pad j m h))
  · rw [ratio, ← P.sep_pad j m h]
    exact iSup_le fun k=>by rw [shift_sup,P.I_shift];exact sup_le_sup (P.ratio_base ..) le_rfl
lemma ratio_pp_uu {a b:ℤ} (h:0≤(P.e j:ℤ)*a+b) :
    (OAI.NumberTheory.RankCircuits.WPrism.move ((P.pp^a*P.uu^b)) (P.ratio j m))≤P.ratio j m:=by
  rw [show P.pp^a*P.uu^b=P.rat j^a*P.uu^((P.e j:ℤ)*a+b) by
    rw [rat,mul_zpow, ← zpow_mul,mul_assoc, ← zpow_add,neg_mul,neg_add_cancel_left],shift_mul]
  refine le_trans (shift_mono _ ?_) (P.ratio_rat ..)
  rw [← Int.toNat_of_nonneg h,zpow_natCast]
  exact P.uu_le _ _
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable (j:Shift J) (m:ℕ)
def contact (s:Finset (Gal(K/ℚ))) :=
  ∑ σ∈s, ∑ τ∈s,P.c (j,σ) (j,τ)
open Classical
variable {s:Finset (Gal(K/ℚ))} {σ:Gal(K/ℚ)}
lemma contact_insert (h:σ∉s) :
    P.contact j (insert σ s)=(∑ τ∈s,P.c (j,σ) (j,τ))*2+P.contact j s:=by
  unfold contact
  simp only [Finset.sum_insert h,P.c_self,zero_add,Finset.sum_add_distrib]
  rw [show (∑ τ∈s,P.c (j,τ) (j,σ)) = ∑ τ∈s,P.c (j,σ) (j,τ) from
    Finset.sum_congr rfl (fun _ _=>P.c_symm ..)]
  ring
lemma mult_rest (h:σ∉s) :
    mult (P.B j m σ) (∏ τ∈s,P.B j m τ) =
      P.q^((∑ τ∈s,P.c (j,σ) (j,τ))*(m*m)):=by
  have d {τ} (ht:τ∈s):(j,σ)≠(j,τ):=by rintro e;cases e;contradiction
  rw [mult_prod (fun _ ht=>(P.beta_beta (d ht)).powers _ _),Finset.sum_mul,
    ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro τ ht
  rw [(P.beta_beta (d ht)).mult_powers,P.mult_beta_beta (d ht),← pow_mul]
lemma sep_sq :
    rix (P.lat (P.X j^m)) (P.sep j m)^2 =
      P.q^(P.contact j Finset.univ*(m*m)):=by
  rw [sep, ← P.prod_B]
  suffices ∀ s:Finset (Gal(K/ℚ)),
      rix (P.lat (∏ σ∈s,P.B j m σ)) (⨅ σ∈s,P.lat (P.B j m σ))^2 =
        P.q^(P.contact j s*(m*m)) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty=>simp [P.lat_one,rix_of_le,contact]
  | insert σ s h ih =>
    have k:P.lat (∏ σ∈s,P.B j m σ) ≤ ⨅ σ∈s,P.lat (P.B j m σ) :=
      le_iInf₂ (fun _ h=>P.lat_mono (Finset.dvd_prod_of_mem _ h))
    rw [Finset.prod_insert h,Finset.iInf_insert,(P.fork_B j m h).rix_relax k,
      mul_pow,P.mult_rest j m h,ih, ← pow_mul, ← pow_add,P.contact_insert j h]
    ring_nf
lemma linked_sep:Linked (P.lat (P.X j^m)) (P.sep j m):=by
  apply linked_of_le (P.lat_sep ..)
  exact pow_ne_zero_iff (by decide:2≠0) |>.mp (P.sep_sq j m ▸ pow_ne_zero _ P.q_ne)
variable [IsGalois ℚ K]
lemma contact_mass :
    P.contact j Finset.univ*P.μ =
      Module.finrank ℚ K*((p.val:ℝ)^(-j.val)*diffLog K p):=by
  rw [contact,Nat.cast_sum,Finset.sum_mul]
  simp_rw [Nat.cast_sum,P.c_sum]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]
lemma gap_sep :
    P.gap (P.lat (P.X j^m)) (P.sep j m) =
      m^2*Module.finrank ℚ K*((p.val:ℝ)^(-j.val)*diffLog K p)/2:=by
  rw [P.gap_eq (P.lat_sep ..),len]
  have e:=congrArg (fun a:ℕ=>Real.log a*P.factor) (P.sep_sq j m)
  simp only [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at e
  have f:Real.log P.q*P.factor=P.μ :=
    mul_div_cancel₀ _ P.log_q_pos.ne'
  linear_combination e/2+(P.contact j Finset.univ:ℝ)*(m:ℝ)^2/2*f +
    (m:ℝ)^2/2*P.contact_mass j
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
namespace Ray
variable (R:Ray P S) {h:ℝ}
variable [Finite α]
lemma salvage (w:World S p α) [DecidableEq ι] {X:Plane P ι} {x y:α→ι→𝓞 K}
    (mem:∀ a,Over.ofR P.R ∘ y a∈X)
    {d:ι→P.T} (warp:∀ i,Pi.single i (d i)∈X)
    (pad:∀ i,P.overMap w.M.A (d i) ∣ wave w R.E R.c (fun a=>x a i - y a i)) :
    waves w R.E R.c x∈extend X w.M.A:=by
  let:=Fintype.ofFinite α
  have my:waves w R.E R.c y∈extend X w.M.A:=by
    have e:waves w R.E R.c y = ∑ a,Over.ofL K (R.flare w a) •
        (P.overMap w.M.A ∘ (Over.ofR P.R ∘ y a)):=by
      funext i
      rw [waves,←R.of_wave,overcast,Finset.sum_apply]
      exact Finset.sum_congr rfl (fun a _=>Algebra.smul_def (R.flare w a) (P.overMap w.M.A _))
    rw [e]
    exact sum_mem (fun a _=>Submodule.smul_mem _ _ (extend_of (mem a)))
  choose z e using pad
  have t:waves w R.E R.c x=waves w R.E R.c y +
      ∑ i,z i•(P.overMap w.M.A ∘ Pi.single i (d i)):=by
    funext i
    rw [Pi.add_apply,waves,waves,Finset.sum_apply,Finset.sum_eq_single i]
    · rw [←sub_eq_iff_eq_add', ←map_sub,Pi.smul_apply,Function.comp_apply,Pi.single_eq_same,
        smul_eq_mul,mul_comm]
      exact e i
    · intro j _ h;simp [h.symm]
    · simp
  rw [t]
  exact add_mem my (sum_mem (fun i _=>Submodule.smul_mem _ _ (extend_of (warp i))))
end Ray
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
structure Cabin (_:WPrism v J) where
  j:Shift J
  m:ℕ
namespace Cabin
variable {P} (X:Cabin P)
def code:=P.X X.j^X.m
def beta:=P.B X.j X.m
def ghost:=P.I X.code
def lat:=P.lat X.code
def sep:=P.sep X.j X.m
def ratio:=P.ratio X.j X.m
def rack (i:Fin 3):=if i=0 then X.lat else if i=1 then X.sep else X.ratio
def berth (a:Gauge):=(OAI.NumberTheory.RankCircuits.WPrism.move (P.pp^a.shift) (X.rack a.shape))
lemma rack_mono:Monotone X.rack:=by
  intro i j h
  rcases h.eq_or_lt with rfl|l
  · exact le_rfl
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact P.lat_sep ..
  · exact (P.lat_sep ..).trans (P.sep_ratio ..)
  · exact P.sep_ratio ..
lemma on (i):P.On X.code (X.rack i) :=
  (P.on_lat X.code).mono (X.rack_mono (Fin.zero_le _))
lemma on_berth (a):P.On X.code (X.berth a) :=
  (X.on _).shift _
lemma ghost_shift (u):(OAI.NumberTheory.RankCircuits.WPrism.move u X.ghost)=X.ghost:=P.I_shift ..
lemma berth_zero (i):X.berth ⟨i,0⟩=X.rack i:=by simp [berth,shift_one]
lemma berth_twist (a:Gauge) (e:ℤ) :
    X.berth ⟨a.shape,a.shift+e⟩=(OAI.NumberTheory.RankCircuits.WPrism.move (P.pp^e) (X.berth a)):=by
  rw [add_comm];simp [berth,zpow_add,shift_mul]
lemma scale_sep {x} (hx:x∈X.sep) {i:Fin 3} (h:1 ≤ i) :
    (OAI.NumberTheory.RankCircuits.WPrism.scale x (X.rack i))≤X.rack i:=by
  rcases show i=1∨i=2 by omega with rfl|rfl
  · exact P.sep_scale _ _ hx
  · exact P.ratio_scale _ _ hx
lemma code_off (h:X.m=0):X.code=1:=by simp [code,h]
lemma ghost_off (h:X.m=0):X.ghost = ⊤ := by
  rw [ghost,X.code_off h]
  ext
  simp [mem_I,atX_zero]
lemma top_off {L} (h:X.m=0) (k:X.ghost≤L):L = ⊤ :=
  top_unique (by rwa [← X.ghost_off h])
def Part (Y:Cabin P):=X.m=0∨X.j=Y.j∧X.m≤Y.m
variable {X} {Y:Cabin P}
lemma Part.code (h:X.Part Y):X.code ∣ Y.code:=by
  rcases h with l|⟨e,l⟩
  · rw [X.code_off l];exact one_dvd _
  · unfold Cabin.code;rw [e];exact pow_dvd_pow _ l
lemma Part.beta (h:X.Part Y) (σ):X.beta σ ∣ Y.beta σ:=by
  unfold Cabin.beta
  rcases h with l|⟨e,l⟩
  · simp [B,l]
  · rw [e];exact pow_dvd_pow _ l
lemma Part.ghost (h:X.Part Y):Y.ghost≤X.ghost:=P.I_mono h.code
lemma Part.rack (h:X.Part Y) (i) :
    Y.rack i⊔X.ghost=X.rack i:=by
  rcases h with l|⟨e,l⟩
  · rw [X.top_off l (X.on i),X.ghost_off l,sup_top_eq]
  simp only [Cabin.rack,lat,sep,ratio,Cabin.ghost,Cabin.code,e]
  split
  · exact P.lat_pad (pow_dvd_pow _ l)
  split
  · exact P.sep_pad _ _ l
  · exact P.ratio_pad _ _ l
lemma Part.berth (h:X.Part Y) (a) :
    Y.berth a⊔X.ghost=X.berth a:=by
  rw [Cabin.berth,Cabin.berth,← h.rack,shift_sup,X.ghost_shift]
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Cabin
variable {P} (X:Cabin P)
lemma clean:P.Clean X.code:=(P.clean_X X.j).pow X.m
variable [IsGalois ℚ K]
open Module
lemma fee_U:StepCost P.uu X.lat (X.m*finrank ℚ K*P.μ):=by
  rw [mul_comm (X.m:ℝ), ← Nat.cast_mul]
  refine P.step_of_mult X.clean P.uu_val ?_
  rw [code,mult_comm,(P.X_U _).symm.mult_pow,mult_comm,P.mult_X_U,←pow_mul]
lemma fee_P:StepCost P.pp X.lat
    (X.m*finrank ℚ K*((p.val:ℝ)^(-(X.j:ℤ))*Real.log p.val)):=by
  rw [← P.e_mul, ←mul_assoc,mul_assoc (X.m:ℝ) _ (P.e X.j:ℝ),
    mul_comm (X.m:ℝ),←Nat.cast_mul,←Nat.cast_mul]
  refine P.step_of_mult X.clean P.pp_val ?_
  rw [code,mult_comm,(P.X_pi _).symm.mult_pow,mult_comm,P.mult_X_pi,←pow_mul]
lemma link_rack (i):Linked X.lat (X.rack i):=by
  have h:Linked X.lat X.sep:=P.linked_sep ..
  have g:=((X.fee_P.of_link h).pow X.m).1
  have k:(OAI.NumberTheory.RankCircuits.WPrism.move (P.pp^X.m) X.ratio)≤X.sep:=P.ratio_clear ..
  have t:=(g.sub le_rfl (P.pp_le _ _) (shift_mono _ (P.sep_ratio ..)) k).shift (P.pp^X.m)⁻¹
  rw [shift_inv,shift_inv] at t
  rw [rack]
  split
  · exact Linked.refl _
  split
  · exact h
  · exact h.trans t
lemma link (a):Linked X.lat (X.berth a) :=
  (X.link_rack _).trans (((X.fee_P.of_link (X.link_rack _)).zpow _).1.symm)
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Cabin
variable {P} {X Y Z:Cabin P}
def lock (X Y:Cabin P):=P.lat (X.code*Y.code)
def slit (X Y:Cabin P):=P.cut X.code Y.code
def polar (X Y:Cabin P):=P.focusOn X.code Y.code
def SplitJoint (X Y:Cabin P):=P.Fork X.code Y.code
lemma lock_swap (X Y:Cabin P):X.lock Y=Y.lock X:=by
  rw [lock,lock,mul_comm]
lemma lock_off (x:X.m=0) (y:Y.m=0):X.lock Y = ⊤ := by
  rw [lock,X.code_off x,Y.code_off y,mul_one,P.lat_one]
lemma lat_off (x:X.m=0):X.lat = ⊤ := by rw [lat,X.code_off x,P.lat_one]
lemma split_off (x:X.m=0) (y:Y.m=0):X.SplitJoint Y:=by
  rw [SplitJoint,X.code_off x,Y.code_off y]
  exact ⟨P.clean_one,P.clean_one,⟨1,0,by simp⟩⟩
lemma split_of (h:X.j<Y.j):X.SplitJoint Y :=
  (P.fork_X h.ne).powers _ _
variable [IsGalois ℚ K]
lemma lock_vol (h:X.j<Y.j) :
    rix (X.lock Y) (X.lat⊓Y.lat)=rix ((OAI.NumberTheory.RankCircuits.WPrism.move (P.pp^X.m) Y.lat)) Y.lat:=by
  have f:P.Fork X.code Y.code:=split_of h
  refine f.rix_double.trans ?_
  rw [lat,← P.cut_shift _ (P.pp_pow _),P.rix_cut f.right,code,code,
    (P.X_X h.ne).mult_powers,(P.X_pi _).mult_powers,
    P.mult_X_X h,P.mult_X_pi,mul_comm X.m]
variable {d:ℕ}
lemma slits_u (h:X.j<Y.j) (l:P.e Y.j*(X.m+Y.m)≤d) :
    (OAI.NumberTheory.RankCircuits.WPrism.move (P.uu^d) X.lat)≤X.slit Y∧(OAI.NumberTheory.RankCircuits.WPrism.move (P.uu^d) Y.lat)≤Y.slit X:=by
  have s:P.U^d∈box X.code Y.code:=by
    refine Ideal.mem_of_dvd _ (pow_dvd_pow _ l) ?_
    rw [pow_mul]
    exact box_pow (by rw [P.box_lo h];exact box_right _ _) (Nat.le_succ _)
  rw [lat,lat,← P.cut_shift _ (P.uu_pow d),← P.cut_shift _ (P.uu_pow d)]
  exact ⟨P.cut_order s,P.cut_order (by rwa [box_comm])⟩
omit [IsGalois ℚ K] in
lemma room_left {e m n:ℕ} (p:0<e) (l:d+e*m≤e*n) :
    ∃ k,d≤e*k∧m+k≤n:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le
    (le_of_mul_le_mul_left (le_add_self.trans l) p)
  rw [mul_add] at l
  exact ⟨k,by omega⟩
lemma box_below (h:X.j<Y.j) (l:d+P.e Y.j*X.m≤P.e Y.j*Y.m) :
    Y.code∈box X.code (P.U^d):=by
  obtain ⟨k,dk,mk⟩:=room_left (P.e_pos _) l
  refine box_mono dvd_rfl (pow_dvd_pow _ dk) ?_
  rw [pow_mul]
  exact box_pow (by rw [← P.box_lo h];exact box_right _ _) (mk.trans (Nat.le_succ _))
lemma slit_lo (h:X.j<Y.j) (l:d+P.e Y.j*X.m≤P.e Y.j*Y.m) :
    X.slit Y≤(OAI.NumberTheory.RankCircuits.WPrism.move (P.uu^d) X.lat):=by
  rw [lat,← P.cut_shift _ (P.uu_pow d)]
  exact P.cut_order (box_below h l)
lemma slit_layer (h:X.j<Y.j) (i:Z.j=X.j) (m:Z.m≤X.m)
    (l:d+P.e Y.j*(X.m - Z.m)≤P.e Y.j*Y.m) :
    X.slit Y⊓Z.ghost≤(OAI.NumberTheory.RankCircuits.WPrism.move (P.uu^d) X.lat):=by
  let D:Cabin P:=⟨X.j,X.m - Z.m⟩
  have mz:X.code=Z.code*D.code:=by simp [code,D,i,← pow_add,m]
  have bz:Z.code*Y.code∈box X.code (P.U^d):=by
    rw [mz,box_comm]
    exact mul_box Z.code (by rw [box_comm];exact box_below (X:=D) h l)
  rw [lat,← P.cut_shift _ (P.uu_pow d)]
  refine le_trans ?_ (P.cut_order bz)
  have f:P.Fork Z.code Y.code:=split_of (by rwa [i])
  rintro a ⟨xa,za⟩
  obtain ⟨t,e⟩:=P.mem_cut.mp xa
  have dv:=P.atX_mono (show Z.code ∣ X.code by rw [mz];exact dvd_mul_right ..) e.symm
  rw [P.mem_I.mp za,map_mul,P.atX_zero] at dv
  obtain ⟨t,rfl⟩:=(P.atX_ι_zero f.left).mp
    (P.atX_zero.mpr (f.cop.dvd_of_dvd_mul_left dv))
  exact P.mem_cut.mpr ⟨t,by rw [mul_comm Z.code,mul_assoc,e]⟩
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Cabin
variable {P} {X Y Z:Cabin P}
lemma lock_coat (h:X.j<Y.j) {d g:ℕ}
    (l:d+P.e Y.j*(X.m+Y.m)≤P.e Y.j*g) :
    (OAI.NumberTheory.RankCircuits.WPrism.move (P.pp^g) (X.lock Y))≤(OAI.NumberTheory.RankCircuits.WPrism.move (P.uu^d) (X.lock Y)):=by
  have b:P.pi∈box (P.U^P.e Y.j) (P.X Y.j):=by
    rw [box_comm];exact P.pi_in Y.j
  have a:P.pi∈box (P.U^P.e Y.j) (P.X X.j):=by
    rw [box_comm]
    exact box_mono dvd_rfl (pow_dvd_pow _ (P.e_anti h.le)) (P.pi_in X.j)
  obtain ⟨k,dk,mk⟩:=room_left (P.e_pos _) l
  rw [lock, ← P.cut_shift _ (P.pp_pow g), ← P.cut_shift _ (P.uu_pow d)]
  apply P.cut_order
  rw [box_comm]
  refine box_mono (pow_dvd_pow _ dk) dvd_rfl ?_
  rw [pow_mul]
  exact (coat_pow b _).ins_pow _ a k g (by omega)
variable [IsGalois ℚ K] {f n:ℕ}
lemma slit_upper (h:X.j<Y.j) (s:P.e Y.j*f≤P.e X.j) (l:Y.m≤f*n) :
    (OAI.NumberTheory.RankCircuits.WPrism.move (P.pp^(X.m+n)) Y.lat)≤Y.slit X:=by
  rw [lat, ← P.cut_shift _ (P.pp_pow _)]
  apply P.cut_order
  refine box_mono (pow_dvd_pow _ l) dvd_rfl ?_
  rw [pow_mul]
  exact box_pow (by rw [P.box_hi h f s];exact box_right _ _) (by omega)
lemma slit_lower (h:X.j<Y.j) (s:P.e Y.j*f≤P.e X.j) (l:Y.m≤f*n) :
    Y.slit X≤(OAI.NumberTheory.RankCircuits.WPrism.move (P.pp^(X.m - n)) Y.lat):=by
  rcases le_total X.m n with mn|mn
  · rw [Nat.sub_eq_zero_of_le mn,pow_zero,shift_one]
    exact P.cut_lat ..
  rw [lat, ← P.cut_shift _ (P.pp_pow _)]
  apply P.cut_order
  refine box_mono (pow_dvd_pow _ l) dvd_rfl ?_
  rw [pow_mul]
  exact box_pow (by rw [← P.box_hi h f s];exact box_right _ _) (by omega)
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable {ι:Type} {P}
variable (X Y:P.Lattice)
lemma lanes_le [Nonempty ι]:lanes ι X≤lanes ι Y↔X≤Y :=
  ⟨fun h x m=>mem_lanes.mp (h ((mem_lanes (x:=fun _=>x)).mpr (fun _=>m)))
      Classical.ofNonempty,
    lanes_mono _⟩
lemma lanes_inj [Nonempty ι]:lanes ι X=lanes ι Y↔X=Y:=by simp [le_antisymm_iff,lanes_le]
lemma lanes_sup:lanes ι X⊔lanes ι Y=lanes ι (X⊔Y):=by
  refine le_antisymm (sup_le (lanes_mono _ le_sup_left) (lanes_mono _ le_sup_right))
    (fun r m => ?_)
  choose x hx y hy e using (fun i=>Submodule.mem_sup.mp (mem_lanes.mp m i))
  exact Submodule.mem_sup.mpr ⟨_,mem_lanes.mpr hx,_,mem_lanes.mpr hy,funext e⟩
lemma lanes_inf:lanes ι X⊓lanes ι Y=lanes ι (X⊓Y):=by
  ext;simp [mem_lanes,forall_and]
lemma lanes_shift (u:P.Fˣ) :
    (lanes ι X).map ((u:P.F)•LinearMap.id)=lanes ι ((OAI.NumberTheory.RankCircuits.WPrism.move u X)):=by
  refine le_antisymm ?_ (fun r m => ?_)
  · rintro _ ⟨x,h,rfl⟩;exact mem_lanes.mpr (fun i=>in_shift u (mem_lanes.mp h i))
  choose x hx e using (fun i=>mem_shift.mp (mem_lanes.mp m i))
  exact ⟨_,mem_lanes.mpr hx,funext e⟩
lemma lanes_unshift (u:P.Fˣ) :
    (lanes ι X).comap ((u:P.F)•LinearMap.id)=lanes ι ((OAI.NumberTheory.RankCircuits.WPrism.move (u⁻¹) X)):=by
  ext
  rw [Submodule.mem_comap,mem_lanes,mem_lanes]
  refine forall_congr' (fun _ => ?_)
  symm
  rw [← cancel_shift u, ← shift_mul,mul_inv_cancel,shift_one]
  rfl
variable [Fintype ι]
def penNib (A:Matrix ι ι P.F):(ι→P.F) →ₗ[P.T] (ι→P.F) :=
  (Matrix.mulVecLin A).restrictScalars _
lemma penNib_le (A:Matrix ι ι P.F) :
    lanes ι X≤(lanes ι Y).comap (penNib A) ↔
      ∀ i j,(OAI.NumberTheory.RankCircuits.WPrism.scale (A i j) X)≤Y:=by
  classical
  constructor
  · intro h i j
    refine scale_le.mpr (fun x hx => ?_)
    have m:A.mulVec (Pi.single j x)∈lanes ι Y :=
      h (mem_lanes.mpr (by intro k;simp [Pi.single_apply];split <;> simp [hx]))
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using mem_lanes.mp m i
  · exact fun h _ m=>mem_lanes.mpr fun i =>
      sum_mem (fun j _=>h i j (in_scale _ (mem_lanes.mp m j)))
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
lemma crate_cross (j d e:ℕ) :
    P.crate j (d+e)⊓((OAI.NumberTheory.RankCircuits.WPrism.move (P.uu^d) P.O))=(OAI.NumberTheory.RankCircuits.WPrism.move (P.uu^d) (P.crate j e)):=by
  have le:=shift_mono (P.uu^d) (P.crate_O j e)
  have test (x:P.T) :
      (↑(P.uu^d):P.F)*P.ι x∈P.crate j (d+e) ↔
        (↑(P.uu^d):P.F)*P.ι x∈(OAI.NumberTheory.RankCircuits.WPrism.move (P.uu^d) (P.crate j e)):=by
    rw [cancel_shift,P.uu_pow,← map_mul,P.crate_ι,P.crate_ι]
    unfold Pane.slab;dsimp
    rw [pow_add]
    exact (P.axes.powers ..).box_cancel
  ext x
  by_cases h:x∈(OAI.NumberTheory.RankCircuits.WPrism.move (P.uu^d) P.O)
  · obtain ⟨_,⟨y,rfl⟩,rfl⟩:=mem_shift.mp h
    rw [Submodule.mem_inf,and_iff_left h];exact test y
  · exact iff_of_false (fun m=>h m.2) (fun m=>h (le m))
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable {P} {ι:Type} [Fintype ι]
    (A B:Matrix ι ι P.F)
lemma penNib_mul:penNib (A*B)=(penNib A).comp (penNib B) :=
  LinearMap.ext (fun x=>(Matrix.mulVec_mulVec x A B).symm)
lemma penNib_add:penNib (A+B)=penNib A+penNib B :=
  LinearMap.ext (Matrix.add_mulVec A B)
lemma penNib_sub:penNib (A-B)=penNib A - penNib B :=
  LinearMap.ext (Matrix.sub_mulVec A B)
lemma penNib_smul (a:P.F):penNib (a•A)=a•penNib A :=
  LinearMap.ext (fun _=>Matrix.smul_mulVec ..)
lemma penNib_one [DecidableEq ι]:penNib (1:Matrix ι ι P.F) = .id :=
  LinearMap.ext Matrix.one_mulVec
variable (P)
def float (A:Matrix ι ι K):Matrix ι ι P.F:=A.map P.κ
omit [Fintype ι] in
lemma float_one [DecidableEq ι]:P.float (1:Matrix ι ι K)=1 :=
  Matrix.map_one _ (map_zero _) (map_one _)
def mast (q:Nat.Primes) (e:ℤ):P.Fˣ :=
  ((P.κ.isUnit_map (isUnit_iff_ne_zero.mpr
    (show (q.val:K)^e≠0 from zpow_ne_zero _ (by exact_mod_cast q.prop.ne_zero))))).unit
lemma mast_val (q e):(P.mast q e:P.F)=P.κ ((q.val:K)^e):=rfl
omit [Fintype ι] in
lemma float_pow [DecidableEq ι] (q:Nat.Primes) (e:ℤ) :
    P.float ((q.val:K)^e•(1:Matrix ι ι K)) =
      (P.mast q e:P.F)•(1:Matrix ι ι P.F):=by
  rw [← P.float_one,mast_val]
  ext i j;exact map_mul P.κ _ _
lemma mast_add (q e f):P.mast q (e+f)=P.mast q e*P.mast q f:=by
  apply Units.ext
  simp [mast_val,zpow_add₀ (by exact_mod_cast q.prop.ne_zero:(q.val:K)≠0)]
lemma mast_as (q e) (u:P.Fˣ) (h:(u:P.F)=q.val):P.mast q e=u^e:=by
  let f:ℤ →+ Additive P.Fˣ :=
    AddMonoidHom.mk' (fun e=>Additive.ofMul (P.mast q e)) (fun e n=>P.mast_add q e n)
  have l:P.mast q e=P.mast q 1^e:=by
    have m:=map_zsmul f e 1
    rw [zsmul_eq_mul,mul_one,Int.cast_id] at m
    exact m
  rw [l,show P.mast q 1=u by apply Units.ext;simp [mast_val,h]]
lemma mast_p (e):P.mast p e=P.pp^e :=
  P.mast_as p e P.pp (by simp [pp_val,pi])
lemma mast_off {q} (hq:q≠p) (e) (L:P.Lattice) :
    (OAI.NumberTheory.RankCircuits.WPrism.move (P.mast q e) L)=L:=by
  have unit:IsUnit (q.val:P.T):=by
    have h:=P.nat_unit q.val
      ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).not.mpr (fun e=>hq (Subtype.ext e.symm)))
    simpa using h.map (Over.ofL K)
  rw [P.mast_as q e (Units.map P.ι.toMonoidHom unit.unit) (by simp), ← map_zpow]
  generalize unit.unit^e=b
  let g:=Units.map P.ι.toMonoidHom
  change (OAI.NumberTheory.RankCircuits.WPrism.move (g b) L)=L
  refine le_antisymm (scale_ι (b:P.T) L) ?_
  rw [← shift_le_shift ((g b)⁻¹),shift_inv, ← map_inv]
  exact scale_ι ((b⁻¹:P.Tˣ):P.T) L
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ops
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
structure PriceLaw {V X:Type*} [Fintype V] [Flags X]
    (w:V→ℝ) (meter:Meter X) (price:(V→X)→X):Prop where
  zero:price 0=0
  lip (x y):dist (price x) (price y) ≤ ∑ v,w v*dist (x v) (y v)
  mono:Monotone price
  cash (x:V→X) (r:V→ℝ) :
    price (fun v=>shift (x v) (r v))=shift (price x) (∑ v,w v*r v)
  trace (x):len (price x) = ∑ v,w v*len (x v)
  act (x:V→X) (g:Gate) :
    price (fun v=>meter.act g (x v))=meter.act g (price x)
  diag (z:Chamber):price (fun _=>meter.eval z)=meter.eval z
variable [FlagTheory.{1}]
structure Site {V:Type} [Fintype V] (w:V→ℝ) (B:Type) where
  w_pos:∀ v,0<w v
  w_sum : ∑ v,w v=1
  budget:B→ℝ
  budget_nonneg:∀ b,0≤budget b
  L:Type 1
  [rankLat:RankLat L]
  total_one:total L=1
  meter:Meter (F L)
  price:(V→F L)→F L
  aux:F L→F L
  law:PriceLaw w meter price
  price_inc {I J:Set ℕ} (h:Disjoint I J) (c d:V→Chamber)
      (hc:∀ v,(c v).On I) (hd:∀ v,(d v).On J) :
    size (price (meter.eval ∘ c))^2 ≤
      pair (price (fun v=>cadd (meter.eval (c v)) (meter.eval (d v))))
        (price (meter.eval ∘ c))
  aux_act (x) (g:Gate):aux (meter.act g x)=meter.act g (aux x)
  aux_size (x):size (aux x) ≤ size x
  aux_asymptote (x):Tendsto (fun t:ℝ=>dil t⁻¹ (aux (dil t x))) atTop (𝓝 x)
instance rinst6fd2e9ce:rankInstanceType (@Site.rankLat) := @Site.rankLat
namespace Site
variable {V:Type} [Fintype V] {w:V→ℝ} {B:Type}
variable (s:Site w B)
abbrev X:=F s.L
lemma normalized:rate s.X=1:=(rate_F s.L).trans s.total_one
def atom (c:V→Chamber):s.X:=s.price (s.meter.eval ∘ c)
inductive Term (I:Set ℕ):s.X→Prop
  | zero:Term I 0
  | atom (c:V→Chamber) (hc:∀ v,(c v).On I):Term I (s.atom c)
  | shift {x}:Term I x→(a:ℝ)→Term I (shift x a)
  | dil {x}:Term I x→(a:ℝ)→Term I (dil a x)
  | sup {x y}:Term I x→Term I y→Term I (x⊔y)
  | inf {x y}:Term I x→Term I y→Term I (x⊓y)
end Site
end OAI.NumberTheory.RFS.Ops
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ops
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable [FlagTheory.{1}]
variable {V B:Type} [Fintype V] {w:V→ℝ}
structure Transfer (u:Filter ℕ) (s:ℕ→Site w B) (t:Site w B) where
  budget (b:B) (ε:ℝ) (hε:0<ε) :
    ∀ᶠ n in u,t.budget b≤(s n).budget b+ε
  Rel:((n:ℕ)→(s n).X)→t.X→Prop
  atom (c:V→Chamber):Rel (fun n=>(s n).atom c) (t.atom c)
  zero:Rel (fun _=>0) 0
  shift {X x}:Rel X x → ∀ a,Rel (fun n=>shift (X n) a) (shift x a)
  dil {X x}:Rel X x → ∀ a,Rel (fun n=>dil a (X n)) (dil a x)
  sup {X x Y y}:Rel X x→Rel Y y→Rel (fun n=>X n⊔Y n) (x⊔y)
  inf {X x Y y}:Rel X x→Rel Y y→Rel (fun n=>X n⊓Y n) (x⊓y)
  trace {X x}:Rel X x→Tendsto (fun n=>len (X n)) u (𝓝 (len x))
  size_limit {X x}:Rel X x→Tendsto (fun n=>size (X n)) u (𝓝 (size x))
structure Comparison (s:Site w B) (t:Bool→Site w B)
    (l:s.X) (H:s.L) where
  wt:Bool→ℝ
  pos (i):0<wt i
  sum_one : ∑ i,wt i=1
  budget (b) : ∑ i,wt i*(t i).budget b ≤ s.budget b
  g (i:Bool):s.X→(t i).X
  mono (i):Monotone (g i)
  zero (i):g i 0=0
  g_shift (i) (x) (a):g i (shift x a)=shift (g i x) a
  g_dil (i) (x) (a):g i (dil a x)=dil a (g i x)
  g_len (x) : ∑ i,wt i*len (g i x)=len x
  g_size (x) : ∑ i,wt i*size (g i x)^2=size x^2
  conditional (x):pair (indic H) x=len H*len (g true x)
  upper (x) (c:V→Chamber) :
    pair l x ≤ size l * √(∑ i,wt i*dist (g i x) ((t i).atom c)^2)
def readdr (e:ℕ ↪ ℕ) (c:V→Chamber):V→Chamber :=
  fun v=>(c v).rename e
namespace Comparison
variable {s:Site w B} {t:Bool→Site w B} {l:s.X} {H:s.L}
def surplus (f:Comparison s t l H) (e:ℕ ↪ ℕ) (c:V→Chamber):ℝ :=
  let x:=s.atom (readdr e c)
  (∑ i,f.wt i*pair ((t i).atom c) (f.g i x)) - size x^2
structure Main (f:Comparison s t l H) (e:ℕ ↪ ℕ) (d:V→Chamber):Prop where
  lower (c:V→Chamber) :
    -pair l (s.atom (readdr e c))≤f.surplus e c
  energy (c:V→Chamber) :
    size (s.price (fun v=>cadd (s.meter.eval (readdr e c v)) (s.meter.eval (d v))))^2 ≤
      (∑ i,f.wt i*size ((t i).atom c)^2)+size l^2
structure Auxiliary (f:Comparison s t l H) (e:ℕ ↪ ℕ) (x:s.X):Prop where
  lower (c:V→Chamber) :
    pair x (s.atom (readdr e c)) - pair l (s.atom (readdr e c))≤f.surplus e c
end Comparison
structure Space {M:Type*} (s:M→Site w B):Prop where
  compact :
    ∃ need:Set B,need.Countable ∧ ∀ m:ℕ→M,
      (∀ b∈need, ∃ C:ℝ, ∀ᶠ n in (Filter.hyperfilter ℕ:Filter ℕ),
        (s (m n)).budget b≤C) →
      ∃ m':M,Nonempty (Transfer (Filter.hyperfilter ℕ:Filter ℕ) (s ∘ m) (s m'))
  main (m:M) (e:ℕ ↪ ℕ) (d:V→Chamber)
      (hd:∀ v,(d v).On (Set.range e)ᶜ) (r:ℝ) :
    let l:=(s m).atom d
    ∃ m':Bool→M, ∃ f:Comparison (s m) (s ∘ m') l (cut l r),f.Main e d
  auxiliary (m:M) (e:ℕ ↪ ℕ) (x:(s m).X)
      (hx:(s m).Term (Set.range e)ᶜ x) (r:ℝ) :
    let l:=(s m).aux x
    ∃ m':Bool→M, ∃ f:Comparison (s m) (s ∘ m') l (cut l r),f.Auxiliary e x
end OAI.NumberTheory.RFS.Ops
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ops.Comparison
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
variable {s:Site w B} {t:Bool→Site w B} {l:s.X} {H:s.L}
variable (f:Comparison s t l H)
lemma avg_const (c:ℝ) : ∑ i,f.wt i*c=c:=by
  rw [← Finset.sum_mul,f.sum_one,one_mul]
lemma avg_mono {a b:Bool→ℝ} (h:∀ i,a i≤b i) :
    ∑ i,f.wt i*a i ≤ ∑ i,f.wt i*b i :=
  Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (h i) (f.pos i).le
lemma eq_of_avg {a b:Bool→ℝ} (h:∀ i,a i≤b i)
    (he : ∑ i,f.wt i*a i = ∑ i,f.wt i*b i) (i):a i=b i :=
  mul_left_cancel₀ (f.pos i).ne' ((Finset.sum_eq_sum_iff_of_le
    (fun i _=>mul_le_mul_of_nonneg_left (h i) (f.pos i).le)).mp he i (Finset.mem_univ _))
lemma match_len {x:s.X} {y:∀ i,(t i).X}
    (le:∀ i,f.g i x≤y i) (max:∀ i,len (y i)≤len x) (i) :
    len (y i)=len x∧f.g i x=y i:=by
  have eq:=f.eq_of_avg (fun j=>(len_mono (le j)).trans (max j))
    ((f.g_len x).trans (f.avg_const _).symm) i
  exact ⟨(max i).antisymm (eq.ge.trans (len_mono (le i))),
    eq_of_len_eq (le i) ((len_mono (le i)).antisymm ((max i).trans eq.ge))⟩
lemma match_neg {x:s.X} {y:∀ i,(t i).X}
    (le:∀ i,y i≤f.g i x) (max:∀ i,len x≤len (y i)) (i) :
    len (y i)=len x∧f.g i x=y i:=by
  have eq:=f.eq_of_avg (fun j=>(max j).trans (len_mono (le j)))
    ((f.avg_const _).trans (f.g_len x).symm) i
  exact ⟨((len_mono (le i)).trans eq.ge).antisymm (max i),
    (eq_of_len_eq (le i) ((len_mono (le i)).antisymm (eq.ge.trans (max i)))).symm⟩
variable (e:ℕ ↪ ℕ) (c:V→Chamber)
def avgEnergy (c:V→Chamber):ℝ :=
  ∑ i,f.wt i*size ((t i).atom c)^2
def rms:ℝ :=
  √(∑ i,f.wt i*dist (f.g i (s.atom (readdr e c))) ((t i).atom c)^2)
lemma rms_sq:f.rms e c^2 =
    ∑ i,f.wt i*dist (f.g i (s.atom (readdr e c))) ((t i).atom c)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _=>mul_nonneg (f.pos i).le (sq_nonneg _))
lemma polarization :
    f.rms e c^2+2*f.surplus e c =
      f.avgEnergy c - size (s.atom (readdr e c))^2:=by
  let x:=s.atom (readdr e c)
  have pol (i) :
      f.wt i*dist (f.g i x) ((t i).atom c)^2 =
        f.wt i*size (f.g i x)^2+f.wt i*size ((t i).atom c)^2 -
          2*(f.wt i*pair ((t i).atom c) (f.g i x)):=by
    rw [dist_comm,dist_sq_eq];ring
  simp only [rms_sq,surplus,avgEnergy, ← show x=s.atom (readdr e c) from rfl,pol,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,f.g_size, ← Finset.mul_sum]
  ring
variable {e c}
lemma avgEnergy_le
    (max:∀ i,size ((t i).atom c)^2 ≤ size (s.atom (readdr e c))^2) :
    f.avgEnergy c ≤ size (s.atom (readdr e c))^2 :=
  (f.avg_mono max).trans (f.avg_const _).le
lemma match_atom
    (max:∀ i,size ((t i).atom c)^2 ≤ size (s.atom (readdr e c))^2)
    (nn:0≤f.surplus e c) (i) :
    size ((t i).atom c)^2=size (s.atom (readdr e c))^2 ∧
      f.g i (s.atom (readdr e c))=(t i).atom c:=by
  have p:=f.polarization e c
  have b:=f.avgEnergy_le max
  have n:=sq_nonneg (f.rms e c)
  constructor
  · refine f.eq_of_avg max ?_ i
    rw [f.avg_const, ← avgEnergy]
    linarith
  · apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    refine (f.eq_of_avg (fun j=>sq_nonneg (dist (f.g j (s.atom (readdr e c))) ((t j).atom c))) ?_ i).symm
    rw [f.avg_const, ← f.rms_sq]
    linarith
lemma surplus_nonpos (h:f.avgEnergy c ≤ size (s.atom (readdr e c))^2) :
    f.surplus e c≤0:=by linarith [f.polarization e c,sq_nonneg (f.rms e c)]
lemma auxiliary_estimate {x:s.X} (ha:f.Auxiliary e x)
    (h:f.avgEnergy c ≤ size (s.atom (readdr e c))^2) :
    pair x (s.atom (readdr e c)) ≤ size l^2/2:=by
  have up:pair l (s.atom (readdr e c)) ≤ size l*f.rms e c:=f.upper _ c
  linarith [ha.lower c,f.polarization e c,sq_nonneg (size l - f.rms e c)]
end OAI.NumberTheory.RFS.Ops.Comparison
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
structure TensorModel (s:Site w B) where
  block:BlockSystem s.L
  phi:(V→s.X)→s.X
  law:PriceLaw w s.meter phi
  dilate (x:V→s.X) (r:ℝ):phi (fun v=>dil r (x v))=dil r (phi x)
  ch_on {A x}:s.meter.Ch A x→block.On A x
  price_on {A} {x:V→s.X}:(∀ v,s.meter.Ch A (x v))→block.On A (s.price x)
  phi_on {A} {x:V→s.X}:(∀ v,s.meter.Ch A (x v))→block.On A (phi x)
  price_add {A D:Set ℕ} (h:Disjoint A D) {x y:V→s.X}
      (hx:∀ v,s.meter.Ch A (x v)) (hy:∀ v,s.meter.Ch D (y v)) :
    s.price (fun v=>cadd (x v) (y v))=cadd (s.price x) (s.price y)
  phi_add {A D:Set ℕ} (h:Disjoint A D) {x y:V→s.X}
      (hx:∀ v,s.meter.Ch A (x v)) (hy:∀ v,s.meter.Ch D (y v)) :
    phi (fun v=>cadd (x v) (y v))=cadd (phi x) (phi y)
  tensor:s.meter.Tensor
def Ops.Site.leaf (s:Site w B) (x:V→s.X) (q:ℚ):s.X :=
  dil (scale q)⁻¹ (s.price (fun v=>dil (scale q) (x v)))
def TensorModel.Approx {s:Site w B} (T:TensorModel s) (bill:ℚ→(B→ℝ)→ℝ):Prop :=
  ∀ (x:V→s.X) (ε:ℝ),0<ε → ∃ t:Blend ℚ,
    dist (t.eval (s.leaf x)) (T.phi x)≤ε ∧
    9/10≤t.avg (fun q=>if bill q s.budget≤21 then 1 else 0)
universe u
class Tensorization:Prop where
  tensorize [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ} {M:Type u}
      {s:M→Site w B} (space:Space s) (bill:ℚ→(B→ℝ)→ℝ)
      (fee:∀ q,IsFee (bill q))
      (init:∃ m:M, ∀ q,bill q (s m).budget≤1) :
    ∃ m:M, ∃ T:TensorModel (s m),T.Approx bill
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tensor
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Filter Topology
def Before (x y:ℕ→ℝ):Prop :=
  ∀ n,(∀ k<n,x k=y k)→x n≤y n
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
structure Optimal (score:Site w B→ℕ→ℝ) (s:Site w B):Prop where
  main (e:ℕ ↪ ℕ) (d:V→Chamber) (hd:∀ v,(d v).On (Set.range e)ᶜ) (r:ℝ) :
    let l:=s.atom d
    ∃ t,(∀ i,Before (score (t i)) (score s)) ∧
      ∃ f:Comparison s t l (cut l r),f.Main e d
  auxiliary (e:ℕ ↪ ℕ) (x:s.X) (hx:s.Term (Set.range e)ᶜ x) (r:ℝ) :
    let l:=s.aux x
    ∃ t,(∀ i,Before (score (t i)) (score s)) ∧
      ∃ f:Comparison s t l (cut l r),f.Auxiliary e x
private lemma comparison_fee {s:Site w B} {t l H}
    (f:Comparison s t l H) {k} (hk:IsFee k) :
    ∑ i,f.wt i*k (t i).budget≤k s.budget:=by
  apply le_trans (hk.concave.le_map_sum (p:=fun i=>(t i).budget)
      (fun i _=>(f.pos i).le) f.sum_one (by simp))
  refine hk.mono fun b => ?_
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using f.budget b
private lemma transfer_fee {s} {t:Site w B} (f:Transfer ultra s t) {k} (hk:IsFee k)
    {a:ℕ→ℝ} {c} (lim:Tendsto a ultra (𝓝 c)) (h:∀ᶠ i in ultra,k (s i).budget≤a i) :
    k t.budget≤c:=by
  have e:Tendsto (fun i=>(s i).budget⊓t.budget) ultra (𝓝 t.budget):=by
    refine tendsto_pi_nhds.mpr fun b=>tendsto_order.mpr ⟨?_, ?_⟩
    · intro x hx
      filter_upwards [f.budget b ((t.budget b - x)/2) (by linarith)] with i hi
      exact lt_min (show x<(s i).budget b from by linarith) hx
    · exact fun x hx=>Eventually.of_forall fun i=>inf_lt_of_right_lt hx
  apply le_of_tendsto_of_tendsto ((hk.cont.tendsto _).comp e) lim
  exact h.mono (fun _ hi=>(hk.mono inf_le_left).trans hi)
variable {M:Type*} {s:M→Site w B} {g:ℕ→(B→ℝ)→ℝ}
namespace Exposure
variable {need:Set B} (E:Exposure (fun m=>(s m).budget) g need)
def face:Set M:={m | ∀ n,E.K n (s m).budget≤E.goal}
lemma comparison {m} (hm:m∈(Exposure.face E)) {v l H}
    (f:Comparison (s m) (s ∘ v) l H) (i):v i∈(Exposure.face E):=by
  intro k
  suffices f.wt i*(E.K k (s (v i)).budget - E.goal)≤E.goal - E.goal by
    by_contra! bad
    linarith [mul_pos (f.pos i) (sub_pos.mpr bad)]
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub E.limit).const_mul _)
    (tendsto_const_nhds.sub E.limit)
  filter_upwards [eventually_ge_atTop k] with n hn
  calc
    _≤f.wt i*(E.K n (s (v i)).budget - E.lower n) :=
      mul_le_mul_of_nonneg_left (sub_le_sub (E.mono (v i) hn) le_rfl) (f.pos i).le
    _ ≤ ∑ j,f.wt j*(E.K n (s (v j)).budget - E.lower n) :=
      Finset.single_le_sum
        (fun j _=>mul_nonneg (f.pos j).le (sub_nonneg.mpr (E.bound n (v j)))) (Finset.mem_univ i)
    _≤E.goal - E.lower n:=by
      simp only [mul_sub,Finset.sum_sub_distrib, ← Finset.sum_mul,f.sum_one,one_mul]
      exact sub_le_sub ((comparison_fee f (E.fee n)).trans (hm n)) le_rfl
end Exposure
lemma exists_optimal (space:Space s) (fee:∀ n,IsFee (g n))
    (init:∃ m, ∀ n,g n (s m).budget≤1)
    (score:Site w B→ℕ→ℝ)
    (cont:∀ {v t},Transfer ultra v t → ∀ n,
      Tendsto (fun i=>score (v i) n) ultra (𝓝 (score t n))) :
    ∃ m,Optimal score (s m)∧(∃ᶠ n in atTop,g n (s m).budget≤2):=by
  obtain ⟨need,count,compact⟩:=space.compact
  obtain ⟨E⟩:=exists_exposure (b:=fun m=>(s m).budget)
    (fun m=>(s m).budget_nonneg) fee init count
  obtain ⟨a, -, above,tend⟩:=exists_seq_strictAnti_tendsto E.goal
  have lim:=tend.mono_left ultra_le
  have diagonal (v:ℕ→M) (hv:∀ i,E.K i (s (v i)).budget≤a i) :
      ∃ m∈(Exposure.face E), ∀ n,Tendsto (fun i=>score (s (v i)) n) ultra (𝓝 (score (s m) n)):=by
    have h (k):∀ᶠ i in ultra,E.K k (s (v i)).budget≤a i :=
      ((eventually_ge_atTop k).filter_mono ultra_le).mono fun i hi=>(E.mono (v i) hi).trans (hv i)
    obtain ⟨m,⟨f⟩⟩:=compact v (by
      intro b hb
      obtain ⟨k,C,hC⟩:=E.control b hb
      use C
      filter_upwards [h k,lim.eventually (ge_mem_nhds (lt_add_one _))] with i h1 h2
      exact hC _ (h1.trans h2))
    exact ⟨m,fun k=>transfer_fee f (E.fee k) lim (h k),cont f⟩
  have ne:(Exposure.face E).Nonempty:=by
    choose v hv using fun i=>E.approx i (above i)
    obtain ⟨m,hm,_⟩:=diagonal v (fun i=>(hv i).le)
    exact ⟨m,hm⟩
  obtain ⟨m,hm,win⟩:=optimize ne (score ∘ s)
    (fun v hv=>diagonal v (fun i=>(hv i i).trans (above i).le))
  refine ⟨m, ?_,E.often m hm⟩
  constructor
  · intro e d hd r
    obtain ⟨v,f,hf⟩:=space.main m e d hd r
    exact ⟨_,(fun i n=>win n _ (Exposure.comparison E hm f i)),f,hf⟩
  · intro e x hx r
    obtain ⟨v,f,hf⟩:=space.auxiliary m e x hx r
    exact ⟨_,(fun i n=>win n _ (Exposure.comparison E hm f i)),f,hf⟩
end OAI.NumberTheory.RFS.Tensor
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ops
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set MeasureTheory
variable {X I:Type*} [Flags X] [Fintype I]
structure CashLaw (w:I→ℝ) (D:Set X) (p:(I→X)→X):Prop where
  pos:∀ i,0<w i
  sum_one : ∑ i,w i=1
  sup_mem:∀ ⦃x y⦄, x∈D→y∈D→x⊔y∈D
  shift_mem:∀ ⦃x⦄, x∈D → ∀ r,shift x r∈D
  mono:∀ ⦃x y⦄, (∀ i,x i∈D)→(∀ i,y i∈D)→x≤y→p x≤p y
  cash:∀ ⦃x⦄, (∀ i,x i∈D) → ∀ r:I→ℝ,
    p (fun i=>shift (x i) (r i))=shift (p x) (∑ i,w i*r i)
  trace:∀ ⦃x⦄, (∀ i,x i∈D)→len (p x) = ∑ i,w i*len (x i)
namespace CashLaw
variable {w:I→ℝ} {D:Set X} {p:(I→X)→X}
variable {x y:I→X} (q:CashLaw w D p)
include q
lemma gap_le (hx:∀ i,x i∈D) (hy:∀ i,y i∈D) :
    gap (p x) (p y) ≤ ∑ i,w i*gap (x i) (y i):=by
  have hz:∀ i,(x⊔y) i∈D:=fun i=>q.sup_mem (hx i) (hy i)
  rw [gap_eq_sup]
  refine (sub_le_sub (len_mono (sup_le (q.mono hx hz le_sup_left)
    (q.mono hy hz le_sup_right))) le_rfl).trans_eq ?_
  rw [q.trace hz,q.trace hy]
  simp only [gap_eq_sup,mul_sub,Finset.sum_sub_distrib,Pi.sup_apply]
lemma call_le (hx:∀ i,x i∈D) (hy:∀ i,y i∈D) (r:I→ℝ) :
    call (p x) (p y) (∑ i,w i*r i) ≤ ∑ i,w i*call (x i) (y i) (r i):=by
  rw [call, ← q.cash hx]
  exact q.gap_le hy fun i=>q.shift_mem (hx i) (r i)
lemma call_le_single (hx:∀ j,x j∈D) (hy:∀ j,y j∈D) (i:I)
    (he:∀ j,j≠i→x j=y j) (s:ℝ) :
    call (p x) (p y) s≤call (dil (w i) (x i)) (dil (w i) (y i)) s:=by
  classical
  let t:=s/w i
  have eq:s=w i*t:=(mul_div_cancel₀ s (q.pos i).ne').symm
  rw [eq,call_dil _ _ (q.pos i).le]
  have k:=q.call_le hx hy (fun j=>if j=i then t else 0)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i),ite_eq_left rfl] at k
  · exact k
  · intro j _ h
    simp [h,he j h,call]
  · intro j _ h
    simp [h]
lemma dist_le_single (hx:∀ j,x j∈D) (hy:∀ j,y j∈D) (i:I)
    (he:∀ j,j≠i→x j=y j) :
    dist (p x) (p y)≤w i*dist (x i) (y i):=by
  rw [← dist_dil (q.pos i).le]
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [← area_bt, ← area_bt,area,area]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ ?_) (by norm_num)
  · exact Integrable.add (integrableOn_call ..) (integrableOn_call ..)
  · exact Integrable.add (integrableOn_call ..) (integrableOn_call ..)
  · exact fun _=>add_le_add (q.call_le_single hx hy i he _)
      (q.call_le_single hy hx i (fun j h=>(he j h).symm) _)
lemma dist_le (hx:∀ i,x i∈D) (hy:∀ i,y i∈D) :
    dist (p x) (p y) ≤ ∑ i,w i*dist (x i) (y i):=by
  classical
  suffices ∀ S:Finset I,(∀ i,i∉S→x i=y i) →
      dist (p x) (p y) ≤ ∑ i∈S,w i*dist (x i) (y i) from
    this Finset.univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing x with
  | empty =>
    intro he
    have:x=y:=funext fun i=>he i (by simp)
    simp [this]
  | @insert i S hi ih =>
    intro he
    let z:=Function.update x i (y i)
    have zi:z i=y i:=Function.update_self ..
    have zj:∀ j,j≠i→z j=x j:=fun _ h=>Function.update_of_ne h _ _
    have hz:∀ j,z j∈D:=by
      intro j
      rcases eq_or_ne j i with rfl|h
      · rw [zi];exact hy j
      · rw [zj j h];exact hx j
    rw [Finset.sum_insert hi]
    refine (dist_triangle _ (p z) _).trans (add_le_add ?_ ?_)
    · simpa only [zi] using q.dist_le_single hx hz i (fun j h=>(zj j h).symm)
    · have eq:∀ j∉S,z j=y j:=by
        intro j hj
        rcases eq_or_ne j i with rfl|h
        · exact zi
        · rw [zj j h,he j (by simp [h,hj])]
      refine (ih hz eq).trans_eq (Finset.sum_congr rfl fun j hj => ?_)
      rw [zj j (ne_of_mem_of_not_mem hj hi)]
lemma lipschitzOn:LipschitzOnWith 1 p {x | ∀ i,x i∈D}:=by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [NNReal.coe_one, ← q.sum_one,Finset.sum_mul]
  exact (q.dist_le hx hy).trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (q.pos i).le)
end CashLaw
lemma closure_forall_mem {ι:Type*} {Y:ι→Type*} [∀ i,TopologicalSpace (Y i)]
    (d:∀ i,Set (Y i)) :
    closure {y:∀ i,Y i | ∀ i,y i∈d i} = {y | ∀ i,y i∈closure (d i)}:=by
  simpa [pi] using closure_pi_set univ d
end OAI.NumberTheory.RFS.Ops
section
open Set OAI.NumberTheory.RFS.Ops
lemma Dense.rank_forall_mem {Y:Type*} [TopologicalSpace Y]
    {d:Set Y} (hd:Dense d) (ι:Type*):Dense {y:ι→Y | ∀ i,y i∈d}:=by
  intro y
  rw [closure_forall_mem]
  exact fun _=>hd _
end
namespace OAI.NumberTheory.RFS.Ops
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set MeasureTheory
variable {X I:Type*} [Flags X] [Fintype I]
def cashExtend {D:Set X} (hd:Dense D) (p:(I→X)→X):(I→X)→X :=
  (hd.rank_forall_mem I).extend (fun x=>p x)
namespace CashLaw
variable {w:I→ℝ} {D:Set X} {p:(I→X)→X}
variable {x y:I→X} (q:CashLaw w D p)
include q
lemma cashExtend_eq (hd:Dense D) (hx:∀ i,x i∈D) :
    cashExtend hd p x=p x :=
  (hd.rank_forall_mem I).extend_eq q.lipschitzOn.to_restrict.continuous ⟨x,hx⟩
lemma continuous_cashExtend (hd:Dense D):Continuous (cashExtend hd p) :=
  ((hd.rank_forall_mem I).uniformContinuous_extend
    q.lipschitzOn.to_restrict.uniformContinuous).continuous
lemma extend (hd:Dense D):CashLaw w univ (cashExtend hd p):=by
  have hp:=q.continuous_cashExtend hd
  have h:=hd.rank_forall_mem I
  refine ⟨q.pos,q.sum_one,fun _ _ _ _=>trivial,fun _ _ _=>trivial, ?_, ?_, ?_⟩
  · suffices ∀ z:(I→X)×(I→X),cashExtend hd p z.1≤cashExtend hd p (z.1⊔z.2) by
      intro x y _ _ hxy
      simpa only [sup_eq_right.mpr hxy] using this (x,y)
    intro z
    induction z using (h.prod h).induction
    · rename_i z hz
      have k:=fun i=>q.sup_mem (hz.1 i) (hz.2 i)
      rw [q.cashExtend_eq hd hz.1,q.cashExtend_eq hd (x:=z.1⊔z.2) k]
      exact q.mono hz.1 k le_sup_left
    · have c:Continuous (fun z:(I→X)×(I→X)=>z.1⊔z.2) :=
        continuous_pi fun i=>((continuous_apply i).comp continuous_fst).sup
          ((continuous_apply i).comp continuous_snd)
      exact isClosed_le (hp.comp continuous_fst) (hp.comp c)
  · intro x hx r
    clear hx
    induction x using h.induction
    · rename_i z hz
      rw [q.cashExtend_eq hd hz,q.cashExtend_eq hd (fun i=>q.shift_mem (hz i) _),q.cash hz]
    · exact isClosed_eq
        (hp.comp (continuous_pi fun i=>(continuous_apply i).shift continuous_const))
        (hp.shift continuous_const)
  · intro x hx
    clear hx
    induction x using h.induction
    · rename_i z hz
      rw [q.cashExtend_eq hd hz,q.trace hz]
    · exact isClosed_eq hp.len (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_apply i).len)
end CashLaw
end OAI.NumberTheory.RFS.Ops
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Tensor
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Filter Topology
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
structure Pre (s:Site w B) where
  block:BlockSystem s.L
  ch_on {A x}:s.meter.Ch A x→block.On A x
  price_on {A} {x:V→s.X}:(∀ v,s.meter.Ch A (x v))→block.On A (s.price x)
  price_add {A D:Set ℕ} (h:Disjoint A D) {x y:V→s.X}
      (hx:∀ v,s.meter.Ch A (x v)) (hy:∀ v,s.meter.Ch D (y v)) :
    s.price (fun v=>cadd (x v) (y v))=cadd (s.price x) (s.price y)
  tensor:s.meter.Tensor
def Selection {M:Type*} (s:M→Site w B):Prop :=
  ∀ g:ℕ→(B→ℝ)→ℝ,(∀ n,IsFee (g n)) →
    (∃ m:M, ∀ n,g n (s m).budget≤1) →
    ∃ m:M,Nonempty (Pre (s m)) ∧ ∃ᶠ n in atTop,g n (s m).budget≤2
end Tensor
end OAI.NumberTheory.RFS
end
noncomputable section
section
open OAI.NumberTheory.RFS Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {L:Type*} [RankLat L]
lemma CompleteSublattice.embed (S:CompleteSublattice L) :
    Embed 1 ((↑):S→L) where
  nonneg:=zero_le_one
  top:=rfl
  mono _ _:=id
  len_eq _:=(one_mul _).symm
  inf _ _:=rfl
end
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {L M:Type*} [RankLat L] [RankLat M]
variable {X Y:Type*} [Flags X] [Flags Y]
lemma Embed.isometry_push {f:Obj X→Obj Y} (hf:Embed 1 f) :
    Isometry (push f:X→Y):=by
  refine Isometry.of_dist_eq fun x y=>(sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [hf.dist_push_sq,one_mul]
variable {S:CompleteSublattice (Obj X)} [FTh S]
def Lives.restrict {x:X} (hx:Lives S x):F S :=
  assemble _ (fun t=>(⟨cut x t,hx t⟩:S))
lemma Lives.cut_restrict {x:X} (hx:Lives S x) (t:ℝ) :
    cut hx.restrict t=(⟨cut x t,hx t⟩:S):=by
  unfold Lives.restrict
  rw [cut_assemble]
  exact ⟨(isFil_cut x).anti,fun t=>tendsto_subtype_rng.mpr ((isFil_cut x).left t),
    (isFil_cut x).tail⟩
abbrev pushSub (y:F S):X:=push ((↑):S→Obj X) y
lemma cut_pushSub (y:F S) (t:ℝ):cut (pushSub y) t=Subtype.val (cut y t:S) :=
  S.embed.toPush.cut_push (X:=F S) y t
lemma Lives.pushSub_restrict {x:X} (hx:Lives S x):pushSub hx.restrict=x :=
  cut_ext fun t=>by rw [cut_pushSub,hx.cut_restrict]
def RIso.restrict (e:RIso L M) (S:CompleteSublattice L) (T:CompleteSublattice M)
    (h:∀ U,U∈S↔e U∈T):RIso S T where
  toOrderIso:={
    toEquiv:=e.toOrderIso.toEquiv.subtypeEquiv h
    map_rel_iff':=e.toOrderIso.map_rel_iff
  }
  len_eq U:=e.len_eq U
lemma RIso.coe_restrict (e:RIso L M) (S:CompleteSublattice L) (T:CompleteSublattice M)
    (h) (U:S) : ↑(e.restrict S T h U)=e U :=
  rfl
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops
def TensorModel.digit [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
    {s:Site w B} (T:TensorModel s) {u:Param} (q:V→Fin u.d→u.Γ)
    (p:Packet u) (e:Fin u.d→ℤ):ℝ :=
  let Z:=T.phi fun v=>s.meter.read (p.tag (q v) e)
  pair Z (s.meter.read p.full) - pair Z (s.meter.read p.m)
class EdgeCollision:Prop where
  digit_eq [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
      {s:Site w B} (T:TensorModel s) {u:Param} (q:V→Fin u.d→u.Γ)
      (p p':Packet u) (e:Fin u.d→ℤ) :
    T.digit q p e=T.digit q p' e
  collision [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
      {s:Site w B} (T:TensorModel s) {u:Param} (q:V→Fin u.d→u.Γ) (p:Packet u) :
    ∃ e:Fin u.d→ℤ,IsEdge e ∧ |T.digit q p e| ≤ 1/u.P^4
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {X Y:Type*} [Flags X] [Flags Y]
variable {c:ℝ} {f:Obj X→Obj Y}
lemma Push.push_gateAct (hf:Push c f)
    {ρ:GateAction (Obj X)} {σ:GateAction (Obj Y)} {g k:Gate}
    (h:∀ U,f (ρ g U)=σ k (f U)) (x:X) :
    push f (gateAct ρ g x)=gateAct σ k (push f x:Y):=by
  refine cut_ext fun t => ?_
  rw [gateAct,gateAct,hf.cut_push,(ρ g).toPush.cut_push,(σ k).toPush.cut_push,
    hf.cut_push,h]
namespace Meter
variable (m:Meter X) (ρ:GateAction (Obj Y)) (hf:Embed c f)
variable (h:∀ g U,f (m.action g U)=ρ g (f U))
def map (hf:Embed c f) (h:∀ g U,f (m.action g U)=ρ g (f U)):Meter Y where
  action:=ρ
  dial a:=push f (m.dial a)
  dial_zero:=by rw [m.dial_zero,hf.toPush.push_zero]
  dial_dist_sq a b:=by rw [hf.dist_push_sq,m.dial_dist_sq,hf.toGrade.rate_eq,mul_assoc]
  dial_law a:=by
    rw [hf.toGrade.marginal_push,m.dial_law,hf.toGrade.rate_eq,
      ENNReal.ofReal_mul hf.nonneg,mul_smul]
  pos _ _ g hp:=by rw [← hf.toPush.push_gateAct (h g),m.pos _ _ _ hp]
  neg _ _ g hn:=by rw [← hf.toPush.push_gateAct (h g),m.neg _ _ _ hn]
lemma dial_map (a):(m.map ρ hf h).dial a=push f (m.dial a):=rfl
lemma eval_map (z):(m.map ρ hf h).eval z=push f (m.eval z) :=
  (hf.toPush.push_gateAct (h z.gate) (m.dial z.vec)).symm
lemma read_map {α:Type*} (r:TapeBits→α) :
    (m.map ρ hf h).read r=push f (m.read r) :=
  m.eval_map ..
lemma tensor_map (ht:m.Tensor):(m.map ρ hf h).Tensor:=by
  intro I J hd x x' y y' hx hx' hy hy'
  rw [eval_map,eval_map,eval_map,eval_map, ← hf.push_cadd, ← hf.push_cadd,
    hf.dist_push_sq,hf.dist_push_sq,hf.dist_push_sq,ht hd hx hx' hy hy',mul_add]
end Meter
namespace GateAction
variable {L:Type*} [RankLat L]
lemma mem_iff_of_stable {ρ:GateAction L} {S:CompleteSublattice L}
    (h:∀ g ⦃U⦄, U∈S→ρ g U∈S) (g U):U∈S↔ρ g U∈S:=by
  refine ⟨fun hu=>h g hu,fun hu => ?_⟩
  simpa only [map_inv,RIso.inv_apply_apply] using h g⁻¹ hu
def restrict (ρ:GateAction L) (S:CompleteSublattice L)
    (h:∀ g ⦃U⦄, U∈S→ρ g U∈S):GateAction S where
  toFun g:=(ρ g).restrict S S (mem_iff_of_stable h g)
  map_one':=RIso.ext fun U=>Subtype.ext (show ρ 1 U=_ from by rw [map_one];rfl)
  map_mul' g k:=RIso.ext fun U=>Subtype.ext (show ρ (g*k) U=_ from by rw [map_mul];rfl)
lemma coe_restrict (ρ:GateAction L) (S:CompleteSublattice L)
    (h) (g) (U:S) : ↑(ρ.restrict S h g U)=ρ g U :=
  rfl
end GateAction
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ops
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Set
lemma PriceLaw.cont {V X:Type*} [Fintype V] [Flags X] {w:V→ℝ} {meter:Meter X}
    {p:(V→X)→X} (hp:PriceLaw w meter p):Continuous p:=by
  refine continuous_iff_continuousAt.mpr (fun x=>tendsto_iff_dist_tendsto_zero.mpr ?_)
  refine squeeze_zero (fun y=>dist_nonneg) (fun y=>hp.lip y x) ?_
  have hc:Continuous (fun y:V→X => ∑ v,w v*dist (y v) (x v)):=by fun_prop
  simpa using hc.tendsto x
variable {A D:Set ℕ}
def addresses {V:Type*} [Fintype V] (c:V→Chamber):Finset ℕ :=
  Finset.univ.biUnion fun v=>(c v).bits
lemma addresses_subset {V:Type*} [Fintype V] (c:V→Chamber) :
    ↑(addresses c) ⊆ A ↔ ∀ v,(c v).On A:=by
  simp [addresses,Chamber.on_iff]
lemma on_addresses {V:Type*} [Fintype V] (c:V→Chamber) :
    ∀ v,(c v).On (addresses c) :=
  (addresses_subset c).mp (Subset.refl _)
lemma chamber_finite {V:Type*} [Fintype V] {c:V→Chamber} (hc:∀ v,(c v).On A) :
    ∃ A':Set ℕ,A'.Finite∧A' ⊆ A ∧ ∀ v,(c v).On A' :=
  ⟨_,Finset.finite_toSet _,(addresses_subset c).mpr hc,on_addresses c⟩
namespace Site
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
variable (s:Site w B)
lemma price_continuous:Continuous s.price:=s.law.cont
lemma len_atom (c:V→Chamber):len (s.atom c)=0:=by
  simp [atom,s.law.trace]
lemma act_atom {c d:V→Chamber} {g:Gate}
    (h:∀ v,s.meter.act g (s.meter.eval (c v))=s.meter.eval (d v)) :
    s.meter.act g (s.atom c)=s.atom d:=by
  rw [atom, ← s.law.act]
  exact congrArg s.price (funext h)
namespace Term
variable {s} {x:s.X}
lemma fixed (hx:s.Term A x) {g:Gate} (hg:g.On D) (h:Disjoint D A) :
    s.meter.act g x=x:=by
  unfold Meter.act
  induction hx with
  | zero=>exact gateAct_zero _ _
  | atom _ hc=>exact s.act_atom (fun v=>s.meter.act_eval_disjoint hg (hc v) h)
  | shift _ _ ih=>rw [gateAct_shift,ih]
  | dil _ _ ih=>rw [gateAct_dil,ih]
  | sup _ _ ih ik=>rw [gateAct_sup,ih,ik]
  | inf _ _ ih ik=>rw [gateAct_inf,ih,ik]
lemma mono (hx:s.Term A x) (h:A ⊆ D):s.Term D x:=by
  induction hx with
  | zero=>exact zero
  | atom c hc=>exact atom c (fun v=>(hc v).mono h)
  | shift _ _ ih=>exact ih.shift _
  | dil _ _ ih=>exact ih.dil _
  | sup _ _ ih ik=>exact ih.sup ik
  | inf _ _ ih ik=>exact ih.inf ik
lemma finite (hx:s.Term A x):∃ C:Set ℕ,C.Finite∧C ⊆ A∧s.Term C x:=by
  induction hx with
  | zero=>exact ⟨_,finite_empty,empty_subset _,zero⟩
  | atom c hc =>
    obtain ⟨C,cf,ca,on⟩:=chamber_finite hc
    exact ⟨C,cf,ca,atom c on⟩
  | shift _ _ ih =>
    obtain ⟨C,cf,ca,h⟩:=ih
    exact ⟨C,cf,ca,h.shift _⟩
  | dil _ _ ih =>
    obtain ⟨C,cf,ca,h⟩:=ih
    exact ⟨C,cf,ca,h.dil _⟩
  | sup _ _ ih ik =>
    obtain ⟨C,cf,ca,h⟩:=ih
    obtain ⟨D,df,da,k⟩:=ik
    exact ⟨_,cf.union df,union_subset ca da,
      (h.mono subset_union_left).sup (k.mono subset_union_right)⟩
  | inf _ _ ih ik =>
    obtain ⟨C,cf,ca,h⟩:=ih
    obtain ⟨D,df,da,k⟩:=ik
    exact ⟨_,cf.union df,union_subset ca da,
      (h.mono subset_union_left).inf (k.mono subset_union_right)⟩
end Term
end Site
end OAI.NumberTheory.RFS.Ops
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ} {s:Site w B}
namespace Ops.Site
def Marker (s:Site w B) (A:Finset ℕ) (x:s.X):Prop :=
  ∃ y:V→s.X,(∀ v,s.meter.Ch A (y v))∧s.price y=x
variable {A I:Finset ℕ} {x:s.X}
namespace Marker
lemma ch (h:s.meter.Ch A x):s.Marker A x:=by
  obtain ⟨z,hz,rfl⟩:=h
  exact ⟨_,fun _=>⟨z,hz,rfl⟩,s.law.diag z⟩
lemma len_zero (h:s.Marker A x):len x=0:=by
  obtain ⟨y,hy,rfl⟩:=h
  rw [s.law.trace]
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨_,_,h⟩:=hy v
  rw [← h,Meter.len_eval,mul_zero]
lemma fixed (h:s.Marker A x) {J:Set ℕ} {g:Gate} (hg:g.On J)
    (d:Disjoint J (A:Set ℕ)) :
    s.meter.act g x=x:=by
  obtain ⟨y,hy,rfl⟩:=h
  rw [← s.law.act]
  exact congrArg _ (funext fun v=>(hy v).fixed hg d)
lemma on (h:s.Marker A x) (T:TensorModel s) :
    T.block.On A x:=by
  obtain ⟨y,hy,rfl⟩:=h
  exact T.price_on hy
lemma copy (h:s.Marker A x) (e:ℕ ↪ ℕ) :
    ∃ g:Gate,g.On ((A:Set ℕ) ∪ e '' (A:Set ℕ)) ∧
      s.Marker (A.map e) (s.meter.act g x):=by
  obtain ⟨y,hy,rfl⟩:=h
  obtain ⟨g,hg,h⟩:=s.meter.realize_rename_id e A
  refine ⟨g,hg,_,fun v => ?_,s.law.act y g⟩
  obtain ⟨z,hz,he⟩:=hy v
  rw [← he,h z hz,Finset.coe_map]
  exact s.meter.ch_eval (hz.rename _)
lemma fresh (h:s.Marker A x) (d:Disjoint I A) (J:Finset ℕ) :
    ∃ (g:Gate),g.On (I:Set ℕ)ᶜ ∧
      ∃ K:Finset ℕ,Disjoint J K∧s.Marker K (s.meter.act g x):=by
  let k:=(I ∪ J).sup id
  let e:ℕ ↪ ℕ:=⟨fun i=>i+k+1,fun _ _ h=>by dsimp at h;omega⟩
  obtain ⟨g,hg,hg'⟩:=h.copy e
  have hmini:∀ i,e i∉I ∪ J:=by
    intro i hi
    have hle:i+k+1≤k:=Finset.le_sup (f:=id) hi
    omega
  refine ⟨g,hg.mono ?_,A.map e, ?_,hg'⟩
  · rintro _ (hi | ⟨i,_,rfl⟩)
    · exact Finset.disjoint_left.mp d.symm hi
    · exact fun h=>hmini i (Finset.mem_union_left _ h)
  · apply Finset.disjoint_left.mpr
    intro _ hi hk
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hk
    exact hmini i (Finset.mem_union_right _ hi)
lemma replica (h:s.Marker A x) (T:TensorModel s) (d:Disjoint I A)
    (f:s.X→ℝ) (h0:f 0=0)
    (hs:∀ y z,f y+f z≤f (cadd y z))
    (hi:∀ g:Gate,g.On (I:Set ℕ)ᶜ→f (s.meter.act g x)=f x)
    (C:ℝ) (hb:∀ y,f y≤C*size y) :
    f x≤0:=by
  have aux (n:ℕ):∃ y:s.X,
      n*f x≤f y∧size y^2=n*size x^2 ∧ ∃ J:Finset ℕ,T.block.On J y:=by
    induction n with
    | zero=>exact ⟨0,by simp [h0],by simp, ∅, T.block.on_zero _⟩
    | succ n ih =>
      obtain ⟨y,hyf,hys,J,hy⟩:=ih
      obtain ⟨g,hg,K,hk,hx⟩:=h.fresh d J
      have hu:=hx.on T
      refine ⟨cadd y (s.meter.act g x), ?_, ?_,J ∪ K, ?_⟩
      · push_cast;rw [add_mul,one_mul]
        exact (add_le_add hyf (hi g hg).ge).trans (hs _ _)
      · rw [size_sq_cadd,T.block.pair_eq (Finset.disjoint_coe.mpr hk) hy hu,
          hx.len_zero,hys,size_gateAct]
        push_cast;ring
      · rw [Finset.coe_union]
        exact (hy.mono Set.subset_union_left).cadd (hu.mono Set.subset_union_right)
  by_contra! hp
  obtain ⟨n,hn⟩:=exists_nat_gt (max 0 (C*size x/f x))
  obtain ⟨hn,hc⟩:=max_lt_iff.mp hn
  obtain ⟨y,hy,hys,_⟩:=aux (n^2)
  push_cast at hys hy
  rw [← mul_pow] at hys
  have he:=(sq_eq_sq₀ (size_nonneg _) (mul_nonneg hn.le (size_nonneg _))).mp hys
  refine (div_lt_iff₀ hp).mp hc |>.not_ge ?_
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc, ← sq,mul_left_comm _ C, ← he]
  exact hy.trans (hb y)
end Marker
end Ops.Site
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Function
variable {C:Stage} [C.Full] {V:C.Obj} (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom V V)) [FlagTheory.{1}]
@[simp] lemma gap_warp (x y:F V.Cut) :
    gap (warp f x) (warp f y)=gap x y :=
  ((warpIso f).embed.gap_push x y).trans (one_mul _)
@[simp] lemma gap_unwarp (x y:F V.Cut) :
    gap (unwarp f x) (unwarp f y)=gap x y:=by
  rw [← gap_warp f,warp_unwarp,warp_unwarp]
@[simp] lemma d1_warp (x y:F V.Cut) :
    d1 (warp f x) (warp f y)=d1 x y:=by simp [d1]
@[simp] lemma d1_unwarp (x y:F V.Cut) :
    d1 (unwarp f x) (unwarp f y)=d1 x y:=by simp [d1]
@[simp] lemma len_warp (x:F V.Cut):len (warp f x)=len x :=
  ((warpIso f).embed.len_push x).trans (one_mul _)
@[simp] lemma len_unwarp (x:F V.Cut):len (unwarp f x)=len x:=by
  rw [← len_warp f,warp_unwarp]
variable {x:F V.Cut} {D:Set V.Cut} {a b:ℝ}
end OAI.NumberTheory.RFS
section
open OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Function
variable {C:Stage} [C.Full] {V:C.Obj} (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom V V)) [FlagTheory.{1}]
variable {x:F V.Cut} {D:Set V.Cut} {a b:ℝ}
lemma Conjectures.Bsd.SeedC03.HeckeWeil.AR.InCap.warp (h:InCap a b x):InCap a b (warp f x) :=
  ⟨by simpa only [warp_anchor] using warp_mono f h.1,
   by simpa only [warp_anchor] using warp_mono f h.2⟩
lemma Conjectures.Bsd.SeedC03.HeckeWeil.AR.InCap.unwarp (h:InCap a b x):InCap a b (unwarp f x) :=
  ⟨by simpa only [unwarp_anchor] using unwarp_mono f h.1,
   by simpa only [unwarp_anchor] using unwarp_mono f h.2⟩
end
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Function
variable {C:Stage} [C.Full] {V:C.Obj} (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom V V)) [FlagTheory.{1}]
variable {x:F V.Cut} {D:Set V.Cut} {a b:ℝ}
lemma Simple.warp (h:Simple x):Simple (warp f x) :=
  h.push (warpIso f).toPush
lemma Simple.unwarp (h:Simple x):Simple (unwarp f x) :=
  h.push (warpIso f).symm.toPush
variable {f}
lemma warp_eq_self (hf:¬Bijective f) (x:F V.Cut):warp f x=x :=
  cut_ext fun _=>by rw [cut_warpIso,warpIso,dite_eq_right hf,RIso.one_apply]
lemma unwarp_eq_self (hf:¬Bijective f) (x:F V.Cut):unwarp f x=x :=
  (warp_eq_self hf _).symm.trans (warp_unwarp f x)
lemma SimpleOn.warp (h:SimpleOn D x) (k:Set.MapsTo f.map D D) :
    SimpleOn D (warp f x):=by
  by_cases hf:Bijective f
  · refine ⟨h.simple.warp _,fun t => ?_⟩
    rw [cut_warp hf]
    exact k (h.mem t)
  · rwa [warp_eq_self hf]
lemma SimpleOn.unwarp (h:SimpleOn D x) (k:Set.MapsTo f.comap D D) :
    SimpleOn D (unwarp f x):=by
  by_cases hf:Bijective f
  · refine ⟨h.simple.unwarp _,fun t => ?_⟩
    rw [cut_unwarp hf]
    exact k (h.mem t)
  · rwa [unwarp_eq_self hf]
variable {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom V V)}
lemma warp_commute (h:Commute f g) (x:F V.Cut) :
    warp f (warp g x)=warp g (warp f x):=by
  by_cases hf:Bijective f
  · by_cases hg:Bijective g
    · rw [← warp_mul hf hg,h.eq,warp_mul hg hf]
    · rw [warp_eq_self hg,warp_eq_self hg]
  · rw [warp_eq_self hf,warp_eq_self hf]
lemma unwarp_warp_commute (h:Commute f g) (x:F V.Cut) :
    unwarp f (warp g x)=warp g (unwarp f x):=by
  apply (isometry_warp f).injective
  rw [warp_unwarp,warp_commute h,warp_unwarp]
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops
open Set hiding pair_comm
namespace TensorModel
variable {ι:Type} (I:ι→Set ℕ)
private def mask (J:Finset ι):Set ℕ := ⋃ i∈J,I i
variable (hd:Pairwise (fun i j=>Disjoint (I i) (I j)))
include hd in
private lemma disj {J:Finset ι} {i} (hi:i∉J):Disjoint (I i) (mask I J):=by
  simp only [mask,disjoint_iUnion_right]
  exact fun _ hj=>hd (ne_of_mem_of_not_mem hj hi).symm
section
variable {A:ι→Type} (r:∀ i,TapeBits→A i)
private def joint (J:Finset ι) (x:TapeBits) (i:J):=r i x
private structure LocalFamily:Prop where
  bal:∀ i,Balanced (r i)
  dep:∀ i,DependsOn (r i) (I i)
namespace LocalFamily
variable {I r}
private lemma js (h:LocalFamily I r) (J) :
    DependsOn (joint r J) (mask I J) :=
  fun _ _ a=>funext fun i=>h.dep i (fun _ hk =>
    a _ (mem_iUnion₂.mpr ⟨i,i.prop,hk⟩))
include hd
private lemma jb (h:LocalFamily I r) (J):Balanced (joint r J) :=
  Balanced.pi (fun i=>h.bal i.val) (fun i=>h.dep i.val)
    (fun _ _ ne=>hd (fun e=>ne (Subtype.ext e)))
variable [FlagTheory.{1}] {L:Type 1} [RankLat L] (m:Meter (F L))
private lemma add [DecidableEq ι] (h:LocalFamily I r)
    {i} {J:Finset ι} (hi:i∉J) :
    m.read (joint r (insert i J))=cadd (m.read (r i)) (m.read (joint r J)):=by
  have both:=(h.bal i).prod (h.jb hd J) (h.dep i) (h.js _) (disj I hd hi)
  rw [← m.read_prod both]
  apply m.read_congr (h.jb hd _) both
  intro x y
  simp only [funext_iff,Subtype.forall,joint,Finset.mem_insert,Prod.mk.injEq]
  constructor
  · intro e
    exact ⟨e _ (.inl rfl),fun _ hj=>e _ (.inr hj)⟩
  · rintro ⟨a,b⟩ j (rfl|hj)
    · exact a
    · exact b _ hj
private lemma all [Fintype ι] (h:LocalFamily I r) :
    m.read (fun x i=>r i x)=m.read (joint r Finset.univ):=by
  apply m.read_congr (Balanced.pi h.bal h.dep hd) (h.jb hd _)
  intro x y
  simp [funext_iff,joint,Subtype.forall]
end LocalFamily
end
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ} {s:Site w B}
  (T:TensorModel s)
include hd
lemma pair_phi_joint [Fintype ι] {A C:ι→Type}
    (r:V → ∀ i,TapeBits→A i) (q:∀ i,TapeBits→C i)
    (rb:∀ v i,Balanced (r v i)) (rd:∀ v i,DependsOn (r v i) (I i))
    (qb:∀ i,Balanced (q i)) (qd:∀ i,DependsOn (q i) (I i)) :
    pair (T.phi (fun v=>s.meter.read (fun x i=>r v i x)))
        (s.meter.read (fun x i=>q i x)) =
      ∑ i,pair (T.phi (fun v=>s.meter.read (r v i))) (s.meter.read (q i)):=by
  classical
  have hr (v):LocalFamily I (r v):=⟨rb v,rd v⟩
  have hq:LocalFamily I q:=⟨qb,qd⟩
  simp_rw [fun v=>(hr v).all hd s.meter,hq.all hd s.meter]
  generalize (Finset.univ:Finset ι)=J
  induction J using Finset.induction_on with
  | empty=>rw [s.meter.read_subsingleton (joint q ∅),pair_zero_right,Finset.sum_empty]
  | @insert i J hi ih =>
    simp_rw [fun v=>(hr v).add hd s.meter hi,hq.add hd s.meter hi]
    have h:=disj I hd hi
    have f v:=s.meter.ch_read (rb v i) (rd v i)
    have g v:=s.meter.ch_read ((hr v).jb hd J) ((hr v).js _)
    have a:=T.ch_on (s.meter.ch_read (qb i) (qd i))
    have b:=T.ch_on (s.meter.ch_read (hq.jb hd J) (hq.js _))
    rw [T.phi_add h f g,T.block.pair_rect h (T.phi_on f) (T.phi_on g) a b,ih,Finset.sum_insert hi]
    simp
end TensorModel
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tensor
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Filter Topology
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
open Set hiding pair_comm
variable {A D:Set ℕ}
def Both (s:Site w B) (x y:V→s.X):Prop :=
  pair (s.price y) (s.price x)=0 ∧
    s.price (fun v=>cadd (x v) (y v))=cadd (s.price x) (s.price y)
def Good (s:Site w B) (c:V→Chamber):Prop :=
  ∀ (e:ℕ ↪ ℕ) (d:V→Chamber),(∀ v,(d v).On (range e)ᶜ) →
    Both s (s.meter.eval ∘ readdr e c) (s.meter.eval ∘ d)
omit [FlagTheory.{1}] in
lemma embedding_into (ha:A.Infinite):∃ f:ℕ ↪ ℕ,range f ⊆ A:=by
  exact ⟨(ha.natEmbedding _).trans (.subtype _),range_subset_iff.mpr fun n=>(ha.natEmbedding _ n).2⟩
variable {s:Site w B} {c:V→Chamber} (good:Good s c)
variable (e:ℕ ↪ ℕ) (y:s.X) (hy:∀ g:Gate,g.On (range e)→s.meter.act g y=y)
include good hy
private lemma copies (n:ℕ) :
    let x:=s.atom (readdr e c)
    ∃ d,size (s.atom d)^2=n*size x^2∧n*pair x y≤pair (s.atom d) y:=by
  intro x
  induction n with
  | zero =>
    refine ⟨fun _=>⟨1,0⟩, ?_⟩
    simp [Site.atom,Function.comp_def, ← Pi.zero_def,s.law.zero]
  | succ n ih =>
    obtain ⟨d,energy,gain⟩:=ih
    obtain ⟨f,hf⟩:=embedding_into
      ((infinite_range_of_injective e.injective).sdiff (addresses d).finite_toSet)
    let b:=readdr f c
    have hd:∀ v,(d v).On (range f)ᶜ :=
      (addresses_subset d).mp (fun _ i j=>(hf j).2 i)
    obtain ⟨zero,eq⟩:=good f d hd
    change pair (s.atom d) (s.atom b)=0 at zero
    let k:=fun v=>(b v).combine (d v)
    have sum:s.atom k=cadd (s.atom d) (s.atom b) :=
      (congrArg s.price (funext fun v=>s.meter.eval_combine
        ((c v).rename_range f) (hd v) disjoint_compl_right)).trans (eq.trans (cadd_comm ..))
    obtain ⟨g,support,move⟩:=s.meter.realize_rename e f (addresses c)
    have X:s.meter.act g x=s.atom b :=
      s.act_atom (fun v=>move _ (on_addresses c v))
    have Y:=hy g (support.mono (union_subset (image_subset_range _ _)
      ((image_subset_range _ _).trans (fun _ i=>(hf i).1))))
    refine ⟨k, ?_, ?_⟩
    · rw [sum,size_sq_cadd,zero,energy, ← X,size_gateAct,Nat.cast_succ];ring
    · have same:pair x y=pair (s.atom b) y :=
        (pair_gateAct s.meter.action g x y).symm.trans (congrArg₂ pair X Y)
      rw [sum,Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add gain same.le).trans (pair_cadd ..)
lemma Good.center:pair y (s.atom (readdr e c))≤0:=by
  rw [pair_comm]
  set x:=s.atom (readdr e c)
  by_contra! h
  have p:0<pair x y^2:=by positivity
  obtain ⟨n,hn⟩:=exists_nat_gt (size x^2*size y^2/pair x y^2)
  have pos:0<(n:ℝ):=lt_of_le_of_lt (by positivity) hn
  obtain ⟨d,energy,gain⟩:=copies good e y hy n
  change _=_*size x^2 at energy
  change _*pair x y≤_ at gain
  have sq:=pow_le_pow_left₀ (by positivity) (gain.trans (pair_le _ _)) 2
  rw [mul_pow,mul_pow,energy] at sq
  linarith only [sq,mul_lt_mul_of_pos_left ((div_lt_iff₀ p).mp hn) pos]
end OAI.NumberTheory.RFS.Tensor
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Tensor
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Filter Topology
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
namespace Pre
variable {s:Site w B} (P:Pre s)
structure Compatible (p:(V→s.X)→s.X):Prop extends PriceLaw w s.meter p where
  on_block {A} {x:V→s.X}:(∀ v,s.meter.Ch A (x v))→P.block.On A (p x)
  add {A D:Set ℕ} (h:Disjoint A D) {x y:V→s.X}
      (hx:∀ v,s.meter.Ch A (x v)) (hy:∀ v,s.meter.Ch D (y v)) :
    p (fun v=>cadd (x v) (y v))=cadd (p x) (p y)
lemma compatible_leaf (q:ℚ):P.Compatible (fun x=>s.leaf x q):=by
  have h:=scale_pos q
  have i:=inv_pos.mpr h
  unfold Site.leaf
  refine { zero := ?_,lip := ?_,mono := ?_,cash := ?_,trace := ?_,
           act := ?_,diag := ?_,on_block := ?_,add := ?_ }
  · simp [← Pi.zero_def,s.law.zero]
  · intro x y
    rw [dist_dil i.le]
    refine (mul_le_mul_of_nonneg_left (s.law.lip _ _) i.le).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _=>by rw [dist_dil h.le];apply le_of_eq;field_simp
  · exact fun _ _ xy=>dil_mono _ (s.law.mono (fun v=>dil_mono _ (xy v)))
  · intro x r
    simp only [dil_shift h.le]
    rw [s.law.cash,dil_shift i.le,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _=>by field_simp
  · intro x
    rw [len_dil i.le,s.law.trace,Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _=>by rw [len_dil h.le];field_simp
  · intro x g
    simp only [Meter.act, ← gateAct_dil]
    rw [s.law.act,gateAct_dil]
  · intro z
    obtain ⟨y,_,ey⟩:=(s.meter.ch_eval z.on_univ).dil (scale q)
    dsimp only
    rw [← ey,s.law.diag,ey,inv_dil_dil h]
  · intro A x hx
    exact (P.price_on (fun v=>(hx v).dil _)).dil _
  · intro A D dis x y hx hy
    simp only [dil_cadd]
    rw [P.price_add dis (fun v=>(hx v).dil _) (fun v=>(hy v).dil _),dil_cadd]
variable {P} {p:(V→s.X)→s.X}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma Compatible.chord (hp:P.Compatible p)
    {q} (hq:P.Compatible q) (t:unitInterval) :
    P.Compatible (fun x=>Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord (p x) (q x) t) where
  zero:=by rw [hp.zero,hq.zero,chord_same]
  lip x y:=by
    refine (dist_chord_le ..).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (hp.lip x y) (sub_nonneg.mpr t.2.2),
      mul_le_mul_of_nonneg_left (hq.lip x y) t.2.1]
  mono _ _ h:=chord_mono (hp.mono h) (hq.mono h) _
  cash x r:=by rw [hp.cash,hq.cash,shift_chord]
  trace x:=by rw [len_chord,hp.trace,hq.trace];ring
  act x g:=by rw [hp.act,hq.act];exact (gateAct_chord ..).symm
  diag z:=by rw [hp.diag,hq.diag,chord_same]
  on_block h:=(hp.on_block h).chord (hq.on_block h) t
  add h _ _ hx hy:=by
    rw [hp.add h hx hy,hq.add h hx hy]
    exact P.block.chord_add h (hp.on_block hx) (hp.on_block hy) (hq.on_block hx) (hq.on_block hy) t
lemma compatible_blend (P:Pre s) (t:Blend ℚ) :
    P.Compatible (fun x=>t.eval (s.leaf x)):=by
  induction t with
  | leaf q=>exact P.compatible_leaf q
  | fork _ _ t hl hr=>exact hl.chord hr t
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma compatible_limit {ι:Type*} {f:Filter ι} [f.NeBot]
    {q:ι→(V→s.X)→s.X} (hq:∀ i,P.Compatible (q i))
    (lim:∀ x,Tendsto (q · x) f (𝓝 (p x))) :
    P.Compatible p where
  zero:=tendsto_nhds_unique_of_eventuallyEq (lim 0) tendsto_const_nhds
    (.of_forall fun i=>(hq i).zero)
  lip x y:=le_of_tendsto' ((lim x).dist (lim y)) (fun i=>(hq i).lip x y)
  mono _ _ h:=le_of_tendsto_of_tendsto' (lim _) (lim _) (fun i=>(hq i).mono h)
  cash x r:=tendsto_nhds_unique_of_eventuallyEq (lim _) ((lim x).shift tendsto_const_nhds)
    (.of_forall fun i=>(hq i).cash x r)
  trace x:=tendsto_nhds_unique_of_eventuallyEq (lim x).len tendsto_const_nhds
    (.of_forall fun i=>(hq i).trace x)
  act x g:=tendsto_nhds_unique_of_eventuallyEq (lim _)
    (((isometry_gateAct _ g).continuous.tendsto _).comp (lim x)) (.of_forall fun i=>(hq i).act x g)
  diag z:=tendsto_nhds_unique_of_eventuallyEq (lim _) tendsto_const_nhds
    (.of_forall fun i=>(hq i).diag z)
  on_block h:=(P.block.on_closed _).mem_of_tendsto (lim _) (.of_forall fun i=>(hq i).on_block h)
  add h x y hx hy:=tendsto_nhds_unique_of_eventuallyEq (lim _) ((lim x).cadd (lim y))
    (.of_forall fun i=>(hq i).add h hx hy)
end Pre
end Tensor
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tensor
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Filter Topology
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
abbrev Query (V:Type):=V→Chamber.Sample
def question (q:Query V):V→Chamber:=Chamber.ofSample ∘ q
inductive Test (V:Type) where
  | atom (q:Query V)
  | zero
  | lift (x:Test V) (a:ℚ)
  | stretch (x:Test V) (a:ℚ)
  | join (x y:Test V)
  | meet (x y:Test V)
namespace Test
section
omit [FlagTheory.{1}]
def queryCode (V:Type) [Fintype V]:Query V ↪ ℕ :=
  ⟨_,(Countable.exists_injective_nat _).choose_spec⟩
def code:Test V→ℕ
  | atom q=>Nat.pair 0 (queryCode V q)+1
  | zero=>Nat.pair 1 0+1
  | lift x a=>Nat.pair 2 (Nat.pair x.code (Encodable.encode a))+1
  | stretch x a=>Nat.pair 3 (Nat.pair x.code (Encodable.encode a))+1
  | join x y=>Nat.pair 4 (Nat.pair x.code y.code)+1
  | meet x y=>Nat.pair 5 (Nat.pair x.code y.code)+1
lemma code_injective:Function.Injective (code (V:=V)):=by
  intro x y
  induction x generalizing y <;> cases y <;>
    simp [code,Nat.pair_eq_pair,Encodable.encode_injective.eq_iff] <;> grind
variable (x y:Test V) (a:ℚ)
lemma lt_code_lift:x.code<(lift x a).code:=by
  rw [code];exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))
lemma lt_code_stretch:x.code<(stretch x a).code:=by
  rw [code];exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))
lemma lt_code_join₁:x.code<(join x y).code:=by
  rw [code];exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))
lemma lt_code_join₂:y.code<(join x y).code:=by
  rw [code];exact Nat.lt_succ_of_le ((Nat.right_le_pair ..).trans (Nat.right_le_pair ..))
lemma lt_code_meet₁:x.code<(meet x y).code:=by
  rw [code];exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))
lemma lt_code_meet₂:y.code<(meet x y).code:=by
  rw [code];exact Nat.lt_succ_of_le ((Nat.right_le_pair ..).trans (Nat.right_le_pair ..))
end
def eval (s:Site w B) (e:ℕ ↪ ℕ):Test V→s.X
  | atom q=>s.atom (readdr e (question q))
  | zero=>0
  | lift x a=>shift (x.eval s e) a
  | stretch x a=>dil a (x.eval s e)
  | join x y=>x.eval s e⊔y.eval s e
  | meet x y=>x.eval s e⊓y.eval s e
lemma eval_atom (s:Site w B) (q) :
    (atom q).eval s (.refl _)=s.atom (question q):=by
  rw [eval]
  exact congrArg s.atom (funext fun v=>Chamber.rename_refl _)
def result (s:Site w B) (e:ℕ ↪ ℕ) (x:Test V):ℝ :=
  let v:=x.eval s e
  match x with
  | atom _=>size v^2
  | join .. => - len v
  | _=>len v
lemma eval_transfer {u s} {t:Site w B} (f:Transfer u s t)
    (e:ℕ ↪ ℕ) (x:Test V) :
    f.Rel (fun i=>x.eval (s i) e) (x.eval t e):=by
  induction x with
  | atom=>simp only [eval];exact f.atom _
  | zero=>simp only [eval];exact f.zero
  | lift _ _ ih=>simp only [eval];exact f.shift ih _
  | stretch _ _ ih=>simp only [eval];exact f.dil ih _
  | join _ _ ih ik=>simp only [eval];exact f.sup ih ik
  | meet _ _ ih ik=>simp only [eval];exact f.inf ih ik
lemma result_transfer {u s} {t:Site w B} (f:Transfer u s t)
    (e:ℕ ↪ ℕ) (x:Test V) :
    Tendsto (fun i=>x.result (s i) e) u (𝓝 (x.result t e)):=by
  have h:=x.eval_transfer f e
  cases x with
  | atom=>exact (f.size_limit h).pow _
  | join=>exact (f.trace h).neg
  | _=>exact f.trace h
variable (s:Site w B) (e:ℕ ↪ ℕ)
private lemma locality (x:Test V) :
    ∃ A:Finset ℕ, ∀ g:Gate,(∀ z:Chamber,z.On A →
      s.meter.act g (s.meter.eval z)=s.meter.eval (z.rename e)) →
    gateAct s.meter.action g (x.eval s (.refl _))=x.eval s e:=by
  induction x with
  | atom q =>
    refine ⟨addresses (question q),fun g h => ?_⟩
    rw [eval_atom,eval]
    exact s.act_atom fun v=>h _ (on_addresses _ v)
  | zero=>exact ⟨∅, by simp [eval]⟩
  | lift _ _ ih =>
    obtain ⟨A,hA⟩:=ih
    exact ⟨A,fun g h=>by rw [eval,eval,gateAct_shift,hA g h]⟩
  | stretch _ _ ih =>
    obtain ⟨A,hA⟩:=ih
    exact ⟨A,fun g h=>by rw [eval,eval,gateAct_dil,hA g h]⟩
  | join _ _ ih ik | meet _ _ ih ik =>
    obtain ⟨A,hA⟩:=ih
    obtain ⟨D,hD⟩:=ik
    refine ⟨A ∪ D,fun g h => ?_⟩
    rw [Finset.coe_union] at h
    rw [eval,eval, ← hA g (fun z hz=>h z (hz.mono Set.subset_union_left)),
      ← hD g (fun z hz=>h z (hz.mono Set.subset_union_right))]
    first | exact gateAct_sup .. | exact gateAct_inf ..
lemma result_rename (x:Test V):x.result s (.refl _)=x.result s e:=by
  obtain ⟨A,hA⟩:=x.locality s e
  obtain ⟨g, -, hg⟩:=s.meter.realize_rename_id e A
  unfold result
  rw [← hA g hg]
  cases x <;> simp
end Test
end OAI.NumberTheory.RFS.Tensor
end
noncomputable section
namespace OAI.NumberTheory.RFS.Edge
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory Ops
variable [FlagTheory.{1}] {V K:Type} [Fintype V] {w:V→ℝ}
  {s:Site w K} {T:TensorModel s} {p:Param} {ι:Type}
def star (T:TensorModel s) (code:V→ι→p.Γ) (x:V→Option p.Γ→s.X)
    (l:Option ι):s.X :=
  T.phi (fun v=>x v (l.map (code v)))
structure Stars (T:TensorModel s) (p:Param) (ι:Type) where
  code:V→ι→p.Γ
  x:V→Option p.Γ→s.X
  center (v c):len (x v c)=0
  gaussian (v c):∃ V:NNReal,(V:ℝ)≤p.P∧displ 0 (x v c)=gaussianReal 0 V
  diff (v c):displ (x v none) (x v (some c))=gaussianReal 0 1
  radius (i):1 - 1/p.P^2000≤dist (star T code x none) (star T code x (some i))
  bits:ℕ→Set ℕ
  disj:Pairwise (fun i j=>Disjoint (bits i) (bits j))
  copy:ℕ→Gate
  ch (j v c):s.meter.Ch (bits j) (s.meter.act (copy j) (x v c))
lemma cashLaw (T:TensorModel s):CashLaw w Set.univ T.phi where
  pos:=s.w_pos
  sum_one:=s.w_sum
  sup_mem _ _ _ _:=trivial
  shift_mem _ _ _:=trivial
  mono _ _ _ _:=fun h=>T.law.mono h
  cash {_} _:=T.law.cash _
  trace {_} _:=T.law.trace _
namespace Bnd
variable {r d d':ℝ}
lemma phi (T:TensorModel s) (hr:0<r)
    {x y:V→s.X} (h:∀ v,Bnd (x v) (y v) r d) :
    Bnd (T.phi x) (T.phi y) r d:=by
  have k:=Bill.sum fun v=>(h v).bill.scale (s.w_pos v).le
  rw [← Finset.sum_mul,s.w_sum,one_mul] at k
  refine (bill_iff hr).mpr (k.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  have g:=(cashLaw T).call_le (x:=x) (y:=y) (fun _=>trivial) (fun _=>trivial)
    (fun _=>r*u+d)
  rw [← Finset.sum_mul,s.w_sum,one_mul] at g
  refine (mul_le_mul_of_nonneg_left g (Real.exp_pos _).le).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>mul_left_comm ..
variable {x y x' y':s.X}
lemma add {A D:Set ℕ} (h:Bnd x y r d) (k:Bnd x' y' r d') (hd:Disjoint A D)
    (hx:T.block.On A x) (hy:T.block.On A y)
    (hx':T.block.On D x') (hy':T.block.On D y') :
    Bnd (cadd x x') (cadd y y') r (d+d'):=by
  refine ⟨h.pos, ?_⟩
  rw [T.block.displ_add hd hx hx' hy hy',add_div]
  exact h.moment.conv k.moment
lemma act (h:Bnd x y r d) (g:Gate):Bnd (s.meter.act g x) (s.meter.act g y) r d :=
  ⟨h.pos,by rw [displ_gateAct];exact h.moment⟩
end Bnd
namespace Stars
variable (D:Stars T p ι)
abbrev ray:=star T D.code D.x
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma regular (l):Regular p (D.ray l) where
  norm:=s.normalized
  center:=by simp [ray,star,T.law.trace,D.center]
  upper:=by
    rw [← T.law.zero]
    refine Bnd.phi T one_pos fun v => ?_
    obtain ⟨V,hv,hg⟩:=D.gaussian v (l.map (D.code v))
    exact (Bnd.gaussian one_pos hg).weaken (by linarith [p.P_pos])
  lower:=by
    rw [← T.law.zero]
    refine Bnd.phi T one_pos fun v => ?_
    obtain ⟨V,hv,hg⟩:=D.gaussian v (l.map (D.code v))
    have hg':displ (D.x v (l.map (D.code v))) 0=gaussianReal 0 V:=by
      rw [← displ_rev,hg,gaussianReal_map_neg,neg_zero]
    exact (Bnd.gaussian one_pos hg').weaken (by linarith [p.P_pos])
def probe (l):=mesh p (D.ray l)
lemma dist_probe (l):dist (D.ray l) (D.probe l)≤δ p :=
  (D.regular l).dist_mesh
lemma cap (l):InCap (-(p.P^2)) (p.P^2) (D.probe l) :=
  mesh_cap p s.normalized _
lemma ray_on (j l):T.block.On (D.bits j) (s.meter.act (D.copy j) (D.ray l)):=by
  rw [ray,star, ← T.law.act]
  exact T.phi_on (fun v=>D.ch j v _)
lemma probe_on (j l):T.block.On (D.bits j) (s.meter.act (D.copy j) (D.probe l)):=by
  intro t
  rw [cut_gateAct]
  let A:=T.block.lattice (D.bits j)
  let e:=s.meter.action (D.copy j)
  refine mesh_cut p (D.ray l) (fun U=>e U∈A) ?_ ?_ ?_ t
  · rw [e.toPush.top]
    exact A.top_mem
  · rw [e.toPush.bot]
    exact A.bot_mem
  · intro s
    have h:=D.ray_on j l s
    rw [cut_gateAct] at h
    exact h
lemma probe_act_cap (j l):Capped (s.meter.act (D.copy j) (D.probe l)):=by
  apply Simple.capped
  refine ((mesh_simple p (D.ray l)).finite.image (s.meter.action (D.copy j))).subset ?_
  rintro _ ⟨t,rfl⟩
  rw [cut_gateAct]
  exact ⟨_,⟨_,rfl⟩,rfl⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma probe_radius (i) :
    1 - 1/p.P^1000≤dist (D.probe none) (D.probe (some i))^2:=by
  have h:=(D.radius i).trans ((dist_triangle4 (D.ray none) (D.probe none)
    (D.probe (some i)) (D.ray (some i))).trans (add_le_add
      (add_le_add (D.dist_probe none) le_rfl) ((dist_comm ..).trans_le (D.dist_probe _))))
  have:2*(1/p.P^2000+2*δ p)≤1/p.P^1000:=by (rw [δ_eq];have h1:=p.divP (a:=2000) (b:=1000) (c:=4) (by decide) (by norm_num);have h2:=p.divP (a:=3000) (b:=1000) (c:=8) (by decide) (by norm_num);simp only [div_eq_mul_inv] at h1 h2 ⊢; linarith only [h1,h2])
  linarith [sq_nonneg (dist (D.probe none) (D.probe (some i)) - 1)]
end Stars
end OAI.NumberTheory.RFS.Edge
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Function
variable {C:Stage} {X Y:C.Obj}
lemma Stage.Obj.Hom.gap_map_sub (f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U) :
    gap (f.map U) (g.map U)≤len (f-g).range:=by
  have h:=Hom.gap_add_map (f-g) g U (g.map U)
  rw [sub_add_cancel,gap_self,add_zero] at h
  refine h.trans ?_
  rw [gap_eq]
  exact (sub_le_self _ (Cut.len_nonneg _)).trans (len_mono (Hom.map_le_range ..))
lemma dist_sq_warp_le_rank [C.Full] [FlagTheory.{1}]
    {a b:ℝ} (hab:a≤b) {x:F X.Cut} (hx:InCap a b x)
    {f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)} (hf:Bijective f) (hg:Bijective g) :
    dist (warp f x) (warp g x)^2≤2*(b-a)^2*len (f-g).range:=by
  refine (Arch.dist_sq_of_leakage (ε:=len (f-g).range)
    hab (hx.warp f) (hx.warp g) (by simp) (le_refl 0) ?_).trans_eq (by ring)
  intro t
  rw [sub_zero,cut_warp hf,cut_warp hg]
  exact Hom.gap_map_sub ..
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm
structure Dimensions (n k:ℕ):Prop where
  blocks:(n:ℝ)=1e100
  digits:(k:ℝ)=4e10
def target:ℝ:=1e65
def multiplier (u:Param):ℝ:=u.P*u.L / √u.h
section
variable (u:Param) (n k:ℕ)
abbrev Word:=Step n k→(u.Box×u.Γ)×Fin u.r
abbrev Tags:=Step n k→u.Γ
variable {u n k}
def tags (q:Fin u.d→u.Γ) (e:Fin u.d→ℤ) (w:Word u n k):Tags u n k :=
  fun step=>tag q e (w step).1.1 (w step).1.2 (w step).2
def offset (τ:Fin k→u.Γ) (step:Step n k) (ℓ:Bool)
    (f:u.Box→u.Γ) (w:Word u n k):u.Γ :=
  f (w step).1.1+(if ℓ then ((w step).2:ℕ)•τ step.2 else 0)
def moves (l:Layout u (Word u n k)) (τ:Fin k→u.Γ):Moves n k :=
  fun step ℓ=>range fun f=>l.shift (offset τ step ℓ f)
end
variable [FlagTheory.{1}] {u:Param} {n k:ℕ}
  {V B:Type} [Fintype V] {w:V→ℝ}
def testR (s:Site w B) (q:V→Fin u.d→u.Γ)
    (l:Layout u (Word u n k)) (e:Fin u.d→ℤ) (v:V):s.X :=
  dil (multiplier u) (s.meter.read (tags (q v) e ∘ l.mark))
def signal (s:Site w B) {M:Type} (l:Layout u M):s.X :=
  dil (√u.g)⁻¹ (s.meter.read l.y)
def Ready (s:Site w B) (q:V→Fin u.d→u.Γ)
    (bill:ℚ→(B→ℝ)→ℝ):Prop :=
  ∀ n k,Dimensions n k →
  ∀ (l:Layout u (Word u n k)) (τ:Fin k→u.Γ) (e:Fin u.d→ℤ),
    IsEdge e→(∀ v,Balanced (tags (q v) e ∘ l.mark)) →
      Winnable s.meter (moves l τ) (signal s l)
        (s.leaf (testR s q l e)) (fun a=>bill a s.budget≤21) target
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Chi
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (u:Param) (q:ℚ)
def mult:=scale q*u.P*u.L
def cash:=mult u q*u.P
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma mult_pos:0 < mult u q:=by exact mul_pos (mul_pos (scale_pos q) u.P_pos) u.L_pos
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma has_grid:∃ g:Levels,
    g.lo = -(2*cash u q)∧g.hi=0∧g.mesh ≤ scale q/u.P^2 :=
  Levels.exists_fine (by exact neg_nonpos.mpr (mul_nonneg zero_le_two (mul_pos (mult_pos u q) u.P_pos).le)) (by (have:=u.P_pos;have:=(scale_pos q);positivity))
def grid:=(has_grid u q).choose
lemma lo:(grid u q).lo = -(2*cash u q):=(has_grid u q).choose_spec.1
lemma hi:(grid u q).hi=0:=(has_grid u q).choose_spec.2.1
lemma mesh:(grid u q).mesh ≤ scale q/u.P^2:=(has_grid u q).choose_spec.2.2
def pull (t:ℝ):ℝ:=(t+cash u q)/mult u q
universe v
variable {X:Type v} [Flags X]
def charge (x:X):=(grid u q).round (shift (dil (mult u q) x) (-cash u q))
lemma supports_charge (x:X):(grid u q).Supports (charge u q x) :=
  (grid u q).supports_round _
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma cut_charge (x:X) (i:Fin (grid u q).n) :
    cut (charge u q x) (grid u q i.succ)=cut x (pull u q (grid u q i.succ)):=by
  rw [charge,Levels.cut_round,cut_shift,cut_dil (mult_pos ..),sub_neg_eq_add]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma near [FlagTheory.{v}] {α:Type*} (m:Meter X) {r:TapeBits→α} (hr:Balanced r)
    (h:u.h≤Real.log (Nat.card α)) (k:Real.log (Nat.card α)≤u.L^(0.001:ℝ)*u.h)
    (one:rate X=1) :
    dist (shift (charge u q (m.f u r)) (cash u q))
        (dil (mult u q) (m.f u r)) ≤ scale q/u.P:=by
  rw [dist_shift_left]
  refine (dist_triangle _ _ _).trans
    ((add_le_add_left ((grid u q).dist_round_clip _) _).trans ?_)
  rw [lo,hi,one,Real.sqrt_one,one_mul,
    show -(2*cash u q)=mult u q * -u.P+(-cash u q) by unfold cash;ring,
    show 0=mult u q*u.P+(-cash u q) by unfold cash;ring,
    ← shift_clip, ← dil_clip (mult_pos u q).le,dist_shift,dist_dil (mult_pos u q).le,
    dist_comm]
  have hg:=gaussian_clip_weighted (m.law_f u hr) rate_nonneg u.P_pos
  rw [one,Real.coe_toNNReal _ (by (have:=u.h_pos;positivity))] at hg
  (have hp:=u.P_pos;have hq:=scale_pos q;have hl:=u.L_pos;have hh:=u.h_pos
   have dd:dist (m.f u r) (clip (m.f u r) (-u.P) u.P)≤1000*u.L^2/u.P^3:=by
     apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
     have v:Real.log (Nat.card α)/u.h≤u.L :=
       ((div_le_iff₀ hh).mpr k).trans ((Real.rpow_le_rpow_of_exponent_le u.L0 (show (0.001:ℝ)≤1 by norm_num)).trans_eq (Real.rpow_one _))
     refine hg.trans (le_trans (b:=1*(1e6*u.L^4/u.P^6)) ?_ (le_of_eq (by ring)))
     exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (hh.le.trans h) hh.le) v 4) (by norm_num)) (by positivity)) zero_le_one
   have lim:2000*(u.L*u.L^2)≤u.P:=by
     refine le_trans (b:=2000*u.L^3) ?_ ((u.coefLN (b:=4) (by decide) (by norm_num)).trans (u.LpowP (by norm_num)))
     exact le_of_eq (by ring)
   refine (add_le_add (mesh u q) (mul_le_mul_of_nonneg_left dd (mult_pos u q).le)).trans ?_
   unfold mult
   field_simp
   linarith only [lim,u.ubP])
end Chi
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Tensor
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Filter Topology
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
namespace Pre
open Grids
variable {s:Site w B} (P:Pre s)
def family (P:Pre s) (x:V→s.X):Family s.X where
  f:=s.leaf x
  bdd:=by
    refine ⟨∑ v,w v*dist (x v) 0,fun q => ?_⟩
    have h:=(P.compatible_leaf q).lip x 0
    rw [(P.compatible_leaf q).zero] at h
    exact h
variable (u:Ultrafilter ℕ)
def mean (x:V→s.X):s.X:=(P.family x).center u
lemma compatible:P.Compatible (P.mean u):=by
  obtain ⟨F,_,_,h⟩:=blend_filter s.X (u:=u) (g:=fun _=>1)
    (fun _=>le_rfl) (.of_forall fun n=>by rw [Grids.const];norm_num)
  exact compatible_limit P.compatible_blend (fun x=>h (P.family x))
variable {u}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
private lemma scaled (hu:(u:Filter ℕ)≤atTop) (p:ℚ) (x:V→s.X) :
    P.mean u (fun v=>dil (scale p) (x v))=dil (scale p) (P.mean u x):=by
  let a:=P.family x
  let b:Family s.X:=⟨fun q=>a.f (q+p),by
    obtain ⟨R,hR⟩:=a.bdd;exact ⟨R,fun _=>hR _⟩⟩
  let c:=P.family (fun v=>dil (scale p) (x v))
  change c.center u=dil (scale p) (a.center u)
  rw [Family.reindex (b:=b) (a:=a) hu p (fun _=>rfl)]
  obtain ⟨F,hF,_,h⟩:=blend_filter s.X (u:=u) (g:=fun _=>1)
    (fun _=>le_rfl) (.of_forall fun n=>by rw [Grids.const];norm_num)
  refine tendsto_nhds_unique_of_eventuallyEq (h c)
    (tendsto_const_nhds.dil (h b)) (.of_forall fun t => ?_)
  induction t with
  | fork _ _ _ hl hr=>simp only [Blend.eval,hl,hr,dil_chord]
  | leaf q =>
      change s.leaf _ q=dil (scale p) (s.leaf x (q+p))
      have hp:=scale_pos p
      have hq:=scale_pos q
      simp only [Site.leaf,dil_dil hq.le hp.le,
        dil_dil hp.le (inv_nonneg.mpr (scale_pos _).le)]
      rw [scale_add,show scale p*(scale q*scale p)⁻¹=(scale q)⁻¹ by field_simp]
lemma dilate (hu:(u:Filter ℕ)≤atTop) (x:V→s.X) (r:ℝ) :
    P.mean u (fun v=>dil r (x v))=dil r (P.mean u x):=by
  rcases le_or_gt r 0 with hr|hr
  · simp only [dil_nonpos hr]
    exact (P.compatible u).zero
  rw [← Real.exp_log hr]
  generalize Real.log r=z
  refine Rat.denseRange_cast.induction_on z ?_ (fun q=>P.scaled hu q x)
  have:=(P.compatible u).cont
  exact isClosed_eq (this.comp (continuous_pi fun _=>Real.continuous_exp.dil continuous_const))
    (Real.continuous_exp.dil continuous_const)
def model (hu:(u:Filter ℕ)≤atTop):TensorModel s where
  block:=P.block
  phi:=P.mean u
  law:=(P.compatible u).toPriceLaw
  dilate:=P.dilate hu
  ch_on:=P.ch_on
  price_on:=P.price_on
  phi_on:=(P.compatible u).on_block
  price_add:=P.price_add
  phi_add:=(P.compatible u).add
  tensor:=P.tensor
lemma approx (hu:(u:Filter ℕ)≤atTop)
    (bill:ℚ→(B→ℝ)→ℝ) (fee:∀ q,IsFee (bill q))
    (low:∀ᶠ n in (u:Filter ℕ),avg n (bill · s.budget)≤2) :
    (P.model hu).Approx bill:=by
  let g (q:ℚ):=if bill q s.budget≤21 then (1:ℝ) else 0
  have hg (q):g q≤1:=by unfold g;split <;> norm_num
  have high:∀ᶠ n in (u:Filter ℕ),19/21≤avg n g:=by
    filter_upwards [low] with n hn
    have pt:(fun _=>(21:ℝ))≤(21:ℝ)•g+(bill · s.budget):=by
      intro q
      change 21≤21*g q+bill q s.budget
      unfold g
      split <;> linarith [(fee q).nonneg s.budget_nonneg]
    have h:=Grids.mono n pt
    rw [Grids.const,map_add,map_smul,smul_eq_mul] at h
    linarith
  obtain ⟨F,hF,hg',lim⟩:=blend_filter s.X hg high
  intro x ε hε
  obtain ⟨t,ht,ht'⟩:=((Metric.tendsto_nhds.mp (lim (P.family x)) ε hε).and hg').exists
  exact ⟨t,ht.le,ht'⟩
end Pre
lemma Selection.tensorize {M:Type*} {s:M→Site w B} (select:Selection s)
    (bill:ℚ→(B→ℝ)→ℝ)
    (fee:∀ q,IsFee (bill q))
    (init:∃ m:M, ∀ q,bill q (s m).budget≤1) :
    ∃ m:M, ∃ T:TensorModel (s m),T.Approx bill:=by
  obtain ⟨i,hi⟩:=init
  let g (n:ℕ) (b:B→ℝ):=Grids.avg n (bill · b)
  obtain ⟨m,⟨P⟩,hm⟩:=select g (Grids.fee fee) ⟨i,Grids.upper hi⟩
  let f:=atTop⊓𝓟 {n | g n (s m).budget≤2}
  have:f.NeBot:=frequently_iff_neBot.mp hm
  have h:=Ultrafilter.of_le f
  exact ⟨m,_,P.approx (h.trans inf_le_left) bill fee
    (le_principal_iff.mp (h.trans inf_le_right))⟩
end Tensor
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq NSA.Pin21
def powerN (i e:ℕ):(fixed ℕ):=QN i^e
abbrev U:(fixed ℝ):=Q 0
abbrev UN:(fixed ℕ):=QN 0
abbrev W:(fixed ℝ):=U^1024
abbrev WN:(fixed ℕ):=powerN 0 1024
abbrev T:(fixed ℝ):=U^922
abbrev TN:(fixed ℕ):=powerN 0 922
abbrev J:(fixed ℝ):=Q 200
abbrev JN:(fixed ℕ):=QN 200
abbrev copies:(fixed ℝ):=Q 450
abbrev copiesN:(fixed ℕ):=QN 450
abbrev m:(fixed ℝ):=Q 500^1000
abbrev mN:(fixed ℕ):=powerN 500 1000
abbrev breadth:(fixed ℝ):=Q 500^5
abbrev breadthN:(fixed ℕ):=powerN 500 5
abbrev noiseCut:(fixed ℝ):=Q 0^10
abbrev noiseCutN:(fixed ℕ):=powerN 0 10
abbrev seedCap:(fixed ℝ):=Q 1000
abbrev seedCapN:(fixed ℕ):=QN 1000
abbrev pencilWidth:(fixed ℝ):=Q 1000000000
abbrev pencilWidthN:(fixed ℕ):=QN 1000000000
abbrev frameCap:(fixed ℝ):=Q 700
abbrev clockCap:(fixed ℝ):=W^4
abbrev anchorFreq:(fixed ℝ):=Q 2000000
abbrev gS:Scale:=QS 1000000
private lemma igHexPos (x:fixed ℝ):0<hexp x:=by
  refine (ask (ad start x) _).use ?_
  rintro ⟨_,x⟩
  exact Real.exp_pos x
private lemma igHexLog (x:fixed ℝ) (h:0<x):hexp (hlog x)=x:=by
  revert h
  refine (ask (ad start x) _).use ?_
  rintro ⟨_,x⟩ h
  exact Real.exp_log h
private lemma igHlogExp (x:fixed ℝ):hlog (hexp x)=x:=by
  refine (ask (ad start x) _).use ?_
  rintro ⟨_,x⟩
  exact Real.log_exp x
lemma bigExp {x:(fixed ℝ)} (p:0<x) (h:(Much 2 1 x)) :
    0<hexp x∧(Much x 1 (hexp x)) :=
  ⟨igHexPos _,hexp_fast _ p h⟩
lemma expGap {x y:(fixed ℝ)} (h:(Much 2 x y)) (p:0<y) (b:(Much 2 1 y)) :
    (Much (hexp x) 1 (hexp y)):=by
  by_cases e:2≤hexp x
  · exact hexp_gap x y e p h
  · have:0<hexp x:=igHexPos _
    exact (hexp_fast y p b).toWeaker.shrink
      ((Grow.of_nonneg_le this.le (lt_of_not_ge e).le).trans (Grow.twoBound _))
lemma log_gap_lt {x y:(fixed ℝ)} (hx:0<x) (hy:0<y)
    (h:(Much 2 (hlog x) (hlog y))) (p:0<hlog y) (b:(Much 2 1 (hlog y))) :
    (Much x 1 y):=by
  have a:=expGap h p b
  rwa [igHexLog x hx,igHexLog y hy] at a
def expU (i:ℕ):(fixed ℝ):=hexp (U^(i+1))
def expJ (i:ℕ):(fixed ℝ):=hexp (J^(i+1))
private lemma rising (x:(fixed ℝ)) (p:0<x) (b:(Much 2 1 x)) (i:ℕ) :
    x≤x^(i+1) :=
  le_self_pow₀ (by (exact Much.le_one b p)) (Nat.succ_ne_zero i)
private lemma rise_gap (x:(fixed ℝ)) (p:0<x) (b:(Much 2 1 x))
    (i j:ℕ) (h:i<j) :
    (Much (hexp (x^(i+1))) 1 (hexp (x^(j+1)))):=by
  have a:x^(i+1)*x≤x^(j+1) :=
    pow_succ x _ ▸ pow_le_pow_right₀ (by (exact Much.le_one b p)) (by omega)
  have:=rising x p b i
  have pos:=pow_pos p (j+1)
  have ge:=rising x p b j
  apply expGap _ pos (b.trans_grow (Grow.of_nonneg_le p.le ge))
  have m:=b.mul_cancel_right (pow_pos p (i+1)).ne'
  rw [one_mul,mul_comm x] at m
  exact m.trans_grow (Grow.of_nonneg_le (mul_pos (pow_pos p _) p).le a)
lemma expU_gap (i j:ℕ) (h:i<j) :
    (Much (expU i) 1 (expU j)) :=
  rise_gap U (by (exact (Q_large 0).left)) (by (exact (Q_large 0).right)) i j h
lemma expJ_gap (i j:ℕ) (h:i<j) :
    (Much (expJ i) 1 (expJ j)) :=
  rise_gap J (by (exact (Q_large 200).left)) (by (exact (Q_large 200).right)) i j h
lemma log_expU (i:ℕ):hlog (expU i)=U^(i+1):=by
  exact igHlogExp _
lemma log_expJ (i:ℕ):hlog (expJ i)=J^(i+1):=by
  exact igHlogExp _
lemma Q_expU_gap (i j:ℕ) :
    0<expU j∧(Much (Q i) 1 (expU j)):=by
  have p:0<expU j:=igHexPos _
  have:=rising U (by (exact (Q_large 0).left)) (by (exact (Q_large 0).right)) j
  have h:=Grow.of_nonneg_le (g:=(2:Hy ℝ)) (Q_large 0).1.le this
  refine ⟨p,log_gap_lt (Q_large i).1 p ?_ ?_ ?_⟩ <;> rw [log_expU]
  · exact ((Grow.base_of_le le_rfl).trans_much (logQ_large i).2.2).toWeaker.trans_grow h
  · exact pow_pos (Q_large 0).1 _
  · exact (Q_large 0).2.trans_grow h
lemma expU_expJ_gap (i j:ℕ) :
    0<expJ j∧(Much (expU i) 1 (expJ j)):=by
  have p:0<expJ j:=igHexPos _
  have:=rising J (by (exact (Q_large 200).left)) (by (exact (Q_large 200).right)) j
  have lo:(Grow U (U^(i+1)) 1):=by
    refine ⟨i+1, ?_⟩
    rw [abs_one,mul_one,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _
  refine ⟨p,log_gap_lt (Q_expU_gap 0 i).1 p ?_ ?_ ?_⟩
  · rw [log_expU,log_expJ]
    exact (lo.trans_much (Q_gap (i:=0) (j:=200) (by decide))).toWeaker.trans_grow
      (Grow.of_nonneg_le (Q_large 200).1.le this)
  · rw [log_expJ];exact pow_pos (Q_large 200).1 _
  · rw [log_expJ]
    exact (Q_large 200).2.trans_grow (Grow.of_nonneg_le (Q_large 200).1.le this)
lemma expJ_large (j:ℕ) :
    0<expJ j∧(Much (expU 1000000) 1 (expJ j)) :=
  expU_expJ_gap ..
abbrev shearBase:(fixed ℝ):=expU 5119
abbrev columnBase:(fixed ℝ):=expU 6143
abbrev S:(fixed ℝ):=expJ 3
end OAI.NumberTheory.RankCircuits.Igneous
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq
lemma horizon_beyond :
    (Much (expJ 1000000) 1 horizonH):=by
  have h:(Much (expJ 1000000) 1 (hexp logHorizonCore)):=by
    unfold expJ
    simp only [Nat.reduceAdd]
    have:=toLogHorizonCore (i:=201) (by decide)
    apply expGap
    · have hJ:Grow J J 1:=Grow.base_of_le le_rfl
      exact ((hJ.powOne 1000001).trans_much (toLogHorizonCore (i:=200) (by decide))).toWeaker
    · exact logHorizonCore_pos
    · (exact Much.toWeaker this)
  have p:0<hexp logHorizonCore:=igHexPos _
  exact h.trans_grow (Grow.of_nonneg_le p.le horizonH_bounds.1)
end OAI.NumberTheory.RankCircuits.Igneous
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal.Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
  (r:Frame D) (n:ℕ) {c a:ℝ}
set_option maxRecDepth 16384 in
lemma Q_sorts (hc:0<c) (ha:0<a):Sorts (r.ν none) (r.Q n c a) where
  nn:=r.Q_nn n hc ha
  cont:=r.Q_cont n c a
  sub:=r.Q_sub n hc ha
  slope:=by intros;unfold Q;ring
  low:=by
    filter_upwards [eventually_all.mpr fun w=>eventually_le_atBot (D.switch a w)] with z hz
    have e:r.call a z=r.E (fun w=>D.switch a w - z) :=
      r.E.congr fun w=>max_eq_left (sub_nonneg.mpr (hz w))
    rw [r.Q_top n hc ha,e,Read.sub,E_switch,E_const]
    ring
  high:=by
    filter_upwards [eventually_all.mpr fun w=>eventually_ge_atTop (D.switch a w)] with z hz
    rw [Q_bot]
    exact (r.E.congr fun w=>max_eq_right (sub_nonpos.mpr (hz w))).trans r.E.zero
variable (X:Track r.Tan)
set_option maxRecDepth 16384 in
lemma cell_zero (hc:0<c) (ha:0<a) (j z x) (h:r.Q n c a z x=0) :
    r.cell n c a j z x=0:=by
  rw [← sum_cell,Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>r.cell_nn n hc ha _ z x)] at h
  exact h _ (Finset.mem_univ _)
set_option maxRecDepth 16384 in
lemma int_cell (hc:0<c) (ha:0<a) (j) :
    Integrable fun z=>r.cell n c a j z (X z) :=
  X.integrable (r.cell_cont n c a j)
    ((r.Q_sorts n hc ha).low.mono fun _=>r.cell_zero n hc ha _ _ _)
    ((r.Q_sorts n hc ha).high.mono fun _=>r.cell_zero n hc ha _ _ _)
set_option maxRecDepth 16384 in
def loom:Loom r.Tan D.count where
  wall:=r.wall n
  mono:=r.wall_mono n
  zero:=r.wall_zero n
  last:=r.wall_last n
  shift j:=θ p*D.score j
  anti _ _ h:=mul_le_mul_of_nonneg_left (D.score_anti.antitone h) (θ_pos p).le
set_option maxRecDepth 16384 in
abbrev shear:=(r.loom n).shear X
set_option maxRecDepth 16384 in
lemma shear_error:error (r.ν none) X (r.shear n X)≤2*(θ p*M p):=by
  have h:∀ j, |(r.loom n).shift j| ≤ θ p*M p:=by
    intro j
    change |θ p*D.score j| ≤ _
    rw [abs_mul,abs_of_pos (θ_pos p)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (D.R_bound (j,j))) (θ_pos p).le
  simpa using (r.loom n).shear_error X (r.ν none) (mul_pos (θ_pos p) (M_pos p)).le h
set_option maxRecDepth 16384 in
private def tile (c:ℝ) (j:D.Slot) (z) :=
  r.cell n c 2 j (z+(r.loom n).shift j) (X z)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
private lemma int_tile (hc:0<c) (j):Integrable (r.tile n X c j):=by
  let b:=(r.loom n).shift j
  refine ((r.int_cell n (X.later (-b)) hc two_pos j).comp_add_right b).congr
    (Eventually.of_forall fun z => ?_)
  change r.cell n c 2 j (z+b) (X (z+b + -b))=r.cell n c 2 j (z+b) (X z)
  rw [add_neg_cancel_right]
set_option maxRecDepth 16384 in
lemma int_tilted (hc:0<c):Integrable (fun z=>r.tilted n c z (X z)) :=
  integrable_finsetSum _ fun _ _=>r.int_tile n X hc _
set_option maxRecDepth 16384 in
private lemma charge (hc:0<c) (z) :
    r.Q n c 2 z (r.shear n X z) ≤
      ∑ j,r.tile n X c j (z + -(r.loom n).shift j):=by
  unfold tile
  simp only [neg_add_cancel_right,cell,Finset.sum_add_distrib,sum_ribbon]
  rw [← Q_bot (n:=n) (c:=c), ← sub_le_iff_le_add]
  exact (r.loom n).charge _ ((r.loom n).thread_anti X z) (r.Q_sub n hc two_pos z)
set_option maxRecDepth 16384 in
def loss (c a:ℝ) := ∫ z,r.Q n c a z (X z)
set_option maxRecDepth 16384 in
lemma shear_cost (hc:0<c) :
    r.loss n (r.shear n X) c 2 ≤ ∫ z,r.tilted n c z (X z):=by
  change _ ≤ ∫ z, ∑ j,r.tile n X c j z
  apply (integral_mono ((r.Q_sorts n hc two_pos).integrable _)
    (integrable_finsetSum _ fun j _ =>
      (r.int_tile n X hc j).comp_add_right _) (r.charge n X hc)).trans_eq
  rw [integral_finsetSum _ (fun j _=>(r.int_tile n X hc j).comp_add_right _),
      integral_finsetSum _ (fun j _=>r.int_tile n X hc j)]
  simp only [integral_add_right_eq_self]
set_option maxRecDepth 16384 in
lemma shear_small (hc:0<c) :
    r.loss n (r.shear n X) c 2≤r.loss n X c 1 :=
  (r.shear_cost n X hc).trans (integral_mono (r.int_tilted n X hc)
    ((r.Q_sorts n hc one_pos).integrable X) fun _=>r.tilted_lower_scale n hc ..)
set_option maxRecDepth 16384 in
lemma shear_large (hc:0<c) :
    r.loss n (r.shear n X) c 2≤2*r.loss n X (2*c) 1:=by
  rw [loss,loss, ← integral_const_mul]
  exact (r.shear_cost n X hc).trans (integral_mono (r.int_tilted n X hc)
    (((r.Q_sorts n (mul_pos two_pos hc) one_pos).integrable X).const_mul 2)
    fun _=>r.tilted_upper_scale n hc ..)
set_option maxRecDepth 16384 in
lemma adjacent (Y) (hc:0<c) {t} (ht:0<t) :
    error (r.ν none) (r.shear n X) (r.shear n Y) ≤
      2*t+(2/t)*(2*r.loss n X (2*c) 1+r.loss n Y c 1):=by
  apply ((r.Q_sorts n hc two_pos).bound _ _ ht).trans
  rw [ν_total,ν_bot,sub_zero,mul_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (r.shear_large n X hc) (r.shear_small n Y hc)) (by positivity)) _
end OAI.NumberTheory.RFS.Thermal.Frame
end
section
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
namespace Build
open Computable
open DoubleCoset (minus minusC)
variable (T:Ops)
def consts (s:Input):List A :=
  let a₁:=s.2.1
  let a₂:=s.2.2.1
  let a₃:=s.2.2.2.1
  let a₄:=s.2.2.2.2.1
  let a₆:=s.2.2.2.2.2
  let b₂:=(addA (powA a₁ 2) (mulA [4] a₂))
  let b₄:=(addA (mulA [2] a₄) (mulA a₁ a₃))
  let b₆:=(addA (powA a₃ 2) (mulA [4] a₆))
  let b₈:=(minus (addA (minus (addA (mulA (powA a₁ 2) a₆) (mulA (mulA [4] a₂) a₆)) (mulA (mulA a₁ a₃) a₄)) (mulA a₂ (powA a₃ 2))) (powA a₄ 2))
  let disc:=(addA (minus (minus (mulA (minus [] (powA b₂ 2)) b₈) (mulA [8] (powA b₄ 3))) (mulA [27] (powA b₆ 2))) (mulA (mulA (mulA [9] b₂) b₄) b₆))
  [b₂,b₄,b₆,b₈,T.inv s.1 disc]
lemma constsC {X:Type} [Primcodable X] {s:X→Input} (hs:Computable s) :
    Computable fun x=>consts T (s x):=by
  have a₁:=(fst.comp (snd.comp hs))
  have a₂:=(fst.comp (snd.comp (snd.comp hs)))
  have a₃:=(fst.comp (snd.comp (snd.comp (snd.comp hs))))
  have a₄:=(fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hs)))))
  have a₆:=(snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hs)))))
  have b₂:=(addAC.comp (powAC.comp a₁ (const 2)) (mulAC.comp (const [4]) a₂))
  have b₄:=(addAC.comp (mulAC.comp (const [2]) a₄) (mulAC.comp a₁ a₃))
  have b₆:=(addAC.comp (powAC.comp a₃ (const 2)) (mulAC.comp (const [4]) a₆))
  have b₈:=(minusC.comp (addAC.comp (minusC.comp (addAC.comp (mulAC.comp (powAC.comp a₁ (const 2)) a₆) (mulAC.comp (mulAC.comp (const [4]) a₂) a₆)) (mulAC.comp (mulAC.comp a₁ a₃) a₄)) (mulAC.comp a₂ (powAC.comp a₃ (const 2)))) (powAC.comp a₄ (const 2)))
  have disc:=(addAC.comp (minusC.comp (minusC.comp (mulAC.comp (minusC.comp (const []) (powAC.comp b₂ (const 2))) b₈) (mulAC.comp (const [8]) (powAC.comp b₄ (const 3)))) (mulAC.comp (const [27]) (powAC.comp b₆ (const 2)))) (mulAC.comp (mulAC.comp (mulAC.comp (const [9]) b₂) b₄) b₆))
  have h:=list_cons.comp b₂ (list_cons.comp b₄ (list_cons.comp b₆ (list_cons.comp b₈
    (list_cons.comp (T.invC.comp (fst.comp hs) disc) (const [])))))
  refine h.of_eq ?_
  intro x;simp only [consts]
variable {T} {F:Type} [Field F] {v:A→F} {s:Input}
lemma consts_spec (h:T.Models s.1 v) {W:Affine F} (hw:curve v s=W) :
    (consts T s).map v = [W.b₂,W.b₄,W.b₆,W.b₈,W.Δ⁻¹]:=by
  subst W
  simp only [consts,List.map_cons,List.map_nil,h.nil,h.add,h.mul,h.pow,h.sub,h.inv,h.lit]
  norm_num [b₂,b₄,b₆,b₈,Δ,curve]
section
variable (T)
def needed (s:Input) (r:PtCode) (ps:List PtCode):List A :=
  consts T s ++ ps.map xcode ++ ps.map (fun P=>xcode (T.plus s (T.plus s r r) P))
def denom (g:A) (xs:List A) (d:ℕ):Bool :=
  !(d == 0) && xs.all (fun x=>T.integral g (mulA (numA d) x))
lemma neededC {X:Type} [Primcodable X] {t:X→Input} {r:X→PtCode}
    {ps:X→List PtCode} (ht:Computable t) (hr:Computable r) (hps:Computable ps) :
    Computable fun x=>needed T (t x) (r x) (ps x):=by
  have hx:Computable xcode:=fst.comp (option_getD Computable.id (const ([],[])))
  have u:=T.plusC.comp (ht.pair (hr.pair hr))
  exact list_append.comp (list_append.comp (constsC T ht) (mapC hps (hx.comp snd).to₂))
    (mapC hps (hx.comp (T.plusC.comp ((ht.comp fst).pair ((u.comp fst).pair snd)))).to₂)
lemma denomC {X:Type} [Primcodable X] {g:X→A} {xs:X→List A} {d:X→ℕ}
    (hg:Computable g) (hx:Computable xs) (hd:Computable d) :
    Computable fun x=>denom T (g x) (xs x) (d x):=by
  exact Primrec.and.to_comp.comp (Primrec.not.to_comp.comp
    (Primrec.beq.to_comp.comp hd (const 0))) (allC hx (T.integralC.comp (hg.comp fst)
      (mulAC.comp (numAC.comp (hd.comp fst)) snd)).to₂)
end
lemma denom_iff [NumberField F] {a:F} {g:A} (ha:valid a g) {xs:List A} {d:ℕ} :
    denom T g xs d=true↔0<d ∧ ∀ x∈xs,IsIntegral ℤ ((d:F)*val a x):=by
  simp [denom,List.all_eq_true,T.integral_iff a ha,val_single,val_mulA,numA,Nat.pos_iff_ne_zero]
lemma denom_exists (T:Ops) [NumberField F] {a:F} {g:A} (ha:valid a g) (xs:List A) :
    ∃ d,denom T g xs d=true:=by
  obtain ⟨d,hd,hx⟩:=RankPlane.clear (xs.map (val a)).toFinset
  exact ⟨d,(denom_iff ha).mpr ⟨hd,fun x h =>
    hx _ (List.mem_toFinset.mpr (List.mem_map_of_mem h))⟩⟩
end Build
end
end PRank
end
end
section
section
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical
open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
variable {K:Type} [Field K] [NumberField K] (E:WeierstrassCurve K) [E.IsElliptic]
variable {H M:IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
variable {m q N r:ℕ}
open ArithmeticFibre (inc descent)
lemma division (d:SplitData E q M H) (P:E.toAffine.Point) :
    ∃ Q:Pts E H,inc E P=q•embed E H.val Q ∧
    ∃ a:Cand E H q,coc E a ∧ ∀ σ,(a σ).val=Action E σ Q - Q:=by
  obtain ⟨hf,he⟩:=FieldDivisionGeometry K E q d.hm (inc E P)
  have hp:0<Nat.card {Q:B E // q•Q=inc E P}:=by rw [he];have:=d.hm;positivity
  obtain ⟨⟨x,hx⟩⟩:=Nat.card_pos_iff.mp hp |>.1
  obtain ⟨Q,hQ⟩:=d.lift_division x ⟨P,hx.symm⟩
  change embed E H.val Q=x at hQ
  subst x
  have hfix:=(descent E _).mpr (show ∃ P',inc E P'=q•embed E H.val Q from ⟨P,hx.symm⟩)
  have hq (σ:GalH K H):q•(Action E σ Q - Q)=0:=by
    obtain ⟨ρ,hρ⟩:=AlgEquiv.restrictNormalHom_surjective (F:=K) (K₁:=H) (L K) σ
    change res H ρ=σ at hρ
    subst σ
    have g:=congrFun hfix ρ
    change act E ρ (q•embed E H.val Q) - q•embed E H.val Q=0 at g
    rw [map_nsmul,act_embed] at g
    apply Affine.Point.map_injective (W':=E.toAffine) H.val
    rw [map_nsmul,map_sub,map_zero,nsmul_sub]
    exact g
  refine ⟨Q,hx.symm,fun σ=>⟨_,hq σ⟩,?_,fun _=>rfl⟩
  intro σ τ
  have co:Action E (σ*τ) Q=Action E σ (Action E τ Q):=by
    unfold Action embed
    rw [Affine.Point.map_map];rfl
  change Action E (σ*τ) Q - Q=Action E σ Q - Q+Action E σ (Action E τ Q - Q)
  rw [co,map_sub];abel
lemma separate {P Q:E.toAffine.Point} {X Y:Pts E H} {a b:Cand E H (2*m)}
    (hx:inc E P=(2*m)•embed E H.val X) (hy:inc E Q=(2*m)•embed E H.val Y)
    (ha:∀ σ,(a σ).val=Action E σ X - X)
    (hb:∀ σ,(b σ).val=Action E σ Y - Y) (he:equiv E m a b) :
    ∃ T:E.toAffine.Point,m•T=P - Q:=by
  obtain ⟨t,ht,he⟩:=he
  let R:=2•X - 2•Y - t.val
  have hr:ArithmeticFibre.cob E (embed E H.val R)=0:=by
    funext σ
    change act E σ (embed E H.val R) - embed E H.val R=0
    rw [act_embed,← map_sub]
    suffices Action E (res H σ) R - R=0 by rw [this,map_zero]
    have e:=he (res H σ)
    rw [ha,hb] at e
    unfold R;rw [map_sub,map_sub,map_nsmul,map_nsmul]
    rw [show Action E (res H σ) t.val =
      2•(Action E (res H σ) X - X) - 2•(Action E (res H σ) Y - Y)+t.val
        from (eq_add_of_sub_eq e.symm)]
    abel
  obtain ⟨T,hT⟩:=(descent E _).mp hr
  refine ⟨T,?_⟩
  apply Affine.Point.map_injective (W':=E.toAffine) (Algebra.ofId K (L K))
  change inc E (m•T)=inc E (P-Q)
  rw [map_nsmul,hT,map_sub (inc E),hx,hy,← map_nsmul,nsmul_sub,nsmul_sub,ht,sub_zero,
    ← mul_smul,← mul_smul,mul_comm m,map_sub,map_nsmul,map_nsmul]
lemma attain (d:SplitData E (2*m) M H) (hm:2 ≤ m) (hn:N ≤ m^rk E)
    {R:H→Prop} (cover:∀ x:H,IsIntegral ℤ x → ∃ y,R y∧Close (modulus r:H) y x) :
    Pack E H m N r R:=by
  have:=FieldMordellWeil K E
  let S:=(nsmulAddMonoidHom (α:=E.toAffine.Point) m).range
  obtain ⟨hf,hc⟩:=MordellWeilIndex E.toAffine.Point m (by omega)
  have hN:N≤Nat.card (E.toAffine.Point ⧸ S):=by
    rw [hc];exact hn.trans (Nat.le_mul_of_pos_right _ (kernel_bounds _ m (by omega)).1)
  letI:=Fintype.ofFinite (E.toAffine.Point ⧸ S)
  obtain ⟨g⟩:=Function.Embedding.nonempty_of_card_le (α:=Fin N) (β:=E.toAffine.Point ⧸ S)
    (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card];exact hN)
  choose P hp using fun i=>QuotientAddGroup.mk_surjective (g i)
  choose X hx a hca ha using fun i=>division E d (P i)
  refine ⟨a,fun i=>⟨hca i,real_test E _ (ha i) cover⟩,fun i j hij e => ?_⟩
  obtain ⟨T,hT⟩:=separate E (hx i) (hx j) (ha i) (ha j) e
  apply hij.ne'
  apply g.injective
  rw [← hp,← hp,QuotientAddGroup.eq]
  exact ⟨T,by change m•T=_;rw [hT];abel⟩
end Witness
end
end PRank
end
end
section
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
namespace Build
open IntegralOrbit Computable
variable (T:Ops)
def auxiliaryCheck (s:Input) (r:PtCode) (m:ℕ):Bool :=
  Ops.onCurve s r && !(eqPt s.1 (mult T s r (m*2)) none)
lemma auxiliaryC {X:Type} [Primcodable X] {s:X→Input} {r:X→PtCode} {m:X→ℕ}
    (hs:Computable s) (hr:Computable r) (hm:Computable m) :
    Computable fun x=>auxiliaryCheck T (s x) (r x) (m x):=by
  have h:=multC T hs hr (Primrec.nat_mul.to_comp.comp hm (const 2))
  exact Primrec.and.to_comp.comp (Ops.onCurveC hs hr)
    (Primrec.not.to_comp.comp (eqPtC.comp ((fst.comp hs).pair (h.pair (const none)))))
variable {T} {K:Type} [Field K] {E:WeierstrassCurve K}
    {M:IntermediateField K (L K)} [NumberField M] {b:M} {s:Input} {v:A→L K}
    {r:PtCode} {m:ℕ} {ps:List PtCode} {d:ℕ} {R:B E}
lemma auxiliary_iff [E.IsElliptic] (h:T.Models s.1 v)
    (hw:curve v s=E.toAffine.baseChange (L K)) :
    auxiliaryCheck T s r m=true ↔
      ∃ R:B E,decodePt v r=coords R∧(m*2)•R≠0:=by
  have:(E.toAffine.baseChange (L K)).IsElliptic:=by
    change (E.map (algebraMap K (L K))).IsElliptic;infer_instance
  have hz:decodePt v none=coords (0:B E):=rfl
  simp only [auxiliaryCheck,Bool.and_eq_true,h.on_curve hw,Bool.not_eq_eq_eq_not,
    Bool.not_true,Bool.eq_false_iff,ne_eq,h.point,hz]
  constructor
  · rintro ⟨⟨R,hR⟩,he⟩
    rw [decode_mult h hw hR,coords_injective.eq_iff] at he
    exact ⟨R,hR,he⟩
  rintro ⟨R,hR,he⟩
  exact ⟨⟨R,hR⟩,by rw [decode_mult h hw hR,coords_injective.eq_iff];exact he⟩
lemma regular [NumberField K]
    (hb:valid b s.1) (hw:curve (val b) s=E.toAffine.baseChange M)
    (hw':curve (readH b) s=E.toAffine.baseChange (L K))
    (hc:covered E m (readH b) ps)
    (hr:decodePt (readH b) r=coords R) (hR:(m*2)•R≠0)
    (hd:denom T s.1 (needed T s r ps) d=true) (p:Place M) (hp:(d:𝓞 M)∉p.asIdeal) :
    Regular (M:=M) p (tors E m).subtype R:=by
  have h:T.Models s.1 (readH b):=(T.models b hb).map M.val.toRingHom
  have hv (x) (hx:x∈needed T s r ps):p.valuation M (val b x)≤1 :=
    val_one hp (((denom_iff hb).mp hd).2 _ hx)
  constructor
  · have hall:∀ y∈(consts T s).map (val b),p.valuation M y≤1:=by
      intro y hy
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
      exact hv _ (List.mem_append_left _ (List.mem_append_left _ hx))
    rw [consts_spec (T.models b hb) hw] at hall
    constructor <;> apply hall <;> simp
  · intro t ht
    obtain ⟨P,hP,hQ⟩:=hc.code (Q:=t.val) t.property
    exact point_int hQ (fun e=>ht (Subtype.ext e))
      (hv _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hP))))
  intro t
  obtain ⟨P,hP,hQ⟩:=hc.code (Q:=t.val) t.property
  have off:R+R+t.val≠0:=by
    intro he
    apply hR
    rw [mul_smul,two_smul]
    have hm:m•t.val=0:=t.property
    have hh:=congrArg (fun P:B E=>m•P) he
    rwa [nsmul_add,hm,add_zero,nsmul_zero] at hh
  refine point_int (h.plus hw' (h.plus hw' hr hr) hQ) off (hv _ ?_)
  exact List.mem_append_right _ (List.mem_map_of_mem hP)
end Build
end
end PRank
end
end
section
section
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical
open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
open FieldSysCommon Computable Build
namespace Code
variable {X:Type} [Primcodable X]
variable {I:Type} [Fintype I]
def every (f:I→Bool):=Finset.univ.toList.all f
lemma every_iff (f:I→Bool):every f=true ↔ ∀ i,f i=true:=by
  simp [every]
lemma everyC {f:X→I→Bool} (h:∀ a,Computable fun x=>f x a) :
    Computable fun x=>every (f x):=by
  suffices ∀ l:List I,Computable fun x=>l.all (f x) from this _
  intro l
  induction l with
  | nil=>exact const true
  | cons a l ih=>exact Primrec.and.to_comp.comp (h a) ih
def listYes {I:Type} (l:List I) (f:I→Bool):=l.filter f
lemma filterC {Y:Type} [Primcodable Y] [Inhabited Y] {l:X→List Y} {f:X→Y→Bool}
    (h:Computable l) (g:Computable₂ f):Computable fun x=>listYes (l x) (f x):=by
  have k:Computable (fun t:X×Y×List Y =>
      bif f t.1 t.2.1 then t.2.1 :: t.2.2 else t.2.2) :=
    Computable.cond (g.comp fst (fst.comp snd))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)
  apply (foldC h (const []) k.to₂).of_eq
  intro x
  unfold listYes
  induction l x with
  | nil=>rfl
  | cons a l ih=>simp only [List.filter_cons,List.foldr_cons];rw [ih];cases f x a <;> rfl
def implementation (P:Poly) (fn:(Addr→A)→A) :=
  (∀ {D:Type} [Primcodable D] (u:D→Addr→A),(∀ i,Computable fun x=>u x i) →
    Computable fun x=>fn (u x)) ∧
  ∀ {F:Type} [Field F] [NumberField F] (a:F) (u:Addr→A),
    val a (fn u)=Adic.run (val a ∘ u) P
lemma impl_exists (P:Poly):∃ fn,implementation P fn:=by
  induction P using MvPolynomial.induction_on with
  | C z =>
    refine ⟨fun _=>[z],fun _ _=>const _,?_⟩
    intro F _ _ a u;simp [run_C,val_single]
  | add P Q hp hq =>
    obtain ⟨f,hf,ef⟩:=hp
    obtain ⟨g,hg,eg⟩:=hq
    refine ⟨fun u=>addA (f u) (g u),fun u h=>addAC.comp (hf u h) (hg u h),?_⟩
    intro F _ _ a u;rw [val_addA,ef,eg,map_add]
  | mul_X P i hp =>
    obtain ⟨f,hf,ef⟩:=hp
    refine ⟨fun u=>mulA (f u) (u i),fun u h=>mulAC.comp (hf u h) (h i),?_⟩
    intro F _ _ a u;rw [val_mulA,ef,map_mul,run_X];rfl
def evalC (P:Poly):=(impl_exists P).choose
variable (T:Ops)
def step (l:A) (r:ℕ) (P:Poly) (x:Addr→A) (d:ℕ) :=
    !every (fun i=>T.integral l (mulA (numA d) (x i))) ||
      T.integral l (mulA (mulA (powA (numA d) (deg P)) (evalC P x))
        (T.inv l (numA (modulus r))))
def check (l:A) (r:ℕ) (P:Poly) (x:Addr→A) :=
    (List.range (r+1)).all (step T l r P x)
lemma stepC {l:X→A} {r d:X→ℕ} {u:X→Addr→A}
    (hl:Computable l) (hr:Computable r) (P:Poly)
    (hu:∀ i,Computable fun x=>u x i) (hd:Computable d) :
    Computable fun x=>step T (l x) (r x) P (u x) (d x):=by
  have hn:=numAC.comp hd
  apply Primrec.or.to_comp.comp
  · apply Primrec.not.to_comp.comp
    apply everyC
    exact fun i=>T.integralC.comp hl (mulAC.comp hn (hu i))
  exact T.integralC.comp hl (mulAC.comp (mulAC.comp (powAC.comp hn (const _))
    ((impl_exists P).choose_spec.1 u hu)) (T.invC.comp hl (numAC.comp (modulusC.comp hr))))
lemma checkC {l:X→A} {r:X→ℕ} {u:X→Addr→A} (hl:Computable l)
    (hr:Computable r) (P:Poly) (hu:∀ i,Computable fun x=>u x i) :
    Computable fun x=>check T (l x) (r x) P (u x):=by
  have g:Computable₂ (fun x d=>step T (l x) (r x) P (u x) d) :=
    (stepC T (hl.comp fst) (hr.comp fst) P (u:=fun t:X×ℕ=>u t.1)
      (fun i=>(hu i).comp fst) snd).to₂
  exact allC (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp hr)) g
lemma check_spec {F:Type} [Field F] [NumberField F] (a:F) {l:A} (h:valid a l)
    (r:ℕ) (P:Poly) (u:Addr→A) :
    check T l r P u=true↔probe r P (val a ∘ u):=by
  have he:val a (evalC P u)=_:=(impl_exists P).choose_spec.2 a u
  simp only [check,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,step,Bool.or_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,every_iff,T.integral_iff a h,val_mulA,
    T.inv_spec a h,val_powA,numVal (T.models a h),he,Test,probe,Function.comp_apply,
    div_eq_mul_inv,imp_iff_not_or]
end Code
end Witness
end
end PRank
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tensor
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Filter Topology
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
open Set hiding pair_comm
variable (s:Site w B) {A D:Set ℕ} {e:ℕ ↪ ℕ}
lemma fixed_samples (he:EqOn e id A)
    (c:V→Chamber) (hc:∀ v,(c v).On A) :
    ∃ q:ℕ→Query V,
      Tendsto (fun n=>s.meter.eval ∘ readdr e (question (q n))) atTop
      (𝓝 (s.meter.eval ∘ c)):=by
  choose Q lim using fun v=>Chamber.sample_approx s.meter e (c v)
  refine ⟨fun n v=>Q v n,tendsto_pi_nhds.mpr fun v => ?_⟩
  have h:=lim v
  rw [(hc v).rename_eq he] at h
  exact h
lemma term_approx (he:EqOn e id A)
    {x:s.X} (hx:s.Term A x):x∈closure (range (Test.eval s e)):=by
  induction hx with
  | atom c hc =>
    obtain ⟨q,lim⟩:=fixed_samples s he c hc
    refine isClosed_closure.mem_of_tendsto ((s.price_continuous.tendsto _).comp lim)
      (.of_forall fun n=>subset_closure ⟨.atom (q n), ?_⟩)
    rw [Test.eval];rfl
  | zero=>exact subset_closure ⟨.zero,by rw [Test.eval]⟩
  | shift _ a ih =>
    refine map_mem_closure₂ continuous_shift ih (Rat.denseRange_cast a) ?_
    rintro _ ⟨x,rfl⟩ _ ⟨q,rfl⟩
    exact ⟨.lift x q,by rw [Test.eval]⟩
  | dil _ a ih =>
    refine map_mem_closure₂ continuous_dil (Rat.denseRange_cast a) ih ?_
    rintro _ ⟨q,rfl⟩ _ ⟨x,rfl⟩
    exact ⟨.stretch x q,by rw [Test.eval]⟩
  | sup _ _ ih ik =>
    refine map_mem_closure₂ continuous_sup ih ik ?_
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨.join x y,by rw [Test.eval]⟩
  | inf _ _ ih ik =>
    refine map_mem_closure₂ continuous_inf ih ik ?_
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨.meet x y,by rw [Test.eval]⟩
omit [FlagTheory.{1}] in
lemma embedding_fix (ha:A.Finite) (hd:D.Finite) (h:Disjoint A D) :
    ∃ e:ℕ ↪ ℕ,EqOn e id A∧D ⊆ (range e)ᶜ:=by
  classical
  obtain ⟨f,hf⟩:=embedding_into (ha.union hd).infinite_compl
  let g i:=if i∈A then i else f i
  have inj:Function.Injective g:=by
    intro i j eq
    unfold g at eq
    split at eq <;> split at eq
    · exact eq
    · subst i
      exact (hf ⟨j,rfl⟩ (Or.inl ‹_›)).elim
    · subst j
      exact (hf ⟨i,rfl⟩ (Or.inl ‹_›)).elim
    · exact f.injective eq
  refine ⟨⟨g,inj⟩,fun i hi=>ite_eq_left hi, ?_⟩
  rintro _ hj ⟨i,rfl⟩
  change g i∈D at hj
  unfold g at hj
  split at hj
  · exact disjoint_left.mp h ‹_› hj
  · exact hf ⟨i,rfl⟩ (Or.inr hj)
end OAI.NumberTheory.RFS.Tensor
end
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
variable {a x y z w:ℝ}
namespace Close
lemma coarse (h:Close a x y) (ha:a≤1/2) :
    y/2≤x∧x≤2*y:=by
  have:=(h.down.widen ha).lower
  have:=(h.up.widen ha).lower
  constructor <;> linarith
lemma div_left (h:Close a x y) (hz:0≤z):Close a (z/x) (z/y):=by
  simp only [div_eq_mul_inv]
  exact h.inv.mul_left hz
lemma div_right (h:Close a x y) (hz:0≤z):Close a (x/z) (y/z):=by
  simp only [div_eq_mul_inv]
  exact h.mul_right (inv_nonneg.mpr hz)
lemma floor (hx:0≤x) (ha:a≤1) (h:1≤a/2*x):Close a (⌊x⌋₊ : ℝ) x:=by
  apply of_abs hx (by nlinarith) ha
  (simp only [abs_le,abs_lt] at *; constructor <;> linarith [Nat.floor_le hx,Nat.sub_one_lt_floor x])
lemma ceil (hx:0≤x) (ha:a≤1) (h:1≤a/2*x):Close a (⌈x⌉₊ : ℝ) x:=by
  apply of_abs hx (by nlinarith) ha
  (simp only [abs_le,abs_lt] at *; constructor <;> linarith [Nat.le_ceil x,Nat.ceil_lt_add_one hx])
end Close
def factor2 (x y:ℝ):Prop:=y/2≤x∧x≤2*y
end OAI.NumberTheory.EllipticRank.Housing
end
