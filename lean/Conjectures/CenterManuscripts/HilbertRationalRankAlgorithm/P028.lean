import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase09
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGMass
import Conjectures.Bsd.ClosureOaiPort02.OAI_Algebra_Order_MultiplicationBounds
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_Geo_Prism
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P008
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P011
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P021
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P026
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P027
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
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
namespace OAI.NumberTheory.RFS.Jets.FF
open OAI.NumberTheory.RankCircuits.EC Filter Divisor
variable {E:Geo} {f g:FF E} {P:Pt} {c:ℂ}
variable {D D':Divisor}
def HasDiv (f:FF E) (D:Divisor):Prop :=
  ∀ P,f.Jump P (D P)
lemma HasDiv.ne (h:f.HasDiv D):f≠0:=(h 0).ne
lemma HasDiv.unique (h:f.HasDiv D) (h':f.HasDiv D'):D=D' :=
  Finsupp.ext fun P=>(h P).unique (h' P)
lemma HasDiv.mul (h:f.HasDiv D) (k:g.HasDiv D') :
    (f*g).HasDiv (D+D') :=
  fun P=>(h P).mul (k P)
lemma HasDiv.div (h:f.HasDiv D) (k:g.HasDiv D') :
    (f/g).HasDiv (D-D') :=
  fun P=>(h P).div (k P)
lemma HasDiv.inv (h:f.HasDiv D):f⁻¹.HasDiv (-D):=fun P=>(h P).inv
lemma HasDiv.smul (h:f.HasDiv D) (hc:c≠0):(c•f).HasDiv D :=
  fun P=>(h P).smul hc
lemma HasDiv.pow (h:f.HasDiv D) (n:ℕ):(f^n).HasDiv (n•D) :=
  fun P=>((h P).pow n).congr (by simp)
section Ratio
variable {d:ℤ} {z:Z} {n m:Z→ℂ}
set_option maxHeartbeats 330000 in
lemma ratio_ord (hn:E.T.Sec d z n) (hm:E.T.Sec d z m)
    (h:∀ᶠ x in generic,f.eval (pr x)=n x/m x) (x) :
    f.ord (pr x)=meromorphicOrderAt (E.T.trace d z n x) 0 -
                   meromorphicOrderAt (E.T.trace d z m x) 0:=by
  rw [ord,meromorphicOrderAt_congr (trace_ratio f.germ_eval h d z x)]
  have hn':MeromorphicAt (E.T.trace d z n x) 0:=(hn.hol x).ana.meromorphicAt
  have hm':MeromorphicAt (E.T.trace d z m x) 0:=(hm.hol x).ana.meromorphicAt
  exact fun_meromorphicOrderAt_div hn' hm'
lemma ratio_hasDiv (hn:Realizes E d z n D) (hm:Realizes E d z m D')
    (h:∀ᶠ x in generic,f.eval (pr x)=n x/m x) :
    f.HasDiv (D - D'):=by
  intro P
  rw [Jump, ← pr_up P,ratio_ord hn.sec hm.sec h,hn.order,hm.order,
    Finsupp.sub_apply]
  rfl
lemma exists_ratio (hn:E.T.Sec d z n) (hm:E.T.Sec d z m) (hne:m≠0) :
    ∃ f:FF E, ∀ᶠ x in generic,f.eval (pr x)=n x/m x:=by
  let s:={P:Pt | m P.up≠0}
  have hs:s∈cofinite:=up_generic.eventually (hm.generic_ne hne)
  let u:=fun P:Pt=>n P.up/m P.up
  have e (x):u (pr x)=n x/m x:=by
    simpa [u] using (hn.per.div hm.per).congr (pr_up (pr x))
  have hu:E.T.Ell s u:=by
    apply Theta.ell_of_sections hn hm
    intro x hx
    have hx':=(hm.per.zero_iff (pr_up (pr x))).not.mp hx
    exact ⟨hx',((eq_div_iff hx').mp (e x)).symm⟩
  refine ⟨ofEll hs hu, ?_⟩
  filter_upwards [show pr ⁻¹' s∈generic from preimage_mem_comap hs] with x hx
  exact (eval_ell hs hu (germ_ofEll hs hu) hx).2.trans (e x)
end Ratio
lemma principal (hne:f≠0) :
    ∃ D,f.HasDiv D∧degree D=0∧abelSum D=0:=by
  obtain ⟨s,hs,u,hu,h⟩:=f.rep_exists
  obtain ⟨d,z,n,m,hn,hm,hv⟩:=hu.sections
  have hgeneric:∀ᶠ x in generic,f.eval (pr x)=n x/m x:=by
    filter_upwards [show pr ⁻¹' s∈generic from preimage_mem_comap hs] with x hx
    rw [(eval_ell hs hu h hx).2]
    exact (eq_div_iff (hv x hx).1).mpr (hv x hx).2.symm
  have:Tendsto pr generic cofinite:=tendsto_comap
  obtain ⟨x,hx,hx'⟩:=(hgeneric.and (this.eventually (generic_ne hne))).exists
  rw [hx,div_ne_zero_iff] at hx'
  obtain ⟨D,hD⟩:=Realizes.of_sec hn (fun k=>hx'.1 (congrFun k x))
  obtain ⟨D',hD'⟩:=Realizes.of_sec hm (fun k=>hx'.2 (congrFun k x))
  exact ⟨_,ratio_hasDiv hD hD' hgeneric,by simp [hD.deg,hD'.deg],
    by simp [hD.abel,hD'.abel]⟩
lemma exists_div (hne:f≠0):∃ D,f.HasDiv D :=
  (principal hne).imp fun _=>And.left
lemma HasDiv.deg (h:f.HasDiv D):degree D=0:=by
  obtain ⟨_,hd,h',-⟩:=principal h.ne
  rwa [h.unique hd]
lemma HasDiv.abel (h:f.HasDiv D):abelSum D=0:=by
  obtain ⟨_,hd,-,h'⟩:=principal h.ne
  rwa [h.unique hd]
lemma eq_zero_of_regular (h:∀ Q,f.Reg Q) (hp:f.Van P 1):f=0:=by
  by_contra ne
  obtain ⟨D,hd⟩:=exists_div ne
  have hD:0≤D:=fun Q=>(hd Q).van_iff.mp (h Q)
  obtain rfl:=zero_of_degree hD hd.deg.le
  have:=(hd P).van_iff.mp hp
  simp at this
lemma eq_constant (h:∀ Q,f.Reg Q) (P):f=constant (f.eval P) :=
  sub_eq_zero.mp (eq_zero_of_regular (fun Q=>(h Q).sub (reg_constant ..)) (h P).peel)
lemma HasDiv.proportional (h:f.HasDiv D) (k:g.HasDiv D) :
    ∃ c:ℂ,c≠0∧f=c•g:=by
  have r:=h.div k
  rw [sub_self] at r
  refine ⟨_,(r 0).eval_ne, ?_⟩
  rw [smul_def, ← eq_constant (fun Q=>(r Q).reg),div_mul_cancel₀ _ k.ne]
lemma HasDiv.normalized (h:f.HasDiv D) (k:g.HasDiv D) (hp:D P=0)
    (he:f.eval P=g.eval P):f=g:=by
  obtain ⟨c,hc,rfl⟩:=h.proportional k
  rw [eval_smul,mul_eq_right₀ ((k P).congr hp).eval_ne] at he
  rw [he,one_smul]
lemma principal_exists_green (E:Geo) (hd:degree D=0) (ha:abelSum D=0) :
    ∃ f:FF E,f.HasDiv D ∧ ∀ w:World, ∃ c:ℝ,0<c ∧
      ∀ P,D P=0→w.v (f.eval P)=c*Divisor.green E w D P:=by
  let z := -(abelSum D⁺).up
  have hdeg:degree D⁺ = degree D⁻ := by
    rw [← sub_eq_zero, ← map_sub,posPart_sub_negPart,hd]
  have hab:abelSum D⁺ = abelSum D⁻ := by
    rw [← sub_eq_zero, ← map_sub,posPart_sub_negPart,ha]
  obtain ⟨n,hn⟩:=Realizes.exists_sec E _ (posPart_nonneg D) z (by simp [z])
  obtain ⟨m,hm⟩:=Realizes.exists_sec E _ (negPart_nonneg D) z (by simp [z,hab])
  rw [← hdeg] at hm
  obtain ⟨f,h⟩:=exists_ratio hn.sec hm.sec hm.ne
  refine ⟨f,by simpa using ratio_hasDiv hn hm h, ?_⟩
  intro w
  obtain ⟨a,ha,ea⟩:=hn.norm w
  obtain ⟨b,hb,eb⟩:=hm.norm w
  refine ⟨_,div_pos ha hb, ?_⟩
  intro P hp
  have hx:n P.up≠0:=(hn.ne_iff _).mpr (by simp [hp])
  have hy:m P.up≠0:=(hm.ne_iff _).mpr (by simp [hp])
  rw [← pr_up P,(eval_ratio f.germ_eval hn.sec hm.sec h hy).2,map_div₀,
    ← div_div_div_cancel_right₀ (E.weight_pos w (degree D⁺) z P.up).ne',
    ea _ hx,eb _ hy,mul_div_mul_comm, ← green_sub,posPart_sub_negPart]
lemma principal_exists (E:Geo) (hd:degree D=0) (ha:abelSum D=0) :
    ∃ f:FF E,f.HasDiv D :=
  (principal_exists_green E hd ha).imp fun _=>And.left
lemma normalized_exists (E:Geo) (hd:degree D=0) (ha:abelSum D=0)
    (hp:D P=0) :
    ∃ f:FF E,f.HasDiv D∧f.eval P=1:=by
  obtain ⟨f,h⟩:=principal_exists E hd ha
  have:=((h P).congr hp).eval_ne
  exact ⟨_,h.smul (inv_ne_zero this),by rw [eval_smul,inv_mul_cancel₀ this]⟩
lemma HasDiv.green_eq (h:f.HasDiv D) (w:World) :
    ∃ c:ℝ,0<c ∧ ∀ P,D P=0→w.v (f.eval P)=c*Divisor.green E w D P:=by
  obtain ⟨g,k,hg⟩:=principal_exists_green E h.deg h.abel
  obtain ⟨a,ha,ea⟩:=hg w
  obtain ⟨c,hc,rfl⟩:=h.proportional k
  exact ⟨_,mul_pos (w.v.pos hc) ha,
    fun P hp=>by rw [eval_smul,map_mul,ea P hp,mul_assoc]⟩
end OAI.NumberTheory.RFS.Jets.FF
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets.FF
open OAI.NumberTheory.RankCircuits.EC Divisor Filter Module Function
variable {E:Geo} {f g:FF E} {D D':Divisor} {P:Pt}
def Fits (f:FF E) (D:Divisor):Prop:=∀ P,f.Van P (-D P)
lemma fits_zero (D):(0:FF E).Fits D:=fun _=>van_zero ..
lemma Fits.add (h:f.Fits D) (k:g.Fits D):(f+g).Fits D :=
  fun P=>(h P).add (k P)
lemma Fits.sub (h:f.Fits D) (k:g.Fits D):(f-g).Fits D :=
  fun P=>(h P).sub (k P)
lemma Fits.smul (h:f.Fits D) (c:ℂ):(c•f).Fits D :=
  fun P=>(h P).smul c
lemma Fits.mul (h:f.Fits D) (k:g.Fits D'):(f*g).Fits (D+D') :=
  fun P=>((h P).mul (k P)).mono (by rw [Finsupp.add_apply];omega)
lemma Fits.pow (h:f.Fits D) (n:ℕ):(f^n).Fits (n•D) :=
  fun P=>((h P).pow n).mono (by simp)
lemma Fits.mono (h:f.Fits D) (le:D≤D'):f.Fits D' :=
  fun P=>(h P).mono (neg_le_neg (le P))
lemma Fits.reg (h:f.Fits D) (hp:D P=0):f.Reg P :=
  (h P).reg (by omega)
lemma HasDiv.fits (h:f.HasDiv D):f.Fits (-D):=fun P=>by simpa using (h P).van
lemma HasDiv.fits_iff (h:f.HasDiv D):f.Fits D' ↔ -D'≤D :=
  forall_congr' fun P=>(h P).van_iff
lemma Fits.hasDiv (h:f.Fits D) (hne:f≠0) (hd:degree D≤0):f.HasDiv (-D):=by
  obtain ⟨d,k⟩:=exists_div hne
  rwa [eq_of_degree (k.fits_iff.mp h) (by rw [k.deg,map_neg];omega)]
lemma Fits.zero_of_degree (h:f.Fits D) (hd:degree D<0):f=0:=by
  by_contra ne
  have:=(h.hasDiv ne hd.le).deg
  rw [map_neg] at this
  omega
lemma Fits.zero_of_abel (h:f.Fits D) (hd:degree D≤0) (ha:abelSum D≠0):f=0:=by
  by_contra ne
  exact ha (by simpa using (h.hasDiv ne hd).abel)
lemma fits_jump_exists (E:Geo) (P) (hd:0<degree D)
    (ha:degree D=1→abelSum D≠P) :
    ∃ f:FF E,f.Fits D∧f.Jump P (-D P):=by
  obtain ⟨D',he,hdeg,hab,hp⟩:∃ D',0≤D'∧degree D'=degree D ∧
      abelSum D'=abelSum D∧D' P=0:=by
    by_cases h:degree D=1
    · exact ⟨atom (abelSum D),atom_nonneg _,by simp [h],by simp,atom_ne (Ne.symm (ha h))⟩
    let n:=(degree D - 2).toNat
    obtain ⟨Q,hQ⟩:=exists_ne P
    let S:=abelSum D - n•Q
    obtain ⟨R,hR,hR'⟩:=((eventually_cofinite_ne P).and (eventually_cofinite_ne (S-P))).exists
    refine ⟨n•atom Q+atom R+atom (S-R),add_nonneg (add_nonneg
      (nsmul_nonneg (atom_nonneg _) _) (atom_nonneg _)) (atom_nonneg _), ?_, ?_, ?_⟩
    · simp;omega
    · simp only [map_add,map_nsmul,abelSum_atom,S];abel
    · simp [atom_ne hQ.symm,atom_ne hR.symm,atom_ne (show P≠S-R by
        intro e;exact hR' (by rw [e];abel))]
  obtain ⟨f,k⟩:=principal_exists E (D:=D'-D) (by simp [hdeg]) (by simp [hab])
  exact ⟨f,k.fits_iff.mpr (by simpa using he),(k P).congr (by simp [hp])⟩
lemma fits_sub_atom :
    f.Fits (D - atom P)↔f.Fits D∧f.Van P (-D P+1):=by
  constructor
  · intro h
    exact ⟨h.mono (sub_le_self _ (atom_nonneg _)),
      (h P).mono (by rw [Finsupp.sub_apply,atom_self];omega)⟩
  · rintro ⟨h,hp⟩ Q
    rw [Finsupp.sub_apply]
    by_cases he:Q=P
    · subst Q;exact hp.mono (by rw [atom_self];omega)
    rw [atom_ne he,sub_zero]
    exact h Q
def space (E:Geo) (D:Divisor):Submodule ℂ (FF E):={
  carrier:={f | f.Fits D}
  zero_mem':=fits_zero D
  , add_mem':=Fits.add
  smul_mem' c _ h:=Fits.smul h c
}
lemma mem_space:f∈space E D↔f.Fits D:=Iff.rfl
lemma space_fits (f:space E D):f.val.Fits D:=f.property
lemma space_mono (le:D≤D'):space E D ≤ space E D' :=
  fun _ h=>Fits.mono h le
lemma space_step (hf:f.Fits D) (hp:f.Jump P (-D P)) :
    Nonempty ((ℂ×space E (D - atom P)) ≃ₗ[ℂ] space E D):=by
  let L:(ℂ×space E (D - atom P)) →ₗ[ℂ] space E D :=
    { toFun:=fun x=>⟨x.2.val+x.1•f,
        (fits_sub_atom.mp (space_fits x.2)).1.add (hf.smul x.1)⟩
      map_add':=by intros;ext;simp [add_smul];abel
      map_smul':=by intros;ext;simp [smul_add,mul_smul] }
  refine ⟨LinearEquiv.ofBijective L ⟨(injective_iff_map_eq_zero L).mpr ?_, ?_⟩⟩
  · rintro ⟨c,g⟩ h
    have he:g.val+c•f=0:=congrArg Subtype.val h
    have hc:c=0:=by
      by_contra ne
      apply (hp.smul ne).not_succ
      rw [eq_neg_of_add_eq_zero_right he]
      exact (fits_sub_atom.mp (space_fits g)).2.neg
    subst c
    exact Prod.ext rfl (Subtype.ext (by simpa using he))
  · intro g
    let c:=(g.val/f).eval P
    have hg:=space_fits g
    refine ⟨(c,⟨g.val - c•f,fits_sub_atom.mpr
      ⟨hg.sub (hf.smul c),(hg P).cancel_jump hp⟩⟩),Subtype.ext ?_⟩
    exact sub_add_cancel ..
lemma rr_aux (E:Geo) (D:Divisor) (hd:0≤degree D)
    (ha:degree D=0→abelSum D≠0) :
    FiniteDimensional ℂ (space E D)∧finrank ℂ (space E D)=(degree D).toNat:=by
  induction eqn:(degree D).toNat generalizing D with
  | zero =>
    have hd0:degree D=0:=by omega
    have:space E D = ⊥ :=
      eq_bot_iff.mpr fun _ h=>Fits.zero_of_abel h hd0.le (ha hd0)
    rw [this];exact ⟨inferInstance,by simp⟩
  | succ n ih =>
    obtain ⟨P,hP⟩:=exists_ne (abelSum D)
    obtain ⟨f,hf,hp⟩:=fits_jump_exists E P (D:=D) (by omega) (fun _=>hP.symm)
    obtain ⟨e⟩:=space_step hf hp
    have:degree (D - atom P)=n:=by simp;omega
    obtain ⟨hfin,hr⟩:=ih (D - atom P) (by omega)
      (fun _=>by simp [sub_ne_zero,hP.symm]) (by omega)
    refine ⟨FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective, ?_⟩
    rw [← e.finrank_eq,finrank_prod,finrank_self,hr]
    omega
lemma rr (E:Geo) (hd:0<degree D) :
    finrank ℂ (space E D)=(degree D).toNat :=
  (rr_aux E D hd.le (by intro h;omega)).2
instance (E:Geo) (D:Divisor):FiniteDimensional ℂ (space E D):=by
  let D':=D⁺ + atom 0
  have hd:0<degree D':=by
    have:=degree_nonneg (posPart_nonneg D)
    simp [D'];omega
  have:=(rr_aux E D' hd.le (fun h=>by omega)).1
  have le:space E D ≤ space E D' :=
    space_mono ((le_posPart D).trans (le_add_of_nonneg_right (atom_nonneg _)))
  exact FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
lemma degree_le_finrank (E:Geo) (D:Divisor):degree D≤finrank ℂ (space E D):=by
  by_cases hd:0<degree D
  · rw [rr E hd];omega
  omega
end OAI.NumberTheory.RFS.Jets.FF
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets.FF
open OAI.NumberTheory.RankCircuits.EC Filter Divisor
variable {E:Geo} {P Q:Pt}
def x (E:Geo):FF E :=
  ofEll (eventually_cofinite_ne 0) (E.T.ell_x (fun _ h=>h))
def y (E:Geo):FF E :=
  ofEll (eventually_cofinite_ne 0) (E.T.ell_y (fun _ h=>h))
lemma x_regular (h:P≠0):(x E).Reg P∧(x E).eval P=E.T.x P :=
  eval_ell (eventually_cofinite_ne 0) (E.T.ell_x (fun _ h=>h)) rfl h
lemma y_regular (h:P≠0):(y E).Reg P∧(y E).eval P=E.T.y P :=
  eval_ell (eventually_cofinite_ne 0) (E.T.ell_y (fun _ h=>h)) rfl h
lemma reg_x (h:P≠0):(x E).Reg P:=(x_regular h).1
lemma reg_y (h:P≠0):(y E).Reg P:=(y_regular h).1
lemma realizes_sigma (E:Geo):Realizes E 1 0 E.T.sigma (atom 0):=by
  simpa [show E.T.psi 0=E.T.sigma from funext fun _=>by simp] using Realizes.psi E 0
lemma realizes_sigma_pow (E:Geo) (n:ℕ) :
    Realizes E n 0 (fun z=>E.T.sigma z^n) (n•atom 0):=by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,pow_zero,zero_smul]
    exact Realizes.degree_zero (E.T.sec_const 1) (fun h=>one_ne_zero (congrFun h 0))
  | succ n ih =>
    simpa [pow_succ,succ_nsmul] using ih.mul (realizes_sigma E)
lemma jump_sigma_frac (n:ℕ) {m:Z→ℂ} (hm:E.T.Sec n 0 m) (h0:m 0≠0)
    {f:FF E} (hf:∀ z,pr z≠0→m z=E.T.sigma z^n*f.eval (pr z)) :
    f.Jump 0 (-n):=by
  have hs:=realizes_sigma_pow E n
  have he:∀ᶠ z in generic,f.eval (pr z)=m z/E.T.sigma z^n:=by
    filter_upwards [OAI.NumberTheory.RankCircuits.EC.generic_ne 0] with z hz
    rw [hf z hz];simp [hz]
  rw [Jump, ← map_zero pr,ratio_ord hm hs.sec he,
    (Realizes.order_zero_iff hm 0).mpr h0,hs.order]
  simp
lemma jump_x (E:Geo):(x E).Jump 0 (-2) :=
  jump_sigma_frac 2 E.T.sec_X (by simp)
    (fun z hz=>by rw [E.T.X_of_ne hz,(x_regular hz).2])
lemma jump_y (E:Geo):(y E).Jump 0 (-3) :=
  jump_sigma_frac 3 E.T.sec_Y (by simp)
    (fun z hz=>by rw [E.T.Y_of_ne hz,(y_regular hz).2])
@[simp] lemma eval_x (E:Geo) (P):(x E).eval P=E.T.x P:=by
  by_cases h:P=0
  · rw [h,eval_pole (mt (jump_x E).van_iff.mp (by decide)),E.T.x_zero]
  exact (x_regular h).2
@[simp] lemma eval_y (E:Geo) (P):(y E).eval P=E.T.y P:=by
  by_cases h:P=0
  · rw [h,eval_pole (mt (jump_y E).van_iff.mp (by decide)),E.T.y_zero]
  exact (y_regular h).2
@[simp] lemma reflect_x (E:Geo):reflect (x E)=x E:=by apply ext_eval;simp
@[simp] lemma reflect_y (E:Geo):reflect (y E) = -y E:=by apply ext_eval;simp
lemma fits_atom {f:FF E} {n:ℕ} (hp:f.Van P (-n))
    (h:∀ Q,Q≠P→f.Reg Q):f.Fits (n•atom P):=by
  intro Q
  by_cases he:Q=P
  · simpa [he] using hp
  exact (h Q he).mono (by simp [he])
lemma fits_x (E:Geo):(x E).Fits ((2:ℕ)•atom 0) :=
  fits_atom (jump_x E).van (fun _=>reg_x)
lemma jump_dx (E:Geo) (h:P+P≠0) :
    (x E - constant (E.T.x P)).Jump P 1:=by
  have hp:P≠0:=by rintro rfl;simp at h
  let f:=x E - constant (E.T.x P)
  have h0:f.Jump 0 (-2):=by
    unfold f
    rw [sub_eq_add_neg]
    exact (jump_x E).add ((reg_constant ..).neg.mono (by decide))
  have hf:=fits_atom (n:=2) h0.van (fun Q hQ=>(reg_x hQ).sub (reg_constant ..))
  have hv:f.Van P 1:=by simpa [f] using (reg_x (E:=E) hp).peel
  apply hv.jump_of_not
  intro hbad
  have hk:f.Fits ((2:ℕ)•atom 0 - atom P - atom P):=by
    rw [fits_sub_atom,fits_sub_atom]
    exact ⟨⟨hf,by simpa [hp]⟩,by simpa [hp]⟩
  exact h0.ne (hk.zero_of_abel (by simp) (by
    simp;rwa [sub_eq_add_neg, ← neg_add,neg_eq_zero]))
def u (E:Geo):FF E:=x E/y E
lemma jump_u (E:Geo):(u E).Jump 0 1 :=
  (jump_x E).div (jump_y E)
lemma reg_u (E:Geo):(u E).Reg 0:=(jump_u E).van.reg (by decide)
@[simp] lemma reflect_u (E:Geo):reflect (u E) = -u E:=by
  simp [u,div_neg]
def param (E:Geo) (P):=shift (-P) (u E)
lemma jump_param (E:Geo) (P):(param E P).Jump P 1:=by simp [param,jump_u]
@[simp] lemma param_zero (E:Geo):param E 0=u E:=by simp [param]
@[simp] lemma shift_param (E:Geo) (P Q):shift Q (param E P)=param E (P-Q):=by
  simp [param,shift_shift,sub_eq_add_neg]
def pole (E:Geo):ℕ→FF E
  | 0=>1
  | 1=>(u E)⁻¹
  | n+2=>x E*pole E n
lemma pole_two (E:Geo):pole E 2=x E:=by rw [pole,pole,mul_one]
lemma pole_three (E:Geo):pole E 3=y E:=by
  rw [pole,pole,u,inv_div,mul_div_cancel₀ _ (jump_x E).ne]
lemma jump_pole (E:Geo) (n):(pole E n).Jump 0 (-n:ℤ):=by
  induction n using Nat.twoStepInduction with
  | zero=>simpa [pole] using (jump_one (E:=E) 0)
  | one=>rw [pole];exact (jump_u E).inv
  | more n ih _=>rw [pole];exact ((jump_x E).mul ih).congr (by omega)
lemma reg_pole (E:Geo) {n} (hn:2≤n) (hp:P≠0):(pole E n).Reg P:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le' hn
  clear hn
  induction n using Nat.twoStepInduction with
  | zero=>rw [pole_two];exact reg_x hp
  | one=>rw [pole_three];exact reg_y hp
  | more n ih _=>rw [pole];exact (reg_x hp).times ih
lemma pole_ratio (E:Geo) (n) :
    pole E (n+1)=(u E)⁻¹*pole E n ∨
    pole E (n+1)=(x E*u E)*pole E n:=by
  induction n using Nat.twoStepInduction with
  | zero=>left;simp [pole]
  | one=>right;rw [pole_two,pole,mul_inv_cancel_right₀ (jump_u E).ne]
  | more n ih _ =>
    rw [show n+2+1=n+1+2 by omega,pole,show pole E (n+2)=x E*pole E n by rw [pole]]
    rcases ih with h | h
    · left;rw [h];ring
    · right;rw [h];ring
lemma fits_simple_eq_constant {f:FF E} (hf:f.Fits (atom P)) (Q) :
    f=constant (f.eval Q):=by
  obtain ⟨R,hR⟩:=exists_ne P
  have hreg:=hf.reg (atom_ne hR)
  let c:=f.eval R
  have hc:(constant (E:=E) c).Fits (atom P) :=
    fun T=>(reg_constant ..).mono (neg_nonpos.mpr (atom_nonneg P T))
  have h:(f - constant c).Fits (atom P - atom R) :=
    fits_sub_atom.mpr ⟨hf.sub hc,by simpa [hR,c] using hreg.peel⟩
  have he:=sub_eq_zero.mp (h.zero_of_abel (by simp) (by simp [sub_ne_zero,hR.symm]))
  rw [he,eval_constant]
section Generation
variable {f g:FF E} {a:Pt} {S:FF E→Prop}
variable (hc:∀ c:ℂ,S (constant c))
variable (hx:S (shift a (x E))) (hy:S (shift a (y E)))
variable (hadd:∀ f g,S f→S g→S (f+g)) (hmul:∀ f g,S f→S g→S (f*g))
include hc hx hy hadd hmul
lemma gen_pole (n:ℕ) (hf:f.Fits (n•atom (-a))):S f:=by
  have hpole (m):S (shift a (pole E (m+2))):=by
    induction m using Nat.twoStepInduction with
    | zero=>rw [pole_two];exact hx
    | one=>rw [pole_three];exact hy
    | more m ih _=>rw [pole,map_mul];exact hmul _ _ hx ih
  induction n generalizing f with
  | zero =>
    have he:=hf.mono (show _≤atom (-a) by simpa using atom_nonneg (-a))
    rw [fits_simple_eq_constant he 0]
    exact hc _
  | succ n ih =>
    cases n with
    | zero =>
      simp at hf
      rw [fits_simple_eq_constant hf 0]
      exact hc _
    | succ n =>
      let g:=shift a (pole E (n+2))
      let c:=(f/g).eval (-a)
      have hj:g.Jump (-a) (-((n+2)•atom (-a)) (-a)):=by
        simpa [g] using jump_pole E (n+2)
      have hg:g.Fits ((n+2)•atom (-a)):=by
        intro Q
        by_cases hQ:Q = -a
        · subst Q;exact hj.van
        have hr:g.Reg Q:=(reg_shift ..).mpr
          (reg_pole E (by omega) (by rwa [Ne, ← eq_neg_iff_add_eq_zero]))
        exact hr.mono (by simp [hQ])
      have hk:(f - c•g).Fits ((n+2)•atom (-a) - atom (-a)):=by
        rw [fits_sub_atom]
        exact ⟨hf.sub (hg.smul c),(hf _).cancel_jump hj⟩
      rw [show (n+2)•atom (-a)=(n+1)•atom (-a)+atom (-a) from succ_nsmul .., add_sub_cancel_right] at hk
      simpa using hadd _ _ (ih hk) (show S (c•g) by
        rw [smul_def];exact hmul _ _ (hc _) (hpole n))
lemma gen_regular (hne:P+a≠0)
    (hdiv:∀ f g,S f→S g → g.Jump P 0→S (f/g))
    (hf:f.Reg P):S f:=by
  by_cases hz:f=0
  · simpa [hz] using hc 0
  obtain ⟨D,hD⟩:=exists_div hz
  have hF:f.Fits D⁻ := hD.fits.mono (by intro Q;simp)
  let n:=(degree D⁻).toNat+2
  let A:=n•atom (-a)
  have hd:1<degree (A - D⁻):=by simp [A,n];omega
  obtain ⟨g,hg,hj⟩:=fits_jump_exists E P (D:=A - D⁻)
    (by omega) (by intro h;omega)
  have hj0:g.Jump P 0:=by
    have:=(hD P).van_iff.mp hf
    have hP:P ≠ -a:=by rwa [Ne,eq_neg_iff_add_eq_zero]
    exact hj.congr (by simp [A,hP,this])
  have hs:S g:=gen_pole hc hx hy hadd hmul n
    (hg.mono (sub_le_self _ (negPart_nonneg D)))
  have hs':S (f*g):=gen_pole hc hx hy hadd hmul n
    ((hF.mul hg).mono (by rw [add_sub_cancel]))
  simpa [hj0.ne] using hdiv _ _ hs' hs hj0
end Generation
end OAI.NumberTheory.RFS.Jets.FF
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets.FF
open OAI.NumberTheory.RankCircuits.EC Filter
variable {E:Geo} {f g:FF E} {P:Pt} (s:ℂ ≃+* ℂ)
lemma transport_exists (hf:f.Reg P) :
    ∃ g:FF E,(∀ᶠ Q in cofinite,g.eval (E.auto s Q)=s (f.eval Q)) ∧
      g.Reg (E.auto s P)∧g.eval (E.auto s P)=s (f.eval P):=by
  obtain ⟨a,ha⟩:∃ a,P+a≠0:=by
    obtain ⟨a,ha⟩:=exists_ne (-P)
    exact ⟨a,by rwa [add_comm,Ne, ← eq_neg_iff_add_eq_zero]⟩
  let L:=cofinite⊔pure P
  let S:=fun f:FF E=>∃ g:FF E, ∀ᶠ Q in L,
    f.Reg Q∧g.Reg (E.auto s Q)∧g.eval (E.auto s Q)=s (f.eval Q)
  suffices S f by
    obtain ⟨g,h⟩:=this
    rw [show L=cofinite⊔pure P from rfl,eventually_sup,eventually_pure] at h
    exact ⟨g,h.1.mono fun _ h=>h.2.2,h.2.2⟩
  have hh:∀ᶠ Q in L,Q+a≠0:=eventually_sup.mpr ⟨by
    simp [← eq_neg_iff_add_eq_zero],eventually_pure.mpr ha⟩
  refine gen_regular (S:=S) ?_ ?_ ?_ ?_ ?_ ha ?_ hf
  · intro c
    exact ⟨constant (s c), .of_forall fun Q=>⟨reg_constant .., reg_constant .., by simp⟩⟩
  · refine ⟨shift (E.auto s a) (x E), ?_⟩
    filter_upwards [hh] with Q hQ
    rw [reg_shift,reg_shift,eval_shift,eval_shift, ← map_add]
    exact ⟨reg_x hQ,reg_x (by simpa [-map_add]),by simp [-map_add,E.auto_x]⟩
  · refine ⟨shift (E.auto s a) (y E), ?_⟩
    filter_upwards [hh] with Q hQ
    rw [reg_shift,reg_shift,eval_shift,eval_shift, ← map_add]
    exact ⟨reg_y hQ,reg_y (by simpa [-map_add]),by simp [-map_add,E.auto_y]⟩
  · rintro f g ⟨f',hf⟩ ⟨g',hg⟩
    refine ⟨f'+g', ?_⟩
    filter_upwards [hf,hg] with Q h k
    exact ⟨h.1.add k.1,h.2.1.add k.2.1,
      by rw [eval_add h.1 k.1,eval_add h.2.1 k.2.1,h.2.2,k.2.2,map_add]⟩
  · rintro f g ⟨f',hf⟩ ⟨g',hg⟩
    refine ⟨f'*g', ?_⟩
    filter_upwards [hf,hg] with Q h k
    exact ⟨h.1.times k.1,h.2.1.times k.2.1,
      by rw [eval_mul h.1 k.1,eval_mul h.2.1 k.2.1,h.2.2,k.2.2,map_mul]⟩
  · rintro f g ⟨f',hf⟩ ⟨g',hg⟩ hj
    refine ⟨f'/g', ?_⟩
    have ne:∀ᶠ Q in L,g.eval Q≠0 :=
      eventually_sup.mpr ⟨generic_ne hj.ne,eventually_pure.mpr hj.eval_ne⟩
    filter_upwards [hf,hg,ne] with Q h k n
    have j:=jump_zero_iff.mpr n
    have j':g'.Jump (E.auto s Q) 0:=jump_zero_iff.mpr (by simpa [k.2.2])
    exact ⟨h.1.over j,h.2.1.over j',
      by rw [eval_div h.1 j,eval_div h.2.1 j',h.2.2,k.2.2,map_div₀]⟩
lemma exists_conj (E:Geo) :
    ∃ L:FF E →+* FF E,
      (∀ c,L (constant c)=constant (s c)) ∧
      (∀ f, ∀ᶠ P in cofinite,(L f).eval P=s (f.eval ((E.auto s).symm P))):=by
  have ht:=(E.auto s).symm.injective.tendsto_cofinite
  apply exists_induced ht
  intro f
  obtain ⟨P,hP⟩:=f.generic_reg.exists
  obtain ⟨g,h,-⟩:=transport_exists s hP
  exact ⟨g,(ht.eventually h).mono fun Q hQ=>by simpa using hQ⟩
def galois:FF E →+* FF E:=(exists_conj s E).choose
@[simp] lemma galois_constant (c) :
    galois s (constant (E:=E) c)=constant (s c) :=
  (exists_conj s E).choose_spec.1 c
lemma galois_spec (f:FF E) :
    ∀ᶠ P in cofinite,(galois s f).eval P=s (f.eval ((E.auto s).symm P)) :=
  (exists_conj s E).choose_spec.2 f
lemma galois_eq (h:∀ᶠ P in cofinite,g.eval (E.auto s P)=s (f.eval P)) :
    galois s f=g:=by
  apply ext
  filter_upwards [galois_spec s f,(E.auto s).symm.injective.tendsto_cofinite.eventually h] with P h k
  rw [h, ← k,AddEquiv.apply_symm_apply]
lemma galois_local (hf:f.Reg P) :
    (galois s f).Reg (E.auto s P)∧(galois s f).eval (E.auto s P)=s (f.eval P):=by
  obtain ⟨g,h,hg⟩:=transport_exists s hf
  rwa [galois_eq s h]
@[simp] lemma galois_smul (c:ℂ) (f:FF E) :
    galois s (c•f)=s c•galois s f:=by simp [smul_def]
@[simp] lemma eval_galois (f:FF E) (P) :
    (galois s f).eval (E.auto s P)=s (f.eval P):=by
  by_cases h:f.Reg P
  · exact (galois_local s h).2
  have:f⁻¹.Reg P:=by
    obtain ⟨n,hn⟩:=jump_exists (f:=f) (by rintro rfl;exact h (reg_zero _)) P
    have:=mt hn.van_iff.mpr h
    exact hn.inv.van.reg (by omega)
  simpa using (galois_local s this).2
@[simp] lemma galois_x:galois s (x E)=x E:=by
  apply galois_eq
  simp [E.auto_x]
@[simp] lemma galois_y:galois s (y E)=y E:=by
  apply galois_eq
  simp [E.auto_y]
lemma galois_shift (f:FF E) (P) :
    galois s (shift P f)=shift (E.auto s P) (galois s f):=by
  apply galois_eq
  exact .of_forall fun Q=>by rw [eval_shift,eval_shift, ← map_add,eval_galois]
lemma galois_pull (f:FF E) (d:ℕ) [NeZero d] :
    galois s (pull d f)=pull d (galois s f):=by
  apply galois_eq
  exact .of_forall fun Q=>by rw [eval_pull,eval_pull, ← map_nsmul,eval_galois]
@[simp] lemma galois_u:galois s (u E)=u E:=by simp [u]
@[simp] lemma galois_param (P) :
    galois s (param E P)=param E (E.auto s P):=by simp [param,galois_shift]
lemma jump_eval_div_iff (f:FF E) (P) (n:ℤ) :
    f.Jump P n↔(f/param E P^n).eval P≠0:=by
  rw [← jump_zero_iff]
  have h:(param E P^n).Jump P n :=
    ((jump_param E P).zpow n).congr (mul_one _)
  constructor
  · exact fun k=>(k.div h).congr (sub_self _)
  · intro k
    rw [← div_mul_cancel₀ f h.ne]
    exact (k.mul h).congr (zero_add _)
@[simp] lemma jump_galois (P n) (f:FF E) :
    (galois s f).Jump (E.auto s P) n↔f.Jump P n:=by
  rw [jump_eval_div_iff,jump_eval_div_iff, ← galois_param,
    ← map_zpow₀, ← map_div₀,eval_galois]
  simp
@[simp] lemma van_galois (P n) (f:FF E) :
    (galois s f).Van (E.auto s P) n↔f.Van P n:=by
  by_cases h:f=0
  · simp [h]
  obtain ⟨m,hj⟩:=jump_exists h P
  rw [((jump_galois s P m f).mpr hj).van_iff,hj.van_iff]
@[simp] lemma reg_galois (P) (f:FF E) :
    (galois s f).Reg (E.auto s P)↔f.Reg P:=van_galois ..
end OAI.NumberTheory.RFS.Jets.FF
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC FF Polynomial
variable {E:Geo} {P Q:Pt} {f g:FF E} {n:ℕ}
variable {R S:Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
lemma FF.algebraMap_eq:algebraMap ℂ (FF E)=constant:=rfl
lemma FF.poly_local (hf:f.Reg P) (p:ℂ[X]) :
    (aeval (⟨f,hf⟩:localRing E P) p).val=aeval f p :=
  (aeval_algHom_apply (localRing E P).val ..).symm
lemma FF.Van.poly (hf:f.Reg P) (p:ℂ[X]):(aeval f p).Reg P :=
  (poly_local hf p) ▸ (aeval (⟨f,hf⟩:localRing E P) p).property
structure Read (E:Geo) (P:Pt) (R:Type*) [CommRing R] [Algebra ℂ R] where
  get:FF E→R
  pole {f:FF E}:¬ f.Reg P → get f=0
  const (c):get (constant c)=algebraMap ℂ R c
  add {f g:FF E}:f.Reg P → g.Reg P → get (f+g)=get f+get g
  mul {f g:FF E}:f.Reg P → g.Reg P → get (f*g)=get f*get g
namespace Read
variable (A:Read E P R)
lemma ext {A B:Read E P R} (h:∀ f:FF E,f.Reg P→A.get f=B.get f):A=B:=by
  classical
  have e:A.get=B.get:=funext fun f =>
    if hf:f.Reg P then h f hf else (A.pole hf).trans (B.pole hf).symm
  cases A;cases B;congr
lemma get_eq {A B:Read E P R} (h:A=B) (f):A.get f=B.get f :=
  congrArg (·.get f) h
@[simp] lemma zero:A.get 0=0:=by simpa using A.const 0
@[simp] lemma one:A.get 1=1:=by simpa using A.const 1
def hom:localRing E P →ₐ[ℂ] R where
  toFun f:=A.get f.val
  map_mul' f g:=A.mul f.property g.property
  map_one':=A.one
  map_add' f g:=A.add f.property g.property
  map_zero':=A.zero
  commutes':=A.const
lemma sub (hf:f.Reg P) (hg:g.Reg P) :
    A.get (f - g)=A.get f - A.get g :=
  map_sub A.hom ⟨_,hf⟩ ⟨_,hg⟩
lemma smul (hf:f.Reg P) (c:ℂ) :
    A.get (c•f)=c•A.get f :=
  map_smul A.hom c ⟨_,hf⟩
lemma pow (hf:f.Reg P) (n:ℕ) :
    A.get (f^n)=A.get f^n:=map_pow A.hom ⟨_,hf⟩ n
lemma unit (hf:f.Jump P 0):IsUnit (A.get f) :=
  IsUnit.of_mul_eq_one (A.get f⁻¹) (by
    rw [← A.mul hf.reg (hf.inv.congr (by decide)).reg,mul_inv_cancel₀ hf.ne,A.one])
lemma poly (hf:f.Reg P) (p:ℂ[X]) :
    A.get (aeval f p)=aeval (A.get f) p:=by
  rw [← poly_local hf]
  exact (aeval_algHom_apply A.hom ..).symm
lemma sum {ι:Type*} {s:Finset ι} {f:ι→FF E}
    (hf:∀ i∈s,(f i).Reg P) :
    A.get (∑ i∈s,f i) = ∑ i∈s,A.get (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert a s h ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert h,Finset.sum_insert h,A.add hf.1 (van_sum hf.2),ih hf.2]
def post (φ:R →ₐ[ℂ] S):Read E P S where
  get f:=φ (A.get f)
  pole hf:=by rw [A.pole hf,map_zero]
  const c:=by rw [A.const,φ.commutes]
  add hf hg:=by rw [A.add hf hg,map_add]
  mul hf hg:=by rw [A.mul hf hg,map_mul]
@[simp] lemma post_get (φ:R →ₐ[ℂ] S) (f) :
    (A.post φ).get f=φ (A.get f):=rfl
def here (E:Geo) (P):Read E P ℂ where
  get f:=f.eval P
  pole:=eval_pole
  const c:=eval_constant P c
  add:=eval_add
  mul:=eval_mul
@[simp] lemma here_get (f:FF E) (P):(here E P).get f=f.eval P:=rfl
def constantAt (E:Geo) (P) (R:Type*) [CommRing R] [Algebra ℂ R] :
    Read E P R:=(here E P).post (Algebra.ofId _ _)
@[simp] lemma constantAt_get (f:FF E) :
    (constantAt E P R).get f=algebraMap ℂ R (f.eval P):=rfl
lemma to_eval (A:Read E P ℂ) (f:FF E):A.get f=f.eval P:=by
  by_cases hf:f.Reg P
  · by_contra e
    have hu:(constant (A.get f) - f).Jump P 0:=by
      rwa [jump_zero_iff,eval_sub (reg_constant ..) hf,eval_constant,sub_ne_zero]
    exact (A.unit hu).ne_zero (by rw [A.sub (reg_constant ..) hf,A.const];simp)
  rw [A.pole hf,eval_pole hf]
@[simp] lemma cf_zero [NeZero n] (A:Read E P (Jet n ℂ)) (f:FF E) :
    Jet.cf 0 (A.get f)=f.eval P:=by
  rw [← Jet.augmentation_eq]
  exact (A.post { __:=Jet.augmentation n
                  commutes':=Jet.augmentation_con n }).to_eval _
lemma nil (A:Read E P (Jet n ℂ)) (hf:f.Van P 1) :
    (A.get f)^n=0:=by
  rcases eq_zero_or_neZero n with rfl | h
  · exact Jet.ext (fun i=>Fin.elim0 i)
  apply Jet.pow_nil
  rw [Jet.ind_dvd,cf_zero,hf.eval_eq]
def atPoint (Q:Pt):Read E Q R where
  get f:=A.get (shift (Q-P) f)
  pole hf:=A.pole (by simpa)
  const c:=by rw [map_constant,A.const]
  add hf hg:=by rw [map_add];exact A.add (by simpa) (by simpa)
  mul hf hg:=by rw [map_mul];exact A.mul (by simpa) (by simpa)
lemma atPoint_get (Q) (f):(A.atPoint Q).get f=A.get (shift (Q-P) f):=rfl
@[simp] lemma atPoint_self:A.atPoint P=A:=by apply Read.ext;intros;simp [atPoint_get]
@[simp] lemma atPoint_atPoint (Q T):(A.atPoint Q).atPoint T=A.atPoint T:=by
  apply Read.ext;intros;simp [atPoint_get,shift_shift]
@[simp] lemma constantAt_atPoint (Q) :
    (constantAt E P R).atPoint Q=constantAt E Q R:=by
  apply Read.ext;intros;simp [atPoint_get]
end Read
lemma FF.eval_poly (hf:f.Reg P) (p:ℂ[X]) :
    (aeval f p).eval P=p.eval (f.eval P) :=
  (Read.here E P).poly hf p
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC FF Polynomial Jet
structure Chart (E:Geo) (P:Pt) where
  t:FF E
  jump:t.Jump P 1
variable {E:Geo} {P Q:Pt} {n:ℕ} {f g:FF E}
namespace Chart
lemma ext {A B:Chart E P} (h:A.t=B.t):A=B:=by
  cases A;cases B;congr
def std (E:Geo) (P):Chart E P:=⟨_,jump_param E P⟩
@[simp] lemma std_t:(std E P).t=param E P:=rfl
variable (L:Chart E P)
lemma van:L.t.Van P 1:=L.jump.van
lemma reg:L.t.Reg P:=L.van.reg (by decide)
@[simp] lemma eval:L.t.eval P=0:=L.van.eval_eq
lemma pow (n:ℕ):(L.t^n).Jump P n:=(L.jump.pow n).congr (mul_one _)
lemma poly_van (p:ℂ[X]) (n:ℕ) :
    (aeval L.t p).Van P n↔X^n ∣ p:=by
  induction n generalizing p with
  | zero =>
    exact iff_of_true (by rw [Nat.cast_zero];exact L.reg.poly p) (by simp)
  | succ n ih =>
    by_cases h:X ∣ p
    · obtain ⟨q,rfl⟩:=h
      rw [map_mul,aeval_X,L.jump.van_mul_iff,Nat.cast_succ,add_sub_cancel_right,
        ih,pow_succ',mul_dvd_mul_iff_left X_ne_zero]
    refine iff_of_false (fun g=>h ?_) (fun g=>h (dvd_trans (dvd_pow_self _ (by omega)) g))
    rw [X_dvd_iff,coeff_zero_eq_eval_zero, ← L.eval, ← FF.eval_poly L.reg p,L.eval]
    exact (g.mono (by omega:(1:ℤ)≤_)).eval_eq
def tail (f:FF E):=(f - constant (f.eval P))/L.t
lemma tail_reg (hf:f.Reg P):(L.tail f).Reg P:=hf.peel.div L.jump
lemma tail_eq (f):L.tail f*L.t=f - constant (f.eval P) :=
  div_mul_cancel₀ _ L.jump.ne
lemma approx (hf:f.Reg P) (n:ℕ) :
    ∃ p:ℂ[X],(f - aeval L.t p).Van P n:=by
  induction n generalizing f with
  | zero=>exact ⟨0,by simpa⟩
  | succ n ih =>
    obtain ⟨p,hp⟩:=ih (L.tail_reg hf)
    refine ⟨C (f.eval P)+p*X, ?_⟩
    rw [map_add,aeval_C,FF.algebraMap_eq,map_mul,aeval_X, ← sub_sub,
      ← L.tail_eq, ← sub_mul,Nat.cast_succ]
    exact hp.mul L.van
open Classical in
private def readRaw (n:ℕ) (f:FF E):Jet n ℂ :=
  if h:f.Reg P then Jet.trunc n (L.approx h n).choose else 0
private lemma raw {p:ℂ[X]} (h:(f - aeval L.t p).Van P n) :
    L.readRaw n f=Jet.trunc n p:=by
  have hf:f.Reg P:=by simpa using (h.reg (by omega)).add (L.reg.poly p)
  rw [readRaw,dite_eq_left hf,Jet.trunc_eq, ← L.poly_van,map_sub]
  simpa using h.sub (L.approx hf n).choose_spec
def jet (n:ℕ):Read E P (Jet n ℂ) where
  get:=L.readRaw n
  pole hf:=by rw [readRaw,dite_eq_right hf]
  const c:=by
    rw [Jet.algebraMap_eq, ← trunc_C]
    apply L.raw
    rw [aeval_C,FF.algebraMap_eq,sub_self];exact van_zero ..
  add hf hg:=by
    obtain ⟨p,hp⟩:=L.approx hf n
    obtain ⟨q,hq⟩:=L.approx hg n
    rw [L.raw hp,L.raw hq, ← map_add]
    apply L.raw
    rw [map_add,add_sub_add_comm]
    exact hp.add hq
  mul hf hg:=by
    obtain ⟨p,hp⟩:=L.approx hf n
    obtain ⟨q,hq⟩:=L.approx hg n
    rw [L.raw hp,L.raw hq, ← map_mul]
    apply L.raw
    rw [map_mul]
    simpa only [sub_mul,mul_sub,sub_add_sub_cancel] using
      (hp.mul_left hg).add ((L.reg.poly p).mul_right hq)
lemma get_of_approx {p:ℂ[X]} (h:(f - aeval L.t p).Van P n) :
    (L.jet n).get f=Jet.trunc n p:=L.raw h
@[simp] lemma get_poly (n:ℕ) (p:ℂ[X]) :
    (L.jet n).get (aeval L.t p)=Jet.trunc n p :=
  L.get_of_approx (by simp)
@[simp] lemma get_t (n:ℕ):(L.jet n).get L.t=ind:=by
  simpa using L.get_poly n X
lemma van_iff (hf:f.Reg P) :
    f.Van P n↔(L.jet n).get f=0:=by
  refine ⟨fun h => ?_,fun e => ?_⟩
  · rw [← map_zero (Jet.trunc n)]
    exact L.get_of_approx (by simpa)
  obtain ⟨p,hp⟩:=L.approx hf n
  rw [L.get_of_approx hp,trunc_eq_zero, ← L.poly_van] at e
  simpa using hp.add e
lemma vanish (h:f.Van P n):(L.jet n).get f=0:=(L.van_iff (h.reg (by omega))).mp h
lemma get_eq_iff (hf:f.Reg P) (hg:g.Reg P) :
    (L.jet n).get f=(L.jet n).get g↔(f - g).Van P n:=by
  rw [L.van_iff (hf.sub hg),Read.sub _ hf hg,sub_eq_zero]
lemma get_peel (hf:f.Reg P) (n:ℕ) :
    (L.jet n).get f=con n (f.eval P)+(L.jet n).get (L.tail f)*ind:=by
  rw [← L.get_t, ← Read.mul _ (L.tail_reg hf) L.reg,L.tail_eq,
    Read.sub _ hf (reg_constant ..),Read.const,Jet.algebraMap_eq]
  abel
def realize (p:Jet n ℂ):FF E := ∑ i,constant (cf i p)*L.t^i.val
lemma realize_reg (p:Jet n ℂ):(L.realize p).Reg P :=
  van_sum fun i _=>(reg_constant ..).times (L.reg.power i.val)
variable {R:Type*} [CommRing R] [Algebra ℂ R]
lemma read_realize (A:Read E P R) (p:Jet n ℂ) :
    A.get (L.realize p) = ∑ i,algebraMap ℂ R (cf i p)*A.get L.t^i.val:=by
  rw [realize,A.sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [A.mul (reg_constant ..) (L.reg.power i.val),A.const,A.pow L.reg]
  exact fun i _=>(reg_constant ..).times (L.reg.power i.val)
@[simp] lemma get_realize (p:Jet n ℂ):(L.jet n).get (L.realize p)=p:=by
  rw [L.read_realize,L.get_t,Jet.algebraMap_eq]
  exact (expand p).symm
lemma realize_approx (hf:f.Reg P) (n:ℕ) :
    (f - L.realize ((L.jet n).get f)).Van P n:=by
  rw [← L.get_eq_iff hf (L.realize_reg _),get_realize]
lemma read_dvd (A:Read E P R) (hf:f.Van P n) :
    (A.get L.t)^n ∣ A.get f:=by
  have hr:=(hf.div (L.pow n)).reg (by omega)
  refine ⟨A.get (f/L.t^n), ?_⟩
  rw [mul_comm, ← A.pow L.reg, ← A.mul hr (L.reg.power n),div_mul_cancel₀ _ (L.pow n).ne]
lemma read_via (A:Read E P R) (h:(A.get L.t)^n=0) (f) :
    subst h ((L.jet n).get f)=A.get f:=by
  by_cases hf:f.Reg P
  · have e:=L.read_dvd A (L.realize_approx hf n)
    rw [h,zero_dvd_iff,A.sub hf (L.realize_reg _),sub_eq_zero,L.read_realize] at e
    exact (subst_apply ..).trans e.symm
  rw [Read.pole _ hf,A.pole hf,map_zero]
lemma read_ext {A B:Read E P R} (h:(A.get L.t)^n=0)
    (e:A.get L.t=B.get L.t):A=B:=by
  apply Read.ext
  intro f _
  rw [← L.read_via A h, ← L.read_via B (e ▸ h),subst_apply,subst_apply,e]
lemma path_ext {A B:Read E P (Jet n ℂ)} (e:A.get L.t=B.get L.t):A=B :=
  L.read_ext (A.nil L.van) e
@[simp] lemma lower_jet {m} (h:m≤n) (f) :
    lower h ((L.jet n).get f)=(L.jet m).get f :=
  Read.get_eq (A:=(L.jet n).post (lower h)) (L.path_ext (by simp)) f
def via (A:Read E P (Jet n ℂ)):Jet n ℂ →ₐ[ℂ] Jet n ℂ :=
  subst (A.nil L.van)
@[simp] lemma via_get (A:Read E P (Jet n ℂ)) (f) :
    L.via A ((L.jet n).get f)=A.get f :=
  L.read_via A (A.nil L.van) f
@[simp] lemma via_ind (A:Read E P (Jet n ℂ)) :
    L.via A ind=A.get L.t:=subst_ind _
lemma via_ind_pow (A:Read E P (Jet n ℂ)) (i:ℕ) :
    L.via A (ind^i)=A.get (L.t^i):=by rw [map_pow,via_ind,A.pow L.reg]
@[simp] lemma via_inv (M:Chart E P) (p:Jet n ℂ) :
    L.via (M.jet n) (M.via (L.jet n) p)=p:=by
  rw [← M.get_realize p,via_get,via_get]
def changeParam (M:Chart E P) (n:ℕ):Jet n ℂ ≃ₐ[ℂ] Jet n ℂ :=
  AlgEquiv.ofAlgHom (L.via (M.jet n)) (M.via (L.jet n))
    (DFunLike.ext _ _ (L.via_inv M)) (DFunLike.ext _ _ (M.via_inv L))
def atPoint (Q:Pt):Chart E Q :=
  ⟨shift (P-Q) L.t,by simpa using L.jump⟩
@[simp] lemma atPoint_t (Q):(L.atPoint Q).t=shift (P-Q) L.t:=rfl
@[simp] lemma std_atPoint (Q):(std E P).atPoint Q=std E Q:=by apply Chart.ext;simp
@[simp] lemma atPoint_jet (Q) (n:ℕ) :
    (L.jet n).atPoint Q=(L.atPoint Q).jet n:=by
  apply (L.atPoint Q).path_ext
  rw [get_t,Read.atPoint_get,atPoint_t,shift_shift]
  simp
end Chart
abbrev taylorAt (E:Geo) (n:ℕ) (P):=(Chart.std E P).jet n
@[simp] lemma taylor_param:(taylorAt E n P).get (param E P)=ind :=
  (Chart.std E P).get_t n
@[simp] lemma taylor_u:(taylorAt E n 0).get (u E)=ind:=by
  rw [← param_zero,taylor_param]
@[simp] lemma taylor_atPoint (Q) :
    (taylorAt E n P).atPoint Q=taylorAt E n Q:=by
  simp [taylorAt]
lemma taylor_shift (Q) (f) :
    (taylorAt E n P).get (shift Q f)=(taylorAt E n (P+Q)).get f:=by
  rw [← taylor_atPoint (P:=P) (P+Q),Read.atPoint_get,add_sub_cancel_left]
lemma Read.vanish (A:Read E P (Jet n ℂ)) (hf:f.Van P n) :
    A.get f=0:=by
  let L:=Chart.std E P
  rw [← L.via_get A,L.vanish hf,map_zero]
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC FF Jet Filter
variable {E:Geo} {P Q:Pt} {n:ℕ} {R:Type*} [CommRing R] [Algebra ℂ R]
namespace Read
def Matches (A:Read E P R) (X:Jet n (FF E)) (x:Jet n R):Prop :=
  ∀ i,(cf i X).Reg P∧A.get (cf i X)=cf i x
variable {A:Read E P R} {X Y:Jet n (FF E)} {x y:Jet n R}
lemma Matches.unique (h:A.Matches X x) (k:A.Matches X y):x=y :=
  Jet.ext fun i=>(h i).2.symm.trans (k i).2
lemma matches_iff :
    A.Matches X x ↔ ∃ p:Jet n (localRing E P),
      extend (localRing E P).val.toRingHom p=X∧extend A.hom.toRingHom p=x:=by
  constructor
  · intro h
    refine ⟨pack (fun i=>⟨_,(h i).1⟩), ?_, ?_⟩
    · apply Jet.ext;intro;rw [cf_extend,cf_pack];rfl
    · apply Jet.ext;intro i;rw [cf_extend,cf_pack];exact (h i).2
  rintro ⟨p,rfl,rfl⟩ i
  rw [cf_extend,cf_extend]
  exact ⟨(cf i p).property,rfl⟩
lemma Matches.add (hx:A.Matches X x) (hy:A.Matches Y y) :
    A.Matches (X+Y) (x+y):=by
  obtain ⟨p,rfl,rfl⟩:=matches_iff.mp hx
  obtain ⟨q,rfl,rfl⟩:=matches_iff.mp hy
  exact matches_iff.mpr ⟨p+q,map_add .., map_add ..⟩
lemma Matches.mul (hx:A.Matches X x) (hy:A.Matches Y y) :
    A.Matches (X*Y) (x*y):=by
  obtain ⟨p,rfl,rfl⟩:=matches_iff.mp hx
  obtain ⟨q,rfl,rfl⟩:=matches_iff.mp hy
  exact matches_iff.mpr ⟨p*q,map_mul .., map_mul ..⟩
lemma Matches.sub (hx:A.Matches X x) (hy:A.Matches Y y) :
    A.Matches (X - Y) (x - y):=by
  obtain ⟨p,rfl,rfl⟩:=matches_iff.mp hx
  obtain ⟨q,rfl,rfl⟩:=matches_iff.mp hy
  exact matches_iff.mpr ⟨p - q,map_sub .., map_sub ..⟩
lemma matches_con (A:Read E P R) {f} (hf:FF.Reg (E:=E) f P) (n) :
    A.Matches (con n f) (con n (A.get f)):=by
  intro i
  rw [cf_con,cf_con];split
  · exact ⟨hf,rfl⟩
  · exact ⟨reg_zero .., A.zero⟩
lemma Matches.inverse {x y:Jet n ℂ} (hx:(here E P).Matches X x) (hy:x*y=1) :
    (here E P).Matches (Ring.inverse X) y:=by
  rcases eq_zero_or_neZero n with rfl | hn
  · exact fun i=>Fin.elim0 i
  obtain ⟨p,rfl,rfl⟩:=matches_iff.mp hx
  have hu:=Jet.unit.mp (IsUnit.of_mul_eq_one _ hy)
  rw [cf_extend] at hu
  have hj:(cf 0 p).val.Jump P 0:=jump_zero_iff.mpr hu.ne_zero
  have hp:IsUnit p:=Jet.unit.mpr
    (IsUnit.of_mul_eq_one ⟨_,(hj.inv.congr (by decide)).reg⟩
      (Subtype.ext (mul_inv_cancel₀ hj.ne)))
  rw [matches_iff]
  refine ⟨Ring.inverse p, ?_, ?_⟩
  · apply (hp.map (extend (localRing E P).val.toRingHom)).mul_right_inj.mp
    rw [← map_mul,Ring.mul_inverse_cancel _ hp,map_one,Ring.mul_inverse_cancel _ (hp.map _)]
  · apply (hp.map (extend (here E P).hom.toRingHom)).mul_right_inj.mp
    rw [hy, ← map_mul,Ring.mul_inverse_cancel _ hp,map_one]
end Read
namespace Moving
variable {l:Filter Pt} {f g:Pt→FF E}
def Visible (n:ℕ) (l:Filter Pt) (f:Pt→FF E):Prop :=
  ∃ X:Jet n (FF E), ∀ᶠ Q in l,(f Q).Reg 0 ∧
    (Read.here E Q).Matches X ((taylorAt E n 0).get (f Q))
lemma Visible.congr (hf:Visible n l f) (e:f =ᶠ[l] g):Visible n l g:=by
  obtain ⟨X,hX⟩:=hf
  refine ⟨X, ?_⟩
  filter_upwards [hX,e] with Q h k
  rwa [← k]
lemma fixed {u:FF E} (hu:u.Reg 0):Visible n l (fun _=>u):=by
  refine ⟨extend constant ((taylorAt E n 0).get u), .of_forall fun _=>⟨hu,fun i => ?_⟩⟩
  rw [cf_extend]
  exact ⟨reg_constant .., eval_constant ..⟩
lemma scalar {u:FF E} {c:Pt→ℂ} (hu:∀ᶠ Q in l,u.Reg Q∧u.eval Q=c Q) :
    Visible n l (fun Q=>constant (E:=E) (c Q)):=by
  refine ⟨con n u, ?_⟩
  filter_upwards [hu] with Q h
  refine ⟨reg_constant .., ?_⟩
  rw [Read.const, ← h.2]
  exact (Read.here E Q).matches_con h.1 n
lemma Visible.add (hf:Visible n l f) (hg:Visible n l g) :
    Visible n l (fun Q=>f Q+g Q):=by
  obtain ⟨X,hX⟩:=hf
  obtain ⟨Y,hY⟩:=hg
  refine ⟨X+Y, ?_⟩
  filter_upwards [hX,hY] with Q h k
  rw [Read.add _ h.1 k.1]
  exact ⟨h.1.add k.1,h.2.add k.2⟩
lemma Visible.mul (hf:Visible n l f) (hg:Visible n l g) :
    Visible n l (fun Q=>f Q*g Q):=by
  obtain ⟨X,hX⟩:=hf
  obtain ⟨Y,hY⟩:=hg
  refine ⟨X*Y, ?_⟩
  filter_upwards [hX,hY] with Q h k
  rw [Read.mul _ h.1 k.1]
  exact ⟨h.1.times k.1,h.2.mul k.2⟩
lemma Visible.sub (hf:Visible n l f) (hg:Visible n l g) :
    Visible n l (fun Q=>f Q - g Q):=by
  obtain ⟨X,hX⟩:=hf
  obtain ⟨Y,hY⟩:=hg
  refine ⟨X - Y, ?_⟩
  filter_upwards [hX,hY] with Q h k
  rw [Read.sub _ h.1 k.1]
  exact ⟨h.1.sub k.1,h.2.sub k.2⟩
lemma Visible.inv (hf:Visible n l f) (hj:∀ᶠ Q in l,(f Q).Jump 0 0) :
    Visible n l (fun Q=>(f Q)⁻¹):=by
  obtain ⟨X,hX⟩:=hf
  refine ⟨Ring.inverse X, ?_⟩
  filter_upwards [hX,hj] with Q h j
  have hr:=(j.inv.congr (by decide)).reg
  exact ⟨hr,h.2.inverse (by rw [← Read.mul _ h.1 hr,mul_inv_cancel₀ j.ne,Read.one])⟩
lemma Visible.div (hf:Visible n l f) (hg:Visible n l g)
    (hj:∀ᶠ Q in l,(g Q).Jump 0 0):Visible n l (fun Q=>f Q/g Q):=by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hj)
lemma addition (B:Pt) {A:Pt} (hA:A≠0) :
    let X:=constant (E:=E) (E.T.x A)
    let Y:=constant (E:=E) (E.T.y A)
    let S:=(Y - shift B (y E))/(X - shift B (x E))
    shift (A+B) (x E)=S*S - X - shift B (x E) ∧
      shift (A+B) (y E)=S*(X - shift (A+B) (x E)) - Y:=by
  intro X Y S
  suffices h:∀ᶠ Q in cofinite,
      (shift (A+B) (x E)).eval Q=(S*S - X - shift B (x E)).eval Q ∧
      (shift (A+B) (y E)).eval Q=(S*(X - shift (A+B) (x E)) - Y).eval Q by
    exact ⟨FF.ext (h.mono fun _=>And.left),FF.ext (h.mono fun _=>And.right)⟩
  have ht (C):∀ᶠ Q in cofinite,Q+B≠C:=by simp [← eq_sub_iff_add_eq]
  filter_upwards [ht 0,ht A,ht (-A)] with Q h0 h₁ h₂
  have ne:E.T.x A≠E.T.x (Q+B):=Ne.symm
    ((E.T.x_eq_iff h0 hA).not.mpr (not_or.mpr ⟨h₁,h₂⟩))
  have nv:A+(Q+B)≠0:=by rwa [add_comm,Ne, ← eq_neg_iff_add_eq_zero]
  have hx:(shift B (x E)).Reg Q:=(reg_shift ..).mpr (reg_x h0)
  have hy:(shift B (y E)).Reg Q:=(reg_shift ..).mpr (reg_y h0)
  have hX:X.Reg Q:=reg_constant ..
  have hY:Y.Reg Q:=reg_constant ..
  have hj:(X - shift B (x E)).Jump Q 0:=by
    rw [jump_zero_iff,eval_sub hX hx,sub_ne_zero]
    simpa [X]
  have hS:S.Reg Q:=(hY.sub hy).over hj
  have slope:S.eval Q=E.T.slope A (Q+B):=by
    rw [show S=_/_ from rfl,eval_div (hY.sub hy) hj,eval_sub hY hy,
      eval_sub hX hx,E.T.slope_formula hA h0 nv,ite_eq_right ne]
    simp [X,Y]
  have hs:(shift (A+B) (x E)).Reg Q:=(reg_shift ..).mpr
    (reg_x (by rwa [add_left_comm]))
  rw [eval_sub ((hS.times hS).sub hX) hx,eval_sub (hS.times hS) hX,eval_mul hS hS,
      eval_sub (hS.times (hX.sub hs)) hY,eval_mul hS (hX.sub hs),eval_sub hX hs,slope]
  simp only [eval_shift,eval_x,eval_y,X,Y,eval_constant]
  rw [add_left_comm Q, ← sq]
  have ch:=E.T.chord hA h0 nv
  exact ⟨ch.x_add,ch.y_add⟩
lemma visible_shift {f:FF E} (hf:f.Reg P) (n) :
    Visible n (cofinite⊔pure P) (fun Q=>shift Q f):=by
  let l:=cofinite⊔pure P
  obtain ⟨B,hB⟩:=exists_ne (0:Pt)
  have h (T):∀ᶠ D in cofinite,P+D≠T:=by simp [add_comm P, ← eq_sub_iff_add_eq]
  obtain ⟨D,h₀,h₁,h₂⟩:=((h 0).and ((h B).and (h (-B)))).exists
  have ht (T) (ht:P+D≠T):∀ᶠ Q in l,Q+D≠T :=
    eventually_sup.mpr ⟨by simp [← eq_sub_iff_add_eq],eventually_pure.mpr ht⟩
  have hsum:P+(D+B)≠0:=by rwa [← add_assoc,Ne, ← eq_neg_iff_add_eq_zero]
  have hx:(shift B (x E)).Reg 0:=by simpa using reg_x (E:=E) hB
  have hy:(shift B (y E)).Reg 0:=by simpa using reg_y (E:=E) hB
  let X:=fun Q=>constant (E:=E) (E.T.x (Q+D))
  let Y:=fun Q=>constant (E:=E) (E.T.y (Q+D))
  let S:=fun Q=>(Y Q - shift B (y E))/(X Q - shift B (x E))
  have hX:Visible n l X:=by
    apply scalar (u:=shift D (x E))
    filter_upwards [ht _ h₀] with Q hQ
    exact ⟨(reg_shift ..).mpr (reg_x hQ),by simp⟩
  have hY:Visible n l Y:=by
    apply scalar (u:=shift D (y E))
    filter_upwards [ht _ h₀] with Q hQ
    exact ⟨(reg_shift ..).mpr (reg_y hQ),by simp⟩
  have hS:Visible n l S:=by
    refine (hY.sub (fixed hy)).div (hX.sub (fixed hx)) ?_
    filter_upwards [ht _ h₀,ht _ h₁,ht _ h₂] with Q hQ hQ₁ hQ₂
    rw [jump_zero_iff,eval_sub (reg_constant ..) hx,sub_ne_zero,
      eval_constant,eval_shift,zero_add,eval_x]
    exact (E.T.x_eq_iff hQ hB).not.mpr (not_or.mpr ⟨hQ₁,hQ₂⟩)
  have hX':Visible n l (fun Q=>shift Q (shift (D+B) (x E))):=by
    apply (((hS.mul hS).sub hX).sub (fixed hx)).congr
    filter_upwards [ht _ h₀] with Q hQ
    rw [shift_shift, ← add_assoc]
    exact (addition B hQ).1.symm
  refine gen_regular (S:=fun g=>Visible n l (fun Q=>shift Q g))
    ?_ hX' ?_ ?_ ?_ hsum ?_ hf
  · intro c;simp only [map_constant];exact fixed (reg_constant ..)
  · apply ((hS.mul (hX.sub hX')).sub hY).congr
    filter_upwards [ht _ h₀] with Q hQ
    simp only [shift_shift, ← add_assoc]
    exact (addition B hQ).2.symm
  · intro a b ha hb;simp only [map_add];exact ha.add hb
  · intro a b ha hb;simp only [map_mul];exact ha.mul hb
  · intro a b ha hb hj
    simp only [map_div₀]
    apply ha.div hb
    simp only [eval_shift,zero_add,jump_zero_iff]
    exact eventually_sup.mpr ⟨generic_ne hj.ne,eventually_pure.mpr hj.eval_ne⟩
end Moving
namespace Moving
def Lift (f:FF E) (X:Jet n (FF E)) (Q:Pt):Prop :=
  (Read.here E Q).Matches X ((taylorAt E n Q).get f)
variable {f:FF E} {X Y:Jet n (FF E)}
lemma exists_at (hf:f.Reg P) (n) :
    ∃ X:Jet n (FF E),(∀ᶠ Q in cofinite,Lift f X Q)∧Lift f X P:=by
  obtain ⟨X,h⟩:=visible_shift hf n
  refine ⟨X, ?_⟩
  suffices h:∀ᶠ Q in cofinite⊔pure P,Lift f X Q by rwa [eventually_sup,eventually_pure] at h
  filter_upwards [h] with Q hQ
  have:=hQ.2
  rw [taylor_shift,zero_add] at this
  exact this
lemma exists_generic (f:FF E) (n) :
    ∃ X:Jet n (FF E), ∀ᶠ Q in cofinite,Lift f X Q:=by
  obtain ⟨P,hP⟩:=f.generic_reg.exists
  obtain ⟨X,h,_⟩:=exists_at hP n
  exact ⟨X,h⟩
lemma unique (hx:∀ᶠ Q in cofinite,Lift f X Q) (hy:∀ᶠ Q in cofinite,Lift f Y Q) :
    X=Y:=by
  apply Jet.ext;intro i
  apply FF.ext
  filter_upwards [hx,hy] with Q h k
  exact (h i).2.trans (k i).2.symm
def raw (n) (f:FF E):=(exists_generic f n).choose
lemma eq (h:∀ᶠ Q in cofinite,Lift f X Q):raw n f=X :=
  unique (exists_generic f n).choose_spec h
lemma spec (n) (hf:f.Reg P):Lift f (raw n f) P:=by
  obtain ⟨X,h,k⟩:=exists_at hf n
  rwa [eq h]
lemma constants (c):raw n (constant (E:=E) c)=algebraMap ℂ _ c:=by
  apply eq
  refine .of_forall fun Q => ?_
  rw [Lift,Read.const]
  simpa [Jet.algebraMap_apply,FF.algebraMap_eq] using
    (Read.here E Q).matches_con (reg_constant _ c) n
end Moving
def moving (n:ℕ):FF E →ₐ[ℂ] Jet n (FF E) where
  toFun:=Moving.raw n
  commutes':=Moving.constants
  map_one':=by simpa using Moving.constants (E:=E) (n:=n) 1
  map_zero':=by simpa using Moving.constants (E:=E) (n:=n) 0
  map_add' f g:=by
    apply Moving.eq
    filter_upwards [f.generic_reg,g.generic_reg] with Q h k
    rw [Moving.Lift,Read.add _ h k]
    exact Read.Matches.add (Moving.spec n h) (Moving.spec n k)
  map_mul' f g:=by
    apply Moving.eq
    filter_upwards [f.generic_reg,g.generic_reg] with Q h k
    rw [Moving.Lift,Read.mul _ h k]
    exact Read.Matches.mul (Moving.spec n h) (Moving.spec n k)
variable {f:FF E}
lemma moving_reg (i:Fin n) (hf:f.Reg P):(cf i (moving n f)).Reg P :=
  (Moving.spec n hf i).1
lemma moving_eval (i:Fin n) (hf:f.Reg P) :
    (cf i (moving n f)).eval P=cf i ((taylorAt E n P).get f) :=
  (Moving.spec n hf i).2
@[simp] lemma moving_cf_zero [NeZero n] (f:FF E):cf 0 (moving n f)=f:=by
  apply FF.ext
  filter_upwards [f.generic_reg] with Q h
  rw [moving_eval _ h,Read.cf_zero]
lemma moving_shift (i:Fin n) (A) (f:FF E) :
    cf i (moving n (shift A f))=shift A (cf i (moving n f)):=by
  apply FF.ext
  filter_upwards [(shift A f).generic_reg] with Q h
  rw [moving_eval _ h,eval_shift,moving_eval _ ((reg_shift ..).mp h),taylor_shift]
namespace Read
open Classical in
private def movingRaw (A:Read E P R) (n) (f:FF E):Jet n R :=
  if f.Reg P then pack (fun i=>A.get (cf i (moving n f))) else 0
private lemma matchesRaw (A:Read E P R) (n) (hf:f.Reg P) :
    A.Matches (moving n f) (A.movingRaw n f):=by
  rw [movingRaw,ite_eq_left hf]
  exact fun i=>⟨moving_reg i hf,by rw [cf_pack]⟩
def move (A:Read E P R) (n):Read E P (Jet n R) where
  get:=A.movingRaw n
  pole hf:=by rw [movingRaw,ite_eq_right hf]
  const c:=by
    apply (A.matchesRaw n (reg_constant _ c)).unique
    rw [← FF.algebraMap_eq,AlgHom.commutes,Jet.algebraMap_apply,
      Jet.algebraMap_apply (R:=R),FF.algebraMap_eq, ← A.const]
    exact A.matches_con (reg_constant ..) n
  add hf hg:=by
    apply (A.matchesRaw n (hf.add hg)).unique
    rw [map_add]
    exact (A.matchesRaw n hf).add (A.matchesRaw n hg)
  mul hf hg:=by
    apply (A.matchesRaw n (hf.times hg)).unique
    rw [map_mul]
    exact (A.matchesRaw n hf).mul (A.matchesRaw n hg)
lemma cf_move (A:Read E P R) (hf:f.Reg P) (i:Fin n) :
    cf i ((A.move n).get f)=A.get (cf i (moving n f)) :=
  (A.matchesRaw n hf i).2.symm
@[simp] lemma cf_zero_move [NeZero n] (A:Read E P R) (f) :
    cf 0 ((A.move n).get f)=A.get f:=by
  by_cases hf:f.Reg P
  · rw [cf_move _ hf,moving_cf_zero]
  rw [pole _ hf,A.pole hf,map_zero]
lemma cf_eval_move {k} [NeZero k] (A:Read E P (Jet k ℂ)) (f) (i:Fin n) :
    cf 0 (cf i ((A.move n).get f))=cf i ((taylorAt E n P).get f):=by
  by_cases hf:f.Reg P
  · rw [cf_move _ hf,cf_zero,moving_eval _ hf]
  rw [pole _ hf,pole _ hf]
  simp
lemma move_constantAt (f:FF E) :
    ((constantAt E P R).move n).get f=extend (algebraMap ℂ R) ((taylorAt E n P).get f):=by
  by_cases hf:f.Reg P
  · apply Jet.ext;intro;rw [cf_move _ hf,cf_extend,constantAt_get,moving_eval _ hf]
  rw [pole _ hf,pole _ hf,map_zero]
lemma move_atPoint (A:Read E P R) (Q) (n) :
    (A.atPoint Q).move n=(A.move n).atPoint Q:=by
  apply Read.ext
  intro f hf
  apply Jet.ext;intro i
  rw [cf_move _ hf,atPoint_get,atPoint_get,cf_move _ (by simpa),moving_shift]
end Read
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC FF Jet Filter Polynomial
variable {n:ℕ}
namespace Jet
variable {R:Type*} [CommRing R] {T:Type*} [SetLike T R] {S:T} {p q:Jet n R}
def Based (S:T) (p:Jet n R):Prop:=∀ i,cf i p∈S
variable [SubringClass T R]
lemma lift_based:p.Based S ↔ ∃ p':Jet n S,extend (SubringClass.subtype S) p'=p:=by
  constructor
  · intro h;refine ⟨pack (fun i=>⟨_,h i⟩), ?_⟩
    apply Jet.ext;intro;rw [cf_extend,cf_pack];rfl
  · rintro ⟨p',rfl⟩ i;rw [cf_extend];exact (cf i p').property
def within (n:ℕ) (S:T):Subring (Jet n R) :=
  (extend (SubringClass.subtype S)).range.copy {p | p.Based S} (Set.ext fun _=>lift_based)
lemma Based.add (hp:p.Based S) (hq:q.Based S):(p+q).Based S :=
  (within n S).add_mem hp hq
lemma Based.mul (hp:p.Based S) (hq:q.Based S):(p*q).Based S :=
  (within n S).mul_mem hp hq
lemma Based.pow (hp:p.Based S) (k):(p^k).Based S :=
  (within n S).pow_mem hp k
lemma based_zero (S:T):(0:Jet n R).Based S :=
  (within n S).zero_mem
lemma based_ind (S:T):(ind:Jet n R).Based S:=by
  intro i;rw [cf_ind];split
  · exact one_mem _
  · exact zero_mem _
lemma based_con {r} (hr:r∈S):(con n r).Based S:=by
  intro i;rw [cf_con];split
  · exact hr
  · exact zero_mem _
lemma Based.subst (hp:p.Based S) (hq:q.Based S) (h:q^n=0) :
    (Jet.subst h p).Based S:=by
  rw [subst_apply]
  exact (within n S).sum_mem (fun i _=>(based_con (hp i)).mul (hq.pow i.val))
end Jet
variable {E:Geo} {P Q:Pt} {K:Amb} {f g:FF E}
namespace FF
def Based (K:Amb) (f:FF E):Prop :=
  ∀ s:AutC,Fixes s K → galois s f=f
lemma based_constant {c:ℂ} (hc:c∈K) :
    (constant (E:=E) c).Based K:=by
  intro s hs;rw [galois_constant,hs _ hc]
lemma based_zero (K:Amb):(0:FF E).Based K:=fun _ _=>map_zero _
lemma Based.add (hf:f.Based K) (hg:g.Based K):(f+g).Based K:=by
  intro s hs;rw [map_add,hf s hs,hg s hs]
lemma Based.sub (hf:f.Based K) (hg:g.Based K):(f - g).Based K:=by
  intro s hs;rw [map_sub,hf s hs,hg s hs]
lemma Based.mul (hf:f.Based K) (hg:g.Based K):(f*g).Based K:=by
  intro s hs;rw [map_mul,hf s hs,hg s hs]
lemma Based.div (hf:f.Based K) (hg:g.Based K):(f/g).Based K:=by
  intro s hs;rw [map_div₀,hf s hs,hg s hs]
lemma Based.pow (hf:f.Based K) (n:ℕ):(f^n).Based K:=by
  intro s hs;rw [map_pow,hf s hs]
lemma Based.inv (hf:f.Based K):f⁻¹.Based K:=by
  intro s hs;rw [map_inv₀,hf s hs]
lemma Based.eval (hf:f.Based K) (hP:P∈Defined E K) :
    f.eval P∈K:=mem_iff_fixed.mpr fun s hs=>by
  rw [← eval_galois,hf s hs,hP s hs]
lemma Based.shift (hf:f.Based K) (hP:P∈Defined E K) :
    (FF.shift P f).Based K:=by
  intro s hs;rw [galois_shift,hf s hs,hP s hs]
lemma Based.pull (hf:f.Based K) (d:ℕ) [NeZero d] :
    (FF.pull d f).Based K:=by
  intro s hs;rw [galois_pull,hf s hs]
lemma based_x (K:Amb):(x E).Based K:=fun s _=>galois_x s
lemma based_param (hP:P∈Defined E K):(param E P).Based K:=by
  intro s hs;rw [galois_param,hP s hs]
lemma galois_poly (s:AutC) (f:FF E) (p:ℂ[X]) :
    galois s (aeval f p)=aeval (galois s f) (p.map s.toRingHom):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp [hp,hq]
  | monomial k a=>simp [← C_mul_X_pow_eq_monomial,FF.algebraMap_eq]
lemma Based.poly (hf:f.Based K) {p:ℂ[X]} (hp:∀ i,p.coeff i∈K) :
    (aeval f p).Based K:=by
  intro s hs
  have he:p.map s.toRingHom=p:=by ext i;rw [coeff_map];exact hs _ (hp i)
  rw [galois_poly,he,hf s hs]
end FF
namespace Chart
lemma covariant (s:AutC) (L:Chart E P) (M:Chart E Q)
    (hP:E.auto s P=Q) (ht:galois s L.t=M.t) (n) (f) :
    (M.jet n).get (galois s f)=extend s.toRingHom ((L.jet n).get f):=by
  subst Q
  by_cases hf:FF.Reg f P
  · obtain ⟨p,hp⟩:=L.approx hf n
    rw [L.get_of_approx hp,extend_trunc]
    apply M.get_of_approx
    rw [← ht, ← galois_poly, ← map_sub,van_galois]
    exact hp
  rw [(L.jet n).pole hf,map_zero]
  exact (M.jet n).pole (by simpa)
lemma taylor_galois (s:AutC) (f:FF E) :
    (taylorAt E n (E.auto s P)).get (galois s f) =
      extend s.toRingHom ((taylorAt E n P).get f) :=
  covariant s _ _ rfl (by simp) n f
end Chart
lemma moving_galois (i:Fin n) (s:AutC) (f:FF E) :
    galois s (cf i (moving n f))=cf i (moving n (galois s f)):=by
  apply galois_eq
  filter_upwards [f.generic_reg] with P hf
  rw [moving_eval _ hf,moving_eval _ (by simpa),Chart.taylor_galois,cf_extend]
  rfl
lemma FF.Based.moving_cf (hf:f.Based K) (i:Fin n) :
    (cf i (moving n f)).Based K:=by
  intro s hs;rw [moving_galois,hf s hs]
structure Read.Based (K:Amb) (A:Read E P (Jet n ℂ)):Prop where
  point:P∈Defined E K
  get {f:FF E}:f.Based K→(A.get f).Based K
namespace Read
variable {A:Read E P (Jet n ℂ)}
lemma Based.atPoint (h:A.Based K) (hQ:Q∈Defined E K) :
    (A.atPoint Q).Based K where
  point:=hQ
  get hf:=h.get (hf.shift ((Defined E K).sub_mem hQ h.point))
lemma based_constantAt (hP:P∈Defined E K) :
    (constantAt E P (Jet n ℂ)).Based K where
  point:=hP
  get hf:=based_con (hf.eval hP)
lemma Based.move (h:A.Based K) (hf:f.Based K) {m} (i:Fin m) :
    (cf i ((A.move m).get f)).Based K:=by
  by_cases hr:f.Reg P
  · rw [cf_move _ hr];exact h.get (hf.moving_cf i)
  · rw [pole _ hr,map_zero];exact Jet.based_zero _
end Read
namespace Chart
variable {L:Chart E P}
structure Based (K:Amb) (L:Chart E P):Prop where
  point:P∈Defined E K
  t:L.t.Based K
lemma based_std (hP:P∈Defined E K):(std E P).Based K :=
  ⟨hP,based_param hP⟩
lemma Based.atPoint (h:L.Based K) (hQ:Q∈Defined E K) :
    (L.atPoint Q).Based K :=
  ⟨hQ,h.t.shift ((Defined E K).sub_mem h.point hQ)⟩
lemma Based.jet (h:L.Based K) (n):(L.jet n).Based K where
  point:=h.point
  get {f} hf i:=by
    refine mem_iff_fixed.mpr fun s hs => ?_
    change s.toRingHom _=_
    rw [← cf_extend, ← L.covariant s L (h.point s hs) (h.t s hs),hf s hs]
lemma Based.path (h:L.Based K) {A:Read E P (Jet n ℂ)} (ha:(A.get L.t).Based K) :
    A.Based K where
  point:=h.point
  get hf:=by
    rw [← L.via_get A]
    exact ((h.jet n).get hf).subst ha (A.nil L.van)
end Chart
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets.Jet
open Matrix Module
variable {R S ι κ ν:Type*} [CommRing R] [CommRing S] {n:ℕ}
def basis:Basis (Fin n) R (Jet n R) :=
  Basis.ofEquivFun coordinates
@[simp] lemma basis_apply (i:Fin n):basis (R:=R) i=ind^i.val:=by
  apply Jet.ext;intro j;simp [basis,Pi.single_apply,Fin.val_inj]
@[simp] lemma basis_repr (p:Jet n R) (i:Fin n) :
    basis.repr p i=cf i p:=by rfl
def regular:Jet n R →ₐ[R] Matrix (Fin n) (Fin n) R :=
  (LinearMap.toMatrixAlgEquiv basis).toAlgHom.comp (Algebra.lmul _ _)
lemma regular_apply (p:Jet n R) (i j) :
    regular p i j=cf i (p*ind^j.val):=by
  change LinearMap.toMatrix basis basis ((Algebra.lmul R _) p) i j=_
  rw [LinearMap.toMatrix_apply,basis_apply];rfl
def scan:End R (Jet n R) ≃ₐ[R] Matrix (Fin n) (Fin n) R :=
  (LinearMap.toMatrixAlgEquiv basis).trans (Matrix.reindexAlgEquiv _ _ Fin.revPerm)
lemma scan_apply (L:End R (Jet n R)) (i j) :
    scan L i j=cf i.rev (L (ind^j.rev.val)):=by
  change LinearMap.toMatrix basis basis L i.rev j.rev=_
  rw [LinearMap.toMatrix_apply,basis_apply];rfl
def toe:Jet n R →ₐ[R] Matrix (Fin n) (Fin n) R :=
  scan.toAlgHom.comp (Algebra.lmul _ _)
lemma toe_apply (p:Jet n R) (i j) :
    toe p i j=cf i.rev (p*ind^j.rev.val) :=
  scan_apply ((Algebra.lmul R _) p) _ _
lemma toe_coeff (p:Jet n R) (i j) :
    toe p i j=if i≤j then cf (diff j i) p else 0:=by
  rw [toe_apply,cf_mul_ind_pow]
  have he:diff i.rev j.rev=diff j i:=Fin.ext (by simp;omega)
  simp only [he, ← Fin.le_def,Fin.rev_le_rev]
@[simp] lemma toe_con_apply (c:R) (i j) :
    toe (con n c) i j=if i=j then c else 0:=by
  simp only [toe_apply,cf_con_mul,cf_ind_pow,Fin.val_inj];simp
lemma scan_toe (s:Jet n R →ₐ[R] Jet n R) (p) :
    scan s.toLinearMap*toe p=toe (s p)*scan s.toLinearMap:=by
  change scan _*scan ((Algebra.lmul R _) _)=scan ((Algebra.lmul R _) _)*scan _
  rw [← map_mul, ← map_mul]
  congr 1
  exact LinearMap.ext (fun q=>show s (p*q)=_ from map_mul s p q)
lemma scan_upper (s:Jet n R →ₐ[R] Jet n R) (h:ind ∣ s ind)
    {i j:Fin n} (hj:j < i):scan s.toLinearMap i j=0:=by
  obtain ⟨q,h⟩:=h
  rw [scan_apply,AlgHom.toLinearMap_apply,map_pow,h,mul_pow,mul_comm,
    cf_mul_ind_pow,ite_eq_right]
  exact not_le_of_gt (Fin.rev_lt_rev.mpr hj)
def flatten (M:Matrix ι κ (Jet n R)):Matrix (ι×Fin n) (κ×Fin n) R :=
  Matrix.comp _ _ _ _ _ (M.map toe)
lemma flatten_apply (M:Matrix ι κ (Jet n R)) (i j) :
    flatten M i j=toe (M i.1 j.1) i.2 j.2:=by rfl
lemma flatten_mul [Fintype κ] (M:Matrix ι κ (Jet n R)) (N:Matrix κ ν (Jet n R)) :
    flatten (M*N)=flatten M*flatten N:=by
  ext
  simp [flatten_apply,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]
variable [Fintype ι] [DecidableEq ι]
def flat:Matrix ι ι (Jet n R) →+* Matrix (ι×Fin n) (ι×Fin n) R :=
  (Matrix.compRingEquiv ..).toRingHom.comp toe.toRingHom.mapMatrix
lemma flat_apply (M:Matrix ι ι (Jet n R)) (i j) :
    flat M i j=toe (M i.1 j.1) i.2 j.2:=by rfl
lemma flat_eq (M:Matrix ι ι (Jet n R)):flat M=flatten M:=by rfl
lemma flat_coeff (M:Matrix ι ι (Jet n R)) (i j) :
    flat M i j=if i.2≤j.2 then cf (diff j.2 i.2) (M i.1 j.1) else 0 :=
  by rw [flat_apply,toe_coeff]
end OAI.NumberTheory.RFS.Jets.Jet
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC FF Jet Classical
variable {E:Geo} {K:Amb} {P Q:Pt} {k:ℕ}
namespace Chart
lemma change_apply (L M:Chart E P) (p:Jet k ℂ) :
    L.changeParam M k p=L.via (M.jet k) p:=rfl
lemma change_pow (L M:Chart E P) (k i) :
    L.changeParam M k (ind^i)=(M.jet k).get (L.t^i) :=
  via_ind_pow ..
lemma change_based {L M:Chart E P} (hL:L.Based K) (hM:M.Based K)
    {p:Jet k ℂ} (hp:p.Based K) :
    (L.changeParam M k p).Based K :=
  hp.subst ((hM.jet k).get hL.t) ((M.jet k).nil L.van)
end Chart
structure Arc (E:Geo) (K:Amb) where
  L:Chart E 0
  M:Chart E 0
  hL:L.Based K
  hM:M.Based K
namespace Arc
variable (a:Arc E K)
def read (k:ℕ):Read E 0 (Jet k ℂ) :=
  (a.L.jet k).post (a.M.changeParam (Chart.std E 0) k).toAlgHom
lemma read_get (f):(a.read k).get f =
    a.M.changeParam (Chart.std E 0) k ((a.L.jet k).get f):=rfl
lemma read_L (k):(a.read k).get a.L.t=(taylorAt E k 0).get a.M.t:=by
  rw [read_get,Chart.get_t,Chart.change_apply,Chart.via_ind]
lemma based (k):(a.read k).Based K :=
  a.hL.path (by
    rw [a.read_L]
    exact ((Chart.based_std (zero_mem _)).jet k).get a.hM.t)
def change (L:Chart E 0) (k):Jet k ℂ ≃ₐ[ℂ] Jet k ℂ :=
  (L.changeParam a.L k).trans (a.M.changeParam (Chart.std E 0) k)
lemma post_change (L:Chart E 0) (k) :
    (L.jet k).post (a.change L k).toAlgHom=a.read k:=by
  apply Read.ext
  intro f _
  simp [read_get,change,Chart.change_apply]
lemma change_based {L:Chart E 0} (h:L.Based K) {p:Jet k ℂ} (hp:p.Based K) :
    (a.change L k p).Based K :=
  Chart.change_based a.hM (Chart.based_std (zero_mem _))
    (Chart.change_based h a.hL hp)
lemma change_based_symm {L:Chart E 0} (h:L.Based K) {p:Jet k ℂ} (hp:p.Based K) :
    ((a.change L k).symm p).Based K :=
  Chart.change_based a.hL h
    (Chart.change_based (Chart.based_std (zero_mem _)) a.hM hp)
end Arc
def along (P:Pt) (a:Option (Arc E K)) (k:ℕ):Read E P (Jet k ℂ) :=
  match a with
  | none=>Read.constantAt _ _ _
  | some a=>(a.read k).atPoint P
lemma based_along (hP:P∈Defined E K) (a:Option (Arc E K)) (k) :
    (along P a k).Based K:=by
  cases a with
  | none=>exact Read.based_constantAt hP
  | some a=>exact (a.based k).atPoint hP
lemma along_some (a:Arc E K) :
    along 0 (some a) k=a.read k:=by simp [along]
open Polynomial
lemma exists_along (L:Chart E P) (hL:L.Based K) (p:ℂ[X])
    (h0:p.coeff 0=0) (h1:p.coeff 1≠0) (hp:∀ i,p.coeff i∈K) :
    ∃ a:Arc E K, ∀ k,(along P (some a) k).get L.t=Jet.trunc k p:=by
  let X₀:=Chart.std E 0
  have hj:(aeval X₀.t p).Jump 0 1:=by
    have hv:=(X₀.poly_van p 1).mpr (by rw [pow_one,X_dvd_iff,h0])
    exact hv.jump_of_not fun h=>h1 (X_pow_dvd_iff.mp ((X₀.poly_van p 2).mp h) 1 (by decide))
  let M:Chart E 0:=⟨_,hj⟩
  have hM:M.Based K :=
    ⟨zero_mem _,(Chart.based_std (zero_mem _)).t.poly hp⟩
  let a:Arc E K:=⟨L.atPoint 0,M,hL.atPoint (zero_mem _),hM⟩
  refine ⟨a,fun k => ?_⟩
  change (a.read k).get a.L.t=_
  rw [a.read_L]
  exact X₀.get_poly ..
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter Function Module
variable (E:Geo) (m d:ℕ)
def raiseS:(Pt→ℂ) →ₗ[ℂ] (Z→ℂ) where
  toFun f x:=f (pr x)*E.T.lead (m•x)^d
  map_add' _ _:=funext fun _=>add_mul ..
  map_smul' _ _:=funext fun _=>mul_assoc ..
lemma raiseS_apply (f x) :
    raiseS E m d f x=f (pr x)*E.T.lead (m•x)^d:=rfl
@[simp] lemma raiseS_eq_zero (f x) :
    raiseS E m d f x=0↔f (pr x)=0:=by simp [raiseS_apply]
def Sects:Submodule ℂ (Pt→ℂ) :=
  (E.T.space (m^2*d:ℕ) 0).comap (raiseS E m d)
lemma mem_Sects {E m d f} :
    f∈Sects E m d↔E.T.Sec (m^2*d:ℕ) 0 (raiseS E m d f) := .rfl
def lowerS:(Z→ℂ) →ₗ[ℂ] (Pt→ℂ) where
  toFun F P:=F P.up/E.T.lead (m•P.up)^d
  map_add' _ _:=funext fun _=>add_div ..
  map_smul' _ _:=funext fun _=>mul_div_assoc ..
lemma lowerS_apply (F P) :
    lowerS E m d F P=F P.up/E.T.lead (m•P.up)^d:=rfl
lemma lowerS_raiseS:LeftInverse (lowerS E m d) (raiseS E m d) :=
  fun f=>funext fun P=>by simp [lowerS_apply,raiseS_apply]
lemma raiseS_injective:Injective (raiseS E m d):=(lowerS_raiseS E m d).injective
variable {E m d} {F:Z→ℂ} {f g:Pt→ℂ}
lemma lowerS_pr (h:E.T.Sec (m^2*d:ℕ) 0 F) (x:Z) :
    lowerS E m d F (pr x)=F x/E.T.lead (m•x)^d:=by
  have hp:=E.T.period_lead.pull (m:ℤ)
  simp only [mul_one,natCast_zsmul] at hp
  rw [lowerS_apply,h.per.congr (pr_up (pr x)),hp.congr (pr_up (pr x))]
  push_cast
  rw [zpow_mul,zpow_natCast,mul_pow]
  field_simp [mult_ne] <;> ring
lemma raiseS_lowerS (h:E.T.Sec (m^2*d:ℕ) 0 F) :
    raiseS E m d (lowerS E m d F)=F :=
  funext fun x=>by simp [raiseS_apply,lowerS_pr h]
lemma Sects_lowerS (h:E.T.Sec (m^2*d:ℕ) 0 F) :
    lowerS E m d F∈Sects E m d:=by
  rwa [mem_Sects,raiseS_lowerS h]
variable (E m d)
def sectsEquiv:(Sects E m d) ≃ₗ[ℂ] E.T.space (m^2*d:ℕ) 0 where
  toFun f:=⟨_,mem_Sects.mp f.property⟩
  map_add' _ _:=Subtype.ext (map_add ..)
  map_smul' _ _:=Subtype.ext (map_smul ..)
  invFun F:=⟨_,Sects_lowerS F.property⟩
  left_inv _:=Subtype.ext (lowerS_raiseS ..)
  right_inv F:=Subtype.ext (raiseS_lowerS F.property)
instance:FiniteDimensional ℂ (Sects E m d) :=
  (sectsEquiv E m d).symm.finiteDimensional
lemma finrank_Sects (h:0 < m^2*d):finrank ℂ (Sects E m d)=m^2*d:=by
  rw [(sectsEquiv E m d).finrank_eq, ← Nat.cast_inj (R:=ℤ)]
  exact E.T.rr 0 (by exact_mod_cast h)
lemma raiseS_mul (d' f g) :
    raiseS E m (d+d') (f*g)=raiseS E m d f*raiseS E m d' g:=by
  funext x
  simp only [raiseS_apply,Pi.mul_apply,pow_add]
  ring
lemma Sects.one:1∈Sects E m 0:=by
  rw [mem_Sects,mul_zero,Nat.cast_zero]
  exact (E.T.sec_const 1).congr fun x=>by simp [raiseS_apply]
variable {E m d}
lemma Sects.mul {d'} (hf:f∈Sects E m d) (hg:g∈Sects E m d') :
    f*g∈Sects E m (d+d'):=by
  rw [mem_Sects,raiseS_mul,mul_add,Nat.cast_add]
  exact ((mem_Sects.mp hf).mul (mem_Sects.mp hg)).adjust rfl (zero_add _)
lemma Sects.pow (hf:f∈Sects E m d) (n:ℕ) :
    f^n∈Sects E m (n*d):=by
  induction n with
  | zero=>simpa using Sects.one E m
  | succ n ih=>rw [pow_succ,Nat.succ_mul];exact Sects.mul ih hf
lemma Sects.pull (hf:f∈Sects E m d) (n:ℕ) :
    (fun P=>f (n•P))∈Sects E (m*n) d:=by
  rw [mem_Sects]
  refine (((mem_Sects.mp hf).pull_nat n).adjust (by push_cast;ring) (smul_zero n)).congr ?_
  intro x
  simp only [raiseS_apply,map_nsmul,mul_smul]
variable (E m d) (w:World)
def feeS (f:Pt→ℂ) (P:Pt) :=
  w.v (f P)*green E w (m•P)^d
lemma feeS_pr (f x) :
    feeS E m d w f (pr x) =
      w.v (raiseS E m d f x)/E.weight w (m^2*d:ℕ) 0 x:=by
  rw [feeS,raiseS_apply,map_mul,map_pow,v_lead,E.weight_zero,map_nsmul,E.logN_nsmul]
  push_cast
  rw [mul_right_comm _ _ (E.logN ..),mul_comm _ (d:ℝ),Real.exp_nat_mul]
  rw [mul_pow]
  field_simp
lemma feeS_nonneg (f P):0≤feeS E m d w f P:=by
  exact mul_nonneg (w.v.nonneg _) (pow_nonneg (green_pos ..).le _)
lemma feeS_le_iff (f P r) :
    feeS E m d w f P≤r↔w.v (f P)≤r/green E w (m•P)^d :=
  (le_div_iff₀ (pow_pos (green_pos ..) _)).symm
@[simp] lemma feeS_eq_zero (f P) :
    feeS E m d w f P=0↔f P=0:=by
  simp [feeS,(green_pos E w _).ne']
lemma feeS_mul (d' f g P) :
    feeS E m (d+d') w (f*g) P=feeS E m d w f P*feeS E m d' w g P:=by
  simp only [feeS,Pi.mul_apply,map_mul,pow_add]
  ring
lemma feeS_pow (n:ℕ) (f P) :
    feeS E m (n*d) w (f^n) P=feeS E m d w f P^n:=by
  simp [feeS,pow_mul',mul_pow]
lemma feeS_smul (c:ℂ) (f P) :
    feeS E m d w (c•f) P=w.v c*feeS E m d w f P:=by
  rw [feeS,feeS,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]
lemma feeS_sum {ι:Type*} (s:Finset ι) (f:ι→Pt→ℂ) (P:Pt) {r:ℝ}
    (hr:0≤r) (h:∀ i∈s,feeS E m d w (f i) P≤r) :
    feeS E m d w (∑ i∈s,f i) P≤w.loss s.card*r:=by
  simp only [feeS_le_iff] at *
  rw [Finset.sum_apply,mul_div_assoc]
  exact w.v_sum _ _ (div_nonneg hr (pow_nonneg (green_pos ..).le _)) h
lemma feeS_ultra [Mist.Ultra w.v] (f g P) :
    feeS E m d w f P ≤ max (feeS E m d w g P) (feeS E m d w (f-g) P) ∧
    feeS E m d w g P ≤ max (feeS E m d w f P) (feeS E m d w (f-g) P) ∧
    feeS E m d w (f-g) P ≤ max (feeS E m d w f P) (feeS E m d w g P):=by
  simp only [feeS,Pi.sub_apply]
  have h:=pow_pos (green_pos E w (m•P)) d
  simp only [← max_mul_of_nonneg _ _ h.le]
  have a:=Mist.Ultra.na (v:=w.v) (g P) (f P-g P)
  have b:=w.v_sub (f P) (f P-g P)
  have c:=w.v_sub (f P) (g P)
  rw [add_sub_cancel] at a
  rw [sub_sub_cancel,World.loss_ultra w,one_mul] at b
  rw [World.loss_ultra w,one_mul] at c
  exact ⟨mul_le_mul_of_nonneg_right a h.le,mul_le_mul_of_nonneg_right b h.le,
    mul_le_mul_of_nonneg_right c h.le⟩
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Function
variable {E:Geo} {m d:ℕ} {f g:Pt→ℂ}
private lemma zero_of_factor {ι:Type*} [Fintype ι] {R:ι→Pt} {c:ℝ} {w:World}
    (hc:0<c) (e:∀ P,feeS E m d w f P=c * ∏ i,E.delta w (P - R i)) (P) :
    f P=0 ↔ ∃ i,R i=P:=by
  rw [← feeS_eq_zero E m d w,e]
  simp [hc.ne',Finset.prod_eq_zero_iff,sub_eq_zero,eq_comm (a:=P)]
lemma Sects.factor (hf:f∈Sects E m d) (hne:f≠0) (w:World) :
    ∃ R:Fin (m^2*d)→Pt,(∀ P,f P=0 ↔ ∃ i,R i=P) ∧
      ∃ c>0, ∀ P,feeS E m d w f P=c * ∏ i,E.delta w (P - R i):=by
  obtain ⟨n,R,c,hn,hc,h⟩:=E.cost_factor w (mem_Sects.mp hf)
    ((map_ne_zero_iff _ (raiseS_injective ..)).mpr hne)
  obtain rfl:n=m^2*d:=by exact_mod_cast hn.symm
  have e (P):feeS E m d w f P=c * ∏ i,E.delta w (P - R i):=by
    obtain ⟨x,rfl⟩:=pr_surjective P
    rw [feeS_pr,h]
  exact ⟨R,zero_of_factor hc e,c,hc,e⟩
lemma Sects.factor_one (hf:f∈Sects E 1 d) (hne:f≠0) (w:World) :
    ∃ R:Fin d→Pt,(∀ P,f P=0 ↔ ∃ i,R i=P) ∧
      ∃ c>0, ∀ P,feeS E 1 d w f P=c * ∏ i,E.delta w (P - R i):=by
  have h:=Sects.factor hf hne w
  rwa [one_pow,one_mul] at h
lemma Sects.finite_zeros (hf:f∈Sects E m d) (hne:f≠0) :
    {P | f P=0}.Finite:=by
  obtain ⟨R,h,_⟩:=Sects.factor hf hne (.inf 1)
  exact (Set.finite_range R).subset fun P=>(h P).mp
variable {ι:Type*} [Fintype ι]
structure SplitS (E:Geo) (m d:ℕ) (f:Pt→ℂ) (R:ι→Pt):Prop where
  mem:f∈Sects E m d
  ne:f≠0
  card:Fintype.card ι=m^2*d
  inj:Injective R
  zero:∀ i,f (R i)=0
namespace SplitS
variable {R:ι→Pt}
lemma factor (h:SplitS E m d f R) (w:World) :
    ∃ c>0, ∀ P,feeS E m d w f P=c * ∏ i,E.delta w (P - R i):=by
  obtain ⟨S,hS,c,hc,e⟩:=Sects.factor h.mem h.ne w
  choose k hk using fun i=>(hS _).mp (h.zero i)
  have hb:Bijective k:=by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun i j eq=>h.inj (by rw [← hk,← hk,eq]),by rw [h.card,Fintype.card_fin]⟩
  refine ⟨c,hc,fun P => ?_⟩
  rw [e, ← Equiv.prod_comp (Equiv.ofBijective k hb)]
  simp [hk]
lemma eq_zero (h:SplitS E m d f R) (P) :
    f P=0 ↔ ∃ i,R i=P:=by
  obtain ⟨c,hc,e⟩:=h.factor (.inf 1)
  exact zero_of_factor hc e P
lemma smul (h:SplitS E m d f R) {a:ℂ} (ha:a≠0) :
    SplitS E m d (a•f) R where
  mem:=Submodule.smul_mem _ _ h.mem
  ne:=smul_ne_zero ha h.ne
  card:=h.card
  inj:=h.inj
  zero i:=by simp [h.zero]
lemma unique (h:SplitS E m d f R) (hg:g∈Sects E m d)
    (hz:∀ i,g (R i)=0) {P} (hne:f P≠0) (he:g P=f P) :
    g=f:=by
  by_contra hc
  have hs:SplitS E m d (g-f) R :=
    ⟨Submodule.sub_mem _ hg h.mem,sub_ne_zero.mpr hc,h.card,h.inj,
      fun i=>by simp [hz,h.zero]⟩
  exact hne ((h.eq_zero P).mpr ((hs.eq_zero P).mp (sub_eq_zero.mpr he)))
lemma proportional (h:SplitS E m d f R) (hg:g∈Sects E m d)
    (hz:∀ i,g (R i)=0):∃ a:ℂ,g=a•f:=by
  rcases eq_or_ne g 0 with rfl|hne
  · exact ⟨0,by simp⟩
  obtain ⟨P,hP⟩:∃ P,g P≠0:=Function.ne_iff.mp hne
  have hp:f P≠0:=by
    rw [Ne,h.eq_zero]
    rintro ⟨i,rfl⟩
    exact hP (hz i)
  refine ⟨_,(h.smul (div_ne_zero hP hp)).unique hg hz (P:=P) ?_ ?_⟩ <;> simp [hp,hP]
lemma exists_of_sum (E:Geo) (m d:ℕ) (R:ι→Pt)
    (hc:Fintype.card ι=m^2*d) (hsum : ∑ i,R i=0) :
    ∃ f∈Sects E m d,f≠0 ∧ ∀ P,f P=0 ↔ ∃ i,R i=P:=by
  let z i := -(R i).up
  have hz:pr 0=pr (∑ i,z i):=by simp [z,map_sum,hsum]
  let F x:=(∏ i,E.T.psi (z i) x)*phase (0 - ∑ i,z i) x^2
  have hF:E.T.Sec (m^2*d:ℕ) 0 F :=
    ((Theta.Sec.prod (s:=Finset.univ) (fun i _=>E.T.sec_psi (z i))).relabel hz).adjust
      (by simp [hc]) rfl
  have he (P):lowerS E m d F P=0 ↔ ∃ i,R i=P:=by
    simp [lowerS_apply,F,z,div_eq_zero_iff,Finset.prod_eq_zero_iff,←sub_eq_add_neg,
      sub_eq_zero,eq_comm (a:=P)]
  refine ⟨_,Sects_lowerS hF,?_,he⟩
  obtain ⟨P,hP⟩:=(Set.finite_range R).exists_notMem
  intro e
  exact hP ((he P).mp (by rw [e];rfl))
lemma exists_split (E:Geo) (m d:ℕ) (R:ι→Pt)
    (hc:Fintype.card ι=m^2*d) (hinj:Injective R) (hsum : ∑ i,R i=0) :
    ∃ f,SplitS E m d f R:=by
  obtain ⟨f,hf,hne,he⟩:=exists_of_sum E m d R hc hsum
  exact ⟨f,hf,hne,hc,hinj,fun i=>(he _).mpr ⟨i,rfl⟩⟩
lemma exists_normalized (E:Geo) (m d:ℕ) (R:ι→Pt)
    (hc:Fintype.card ι=m^2*d) (hinj:Injective R) (hsum : ∑ i,R i=0)
    (P:Pt) (hp:∀ i,R i≠P) :
    ∃ f,SplitS E m d f R∧f P=1:=by
  obtain ⟨f,hf⟩:=exists_split E m d R hc hinj hsum
  have ne:f P≠0:=(hf.eq_zero P).not.mpr (not_exists.mpr hp)
  exact ⟨_,hf.smul (inv_ne_zero ne),by simp [ne]⟩
end SplitS
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
variable {E:Geo} {w:World} [Mist.Ultra w.v]
private lemma delta_mid {P Q} (h:E.rho w Q<E.rho w P) :
    E.delta w P^2=E.delta w (P+Q)*E.delta w (P-Q):=by
  rcases eq_or_ne Q 0 with rfl|hq
  · simp [sq]
  have hp:P≠0:=by exact fun z=>by rw [z,Model.rho_zero] at h;exact h.not_ge (E.rho_nonneg ..)
  rw [← E.chordal w hp hq,E.delta_small w (h.trans_le (E.rho_le_one ..))]
  have hy:=E.rho_x w hq
  have hx:=E.rho_x w hp
  have u:max 1 (w.v (E.T.x P)) < max 1 (w.v (E.T.x Q)):=by
    by_contra! hle
    have hi:=mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h (E.rho_nonneg ..) (by decide:2≠0))
      (zero_lt_one.trans_le (le_max_left 1 (w.v (E.T.x P))))
    exact ((mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans_lt hi).ne (hy.trans hx.symm)
  have hl:=lt_of_le_of_lt (le_max_left _ _) u
  have ll:1<w.v (E.T.x Q):=by simpa using hl
  rw [max_eq_right ll.le] at u hy
  have xy:=((le_max_right _ _).trans_lt u)
  have hv:w.v (E.T.x P - E.T.x Q)=w.v (E.T.x Q):=by
    rw [sub_eq_add_neg,Mist.Ultra.na.add_eq_max_of_ne w.v.map_neg
      (show w.v (E.T.x P)≠w.v (-E.T.x Q) by rw [w.v.map_neg];exact xy.ne),
      w.v.map_neg,max_eq_right xy.le]
  rw [hv,mul_assoc,hy,mul_one]
lemma delta_add_lt {P Q} (h:E.rho w Q<E.rho w P) :
    E.delta w (P+Q)≤E.delta w P:=by
  let D:={X | E.rho w X<E.rho w P}
  let S:=(fun X=>E.delta w (P+X)) '' D
  let M:=sSup S
  have bd (X) (hx:X∈D):E.delta w (P+X)≤M:=by
    have hb:BddAbove S:=⟨E.slack w,by rintro _ ⟨_,_,rfl⟩;exact E.delta_le ..⟩
    exact le_csSup hb ⟨X,hx,rfl⟩
  have hM:M≤Real.sqrt (M*E.delta w P):=by
    refine csSup_le ⟨_,Q,h,rfl⟩ ?_
    rintro _ ⟨X,hx,rfl⟩
    change E.rho w X<E.rho w P at hx
    apply Real.le_sqrt_of_sq_le
    rw [delta_mid (Q:=X) (by have a:=(E.rho_add_rules w P X).2.1;rw [World.loss_ultra w,one_mul] at a;exact hx.trans_le ((le_max_iff.mp a).resolve_right hx.not_ge)),add_sub_cancel_right,add_assoc]
    exact mul_le_mul_of_nonneg_right
      (bd _ (show E.rho w (X+X)<E.rho w P by exact (E.rho_ultra w X X).trans_lt (max_lt hx hx)))
      (E.delta_nonneg ..)
  apply (bd Q h).trans
  have hn:=(E.delta_nonneg ..).trans (bd Q h)
  have a:=Real.sq_sqrt (mul_nonneg hn (E.delta_nonneg w P))
  nlinarith [E.delta_nonneg w P,Real.sqrt_nonneg (M*E.delta w P)]
lemma delta_add_le {P Q} (h:E.rho w Q≤E.rho w P) (hQ:E.rho w Q<1) :
    E.delta w (P+Q)≤E.delta w P:=by
  rcases h.lt_or_eq with h|h
  · exact delta_add_lt h
  · rw [E.delta_small w (by exact (E.rho_ultra w P Q).trans_lt (max_lt (h ▸ hQ) hQ)),E.delta_small w (by exact h ▸ hQ)]
    exact (E.rho_ultra w P Q).trans (max_le le_rfl h.le)
variable {m d:ℕ} {f g:Pt→ℂ}
omit [Mist.Ultra w.v] in
private lemma ne_of_probe {P Q}
    (hlt:feeS E m d w f P<feeS E m d w f Q) :
    f≠0:=by
  rintro rfl
  simp [feeS] at hlt
lemma Sects.root_near (hf:f∈Sects E m d) {P Q}
    (hQ:E.rho w (Q-P)<1) (hlt:feeS E m d w f P<feeS E m d w f Q) :
    ∃ R,f R=0∧E.rho w (R-P)<E.rho w (Q-P):=by
  obtain ⟨R,hR,c,hc,e⟩:=Sects.factor hf (ne_of_probe hlt) w
  by_contra! hn
  rw [e,e] at hlt
  apply hlt.not_ge
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _=>E.delta_nonneg ..)
    (fun i _ => ?_)) hc.le
  rw [show Q-R i=(P-R i)+(Q-P) by abel]
  refine delta_add_le ?_ hQ
  rw [E.rho_sub_swap w P]
  exact hn _ ((hR _).mpr ⟨i,rfl⟩)
lemma probe_of_approx {P Q}
    (hp:feeS E m d w g P<feeS E m d w g Q)
    (h1:feeS E m d w (f-g) P<feeS E m d w g Q)
    (h2:feeS E m d w (f-g) Q<feeS E m d w g Q) :
    feeS E m d w f P<feeS E m d w f Q:=by
  have p:=(feeS_ultra E m d w f g P).1.trans_lt (max_lt hp h1)
  exact p.trans_le ((le_max_iff.mp (feeS_ultra E m d w f g Q).2.1).resolve_right h2.not_ge)
lemma Sects.split_near (hf:f∈Sects E m d)
    {ι:Type*} [Fintype ι] [Nonempty ι] (R:ι→Pt) {r:ℝ}
    (hc:Fintype.card ι=m^2*d)
    (hr:r<1)
    (hsep:Pairwise fun i j=>r≤E.rho w (R i - R j))
    (probe:∀ i, ∃ P,E.rho w (P-R i)≤r ∧
      feeS E m d w f (R i)<feeS E m d w f P) :
    ∃ S:ι→Pt,SplitS E m d f S ∧
      (∀ i,E.rho w (S i - R i)<r) ∧
      (∀ i X,f X=0→E.rho w (X-R i)<r→X=S i):=by
  choose P hP hp using probe
  choose S hz hs using fun i=>Sects.root_near hf ((hP i).trans_lt hr) (hp i)
  have close:=fun i=>(hs i).trans_le (hP i)
  have uniq (i j:ι) (h:E.rho w (S i - R j)<r):i=j:=by
    by_contra ne
    have t:=hsep ne
    dsimp only at t
    rw [show R i - R j=(S i - R j) - (S i - R i) by abel] at t
    have u:=(E.rho_sub_rules w (S i - R j) (S i - R i)).1
    rw [World.loss_ultra w,one_mul] at u
    exact t.not_gt (u.trans_lt (max_lt h (close i)))
  have split:SplitS E m d f S :=
    ⟨hf,ne_of_probe (hp (Classical.ofNonempty)),hc,
      fun i j h=>uniq i j (h.symm ▸ close j),hz⟩
  refine ⟨S,split,close,fun i X hX h => ?_⟩
  obtain ⟨j,rfl⟩:=(split.eq_zero X).mp hX
  rw [uniq j i h]
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Filter Topology
structure Disk (E:Geo) (w:World) where
  center:Pt
  r:ℝ
  pos:0<r
  small:w.loss 2*r≤1
namespace Disk
variable {E:Geo} {w:World} (D:Disk E w) {P Q:Pt} {f g:FF E} {A B:ℝ}
def dist (P):=E.rho w (P - D.center)
instance:Membership Pt (Disk E w):=⟨fun D P=>D.dist P<D.r⟩
lemma mem_iff:P∈D↔E.rho w (P - D.center)<D.r:=Iff.rfl
lemma mem:D.center∈D:=by simp [mem_iff,D.pos]
lemma le_one:D.r≤1:=by exact (le_mul_of_one_le_left D.pos.le (by rcases w.loss_cases 2 with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> norm_num)).trans D.small
def shell:Filter Pt:=comap D.dist (𝓝[<] D.r)
lemma near:∀ᶠ P in D.shell,P∈D:=tendsto_comap self_mem_nhdsWithin
lemma dist_lim:Tendsto D.dist D.shell (𝓝 D.r) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds
lemma far {a:ℝ} (ha:a<D.r):∀ᶠ P in D.shell,a<E.rho w (P - D.center) :=
  D.dist_lim.eventually (lt_mem_nhds ha)
lemma avoid (Q):∀ᶠ P in D.shell,P≠Q:=by
  by_cases h:Q∈D
  · exact (D.far (D.mem_iff.mp h)).mono fun P hp=>by rintro rfl;exact lt_irrefl _ hp
  · exact D.near.mono fun P hp=>by rintro rfl;exact h hp
lemma generic:D.shell≤cofinite:=by
  exact le_cofinite_iff_eventually_ne.mpr D.avoid
section Ultra
variable [Mist.Ultra w.v]
lemma eq_disk (hp:P∈D) (Q):Q∈D↔E.rho w (Q-P)<D.r:=by
  rw [D.mem_iff] at *
  have h:Q-D.center=(Q-P)+(P-D.center):=by abel
  rw [h]
  constructor <;> intro h' <;> first
  | (have u:=(E.rho_add_rules w (Q-P) (P-D.center)).2.1;rw [World.loss_ultra w,one_mul] at u;exact u.trans_lt (max_lt h' hp))
  | exact (E.rho_ultra w _ _).trans_lt (max_lt h' hp)
private lemma shell_neBot_fin:D.shell.NeBot:=by
  have:=E.rim_neBot w D.pos D.le_one
  apply Filter.Tendsto.neBot (f:=fun z=>pr z+D.center) (x:=E.rim w D.r)
  rw [shell,tendsto_comap_iff]
  simpa [Function.comp_def,dist] using
    (show Tendsto (fun z=>E.rho w (pr z)) (E.rim w D.r) (𝓝[<] D.r) from tendsto_comap)
lemma delta_const (hQ:Q∉D) (hp:P∈D) :
    E.delta w (P-Q)=E.delta w (D.center-Q):=by
  have h:D.r≤E.rho w (Q-D.center):=le_of_not_gt hQ
  have h':D.r≤E.rho w (Q-P):=le_of_not_gt ((D.eq_disk hp Q).not.mp hQ)
  rw [D.mem_iff] at hp
  apply le_antisymm
  · rw [show P-Q=D.center-Q+(P-D.center) by abel]
    exact delta_add_lt (by rw [E.rho_sub_swap w D.center];exact hp.trans_le h)
  · rw [show D.center-Q=P-Q+(D.center-P) by abel]
    exact delta_add_lt (by rw [E.rho_sub_swap w D.center,E.rho_sub_swap w P Q];exact hp.trans_le h')
lemma delta_shell (hp:P∈D) (hQ:Q∈D) :
    ∀ᶠ X in D.shell,E.delta w (P-Q)≤E.delta w (X-Q):=by
  have hp':=(D.eq_disk hQ P).mp hp
  filter_upwards [D.near,D.far hp',D.far (D.mem_iff.mp hQ)] with X hx hx' hx''
  rw [E.delta_small w (hp'.trans_le D.le_one),
    E.delta_small w (((D.eq_disk hQ X).mp hx).trans_le D.le_one)]
  rw [show X-D.center=(X-Q)+(Q-D.center) by abel] at hx' hx''
  have k:=E.rho_ultra w (X-Q) (Q-D.center)
  exact (hx'.trans_le ((le_max_iff.mp k).resolve_right hx''.not_ge)).le
lemma max_shell_fin (hf:∀ Q∈D,f.Reg Q) (hp:P∈D) :
    ∀ᶠ X in D.shell,w.v (f.eval P)≤w.v (f.eval X):=by
  rcases eq_or_ne (f.eval P) 0 with h|h
  · exact Eventually.of_forall fun X=>by rw [h,map_zero];exact w.v.nonneg _
  obtain ⟨d,hd⟩:=exists_div (jump_zero_iff.mpr h).ne
  have hp0:=(hd P).unique (jump_zero_iff.mpr h)
  obtain ⟨c,hc,hf'⟩:=hd.green_eq w
  let cost (Q X:Pt):=d Q•Real.log (E.delta w (X-Q))
  have:∀ᶠ X in D.shell, ∀ Q∈d.support,cost Q P≤cost Q X:=by
    rw [eventually_all_finset]
    intro Q hQ
    have ne:P≠Q:=by rintro rfl;exact Finsupp.mem_support_iff.mp hQ hp0
    by_cases hQ':Q∈D
    · filter_upwards [D.delta_shell hp hQ'] with X hx
      exact smul_le_smul_of_nonneg_left (Real.log_le_log
        (E.delta_pos w (sub_ne_zero.mpr ne)) hx) ((hd Q).van_iff.mp (hf Q hQ'))
    filter_upwards [D.near] with X hx
    simp only [cost,D.delta_const hQ' hp,D.delta_const hQ' hx,le_refl]
  filter_upwards [this,(Divisor.generic_zero d).filter_mono D.generic] with X hx hx0
  rw [hf' P hp0,hf' X hx0]
  apply mul_le_mul_of_nonneg_left _ hc.le
  simp only [Divisor.green,Real.exp_le_exp,Divisor.extend_apply]
  exact Finset.sum_le_sum hx
end Ultra
private lemma maximum_inf {s:ℂ ≃+* ℂ} (D:Disk E (.inf s))
    (hf:∀ Q∈D,f.Reg Q) (hp:P∈D)
    (hb:∀ᶠ X in D.shell, ‖s (f.eval X)‖ ≤ B) :
    ‖s (f.eval P)‖ ≤ B:=by
  obtain ⟨r,hr,hr'⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp (eventually_comap.mp hb)
  obtain ⟨R,hrR,hR⟩:=exists_between (max_lt (D.mem_iff.mp hp) hr)
  obtain ⟨hpR,hrR⟩:=max_lt_iff.mp hrR
  have Rpos:=(E.rho_nonneg ..).trans_lt hpR
  let C:=E.T.chart.symm
  let U:=C ⁻¹' Metric.closedBall 0 R
  have hU:IsCompact U:=C.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall ..)
  let a:=E.auto s D.center
  let Q (t:ℂ):=(E.auto s).symm (inc E a t)
  have q t:E.auto s (Q t)=inc E a t:=(E.auto s).apply_symm_apply _
  have eq (t) (ht : ‖C t‖ ≤ R):D.dist (Q t) = ‖C t‖ := by
    rw [dist,E.rho_inf,map_sub,q]
    simp only [inc,a,add_sub_cancel_left]
    apply norm_pr
    have h:=D.small
    rw [World.loss_inf] at h
    exact ht.trans (by linarith)
  let F (t:ℂ):=(galois s f).eval (inc E a t)
  have hd:DifferentiableOn ℂ F (closure U):=by
    rw [hU.isClosed.closure_eq]
    intro t ht
    have ht' : ‖C t‖ ≤ R:=by simpa [U] using ht
    have hq:D.dist (Q t)<D.r:=by rw [eq t ht'];exact ht'.trans_lt hR
    have hf':(galois s f).Reg (inc E a t):=by rw [← q,reg_galois];exact hf _ hq
    exact (analytic hf').differentiableAt.differentiableWithinAt
  have hb' (t) (ht:t∈frontier U) : ‖F t‖ ≤ B:=by
    have h:=C.continuous.frontier_preimage_subset _ ht
    rw [frontier_closedBall _ Rpos.ne'] at h
    have ht' : ‖C t‖ = R:=by simpa using h
    unfold F
    rw [← q,eval_galois]
    exact hr' (show R∈Set.Ioo r D.r from ⟨hrR,hR⟩) _ ((eq t ht'.le).trans ht')
  let t:=C.symm (E.auto s (P-D.center)).up
  have ht:t∈U:=by simpa [U,t,Pt.norm_up,E.rho_inf] using hpR.le
  have h:inc E a t=E.auto s P:=by simp [inc,a,t,C,pr_up]
  have:=Complex.norm_le_of_forall_mem_frontier_norm_le hU.isBounded
    ⟨hd.mono subset_closure,hd.continuousOn⟩ hb' (subset_closure ht)
  simpa only [F,h,eval_galois] using this
lemma maximum (hf:∀ Q∈D,f.Reg Q) (hp:P∈D)
    (hb:∀ᶠ X in D.shell,w.v (f.eval X)≤B) :
    w.v (f.eval P)≤B:=by
  cases w with
  | inf=>exact D.maximum_inf hf hp hb
  | fin =>
    have:=D.shell_neBot_fin
    obtain ⟨_,a,b⟩:=((D.max_shell_fin hf hp).and hb).exists
    exact a.trans b
instance:D.shell.NeBot:=by
  by_contra! h
  have:=D.maximum (fun Q _=>reg_one Q) D.mem (B:=0) (by simp [h])
  norm_num at this
structure Holds (f:FF E) (B:ℝ):Prop where
  reg:∀ {P},P∈D→f.Reg P
  le:∀ {P},P∈D→w.v (f.eval P)≤B
lemma holds_of_shell (hf:∀ Q∈D,f.Reg Q)
    (hb:∀ᶠ X in D.shell,w.v (f.eval X)≤B) :
    D.Holds f B:=⟨hf _,fun hp=>D.maximum hf hp hb⟩
variable {D}
lemma Holds.mono (h:D.Holds f A) (hab:A≤B):D.Holds f B :=
  ⟨h.reg,fun hp=>(h.le hp).trans hab⟩
lemma Holds.center (h:D.Holds f A):w.v (f.eval D.center)≤A:=h.le D.mem
lemma Holds.nonneg (h:D.Holds f A):0≤A:=(w.v.nonneg _).trans h.center
lemma Holds.mul (h:D.Holds f A) (k:D.Holds g B):D.Holds (f*g) (A*B):=by
  refine ⟨fun hp=>(h.reg hp).times (k.reg hp), ?_⟩
  intro P hp
  rw [eval_mul (h.reg hp) (k.reg hp),map_mul]
  exact mul_le_mul (h.le hp) (k.le hp) (w.v.nonneg _) h.nonneg
lemma Holds.pow (h:D.Holds f A) (n:ℕ):D.Holds (f^n) (A^n):=by
  refine ⟨fun hp=>(h.reg hp).power _, ?_⟩
  intro P hp
  rw [eval_pow,map_pow]
  exact pow_le_pow_left₀ (w.v.nonneg _) (h.le hp) _
lemma holds_constant {c} (hc:w.v c≤B):D.Holds (constant c) B :=
  ⟨fun _=>reg_constant .., fun _=>by simpa⟩
lemma Holds.sub (h:D.Holds f A) (k:D.Holds g A):D.Holds (f-g) (w.loss 2*A):=by
  refine ⟨fun hp=>(h.reg hp).sub (k.reg hp), ?_⟩
  intro P hp
  rw [eval_sub (h.reg hp) (k.reg hp)]
  exact (w.v_sub ..).trans (mul_le_mul_of_nonneg_left
    (max_le (h.le hp) (k.le hp)) (by rcases w.loss_cases 2 with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> norm_num))
lemma Holds.restrict (h:D.Holds f A) {D':Disk E w} (sub:∀ P∈D',P∈D):D'.Holds f A :=
  ⟨fun hp=>h.reg (sub _ hp),fun hp=>h.le (sub _ hp)⟩
lemma Holds.shift (h:D.Holds f A) (Q) {D':Disk E w} (sub:∀ P∈D',P+Q∈D) :
    D'.Holds (FF.shift Q f) A :=
  ⟨fun hp=>(reg_shift ..).mpr (h.reg (sub _ hp)),
    fun hp=>by simpa using h.le (sub _ hp)⟩
lemma Holds.over (h:D.Holds f A) {c:ℝ}
    (reg:∀ P∈D,(f/g).Reg P) (hc:0<c)
    (hg:∀ b,b<c → ∀ᶠ X in D.shell,b≤w.v (g.eval X)) :
    D.Holds (f/g) (A/c):=by
  refine ⟨reg _, ?_⟩
  intro P hp
  apply (le_div_iff₀ hc).mpr
  apply le_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
    Tendsto id (𝓝[<] c) (𝓝 c)).const_mul _)
  filter_upwards [Ioo_mem_nhdsLT hc] with b hb
  apply (le_div_iff₀ hb.1).mp
  apply D.maximum reg hp
  filter_upwards [D.near,hg b hb.2] with X hx hx'
  rw [eval_div (h.reg hx) (jump_zero_iff.mpr (w.v.pos_iff.mp (hb.1.trans_le hx'))),map_div₀]
  exact div_le_div₀ h.nonneg (h.le hx) hb.1 hx'
variable (D)
def half:Disk E w :=
  ⟨D.center,D.r/w.loss 2,div_pos D.pos (by rcases w.loss_cases 2 with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> norm_num),by rw [mul_div_cancel₀ _ (by rcases w.loss_cases 2 with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> norm_num)];exact D.le_one⟩
@[simp] lemma half_r:D.half.r=D.r/w.loss 2:=rfl
@[simp] lemma half_center:D.half.center=D.center:=rfl
lemma half_sub (P) (hp:P∈D.half):P∈D:=by
  rw [mem_iff,half_r,half_center] at hp
  rw [mem_iff]
  exact hp.trans_le (div_le_self D.pos.le (by rcases w.loss_cases 2 with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> norm_num))
def recenter (P:Pt):Disk E w:={ D with center:=P }
@[simp] lemma recenter_r (P):(D.recenter P).r=D.r:=rfl
@[simp] lemma recenter_center (P):(D.recenter P).center=P:=rfl
lemma half_sub' (hp:P∈D.half) (Q) (hq:Q∈D.half.recenter P):Q∈D:=by
  simp only [mem_iff,recenter_center,recenter_r,half_center,half_r] at hp hq ⊢
  rw [show Q-D.center=Q-P+(P-D.center) by abel]
  have lt:0<w.loss 2:=by rcases w.loss_cases 2 with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> norm_num
  apply (E.rho_add w _ _).trans_lt
  rw [mul_comm,←lt_div_iff₀ lt]
  exact max_lt hq hp
end Disk
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Filter
variable {E:Geo} {w:World} {P Q:Pt} {M:ℝ}
lemma x_upper (E:Geo) (w:World) (P) :
    w.v ((x E).eval P)*E.rho w P^2≤E.slack w^3:=by
  rw [eval_x]
  have hs:=zero_le_one.trans (E.one_le_slack w)
  have h:=pow_le_pow_left₀ (E.rho_nonneg w P) (E.delta_compare w P).2 2
  rw [mul_pow] at h
  apply (mul_le_mul_of_nonneg_left h (w.v.nonneg _)).trans
  convert mul_le_mul_of_nonneg_left (E.delta_xy w P).1 (pow_nonneg hs 2) using 1 <;> ring
lemma y_upper (E:Geo) (w:World) (P) :
    w.v ((y E).eval P)*E.rho w P^3≤E.slack w^8:=by
  rw [eval_y]
  have hs:=zero_le_one.trans (E.one_le_slack w)
  have h:=pow_le_pow_left₀ (E.rho_nonneg w P) (E.delta_compare w P).2 3
  rw [mul_pow] at h
  apply (mul_le_mul_of_nonneg_left h (w.v.nonneg _)).trans
  convert mul_le_mul_of_nonneg_left (E.delta_xy w P).2 (pow_nonneg hs 3) using 1 <;> ring
lemma x_lower (hne:P≠0) (hp:E.rho w P*E.slack w^32<1) :
    1≤w.v ((x E).eval P)*E.rho w P^2*E.slack w^3:=by
  rw [eval_x]
  have hs:=E.one_le_slack w
  have h0:=zero_le_one.trans hs
  have h:=pow_le_pow_left₀ (E.delta_nonneg w P) (E.delta_compare w P).1 2
  have u:=(E.delta_x w hne).2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
    (zero_le_one.trans (le_max_left _ _))) h0)
  have v:1 ≤ max 1 (w.v (E.T.x P))*E.rho w P^2*E.slack w^3:=by
    convert u using 1;ring
  by_cases a:1≤w.v (E.T.x P)
  · rwa [max_eq_right a] at v
  rw [max_eq_left (le_of_not_ge a),one_mul] at v
  exact (hp.not_ge (v.trans (mul_le_mul (pow_le_of_le_one (E.rho_nonneg ..) (E.rho_le_one ..)
    (by decide:2≠0)) (pow_le_pow_right₀ hs (by decide)) (pow_nonneg h0 _) (E.rho_nonneg ..)))).elim
lemma y_lower (hne:P≠0) (hp:E.rho w P*E.slack w^32<1) :
    1≤w.v ((y E).eval P)*E.rho w P^3*E.slack w^8:=by
  have h:(x E).eval P^3=(y E).eval P^2 - E.a*(x E).eval P - E.b:=by
    rw [eval_x,eval_y,show _=_ from E.on hne];ring
  have hs:=E.one_le_slack w
  have h0:=zero_le_one.trans hs
  let X:=w.v ((x E).eval P)
  let Y:=w.v ((y E).eval P)
  have xn:0≤X:=w.v.nonneg _
  have y0:0≤Y:=w.v.nonneg _
  have hl:=x_lower hne hp
  have k:E.rho w P^2*E.slack w^5<1 :=
    lt_of_le_of_lt (mul_le_mul (pow_le_of_le_one (E.rho_nonneg ..) (E.rho_le_one ..)
      (by decide:2≠0)) (pow_le_pow_right₀ hs (by decide)) (pow_nonneg h0 _) (E.rho_nonneg ..)) hp
  have xx:E.slack w^2<X:=by
    by_contra! b
    apply k.not_ge
    apply (hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b (sq_nonneg _))
      (pow_nonneg h0 3))).trans
    exact le_of_eq (by ring)
  have xo:=(one_le_pow₀ hs).trans xx.le
  have x1:=(le_self_pow₀ hs (by decide:2≠0)).trans_lt xx
  have u:=w.v_sub ((y E).eval P^2 - E.a*(x E).eval P) (E.b:ℂ)
  have v:=w.v_sub ((y E).eval P^2) (E.a*(x E).eval P)
  rw [← h,map_pow] at u
  rw [map_pow,map_mul] at v
  have l:=(E.slack_basic w).2
  have j:=v.trans (mul_le_mul l (max_le_max le_rfl (mul_le_mul_of_nonneg_right
    (E.v_coeff w).1 xn)) ((sq_nonneg _).trans (le_max_left _ _)) h0)
  have t:=u.trans (mul_le_mul l (max_le_max j (E.v_coeff w).2)
    ((w.v.nonneg _).trans (le_max_left _ _)) h0)
  rw [mul_max_of_nonneg _ _ h0,←mul_assoc,←sq,mul_max_of_nonneg _ _ (sq_nonneg _)] at t
  have a:=(le_max_iff.mp t).resolve_right (xx.trans_le (le_self_pow₀ xo (by decide:3≠0))).not_ge
  have lt:E.slack w^2*(E.slack w*X)<X^3:=by
    convert mul_lt_mul_of_pos_right (mul_lt_mul xx x1.le (zero_lt_one.trans_le hs) (zero_le_one.trans xo)) (zero_lt_one.trans_le xo) using 1 <;> ring
  have b:=(le_max_iff.mp a).resolve_right lt.not_ge
  have q:1≤(Y*E.rho w P^3*E.slack w^8)^2:=by
    have hi:=pow_le_pow_left₀ zero_le_one hl 3
    rw [one_pow] at hi
    apply hi.trans
    calc
      _=X^3*(E.rho w P^6*E.slack w^9):=by unfold X;ring
      _≤(E.slack w^2*Y^2)*(E.rho w P^6*E.slack w^9) :=
        mul_le_mul_of_nonneg_right b (by positivity)
      _=Y^2*E.rho w P^6*E.slack w^11:=by ring
      _≤Y^2*E.rho w P^6*E.slack w^16 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide)) (by positivity)
      _=_:=by ring
  have hρ:=E.rho_nonneg w P
  exact le_of_pow_le_pow_left₀ (by decide:2≠0) (by positivity) (by rw [one_pow];exact q)
lemma xy_jump (hne:P≠0) (hp:E.rho w P*E.slack w^32<1) :
    (x E).Jump P 0∧(y E).Jump P 0:=by
  simp only [jump_zero_iff, ← w.v.pos_iff]
  constructor
  · exact lt_of_le_of_ne (w.v.nonneg _) (fun e=>by have k:=x_lower hne hp;rw [←e] at k;norm_num at k)
  · exact lt_of_le_of_ne (w.v.nonneg _) (fun e=>by have k:=y_lower hne hp;rw [←e] at k;norm_num at k)
lemma u_local (hp:E.rho w P*E.slack w^32<1) :
    (u E).Reg P ∧
      w.v ((u E).eval P)≤E.rho w P*E.slack w^12 ∧
      E.rho w P≤w.v ((u E).eval P)*E.slack w^12:=by
  rcases eq_or_ne P 0 with rfl|hne
  · exact ⟨reg_u E,by simp [(jump_u E).van.eval_eq]⟩
  obtain ⟨hx,hy⟩:=xy_jump hne hp
  rw [u,eval_div hx.reg hy]
  refine ⟨hx.reg.over hy, ?_⟩
  rw [map_div₀]
  have hs:=E.one_le_slack w
  have hp':=E.rho_pos w hne
  have hy':=w.v.pos_iff.mpr (jump_zero_iff.mp hy)
  have hs':=zero_lt_one.trans_le hs
  constructor
  · rw [div_le_iff₀ hy']
    apply le_of_mul_le_mul_right _ (pow_pos hp' 2)
    apply (x_upper E w P).trans
    have k:=mul_le_mul_of_nonneg_left (y_lower hne hp) (pow_pos hs' 4).le
    rw [mul_one] at k
    convert (pow_le_pow_right₀ hs (by decide:3≤4)).trans k using 1
    ring
  · rw [div_mul_eq_mul_div,le_div_iff₀ hy']
    apply le_of_mul_le_mul_right _ (pow_pos hp' 2)
    have k:=mul_le_mul_of_nonneg_right (x_lower hne hp) (pow_pos hs' 9).le
    rw [one_mul] at k
    convert ((y_upper E w P).trans (pow_le_pow_right₀ hs (by decide:8≤9))).trans k using 1 <;> ring
lemma param_local (hp:E.rho w (Q-P)*E.slack w^32<1) :
    (param E P).Reg Q ∧
      w.v ((param E P).eval Q)≤E.rho w (Q-P)*E.slack w^12 ∧
      E.rho w (Q-P)≤w.v ((param E P).eval Q)*E.slack w^12:=by
  simpa only [param,reg_shift,eval_shift, ← sub_eq_add_neg] using u_local hp
lemma param_jump (hp:E.rho w (Q-P)*E.slack w^32<1) (hne:Q≠P) :
    (param E P).Jump Q 0:=by
  rw [jump_zero_iff, ← w.v.pos_iff]
  exact lt_of_le_of_ne (w.v.nonneg _) (fun z=>by have k:=(param_local hp).2.2;rw [←z,zero_mul] at k;exact (E.rho_pos w (sub_ne_zero.mpr hne)).not_ge k)
lemma rho_nsmul {d:ℕ} (hs:E.slack w≤M)
    (hn:w.loss d≤M) (hd:1≤w.v (d:ℂ)*M)
    (hp:E.rho w P*M^2<1) :
    E.rho w P≤E.rho w (d•P)*M:=by
  cases w with
  | fin e =>
    rw [E.rho_exact _ d (by apply lt_of_mul_lt_mul_right _ (zero_le_one.trans ((E.one_le_slack _).trans hs));exact lt_of_le_of_lt (mul_le_mul (pow_le_of_le_one (E.rho_nonneg ..) (E.rho_le_one ..) (by decide:4≠0)) (le_self_pow₀ ((E.one_le_slack _).trans hs) (by decide:2≠0)) (zero_le_one.trans ((E.one_le_slack _).trans hs)) (E.rho_nonneg ..)) (hp.trans_le hd))]
    rw [mul_right_comm,mul_comm];exact le_mul_of_one_le_right (E.rho_nonneg ..) hd
  | inf s =>
    rw [E.rho_inf] at hp
    rw [E.rho_inf,E.rho_inf,map_nsmul]
    let Q:=E.auto s P
    have h : ‖d•Q.up‖ = d * ‖Q‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Pt.norm_up]
      simp
    have hm:2≤M:=le_trans (by simp) hs
    have eq : ‖d•Q‖ = d * ‖Q‖ := by
      simpa only [map_nsmul,pr_up,h] using
        (norm_pr (z:=d•Q.up) (by rw [h];change ‖Q‖ * M^2<1 at hp;rw [World.loss_inf] at hn;have u:=mul_le_mul_of_nonneg_right (mul_le_mul (show (2:ℝ)≤M from hm) hn (Nat.cast_nonneg _) (by linarith)) (norm_nonneg Q);nlinarith))
    rw [eq]
    rw [World.inf_nat] at hd
    rw [mul_right_comm,mul_comm]
    exact le_mul_of_one_le_right (norm_nonneg _) hd
namespace Disk
variable {D:Disk E w}
def Tiny (D:Disk E w):Prop:=D.r*E.slack w^32≤1
lemma Tiny.lt (h:D.Tiny) (hp:P∈D) :
    E.rho w (P-D.center)*E.slack w^32<1:=by
  exact (mul_lt_mul_of_pos_right (D.mem_iff.mp hp) (pow_pos (zero_lt_one.trans_le (E.one_le_slack _)) _)).trans_le h
lemma Tiny.half (h:D.Tiny):D.half.Tiny:=by
  rw [Tiny,half_r]
  exact (mul_le_mul_of_nonneg_right (div_le_self D.pos.le
    (by rcases w.loss_cases 2 with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> norm_num))
    (pow_nonneg (zero_le_one.trans (E.one_le_slack _)) _)).trans h
lemma Tiny.recenter (h:D.Tiny) (P):(D.recenter P).Tiny:=h
lemma Tiny.param (h:D.Tiny):D.Holds (FF.param E D.center) (D.r*E.slack w^12) :=
  ⟨fun hp=>(param_local (h.lt hp)).1,fun hp =>
    (param_local (h.lt hp)).2.1.trans (by exact mul_le_mul_of_nonneg_right (D.mem_iff.mp hp).le (pow_nonneg (zero_le_one.trans (E.one_le_slack _)) _))⟩
end Disk
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {c:Clock G} {X Z:C.Obj} {I:NSA.Obj.{0}} [G.Small I]
open scoped Classical
open Hom
lemma sum_eq_mul_ravg [Nonempty I] (f:I→G.R) (h:Legal f) :
    Scale.sum f=G.res (hcard I) * @ravg G I (G.small_hFinite I) _ f:=by
  haveI:=Scale.Small.testable G I
  have:=G.small_hFinite I
  have hpos:1≤(hcard I:(fixed ℝ)):=by
    have n:Nonempty I:=inferInstance
    (suffices q7:∀ {I:Type},Nonempty I→Finite I→1≤((Nat.card I):ℝ) by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zp (n) (zj w2) (fun w3 w4=>(zp (this) (zy (rep_finite (w2.reidx w3))) (fun w5 w6=>(zb (zf (ple (zs (1)) (phnat (α:=ℝ) (rep_hcard ((w2.reidx w3).reidx w5)))) (fun w7=>(@q7 ((fun i=>w1 (w3.run i)) (w5.run w7)) (w4 (w5.run w7)) (w6 w7))))))))))))));intro I n this
    exact_mod_cast Nat.card_pos (α:=I)
  rw [ravg,rexpect_unif h,mul_div_cancel₀]
  have m:=G.small_mod I
  have l:1≤G.res (hcard I):=by
    rw [← Scale.res_one (G:=G)]
    exact (Scale.res_le_iff G.mod_one m).mpr (.of_le hpos)
  exact (zero_lt_one.trans_le l).ne'
lemma Clock.lost {x y:G.R} (h:G.res c.T*x≤G.res c.N*y)
    (hx:(Grow c.d x 1)):(AlmostLE c.d x y):=by
  have mb:=Grow.of_not_flip c.M_trigger.1
  have mq:=(Grow.of_not_flip c.S_trigger.2).expand (Grow.of_not_flip c.M_trigger.2)
  have bq:Grow (c.M:Hy ℝ) c.d.val 1 :=
    ((Scale.res_approx (mq.expand mb)).shrink mb).grow mq
  have bm:Grow (c.M:Hy ℝ) (G.res c.M).val 1 :=
    ((Scale.res_approx mb).shrink mb).grow (Grow.selfBound _)
  have big:Much c.d (G.res c.M^2*x) (G.res c.N):=by
    intro e
    change Grow c.d.val (G.res c.N).val ((G.res c.M).val^2*x.val) at e
    have eb:Grow (c.M:Hy ℝ) (G.res c.N).val 1 :=
      (e.expand bq).trans ((bm.powOne 2).mulOne ((show Grow c.d.val x.val 1 from hx).expand bq))
    exact c.N_trigger.2 (((Scale.res_approx c.N_mod).shrink mb).symm.grow eb)
  have pos:0<G.res c.N:=by
    have p:(1:Hy ℝ)≤c.N:=(c.N_trigger.2.lt_of_mod (Grow.refl _) (trop_hnatCast _)).le
    have l:=(Scale.res_le_iff G.mod_one c.N_mod).mpr (.of_le p)
    rw [Scale.res_one] at l
    exact zero_lt_one.trans_le l
  have a:G.res c.T=G.res c.N - (G.res c.M)^2:=by
    rw [c.T_trigger,Scale.res_sub c.N_trigger.1 (mb.powOne 2),Scale.res_pow mb]
  have e:G.res c.N*(x-y)≤(G.res c.M)^2*x:=by
    rw [a] at h;linarith only [h]
  have m:=big.mul_cancel_right (inv_ne_zero pos.ne')
  rw [mul_inv_cancel₀ pos.ne',← div_eq_mul_inv] at m
  refine AlmostLE.relax m.absLeft (abs_nonneg _) (le_trans ?_ (le_abs_self _))
  rw [le_div_iff₀ pos,mul_comm]
  exact e
namespace Convolution.Good
variable {d:I→(fixed ℕ)} {f:I→(HX.Hom X Z)}
variable {u:Beat c X} {v:Beat c Z} (h:Good c d f u v)
include h
lemma early (j:I) (hz:d j=0) (hl:∀ i,i≠j→d i≠0)
    (s t:c.Lane) (le:hval s≤hval t) :
    (Hom.eval _ (c.encode (hval s))).comp (ray c d f t) =
      if s=t then f j else 0:=by
  have ld:=h.ld
  have lf:=h.lf
  have key (i) (e:c.encode (hval s)=c.encode (hval t+d i)) :
      s=t∧d i=0:=by
    have a:hval s<c.N:=by
      have:=c.lane_bound s (h.bound i)
      (suffices q7:∀ (capture:ℕ) (s:Fin capture) (capture_1 capture_2:ℕ), ↑s+capture_1<capture_2 → ↑s<capture_2 by exact (zc (fun w0=>(zx (c.T) (zs (ℕ)) (fun w1 w2=>(zd (s) (rep_hfin w2) (fun w3 w4 w5=>(zx (d i) (zs (ℕ)) (fun w6 w7=>(zx (c.N) (zs (ℕ)) (fun w8 w9=>(zp (this) (plt (pa (rep_hval (w2.reidx w3) w5) w7) w9) (fun w10 w11=>(zb (zf (plt (rep_hval ((w2.reidx w3).reidx w10) (w5.reidx w10)) (w9.reidx w10)) (fun w12=>(@q7 ((fun i=>w1 (w3.run i)) (w10.run w12)) (w4 (w10.run w12)) (w6 (w10.run w12)) (w8 (w10.run w12)) (w11 w12))))))))))))))))));intro capture s capture capture this;omega
    have b:=congrArg hval e
    rw [c.val_encode a,c.val_encode (c.lane_bound _ (h.bound _))] at b
    generalize d i=n at *
    (suffices q7:∀ (capture:ℕ) (s t:Fin capture), ↑s ≤ ↑t → ∀ (n:ℕ), ↑s = ↑t+n→s=t∧n=0 by exact (zc (fun w0=>(zx (c.T) (zs (ℕ)) (fun w1 w2=>(zd (s) (rep_hfin w2) (fun w3 w4 w5=>(zd (t) (rep_hfin (w2.reidx w3)) (fun w6 w7 w8=>(zp (le) (ple (rep_hval ((w2.reidx w3).reidx w6) (w5.reidx w6)) (rep_hval ((w2.reidx w3).reidx w6) w8)) (fun w9 w10=>(zx (n) (zs (ℕ)) (fun w11 w12=>(zp (b) (ze (rep_hval (((w2.reidx w3).reidx w6).reidx w9) ((w5.reidx w6).reidx w9)) (pa (rep_hval (((w2.reidx w3).reidx w6).reidx w9) (w8.reidx w9)) w12)) (fun w13 w14=>(zb (zf (za (ze (((w5.reidx w6).reidx w9).reidx w13) ((w8.reidx w9).reidx w13)) (ze (w12.reidx w13) (zs (0)))) (fun w15=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run i)) (w13.run w15)) ((fun i=>(fun i=>w4 (w6.run i)) (w9.run i)) (w13.run w15)) ((fun i=>w7 (w9.run i)) (w13.run w15)) (w10 (w13.run w15)) (w11 (w13.run w15)) (w14 w15))))))))))))))))))));intro capture s t le n b;omega
  have l1:Legal (fun i=>(Hom.single (fun _:c.Time=>Z) (c.encode (hval t+d i))).comp (f i)):=fun _=>plot_fun fun P _ _ hi =>
    Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp P) (legal_auto X P)) (legal_auto Z P)) (legal_auto _ P))
      (Plot.app (Plot.app (Plot.app (Plot.app (legal_single P) (legal_auto _ P)) (plot_proof _)) (plot_fun (fun Q _ _ _=>legal_auto Z Q)))
        (Plot.app (Clock.legal_encode c P) (Lift.plot_map₂ (· + ·) (legal_auto _ P) (Plot.app (h.ld P) hi))))) (Plot.app (h.lf P) hi)
  have lZ:Legal (fun _:c.Time=>Z):=fun _=>plot_fun fun P _ _ _=>legal_auto _ P
  rw [ray,comp_sum _ l1,Hom.sum_eq_single j]
  · by_cases e:s=t
    · subst t;rw [ite_eq_left rfl,hz,show hval s+0=hval s by (suffices q7:∀ (capture:ℕ) (s:Fin capture),s.val+0=s.val by exact (zc (fun w0=>(zx (c.T) (zs (ℕ)) (fun w1 w2=>(zd (s) (rep_hfin w2) (fun w3 w4 w5=>(zb (zf (ze (pa (rep_hval (w2.reidx w3) w5) (zs (0))) (rep_hval (w2.reidx w3) w5)) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro capture s;simp]
      apply Hom.ext;intro x;rw [comp_apply,comp_apply,eval_apply,eval_single_self lZ]
    rw [ite_eq_right e]
    apply Hom.ext;intro x;simp only [comp_apply,eval_apply,Hom.zero_apply]
    exact eval_single_of_ne (fun n=>e (key j n).1) lZ
  intro i hi;apply Hom.ext;intro x
  simp only [comp_apply,eval_apply,Hom.zero_apply]
  exact eval_single_of_ne (fun n=>hl i hi (key i n).2) lZ
lemma conv_image (U:X.Sub) :
    (conv c d f).image (Sub.pi fun _=>U)=Sub.join (fun t=>(ray c d f t).image U):=by
  have ld:=h.ld
  have lf:=h.lf
  have lr:=((legal_ray c).app ld).app lf
  rw [conv,image_copi_pi (fun _=>plot_fun fun P _ _ _=>legal_auto _ P) lr (fun _=>plot_fun fun P _ _ _=>legal_auto U P)]
lemma leading (j:I) (hz:d j=0) (hl:∀ i,i≠j→d i≠0)
    (U:X.Sub) (hu:u.Stable U) :
    G.res c.T*((f j).image U).dim≤G.res c.N *
      ravg fun z=>((tuned c v d f z).image U).dim:=by
  have ld:=h.ld
  have lf:=h.lf
  have a:=h.bound_dim U hu
  have lr:=((legal_ray c).app ld).app lf
  have ltun:=((legal_tuned c v).app ld).app lf
  have lI:Legal (fun z:c.Time=>((tuned c v d f z).image U).dim):=fun _=>plot_fun fun P _ _ hz =>
    Plot.app (Plot.app (Sub.legal_dim P) (legal_auto Z P)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image P) (legal_auto _ P)) (legal_auto _ P)) (Plot.app (ltun P) hz)) (legal_auto U P))
  rw [h.conv_image,sum_eq_mul_ravg _ lI,hcard_hFin] at a
  apply le_trans _ a
  have k:(Scale.sum fun _:c.Lane=>((f j).image U).dim)=_ :=
    Scale.sum_const _
  rw [hcard_hFin] at k
  rw [← k]
  refine Sub.peel (fun s=>hval s) _ _ ?_
    (fun _=>plot_fun fun P _ _ hs=>Lift.plot_map (fun x:ℕ=>(x:ℝ)) (Prog.plot_read _ _ _ (Prog.plot_push _ _ (legal_auto _ P) hs)))
    (fun _=>plot_fun fun P _ _ hz=>Plot.app (Plot.app (Plot.app (Plot.app (legal_image P) (legal_auto _ P)) (legal_auto _ P)) (Plot.app (lr P) hz)) (legal_auto U P))
    (fun _=>plot_fun fun P _ _ _=>legal_auto _ P)
  intro s
  refine ⟨Z,Hom.eval _ (c.encode (hval s)), ?_, ?_⟩
  · intro t ne le
    rw [Hom.image_le,ker, ←preimage_comp,h.early j hz hl s t (hnatCast_le.mp le),
      ite_eq_right ne]
    intro _ _ _;simp
  rw [←image_comp,h.early j hz hl s s le_rfl,ite_eq_left rfl]
end Convolution.Good
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
namespace Convolution
open scoped Classical
open Hom
variable {I:NSA.Obj.{0}} [G.Small I]
variable {c:Clock G} {X Z:C.Obj}
private def fold (c:Clock G) (Z:C.Obj):HX.Hom (Stage Z c.N) Z :=
  Hom.copi fun _=>Hom.id Z
private def cumulative (c:Clock G) (Z:C.Obj) :
    HX.Hom (Stage Z c.N) (Stage Z c.N) :=
  Hom.copi fun t=>Hom.pi fun z=>if hval t≤hval z then Hom.id Z else 0
private lemma cumulative_single (t p:c.Time) (ht:hval p=hval t+1) :
    (cumulative c Z).comp (Hom.single (fun _=>Z) t) -
    (cumulative c Z).comp (Hom.single (fun _=>Z) p)=Hom.single (fun _=>Z) t:=by
  have lo:Legal (fun _:c.Time=>Z):=fun _=>plot_fun fun P _ _ _=>legal_auto _ P
  have lm:Legal (fun t z:c.Time=>if hval t≤hval z then Hom.id Z else 0) :=
    fun _=>plot_fun fun _ _ _ ht=>plot_fun fun P r _ hz =>
      plot_ite (Plot.app (legal_truth P) (Lift.plot_map₂ (· ≤ ·)
        (Plot.app (legal_hval P) (ht.reindex r)) (Plot.app (legal_hval P) hz)))
        (legal_auto _ P) (legal_auto _ P)
  have lc:Legal (fun t:c.Time=>Hom.pi (A:=fun _:c.Time=>Z) fun z=>if hval t≤hval z then Hom.id Z else 0) :=
    fun _=>plot_fun fun P _ _ ht =>
      Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pi P) (legal_auto _ P)) (plot_proof _)) (legal_auto Z P)) (lo P)) (Plot.app (lm P) ht)
  apply Hom.ext;intro x;apply El.pi_ext;intro z
  simp only [cumulative]
  rw [copi_comp_single lo lc,copi_comp_single lo lc,sub_apply,El.eval_sub,
    eval_pi lo (lm.app (legal_auto t)),eval_pi lo (lm.app (legal_auto p)),eval_single]
  by_cases e:z=t
  · subst z
    have:¬ hval p≤hval t:=by (suffices q7:∀ (capture:ℕ) (p t:Fin capture),p.val=t.val+1 → ¬p.val≤t.val by exact (zc (fun w0=>(zx (c.N) (zs (ℕ)) (fun w1 w2=>(zd (p) (rep_hfin w2) (fun w3 w4 w5=>(zd (t) (rep_hfin (w2.reidx w3)) (fun w6 w7 w8=>(zp (ht) (ze (rep_hval ((w2.reidx w3).reidx w6) (w5.reidx w6)) (pa (rep_hval ((w2.reidx w3).reidx w6) w8) (zs (1)))) (fun w9 w10=>(zb (zf (zn (ple (rep_hval (((w2.reidx w3).reidx w6).reidx w9) ((w5.reidx w6).reidx w9)) (rep_hval (((w2.reidx w3).reidx w6).reidx w9) (w8.reidx w9)))) (fun w11=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run w11)) ((fun i=>w4 (w6.run i)) (w9.run w11)) (w7 (w9.run w11)) (w10 w11))))))))))))))));intro capture p t ht;omega
    simp [this]
  · have h:hval t≤hval z↔hval p≤hval z:=by (suffices q7:∀ (capture:ℕ) (p t:Fin capture),p.val=t.val+1 → ∀ (z:Fin capture), ¬z=t→(t.val≤z.val↔p.val≤z.val) by exact (zc (fun w0=>(zx (c.N) (zs (ℕ)) (fun w1 w2=>(zd (p) (rep_hfin w2) (fun w3 w4 w5=>(zd (t) (rep_hfin (w2.reidx w3)) (fun w6 w7 w8=>(zp (ht) (ze (rep_hval ((w2.reidx w3).reidx w6) (w5.reidx w6)) (pa (rep_hval ((w2.reidx w3).reidx w6) w8) (zs (1)))) (fun w9 w10=>(zd (z) (rep_hfin (((w2.reidx w3).reidx w6).reidx w9)) (fun w11 w12 w13=>(zp (e) (zn (ze w13 ((w8.reidx w9).reidx w11))) (fun w14 w15=>(zb (zf (zi (ple (rep_hval (((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14) (((w8.reidx w9).reidx w11).reidx w14)) (rep_hval (((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14) (w13.reidx w14))) (ple (rep_hval (((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14) ((((w5.reidx w6).reidx w9).reidx w11).reidx w14)) (rep_hval (((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14) (w13.reidx w14)))) (fun w16=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run i)) (w11.run i)) (w14.run w16)) ((fun i=>(fun i=>(fun i=>w4 (w6.run i)) (w9.run i)) (w11.run i)) (w14.run w16)) ((fun i=>(fun i=>w7 (w9.run i)) (w11.run i)) (w14.run w16)) ((fun i=>w10 (w11.run i)) (w14.run w16)) (w12 (w14.run w16)) (w15 w16))))))))))))))))))));intro capture p t ht z e;omega
    simp [h,e]
namespace Good
variable {d:I→(fixed ℕ)} {f:I→(HX.Hom X Z)}
variable {u:Beat c X} {v:Beat c Z} (h:Good c d f u v)
include h
private lemma singles (t:c.Lane) :
    Legal (fun i=>(Hom.single (fun _:c.Time=>Z) (c.encode (hval t+d i))).comp (f i)) :=
  fun _=>plot_fun fun P _ _ hi =>
    Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp P) (legal_auto X P)) (legal_auto Z P)) (legal_auto _ P))
      (Plot.app (Plot.app (Plot.app (Plot.app (legal_single P) (legal_auto _ P)) (plot_proof _)) (plot_fun (fun Q _ _ _=>legal_auto Z Q)))
        (Plot.app (Clock.legal_encode c P) (Lift.plot_map₂ (· + ·) (legal_auto _ P) (Plot.app (h.ld P) hi))))) (Plot.app (h.lf P) hi)
private lemma folded (t:c.Lane) :
    (fold c Z).comp (ray c d f t)=HX.Hom.sum fun i=>f i:=by
  have ld:=h.ld
  have lf:=h.lf
  rw [ray,comp_sum _ (h.singles t)]
  apply Hom.sum_congr;intro
  rw [← Hom.comp_assoc,fold,copi_comp_single (fun _=>plot_fun fun P _ _ _=>legal_auto _ P)
    (fun _=>plot_fun fun P _ _ _=>legal_auto _ P),id_comp]
private lemma recovered (t p:c.Lane) (ht:hval p=hval t+1) :
    (cumulative c Z).comp (ray c d f t) - (cumulative c Z).comp (ray c d f p) =
      ray c d f t:=by
  have ld:=h.ld
  have lf:=h.lf
  unfold ray
  have l (t:c.Lane):Legal (fun i=>(cumulative c Z).comp
      ((Hom.single (fun _:c.Time=>Z) (c.encode (hval t+d i))).comp (f i))) :=
    fun _=>plot_fun fun P _ _ hi =>
      Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp P) (legal_auto X P)) (legal_auto _ P)) (legal_auto _ P))
        (legal_auto _ P)) (Plot.app (h.singles t P) hi)
  rw [comp_sum _ (h.singles t),comp_sum _ (h.singles p),←Hom.sum_sub (l t) (l p)]
  apply Hom.sum_congr;intro i
  have e:hval (c.encode (hval p+d i))=hval (c.encode (hval t+d i))+1:=by
    rw [c.val_encode (c.lane_bound _ (h.bound i)),c.val_encode (c.lane_bound _ (h.bound i))]
    (suffices q7:∀ (capture:ℕ) (p t:Fin capture),p.val=t.val+1 → ∀ (capture_1:ℕ),p.val+capture_1=t.val+capture_1+1 by exact (zc (fun w0=>(zx (c.T) (zs (ℕ)) (fun w1 w2=>(zd (p) (rep_hfin w2) (fun w3 w4 w5=>(zd (t) (rep_hfin (w2.reidx w3)) (fun w6 w7 w8=>(zp (ht) (ze (rep_hval ((w2.reidx w3).reidx w6) (w5.reidx w6)) (pa (rep_hval ((w2.reidx w3).reidx w6) w8) (zs (1)))) (fun w9 w10=>(zx (d i) (zs (ℕ)) (fun w11 w12=>(zb (zf (ze (pa (rep_hval (((w2.reidx w3).reidx w6).reidx w9) ((w5.reidx w6).reidx w9)) w12) (pa (pa (rep_hval (((w2.reidx w3).reidx w6).reidx w9) (w8.reidx w9)) w12) (zs (1)))) (fun w13=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run w13)) ((fun i=>w4 (w6.run i)) (w9.run w13)) (w7 (w9.run w13)) (w10 w13) (w11 w13))))))))))))))))));intro capture p t ht capture;omega
  apply Hom.ext;intro x
  simp only [sub_apply,comp_apply]
  simpa only [sub_apply,comp_apply] using Hom.congr (cumulative_single _ _ e) (f i x)
lemma augment (U:X.Sub) :
    G.res c.T*(((HX.Hom.sum fun i=>f i).image U).dim) ≤
      ((conv c d f).image (Sub.pi fun _=>U)).dim:=by
  have ld:=h.ld
  have lf:=h.lf
  let R:=ray c d f
  let J (m:(fixed ℕ)):=Sub.join fun t:c.Lane=>if hval t < m then (R t).image U else ⊥
  have lR:Legal R:=((legal_ray c).app ld).app lf
  have lJ:Legal J:=by unfold J;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_join w1) (legal_auto _ w1)) (plot_proof _)) (legal_auto _ w1)) (plot_fun (fun w5 w6 _ w8=>(plot_ite (Plot.app (legal_truth _) (Lift.plot_map₂ (· < ·) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) w8)) (w4.reindex w6))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image w5) (legal_auto X w5)) (legal_auto _ w5)) (Plot.app (lR w5) w8)) (legal_auto U w5)) (legal_auto _ w5))))))))
  have lU (m:Hy ℕ):Legal (fun t:c.Lane=>if hval t < m then (R t).image U else ⊥) :=
    fun _=>plot_fun fun P _ _ ht=>plot_ite (Plot.app (legal_truth _) (Lift.plot_map₂ (· < ·)
      (Plot.app (legal_hval P) ht) (legal_auto m P)))
      (Plot.app (Plot.app (Plot.app (Plot.app (legal_image P) (legal_auto X P)) (legal_auto _ P)) (Plot.app (lR P) ht)) (legal_auto U P))
      (legal_auto _ P)
  let z:=((HX.Hom.sum fun i=>f i).image U).dim
  have pref (m) (t:c.Lane) (ht:hval t < m):(R t).image U≤J m:=by
    simpa only [ite_eq_left ht] using Sub.le_join
      (fun t:c.Lane=>if hval t < m then (R t).image U else ⊥) t
  have step (m) (hm:m<c.T):z≤(J (m+1)).dim - (J m).dim:=by
    have a:z≤((fold c Z).image (J (m+1))).dim:=by
      obtain ⟨t,ht⟩:∃ t:c.Lane,hval t < m+1:=by
        (suffices q7:∀ (m capture:ℕ),m<capture → ∃ (t:Fin capture),t.val < m+1 by exact (zc (fun w0=>(zx (m) (zs (ℕ)) (fun w1 w2=>(zx (c.T) (zs (ℕ)) (fun w3 w4=>(zp (hm) (plt w2 w4) (fun w5 w6=>(zb (zf (zw (rep_hfin (w4.reidx w5)) (fun w7 w8 w9 w10=>(plt (rep_hval ((w4.reidx w5).reidx w8) w10) (pa ((w2.reidx w5).reidx w8) (zs (1)))))) (fun w7=>(@q7 (w1 (w5.run w7)) (w3 (w5.run w7)) (w6 w7))))))))))))));intro m capture hm;exact ⟨⟨m,hm⟩,by simp⟩
      rw [show z=((((fold c Z).comp (R t)).image U)).dim by rw [h.folded]]
      rw [image_comp];exact Sub.dim_mono (image_mono _ (pref _ _ ht))
    have b:J m≤(cumulative c Z).image (J (m+1)⊓(fold c Z).ker):=by
      refine Sub.join_le ?_ (lU m)
      intro t;split
      · next ht =>
        obtain ⟨p,hp⟩:∃ p:c.Lane,hval p=hval t+1:=by
          (suffices q7:∀ (capture:ℕ) (t:Fin capture) (m:ℕ),t.val < m→m<capture → ∃ (p:Fin capture),p.val=t.val+1 by exact (zc (fun w0=>(zx (c.T) (zs (ℕ)) (fun w1 w2=>(zd (t) (rep_hfin w2) (fun w3 w4 w5=>(zx (m) (zs (ℕ)) (fun w6 w7=>(zp (ht) (plt (rep_hval (w2.reidx w3) w5) w7) (fun w8 w9=>(zp (hm) (plt (w7.reidx w8) ((w2.reidx w3).reidx w8)) (fun w10 w11=>(zb (zf (zw (rep_hfin (((w2.reidx w3).reidx w8).reidx w10)) (fun w12 w13 w14 w15=>(ze (rep_hval ((((w2.reidx w3).reidx w8).reidx w10).reidx w13) w15) (pa (rep_hval ((((w2.reidx w3).reidx w8).reidx w10).reidx w13) (((w5.reidx w8).reidx w10).reidx w13)) (zs (1)))))) (fun w12=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w8.run i)) (w10.run w12)) ((fun i=>w4 (w8.run i)) (w10.run w12)) ((fun i=>w6 (w8.run i)) (w10.run w12)) (w9 (w10.run w12)) (w11 w12))))))))))))))))));intro capture t m ht hm;exact ⟨⟨t.val+1,by omega⟩,rfl⟩
        have t':hval t < m+1:=by (suffices q7:∀ (capture:ℕ) (t:Fin capture) (m:ℕ),t.val < m→t.val < m+1 by exact (zc (fun w0=>(zx (c.T) (zs (ℕ)) (fun w1 w2=>(zd (t) (rep_hfin w2) (fun w3 w4 w5=>(zx (m) (zs (ℕ)) (fun w6 w7=>(zp (ht) (plt (rep_hval (w2.reidx w3) w5) w7) (fun w8 w9=>(zb (zf (plt (rep_hval ((w2.reidx w3).reidx w8) (w5.reidx w8)) (pa (w7.reidx w8) (zs (1)))) (fun w10=>(@q7 ((fun i=>w1 (w3.run i)) (w8.run w10)) (w4 (w8.run w10)) (w6 (w8.run w10)) (w9 w10))))))))))))))));intro capture t m ht;omega
        have p':hval p < m+1:=by (suffices q7:∀ (capture:ℕ) (p t:Fin capture),p.val=t.val+1 → ∀ (m:ℕ),t.val < m→p.val < m+1 by exact (zc (fun w0=>(zx (c.T) (zs (ℕ)) (fun w1 w2=>(zd (p) (rep_hfin w2) (fun w3 w4 w5=>(zd (t) (rep_hfin (w2.reidx w3)) (fun w6 w7 w8=>(zp (hp) (ze (rep_hval ((w2.reidx w3).reidx w6) (w5.reidx w6)) (pa (rep_hval ((w2.reidx w3).reidx w6) w8) (zs (1)))) (fun w9 w10=>(zx (m) (zs (ℕ)) (fun w11 w12=>(zp (ht) (plt (rep_hval (((w2.reidx w3).reidx w6).reidx w9) (w8.reidx w9)) w12) (fun w13 w14=>(zb (zf (plt (rep_hval ((((w2.reidx w3).reidx w6).reidx w9).reidx w13) (((w5.reidx w6).reidx w9).reidx w13)) (pa (w12.reidx w13) (zs (1)))) (fun w15=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run i)) (w13.run w15)) ((fun i=>(fun i=>w4 (w6.run i)) (w9.run i)) (w13.run w15)) ((fun i=>w7 (w9.run i)) (w13.run w15)) (w10 (w13.run w15)) (w11 (w13.run w15)) (w14 w15))))))))))))))))))));intro capture p t hp m ht;omega
        intro s y hy
        obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
        refine mem_image.mpr ⟨R t x - R p x, ?_, ?_⟩
        · rw [Sub.mem_inf,mem_ker]
          refine ⟨Sub.sub_mem _ (pref _ _ t' (mem_image_of_mem _ hx))
            (pref _ _ p' (mem_image_of_mem _ hx)), ?_⟩
          rw [apply_sub, ← comp_apply, ← comp_apply,h.folded,h.folded,sub_self]
        · rw [apply_sub, ← comp_apply, ← comp_apply, ← Hom.sub_apply,h.recovered t p hp]
      · exact bot_le
    have c':=(Sub.dim_mono b).trans (dim_image_le ..)
    linarith only [a,c',(fold c Z).dim_inf_ker_add_image (J (m+1))]
  rw [h.conv_image]
  have start:=(J 0).dim_nonneg
  calc
    _=Scale.sum fun _:HFin c.T=>z:=by rw [Scale.sum_const,hcard_hFin]
    _≤Scale.sum fun t:HFin c.T=>(J (hval t+1)).dim - (J (hval t)).dim :=
      Scale.sum_mono (by exact (fun w0=>(plot_fun (fun w1 _ w3 _=>(legal_auto z w1))))) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_sub w1) (Plot.app (Plot.app (Sub.legal_dim w1) (legal_auto _ w1)) (Plot.app (lJ w1) (Lift.plot_map₂ (· + ·) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4)) (legal_auto _ w1))))) (Plot.app (Plot.app (Sub.legal_dim w1) (legal_auto _ w1)) (Plot.app (lJ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))))) fun t=>step (hval t) (by (suffices q7:∀ (capture:ℕ) (t:Fin capture),t.val<capture by exact (zc (fun w0=>(zx (c.T) (zs (ℕ)) (fun w1 w2=>(zd (t) (rep_hfin w2) (fun w3 w4 w5=>(zb (zf (plt (rep_hval (w2.reidx w3) w5) (w2.reidx w3)) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro capture t;exact t.isLt)
    _=(J c.T).dim - (J 0).dim:=Legal.sum_step (f:=fun i=>(J i).dim) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Sub.legal_dim w1) (legal_auto _ w1)) (Plot.app (lJ w1) w4)))))) _
    _≤_:=(sub_le_self _ start).trans (Sub.dim_mono (Sub.join_mono (by intro t;split;exact le_rfl;exact bot_le) (lU c.T)))
end Good
end Convolution
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
namespace Stage
variable (p:Stage)
set_option maxRecDepth 4096 in
lemma s_exp:p.e.s=Real.exp (-(p.N^40)):=rfl
set_option maxRecDepth 4096 in
lemma zmin_exp:p.e.zmin=Real.exp p.L:=rfl
set_option maxRecDepth 4096 in
lemma M_exp:p.e.M=Real.exp (p.L^20):=rfl
set_option maxRecDepth 4096 in
lemma eps_exp:p.e.eps=Real.exp (-(p.L^30)):=rfl
set_option maxRecDepth 4096 in
lemma N_to_L:p.N^5000000≤p.L:=by
  have e:(p.N^500)^10000≤p.L:=p.gap
  rwa [←pow_mul] at e
set_option maxRecDepth 4096 in
lemma NpowL {a:ℕ} (ha:a≤5000000):p.N^a≤p.L :=
  (pow_le_pow_right₀ p.N1 ha).trans p.N_to_L
set_option maxRecDepth 4096 in
lemma NleL:p.N≤p.L:=by simpa only [pow_one] using p.NpowL (a:=1) (by decide)
set_option maxRecDepth 4096 in
lemma L1:1≤p.L:=p.N1.trans p.NleL
set_option maxRecDepth 4096 in
lemma Lbig:(2:ℝ)^40≤p.L:=p.Nbig.trans p.NleL
set_option maxRecDepth 4096 in
lemma Lpay {c:ℝ} {a b:ℕ} (hc:c≤2^40) (h:a<b):c*p.L^a≤p.L^b:=by
  refine (mul_le_mul_of_nonneg_right (hc.trans p.Lbig) (pow_pos p.L_pos a).le).trans ?_
  rw [mul_comm, ←pow_succ]
  exact pow_le_pow_right₀ p.L1 h
set_option maxRecDepth 4096 in
lemma s_rule_any (a:ℕ) (ha:(a:ℝ)≤2^40):p.e.s≤1/p.L^a:=by
  rw [p.s_exp,Real.exp_neg,one_div]
  apply inv_anti₀ (pow_pos p.L_pos a)
  apply (pow_le_pow_left₀ p.L_pos.le p.compact a).trans
  rw [←Real.exp_nat_mul,Real.exp_le_exp]
  change (a:ℝ)*p.N≤p.N^40
  simpa only [pow_one] using p.powPay (a:=1) (b:=40) ha (by decide)
lemma s_rule:0<p.e.s∧p.e.s≤1/p.L^100000 :=
  ⟨Real.exp_pos _,p.s_rule_any 100000 (by norm_num)⟩
set_option maxRecDepth 4096 in
lemma zmin_rule :
    1/p.e.s^100000≤p.e.zmin:=by
  rw [p.s_exp,p.zmin_exp,Real.exp_neg,inv_pow,one_div,inv_inv,←Real.exp_nat_mul,Real.exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  exact (p.powPay (b:=41) (by norm_num) (by decide)).trans (p.NpowL (by decide))
set_option maxRecDepth 4096 in
lemma M_rule :
    p.e.zmin^100000≤p.e.M:=by
  rw [p.zmin_exp,p.M_exp,←Real.exp_nat_mul,Real.exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  simpa only [pow_one] using p.Lpay (c:=100000) (a:=1) (b:=20) (by norm_num) (by decide)
set_option maxRecDepth 4096 in
lemma eps_rule :
    0<p.e.eps∧p.e.eps≤1/p.e.M^100000:=by
  refine ⟨Real.exp_pos _,?_⟩
  rw [p.eps_exp,p.M_exp,Real.exp_neg,← Real.exp_nat_mul,one_div,
    inv_le_inv₀ (Real.exp_pos _) (Real.exp_pos _),Real.exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  exact p.Lpay (by norm_num) (by decide)
set_option maxRecDepth 4096 in
lemma margin_rule:p.e.margin=p.e.s^100:=rfl
set_option maxRecDepth 4096 in
lemma dust_rule:p.e.dust=p.e.s^1000:=rfl
set_option maxRecDepth 4096 in
lemma guard_rule:p.e.guard=p.e.s^5:=rfl
set_option maxRecDepth 4096 in
lemma delta_rule:p.e.delta=p.e.eps*p.e.s^20:=rfl
set_option maxRecDepth 4096 in
lemma valid:p.e.Valid:=by
  have z1:1≤p.e.zmin:=by rw [p.zmin_exp];exact Real.one_le_exp p.L_pos.le
  have m1:1≤p.e.M:=z1.trans ((le_self_pow₀ z1 (by decide:100000≠0)).trans p.M_rule)
  refine ⟨?_,p.s_rule.1, ?_, ?_,(le_self_pow₀ z1 (by decide:100000≠0)).trans p.M_rule,p.eps_rule.1, ?_⟩
  · rw [p.cast_d]
    exact (show (1000:ℝ)≤p.N by linarith only [p.Nbig]).trans (le_self_pow₀ p.N1 (by decide))
  · rw [p.cast_d, ←pow_mul]
    have h:p.N^(200*2)≤p.L^100000 :=
      (p.NpowL (by decide)).trans (le_self_pow₀ p.L1 (by decide))
    exact (mul_le_mul h p.s_rule.2 p.s_rule.1.le (pow_pos p.L_pos _).le).trans_eq (mul_one_div_cancel (pow_pos p.L_pos _).ne')
  · rw [p.s_exp,p.zmin_exp,Real.exp_neg,inv_pow,one_div,inv_inv,←Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    exact (p.powPay (b:=41) (by norm_num) (by decide)).trans (p.NpowL (by decide))
  · have u:p.e.M^10≤p.e.M^100000:=pow_le_pow_right₀ m1 (by decide)
    rw [mul_comm]
    exact (mul_le_mul u p.eps_rule.2 p.eps_rule.1.le (by positivity)).trans_eq (mul_one_div_cancel (by positivity))
set_option maxRecDepth 4096 in
lemma grid_budget:(1/p.e.s^10000)^p.e.d≤p.e.zmin:=by
  rw [p.s_exp,p.zmin_exp,Real.exp_neg,inv_pow,one_div,inv_inv,←Real.exp_nat_mul,
    ←Real.exp_nat_mul,Real.exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  rw [p.cast_d,mul_left_comm,←pow_add]
  exact (p.powPay (b:=241) (by norm_num) (by decide)).trans (p.NpowL (by decide))
set_option maxRecDepth 4096 in
lemma cat_reserve:1/p.e.s^100000≤(2:ℝ)^p.cat:=by
  rw [p.s_exp,Real.exp_neg,inv_pow,one_div,inv_inv]
  conv_rhs=>rw [←Real.exp_log (show (0:ℝ)<2 by norm_num)]
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,Real.exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  rw [p.cast_cat]
  linarith only [p.powPay (c:=200000) (a:=40) (b:=90) (by norm_num) (by decide),mul_le_mul_of_nonneg_left logtwo.1.le (pow_pos p.N_pos 90).le]
set_option maxRecDepth 4096 in
lemma lane_budget:(2:ℝ)^p.e.d≤p.e.zmin :=
  (pow_le_pow_left₀ zero_le_two (by
    have e:p.e.s≤1/2:=p.s_rule.2.trans (one_div_le_one_div_of_le (by norm_num)
      ((show (2:ℝ)≤p.L by linarith only [p.Lbig]).trans (le_self_pow₀ p.L1 (by decide))))
    have es:p.e.s^10000≤p.e.s:=by simpa only [pow_one] using pow_le_pow_of_le_one p.s_rule.1.le (by linarith only [e]) (show 1≤10000 by decide)
    rw [le_div_iff₀ (pow_pos p.s_rule.1 _)]
    linarith only [e,es]) p.e.d).trans p.grid_budget
end Stage
end OAI.NumberTheory.EllipticRank.Geo
end
