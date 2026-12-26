import Conjectures.Bsd.ClosureOaiPort07.OAI_LinearAlgebra_TensorProduct_Induction
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase12
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Conjectures.Bsd.ClosureDotPort02.HwGeoPriceCore
import Conjectures.Bsd.ClosureDotPort02.HwGeoTensorLayout
import Mathlib.Data.EReal.Operations
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase01
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase03
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase04
import Mathlib.Data.EReal.Inv

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_W_Tag -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField
open scoped TensorProduct Pointwise

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

namespace Spectrum
variable {S : Scene} {α : Type}

namespace Model

variable (M : Model S (Cp p)) (F : Frame S)

lemma oe_eq (U : Set F.M) :
    M.oe (K:=K) F U = Over.lmap (M.wact.e F U).toAddMonoidHom :=
  AddMonoidHom.ext fun _ =>
    Over.ext (RingOfIntegers.basis K) fun _ => by simp [coord_oe]

@[simp] lemma oe_tmul (U : Set F.M) (x : W p M.A) (y : 𝓞 K) :
    M.oe F U (x ⊗ₜ y) = M.wact.e F U x ⊗ₜ y := by simp [M.oe_eq]

lemma oe_inter {U V : Set F.M} (hU : IsCell U) (hV : IsCell V) (x : Over K (W p M.A)) :
    M.oe F U (M.oe F V x) = M.oe F (U ∩ V) x :=
  Over.ext (RingOfIntegers.basis K) fun _ => by
    simp only [coord_oe, M.wact.inter F hU hV]


lemma oe_scalar_mul (U : Set F.M) (c : Over K (Ainf p)) (x : Over K (W p M.A)) :
    M.oe F U (Over.map (W.scalar M.A) c * x) =
      Over.map (W.scalar M.A) c * M.oe F U x := by
  induction c using TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ h g => simp [add_mul,h,g]
  | tmul a b =>
    induction x using TensorProduct.inductionWithZero with
    | zero => simp
    | add _ _ h g => simp only [map_add,mul_add,h,g]
    | tmul d e =>
      rw [Over.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        M.oe_tmul, M.oe_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      have eq := (M.wact.e F U).map_smul a d
      simp only [Algebra.smul_def,M.algebraMap_apply] at eq
      rw [eq]

lemma oe_ofR_mul (U : Set F.M) (c : 𝓞 K) (x : Over K (W p M.A)) :
    M.oe F U (Over.ofR _ c * x) = Over.ofR _ c * M.oe F U x := by
  simpa using M.oe_scalar_mul F U (Over.ofR _ c) x

end Model

end Spectrum

namespace WPrism

variable {v : FinEmb K p} {J : ℤ} (P : WPrism v J)
variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

lemma overMap_eq (x : P.T) :
    P.overMap A x = Over.map (W.scalar A) (Over.map P.map x) := by
  rw [Over.map_map]
  rfl


variable [IsGalois ℚ K]

lemma mem_branch_self (j : Shift J) (n : ℕ) (x : Over K (W p A)) :
    x ∈ W.branch v j.val ^ n ↔ P.overMap A (P.β (j,1)) ^ n ∣ x :=
  P.mem_branch_pow (j,1) n x

/-- A test for any one tag using station's central polynomial. -/
lemma mem_branch_self_test (j : Shift J) (n : ℕ) (c : P.T)
    (hc : Over.ofL K (P.Xi j) ^ n = P.β (j,1) ^ n * c) (x : Over K (W p A)) :
    x ∈ W.branch v j.val ^ n ↔
      Over.ofL K (P.wmap A (P.Xi j)) ^ n ∣ P.overMap A c * x := by
  rw [P.mem_branch_self]
  have e : Over.ofL K (P.wmap A (P.Xi j)) ^ n =
      P.overMap A c * P.overMap A (P.β (j,1)) ^ n := by
    rw [mul_comm, ← map_pow (P.overMap A), ← map_mul, ← hc, map_pow, overMap, Over.map_ofL]
  have hr := (Over.regular_ofL K (P.Xi_regular (A:=A) j)).pow n
  rw [e] at hr ⊢
  constructor
  · exact mul_dvd_mul_left _
  · rintro ⟨z,hz⟩
    exact ⟨z, hr.of_mul_left.left (by simpa [mul_assoc] using hz)⟩

end WPrism


namespace Spectrum
variable {S : Scene} {α γ : Type}

namespace World
variable (w : World S p α)

lemma overVal_const (c : Over K (Ainf p)) :
    w.overVal (fun _ => c) = Over.map (W.scalar w.M.A) c :=
  Over.ext (RingOfIntegers.basis K) fun i => by
    rw [coord_overVal, Over.coord_map, ← w.M.algebraMap_apply]
    exact w.x.wval.commutes _

lemma signal_eq (f : α → 𝓞 K) :
    w.signal f = w.overVal (fun a => Over.ofR _ (f a)) :=
  Over.ext (RingOfIntegers.basis K) fun _ => by simp [coord_signal, coord_overVal]

lemma signal_const (c : 𝓞 K) :
    w.signal (fun _ => c) = Over.ofR _ c := by
  rw [signal_eq,overVal_const,Over.map_ofR]

lemma signal_map (f : α → γ) (g : γ → 𝓞 K) :
    (w.map f).signal g = w.signal (g ∘ f) :=
  Over.ext (RingOfIntegers.basis K) fun _ => by
    rw [coord_signal]
    refine Eq.trans ?_ (w.coord_signal _ _ _).symm
    exact w.x.wval_map ..

lemma tag_map (f : α → γ) (g : γ → 𝓞 K) (v : FinEmb K p) (F : Frame S) (U) (n) :
    (w.map f).Tag F U v n g ↔ w.Tag F U v n (g ∘ f) := by rw [Tag,signal_map]; rfl


variable {w} {v : FinEmb K p} {F : Frame S} {U : Set F.M}
variable [IsGalois ℚ K]

private abbrev j0 : WPrism.Shift 0 := ⟨0,le_rfl⟩

private lemma tag_test (P : WPrism v 0) (n : ℕ) (c : P.T)
    (hc : Over.ofL K (P.Xi j0) ^ n = P.β (j0,1) ^ n * c)
    (f : α → 𝓞 K) :
    w.Tag F U v n f ↔ ∀ i, w.Xi n F U
      (fun a => Over.coord (RingOfIntegers.basis K) i
        (Over.map P.map c * Over.ofR _ (f a))) := by
  have h := P.mem_branch_self_test j0 n c hc (w.M.oe F U (w.signal f))
  rw [P.overMap_eq, ← w.M.oe_scalar_mul, ← w.overVal_const,
    w.signal_eq, ← map_mul, ← map_pow, Over.ofL_dvd (RingOfIntegers.basis K)] at h
  have hd (x : W p w.M.A) :
      P.wmap w.M.A (P.Xi j0) ^ n ∣ x ↔ W.scalar w.M.A (W.xi p) ^ n ∣ x := by
    have hs (z : W p w.M.A) : P.wmap _ (P.Xi j0) ∣ z ↔ W.scalar _ (W.xi p) ∣ z := by
      rw [P.Xi_dvd, W.xi_dvd]
    exact ⟨dvd_trans (pow_dvd_pow_of_dvd ((hs _).mp dvd_rfl) _),
      dvd_trans (pow_dvd_pow_of_dvd ((hs _).mpr dvd_rfl) _)⟩
  simp only [hd,Model.coord_oe,coord_overVal] at h
  rw [Tag, w.signal_eq]
  exact h


variable [PrismAPI]

lemma Carries.tag {w' : World S p γ} {n} {f : α → 𝓞 K} {g : γ → 𝓞 K}
    (h : w.Carries f w' g) (hu : IsCell U) (hb : HBd U) :
    w.Tag F U v n f → w'.Tag F U v n g := by
  obtain ⟨P,_⟩ := PrismAPI.fine v 0 1 one_pos
  have hd : P.β (j0,1) ∣ Over.ofL K (P.Xi j0) := by
    rw [← P.prod_beta]
    exact Finset.dvd_prod_of_mem (fun σ => P.β (j0,σ)) (Finset.mem_univ _)
  obtain ⟨c,hc⟩ := pow_dvd_pow_of_dvd hd n
  rw [tag_test P n c hc, tag_test P n c hc]
  intro hf i
  exact h.xi n F U hu hb
    (fun y => Over.coord (RingOfIntegers.basis K) i
      (Over.map P.map c * Over.ofR _ y)) (hf i)

theorem tagRules : TagRules S p := ⟨fun h => h.tag⟩


lemma Tag.subcell {n} {f : α → 𝓞 K} (hf : w.Tag F U v n f)
    {V} (hU : IsCell U) (hV : IsCell V) (h : V ⊆ U) :
    w.Tag F V v n f := by
  obtain ⟨P,_⟩ := PrismAPI.fine v 0 1 one_pos
  obtain ⟨z,hz⟩ := (P.mem_branch_self j0 n _).mp hf
  apply (P.mem_branch_self j0 n _).mpr
  rw [← Set.inter_eq_self_of_subset_left h, ← w.M.oe_inter F hV hU, hz,
    ← map_pow, P.overMap_eq, w.M.oe_scalar_mul]
  exact dvd_mul_right _ _

lemma tag_mul_cancel {c : 𝓞 K} (hc : c ≠ 0) (n) (f : α → 𝓞 K) :
    w.Tag F U v n (fun a => c * f a) ↔ w.Tag F U v n f := by
  obtain ⟨P,_⟩ := PrismAPI.fine v 0 1 one_pos
  simp only [Tag]
  have h (x : Over K (W p w.M.A)) := P.mem_branch_self j0 n x
  dsimp only [j0] at h
  rw [show (fun a => c * f a) = (fun _ => c) * f from rfl, map_mul, signal_const,
    w.M.oe_ofR_mul, h, h]
  constructor
  · intro hx
    apply P.beta_cancel _ (Over.ofR _ c)
    · rw [P.eval_ofR]
      exact (map_ne_zero _).mpr ((map_ne_zero _).mpr (fun e => hc (Subtype.ext e)))
    · simpa [WPrism.overMap] using hx
  · exact fun hx => dvd_mul_of_dvd_right hx _

end World

end Spectrum


namespace W
variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

def overPhi (i : ℤ) : Over K (W p A) →+* Over K (W p A) :=
  Over.map (phi i).toRingHom

omit [NumberField K] in
lemma overPhi_neg (i) (x : Over K (W p A)) :
    overPhi (-i) (overPhi i x) = x := by
  induction x using TensorProduct.inductionWithZero with
  | tmul a b => simp [overPhi, phi_phi]
  | _ => simp_all

omit [NumberField K] in
lemma overPhi_eval (v : FinEmb K p) (i j) (x : Over K (W p A)) :
    branchEval v j (overPhi i x) = branchEval v (j+i) x := by
  induction x using TensorProduct.inductionWithZero with
  | tmul a b => simp [overPhi]
  | _ => simp_all

omit [NumberField K] in
private lemma overPhi_branch_imp {v : FinEmb K p} {j n} {x : Over K (W p A)} (i)
    (h : x ∈ branch v (j+i) ^ n) :
    overPhi i x ∈ branch v j ^ n := by
  have e : Ideal.map (overPhi i) (branch (A:=A) v (j+i)) ≤ branch v j := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rwa [Ideal.mem_comap, mem_branch, overPhi_eval, ← mem_branch]
  exact (pow_le_pow_left' e n) (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h)


omit [NumberField K] in
lemma overPhi_branch (v : FinEmb K p) (i j n) (x : Over K (W p A)) :
    overPhi i x ∈ branch v j ^ n ↔ x ∈ branch v (j+i) ^ n := by
  refine ⟨fun h => ?_,overPhi_branch_imp _⟩
  rw [← overPhi_neg i x]
  exact overPhi_branch_imp _ (by simpa)

end W

namespace Spectrum

variable {S : Scene} {α : Type} (M : Model S (Cp p)) (w : World S p α)

lemma Model.oe_phi (F : Frame S) {U} (h : IsCell U) (i : ℤ) (x : Over K (W p M.A)) :
    W.overPhi i (M.oe F U x) = M.oe F (((p.val:ℝ)^i) • U) (W.overPhi i x) := by
  induction x using TensorProduct.inductionWithZero with
  | tmul a b => simp [W.overPhi, M.phi_e F h]
  | _ => simp_all

@[simp] lemma World.overPhi_signal (f : α → 𝓞 K) (i) :
    W.overPhi i (w.signal f) = w.signal f :=
  Over.ext (RingOfIntegers.basis K) fun _ => by
    simp [W.overPhi, coord_signal, Model.Symbol.phi_wval]

lemma World.tag_iff_shift (F : Frame S) {U} (h : IsCell U) (v : FinEmb K p)
    (n : ℕ) (i : ℤ) (f : α → 𝓞 K) :
    w.Tag F (((p.val:ℝ)^i) • U) v n f ↔
      w.M.oe F U (w.signal f) ∈ W.branch v i ^ n := by
  simpa only [w.M.oe_phi F h, overPhi_signal, Tag, zero_add] using
    W.overPhi_branch v i 0 n (w.M.oe F U (w.signal f))

end Spectrum

end OAI.NumberTheory.RankCircuits
end
end
end

/- OAI_NumberTheory_RankCircuits_W_Carry -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum.World

open W Set Filter Topology
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes} {α : Type}
  {w w' : World S p α} {F : Frame S} {U : Set F.M}
  {f : α → Ainf p} {n : ℕ} {e : ℝ}

private def con (r : Cp p) : Word S (Cp p) α := .leaf fun _ => r

private lemma eval_con (w : World S p α) (r) :
    w.x.eval (con r) = algebraMap (Cp p) w.M.A r :=
  w.x.val.commutes r

private lemma pow_word (v : Word S (Cp p) α) (k : ℕ) :
    ∃ z, ∀ w : World S p α, w.x.eval z = w.x.eval v ^ k := by
  induction k with
  | zero => exact ⟨con 1,fun w => by rw [eval_con,map_one,pow_zero]⟩
  | succ k ih =>
    obtain ⟨z,h⟩ := ih
    exact ⟨.mul z v,fun w => by rw [Model.Symbol.eval,h,pow_succ]⟩

private abbrev QuotientOf (F : Frame S) (U : Set F.M) (f : α → Ainf p) (n : ℕ)
    (w : World S p α) (y : W p w.M.A) :=
  w.proj F U f = scalar w.M.A (xi p) ^ n * y


private lemma tail_word (F : Frame S) {U} (hu : IsCell U) (f : α → Ainf p)
    (n i : ℕ) (j : ℤ) (hj : j < 0) :
    ∃ v, ∀ w y, QuotientOf F U f n w y →
      w.x.eval v = ghost j (D^[i] y) := by
  induction i generalizing j with
  | zero =>
    refine ⟨.mul (con (ghost j (xi p) ^ n)⁻¹)
      (.cut F _ (hu.smul (Model.scale_pos p j)) (.leaf (fun a => ghost j (f a)))), ?_⟩
    intro w y hy
    rw [Model.Symbol.eval,eval_con,Model.Symbol.eval,Model.Symbol.eval,
      ← w.x.ghost_wval,← w.M.ghost_e F hu]
    change _ * ghost j (w.proj F U f) = _
    rw [hy,map_mul,map_pow,ghost_scalar,← map_pow (algebraMap _ _),← mul_assoc,← map_mul,
      inv_mul_cancel₀ (pow_ne_zero n (xi_ghost_ne hj.ne)),map_one,one_mul]
    rfl
  | succ i ih =>
    obtain ⟨v,hv⟩ := ih j hj
    obtain ⟨u,hu⟩ := ih (j + -1) (by omega)
    obtain ⟨z,hz⟩ := pow_word u p.val
    refine ⟨.mul (con (p.val : Cp p)⁻¹) (.add v (.mul (con (-1)) z)), ?_⟩
    intro w y hy
    simp only [Model.Symbol.eval,eval_con,hz,hv _ _ hy,hu _ _ hy,Function.iterate_succ_apply']
    rw [ghost_eq _ (D _),seq_D,ghost_eq,ghost_eq]
    simp [delta,shift,Algebra.smul_def,sub_eq_add_neg]



private lemma telescope (F : Frame S) {U} (hu : IsCell U) (f : α → Ainf p)
    (n m i : ℕ) :
    ∃ v, ∀ w y, QuotientOf F U f n w y →
      ‖ghost 0 (D^[i] y) - w.x.eval v‖ ≤ ((p.val : ℝ)⁻¹) ^ m := by
  induction m generalizing i with
  | zero =>
    refine ⟨con 0,fun w y hy => ?_⟩
    rw [eval_con,map_zero,sub_zero,pow_zero]
    exact norm_ghost_le ..
  | succ m ih =>
    obtain ⟨u,hu'⟩ := tail_word F hu f n i (-1) (by decide)
    obtain ⟨z,hz⟩ := pow_word u p.val
    obtain ⟨v,hv⟩ := ih (i+1)
    refine ⟨.add z (.mul (con p.val) v), ?_⟩
    intro w y hy
    have h := congrArg (ghost 0) (D_spec (D^[i] y))
    rw [map_mul,map_natCast,map_sub,map_pow,ghost_phi,zero_add] at h
    rw [Model.Symbol.eval,Model.Symbol.eval,eval_con,map_natCast,hz,hu' _ _ hy,
      ← sub_sub, ← h, ← mul_sub, norm_p_mul, ← Function.iterate_succ_apply' D, pow_succ']
    exact mul_le_mul_of_nonneg_left (hv _ _ hy) (by positivity)


private lemma quotient_support (hu : IsCell U) {y} (hy : QuotientOf F U f n w y) :
    w.M.act.e F U (ghost 0 y) = ghost 0 y := by
  have h : w.M.wact.e F U y = y := by
    apply ((xi_regular (p:=p)).pow n).left
    beta_reduce
    rw [← hy,← map_pow,← w.M.algebraMap_apply,← Algebra.smul_def,← map_smul,
      Algebra.smul_def,w.M.algebraMap_apply,map_pow,← hy]
    exact w.M.wact.idempotent F hu _
  simpa only [w.M.ghost_e F hu,zpow_zero,one_smul] using congrArg (ghost 0) h

private lemma step (F : Frame S) {U} (hu : IsCell U) (f : α → Ainf p) (n : ℕ) :
    ∃ v : ℕ → Word S (Cp p) α, ∀ (w : World S p α) (C : ℝ), 1 ≤ C →
      (w.Xi (n+1) F U f ↔ w.Xi n F U f ∧
        ∀ m : ℕ, w.N ((v m).cut F U hu) ≤ C * ((p.val : ℝ)⁻¹) ^ m) := by
  choose v hv using fun m => telescope F hu f n m 0
  refine ⟨v,fun w C hC => ?_⟩
  have approx (m : ℕ) (y) (hy : QuotientOf F U f n w y) :
      ‖ghost 0 y - w.x.eval ((v m).cut F U hu)‖ ≤ C * ((p.val : ℝ)⁻¹) ^ m := by
    rw [← quotient_support hu hy,Model.Symbol.eval,← map_sub]
    exact ((w.M.contraction F hu _).trans (hv m w y hy)).trans (le_mul_of_one_le_left
      (by positivity) hC)

  rw [Xi,pow_succ]
  constructor
  · rintro ⟨z,hz⟩
    rw [mul_assoc] at hz
    refine ⟨⟨_,hz⟩,fun m => ?_⟩
    simpa [xi_ghost_zero,N] using approx m _ hz
  · rintro ⟨⟨y,hy⟩,h⟩
    rw [hy]
    apply mul_dvd_mul_left
    rw [xi_dvd,← norm_le_zero_iff]
    have t := (inv_pow_tendsto p).const_mul C
    rw [mul_zero] at t
    apply ge_of_tendsto' t
    intro m
    simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le (approx m y hy) (h m))

lemma Shift.bound (hs : w.Shift w' e) (hu : IsCell U) (hb : HBd U) :
    ∃ C ≥ 1, ∀ v : Word S (Cp p) α,
      w'.N (v.cut F U hu) ≤ C * w.N (v.cut F U hu) := by
  obtain ⟨a,b,h⟩ := hb
  let c := max 0 (max (e*a) (e*b))
  refine ⟨Real.exp c, Real.one_le_exp_iff.mpr (le_max_left ..), hs F U hu ⟨a,b,h⟩ c ?_⟩
  intro q hq
  apply le_max_of_le_right
  rcases le_total e 0 with g|g
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left (h hq).1.le g)
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (h hq).2.le g)


lemma Shift.carry (hs : w.Shift w' e) : w.Carries id w' id where
  zero F U hu hb f := by
    rw [proj_eq_zero_iff w F hu,proj_eq_zero_iff w' F hu]
    intro h j
    have t := Model.scale_pos p j
    obtain ⟨C,hC,g⟩ := hs.bound (hu.smul t) (hb.smul t)
    exact le_antisymm ((g _).trans (by rw [h j,mul_zero])) (norm_nonneg _)
  xi n F U hu hb f := by
    induction n with
    | zero => simp [Xi]
    | succ n ih =>
      obtain ⟨v,h⟩ := step F hu (f ∘ id) n
      obtain ⟨C,hC,g⟩ := hs.bound hu hb
      rw [h w 1 le_rfl,h w' C hC]
      rintro ⟨hx,hv⟩
      exact ⟨ih hx,fun m => (g _).trans (mul_le_mul_of_nonneg_left
        (by simpa using hv m) (zero_le_one.trans hC))⟩

lemma xi_closure (hu : IsCell U) {s : Set (World S p α)} (hc : w.N ∈ closure (N '' s))
    (hs : ∀ u ∈ s, u.Xi n F U f) :
    w.Xi n F U f := by
  induction n with
  | zero => simp [Xi]
  | succ n ih =>
    obtain ⟨v,h⟩ := step F hu f n
    simp only [fun w => h w 1 le_rfl] at hs ⊢
    refine ⟨ih (fun u hu => (hs u hu).1), fun m => ?_⟩


    refine closure_minimal ?_ (isClosed_le (continuous_apply _) continuous_const) hc
    rintro _ ⟨u,hu,rfl⟩
    exact (hs u hu).2 m

lemma carries_closure {β X : Type} {x : α → X} {y : β → X} {w' : World S p β}
    (hc : w'.N ∈ closure (N '' {u | w.Carries x u y})) :
    w.Carries x w' y where
  zero F U hu hb l h := by
    rw [proj_eq_zero_iff w' F hu]
    intro j
    refine closure_minimal ?_ (isClosed_eq (continuous_apply _) continuous_const) hc
    rintro _ ⟨u,(g : w.Carries _ _ _),rfl⟩
    exact (proj_eq_zero_iff u F hu _).mp (g.zero F U hu hb l h) j
  xi n F U hu hb l h :=
    xi_closure hu hc fun _ (g : w.Carries _ _ _) => g.xi n F U hu hb l h

end OAI.NumberTheory.RankCircuits.Spectrum.World
end
end
end

/- OAI_NumberTheory_RankCircuits_W_Rules -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

namespace OAI.NumberTheory.RankCircuits.Spectrum

namespace World

theorem worldRules (S : Scene) (p : Nat.Primes) : Rules S p where
  accepts _ _ _ _ _ := hit_accepts
  hit_mono h := Hit.lower h
  hit_free _ _ _ _ _ := hit_of_deep (W.deep_nonpos le_rfl)
  shift_hit h := Shift.carry_hit h
  shift_carries := Shift.carry
  carries_closed := carries_closure
  digit := digit_readout
  quiet_hit _ _ := QuietThrough.hit
  quiet_residue := quiet_residue_tuple
  quiet_mod := quiet_residue_Cp

end World

theorem wapi_of_prism [PrismAPI] : WAPI where
  rules := World.worldRules
  tagRules _ _ := World.tagRules

end OAI.NumberTheory.RankCircuits.Spectrum
end
end

/- OAI_NumberTheory_RankCircuits_ScoreSector_Defs -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S I K X Y : Type}

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

/-- Same histogram at every site, i.e., at each site independently
the tuples of local labels differ at most by permutation. -/
def SameHist (L : Layout S X) (x y : I → X) : Prop :=
  ∀ s, ∃ e : Equiv.Perm I, ∀ i, L.rel s (x i) (y (e i))

/-- Additive score invariant on each multi-histogram. Holds for
sums of local real-valued scores. -/
def IsScore (L : Layout S X) (w : X → ℝ) : Prop :=
  ∀ ⦃I : Type⦄ [Fintype I] ⦃x y : I → X⦄,
    L.SameHist x y → ∑ i, w (x i) = ∑ i, w (y i)

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.RankCircuits.ScoreSector

/-- A sector trial on layout `L` is a finite layout with rows of words,
i.e., labels told locally how to fill a power of `L`. -/
structure Trial (L : Layout S X) where
  I : Type
  [fintypeI : Fintype I]
  [nonemptyI : Nonempty I]
  A : Type
  [finiteA : Finite A]
  M : Layout S A
  word : A → I → X
  loc (i : I) : M.Local L (fun a => word a i)

namespace Trial

instance {L : Layout S X} (x : Trial L) : Fintype x.I := x.fintypeI
instance {L : Layout S X} (x : Trial L) : Nonempty x.I := x.nonemptyI
instance {L : Layout S X} (x : Trial L) : Finite x.A := x.finiteA

variable {L : Layout S X} (t : Trial L)

/-- Length, always positive. -/
def len : ℕ := Fintype.card t.I

/-- Total score function on rows. -/
def score (w : X → ℝ) (a : t.A) : ℝ := ∑ i, w (t.word a i)

/-- Trial tensor induced from a tensor. -/
def read [CommMonoid K] (T : X → K) (a : t.A) : K := ∏ i, T (t.word a i)

/-- The defining admissibility condition for a sector trial:
the total score doesn't depend on the row. -/
def Flat (w : X → ℝ) : Prop := ∀ a b, t.score w a = t.score w b

/-- The histograms of the letters in the row are row-independent. -/
def Hist : Prop := ∀ a b, L.SameHist (t.word a) (t.word b)

/-- Per-copy value of a trial: price of the trial tensor using
`P.real`, plus score (use any nonzero row), normalized by length.
Only for use on nonzero trials (`real` defaults to zero otherwise). -/
def payoff [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (P : Price W v)
    (w : X → ℝ) (T : X → K) (a : t.A) : ℝ :=
  (P.real t.M (t.read T) + t.score w a) / t.len

/-- Change placement. -/
def map {S' : Type} (f : S → S') : Trial (L.map f) where
  I := t.I
  A := t.A
  M := t.M.map f
  word := t.word
  loc i := (t.loc i).map f

end Trial
end OAI.NumberTheory.RankCircuits.ScoreSector

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.RankCircuits.ScoreSector

/-- Sector price of a scored tensor on a layout (not necessarily
finite). Supremum over nonzero flat trials, of price plus total
score divided (as a whole) by length. -/
def sector [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (P : Price W v) (L : Layout S X) (w : X → ℝ) (T : X → K) : EReal :=
  ⨆ (t : Trial L) (_ : t.Flat w) (a : t.A) (_ : t.read T a ≠ 0),
    (t.payoff P w T a : EReal)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

/- OAI_NumberTheory_RankCircuits_ScoreSector_Basic -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! ## Basics on sector prices, scores and trials -/

section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}


namespace OAI.NumberTheory.Transcendence.Tensor.Layout

namespace SameHist
variable {x y z : I → X}

lemma refl (L : Layout S X) (x : I → X) : L.SameHist x x :=
  fun s => ⟨.refl _, fun i => L.refl s (x i)⟩

lemma symm (h : L.SameHist x y) : L.SameHist y x := fun s => by
  obtain ⟨e, he⟩ := h s
  exact ⟨e.symm, fun i => L.symm (by simpa using he (e.symm i))⟩

lemma trans (h : L.SameHist x y) (h' : L.SameHist y z) : L.SameHist x z := fun s => by
  obtain ⟨e, he⟩ := h s
  obtain ⟨f, hf⟩ := h' s
  exact ⟨e.trans f, fun i => L.trans (he i) (hf _)⟩

lemma of_map {f : S → S'} (h : (L.map f).SameHist x y) : L.SameHist x y := fun s => by
  obtain ⟨e, he⟩ := h (f s)
  exact ⟨e, fun i => he i s rfl⟩

lemma push {f : X → Y} (h : L.SameHist x y) (hf : L.Local M f) :
    M.SameHist (fun i => f (x i)) (fun i => f (y i)) := fun s => by
  obtain ⟨e, he⟩ := h s
  exact ⟨e, fun i => hf s (he i)⟩

end SameHist

namespace IsScore

lemma const (L : Layout S X) (c : ℝ) : L.IsScore (fun _ => c) :=
  fun _ _ _ _ _ => rfl

lemma add (h : L.IsScore w) (h' : L.IsScore w') :
    L.IsScore (fun x => w x + w' x) := fun _ _ _ _ e => by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h e, h' e]

lemma sub (h : L.IsScore w) (h' : L.IsScore w') :
    L.IsScore (fun x => w x - w' x) := fun _ _ _ _ e => by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h e, h' e]

lemma neg (h : L.IsScore w) : L.IsScore (fun x => -w x) := fun _ _ _ _ e => by
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, h e]

lemma const_mul (h : L.IsScore w) (c : ℝ) : L.IsScore (fun x => c * w x) := fun _ _ _ _ e => by
  rw [← Finset.mul_sum, ← Finset.mul_sum, h e]

lemma sum {J : Type*} {w : J → X → ℝ} {s : Finset J} (h : ∀ j ∈ s, L.IsScore (w j)) :
    L.IsScore (fun x => ∑ j ∈ s, w j x) := fun _ _ _ _ e =>

  Finset.sum_comm.trans ((Finset.sum_congr rfl fun j hj => h j hj e).trans Finset.sum_comm)

lemma pull {f : Y → X} (h : L.IsScore w) (hf : M.Local L f) :
    M.IsScore (fun y => w (f y)) := fun _ _ _ _ e => h (e.push hf)

lemma map (h : L.IsScore w) (f : S → S') :
    (L.map f).IsScore w := fun _ _ _ _ e => h e.of_map

end IsScore

lemma At.isScore {s : S} (h : L.At s w) : L.IsScore w := fun _ _ _ _ e => by
  obtain ⟨σ, hσ⟩ := e s
  exact Fintype.sum_equiv σ _ _ fun i => h _ _ (hσ i)

lemma isScore_atom (s : S) (w : X → ℝ) : (atom s X).IsScore w :=
  (at_atom s w).isScore

lemma Pure.prod_of_sameHist [Fintype I] [CommMonoid K] (h : L.Pure T)
    {x y : I → X} (e : L.SameHist x y) :
    ∏ i, T (x i) = ∏ i, T (y i) := by
  obtain ⟨s, c, f, hf, he⟩ := h
  simp only [he, Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_comm.trans ((Finset.prod_congr rfl ?_).trans Finset.prod_comm)
  intro i _
  obtain ⟨σ, hσ⟩ := e i
  exact Fintype.prod_equiv σ _ _ fun j => hf i _ _ (hσ j)

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.RankCircuits.ScoreSector.Trial

lemma len_pos (t : Trial L) : 0 < t.len := Fintype.card_pos

lemma cast_len_pos (t : Trial L) : 0 < (t.len : ℝ) := by exact_mod_cast t.len_pos

lemma local_word (t : Trial L) :
    t.M.Local (Layout.pi fun _ => L) t.word := fun _ _ _ h i => t.loc i _ h

variable {t : Trial L}

lemma Hist.flat (h : t.Hist) (hw : L.IsScore w) : t.Flat w :=
  fun a b => hw (h a b)

lemma flat_const (t : Trial L) (c : ℝ) : t.Flat (fun _ => c) :=
  fun _ _ => rfl

lemma score_const (t : Trial L) (c : ℝ) (a : t.A) :
    t.score (fun _ => c) a = t.len * c := by simp [score, len]

lemma score_add (t : Trial L) (w w' : X → ℝ) (a : t.A) :
    t.score (fun x => w x + w' x) a = t.score w a + t.score w' a :=
  Finset.sum_add_distrib

lemma Flat.add (h : t.Flat w) (h' : t.Flat w') : t.Flat (fun x => w x + w' x) :=
  fun a b => by rw [score_add, score_add, h a b, h' a b]

lemma Hist.read_eq [CommMonoid K] (h : t.Hist) (hT : L.Pure T) (a b : t.A) :
    t.read T a = t.read T b := hT.prod_of_sameHist (h a b)

lemma read_ne_zero_iff [Field K] {a : t.A} :
    t.read T a ≠ 0 ↔ ∀ i, T (t.word a i) ≠ 0 := by simp [read, Finset.prod_ne_zero_iff]

/-- Send letters along a local function. -/
def push (t : Trial L) {f : X → Y} (hf : L.Local M f) : Trial M where
  I := t.I
  A := t.A
  M := t.M
  word a i := f (t.word a i)
  loc i := hf.comp (t.loc i)

lemma Hist.push (h : t.Hist) {f : X → Y} (hf : L.Local M f) :
    (t.push hf).Hist := fun a b => (h a b).push hf

/-- Read letters of a finite layout. -/
def single [Finite X] (L : Layout S X) : Trial L where
  I := Unit
  A := X
  M := L
  word a _ := a
  loc _ := L.local_id

section
variable [Finite X]

lemma len_single (L : Layout S X) : (single L).len = 1 := Fintype.card_unit

lemma score_single (L : Layout S X) (w : X → ℝ) :
    (single L).score w = w := by
  funext x
  exact Fintype.sum_unique (fun _ : Unit => w x)

lemma read_single [CommMonoid K] (L : Layout S X) (T : X → K) :
    (single L).read T = T := by
  funext x
  exact Fintype.prod_unique (fun _ : Unit => T x)

lemma payoff_single [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)
    (L : Layout S X) (w : X → ℝ) (T : X → K) (x : X) :
    (single L).payoff P w T x = P.real L T + w x := by
  change (P.real L ((single L).read T) + (single L).score w x) / (single L).len = _
  rw [show (single L).read T = T from read_single L T, show (single L).score w = w from score_single L w, len_single, Nat.cast_one, div_one]

end
end OAI.NumberTheory.RankCircuits.ScoreSector.Trial

variable [Field K] {v : AbsoluteValue K ℝ}

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable (P : Price W v)

lemma sector_le {r : EReal}
    (h : ∀ t : Trial L, t.Flat w → ∀ a, t.read T a ≠ 0 → ↑(t.payoff P w T a) ≤ r) :
    P.sector L w T ≤ r := by
  unfold sector
  exact iSup_le fun t => iSup_le fun ht => iSup_le fun a => iSup_le (h t ht a)

lemma payoff_le_sector {t : Trial L} {a : t.A} (ht : t.Flat w) (ha : t.read T a ≠ 0) :
    (t.payoff P w T a : EReal) ≤ P.sector L w T := by
  unfold sector
  exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le a (le_iSup_of_le ha le_rfl)))

lemma sector_zero_tensor (L : Layout S X) (w : X → ℝ) :
    P.sector L w 0 = ⊥ := by
  refine le_bot_iff.mp (P.sector_le fun t _ _ ha => False.elim ?_)
  exact read_ne_zero_iff.mp ha (Classical.arbitrary t.I) rfl

lemma sector_le_of_pull {U : Y → K} {u : Y → ℝ} {f : Y → X}
    (hf : M.Local L f) (hT : ∀ y, U y = T (f y)) (hw : ∀ y, u y = w (f y)) :
    P.sector M u U ≤ P.sector L w T := by
  rw [show U = _ from funext hT, show u = _ from funext hw]
  exact P.sector_le fun t ht _ ha => P.payoff_le_sector (t := t.push hf) ht ha

lemma sector_pull_le (w : X → ℝ) (T : X → K) {f : Y → X} (hf : M.Local L f) :
    P.sector M (fun y => w (f y)) (fun y => T (f y)) ≤ P.sector L w T :=
  P.sector_le_of_pull hf (fun _ => rfl) (fun _ => rfl)

lemma sector_equiv {U : Y → K} {u : Y → ℝ} (e : X ≃ Y) (he : L.Local M e)
    (hT : ∀ x, T x = U (e x)) (hw : ∀ x, w x = u (e x)) :
    P.sector L w T = P.sector M u U :=
  le_antisymm (P.sector_le_of_pull he hT hw) <|
    P.sector_le_of_pull he.symm (fun _ => by rw [hT, e.apply_symm_apply])
      (fun _ => by rw [hw, e.apply_symm_apply])

lemma sector_comap (L : Layout S X) (w : X → ℝ) (T : X → K) (e : Y ≃ X) :
    P.sector (L.comap e) (fun y => w (e y)) (fun y => T (e y)) = P.sector L w T :=
  P.sector_equiv e (L.local_comap e) (fun _ => rfl) (fun _ => rfl)

lemma sector_const_score [Finite X] (L : Layout S X) (c : ℝ) (hT : T ≠ 0) :
    P.sector L (fun _ => c) T = ↑(P.real L T + c) := by
  apply le_antisymm
  · refine P.sector_le fun t _ a ha => EReal.coe_le_coe_iff.mpr ?_
    have h := P.val_le_of_pull (T := tpi fun _ => T) (U := t.read T)
      t.local_word (fun _ => rfl)
    rw [P.val_eq_real _ (fun e => ha (congrFun e a)), P.val_tpi] at h
    simp only [P.val_eq_real _ hT] at h
    rw [← WithBot.coe_sum, WithBot.coe_le_coe, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← len] at h

    rw [payoff, score_const, div_le_iff₀ t.cast_len_pos, mul_comm (_ + _), mul_add]
    gcongr
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hT
    rw [← payoff_single P L (fun _ => c) T x]
    exact P.payoff_le_sector (flat_const _ _) (by rw [read_single]; exact hx)

lemma sector_zero_score [Finite X] (L : Layout S X) (hT : T ≠ 0) :
    P.sector L (fun _ => 0) T = ↑(P.real L T) := by rw [P.sector_const_score L _ hT, add_zero]

lemma entry_le_sector (L : Layout S X) (w : X → ℝ) {x : X} (hx : T x ≠ 0) :
    (Real.log (v (T x)) + w x : ℝ) ≤ P.sector L w T := by
  let N := Layout.subsingle S Unit
  let D : Unit → K := fun _ => T x
  have hd : D ≠ 0 := fun e => hx (congrFun e ())
  have h := P.val_const N (T x)
  rw [P.val_eq_real _ hd, logBot, ite_eq_right ((map_ne_zero v).mpr hx), WithBot.coe_eq_coe] at h
  rw [← h, ← P.sector_const_score N _ hd]
  exact P.sector_pull_le _ _ (N.local_const L x)

lemma sector_eq_bot :
    P.sector L w T = ⊥ ↔ T = 0 := by
  refine ⟨fun he => ?_, fun h => h ▸ P.sector_zero_tensor L w⟩
  by_contra h
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  exact EReal.coe_ne_bot _ (le_bot_iff.mp ((P.entry_le_sector L w hx).trans_eq he))

lemma sector_add_const (L : Layout S X) (w : X → ℝ) (c : ℝ) (T : X → K) :
    P.sector L (fun x => w x + c) T = P.sector L w T + c := by
  have hh (w : X → ℝ) (c : ℝ) :
      P.sector L (fun x => w x + c) T ≤ P.sector L w T + c := by
    refine P.sector_le fun t ht a ha => ?_
    have hw : t.Flat w := fun a b => by
      simpa only [score_add, score_const, add_left_inj] using ht a b
    refine le_trans ?_ (add_le_add (P.payoff_le_sector hw ha) le_rfl)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, payoff, payoff, score_add, score_const, ← add_assoc, add_div, mul_comm _ c, mul_div_cancel_right₀ c t.cast_len_pos.ne']
  refine le_antisymm (hh w c) ?_
  have h := add_le_add (hh (fun x => w x + c) (-c)) (le_refl (c : EReal))
  rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero,
    show (fun x => w x + c + -c) = w from funext fun _ => by simp] at h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

/- OAI_NumberTheory_RankCircuits_ScoreSector_Slice -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! ## Slicing by histograms -/

section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

open Filter

namespace OAI.NumberTheory.RankCircuits.ScoreSector

namespace Trial

/-- Strings of strings. -/
def comp (t : Trial L) (r : Trial t.M) : Trial L where
  I := r.I × t.I
  A := r.A
  M := r.M
  word a i := t.word (r.word a i.1) i.2
  loc i := (t.loc i.2).comp (r.loc i.1)

lemma len_comp (t : Trial L) (r : Trial t.M) :
    (t.comp r).len = r.len * t.len := Fintype.card_prod _ _

lemma score_comp (t : Trial L) (r : Trial t.M) (w : X → ℝ) :
    (t.comp r).score w = r.score (t.score w) :=
  funext fun _ => Fintype.sum_prod_type _

lemma read_comp [CommMonoid K] (t : Trial L) (r : Trial t.M) (T : X → K) :
    (t.comp r).read T = r.read (t.read T) :=
  funext fun _ => Fintype.prod_prod_type _

lemma hist_comp (t : Trial L) {r : Trial t.M} (hr : r.Hist) :
    (t.comp r).Hist := fun a b s => by
  obtain ⟨e, he⟩ := hr a b s
  exact ⟨e.prodCongr (.refl _), fun i => t.loc i.2 _ (he i.1)⟩

end Trial

lemma eventually_log_types (I : Type) [Finite I] {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c * Real.log (Nat.card (I → Fin (n + 1))) ≤ n * ε := by
  rcases hc.eq_or_lt with rfl | hc
  · exact Eventually.of_forall fun n => by rw [zero_mul]; positivity
  filter_upwards [eventually_bits_types I (show 0 < ε / c / Real.log 2 by positivity)] with n hn
  rw [bits, Real.logb, mul_comm _ (n : ℝ), ← mul_div_assoc, div_le_div_iff_of_pos_right
    (show 0 < Real.log 2 by positivity), ← mul_div_assoc, le_div_iff₀ hc] at hn
  rwa [mul_comm]

namespace Slice
variable {n : ℕ}

abbrev Bins (L : Layout S X) := (s : L.supp) × L.Leg s

def counts (L : Layout S X) (x : Fin n → X) (b : Bins L) : Fin (n+1) :=
  wordType (fun i => L.coord b.1 (x i)) b.2

lemma sameHist_of_counts {x y : Fin n → X} (h : counts L x = counts L y) :
    L.SameHist x y := fun s => by
  by_cases hs : s ∈ L.supp
  · have he : wordType (fun i => L.coord s (x i)) = wordType (fun i => L.coord s (y i)) :=
      funext fun j => congrFun h ⟨⟨s,hs⟩, j⟩
    obtain ⟨σ, hσ⟩ := perm_of_wordType_eq he
    exact ⟨σ, fun i => (L.coord_eq_iff ..).mp (hσ i).symm⟩
  · exact ⟨.refl _, fun _ => L.rel_of_notMem hs _ _⟩

def countsFiber (b : Bins L → Fin (n+1)) : Set (Fin n → X) := {x | counts L x = b}

lemma rectangle_part (b : Bins L → Fin (n+1)) : (L.pow n).Rectangle (countsFiber b) :=
  fun _ x hx => funext fun ⟨s,j⟩ => by
    obtain ⟨y, hy, h⟩ := hx s
    have e : (fun i => L.coord s (x i)) = fun i => L.coord s (y i) :=
      funext fun i => L.at_coord s _ _ (h i)
    calc
      _ = counts L y ⟨s,j⟩ := congrFun (congrArg wordType e) j
      _ = _ := congrFun (show counts L y = b from hy) _

variable [Finite X]

def trial [NeZero n] (b : Bins L → Fin (n+1)) : Trial L where
  I := Fin n
  A := countsFiber b
  M := (rectangle_part b).layout
  word := Subtype.val
  loc i _ _ _ h := h i

lemma hist_trial [NeZero n] (b : Bins L → Fin (n+1)) : (trial b).Hist :=
  fun x y => sameHist_of_counts (Eq.trans x.property (Eq.symm y.property))

end Slice
end OAI.NumberTheory.RankCircuits.ScoreSector

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Slice in
/-- A nonzero ordinary price can be approximated by histogram trials. -/
lemma exists_hist_trial [Finite X] (L : Layout S X) (hT : T ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Trial L, t.Hist ∧ t.read T ≠ 0 ∧
      (t.len : ℝ) * (P.real L T - ε) ≤ P.real t.M (t.read T) := by
  rcases isEmpty_or_nonempty S with h | ⟨⟨s⟩⟩
  · refine ⟨single L, fun _ _ s => isEmptyElim s, by rwa [read_single], ?_⟩
    rw [len_single, read_single, Nat.cast_one, one_mul]
    exact sub_le_self _ hε.le
  have : Finite ↥L.supp := L.finite_supp
  let s' := insert s L.finite_supp.toFinset
  have hs : s'.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s' := by simp [s']
  obtain ⟨n, hn, hnε⟩ := ((eventually_gt_atTop 0).and
    (eventually_log_types (Bins L) (P.width_nonneg _ hs) hε)).exists
  have : NeZero n := ⟨hn.ne'⟩
  let := Fintype.ofFinite (Bins L)
  let D (b : Bins L → Fin (n+1)) := (countsFiber b).indicator (tpow T n)
  have hd : ∑ b, D b = tpow T n := by
    funext x
    simp only [Finset.sum_apply, D, Set.indicator, countsFiber, Set.mem_ofPred_eq]
    classical
    rw [Finset.sum_eq_single (counts L x)]
    · exact ite_eq_left rfl
    · intro b _ hb
      exact ite_eq_right (Ne.symm hb)
    · exact fun h => (h (Finset.mem_univ _)).elim

  obtain ⟨b, hb, hp⟩ := P.exists_term_real hs ((L.supp_pow n).trans hL)
    (T := D) (hd ▸ tpow_ne_zero hT n)
  refine ⟨trial b, hist_trial b, ?_, ?_⟩
  · apply (P.val_eq_bot (L := (rectangle_part b).layout)).not.mp
    rw [show (trial b).read T = fun x : countsFiber b => tpow T n x from rfl, P.val_rectangle]
    exact P.val_eq_bot.not.mpr hb
  · have hpow : P.real (L.pow n) (tpow T n) = n * P.real L T := by
      simpa using P.real_tpi (fun _ : Fin n => L) (fun _ => hT)
    rw [show (trial b).len = n from Fintype.card_fin n]
    change _ ≤ P.real (rectangle_part b).layout (fun x => tpow T n x)
    rw [P.real_rectangle, mul_sub, sub_le_iff_le_add]
    rw [hd, hpow, ← Nat.card_eq_fintype_card] at hp
    exact hp.trans (add_le_add le_rfl hnε)

/-- To bound sector price it's enough to bound trials with fixed histograms. -/
lemma sector_le_of_hist_flat {z : EReal}
    (h : ∀ t : Trial L, t.Hist → t.Flat w → ∀ a, t.read T a ≠ 0 → ↑(t.payoff P w T a) ≤ z) :
    P.sector L w T ≤ z := by
  refine P.sector_le fun t ht a ha => ?_
  by_contra! hlt
  obtain ⟨y, hy, hyy⟩ := EReal.exists_between_coe_real hlt
  rw [EReal.coe_lt_coe_iff, payoff, lt_div_iff₀ t.cast_len_pos] at hyy
  obtain ⟨r, hr, hne, hp⟩ := P.exists_hist_trial t.M
    (show t.read T ≠ 0 from fun e => ha (congrFun e _)) (sub_pos.mpr hyy)
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
  have hscore (x) : (t.comp r).score w x = r.len * t.score w a := by
    conv_lhs => rw [score_comp, show t.score w = fun _ => t.score w a from funext fun j => ht j a]
    exact score_const ..
  have hz := h _ (t.hist_comp hr) (fun _ _ => by rw [hscore, hscore]) b
    (by rw [read_comp]; exact hb)
  simp only [payoff, read_comp] at hz
  have hi := EReal.coe_lt_coe_iff.mp (hz.trans_lt hy)
  rw [div_lt_iff₀ (t.comp r).cast_len_pos, len_comp, Nat.cast_mul] at hi
  change P.real r.M _ + _ < _ at hi
  rw [hscore b] at hi
  linarith only [hp, hi]

lemma sector_le_of_hist {z : EReal}
    (h : ∀ t : Trial L, t.Hist → ∀ a, t.read T a ≠ 0 → ↑(t.payoff P w T a) ≤ z) :
    P.sector L w T ≤ z :=
  P.sector_le_of_hist_flat fun t ht _ => h t ht

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

/- OAI_NumberTheory_RankCircuits_ScoreSector_Mono -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! ## Sector restrictions -/

section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v) {U : Y → K} {u : Y → ℝ}

/-- Monotonicity for change of basis indices and pure multiplication,
charging scores and the absolute value of the multiplier on support. -/
lemma sector_le_of_pull_mul
    {f : Y → X} {g : Y → K}
    (hw : L.IsScore w) (hf : M.Local L f) (hg : M.Pure g)
    (he : ∀ y, U y = T (f y) * g y)
    (hi : ∀ y, U y ≠ 0 → u y + Real.log (v (g y)) ≤ w (f y)) :
    P.sector M u U ≤ P.sector L w T := by
  refine P.sector_le_of_hist fun t ht a ha => ?_
  have heq : t.read U = t.read g a • t.read (fun y => T (f y)) := by
    funext b
    rw [Pi.smul_apply, smul_eq_mul, ht.read_eq hg a b, mul_comm]
    simp only [Trial.read, he, Finset.prod_mul_distrib]
  have hp : t.read U ≠ 0 := fun e => ha (congrFun e _)
  obtain ⟨hc, hb⟩ : t.read g a ≠ 0 ∧ t.read (fun y => T (f y)) a ≠ 0 := by
    rwa [heq, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at ha

  have heprice :
      P.real t.M (t.read U) =
      Real.log (v (t.read g a)) + P.real t.M (t.read (fun y => T (f y))) := by
    apply WithBot.coe_eq_coe.mp
    rw [← P.val_eq_real _ hp, heq, P.val_smul, logBot, ite_eq_right ((map_ne_zero v).mpr hc),
      P.val_eq_real _ (fun e => hb (congrFun e _)), WithBot.coe_add]
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_)
    (P.payoff_le_sector ((ht.push hf).flat hw) (t := t.push hf) (a := a) hb)
  unfold payoff
  refine div_le_div_of_nonneg_right ?_ t.cast_len_pos.le
  rw [heprice, add_comm (Real.log _), add_assoc, add_comm (Real.log _)]
  refine add_le_add le_rfl ?_
  unfold score
  rw [Trial.read, map_prod, Real.log_prod, ← Finset.sum_add_distrib]
  · exact Finset.sum_le_sum fun _ _ => hi _ (read_ne_zero_iff.mp ha _)
  · exact fun _ _ => (map_ne_zero v).mpr (read_ne_zero_iff.mp hc _)

lemma sector_score_mono (hw : L.IsScore w) (hi : ∀ x, T x ≠ 0 → w' x ≤ w x) :
    P.sector L w' T ≤ P.sector L w T :=
  P.sector_le_of_pull_mul hw L.local_id (L.pure_const 1) (by simp) (by simpa)

lemma sector_score_congr (hw : L.IsScore w) (hw' : L.IsScore w')
    (hi : ∀ x, T x ≠ 0 → w x = w' x) :
    P.sector L w T = P.sector L w' T :=
  le_antisymm (P.sector_score_mono hw' (fun _ h => (hi _ h).le))
    (P.sector_score_mono hw (fun _ h => (hi _ h).ge))

lemma sector_ne_top [Finite X] (L : Layout S X) (w : X → ℝ) (T : X → K) :
    P.sector L w T ≠ ⊤ := by
  by_cases h : T = 0
  · rw [h, sector_zero_tensor]; exact bot_ne_top
  obtain ⟨c, hc⟩ := (Set.finite_range w).bddAbove
  have hh := P.sector_score_mono (w' := w) (T := T) (Layout.IsScore.const L c)
    (fun x _ => hc ⟨x,rfl⟩)
  rw [P.sector_const_score L _ h] at hh
  exact (hh.trans_lt (EReal.coe_lt_top _)).ne

/-- Leading-degree degeneration (lowest, at degree zero). -/
lemma sector_le_deg_zero {d : X → ℝ} (hd : L.IsScore d) (w : X → ℝ) {U : X → K}
    (hneg : ∀ x, d x < 0 → T x = 0)
    (hzero : ∀ x, d x = 0 → U x = T x)
    (hoff : ∀ x, U x ≠ 0 → d x = 0) :
    P.sector L w U ≤ P.sector L w T := by
  refine P.sector_le_of_hist_flat fun t ht hw a ha => ?_
  have he : t.read U = t.read T := by
    funext b
    by_cases h : ∀ i, d (t.word b i) = 0
    · exact Finset.prod_congr rfl fun i _ => hzero _ (h i)
    have hU : t.read U b = 0 := by
      by_contra g
      exact h (fun _ => hoff _ (read_ne_zero_iff.mp g _))
    rw [hU]
    symm
    by_contra g

    have hsum : t.score d b = 0 := by
      rw [ht.flat hd b a]
      exact Finset.sum_eq_zero fun _ _ => hoff _ (read_ne_zero_iff.mp ha _)
    rw [score, Finset.sum_eq_zero_iff_of_nonneg] at hsum
    · exact h (fun _ => hsum _ (Finset.mem_univ _))
    · exact fun i _ => le_of_not_gt fun hn => read_ne_zero_iff.mp g i (hneg _ hn)
  rw [payoff, he]
  exact P.payoff_le_sector hw (he ▸ ha)

section

private def expandTrial [Finite Y] (t : Trial L) (M : Layout S Y) : Trial (L.prod M) where
  I := t.I
  A := t.A × (t.I → Y)
  M := t.M.prod (Layout.pi fun _ => M)
  word ay i := (t.word ay.1 i, ay.2 i)
  loc i s _ _ h := ⟨t.loc i s h.1, h.2 i⟩

lemma sector_le_of_contract [Fintype Y] (L : Layout S X) (M : Layout S Y) (w : X → ℝ)
    {D : X × Y → K} (he : ∀ x, T x = ∑ y, D (x,y)) :
    P.sector L w T ≤ P.sector (L.prod M) (fun z => w z.1) D := by
  refine P.sector_le fun t ht a ha => ?_
  let r := expandTrial t M
  have hp : P.val t.M (t.read T) ≤ P.val r.M (r.read D) := by
    have heq : t.read T = fun a => ∑ y : t.I → Y, r.read D (a,y) := by
      funext a
      rw [Trial.read]
      simp_rw [he]
      exact Fintype.prod_sum _
    rw [heq]
    exact P.val_contract_le t.M (Layout.pi fun _ => M) _
  rw [P.val_eq_real _ (fun h => ha (congrFun h a))] at hp
  have hne : r.read D ≠ 0 := fun h => by simp [h] at hp
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
  have hr : r.Flat (fun z => w z.1) := fun _ _ => ht _ _
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (P.payoff_le_sector hr hb)
  rw [P.val_eq_real _ hne, WithBot.coe_le_coe] at hp
  exact div_le_div_of_nonneg_right (add_le_add hp (ht a b.1).le) t.cast_len_pos.le

end

/-- Scored analogue of `val_le_of_pull_contract`. -/
lemma sector_le_of_pull_contract {Z : Type} [Fintype Z]
    (N : Layout S Z) (f : Y × Z → X) (g : Y × Z → K)
    (hw : L.IsScore w) (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (he : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z))
    (hi : ∀ i, T (f i) ≠ 0 → g i ≠ 0 → u i.1 + Real.log (v (g i)) ≤ w (f i)) :
    P.sector M u U ≤ P.sector L w T :=
  (P.sector_le_of_contract M N u (D := fun i => T (f i) * g i) he).trans
    (P.sector_le_of_pull_mul hw hf hg (fun _ => rfl) (fun i h =>
      hi i (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)))

lemma sector_le_of_pull_contract' {Z : Type} [Fintype Z]
    (N : Layout S Z) (f : Y × Z → X) (g : Y × Z → K) (c : ℝ)
    (hw : L.IsScore w) (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (he : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z))
    (hi : ∀ i, T (f i) ≠ 0 → g i ≠ 0 → u i.1 + Real.log (v (g i)) ≤ w (f i) + c) :
    P.sector M u U ≤ P.sector L w T + c := by
  rw [← P.sector_add_const]
  exact P.sector_le_of_pull_contract N f g (hw.add (.const L c)) hf hg he hi

lemma sector_mono_kernel [Fintype X] {g : X × Y → K}
    (hw : L.IsScore w) (hg : (L.prod M).Pure g)
    (he : ∀ y, U y = ∑ x, T x * g (x,y))
    (hi : ∀ x y, T x ≠ 0 → g (x,y) ≠ 0 → u y + Real.log (v (g (x,y))) ≤ w x) :
    P.sector M u U ≤ P.sector L w T :=
  P.sector_le_of_pull_contract L Prod.snd (fun z => g (z.2,z.1)) hw (M.local_snd L)
    (hg.pull ((M.local_snd L).prod (M.local_fst L))) he (fun _ => hi _ _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

/- OAI_NumberTheory_RankCircuits_ScoreSector_Product -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! ## Product rule -/

section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

variable {U : Y → K} {u : Y → ℝ}

namespace OAI.NumberTheory.Transcendence.Tensor.Layout.IsScore

lemma prod (hw : L.IsScore w) (hu : M.IsScore u) :
    (L.prod M).IsScore (fun p => w p.1 + u p.2) :=
  (hw.pull (L.local_fst M)).add (hu.pull (L.local_snd M))

lemma pi [Fintype I] {X : I → Type} {L : ∀ i, Layout S (X i)} {w : ∀ i, X i → ℝ}
    (hw : ∀ i, (L i).IsScore (w i)) :
    (Layout.pi L).IsScore (fun x => ∑ i, w i (x i)) :=
  sum (w := fun i (x : ∀ j, X j) => w i (x i)) (fun i _ => (hw i).pull (local_eval L i))

end OAI.NumberTheory.Transcendence.Tensor.Layout.IsScore

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial

private abbrev grid (t : Trial L) (r : Trial M) : Trial (L.prod M) where
  I := t.I × r.I
  A := (r.I → t.A) × (t.I → r.A)
  M := (Layout.pi fun _ => t.M).prod (Layout.pi fun _ => r.M)
  word x i := (t.word (x.1 i.2) i.1, r.word (x.2 i.1) i.2)
  loc _ _ _ _ h := ⟨t.loc _ _ (h.1 _), r.loc _ _ (h.2 _)⟩

variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

lemma sector_add_le {b c : EReal}
    (h : ∀ t : Trial L, t.Flat w → ∀ a, t.read T a ≠ 0 → ↑(t.payoff P w T a) + b ≤ c) :
    P.sector L w T + b ≤ c := by
  rcases eq_or_ne b ⊥ with rfl | hb
  · simp
  rcases eq_or_ne c ⊤ with rfl | hc
  · exact le_top
  simp only [← EReal.le_sub_iff_add_le (.inl hb) (.inr hc)] at *
  exact P.sector_le h

lemma add_sector_le_sector_tmul (L : Layout S X) (M : Layout S Y)
    (w : X → ℝ) (u : Y → ℝ) (T : X → K) (U : Y → K) :
    P.sector L w T + P.sector M u U ≤
      P.sector (L.prod M) (fun p => w p.1 + u p.2) (tmul T U) := by
  refine P.sector_add_le fun t ht a ha => ?_
  rw [add_comm]
  refine P.sector_add_le fun r hr b hb => ?_
  have hs (x) : (grid t r).score (fun p => w p.1 + u p.2) x =
      r.len * t.score w a + t.len * r.score u b := by
    simp only [grid, score, Finset.sum_add_distrib]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
    change ∑ j, t.score w (x.1 j) + ∑ i, r.score u (x.2 i) = _
    simp_rw [ht (x.1 _) a, hr (x.2 _) b]
    simp [len, score]
  have hf : (grid t r).Flat (fun p => w p.1 + u p.2) :=
    fun _ _ => by rw [hs, hs]

  have he : (grid t r).read (tmul T U) =
      tmul (tpi fun _ : r.I => t.read T) (tpi fun _ : t.I => r.read U) := by
    funext x
    simp only [grid, Trial.read, tmul_apply, Finset.prod_mul_distrib]
    rw [Fintype.prod_prod_type_right, Fintype.prod_prod_type]
    rfl
  have hT : t.read T ≠ 0 := fun e => ha (congrFun e a)
  have hU : r.read U ≠ 0 := fun e => hb (congrFun e b)
  have hn : (grid t r).read (tmul T U) ≠ 0 := by
    rw [he]
    exact tmul_ne_zero (tpi_ne_zero (fun _ => hT)) (tpi_ne_zero (fun _ => hU))
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  refine le_trans ?_ (P.payoff_le_sector hf hx)
  unfold payoff
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, hs, he]
  have hp :
      P.real ((Layout.pi fun _ => t.M).prod (Layout.pi fun _ => r.M))
        (tmul (tpi fun _ : r.I => t.read T) (tpi fun _ : t.I => r.read U)) =
      r.len * P.real t.M (t.read T) + t.len * P.real r.M (r.read U) := by
    rw [P.real_tmul _ _ (tpi_ne_zero (fun _ => hT)) (tpi_ne_zero (fun _ => hU)),
      P.real_tpi _ (fun _ => hT), P.real_tpi _ (fun _ => hU)]
    simp [len]
  rw [hp]

  rw [show (grid t r).len = t.len * r.len from Fintype.card_prod _ _, Nat.cast_mul]
  apply le_of_eq
  field_simp [t.cast_len_pos.ne', r.cast_len_pos.ne']
  ring

lemma sector_tmul (hw : L.IsScore w) (hu : M.IsScore u) (T : X → K) (U : Y → K) :
    P.sector (L.prod M) (fun p => w p.1 + u p.2) (tmul T U) =
      P.sector L w T + P.sector M u U := by
  refine le_antisymm (P.sector_le_of_hist fun t ht a ha => ?_) (P.add_sector_le_sector_tmul ..)
  let t₁ := t.push (L.local_fst M)
  let t₂ := t.push (L.local_snd M)
  have he (b) : t.read (tmul T U) b = t₁.read T b * t₂.read U b := Finset.prod_mul_distrib
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp (he a ▸ ha)
  refine le_trans ?_ (add_le_add
    (P.payoff_le_sector (t := t₁) ((ht.push _).flat hw) h₁)
    (P.payoff_le_sector (t := t₂) ((ht.push _).flat hu) h₂))
  have hp := P.val_le_of_pull (M := t.M) (L := t₁.M.prod t₂.M)
    (T := tmul (t₁.read T) (t₂.read U)) (f := fun x => (x,x)) (fun _ _ _ h => ⟨h,h⟩) he
  rw [P.val_tmul, P.val_eq_real _ (fun e => ha (congrFun e a)),
    P.val_eq_real t₁.M (fun e => h₁ (congrFun e a)),
    P.val_eq_real t₂.M (fun e => h₂ (congrFun e a)),
    ← WithBot.coe_add, WithBot.coe_le_coe] at hp

  unfold payoff
  rw [← EReal.coe_add, EReal.coe_le_coe_iff,
    show t₁.len = t.len from rfl, show t₂.len = t.len from rfl,
    ← add_div, add_add_add_comm _ (t₁.score w a), score_add]
  exact div_le_div_of_nonneg_right (add_le_add hp le_rfl) t.cast_len_pos.le

-- Proof adapted from `val_tpi` (OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic), here for scored prices.
lemma sector_tpi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout S (X i)} {w : ∀ i, X i → ℝ}
    (hw : ∀ i, (L i).IsScore (w i)) (T : ∀ i, X i → K) :
    P.sector (Layout.pi L) (fun x => ∑ i, w i (x i)) (tpi T) =
      ∑ i, P.sector (L i) (w i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [show tpi T = fun _ => 1 from funext fun _ => Fintype.prod_empty _]
    simp only [Fintype.sum_empty]
    have hne : (fun _ : (∀ i, X i) => (1:K)) ≠ 0 := fun e =>
      one_ne_zero (congrFun e (fun i => isEmptyElim i))
    have hp := P.val_one (Layout.pi L)
    rw [P.val_eq_real _ hne, ← WithBot.coe_zero, WithBot.coe_eq_coe] at hp
    rw [P.sector_zero_score _ hne, hp, EReal.coe_zero]

  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => P.sector (L i) (w i) (T i)) i,
    ← sector_tpi (fun j : {j // j ≠ i} => hw j) (fun j => T j),
    ← P.sector_tmul (hw i) (.pi fun j : {j // j ≠ i} => hw j)]
  exact P.sector_equiv (Equiv.piSplitAt i X)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ _)
    (fun _ => Fintype.sum_eq_add_sum_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma sector_tpow (hw : L.IsScore w) (T : X → K) (n : ℕ) :
    P.sector (L.pow n) (fun x => ∑ i, w (x i)) (tpow T n) = n • P.sector L w T := by
  simpa using P.sector_tpi (fun _ : Fin n => hw) (fun _ => T)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

/- OAI_NumberTheory_RankCircuits_ScoreSector_Finite -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! ## Finite character of sector price and infinite contractions -/

section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

lemma Local.exists_inner_inverse {f : Y → X} (hf : M.Local L f) [Nonempty Y] :
    ∃ g, L.Local M g ∧ ∀ y, f (g (f y)) = f y := by
  let inv (s : S) := Function.invFun (fun y => L.coord s (f y))
  choose g hg using fun x : X => M.glue (Classical.arbitrary Y) (fun s => inv s (L.coord s x))
  refine ⟨g, fun s x y h => M.trans (hg x s) ?_, fun y => L.separate (fun s => ?_)⟩
  · rw [L.at_coord s _ _ h]
    exact M.symm (hg y s)
  · refine L.trans (hf _ (hg _ s)) ((L.coord_eq_iff ..).mp ?_)
    exact Function.invFun_eq (f := fun y => L.coord s (f y)) ⟨y,rfl⟩

/-- A set is finite if locally each element comes from a finite set of representatives. -/
lemma finite_of_local_cover (hL : L.supp.Finite) {t : Set X}
    [Finite Y] (f : Y → X) (h : ∀ x ∈ t, ∀ s, ∃ y, L.rel s x (f y)) :
    t.Finite := by
  have : Finite ↥L.supp := hL
  choose g hg using fun x : t => fun s : L.supp => h x x.property s
  change Finite ↥t
  refine Finite.of_injective g fun x y e => Subtype.ext (L.separate fun s => ?_)
  by_cases hs : s ∈ L.supp
  · refine L.trans (hg x ⟨s,hs⟩) ?_
    rw [e]
    exact L.symm (hg y ⟨s,hs⟩)
  · exact L.rel_of_notMem hs _ _

lemma exists_rectangle (hL : L.supp.Finite) {u : Set X} (hu : u.Finite) :
    ∃ t : Set X, u ⊆ t ∧ L.Rectangle t ∧ t.Finite := by
  have : Finite ↥u := hu
  refine ⟨{x | ∀ s, ∃ y : u, L.rel s x y}, fun x hx s => ⟨⟨x,hx⟩, L.refl _ _⟩,
    fun _ x h s => ?_, finite_of_local_cover hL (Y := u) Subtype.val (fun _ h => h)⟩
  obtain ⟨z, hz, hxz⟩ := h s
  obtain ⟨y, hy⟩ := hz s
  exact ⟨y, L.trans hxz hy⟩

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v) {U : Y → K} {u : Y → ℝ}
  {z : EReal}

lemma sector_le_of_finite_match
    (h : ∀ s : Set X, s.Finite → s.Nonempty →
      ∃ (w' : X → ℝ) (T' : X → K),
        s.EqOn w w' ∧ s.EqOn T T' ∧ P.sector L w' T' ≤ z) :
    P.sector L w T ≤ z := by
  refine P.sector_le fun t ht a ha => ?_
  let f (p : t.A × t.I) := t.word p.1 p.2
  have : Nonempty t.A := ⟨a⟩
  obtain ⟨w', T', hw, hT, hp⟩ := h _ (Set.finite_range f) (Set.range_nonempty f)
  have hs (b) : t.score w b = t.score w' b :=
    Finset.sum_congr rfl fun i _ => hw ⟨(b,i),rfl⟩
  have hr : t.read T = t.read T' :=
    funext fun b => Finset.prod_congr rfl fun i _ => hT ⟨(b,i),rfl⟩
  have ht' : t.Flat w' := fun _ _ => by rw [← hs, ← hs, ht]
  rw [payoff, hs, hr]
  exact (P.payoff_le_sector ht' (hr ▸ ha)).trans hp

lemma sector_le_of_cofinal
    (h : ∀ s : Set X, s.Finite → s.Nonempty →
      ∃ (Y : Type) (M : Layout S Y) (f : Y → X),
        M.Local L f ∧ s ⊆ Set.range f ∧ P.sector M (fun y => w (f y)) (fun y => T (f y)) ≤ z) :
    P.sector L w T ≤ z := by
  refine P.sector_le_of_finite_match fun s hs hne => ?_
  obtain ⟨Y, M, f, hf, hsf, hp⟩ := h s hs hne
  obtain ⟨_,y,_⟩ := hne.mono hsf
  have : Nonempty Y := ⟨y⟩
  obtain ⟨g,hg,he⟩ := hf.exists_inner_inverse
  have hx {x} (h : x ∈ s) : x = f (g x) := by obtain ⟨a,rfl⟩ := hsf h; exact (he a).symm
  exact ⟨_, _, fun _ h => congrArg w (hx h), fun _ h => congrArg T (hx h),
    (P.sector_pull_le (fun y => w (f y)) (fun y => T (f y)) hg).trans hp⟩

lemma sector_le_of_rectangle (hL : L.supp.Finite)
    (h : ∀ (s : Set X) (hs : L.Rectangle s), s.Finite →
      P.sector hs.layout (fun x => w x) (fun x => T x) ≤ z) :
    P.sector L w T ≤ z := by
  refine P.sector_le_of_cofinal fun u hu _ => ?_
  obtain ⟨s, hus, hs, hfin⟩ := Layout.exists_rectangle hL hu
  exact ⟨_, _, _, hs.local_val, fun x hx => ⟨⟨x,hus hx⟩,rfl⟩, h s hs hfin⟩

lemma sector_le_of_contract_finsum (L : Layout S X) (hM : M.supp.Finite) (w : X → ℝ)
    {D : X × Y → K}
    (hfin : ∀ x, (Function.support fun y => D (x,y)).Finite)
    (he : ∀ x, T x = ∑ᶠ y, D (x,y)) :
    P.sector L w T ≤ P.sector (L.prod M) (fun z => w z.1) D := by
  refine P.sector_le_of_finite_match fun s hs _ => ?_
  obtain ⟨t, hst, ht, htfin⟩ := Layout.exists_rectangle hM (hs.biUnion fun x _ => hfin x)
  let := htfin.fintype
  refine ⟨w, fun x => ∑ y : t, D (x,y), fun _ _ => rfl, fun x hx => ?_, ?_⟩
  · rw [he, finsum_eq_sum_of_support_subset_of_finite _ _ htfin]
    · exact Finset.sum_subtype _ (fun _ => htfin.mem_toFinset) _
    · exact fun _ hy => hst (Set.mem_biUnion hx hy)
  · refine (P.sector_le_of_contract L ht.layout w (D := fun p => D (p.1,p.2)) (fun _ => rfl)).trans ?_
    have hh := P.sector_pull_le (fun p : X × Y => w p.1) D ((L.local_fst _).prod (ht.local_val.comp (L.local_snd _)))
    exact hh

lemma sector_le_of_pull_contract_finsum {Z : Type}
    {N : Layout S Z} (hN : N.supp.Finite) (f : Y × Z → X) (g : Y × Z → K)
    (hw : L.IsScore w) (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (hfin : ∀ y, (Function.support fun z => T (f (y,z)) * g (y,z)).Finite)
    (he : ∀ y, U y = ∑ᶠ z, T (f (y,z)) * g (y,z))
    (hi : ∀ i, T (f i) ≠ 0 → g i ≠ 0 → u i.1 + Real.log (v (g i)) ≤ w (f i)) :
    P.sector M u U ≤ P.sector L w T :=
  (P.sector_le_of_contract_finsum M hN u (D := fun i => T (f i) * g i) hfin he).trans
    (P.sector_le_of_pull_mul hw hf hg (fun _ => rfl) (fun i h =>
      hi i (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

/- OAI_NumberTheory_RankCircuits_ScoreSector_Refine -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! ## Formula on finer histogram trials, including under change of placement -/

section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

def histFiber (L : Layout S X) (x : I → X) : Set (I → X) :=
  {y | L.SameHist y x}

lemma rectangle_histFiber (L : Layout S X) (x : I → X) :
    (pi fun _ => L).Rectangle (L.histFiber x) :=
  fun _ y h s => by
    obtain ⟨z,hz,hyz⟩ := h s
    obtain ⟨σ,hσ⟩ := hz s
    exact ⟨σ, fun i => L.trans (hyz i) (hσ i)⟩

lemma finite_histFiber (hL : L.supp.Finite) [Finite I] (x : I → X) :
    (L.histFiber x).Finite := by
  have h : (pi fun _ : I => L).supp.Finite := hL.subset <|
    (supp_pi _).trans (Set.iUnion_subset fun _ => subset_rfl)
  exact finite_of_local_cover h (fun σ : Equiv.Perm I => fun i => x (σ i))
    (fun _ hy s => hy s)

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.RankCircuits.ScoreSector.Trial

section
variable [Fintype I] [Nonempty I] (hL : L.supp.Finite) (x : I → X)

/-- Full sector at prescribed histograms. -/
def fiber : Trial L where
  I := I
  A := L.histFiber x
  finiteA := L.finite_histFiber hL x
  M := (L.rectangle_histFiber x).layout
  word := Subtype.val
  loc i _ _ _ h := h i

def fiberCenter : (fiber hL x).A := ⟨x, Layout.SameHist.refl L x⟩

lemma hist_fiber : (fiber hL x).Hist :=
  fun y z => Layout.SameHist.trans y.property (Layout.SameHist.symm z.property)

end

lemma supp_subset {t : Trial L} (ht : Function.Injective t.word) : t.M.supp ⊆ L.supp := by
  rintro s ⟨x,y,h⟩
  by_contra hs
  exact h ((t.local_word.rel_iff ht ..).mp fun _ => L.rel_of_notMem hs _ _)

lemma castLeg_bound {t : Trial L} (ht : Function.Injective t.word) (s : S)
    [Finite (L.Leg s)] :
    Nat.card (t.M.Leg s) ≤ Nat.card (L.Leg s) ^ t.len := by
  let f (a : t.M.Leg s) : t.I → L.Leg s := fun i => L.coord s (t.word a.out i)
  have hf : Function.Injective f := by
    intro a b h
    rw [← t.M.coord_out s a, ← t.M.coord_out s b, t.M.coord_eq_iff]
    exact (t.local_word.rel_iff ht ..).mp fun i => (L.coord_eq_iff ..).mp (congrFun h i)
  simpa [Nat.card_fun, len] using Nat.card_le_card_of_injective f hf

end OAI.NumberTheory.RankCircuits.ScoreSector.Trial

variable [Field K] {v : AbsoluteValue K ℝ} {N : Layout S' X} {z : EReal}

namespace OAI.NumberTheory.RankCircuits.ScoreSector.Trial

/-- Trial payoff at some placement. -/
def mPay (t : Trial N) (P : Price W v) (f : S' → S) (w : X → ℝ) (T : X → K)
    (a : t.A) : ℝ :=
  (P.real (t.M.map f) (t.read T) + t.score w a) / t.len

lemma mPay_id (t : Trial L) (P : Price W v) (w : X → ℝ) (T : X → K) (a : t.A) :
    t.mPay P id w T a = t.payoff P w T a := by rw [mPay, Layout.map_id]; rfl

end OAI.NumberTheory.RankCircuits.ScoreSector.Trial

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable (P : Price W v)

lemma mPay_le_sector {t : Trial N} {a : t.A} (f : S' → S) (ht : t.Flat w)
    (ha : t.read T a ≠ 0) :
    ↑(t.mPay P f w T a) ≤ P.sector (N.map f) w T :=
  P.payoff_le_sector (t := t.map f) (a := a) ht ha

lemma sector_map_le_of_fiber (hN : N.supp.Finite) (f : S' → S)
    (h : ∀ (I : Type) [Fintype I] [Nonempty I] (x : I → X), (∀ i, T (x i) ≠ 0) →
      ↑((fiber hN x).mPay P f w T (fiberCenter hN x)) ≤ z) :
    P.sector (N.map f) w T ≤ z := by
  refine P.sector_le_of_hist fun t ht a ha => ?_
  let x := t.word a
  let r := fiber hN x

  let g (b : t.A) : r.A := ⟨t.word b, (ht b a).of_map⟩
  have hg : t.M.Local (r.M.map f) g := fun s _ _ h s' e i => t.loc i s h s' e
  have hp := (P.val_le_of_pull (U := t.read T) (T := r.read T) hg (fun _ => rfl)).trans
    (P.val_le_real _ _)
  rw [P.val_eq_real _ (fun e => ha (congrFun e a)), WithBot.coe_le_coe] at hp
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (h _ x (read_ne_zero_iff.mp ha))
  exact div_le_div_of_nonneg_right (add_le_add hp le_rfl) t.cast_len_pos.le

lemma sector_le_of_fiber (hL : L.supp.Finite)
    (h : ∀ (I : Type) [Fintype I] [Nonempty I] (x : I → X), (∀ i, T (x i) ≠ 0) →
      ↑((fiber hL x).payoff P w T (fiberCenter hL x)) ≤ z) :
    P.sector L w T ≤ z := by
  rw [← L.map_id]
  exact P.sector_map_le_of_fiber hL id fun I _ _ x hx => by rw [mPay_id]; exact h I x hx

lemma sector_map_le_of_hist (hN : N.supp.Finite) (f : S' → S)
    (h : ∀ t : Trial N, t.Hist → Function.Injective t.word → ∀ a, t.read T a ≠ 0 →
      ↑(t.mPay P f w T a) ≤ z) :
    P.sector (N.map f) w T ≤ z :=
  P.sector_map_le_of_fiber hN f fun _ _ _ x hx =>
    h _ (hist_fiber hN x) Subtype.val_injective _ (read_ne_zero_iff.mpr hx)

lemma sector_le_of_hist_inj (hL : L.supp.Finite)
    (h : ∀ t : Trial L, t.Hist → Function.Injective t.word → ∀ a, t.read T a ≠ 0 →
      ↑(t.payoff P w T a) ≤ z) :
    P.sector L w T ≤ z := by
  rw [← L.map_id]
  exact P.sector_map_le_of_hist hL id fun t ht hi a ha => by
    rw [mPay_id]; exact h t ht hi a ha

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

/- OAI_NumberTheory_RankCircuits_ScoreSector_Sum -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! ## Sector sum bound -/

section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

namespace OAI.NumberTheory.RankCircuits.ScoreSector

/-- Standard inclusion. -/
def embedBot : WithBot ℝ →+ EReal where
  toFun := WithBot.recBotCoe ⊥ Real.toEReal
  map_zero' := rfl
  map_add' := by
    intro x y
    cases x <;> cases y <;> rfl

@[simp] lemma embedBot_bot : embedBot ⊥ = ⊥ := rfl
@[simp] lemma embedBot_coe (x : ℝ) : embedBot x = x := rfl
@[simp] lemma embedBot_le {x y : WithBot ℝ} : embedBot x ≤ embedBot y ↔ x ≤ y := by
  cases x <;> cases y <;> simp

lemma embedBot_ne_top (x : WithBot ℝ) : embedBot x ≠ ⊤ := by cases x <;> simp

end OAI.NumberTheory.RankCircuits.ScoreSector

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

lemma sector_const_eq [Finite X] (L : Layout S X) (c : ℝ) (T : X → K) :
    P.sector L (fun _ => c) T = embedBot (P.val L T + ↑c) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp [sector_zero_tensor]
  · rw [P.val_eq_real _ h, ← WithBot.coe_add, P.sector_const_score L _ h, embedBot_coe]

private lemma val_word_le {t : Trial L} (ht : t.Flat w) (hw : L.IsScore w)
    (D : t.I → X → K) (a : t.A) :
    embedBot (P.val t.M (tpi D ∘ t.word) + ↑(t.score w a)) ≤ ∑ i, P.sector L w (D i) := by
  rw [← P.sector_tpi (fun _ : t.I => hw) D, ← P.sector_const_eq]
  exact P.sector_le_of_pull t.local_word (fun _ => rfl) (fun b => ht a b)

private lemma div_le_of_mul {x : ℝ} {n : ℕ} (hn : 0 < n) {y : WithBot ℝ}
    (h : (x : WithBot ℝ) ≤ n • y) : ↑(x / n) ≤ embedBot y := by
  cases y with
  | bot =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [succ_nsmul] at h
  | coe y =>
    rw [← WithBot.coe_nsmul, WithBot.coe_le_coe, nsmul_eq_mul, mul_comm] at h
    rwa [embedBot_coe, EReal.coe_le_coe_iff, div_le_iff₀ (by positivity : 0 < (n : ℝ))]

variable {s : Finset S}

lemma sector_sum_le_soft [Fintype I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : L.IsScore w) {D : I → X → K} {c : I → WithBot ℝ}
    (h : ∀ i, P.sector L w (D i) ≤ embedBot (c i)) :
    P.sector L w (∑ i, D i) ≤ embedBot (soft (W s) c) := by
  refine P.sector_le_of_hist_inj (s.finite_toSet.subset hL) fun t ht hi a ha => ?_

  let U (f : t.I → I) := tpi (fun j => D (f j)) ∘ t.word
  have he : t.read (∑ i, D i) = ∑ f, U f := by
    funext x
    simp [Trial.read, U, Fintype.prod_sum]
  have he' :
      t.len • soft (W s) c = soft (W s) (fun f : t.I → I => ∑ j, c (f j)) := by
    simpa [len] using sum_soft (W s) (fun _ : t.I => c)
  rw [payoff]
  apply div_le_of_mul t.len_pos
  rw [WithBot.coe_add, ← P.val_eq_real _ (fun e => ha (congrFun e a)), he, he']
  refine le_trans (add_le_add (P.val_sum_le_soft hs ((supp_subset hi).trans hL) U) le_rfl) ?_
  rw [← soft_add_const]
  refine soft_mono (P.width_nonneg _ hs) fun f => ?_
  rw [← embedBot_le, map_sum]
  exact (P.val_word_le (ht.flat hw) hw _ _).trans (Finset.sum_le_sum fun _ _ => h _)

lemma sector_sum_le [Fintype I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : L.IsScore w) {D : I → X → K} {c : ℝ}
    (h : ∀ i, P.sector L w (D i) ≤ c) :
    P.sector L w (∑ i, D i) ≤ ↑(c + W s * Real.log (Fintype.card I)) := by
  refine (P.sector_sum_le_soft hs hL hw (c := fun _ => ↑c) h).trans ?_
  rw [← embedBot_coe, embedBot_le, WithBot.coe_add]
  exact soft_le_add_log_card (P.width_nonneg _ hs) (fun _ => le_rfl)

lemma sector_delta [Finite X] [DecidableEq X] (hw : L.IsScore w) (x : X) :
    P.sector L w (fun y => if y = x then 1 else 0) = w x := by
  rw [P.sector_score_congr hw (.const L (w x)), P.sector_const_eq, P.val_delta,
    zero_add, embedBot_coe]
  intro y hy
  simp at hy
  rw [hy]

lemma sector_single [Finite X] [DecidableEq X] (hw : L.IsScore w) (x : X) (c : K) :
    P.sector L w (fun y => if y = x then c else 0) = embedBot (logBot (v c) + ↑(w x)) := by
  rw [P.sector_score_congr hw (.const L (w x)), P.sector_const_eq]
  · rw [show (fun y => if y = x then c else 0) =
      c • (fun y => if y = x then (1 : K) else 0) by ext; simp,
      P.val_smul, P.val_delta, add_zero]
  · intro y hy
    simp at hy
    rw [hy.1]

lemma sector_le_soft_entry [Fintype X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : L.IsScore w) (T : X → K) :
    P.sector L w T ≤ embedBot (soft (W s) (fun x => logBot (v (T x)) + ↑(w x))) := by
  have he : T = ∑ x, fun y => if y = x then T x else 0 := funext fun y => by simp
  conv_lhs => rw [he]
  exact P.sector_sum_le_soft hs hL hw fun x => (P.sector_single hw x _).le

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

/- OAI_NumberTheory_RankCircuits_ScoreSector_Wire -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! ## Sector price of a wire -/

section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

open Filter

namespace OAI.NumberTheory.RankCircuits.ScoreSector

lemma soft_le_of_types [Fintype X] {d : ℝ} (hd : 0 ≤ d) (w : X → ℝ) {z : EReal}
    (h : ∀ (n : ℕ), 0 < n → ∀ (c : X → Fin (n+1)) (x : Fin n → X), wordType x = c →
      ↑(((∑ i, w (x i)) + d * Real.log (Nat.card {y : Fin n → X // wordType y = c})) / n) ≤ z) :
    embedBot (soft d (fun x => ↑(w x))) ≤ z := by
  cases he : soft d (fun x => ↑(w x)) with
  | bot => exact bot_le
  | coe r =>
    rw [embedBot_coe]
    by_contra! hn
    obtain ⟨p, hp, hpr⟩ := EReal.exists_between_coe_real hn
    obtain ⟨q, hq, hqp⟩ := EReal.exists_between_coe_real hp
    obtain ⟨n, hn, hcost⟩ := ((eventually_gt_atTop 0).and
      (eventually_log_types X hd (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hqp)))).exists
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hi : (n:ℝ) * r ≤ (n:ℝ)*q + d * Real.log (Nat.card (X → Fin (n+1))) := by
      rw [← WithBot.coe_le_coe, ← nsmul_eq_mul, WithBot.coe_nsmul, ← he,
        nsmul_soft, soft_fiberwise _ wordType, WithBot.coe_add,
        Nat.card_eq_fintype_card]

      refine soft_le_add_log_card hd fun c => ?_
      let m := Fintype.card {y : Fin n → X // wordType y = c}
      rw [← sub_add_cancel ((n:ℝ)*q) (d * Real.log m), WithBot.coe_add]
      refine soft_le_add_log_card hd fun x => ?_
      have hx := EReal.coe_le_coe_iff.mp ((h n hn c x x.property).trans hq.le)
      rw [div_le_iff₀ hn', mul_comm q, Nat.card_eq_fintype_card] at hx
      rw [← WithBot.coe_sum, WithBot.coe_le_coe, le_sub_iff_add_le]
      exact hx
    have hc := mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hpr) hn'
    linarith

end OAI.NumberTheory.RankCircuits.ScoreSector

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)
  [DecidableEq S] (a b : S)

open Trial

private abbrev wireTrial (a b : S) [Finite X] {n : ℕ} [NeZero n] (c : X → Fin (n+1)) :
    Trial (Layout.wire a b X) where
  I := Fin n
  A := {x // wordType x = c} × {x // wordType x = c}
  M := Layout.wire a b _
  word p i := (p.1.val i, p.2.val i)
  loc i _ _ _ h :=
    ⟨fun e => congrArg (fun x => x.val i) (h.1 e), fun e => congrArg (fun x => x.val i) (h.2 e)⟩

lemma sector_wire [Fintype X] (w : X → ℝ) :
    P.sector (Layout.wire a b X) (fun p => w p.1) (wire X K) =
      embedBot (soft (W {a,b}) (fun x => ↑(w x))) := by
  have hs : ({a,b} : Finset S).Nonempty := by simp
  apply le_antisymm
  · have hw : (Layout.wire a b X).IsScore (fun p => w p.1) :=
      (Layout.isScore_atom a w).pull (Layout.local_fst _ _)
    rw [show wire X K = ∑ x, fun p => if p = (x,x) then 1 else 0 by
      funext ⟨x,y⟩; simp [wire, ite_and, eq_comm]]
    refine P.sector_sum_le_soft hs ?_ hw (fun x => ?_)
    · exact (Layout.supp_prod _ _).trans (Set.union_subset
        ((Layout.supp_atom _ _).trans (by simp))
        ((Layout.supp_atom _ _).trans (by simp)))
    · rw [P.sector_delta hw, embedBot_coe]
  · refine soft_le_of_types (P.width_nonneg _ hs) _ fun n hn c x hx => ?_
    have : NeZero n := ⟨hn.ne'⟩
    let A := {y : Fin n → X // wordType y = c}
    let z : A := ⟨x,hx⟩
    have : Nonempty A := ⟨z⟩
    let t := wireTrial a b c
    have ht : t.Flat (fun p => w p.1) := fun u v => by
      obtain ⟨σ,hσ⟩ := perm_of_wordType_eq (u.1.property.trans v.1.property.symm)
      exact Fintype.sum_equiv σ _ _ fun i => congrArg w (hσ i).symm

    have he : t.read (wire X K) = wire A K := by
      funext ⟨u,v⟩
      change (∏ i, wire X K (u.val i,v.val i)) = _
      by_cases e : u = v
      · subst v
        simp [wire]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (fun h => e (Subtype.ext h))
      simp only [wire, ite_eq_right e]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    have hz : t.read (wire X K) (z,z) ≠ 0 := by rw [he]; simp [wire]
    have hp : P.real t.M (t.read (wire X K)) = W {a,b} * Real.log (Nat.card A) := by
      rw [← WithBot.coe_eq_coe, ← P.val_eq_real _ (fun e => hz (congrFun e _)), he]
      exact P.val_wire a b A
    have hl := P.payoff_le_sector ht hz
    rw [payoff, hp, add_comm, show t.len = n from Fintype.card_fin n] at hl
    exact hl

set_option maxHeartbeats 400000 in
lemma sector_wire_iSup (w : X → ℝ) :
    P.sector (Layout.wire a b X) (fun p => w p.1) (wire X K) =
      ⨆ s : Finset X, embedBot (soft (W {a,b}) (fun x : s => ↑(w x))) := by
  let f (s : Finset X) (p : ↥s × ↥s) : X × X := (p.1, p.2)
  have hf (s : Finset X) : (Layout.wire a b s).Local (Layout.wire a b X) (f s) :=
    fun _ _ _ h => ⟨fun e => congrArg Subtype.val (h.1 e), fun e => congrArg Subtype.val (h.2 e)⟩
  have he (s : Finset X) : (fun p => wire X K (f s p)) = wire s K := by
    funext p; simp [wire, f]
  apply le_antisymm
  · refine P.sector_le_of_cofinal fun t ht _ => ?_
    let s := ((ht.image Prod.fst).union (ht.image Prod.snd)).toFinset
    refine ⟨_, _, _, hf s, ?_, le_iSup_of_le s ?_⟩
    · intro p hp
      exact ⟨(⟨p.1, Set.Finite.mem_toFinset _ |>.mpr (.inl ⟨p,hp,rfl⟩)⟩,
        ⟨p.2, Set.Finite.mem_toFinset _ |>.mpr (.inr ⟨p,hp,rfl⟩)⟩), rfl⟩
    · rw [he]
      exact (P.sector_wire a b (fun x : s => w x)).le

  · refine iSup_le fun s => ?_
    rw [← P.sector_wire a b (fun x : s => w x), ← he]
    exact P.sector_pull_le (fun p => w p.1) _ (hf s)

lemma sector_wire_zero (w : X → ℝ) (hd : W {a,b} = 0) :
    P.sector (Layout.wire a b X) (fun p => w p.1) (wire X K) = ⨆ x, (w x : EReal) := by
  apply le_antisymm
  · rw [sector_wire_iSup, hd]
    refine iSup_le fun s => ?_
    by_contra! h
    obtain ⟨y, hy, hy'⟩ := EReal.exists_between_coe_real h
    apply hy'.not_ge
    rw [← embedBot_coe, embedBot_le, soft_zero]
    exact Finset.sup_le fun x _ =>
      WithBot.coe_le_coe.mpr (EReal.coe_le_coe_iff.mp ((le_iSup (fun x => (w x : EReal)) x).trans hy.le))
  · refine iSup_le fun x => ?_
    simpa [wire] using P.entry_le_sector (Layout.wire a b X) (fun p => w p.1)
      (T := wire X K) (x := (x,x)) (by simp [wire])

lemma sector_wire_le_iff (w : X → ℝ) (hd : 0 < W {a,b}) (y : ℝ) :
    P.sector (Layout.wire a b X) (fun p => w p.1) (wire X K) ≤ y ↔
      ∀ s : Finset X, ∑ x ∈ s, Real.exp (w x / W {a,b}) ≤ Real.exp (y / W {a,b}) := by
  rw [sector_wire_iSup, iSup_le_iff]
  refine forall_congr' fun s => ?_
  rw [← embedBot_coe, embedBot_le, ← scaleBot_le_scaleBot (inv_pos.mpr hd),
    ← expBot_le_expBot, expBot_soft hd.ne']
  simp only [scaleBot_coe, expBot_coe, div_eq_inv_mul]
  rw [Finset.sum_coe_sort s (fun x => Real.exp ((W {a,b})⁻¹ * w x))]

lemma sector_wire_log (hd : 0 < W {a,b}) {r : ℝ} (hr : 0 < r)
    (h : HasSum (fun x => Real.exp (w x / W {a,b})) r) :
    P.sector (Layout.wire a b X) (fun p => w p.1) (wire X K) = ↑(W {a,b} * Real.log r) := by
  apply le_antisymm
  · rw [P.sector_wire_le_iff a b _ hd, mul_div_cancel_left₀ _ hd.ne', Real.exp_log hr]
    exact fun s => sum_le_hasSum s (fun _ _ => (Real.exp_pos _).le) h
  · by_contra! hn
    obtain ⟨y, hy, hy'⟩ := EReal.exists_between_coe_real hn
    have hub := (P.sector_wire_le_iff a b w hd y).mp hy.le
    have hir := le_of_tendsto h (Eventually.of_forall hub)
    rw [← Real.log_le_iff_le_exp hr, le_div_iff₀ hd, mul_comm] at hir
    exact hy'.not_ge (EReal.coe_le_coe_iff.mpr hir)

lemma sector_wire_geometric {c : ℝ} (hc : 0 < c) :
    P.sector (Layout.wire a b ℕ) (fun p => -c * p.1) (wire ℕ K) =
      ↑(W {a,b} * -Real.log (1 - Real.exp (-c / W {a,b}))) := by
  rcases (P.width_nonneg {a,b} (by simp)).eq_or_lt with he | hd
  · rw [P.sector_wire_zero a b (fun x : ℕ => -c * x) he.symm, ← he, zero_mul]
    apply le_antisymm
    · exact iSup_le fun x => EReal.coe_le_coe_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg _))

    · exact le_iSup_of_le 0 (by simp)
  · have he : Real.exp (-c / W {a,b}) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hc) hd)
    rw [← Real.log_inv]
    refine P.sector_wire_log a b (w := fun x : ℕ => -c * x) hd
      (inv_pos.mpr (sub_pos.mpr he)) ?_
    refine (hasSum_geometric_of_lt_one (Real.exp_pos _).le he).congr_fun fun x => ?_
    rw [← Real.exp_nat_mul, mul_comm (-c), ← mul_div_assoc]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

-- Credit: part of the sector_wire upper bound proof (diagonal decomposition,
-- layout support) adapts val_wire_soft (seed OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum) for scored prices.
end
end
end

/- OAI_NumberTheory_RankCircuits_ScoreSector_Move -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! ## Movement and interpolation -/

section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v : AbsoluteValue K ℝ} {N : Layout S' X} (P : Price W v)

lemma sector_move_on [DecidableEq S] (hN : N.supp.Finite) (hw : N.IsScore w)
    (T : X → K) (f g : S' → S) (s : Finset S')
    (hs : ∀ i ∈ s, Finite (N.Leg i)) (h : ∀ i ∈ N.supp, i ∉ s → f i = g i) :
    P.sector (N.map f) w T ≤ P.sector (N.map g) w T +
      ↑(∑ i ∈ s, W {f i,g i} * Real.log (Nat.card (N.Leg i))) := by
  refine P.sector_map_le_of_hist hN f fun t ht hi a ha => ?_
  refine le_trans ?_ (add_le_add (P.mPay_le_sector g (ht.flat hw) ha) le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← sub_le_iff_le_add', mPay, mPay, ← sub_div, add_sub_add_right_eq_sub, div_le_iff₀ t.cast_len_pos, Finset.sum_mul]
  have : Nonempty t.A := ⟨a⟩
  refine le_trans (le_trans (le_abs_self _)
    (P.move_on _ _ _ _ s (fun i h' => h i (supp_subset hi h')))) (Finset.sum_le_sum ?_)
  intro i his
  have := hs i his

  rw [mul_assoc, mul_comm (Real.log _ : ℝ) t.len, ← Real.log_pow]
  refine mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast Nat.card_pos) ?_) (P.width_nonneg _ (by simp))
  exact_mod_cast castLeg_bound hi i

section

variable {S₁ S₂ : Type} {W₁ : Finset S₁ → ℝ} {W₂ : Finset S₂ → ℝ}
  {v₁ v₂ : AbsoluteValue K ℝ} {w₁ w₂ : X → ℝ} {a b : ℝ}

/-- Sector prices inherit joint convexity (or sublinearity). -/
lemma sector_interp (P₁ : Price W₁ v₁) (P₂ : Price W₂ v₂)
    (hN : N.supp.Finite) (f : S' → S) (f₁ : S' → S₁) (f₂ : S' → S₂)
    (hw₁ : N.IsScore w₁) (hw₂ : N.IsScore w₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ∀ {Y : Type} [Finite Y] (M : Layout S' Y), M.supp ⊆ N.supp → ∀ D,
      P.real (M.map f) D ≤ a * P₁.real (M.map f₁) D + b * P₂.real (M.map f₂) D)
    (hw : ∀ x, T x ≠ 0 → w x ≤ a * w₁ x + b * w₂ x) :
    P.sector (N.map f) w T ≤
      a * P₁.sector (N.map f₁) w₁ T + b * P₂.sector (N.map f₂) w₂ T := by
  refine P.sector_map_le_of_hist hN f fun t ht hi x hx => ?_

  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (P₁.mPay_le_sector f₁ (ht.flat hw₁) hx) (by exact_mod_cast ha))
    (mul_le_mul_of_nonneg_left (P₂.mPay_le_sector f₂ (ht.flat hw₂) hx) (by exact_mod_cast hb)))
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff,
    mPay, mPay, mPay, ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_add, mul_add b, add_add_add_comm _ (a * _)]
  refine div_le_div_of_nonneg_right (add_le_add (hp _ (supp_subset hi) _) ?_) t.cast_len_pos.le
  rw [score, score, score, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => hw _ (read_ne_zero_iff.mp hx _)

/-- Equality under homogeneity with positive scalar. -/
lemma sector_scale (P₁ : Price W₁ v₁) (hN : N.supp.Finite)
    (f : S' → S) (f₁ : S' → S₁) (hw₁ : N.IsScore w₁) (T : X → K) (ha : 0 < a)
    (hp : ∀ {Y : Type} [Finite Y] (M : Layout S' Y), M.supp ⊆ N.supp → ∀ D,
      P.real (M.map f) D = a * P₁.real (M.map f₁) D) :
    P.sector (N.map f) (fun x => a * w₁ x) T = a * P₁.sector (N.map f₁) w₁ T := by
  apply le_antisymm

  · simpa using P.sector_interp (T := T) (w := fun x => a * w₁ x)
      P₁ P₁ hN f f₁ f₁ hw₁ hw₁ ha.le (le_refl 0)
      (fun M h D => by rw [hp M h D, zero_mul, add_zero]) (fun _ _ => by simp)
  · have h := P₁.sector_interp (T := T) (w := w₁)
      P P hN f₁ f f (hw₁.const_mul a) (hw₁.const_mul a) (inv_pos.mpr ha).le (le_refl 0)
      (fun M h D => by rw [zero_mul, add_zero, hp M h D, inv_mul_cancel_left₀ ha.ne'])
      (fun _ _ => by rw [zero_mul, add_zero, inv_mul_cancel_left₀ ha.ne'])
    rw [EReal.coe_zero, zero_mul, add_zero] at h
    have h' := mul_le_mul_of_nonneg_left h (show (0:EReal) ≤ a by exact_mod_cast ha.le)
    rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ha.ne', EReal.coe_one, one_mul] at h'

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

/- OAI_NumberTheory_RankCircuits_ScoreSector -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
## Sector price calculus

The notion `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.sector` is a regularized price for tensors
with real-valued scores (e.g., degree cost of a basis index). Works
on arbitrary layouts, finite or not; standard hypotheses include
`Layout.IsScore` (holds e.g. for sums of local scores), and in
some lemmas we also need finite support of the layout.

Main API, in `OAI.NumberTheory.ExtendedRiemannHypothesis.Price` unless otherwise indicated:

* `Defs`: prices of scored tensors using finite trials with constant total score.
* `Basic`: `payoff_le_sector`, `sector_le`, `sector_add_const`, `sector_equiv`,
  `sector_const_score`, `entry_le_sector`, basic `IsScore` lemmas.
* `Rectangle`: inherited layout of a subrectangle.
* `Slice`: `sector_le_of_hist` upper bound by testing trials with fixed histograms.
* `Refine`: `sector_le_of_hist_inj`, `sector_le_of_fiber` (controlled format),
  `sector_map_le_of_hist`, `mPay_le_sector`: common trials under varying placement.
* `Mono`: `sector_le_of_pull_mul`, `sector_le_of_pull_contract` and primed variant
  (charge log abs. values and scores in local operations),
  `sector_score_mono`, `sector_score_congr`, `sector_le_deg_zero` for degenerations.

* `Finite`: `sector_le_of_cofinal` (upper bound from cofinal system),
  `sector_le_of_rectangle` (finite subrectangles),
  `sector_le_of_finite_match` (match finite set of entries),
  `sector_le_of_pull_contract_finsum` (infinite locally finite contraction).
* `Move`: `sector_move_on`, `sector_interp`, `sector_scale`.
* `Product`: `sector_tmul`, `sector_tpi`, `sector_tpow`.
* `Sum`: `sector_sum_le_soft`, `sector_sum_le`, `sector_le_soft_entry`,
  `sector_const_eq` using embedding `OAI.NumberTheory.RankCircuits.ScoreSector.embedBot`
  from `WithBot ℝ` to `EReal`.
* `Wire`: `sector_wire`, `sector_wire_log`, `sector_wire_zero`, `sector_wire_geometric`.
-/
end

/- OAI_NumberTheory_RankCircuits_Bose_Device -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

/-- A scored tensor. -/
structure Device (S A : Type) where
  X : Type
  loc : Layout S X
  w : X → ℝ
  isScore : loc.IsScore w
  val : X → A

abbrev Reader (S K A : Type) [Field K] [AddCommMonoid A] [Module K A] :=
  Device S (A →ₗ[K] K)

namespace Device

/-- Map of coefficients. -/
abbrev map (D : Device S A) (f : A → B) : Device S B :=
  { D with val := fun x => f (D.val x) }

@[simp] lemma map_val (D : Device S A) (f : A → B) (x : D.X) :
    (D.map f).val x = f (D.val x) := rfl

/-- Constant device with trivial layout. -/
abbrev pure (a : A) : Device S A where
  X := Unit
  loc := .subsingle S Unit
  w := fun _ => 0
  isScore := .const _ _
  val := fun _ => a

/-- Single leg. -/
abbrev atom {X : Type} (s : S) (w : X → ℝ) (f : X → A) : Device S A where
  X := X
  loc := .atom s X
  w := w
  isScore := Layout.isScore_atom s w
  val := f

/-- Product, mapping coefficients. -/
abbrev join (D : Device S A) (E : Device S B) (f : A → B → C) : Device S C where
  X := D.X × E.X
  loc := D.loc.prod E.loc
  w := fun p => D.w p.1 + E.w p.2
  isScore := D.isScore.prod E.isScore
  val := fun p => f (D.val p.1) (E.val p.2)

abbrev prod [Mul A] (D E : Device S A) : Device S A := D.join E (· * ·)

abbrev pi [CommMonoid A] {I : Type} [Fintype I] (D : I → Device S A) :
    Device S A where
  X := ∀ i, (D i).X
  loc := .pi fun i => (D i).loc
  w := fun x => ∑ i, (D i).w (x i)
  isScore := .pi fun i => (D i).isScore
  val := fun x => ∏ i, (D i).val (x i)

abbrev bonus (D : Device S A) (c : ℝ) : Device S A :=
  { D with
    w := fun x => D.w x + c
    isScore := D.isScore.add (.const _ _) }

/-- Price of a device. -/
def price (D : Device S K) : EReal :=
  P.sector D.loc D.w D.val

lemma price_eq {D E : Device S K} (e : D.X ≃ E.X)
    (hl : D.loc.Local E.loc e)
    (he : ∀ x, D.val x = E.val (e x))
    (hw : ∀ x, D.w x = E.w (e x)) :
    D.price P = E.price P :=
  P.sector_equiv e hl he hw

lemma price_prod (D E : Device S K) :
    (D.prod E).price P = D.price P + E.price P :=
  P.sector_tmul D.isScore E.isScore D.val E.val

lemma price_bonus (D : Device S K) (c : ℝ) :
    (D.bonus c).price P = D.price P + c :=
  P.sector_add_const ..

section Read

variable [AddCommMonoid A] [Module K A]

abbrev read (R : Reader S K A) (D : Device S A) : Device S K :=
  R.join D (fun l x => l x)

/-- Price of pairing with a reader. -/
def bill (R : Reader S K A) (D : Device S A) : EReal :=
  (read R D).price P

/-- Contextual preorder. -/
structure Le (D E : Device S A) : Prop where
  test : ∀ R, bill P R D ≤ bill P R E

/-- Equivalence in the contextual preorder. -/
structure Same (D E : Device S A) : Prop where
  test : ∀ R, bill P R D = bill P R E

variable {P} {D E F : Device S A}

lemma Le.refl (D : Device S A) : Le P D D := ⟨fun _ => le_rfl⟩
lemma Le.trans (h : Le P D E) (i : Le P E F) : Le P D F :=
  ⟨fun r => (h.test r).trans (i.test r)⟩

lemma Le.antisymm (h : Le P D E) (i : Le P E D) : Same P D E :=
  ⟨fun r => (h.test r).antisymm (i.test r)⟩
lemma Same.le (h : Same P D E) : Le P D E := ⟨fun r => (h.test r).le⟩
lemma Same.ge (h : Same P D E) : Le P E D := ⟨fun r => (h.test r).ge⟩
lemma Same.refl (D : Device S A) : Same P D D := ⟨fun _ => rfl⟩
lemma Same.trans (h : Same P D E) (i : Same P E F) : Same P D F :=
  ⟨fun r => (h.test r).trans (i.test r)⟩
lemma Same.symm (h : Same P D E) : Same P E D := ⟨fun r => (h.test r).symm⟩

lemma Le.map [AddCommMonoid B] [Module K B] (h : Le P D E)
    {H : Type*} [FunLike H A B] [LinearMapClass H K A B] (f : H) :
    Le P (D.map f) (E.map f) := by
  refine ⟨fun r => ?_⟩
  exact h.test (r.map fun l => l.comp (LinearMap.ofClass f))

lemma Same.map [AddCommMonoid B] [Module K B] (h : Same P D E)
    {H : Type*} [FunLike H A B] [LinearMapClass H K A B] (f : H) :
    Same P (D.map f) (E.map f) :=
  (h.le.map f).antisymm (h.ge.map f)

lemma bill_bonus (R : Reader S K A) (D : Device S A) (c : ℝ) :
    bill P R (D.bonus c) = bill P R D + c := by
  unfold bill
  rw [← price_bonus]
  refine price_eq P (.refl (R.X × D.X)) (fun _ _ _ h => h) (fun _ => rfl) ?_
  simp [add_assoc]

lemma Le.bonus (h : Le P D E) (c : ℝ) : Le P (D.bonus c) (E.bonus c) := by
  refine ⟨fun r => ?_⟩
  rw [bill_bonus, bill_bonus]
  exact add_le_add (h.test r) le_rfl

lemma same_equiv (e : D.X ≃ E.X) (hl : D.loc.Local E.loc e)
    (he : ∀ x, D.val x = E.val (e x))
    (hw : ∀ x, D.w x = E.w (e x)) :
    Same P D E := by
  refine ⟨fun r => ?_⟩
  unfold bill
  refine price_eq P (Equiv.prodCongr (.refl _) e) (fun s _ _ h => ⟨h.1,hl s h.2⟩) ?_ ?_
  · simp [he]
  · simp [hw]

lemma le_mul (f : D.X → E.X) (g : D.X → K) (hl : D.loc.Local E.loc f)
    (hg : D.loc.Pure g)
    (he : ∀ x, D.val x = g x • E.val (f x))
    (hw : ∀ x, g x ≠ 0 → D.w x + Real.log (v (g x)) ≤ E.w (f x)) :
    Le P D E := by
  refine ⟨fun r => ?_⟩
  unfold bill price
  refine P.sector_le_of_pull_mul (read r E).isScore
    (f := fun p => (p.1, f p.2)) (fun s _ _ h => ⟨h.1,hl s h.2⟩)
    (hg.pull (r.loc.local_snd D.loc)) ?_ ?_
  · simp [he, mul_comm]
  · rintro ⟨i,x⟩ h
    simp only [add_assoc]
    exact add_le_add le_rfl (hw _ (fun hz => h (by simp [he,hz])))

lemma le_of (f : D.X → E.X) (hl : D.loc.Local E.loc f)
    (he : ∀ x, D.val x = E.val (f x))
    (hw : ∀ x, D.w x ≤ E.w (f x)) :
    Le P D E :=
  le_mul f (fun _ => 1) hl (D.loc.pure_const _) (by simpa) (by simpa)

lemma le_sum {Y : Type} {L : Layout S Y} (hfin : L.supp.Finite)
    (f : D.X × Y → E.X) (g : D.X × Y → K) (hl : (D.loc.prod L).Local E.loc f)
    (hg : (D.loc.prod L).Pure g)
    (s : D.X → Finset Y)
    (hz : ∀ x y, y ∉ s x → g (x,y) = 0 ∨ E.val (f (x,y)) = 0)
    (he : ∀ x, D.val x = ∑ y ∈ s x, g (x,y) • E.val (f (x,y)))
    (hw : ∀ x, g x ≠ 0 → E.val (f x) ≠ 0 → D.w x.1 + Real.log (v (g x)) ≤ E.w (f x)) :
    Le P D E := by
  refine ⟨fun r => ?_⟩
  unfold bill price
  have hs (p : (read r D).X) :
      (Function.support fun y => (read r E).val (p.1,f (p.2,y)) * g (p.2,y)) ⊆ ↑(s p.2) :=
    by
      intro y hy
      by_contra h
      apply hy
      rcases hz _ _ h with h0 | h0 <;> simp [h0]
  refine P.sector_le_of_pull_contract_finsum hfin
    (fun p => (p.1.1,f (p.1.2,p.2))) (fun p => g (p.1.2,p.2))
    (read r E).isScore
    (fun i _ _ h => ⟨h.1.1, hl i ⟨h.1.2,h.2⟩⟩)
    ?_ ?_ ?_ ?_

  · exact hg.pull (fun i _ _ h => ⟨h.1.2,h.2⟩)
  · intro p
    exact (s p.2).finite_toSet.subset (hs p)
  · intro p
    rw [finsum_eq_sum_of_support_subset _ (hs p)]
    simp [he, mul_comm]
  · intro i hv hi
    have hn : E.val (f (i.1.2,i.2)) ≠ 0 := fun h => hv (by simp [h])
    simpa [add_assoc] using add_le_add (le_refl (r.w i.1.1)) (hw _ hi hn)

end Read

variable [CommSemiring A] [Algebra K A]

/-- Consume one device in a reader. -/
abbrev extend (R : Reader S K A) (D : Device S A) : Reader S K A :=
  R.join D fun l x => l.comp (LinearMap.mulLeft K x)

lemma bill_prod (R : Reader S K A) (D E : Device S A) :
    bill P R (D.prod E) = bill P (extend R D) E := by
  unfold bill
  refine price_eq P (Equiv.prodAssoc ..).symm
    (fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩) (fun _ => rfl)
    (fun _ => (add_assoc ..).symm)

lemma prod_comm (D E : Device S A) : Same P (D.prod E) (E.prod D) :=
  same_equiv (.prodComm ..) (fun _ _ _ h => ⟨h.2,h.1⟩)
    (fun _ => mul_comm ..) (fun _ => add_comm ..)

lemma prod_assoc (D E F : Device S A) :
    Same P ((D.prod E).prod F) (D.prod (E.prod F)) :=
  same_equiv (.prodAssoc ..) (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
    (fun _ => mul_assoc ..) (fun _ => add_assoc ..)

lemma prod_one (D : Device S A) : Same P (D.prod (pure 1)) D :=
  same_equiv (.prodPUnit _) (fun _ _ _ h => h.1)
    (fun _ => mul_one _) (fun _ => add_zero _)

lemma one_prod (D : Device S A) : Same P ((pure 1).prod D) D :=
  (prod_comm ..).trans (prod_one ..)

lemma prod_bonus (D E : Device S A) (c : ℝ) :
    Same P (D.prod (E.bonus c)) ((D.prod E).bonus c) :=
  same_equiv (.refl _) (fun _ _ _ h => h)
    (fun _ => rfl) (fun _ => (add_assoc ..).symm)

lemma bonus_prod (D E : Device S A) (c : ℝ) :
    Same P ((D.bonus c).prod E) ((D.prod E).bonus c) :=
  same_equiv (.refl _) (fun _ _ _ h => h)
    (fun _ => rfl) (fun _ => add_right_comm ..)

variable {P} {D E D' E' : Device S A}

lemma Le.prod_right (h : Le P E E') (D : Device S A) : Le P (D.prod E) (D.prod E') := by
  refine ⟨fun r => ?_⟩
  rw [bill_prod,bill_prod]
  exact h.test _

lemma Le.prod_left (h : Le P D D') (E : Device S A) : Le P (D.prod E) (D'.prod E) :=
  (prod_comm ..).le.trans ((h.prod_right _).trans (prod_comm ..).le)

lemma Le.prod (h : Le P D D') (i : Le P E E') : Le P (D.prod E) (D'.prod E') :=
  (h.prod_left E).trans (i.prod_right _)

lemma Same.prod (h : Same P D D') (i : Same P E E') : Same P (D.prod E) (D'.prod E') :=
  (h.le.prod i.le).antisymm (h.ge.prod i.ge)

end Device
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Stock -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Reusable devices -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

namespace Device
variable [CommSemiring A] [Algebra K A]

/-- Idempotent device above the unit. On these devices, product is a join. -/
structure Stock (D : Device S A) : Prop where
  base : Le P (pure 1) D
  clone : Le P (D.prod D) D

variable {P} {D E F : Device S A}

lemma Stock.same (h : Stock P D) (e : Same P D E) : Stock P E :=
  ⟨h.base.trans e.le, (e.ge.prod e.ge).trans (h.clone.trans e.le)⟩

lemma stock_one : Stock P (pure (1:A)) :=
  ⟨.refl _,(prod_one ..).le⟩

lemma Stock.fst (h : Stock P E) (D : Device S A) : Le P D (D.prod E) :=
  (prod_one ..).ge.trans (h.base.prod_right D)

lemma Stock.snd (h : Stock P D) (E : Device S A) : Le P E (D.prod E) :=
  (one_prod ..).ge.trans (h.base.prod_left E)

lemma Stock.sup (h : Stock P F) (h₁ : Le P D F) (h₂ : Le P E F) : Le P (D.prod E) F :=
  (h₁.prod h₂).trans h.clone

lemma prod_prod (D E F G : Device S A) :
    Same P ((D.prod E).prod (F.prod G)) ((D.prod F).prod (E.prod G)) := by
  refine same_equiv (.prodProdProdComm ..) ?_ ?_ ?_
  · exact fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩
  · intro; exact mul_mul_mul_comm ..
  · intro; exact add_add_add_comm ..


lemma Stock.prod (h : Stock P D) (i : Stock P E) : Stock P (D.prod E) :=
  ⟨h.base.trans (i.fst D), (prod_prod ..).le.trans (h.clone.prod i.clone)⟩

section Map

variable [CommSemiring B] [Algebra K B]
variable {H : Type*} [FunLike H A B] [AlgHomClass H K A B]

lemma map_one_device (f : H) : Same P ((pure 1).map f) (pure 1) :=
  same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_one f) (fun _ => rfl)

lemma map_prod_device (D E : Device S A) (f : H) :
    Same P ((D.prod E).map f) ((D.map f).prod (E.map f)) :=
  same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_mul f ..) (fun _ => rfl)

lemma map_pi_device {I : Type} [Fintype I] (D : I → Device S A) (f : H) :
    Same P ((pi D).map f) (pi (fun i => (D i).map f)) :=
  same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_prod f ..) (fun _ => rfl)

lemma Stock.map (h : Stock P D) (f : H) : Stock P (D.map f) :=
  ⟨(map_one_device f).ge.trans (h.base.map f),
   (map_prod_device ..).ge.trans (h.clone.map f)⟩

end Map


variable {I : Type} [Fintype I]

lemma pi_empty [IsEmpty I] (D : I → Device S A) :
    Same P (pi D) (pure 1) := by
  refine same_equiv (Equiv.ofUnique _ _) (fun _ _ _ _ => ?_) ?_ ?_
  · trivial
  · simp
  · simp

lemma pi_split (D : I → Device S A) (i : I) :
    Same P (pi D) ((D i).prod (pi fun j : {j // j ≠ i} => D j)) :=
  same_equiv (.piSplitAt i _)
    (fun _ _ _ h => ⟨h i,fun j => h j⟩)
    (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i)
    (fun _ => Fintype.sum_eq_add_sum_subtype_ne _ i)

lemma pi_closed (M : Device S A → Prop)
    (congr : ∀ D E, Same P D E → M E → M D)
    (base : M (pure 1))
    (mul : ∀ D E, M D → M E → M (D.prod E))
    {I : Type} [Fintype I] {D : I → Device S A} (h : ∀ i, M (D i)) :
    M (pi D) := by
  cases isEmpty_or_nonempty I with
  | inl _ => exact congr _ _ (pi_empty D) base
  | inr hI =>
    obtain ⟨i⟩ := hI
    refine congr _ _ (pi_split D i) (mul _ _ (h i) ?_)
    exact pi_closed M congr base mul (fun _ => h _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (fun e => e rfl)


lemma stock_pi {D : I → Device S A} (h : ∀ i, Stock P (D i)) : Stock P (pi D) :=
  pi_closed (Stock P) (P:=P) (fun _ _ e hh => hh.same e.symm) stock_one (fun _ _ => Stock.prod) h

lemma le_pi {D : I → Device S A} (h : ∀ i, Stock P (D i)) (i : I) : Le P (D i) (pi D) :=
  ((stock_pi (fun j : {j // j ≠ i} => h j)).fst _).trans (pi_split D i).ge

lemma Stock.pi_le (he : Stock P E) {D : I → Device S A} (h : ∀ i, Le P (D i) E) : Le P (pi D) E :=
  pi_closed (fun d => Le P d E) (P:=P) (fun _ _ e hh => e.le.trans hh) he.base
    (fun _ _ => he.sup) h

lemma pi_le_pi {I : Type} [Fintype I] {D E : I → Device S A} (h : ∀ i, Le P (D i) (E i)) :
    Le P (pi D) (pi E) := by
  cases isEmpty_or_nonempty I with
  | inl _ => exact (pi_empty D).le.trans (pi_empty E).ge
  | inr hI =>
    obtain ⟨i⟩ := hI
    refine (pi_split D i).le.trans (Le.trans ((h i).prod ?_) (pi_split E i).ge)
    exact pi_le_pi (fun _ => h _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (fun e => e rfl)

lemma same_pi {D E : I → Device S A} (h : ∀ i, Same P (D i) (E i)) :
    Same P (pi D) (pi E) :=
  (pi_le_pi (fun i => (h i).le)).antisymm (pi_le_pi (fun i => (h i).ge))

end Device
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Atom -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # One-site devices -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

namespace Device

/-- A one-site device. -/
structure Here (s : S) (D : Device S A) : Prop where
  rel : ∀ i x y, D.loc.rel i x y ↔ (i = s → x = y)

lemma here_pure (s : S) (a : A) : Here s (pure a) :=
  ⟨fun _ _ _ => iff_of_true trivial (fun _ => rfl)⟩
lemma here_atom {X : Type} (s : S) (w : X → ℝ) (f : X → A) : Here s (atom s w f) :=
  ⟨fun _ _ _ => .rfl⟩

variable {P} {s : S} {D E : Device S A}

lemma Here.prod [Mul A] (h : Here s D) (k : Here s E) : Here s (D.prod E) := by
  refine ⟨fun i x y => ?_⟩
  change (_ ∧ _) ↔ _
  rw [h.rel,k.rel]
  exact ⟨fun ⟨h,k⟩ e => Prod.ext (h e) (k e),
    fun h => ⟨fun e => congrArg Prod.fst (h e),fun e => congrArg Prod.snd (h e)⟩⟩

lemma Here.bonus (h : Here s D) (c) : Here s (D.bonus c) := ⟨h.rel⟩
lemma Here.map (h : Here s D) (f : A → B) : Here s (D.map f) := ⟨h.rel⟩

lemma here_pi [CommMonoid A] {I : Type} [Fintype I] {D : I → Device S A}
    (h : ∀ i, Here s (D i)) : Here s (pi D) := by
  refine ⟨fun u x y => ⟨fun h' e => funext fun i => ((h i).rel ..).1 (h' i) e, ?_⟩⟩
  intro h' i
  exact ((h i).rel ..).2 (fun e => congrFun (h' e) i)

lemma Here.loc (hD : Here s D) (hE : Here s E) (f : D.X → E.X) :
    D.loc.Local E.loc f :=
  fun _ _ _ h => (hE.rel ..).2 (fun e => congrArg f ((hD.rel ..).1 h e))

variable [AddCommMonoid A] [Module K A]

lemma here_le (hD : Here s D) (hE : Here s E) (f : D.X → E.X)
    (he : ∀ x, D.val x = E.val (f x)) (hw : ∀ x, D.w x ≤ E.w (f x)) :
    Le P D E :=
  le_of f (hD.loc hE _) he hw

lemma here_le_mul (hD : Here s D) (hE : Here s E)
    (f : D.X → E.X) (g : D.X → K)
    (he : ∀ x, D.val x = g x • E.val (f x))
    (hw : ∀ x, g x ≠ 0 → D.w x + Real.log (v (g x)) ≤ E.w (f x)) :
    Le P D E :=
  le_mul f g (hD.loc hE _)
    (Layout.At.pure (s:=s) (fun _ _ h => congrArg g ((hD.rel ..).1 h rfl))) he hw

lemma here_le_sum (hD : Here s D) (hE : Here s E) {Y : Type}
    (f : D.X → Y → E.X) (g : D.X → Y → K) (F : D.X → Finset Y)
    (he : ∀ x, D.val x = ∑ y ∈ F x, g x y • E.val (f x y))
    (hw : ∀ x y, y ∈ F x → g x y ≠ 0 → D.w x + Real.log (v (g x y)) ≤ E.w (f x y)) :
    Le P D E := by
  refine le_sum ((Set.finite_singleton s).subset (Layout.supp_atom s Y))
    (fun p => f p.1 p.2) (fun p => if p.2 ∈ F p.1 then g p.1 p.2 else 0)
    ?_ (Layout.At.pure (s:=s) ?_) F (fun _ _ h => Or.inl (ite_eq_right h)) ?_ ?_
  · intro i p q h
    apply (hE.rel ..).2
    intro e
    rw [Prod.ext ((hD.rel ..).1 h.1 e) (h.2 e)]
  · intro p q h
    rw [Prod.ext ((hD.rel ..).1 h.1 rfl) (h.2 rfl)]
  · intro x
    exact (he x).trans (Finset.sum_congr rfl (fun y hy => by simp [hy]))
  · rintro ⟨x,y⟩
    intro hy _
    by_cases h : y ∈ F x
    · simpa only [ite_eq_left h] using hw x y h (by simpa [h] using hy)
    · simp [h] at hy

end Device
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end
