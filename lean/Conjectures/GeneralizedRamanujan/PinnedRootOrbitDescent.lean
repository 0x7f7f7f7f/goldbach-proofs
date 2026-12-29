import Mathlib
import Conjectures.GeneralizedRamanujan.LeviParameterTransport.LocalInductionSteps
import Conjectures.GeneralizedRamanujan.CuspidalLocalFactor
namespace ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {W : Type} [AddCommGroup W] [Module K W]

def band (A : End K V) (s : Finset K) := ⨆ z ∈ s, A.eigenspace z

theorem drop_mode (A : End K V) (s : Finset K) (z : K) (hz : z ∉ s) :
    (band A s).map (A - z • 1) = band A s := by
  unfold band
  simp only [Submodule.map_iSup]
  refine iSup_congr fun w => iSup_congr fun hw => ?_
  have h : w - z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
  have eq (x : V) (hx : x ∈ A.eigenspace w) :
      (A - z • 1 : End K V) x = (w - z) • x := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,End.mem_eigenspace_iff.mp hx,sub_smul]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [eq x hx]
    exact Submodule.smul_mem _ _ hx
  · intro x hx
    refine ⟨(w-z)⁻¹ • x,Submodule.smul_mem _ _ hx,?_⟩
    rw [map_smul,eq x hx,inv_smul_smul₀ h]

theorem band_insert (A : End K V) (s : Finset K) (z : K) [DecidableEq K] :
    band A (insert z s) = A.eigenspace z ⊔ band A s := by
  simp [band,Finset.mem_insert,iSup_or,iSup_sup_eq]

theorem reflect_band (A : End K V) (B : End K W) (f : V →ₗ[K] W) (hin : Function.Injective f)
    (hf : ∀ x, f (A x) = B (f x)) (s : Finset K) (x : V) (hx : f x ∈ band B s) :
    x ∈ band A s := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp [band] at hx ⊢
    exact hin (hx.trans (map_zero f).symm)
  | @insert z s hz ih =>
    rw [band_insert] at hx ⊢
    obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp hx
    let D : End K V := A - z • 1
    have he : f (D x) = (B - z • 1 : End K W) v := by
      simp only [D,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,map_sub,
        map_smul,hf,← e,map_add,smul_add,End.mem_eigenspace_iff.mp hu,add_sub_add_left_eq_sub]
    have hd := ih (D x) (by
      rw [he,← drop_mode B s z hz]
      exact ⟨_,hv,rfl⟩)
    rw [← drop_mode A s z hz] at hd
    obtain ⟨a,ha,eq⟩ := hd
    refine Submodule.mem_sup.mpr ⟨x-a,?_,a,ha,sub_add_cancel _ _⟩
    have h : D (x-a) = 0 := by rw [map_sub,eq,sub_self]
    exact End.mem_eigenspace_iff.mpr (sub_eq_zero.mp h)
end
end ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def shift : End K (ℕ → V) where
  toFun f m := f (m+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def orbit (A : End K V) : V →ₗ[K] (ℕ → V) where
  toFun x m := (A ^ m) x
  map_add' x y := funext fun _ => map_add _ x y
  map_smul' z x := funext fun _ => map_smul _ z x

theorem of_orbit (A : End K V) (x : V)
    (h : orbit A x ∈ ⨆ z : K, (shift (V := V) (K := K)).eigenspace z) :
    x ∈ ⨆ z : K, A.eigenspace z := by
  let B : End K (ℕ → V) := shift
  obtain ⟨s,hs⟩ := (Submodule.mem_iSup_iff_exists_finset (p := B.eigenspace)).mp h
  apply (Submodule.mem_iSup_iff_exists_finset (p := A.eigenspace)).mpr
  have hi : Function.Injective (orbit A) := by
    intro u v e
    have h0 : (A ^ 0) u = (A ^ 0) v := congrFun e 0
    simpa only [pow_zero,one_apply_eq_self] using h0
  have hf (u : V) : orbit A (A u) = shift (K := K) (orbit A u) := by
    funext m
    change (A ^ m) (A u) = (A ^ (m+1)) u
    rw [pow_succ,mul_apply_eq_comp]
  exact ⟨s,reflect_band A B (orbit A) hi hf s x hs⟩

variable {r : ℕ}

theorem eval_power (a : Weight r) (t : SplitPoints r K) (m : ℕ) :
    wtEval a (t ^ m) = wtEval a t ^ m := by
  simp only [wtEval,Pi.pow_apply,← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
end
end ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {n r : ℕ}

theorem laurent_modes (f : SplitPoints r K → K) (hf : LaurentCoord f)
    (t : SplitPoints r K) (v : Fin n → K) :
    (fun m : ℕ => f (t ^ m) • v) ∈
      ⨆ z : K, (shift (V := Fin n → K) (K := K)).eigenspace z := by
  obtain ⟨s,c,hc⟩ := hf
  let g (a : Weight r) (m : ℕ) := (c a * (wtEval a t : K) ^ m) • v
  have eq : (fun m : ℕ => f (t ^ m) • v) = ∑ a ∈ s, g a := by
    funext m
    simp only [hc,eval_power,Units.val_pow_eq_pow_val,Finset.sum_smul,Finset.sum_apply,g]
  rw [eq]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.mem_iSup_of_mem (wtEval a t : K)
  apply End.mem_eigenspace_iff.mpr
  funext m
  change g a (m+1) = (wtEval a t : K) • g a m
  simp only [g,pow_succ,smul_smul]
  rw [mul_comm ((wtEval a t : K) ^ m),mul_left_comm]
end
end ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {n r : ℕ} {H : Subgroup (GLPoints n K)}

theorem expand_action (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    Matrix.toLin' M v = ∑ i, ∑ j, M i j • Pi.single i (v j) := by
  funext k
  simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.single_apply]

theorem torus_diagonal (T : TorusChart r H) (t : SplitPoints r K) :
    (⨆ z : K, End.eigenspace (Matrix.toLin' (T.t t).val) z) = ⊤ := by
  apply top_unique
  intro v _
  apply of_orbit
  have e : orbit (Matrix.toLin' (T.t t).val) v =
      ∑ i, ∑ j, fun m : ℕ => (T.t (t ^ m)).val i j • Pi.single i (v j) := by
    funext m
    simp only [orbit,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,map_pow,
      Units.val_pow_eq_pow_val,← Matrix.toLin'_pow]
    exact expand_action _ v
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    laurent_modes _ (T.regular i j) t _
end
end ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {n r : ℕ} {H : Subgroup (GLPoints n K)}

theorem diagonal_conjugate (T : TorusChart r H) (x g : H) (t : SplitPoints r K)
    (h : g * x * g⁻¹ = ⟨T.t t,T.inside ⟨t,rfl⟩⟩) :
    (⨆ z : K, End.eigenspace (Matrix.toLin' x.val.val) z) = ⊤ := by
  let A : End K (Fin n → K) := Matrix.toLin' x.val.val
  let B : End K (Fin n → K) := Matrix.toLin' (T.t t).val
  let f := Matrix.toLin' g.val.val
  have hi : Function.Injective f := by
    have l : Matrix.toLin' g.val.inv ∘ₗ f = 1 := by
      rw [show f = Matrix.toLin' g.val.val from rfl,← Matrix.toLin'_mul,
        g.val.inv_val,Matrix.toLin'_one]
      rfl
    exact Function.LeftInverse.injective (g := Matrix.toLin' g.val.inv)
      (fun v => DFunLike.congr_fun l v)
  have hf (v) : f (A v) = B (f v) := by
    have eq : g.val * x.val = T.t t * g.val := by
      have e := congrArg Subtype.val (congrArg (fun y : H => y * g) h)
      simpa only [mul_assoc,inv_mul_cancel,mul_one,Subgroup.coe_mul] using e
    have q : f ∘ₗ A = B ∘ₗ f := by
      unfold f A B
      rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul]
      exact congrArg (fun y : GLPoints n K => Matrix.toLin' y.val) eq
    exact DFunLike.congr_fun q v
  apply top_unique
  intro x _
  have hx : f x ∈ ⨆ z : K, B.eigenspace z := by
    rw [show (⨆ z : K, B.eigenspace z) = ⊤ from torus_diagonal T t]
    exact Submodule.mem_top
  obtain ⟨s,hs⟩ := (Submodule.mem_iSup_iff_exists_finset (p := B.eigenspace)).mp hx
  exact (Submodule.mem_iSup_iff_exists_finset (p := A.eigenspace)).mpr
    ⟨s,reflect_band A B f hi hf s x hs⟩
end
end ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {n r : ℕ} {H : Subgroup (GLPoints n K)}

theorem central_conjugate (T : TorusChart r H) (x : H)
    (hc : ∀ t, x.val * T.t t = T.t t * x.val) :
    ∃ (g : H) (t : SplitPoints r K), g * x * g⁻¹ = ⟨T.t t,T.inside ⟨t,rfl⟩⟩ := by
  obtain ⟨t,ht⟩ := T.maximal _ x.property hc
  exact ⟨1,t,by rw [one_mul,inv_one,mul_one]; exact Subtype.ext ht.symm⟩

theorem full_positive [TopologicalSpace K] (S : StandardLevi H r)
    (h : S.G.group.geom ≤ S.L.geom) (a b : Weight r)
    (ha : SimpleWeight S.torus S.G.borel.geom a) (_ : CorootOf S.torus a b) :
    Positive S.torus S.L.geom a := by
  obtain ⟨u,h₁,h₂,h₃,h₄,h₅⟩ := ha.1
  exact ⟨u,h₁,h₂,h₃,fun t => h (S.inGroup (S.standard (h₄ t))),h₅⟩

theorem full_of_trivial_torus [TopologicalSpace K] (S : StandardLevi H r)
    (h : ∀ t, S.torus.t t = 1) : S.G.group.geom ≤ S.L.geom := by
  intro x hx
  apply S.contained
  exact S.torus.maximal _ hx (by intro t; rw [h,mul_one,one_mul])
end
end ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum


namespace ResearchSupport.Defs.Ramanujan.C3
def FullLeviGoal : Prop := (by
  classical
  exact ∀ (K : Type) [Field K] [TopologicalSpace K] (n r : ℕ)
    (A : Subgroup (ResearchSupport.Defs.Ramanujan.C3.MatGroup n K)) (S : ResearchSupport.Defs.Ramanujan.C3.StandardLevi A r),
    S.G.group.geom ≤ S.L.geom ↔
      (∀ a b, ResearchSupport.Defs.Ramanujan.C3.SimpleWeight S.torus S.G.borel.geom a →
        ResearchSupport.Defs.Ramanujan.C3.CorootOf S.torus a b → ResearchSupport.Defs.Ramanujan.C3.Positive S.torus S.L.geom a))

end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3.WeylLift
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [IsAlgClosed K] [FiniteDimensional K V]

theorem common_vector (D G : End K V) (hc : Commute D G) (z : K)
    (hz : D.HasEigenvalue z) :
    ∃ a : K, ∃ v : V, v ≠ 0 ∧ D v = z • v ∧ G v = a • v := by
  let E := D.eigenspace z
  have hi : ∀ x ∈ E, G x ∈ E := by
    intro x hx
    apply End.mem_eigenspace_iff.mpr
    rw [show D (G x) = G (D x) from DFunLike.congr_fun hc.eq x,
      End.mem_eigenspace_iff.mp hx,map_smul]
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hz
  obtain ⟨a,ha⟩ := End.exists_eigenvalue (G.restrict hi)
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  exact ⟨a,v.val,fun e => hv.2 (Subtype.ext e),End.mem_eigenspace_iff.mp v.property,
    congrArg Subtype.val hv.apply_eq_smul⟩

omit [IsAlgClosed K] in
theorem finite_powers (s : Set K) (hs : s.Finite) (z a : K) (ha : a ≠ 0) (hz : z ≠ 0)
    (h : ∀ m : ℕ, a * z ^ m ∈ s) : z ^ (Nat.card s).factorial = 1 := by
  classical
  let : Fintype s := hs.fintype
  let f (i : Fin ((Nat.card s) + 1)) : s := ⟨_,h i⟩
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_fin,Nat.card_eq_fintype_card]; omega)
  have aux (i j : Fin ((Nat.card s) + 1)) (hlt : i < j) (he : f i = f j) : z ^ (Nat.card s).factorial = 1 := by
    have eq : z ^ i.val = z ^ j.val := mul_left_cancel₀ ha (congrArg Subtype.val he)
    have h1 : z ^ (j.val-i.val) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero i.val hz)
      rw [← pow_add,Nat.add_sub_of_le hlt.le,mul_one,eq]
    obtain ⟨k,hk⟩ := Nat.dvd_factorial (show 0 < j.val-i.val by omega)
      (show j.val-i.val ≤ (Nat.card s) by omega)
    rw [hk,pow_mul,h1,one_pow]
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · exact aux i j hlt e
  · exact aux j i hlt e.symm
end
end ResearchSupport.Defs.Ramanujan.C3.WeylLift

namespace ResearchSupport.Defs.Ramanujan.C3.WeylLift
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [IsAlgClosed K] [FiniteDimensional K V]

def period (G : End K V) := (Nat.card {a : K | G.HasEigenvalue a}).factorial

theorem shear_period (D G X : End K V) (hd : Function.Injective D) (hg : Function.Injective G)
    (hx : Function.Injective X) (hc : Commute D G) (he : G * X = X * D * G)
    (hm : Commute D X) (z : K) (hz : D.HasEigenvalue z) : z ^ period G = 1 := by
  obtain ⟨a,v,hv,hdv,hgv⟩ := common_vector D G hc z hz
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hgv
    exact hv (hg (hgv.trans (map_zero G).symm))
  have hn : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hdv
    exact hv (hd (hdv.trans (map_zero D).symm))
  apply finite_powers _ G.finite_hasEigenvalue z a ha hn
  intro m
  suffices ∃ w : V, w ≠ 0 ∧ D w = z • w ∧ G w = (a * z ^ m) • w by
    obtain ⟨w,h,h',e⟩ := this
    exact End.hasEigenvalue_of_hasEigenvector (x := w) ⟨End.mem_eigenspace_iff.mpr e,h⟩
  induction m with
  | zero => exact ⟨v,hv,hdv,by simpa using hgv⟩
  | succ m ih =>
    obtain ⟨w,hw,h₁,h₂⟩ := ih
    refine ⟨X w,fun e => hw (hx (e.trans (map_zero X).symm)),?_,?_⟩
    · rw [show D (X w) = X (D w) from DFunLike.congr_fun hm.eq w,h₁,map_smul]
    · rw [show G (X w) = X (D (G w)) from DFunLike.congr_fun he w,h₂,map_smul,h₁,
        map_smul,map_smul,smul_smul,pow_succ,mul_assoc]
end
end ResearchSupport.Defs.Ramanujan.C3.WeylLift

namespace ResearchSupport.Defs.Ramanujan.C3.WeylLift
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [IsAlgClosed K] [FiniteDimensional K V]

theorem shear_order (D G X : (End K V)ˣ) (hc : Commute D G) (he : G * X = X * D * G)
    (hm : Commute D X) (h : (⨆ z : K, D.val.eigenspace z) = ⊤) : D ^ period G.val = 1 := by
  have hi (u : (End K V)ˣ) : Function.Injective u.val :=
    Function.LeftInverse.injective (g := u.inv) (fun v => DFunLike.congr_fun u.inv_val v)
  let d := period G.val
  have hs : (⨆ z : K, D.val.eigenspace z) ≤ LinearMap.ker (D.val ^ d - 1 : End K V) := by
    apply iSup_le
    intro z v hv
    rw [LinearMap.mem_ker,LinearMap.sub_apply,one_apply_eq_self,sub_eq_zero]
    by_cases hn : v = 0
    · rw [hn,map_zero]
    have hz : D.val.HasEigenvalue z := End.hasEigenvalue_of_hasEigenvector (x := v) ⟨hv,hn⟩
    have eq := shear_period D.val G.val X.val (hi _) (hi _) (hi _)
      (congrArg Units.val hc.eq) (congrArg Units.val he) (congrArg Units.val hm.eq) z hz
    have aux (i : ℕ) : (D.val ^ i) v = z ^ i • v := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ',mul_apply_eq_comp,ih,map_smul,End.mem_eigenspace_iff.mp hv,
          smul_smul,pow_succ]
    rw [aux,show z ^ d = 1 from eq,one_smul]
  rw [h] at hs
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_one]
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique hs))
end
end ResearchSupport.Defs.Ramanujan.C3.WeylLift

namespace ResearchSupport.Defs.Ramanujan.C3.WeylLift
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [IsAlgClosed K] {m r : ℕ} {J : Subgroup (GLPoints m K)} {T : TorusChart r J}

theorem split_divisible (d : ℕ) (hd : 0 < d) (t : SplitPoints r K) :
    ∃ s : SplitPoints r K, s ^ d = t := by
  choose x h using fun i => IsAlgClosed.exists_pow_nat_eq (t i : K) hd
  have hn (i) : x i ≠ 0 := by
    intro e
    exact (t i).ne_zero (by rw [← h i,e,zero_pow hd.ne'])
  exact ⟨fun i => Units.mk0 (x i) (hn i),funext fun i => Units.ext (by
    rw [Pi.pow_apply,Units.val_pow_eq_pow_val]; exact h i)⟩

theorem normalizer_shear (g : GLPoints m K) (δ : SplitPoints r K →* SplitPoints r K)
    (hz : ∀ t, δ (δ t) = 1) (h : ∀ t, g * T.t t * g⁻¹ = T.t (t * δ t)) :
    ∀ t, δ t = 1 := by
  let e : GLPoints m K ≃* (End K (Fin m → K))ˣ := Matrix.GeneralLinearGroup.toLin
  intro t
  obtain ⟨s,rfl⟩ := split_divisible (period (e g).val) (Nat.factorial_pos _) t
  have hc : Commute (T.t (δ s)) g := by
    have eq := h (δ s)
    rw [hz,mul_one] at eq
    exact (mul_inv_eq_iff_eq_mul.mp eq).symm
  have he : g * T.t s = T.t s * T.t (δ s) * g := by
    rw [← map_mul,← h,mul_assoc _ g⁻¹,inv_mul_cancel,mul_one]
  have hm : Commute (T.t (δ s)) (T.t s) := (Commute.all _ _).map T.t
  have hd : (⨆ z : K, (e (T.t (δ s))).val.eigenspace z) = ⊤ :=
    TorusSpectrum.torus_diagonal T (δ s)
  apply T.injective
  apply e.injective
  rw [map_pow,map_pow,map_pow,map_one,map_one]
  exact shear_order _ _ (e (T.t s)) (hc.map e) (by simp only [← map_mul,he]) (hm.map e) hd
end
end ResearchSupport.Defs.Ramanujan.C3.WeylLift

namespace ResearchSupport.Defs.Ramanujan.C3.WeylLift
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [IsAlgClosed K] {m r : ℕ} {J : Subgroup (GLPoints m K)} {T : TorusChart r J}

omit [IsAlgClosed K] in
theorem reflected_weight {a b : Weight r} (h : pairing b a = 2) (t : SplitPoints r K) :
    wtEval b (t * coEval a (wtEval b t)⁻¹) = wtEval (-b) t := by
  have e : ∀ x y : SplitPoints r K, wtEval b (x*y) = wtEval b x * wtEval b y := by
    intros
    simp only [wtEval,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]
  rw [e,eval_pair,h,show wtEval (-b) t = (wtEval b t)⁻¹ by simp [wtEval]]
  group

theorem normalizer_unique (g : GLPoints m K) (q : SplitPoints r K → SplitPoints r K)
    (h : ∀ t, g * T.t t * g⁻¹ = T.t (q t)) (b : Weight r)
    (hw : ∀ t, wtEval b (q t) = wtEval b t)
    (hk : ∀ t, wtEval b t = 1 → q t = t) : ∀ t, q t = t := by
  let Q : SplitPoints r K →* SplitPoints r K := {
    toFun := q
    map_one' := hk 1 (by simp [wtEval])
    map_mul' := fun x y => T.injective (by rw [map_mul,← h,← h,← h,map_mul]; group) }
  let δ := Q / MonoidHom.id _
  have he (t) : δ t = q t / t := rfl
  have hz (t) : δ (δ t) = 1 := by
    rw [he,hk,div_self']
    rw [he,show wtEval b (q t / t) = wtEval b (q t) / wtEval b t by
      simp [wtEval,div_zpow,Finset.prod_div_distrib],hw,div_self']
  intro t
  apply div_eq_one.mp
  exact normalizer_shear (T := T) g δ hz (fun s => by rw [h,he,mul_div_cancel ] ) t

theorem reflection_unique {a b : Weight r} (hc : CorootOf T b a)
    (w : GLPoints m K) (f : SplitPoints r K → SplitPoints r K)
    (h : ∀ t, w * T.t t * w⁻¹ = T.t (f t))
    (hw : ∀ t, wtEval b (f t) = (wtEval b t)⁻¹)
    (hk : ∀ t, wtEval b t = 1 → f t = t) (t : SplitPoints r K) :
    f t = t * coEval a (wtEval b t)⁻¹ := by
  obtain ⟨hp,g,_,hg⟩ := hc
  let s := fun x : SplitPoints r K => x * coEval a (wtEval b x)⁻¹
  have hs (x) : wtEval b (s x) = (wtEval b x)⁻¹ := by
    exact (reflected_weight hp x).trans (by simp [wtEval])
  have eq : ∀ x, f (s x) = x := by
    apply normalizer_unique (T := T) (w*g) (fun x => f (s x)) _ b
    · intro x
      rw [hw,hs,inv_inv]
    · intro x hx
      have e : s x = x := by simp [s,hx]; funext i; simp [coEval]
      rw [e,hk x hx]
    · intro x
      rw [← h,show T.t (s x) = _ from (hg x).symm]
      group
  have inv : s (s t) = t := by
    change s t * coEval a (wtEval b (s t))⁻¹ = t
    rw [hs,inv_inv]
    ext i : 1
    simp [s,coEval,mul_assoc]
  simpa only [inv] using eq (s t)
end
end ResearchSupport.Defs.Ramanujan.C3.WeylLift


namespace ResearchSupport.Defs.Ramanujan.C3
theorem unit_exponent_zero {K : Type} [Field K] [Infinite K] (n : ℤ)
    (h : ∀ z : Kˣ, z ^ n = 1) : n = 0 := by
  by_contra hn
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
  let f : Kˣ → rootsOfUnity n.natAbs K := fun z =>
    ⟨z,(mem_rootsOfUnity _ _).mpr (pow_natAbs_eq_one.mpr (h z))⟩
  have hi : Function.Injective f := fun _ _ e => congrArg Subtype.val e
  have := Finite.of_injective f hi
  have hf := (Set.finite_range (fun z : Kˣ => z.val)).insert 0
  apply Set.infinite_univ (α := K)
  apply hf.subset
  intro x _
  by_cases hx : x = 0
  · exact Or.inl hx
  exact Or.inr ⟨Units.mk0 x hx,rfl⟩

end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {r : ℕ}
def weightCharacter (K : Type) [Field K] (a : Weight r) : SplitPoints r K →* K where
  toFun t := (wtEval a t : K)
  map_one' := by simp [wtEval]
  map_mul' := by intro x y; simp [wtEval,mul_zpow,Finset.prod_mul_distrib]
namespace Reynolds
def lattice (z : ℂˣ) : Multiplicative (Weight r) →* SplitPoints r ℂ where
  toFun s i := z ^ (s.toAdd i)
  map_one' := by ext i; simp
  map_mul' := by intro s t; ext i; simp [zpow_add]
def rotation : ℂˣ := Circle.toUnits (Circle.exp 1)

theorem rotation_injective : Function.Injective (fun n : ℤ => rotation ^ n) := by
  intro a b e
  change Circle.toUnits (Circle.exp 1) ^ a = Circle.toUnits (Circle.exp 1) ^ b at e
  rw [← map_zpow Circle.toUnits,← map_zpow Circle.toUnits,← Circle.exp_intCast_mul,← Circle.exp_intCast_mul,
    mul_one,mul_one] at e
  have h : Circle.exp a = Circle.exp b := Subtype.ext (congrArg Units.val e)
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h
  by_cases hz : m = 0
  · simp [hz] at hm
    exact hm
  exfalso
  apply (irrational_pi.intCast_mul (m := m*2) (by omega)).ne_int (a-b)
  push_cast
  linarith
theorem character_injective : Function.Injective (weightCharacter (r := r) ℂ) := by
  intro a b e
  funext i
  apply rotation_injective
  apply Units.ext
  have he := DFunLike.congr_fun e (lattice rotation (Multiplicative.ofAdd (Pi.single i (1 : ℤ))))
  simpa [weightCharacter,wtEval,lattice,Pi.single_apply,apply_ite] using he
end Reynolds
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

open IntermediateField
variable {K : Type} [Field K] [Algebra F K]

def sepPart (L : IntermediateField F K) : IntermediateField F K :=
  (separableClosure F L).map L.val

theorem sep_fixes (L : IntermediateField F K) [Algebra.IsAlgebraic F L] :
    (sepPart L).fixingSubgroup = L.fixingSubgroup := by
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    have e : σ.toRingEquiv.toRingHom.comp (algebraMap L K) = algebraMap L K := by
      apply IsPurelyInseparable.injective_comp_algebraMap (separableClosure F L) L K
      apply RingHom.ext
      intro x
      exact h x.val.val ⟨x.val,x.property,rfl⟩
    intro x hx
    exact DFunLike.congr_fun e (⟨x,hx⟩ : L)
  · rintro h _ ⟨y,_,rfl⟩
    exact h y.val y.property

theorem sep_finite (L : IntermediateField F K) [FiniteDimensional F L] :
    FiniteDimensional F (sepPart L) ∧ Algebra.IsSeparable F (sepPart L) := by
  let e := IntermediateField.equivMap (separableClosure F L) L.val
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,
    Algebra.IsSeparable.of_algHom _ _ e.symm.toAlgHom⟩
end
end ResearchSupport.Defs.Ramanujan.C3.OrbitField

namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

open IntermediateField
variable {K : Type} [Field K] [Algebra F K] [Normal F K]

theorem realize_open (H : Subgroup (K ≃ₐ[F] K)) (ho : IsOpen (H : Set (K ≃ₐ[F] K))) :
    ∃ L : IntermediateField F K, FiniteDimensional F L ∧ Algebra.IsSeparable F L ∧
      L.fixingSubgroup = H := by
  obtain ⟨M,hM,hN,h⟩ := (krullTopology_mem_nhds_one_iff_of_normal F K _).mp
    (ho.mem_nhds (H.one_mem))
  let f := AlgEquiv.restrictNormalHom (F := F) (K₁ := K) M
  let T := IntermediateField.fixedField (H.map f)
  let L := T.map M.val
  have : FiniteDimensional F L :=
    Module.Finite.of_surjective (T.equivMap M.val).toLinearMap (T.equivMap M.val).surjective
  refine ⟨sepPart L,(sep_finite L).1,(sep_finite L).2,?_⟩
  rw [sep_fixes]
  have he : T.fixingSubgroup = H.map f := IntermediateField.fixingSubgroup_fixedField _
  ext σ
  have eq : σ ∈ L.fixingSubgroup ↔ f σ ∈ T.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff,IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hs x hx
      apply Subtype.ext
      rw [show (f σ x).val = σ x.val from AlgEquiv.restrictNormalHom_apply M σ x]
      exact hs x.val ⟨x,hx,rfl⟩
    · rintro hs _ ⟨x,hx,rfl⟩
      exact (AlgEquiv.restrictNormalHom_apply M σ x).symm.trans (congrArg Subtype.val (hs x hx))
  rw [eq,he]
  refine ⟨?_,fun hs => ⟨σ,hs,rfl⟩⟩
  rintro ⟨τ,hτ,ht⟩
  have hm : τ⁻¹ * σ ∈ M.fixingSubgroup := by
    rw [← M.restrictNormalHom_ker,MonoidHom.mem_ker]
    change f (τ⁻¹ * σ) = 1
    rw [map_mul,map_inv,ht,inv_mul_cancel]
  simpa using H.mul_mem hτ (h hm)
end
end ResearchSupport.Defs.Ramanujan.C3.OrbitField

namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

def stabilizer : Subgroup (absoluteGaloisGroup F) where
  carrier := {σ | P.chars σ b = b}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change P.chars (g*h) b = b
    rw [map_mul,mul_apply_eq_comp,show P.chars h b = b from hh]
    exact hg
  inv_mem' := by
    intro g hg
    change P.chars g⁻¹ b = b
    rw [map_inv]
    exact (P.chars g).symm_apply_eq.mpr (show P.chars g b = b from hg).symm

local instance : Group B.Delta := B.groupDelta

theorem kernel_fixes : B.action.ker ≤ stabilizer P b := by
  intro σ h
  have he : P.lift σ = 1 := (P.factors σ 1 (MonoidHom.mem_ker.mp h |>.trans
    (map_one B.action).symm)).trans (map_one P.lift)
  change P.chars σ b = b
  apply Reynolds.character_injective
  apply MonoidHom.ext
  intro t
  obtain ⟨s,hs,hb⟩ := P.transport σ t
  have eq : t = s := D.target.injective (by simpa [he,dualConj] using hs)
  subst s
  exact congrArg Units.val (hb b)

theorem open_stabilizer : IsOpen (stabilizer P b : Set (absoluteGaloisGroup F)) :=
  Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset
    (B.locallyConstant.mem_nhds B.action.ker.one_mem) (kernel_fixes P b))

theorem exists_field :
    ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧
      Algebra.IsSeparable F L ∧ L.fixingSubgroup = stabilizer P b :=
  realize_open (F := F) (K := AlgebraicClosure F) (stabilizer P b) (open_stabilizer P b)
end
end ResearchSupport.Defs.Ramanujan.C3.OrbitField

namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

variable (L : IntermediateField F (AlgebraicClosure F))


def restrict (σ : absoluteGaloisGroup F) : L →ₐ[F] (AlgebraicClosure F) :=
  σ.toAlgHom.comp L.val

theorem restrict_surj : Function.Surjective (restrict L) := by
  intro i
  let e := i.liftNormal (AlgebraicClosure F)
  refine ⟨AlgEquiv.ofBijective e (AlgHom.normal_bijective F (AlgebraicClosure F) (AlgebraicClosure F) e),?_⟩
  apply AlgHom.ext
  intro x
  exact i.liftNormal_commutes (AlgebraicClosure F) x

theorem same_embedding (h : L.fixingSubgroup = stabilizer P b)
    (σ τ : absoluteGaloisGroup F) :
    restrict L σ = restrict L τ ↔ P.chars σ b = P.chars τ b := by
  have e : restrict L σ = restrict L τ ↔ τ⁻¹ * σ ∈ L.fixingSubgroup := by
    refine Iff.trans ?_ (IntermediateField.mem_fixingSubgroup_iff L (τ⁻¹ * σ)).symm
    constructor
    · intro he x hx
      change τ.symm (σ.toAlgHom x) = x
      exact τ.symm_apply_eq.mpr (DFunLike.congr_fun he (⟨x,hx⟩ : L))
    · intro he
      apply AlgHom.ext
      intro x
      exact τ.symm_apply_eq.mp (he x.val x.property)
  rw [e,h]
  change P.chars (τ⁻¹ * σ) b = b ↔ _
  rw [map_mul,map_inv,mul_apply_eq_comp]
  exact (P.chars τ).symm_apply_eq

def roots := Set.range fun σ : absoluteGaloisGroup F => P.chars σ b

def conjugate (i : L →ₐ[F] (AlgebraicClosure F)) : roots P b :=
  ⟨P.chars ((restrict_surj L i).choose) b,_,rfl⟩

theorem conjugate_eq (h : L.fixingSubgroup = stabilizer P b) (σ : absoluteGaloisGroup F) :
    (conjugate P b L (restrict L σ)).val = P.chars σ b :=
  (same_embedding P b L h _ σ).mp (restrict_surj L _).choose_spec
end
end ResearchSupport.Defs.Ramanujan.C3.OrbitField

namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

variable (L : IntermediateField F (AlgebraicClosure F))


def rootEquiv (h : L.fixingSubgroup = stabilizer P b) :
    (L →ₐ[F] (AlgebraicClosure F)) ≃ roots P b := by
  apply Equiv.ofBijective (conjugate P b L)
  constructor
  · intro i j e
    obtain ⟨σ,rfl⟩ := restrict_surj L i
    obtain ⟨τ,rfl⟩ := restrict_surj L j
    apply (same_embedding P b L h σ τ).mpr
    rw [← conjugate_eq P b L h σ,← conjugate_eq P b L h τ,e]
  · rintro ⟨_,σ,rfl⟩
    exact ⟨restrict L σ,Subtype.ext (conjugate_eq P b L h σ)⟩

theorem root_action (h : L.fixingSubgroup = stabilizer P b)
    (σ : absoluteGaloisGroup F) (i : L →ₐ[F] (AlgebraicClosure F)) :
    (rootEquiv P b L h (σ.toAlgHom.comp i)).val =
      P.chars σ (rootEquiv P b L h i).val := by
  obtain ⟨τ,rfl⟩ := restrict_surj L i
  change (conjugate P b L (restrict L (σ * τ))).val =
    P.chars σ (conjugate P b L (restrict L τ)).val
  rw [conjugate_eq P b L h,conjugate_eq P b L h,map_mul,mul_apply_eq_comp]

theorem root_degree [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (h : L.fixingSubgroup = stabilizer P b) :
    Nat.card (roots P b) = Module.finrank F L := by
  rw [← Nat.card_congr (rootEquiv P b L h),← Field.finSepDegree_eq_finrank_of_isSeparable F L]
  exact (Field.finSepDegree_eq_of_isAlgClosed F L (AlgebraicClosure F)).symm

theorem simple_orbit (hb : SimpleWeight D.target D.borel b) (a : roots P b) :
    SimpleWeight D.target D.borel a.val := by
  obtain ⟨_,σ,rfl⟩ := a
  exact (P.preserve σ b hb).1
end
end ResearchSupport.Defs.Ramanujan.C3.OrbitField

namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

open Matrix
variable {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]

variable {d : ℕ} (u : Module.Basis (Fin d) F L)

include u in
theorem embedding_index : Nonempty (Fin d ≃ (L →ₐ[F] (AlgebraicClosure F))) := by
  classical
  have hc : Nat.card (L →ₐ[F] (AlgebraicClosure F)) = d := by
    rw [← Field.finSepDegree_eq_of_isAlgClosed F L (AlgebraicClosure F),
      Field.finSepDegree_eq_finrank_of_isSeparable F L,Module.finrank_eq_card_basis u,Fintype.card_fin]
  exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hc])⟩

theorem split_matrix (e : Fin d ≃ (L →ₐ[F] (AlgebraicClosure F))) :
    IsUnit (Algebra.embeddingsMatrixReindex F (AlgebraicClosure F) u e).transpose.det := by
  rw [Matrix.det_transpose,isUnit_iff_ne_zero]
  intro h
  have hd := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F (AlgebraicClosure F) u e
  rw [h,zero_pow (by decide : 2 ≠ 0)] at hd
  exact Algebra.discr_not_zero_of_basis F u ((map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mp hd)

theorem split_coordinates :
    ∃ T : (Fin d → (AlgebraicClosure F)) ≃ₗ[(AlgebraicClosure F)] ((L →ₐ[F] (AlgebraicClosure F)) → (AlgebraicClosure F)),
      ∀ x i, T x i = ∑ j, i (u j) * x j := by
  obtain ⟨e⟩ := embedding_index u
  let M := (Algebra.embeddingsMatrixReindex F (AlgebraicClosure F) u e).transpose
  let A := M.toLinearEquiv' (M.invertibleOfIsUnitDet (split_matrix u e))
  refine ⟨A.trans (LinearEquiv.funCongrLeft (AlgebraicClosure F) (AlgebraicClosure F) e.symm),?_⟩
  intro x i
  obtain ⟨l,rfl⟩ := e.surjective i
  change A x (e.symm (e l)) = _
  rw [Equiv.symm_apply_apply]
  change (M *ᵥ x) l = _
  rfl
end
end ResearchSupport.Defs.Ramanujan.C3.OrbitField

namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

variable (L : IntermediateField F (AlgebraicClosure F))


structure OrbitChart (P : PinnedAction D) (b : Weight r)
    (L : IntermediateField F (AlgebraicClosure F)) (d : ℕ) where
  basis : Module.Basis (Fin d) F L
  index : (L →ₐ[F] (AlgebraicClosure F)) ≃ roots P b
  equivariant : ∀ (σ : absoluteGaloisGroup F) (i : L →ₐ[F] (AlgebraicClosure F)),
    (index (σ.toAlgHom.comp i)).val = P.chars σ (index i).val
  split : (Fin d → (AlgebraicClosure F)) ≃ₗ[(AlgebraicClosure F)] (roots P b → (AlgebraicClosure F))
  evaluation : ∀ x i, split x (index i) = ∑ j, i (basis j) * x j

theorem make_chart [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (h : L.fixingSubgroup = stabilizer P b) :
    Nonempty (OrbitChart P b L (Nat.card (roots P b))) := by
  rw [root_degree P b L h]
  let u := Module.finBasis F L
  obtain ⟨T,hT⟩ := split_coordinates u
  let e := rootEquiv P b L h
  refine ⟨⟨u,e,root_action P b L h,T.trans (LinearEquiv.funCongrLeft (AlgebraicClosure F) (AlgebraicClosure F) e.symm),?_⟩⟩
  intro x i
  change T x (e.symm (e i)) = _
  rw [Equiv.symm_apply_apply,hT]

variable {P b L} {d : ℕ} (C : OrbitChart P b L d)

theorem rational_split (x : L) (i : L →ₐ[F] (AlgebraicClosure F)) :
    C.split (fun j => algebraMap F (AlgebraicClosure F) (C.basis.equivFun x j)) (C.index i) = i x := by
  rw [C.evaluation]
  have eq := congrArg i (C.basis.sum_repr x)
  rw [map_sum] at eq
  refine Eq.trans (Finset.sum_congr rfl ?_) eq
  intro j _
  rw [map_smul,Algebra.smul_def,mul_comm]
  rfl

theorem rational_action (σ : absoluteGaloisGroup F) (x : L) (i : L →ₐ[F] (AlgebraicClosure F)) :
    let t := C.split (fun j => algebraMap F (AlgebraicClosure F) (C.basis.equivFun x j))
    t (C.index (σ.toAlgHom.comp i)) = σ.toAlgHom (t (C.index i)) := by
  dsimp only
  rw [rational_split,rational_split]
  rfl
end
end ResearchSupport.Defs.Ramanujan.C3.OrbitField

namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

def field : IntermediateField F (AlgebraicClosure F) := (exists_field P b).choose

instance orbitFinite : FiniteDimensional F (field P b) :=
  (exists_field P b).choose_spec.1

instance orbitSeparable : Algebra.IsSeparable F (field P b) :=
  (exists_field P b).choose_spec.2.1

theorem fixer_eq : (field P b).fixingSubgroup = stabilizer P b :=
  (exists_field P b).choose_spec.2.2

def chart : OrbitChart P b (field P b) (Nat.card (roots P b)) :=
  (make_chart P b _ (fixer_eq P b)).some

variable (k : Type) [Field k] [Algebra (RatFunc k) F] [FunctionField k F]

abbrev ground : Algebra (RatFunc k) (field P b) :=
  ((algebraMap F (field P b)).comp (algebraMap (RatFunc k) F)).toAlgebra

theorem global_field :
    let := ground P b k
    FunctionField k (field P b) := by
  let := ground P b k
  exact @Module.Finite.trans (RatFunc k) F (field P b) _ _ _ _
    (@Algebra.toModule (RatFunc k) (field P b) _ _ (ground P b k)) _
    (IsScalarTower.of_algebraMap_eq (R := RatFunc k) (S := F) (A := (field P b)) fun _ => rfl) ‹FunctionField k F› (orbitFinite P b)
end
end ResearchSupport.Defs.Ramanujan.C3.OrbitField


namespace ResearchSupport.Defs.Ramanujan.C3.RootTransport
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (σ : absoluteGaloisGroup F)
  {a b c : Weight r}

theorem exponent_eq {K : Type} [Field K] [Infinite K] {i j : ℤ}
    (h : ∀ z : Kˣ, ((z ^ (2 : ℤ))⁻¹) ^ i = ((z ^ (2 : ℤ))⁻¹) ^ j) : i = j := by
  have he : 2 * (i-j) = 0 := by
    apply unit_exponent_zero (K := K)
    intro z
    rw [zpow_mul,zpow_sub]
    have e := h z
    rw [inv_zpow,inv_zpow,inv_inj] at e
    rw [e,mul_inv_cancel]
  omega

theorem unique {K : Type} [Field K] [IsAlgClosed K] {J : Subgroup (GLPoints n K)}
    {T : TorusChart r J} (h : CorootOf T b a) (h' : CorootOf T b c) : a = c := by
  have hp := h.1
  obtain ⟨hc,g,_,hg⟩ := h'
  have he (t : SplitPoints r K) : t * coEval c (wtEval b t)⁻¹ = t * coEval a (wtEval b t)⁻¹ := by
    refine WeylLift.reflection_unique h g _ hg ?_ ?_ t
    · intro x
      exact (WeylLift.reflected_weight hc x).trans (by simp [wtEval])
    · intro x hx
      simp [hx]
      funext i
      simp [coEval]
  funext i
  apply exponent_eq (K := K)
  intro z
  have e := mul_left_cancel (he (coEval a z))
  rw [eval_pair,hp] at e
  exact congrFun e.symm i

def toDual (a : {a // SimpleWeight D.source G.borel.geom a}) :
    {b // SimpleWeight D.target D.borel b} :=
  ⟨(D.simple_dual a.val a.property).choose,(D.simple_dual a.val a.property).choose_spec.1⟩

def toSource (b : {b // SimpleWeight D.target D.borel b}) :
    {a // SimpleWeight D.source G.borel.geom a} :=
  ⟨(D.hasDualCoroot b.val b.property).choose,
    ((D.reversed _ _).mpr ⟨b.property,(D.hasDualCoroot b.val b.property).choose_spec⟩).1⟩

def rootsEquiv (D : BasedDual G B r) :
    {a // SimpleWeight D.source G.borel.geom a} ≃
    {b // SimpleWeight D.target D.borel b} where
  toFun := toDual
  invFun := toSource
  left_inv a := Subtype.ext (unique (D.hasDualCoroot _ (toDual a).property).choose_spec
    (D.simple_dual a.val a.property).choose_spec.2)
  right_inv b := Subtype.ext (unique
    ((D.reversed _ _).mpr ⟨(toDual (toSource b)).property,
      (D.simple_dual _ (toSource b).property).choose_spec.2⟩).2
    ((D.reversed _ _).mpr ⟨b.property,(D.hasDualCoroot b.val b.property).choose_spec⟩).2)


end
end ResearchSupport.Defs.Ramanujan.C3.RootTransport

namespace ResearchSupport.Defs.Ramanujan.C3.RootTransport
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (σ : absoluteGaloisGroup F)
  {a b c : Weight r}

def liftGL : GLPoints m ℂ := (asGL m).symm (P.lift σ).val
def move (t : SplitPoints r ℂ) : SplitPoints r ℂ := (P.transport σ t).choose

theorem move_conj (t : SplitPoints r ℂ) :
    D.target.t (move P σ t) = liftGL P σ * D.target.t t * (liftGL P σ)⁻¹ :=
  (P.transport σ t).choose_spec.1.symm

theorem move_eval (a : Weight r) (t : SplitPoints r ℂ) :
    wtEval (P.chars σ a) (move P σ t) = wtEval a t :=
  (P.transport σ t).choose_spec.2 a

theorem lift_inv : liftGL P σ⁻¹ = (liftGL P σ)⁻¹ := by
  simp [liftGL]

theorem move_inv (t : SplitPoints r ℂ) : move P σ⁻¹ (move P σ t) = t := by
  apply D.target.injective
  rw [move_conj,move_conj,lift_inv]
  group

theorem move_cancel (t : SplitPoints r ℂ) : move P σ (move P σ⁻¹ t) = t := by
  simpa using move_inv P σ⁻¹ t

theorem move_reflection {a' : Weight r} (h : CorootOf D.target b a)
    (h' : CorootOf D.target (P.chars σ b) a') (t : SplitPoints r ℂ) :
    move P σ (t * coEval a (wtEval b t)⁻¹) =
    move P σ t * coEval a' (wtEval b t)⁻¹ := by
  obtain ⟨hp,g,_,hg⟩ := h
  let f := fun x => move P σ (move P σ⁻¹ x * coEval a (wtEval b (move P σ⁻¹ x))⁻¹)
  have e (x) : wtEval b (move P σ⁻¹ x) = wtEval (P.chars σ b) x := by
    rw [← move_eval P σ b (move P σ⁻¹ x),move_cancel]
  have eq : f (move P σ t) =
      move P σ t * coEval a' (wtEval (P.chars σ b) (move P σ t))⁻¹ := by
    refine WeylLift.reflection_unique h' (liftGL P σ * g * (liftGL P σ)⁻¹) f ?_ ?_ ?_ _
    · intro x
      unfold f
      rw [move_conj,← hg,move_conj,lift_inv]
      group
    · intro x
      unfold f
      rw [move_eval,WeylLift.reflected_weight hp]
      rw [← e]
      simp [wtEval]
    · intro x hx
      have he : coEval a (wtEval b (move P σ⁻¹ x))⁻¹ = 1 := by
        funext i
        simp [coEval,e,hx]
      unfold f
      rw [he,mul_one,move_cancel]
  unfold f at eq
  rwa [move_inv,move_eval] at eq


end
end ResearchSupport.Defs.Ramanujan.C3.RootTransport

namespace ResearchSupport.Defs.Ramanujan.C3.RootTransport
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (σ : absoluteGaloisGroup F)
  {a b c : Weight r}

theorem eval_mul {K : Type} [Field K] (a : Weight r) (x y : SplitPoints r K) :
    wtEval a (x*y) = wtEval a x * wtEval a y := by
  simp [wtEval,mul_zpow,Finset.prod_mul_distrib]

theorem pairing_transport {a' : Weight r} (h : CorootOf D.target b a)
    (h' : CorootOf D.target (P.chars σ b) a') (c : Weight r) :
    pairing (P.chars σ c) a' = pairing c a := by
  apply exponent_eq (K := ℂ)
  intro z
  have eq := move_eval P σ c (coEval a z * coEval a (wtEval b (coEval a z))⁻¹)
  rw [move_reflection P σ h h',eval_mul,move_eval,eval_mul,eval_pair b a,h.1,
    eval_pair (P.chars σ c) a',eval_pair c a,eval_pair c a] at eq
  exact mul_left_cancel eq

def simpleAction (b : {b // SimpleWeight D.target D.borel b}) :
    {b // SimpleWeight D.target D.borel b} :=
  ⟨P.chars σ b.val,(P.preserve σ _ b.property).1⟩

def sourceAction (a : {a // SimpleWeight D.source G.borel.geom a}) :
    {a // SimpleWeight D.source G.borel.geom a} :=
  (rootsEquiv D).symm (simpleAction P σ (rootsEquiv D a))

theorem source_pair (a : {a // SimpleWeight D.source G.borel.geom a}) (c : Weight r) :
    pairing (sourceAction P σ a).val (P.chars σ c) = pairing a.val c := by
  rw [pairing_comm,pairing_comm a.val]
  exact pairing_transport P σ (D.simple_dual a.val a.property).choose_spec.2
    (D.hasDualCoroot _ (simpleAction P σ (rootsEquiv D a)).property).choose_spec c


end
end ResearchSupport.Defs.Ramanujan.C3.RootTransport

namespace ResearchSupport.Defs.Ramanujan.C3.RootTransport
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (σ : absoluteGaloisGroup F)
  {a b c : Weight r}


abbrev twist (u : (AlgebraicClosure F) → GLPoints n (AlgebraicClosure F)) (x : (AlgebraicClosure F)) :=
  Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom (u (σ.symm x))

theorem twist_ray {a : {a // SimpleWeight D.source G.borel.geom a}} {u : (AlgebraicClosure F) → GLPoints n (AlgebraicClosure F)}
    (hu : RootMap D.source G.borel.geom a.val u) (c : Weight r) (z : (AlgebraicClosure F)ˣ) (x : (AlgebraicClosure F)) :
    let t := coEval c z
    D.source.t t * twist σ u x * (D.source.t t)⁻¹ =
      twist σ u ((wtEval (sourceAction P σ a).val t : (AlgebraicClosure F)) * x) := by
  obtain ⟨d,rfl⟩ := (P.chars σ).surjective c
  let w := Units.map σ.toRingEquiv.symm.toMonoidHom z
  have he : Units.map σ.toRingEquiv.toMonoidHom w = z :=
    Units.ext (σ.toRingEquiv.apply_symm_apply z.val)
  have ht := P.equivariant σ d w
  rw [he] at ht
  dsimp only
  rw [eval_pair,source_pair,← ht]
  unfold twist
  rw [← map_inv,← map_mul,← map_mul,hu.2.2.2.2.2.2,eval_pair,map_mul]
  have hw : σ.symm ((z ^ pairing a.val d : (AlgebraicClosure F)ˣ) : (AlgebraicClosure F)) = ((w ^ pairing a.val d : (AlgebraicClosure F)ˣ) : (AlgebraicClosure F)) := by
    rw [show w = Units.map σ.toRingEquiv.symm.toMonoidHom z from rfl,← map_zpow]
    rfl
  rw [hw]

theorem twist_torus {a : {a // SimpleWeight D.source G.borel.geom a}} {u : (AlgebraicClosure F) → GLPoints n (AlgebraicClosure F)}
    (hu : RootMap D.source G.borel.geom a.val u) (t : SplitPoints r (AlgebraicClosure F)) (x : (AlgebraicClosure F)) :
    D.source.t t * twist σ u x * (D.source.t t)⁻¹ =
      twist σ u ((wtEval (sourceAction P σ a).val t : (AlgebraicClosure F)) * x) := by
  let f (i : Fin r) := coEval (Pi.single i (1 : ℤ)) (t i)
  have ht : t = ∏ i, f i := by
    funext j
    rw [Finset.prod_apply,Finset.prod_eq_single j]
    · simp [f,coEval]
    · intro i _ hij
      simp [f,coEval,Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  rw [ht]
  generalize (Finset.univ : Finset (Fin r)) = s
  induction s using Finset.induction_on generalizing x with
  | empty => simp [wtEval]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,map_mul,mul_inv_rev,eval_mul,Units.val_mul,mul_assoc _ _ x]
    have h := twist_ray P σ hu (Pi.single i 1) (t i)
    rw [← h,← ih]
    group
    rfl


end
end ResearchSupport.Defs.Ramanujan.C3.RootTransport

namespace ResearchSupport.Defs.Ramanujan.C3.RootTransport
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (σ : absoluteGaloisGroup F)
  {a b c : Weight r}



theorem twist_root {a : {a // SimpleWeight D.source G.borel.geom a}} {u : (AlgebraicClosure F) → GLPoints n (AlgebraicClosure F)}
    (hu : RootMap D.source G.borel.geom a.val u) :
    RootMap D.source G.borel.geom (sourceAction P σ a).val (twist σ u) := by
  let f := σ.toRingEquiv.toRingHom
  have eq (x : (AlgebraicClosure F)) : f (σ.symm x) = x := σ.apply_symm_apply x
  refine ⟨(sourceAction P σ a).property.1.choose_spec.1,?_,?_,?_,?_,?_,twist_torus P σ hu⟩
  · unfold twist
    rw [map_zero,hu.2.1,map_one]
  · intro x y
    unfold twist
    rw [map_add,hu.2.2.1,map_mul]
  · intro x
    exact (modelBaseChange G.borel σ.toAlgHom _).mpr (hu.2.2.2.1 (σ.symm x))
  · intro i j
    obtain ⟨p,hp⟩ := hu.2.2.2.2.1 i j
    refine ⟨p.map f,fun x => ?_⟩
    change f ((u (σ.symm x)).val i j) = _
    rw [hp,← Polynomial.eval_map_apply,eq]
  · obtain ⟨p,hp⟩ := hu.2.2.2.2.2.1
    refine ⟨MvPolynomial.map f p,fun x => ?_⟩
    have h := congrArg f (hp (σ.symm x))
    rw [eq] at h
    rw [← MvPolynomial.eval₂_eq_eval_map]
    change f (MvPolynomial.eval₂ (RingHom.id (AlgebraicClosure F)) _ p) = x at h
    rw [MvPolynomial.eval₂_comp_left,RingHom.comp_id] at h
    exact h


end
end ResearchSupport.Defs.Ramanujan.C3.RootTransport

open ResearchSupport.Defs.Ramanujan.C3 ResearchSupport.Defs.Ramanujan.C3.RootTransport
theorem Conjectures.GeneralizedRamanujan.PinnedRootOrbitDescent : (by
  classical
  exact ∀ (F : Type) [Field F] (n m r : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n)
    (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (D : ResearchSupport.Defs.Ramanujan.C3.BasedDual G B r) (P : ResearchSupport.Defs.Ramanujan.C3.PinnedAction D),
    let S := {a // ResearchSupport.Defs.Ramanujan.C3.SimpleWeight D.source G.borel.geom a}
    let T := {b // ResearchSupport.Defs.Ramanujan.C3.SimpleWeight D.target D.borel b}
    ∃ e : S ≃ T, ∀ a : S,
      ResearchSupport.Defs.Ramanujan.C3.CorootOf D.source a.val (e a).val ∧ ResearchSupport.Defs.Ramanujan.C3.CorootOf D.target (e a).val a.val ∧
      (∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧
        Algebra.IsSeparable F L ∧ L.fixingSubgroup.carrier =
          {σ : Field.absoluteGaloisGroup F | P.chars σ (e a).val = (e a).val} ∧
        Module.finrank F L = Nat.card (Set.range fun σ : Field.absoluteGaloisGroup F => P.chars σ (e a).val)) ∧
      ∀ σ : Field.absoluteGaloisGroup F, ∃ a' : S,
        (e a').val = P.chars σ (e a).val ∧
        (∀ c, ResearchSupport.Defs.Ramanujan.C3.pairing a'.val (P.chars σ c) = ResearchSupport.Defs.Ramanujan.C3.pairing a.val c) ∧
        ∀ u, ResearchSupport.Defs.Ramanujan.C3.RootMap D.source G.borel.geom a.val u →
          ResearchSupport.Defs.Ramanujan.C3.RootMap D.source G.borel.geom a'.val (fun x =>
            Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom (u (σ.symm x)))) := by
  intro F _ n m r G B D P S T
  refine ⟨rootsEquiv D,fun a => ?_⟩
  let b := (rootsEquiv D a).val
  have hc : CorootOf D.target b a.val := (D.simple_dual _ a.property).choose_spec.2
  refine ⟨((D.reversed _ _).mpr ⟨(rootsEquiv D a).property,hc⟩).2,hc,?_,?_⟩
  · let L := OrbitField.field P b
    refine ⟨L,OrbitField.orbitFinite P b,OrbitField.orbitSeparable P b,?_,
      (OrbitField.root_degree P b L (OrbitField.fixer_eq P b)).symm⟩
    exact congrArg (fun H : Subgroup (Field.absoluteGaloisGroup F) => H.carrier) (OrbitField.fixer_eq P b)
  · intro σ
    refine ⟨sourceAction P σ a,?_,source_pair P σ a,fun u hu => twist_root P σ hu⟩
    exact congrArg Subtype.val ((rootsEquiv D).apply_symm_apply (simpleAction P σ (rootsEquiv D a)))
