import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup097AdjOrbits

section zPdPolynomialApprox

/-! Approximation by polynomials after strict shrinkage of every radius. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}


lemma unpos (u : L (∅:Finset I)) : pos ∅ (nat u)=u := by
  exact Subtype.ext (funext fun i => Int.toNat_of_nonneg (u.property i (notMem_empty i)))

lemma pos_injective : Function.Injective (pos (∅:Finset I)) := by
  intro u v h
  funext i
  have he := congrArg (fun w : L (∅:Finset I) => w.val i) h
  simpa using he

lemma Thin.relax (H : Thin s r) : Relax r s ∅ := by
  rintro ⟨⟩
  refine ⟨(),fun u => ?_⟩
  rw [←unpos u,weights_pos,weights_pos]
  exact prod_le_prod₀ (fun i _ => (pow_pos (s () i).2 _).le)
    fun i _ => pow_le_pow_left₀ (s () i).2.le (H i).le _

def truncate (x : Space r ∅) (S : Finset (Index I)) : Pol I :=
  ∑ u ∈ S, monomial (Finsupp.equivFunOnFinite.symm u) (x.val (pos ∅ u))

lemma truncated (x : Space r ∅) (S : Finset (Index I)) (v : Index I) :
    (realize r (truncate x S)).val (pos ∅ v) = if v ∈ S then x.val (pos ∅ v) else 0 := by
  rw [truncate,map_sum,Submodule.coe_sum,Finset.sum_apply]
  have h (u : Index I) : ⇑(Finsupp.equivFunOnFinite.symm u) = u :=
    Finsupp.equivFunOnFinite.apply_symm_apply _
  simp only [realize_monomial,h,Submodule.coe_smul_of_tower,Pi.smul_apply,mon_at,
    pos_injective.eq_iff,smul_eq_mul,mul_ite,mul_one,mul_zero,sum_ite_eq']

lemma Thin.approx (H : Thin s r) (x : Space r ∅) {ε : ℝ} (hε : 0<ε) :
    ∃ p : Pol I, size () (H.relax.inc (x-realize r p)) ≤ ε := by
  have he := (H.decays x).eventually (gt_mem_nhds hε)
  let S := {u : Index I | ¬ ‖x.val (pos ∅ u)‖ * (weights s ∅ () (pos ∅ u)).val < ε}
  have hs : S.Finite := he
  refine ⟨truncate x hs.toFinset,size_le hε.le fun u => ?_⟩
  rw [←unpos u,H.relax.app,Submodule.coe_sub,Pi.sub_apply,truncated]
  split_ifs with hm
  · simp [hε.le]
  rw [sub_zero]
  exact (lt_of_not_ge fun h => hm (hs.mem_toFinset.mpr (not_lt.mpr h))).le

end DSWBlock.Phase.Grid

end

end zPdPolynomialApprox

section zPdContinuity

/-! Bounded operators on a smaller disk are uniquely determined on polynomials. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}


def Mild (H : Relax r s ∅) (T : Space r ∅ →ₗ[K] Space t ∅) :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ x, size () (T x) ≤ b * size () (H.inc x)

abbrev Cost (T : Space r ∅ →ₗ[K] Space t ∅) := Mild (Relax.self r ∅) T

lemma inc_self (x : Space r ∅) : (Relax.self r ∅).inc x=x :=
  Subtype.ext (funext fun i => Relax.app _ x i)

lemma cost_iff {T : Space r ∅ →ₗ[K] Space t ∅} :
    Cost T ↔ ∃ b : ℝ, 0 ≤ b ∧ ∀ x, size () (T x) ≤ b * size () x := by
  simp only [Cost,Mild,inc_self]

variable {H : Relax r s ∅} {T U : Space r ∅ →ₗ[K] Space t ∅}

lemma Mild.neg (h : Mild H T) : Mild H (-T) := by
  obtain ⟨b,hb,he⟩ := h
  exact ⟨b,hb,fun x => by rw [LinearMap.neg_apply,size_neg];exact he x⟩

lemma Mild.add (h : Mild H T) (g : Mild H U) : Mild H (T+U) := by
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨c,hc,hf⟩ := g
  refine ⟨max b c,hb.trans (le_max_left ..),fun x => ?_⟩
  rw [LinearMap.add_apply,max_mul_of_nonneg _ _ (size_nonneg ..)]
  exact (size_add ..).trans (max_le_max (he x) (hf x))

lemma Mild.post {F : Space t ∅ →ₗ[K] Space v ∅} (h : Mild H T) (g : Cost F) :
    Mild H (F.comp T) := by
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨c,hc,hf⟩ := cost_iff.mp g
  refine ⟨c*b,mul_nonneg hc hb,fun x => ?_⟩
  rw [mul_assoc]
  exact (hf (T x)).trans (mul_le_mul_of_nonneg_left (he x) hc)

lemma Mild.sum {F : A → Space r ∅ →ₗ[K] Space t ∅} (f : ∀ i, Mild H (F i)) :
    Mild H (∑ i, F i) := by
  suffices ∀ S : Finset A, Mild H (∑ i ∈ S, F i) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact ⟨0,le_rfl,by simp [size_zero]⟩
  | @insert i S hi ih => rw [sum_insert hi];exact (f i).add ih

lemma Mild.ext {h : Thin s r} (g : Mild h.relax T) (f : Mild h.relax U)
    (he : ∀ p, T (realize r p)=U (realize r p)) : T=U := by
  obtain ⟨b,hb,hu⟩ := g.add f.neg
  refine LinearMap.ext fun x => sub_eq_zero.mp (eq_zero (j:=()) ?_)
  by_contra! hp
  obtain ⟨p,hp'⟩ := h.approx x (div_pos hp (show 0<b+1 by positivity))
  have hh := hu (x-realize r p)
  rw [LinearMap.add_apply,LinearMap.neg_apply,map_sub,map_sub,he,←sub_eq_add_neg,
    sub_sub_sub_cancel_right] at hh
  have hn := size_nonneg () (h.relax.inc (x-realize r p))
  have hl := (le_div_iff₀ (show 0<b+1 by positivity)).mp hp'
  have h₀ : 0 < size () (h.relax.inc (x-realize r p)) :=
    pos_of_mul_pos_right (hp.trans_le hh) hb
  nlinarith

end DSWBlock.Phase.Grid

end

end zPdContinuity

section zPdOperCost

/-! Continuity of polynomial multiplication and the differential at every radius. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}


lemma cost_op (p : Pol I) : Cost (op r p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add];exact hp.add hq
  | monomial u c =>
    rw [op_monomial,cost_iff]
    exact ⟨_,mul_nonneg (norm_nonneg _) (weights r ∅ () (pos ∅ u)).2.le,
      fun x => bill _ c () x⟩

lemma cost_drop (m : L (∅:Finset I)) : Cost (dropBy r m) := by
  rw [cost_iff]
  refine ⟨(weights r ∅ () m).val⁻¹,inv_nonneg.mpr (weights r ∅ () m).2.le,fun x => ?_⟩
  rw [←div_eq_inv_mul,le_div_iff₀ (weights r ∅ () m).2,mul_comm]
  exact (move r m).lower_le () x

lemma cost_conn (i : I) : Cost (conn a W r ∅ i) := by
  have hc : Cost (degree r ∅ i) := by
    rw [cost_iff]
    exact ⟨1,zero_le_one,fun x => by rw [one_mul];exact degree_le ..⟩
  have ht : Cost (aug a W r ∅ i) := by
    rw [←aug_mv]
    exact cost_op _
  exact (hc.add ht).post (cost_drop _)

lemma Mild.pre_conn {H : Relax r s ∅} {T : Space r ∅ →ₗ[K] Space t ∅} (h : Mild H T) (i : I) :
    Mild H (T.comp (conn a W r ∅ i)) := by
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨c,hc,hf⟩ := cost_iff.mp (cost_conn (a:=a) (W:=W) (r:=s) i)
  refine ⟨b*c,mul_nonneg hb hc,fun x => ?_⟩
  rw [LinearMap.comp_apply,mul_assoc]
  refine (he _).trans (mul_le_mul_of_nonneg_left ?_ hb)
  rw [Relax.conn_inc]
  exact hf _

end DSWBlock.Phase.Grid

end

end zPdOperCost

section zPdColumnSum

/-! Summing any family of columns dominated by strictly smaller Gauss weights. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}


def Columns (s : Radii Unit I) (C : Index I → Space t ∅) :=
  ∀ u, size () (C u) ≤ (weights s ∅ () (pos ∅ u)).val

variable {C : Index I → Space t ∅}
lemma Columns.bound (h : Columns s C) (x : Space r ∅) (u : Index I) (v : L (∅:Finset I)) :
    ‖x.val (pos ∅ u) * (C u).val v‖ ≤
      ‖x.val (pos ∅ u)‖ * (weights s ∅ () (pos ∅ u)).val / (weights t ∅ () v).val := by
  rw [le_div_iff₀ (weights t ∅ () v).2,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((digit_le () _ v).trans (h u)) (norm_nonneg _)

lemma Columns.summable (h : Columns s C) (H : Thin s r) (x : Space r ∅) (v : L (∅:Finset I)) :
    Summable fun u => x.val (pos ∅ u) * (C u).val v := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hv := (H.decays x).div_const (weights t ∅ () v).val
  rw [zero_div] at hv
  exact squeeze_zero (fun _ => norm_nonneg _) (fun u => h.bound x u v) hv

lemma Columns.total (h : Columns s C) (H : Thin s r) (x : Space r ∅) (v : L (∅:Finset I)) :
    ‖∑' u, x.val (pos ∅ u) * (C u).val v‖ * (weights t ∅ () v).val ≤ size () (H.relax.inc x) := by
  refine (le_div_iff₀ (weights t ∅ () v).2).mp ?_
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (div_nonneg (size_nonneg ..) (weights t ∅ () v).2.le) fun u => ?_
  refine (h.bound x u v).trans (div_le_div_of_nonneg_right ?_ (weights t ∅ () v).2.le)
  rw [←H.relax.app x (pos ∅ u)]
  exact digit_le ..

def Columns.transfer (h : Columns s C) (H : Thin s r) : Space r ∅ →ₗ[K] Space t ∅ where
  toFun x := ⟨fun v => ∑' u, x.val (pos ∅ u) * (C u).val v,by
    exact ⟨by simp,fun _ => ⟨_,size_nonneg ..,h.total H x⟩⟩⟩
  map_add' x y := by
    refine Subtype.ext (funext fun v => ?_)
    simp only [Submodule.coe_add,Pi.add_apply,add_mul]
    exact (h.summable H x v).tsum_add (h.summable H y v)
  map_smul' c x := by
    refine Subtype.ext (funext fun v => ?_)
    simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_assoc,
      tsum_mul_left]

end DSWBlock.Phase.Grid

end

end zPdColumnSum

section zPdMonomialPull

/-! The linear extension by summing columns takes each monomial to its prescribed image. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}


variable {C₀ : Index I → Space t ∅}

lemma Columns.mild (h : Columns s C₀) (H : Thin s r) : Mild H.relax (h.transfer H) :=
  ⟨1,zero_le_one,fun x => by
    rw [one_mul]
    exact size_le (size_nonneg ..) (h.total H x)⟩

lemma Columns.hit (h : Columns s C₀) (H : Thin s r) (u : Index I) :
    h.transfer H (mon r (pos ∅ u)) = C₀ u := by
  refine Subtype.ext (funext fun v => ?_)
  change (∑' k, (mon r (pos ∅ u)).val (pos ∅ k) * (C₀ k).val v) = _
  rw [tsum_eq_single u (fun k hk => by simp [mon_at,pos_injective.eq_iff,Ne.symm hk])]
  simp [mon_at]

lemma unitWeight (r : Radii Unit I) (i : I) :
    (weights r ∅ () (eps ∅ i)).val = (r () i).val := by
  simp [eps,weights_pos,coord]

lemma fsWeight (r : Radii Unit I) (u v : I →₀ ℕ) :
    (weights r ∅ () (pos ∅ ⇑(u+v))).val = (weights r ∅ () (pos ∅ u)).val *
      (weights r ∅ () (pos ∅ v)).val := by
  rw [Finsupp.coe_add,pos_add,weights_add]

lemma singleWeight (r : Radii Unit I) (i : I) :
    (weights r ∅ () (pos ∅ (Finsupp.single i 1))).val = (r () i).val := by
  rw [←unitWeight r i]
  have he : pos (∅:Finset I) (Finsupp.single i 1) = eps ∅ i := by
    refine Subtype.ext (funext fun k => ?_)
    by_cases h : k=i <;>simp [eps_at,h]
  rw [he]

end DSWBlock.Phase.Grid

end

end zPdMonomialPull

section zPdColumnRule

/-! A bound on each substituted variable controls arbitrary monomials. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}


def Within (s t : Radii Unit I) (σ : I → Pol I) :=
  ∀ i (x : Space t ∅), size () (op t (σ i) x) ≤ (s () i).val * size () x

variable {σ : I → Pol I}
lemma Within.monomial (h : Within s t σ) (u : I →₀ ℕ) :
    size () (realize t (aeval σ (MvPolynomial.monomial u (1:K)))) ≤
      (weights s ∅ () (pos ∅ u)).val := by
  induction u using Finsupp.induction₂ with
  | zero =>
    rw [← C_apply,C_1,map_one]
    have hh : realize t 1=mon t 0 := by
      change op t 1 (oneRow t)=Mult t 0 (oneRow t)
      rw [map_one,mult_zero];rfl
    rw [hh]
    simpa [weights] using mon_size t () 0
  | add_single i n u _ h₀ ih =>
    clear h₀
    induction n with
    | zero => simpa using ih
    | succ n hn =>
      rw [Finsupp.single_add,←add_assoc,fsWeight,singleWeight,monomial_add_single,pow_one,
        map_mul,aeval_X,mul_comm,realize_mul,mul_comm _ (s () i).val]
      exact (h i _).trans (mul_le_mul_of_nonneg_left hn (s () i).2.le)

def images (t : Radii Unit I) (σ : I → Pol I) (u : Index I) :=
  realize t (aeval σ (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u) (1:K)))

lemma Within.cols (h : Within s t σ) : Columns s (images t σ) := by
  intro u
  have he : ⇑(Finsupp.equivFunOnFinite.symm u)=u :=
    Finsupp.equivFunOnFinite.apply_symm_apply _
  exact (h.monomial _).trans (by rw [he])

end DSWBlock.Phase.Grid

end

end zPdColumnRule

section zPdAnalyticPull

/-! Overconvergent substitutions constructed by summing the polynomial columns. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}


variable {σ : I → Pol I}
def transform (h : Within s t σ) (H : Thin s r) := h.cols.transfer H

lemma transform_poly (h : Within s t σ) (H : Thin s r) (p : Pol I) :
    transform h H (realize r p)=realize t (aeval σ p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | monomial u c =>
    have he : MvPolynomial.monomial u c=c • MvPolynomial.monomial u (1:K) := by
      rw [←map_smul,smul_eq_mul,mul_one]
    conv => rhs; rw [he,map_smul,map_smul]
    rw [realize_monomial,map_smul,transform,h.cols.hit H]
    have hf : Finsupp.equivFunOnFinite.symm ⇑u = u :=
      Finsupp.equivFunOnFinite.symm_apply_apply _
    rw [images,hf]

lemma transform_conn {A' : Type} [Fintype A'] {a' : A' → K} {W' : A' → Index I}
    (h : Within s t σ) (H : Thin s r) (he : mvPhase a' W'=aeval σ (mvPhase a W))
    (i : I) (x : Space r ∅) :
    conn a' W' t ∅ i (transform h H x) =
      ∑ k, op t (pderiv i (σ k)) (transform h H (conn a W r ∅ k x)) := by
  let T := transform h H
  have hc : Mild H.relax T := h.cols.mild H
  let F (k : I) := (op t (pderiv i (σ k))).comp (T.comp (conn a W r ∅ k))
  have heq : (conn a' W' t ∅ i).comp T=∑ k, F k := by
    apply Mild.ext (h:=H) (hc.post (cost_conn _)) (Mild.sum fun k => (hc.pre_conn k).post (cost_op _))
    intro p
    simp only [LinearMap.comp_apply,T,transform_poly,conn_mv,he,twist_pull,map_sum,
      LinearMap.sum_apply,F,realize_mul]
  exact (LinearMap.congr_fun heq x).trans (LinearMap.sum_apply ..)

end DSWBlock.Phase.Grid

end

end zPdAnalyticPull

section zPdOpDiff

/-! The exact commutator of a twisted derivative with a polynomial multiplier. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}


lemma degree_op (i : I) (p : Pol I) (x : Space r ∅) :
    degree r ∅ i (op r p x) = op r p (degree r ∅ i x) + op r (X i * pderiv i p) x := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,LinearMap.add_apply,mul_add,hp,hq]
    abel
  | monomial u c =>
    rw [op_log,op_monomial,LinearMap.smul_apply,map_smul,degree_mult,smul_add,pos_at,
      Int.cast_natCast,LinearMap.smul_apply,LinearMap.smul_apply,smul_smul,mul_comm c]

lemma conn_op (i : I) (p : Pol I) (x : Space r ∅) :
    conn a W r ∅ i (op r p x) = op r p (conn a W r ∅ i x) + op r (pderiv i p) x := by
  apply mult_inj r (eps ∅ i)
  rw [restore,euler_apply,degree_op,←aug_mv,op_comm r _ p,←op_X,map_add,op_comm r (X i) p,
    realize_mul_dummy r (X i) (pderiv i p),op_X,restore,euler_apply,←aug_mv,map_add,add_right_comm]
  where realize_mul_dummy (r : Radii Unit I) (p q : Pol I) (x : Space r ∅) :
      op r p (op r q x) = op r (p*q) x := by rw [map_mul];rfl

def Translation (B : Finset I) (σ : I → Pol I) :=
  ∀ i ∉ B, ∀ j, pderiv i (σ j)=if i=j then 1 else 0

lemma Translation.hess {σ : I → Pol I} (h : Translation B σ) (hi : i ∉ B) (j k : I) :
    pderiv i (pderiv j (σ k))=0 := by
  rw [pderiv_comm,h i hi]
  split <;>simp

end DSWBlock.Phase.Grid

end

end zPdOpDiff

section zPdRelativePull

/-! Translations annihilate vertical derivatives after relative projection. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {A' : Type} [Fintype A'] {a' : A' → K} {W' : A' → Index I}
    {σ : I → Pol I} {m' : I → L (∅:Finset I)}
    (P : Stage (conn a W r ∅) e B (region (mask m) B))
    (Q : Stage (conn a' W' t ∅) e B (region (mask m') B))

structure Draw (r t : Radii Unit I) (σ : I → Pol I) where
  mid : Radii Unit I
  inside : Thin mid r
  good : Within mid t σ

def Draw.T (C : Draw r t σ) := transform C.good C.inside

lemma Draw.poly (C : Draw r t σ) (p : Pol I) :
    C.T (realize r p)=realize t (aeval σ p) := transform_poly .. 

lemma Draw.vert (C : Draw r t σ) (ht : Translation B σ)
    (he : mvPhase a' W'=aeval σ (mvPhase a W))
    (hi : i ∉ B) (x : Space r ∅) :
    C.T (conn a W r ∅ i x)=conn a' W' t ∅ i (C.T x) := by
  rw [T,transform_conn C.good C.inside he,sum_eq_single i]
  · rw [ht i hi,ite_eq_left rfl,map_one];rfl
  · intro j _ hj
    rw [ht i hi,ite_eq_right (Ne.symm hj),map_zero,LinearMap.zero_apply]
  exact fun h => (h (mem_univ _)).elim

lemma Draw.vanish (C : Draw r t σ) (ht : Translation B σ)
    (he : mvPhase a' W'=aeval σ (mvPhase a W))
    (hi : i ∉ B) (x : Space r ∅) :
    Q.proj (C.T (conn a W r ∅ i x))=0 := by
  rw [C.vert ht he hi,Q.vanish _ hi]

lemma Draw.term (C : Draw r t σ) (ht : Translation B σ)
    (he : mvPhase a' W'=aeval σ (mvPhase a W))
    (j k : I) (hi : i ∉ B) (x : Space r ∅) :
    Q.proj (op t (pderiv j (σ k)) (C.T (conn a W r ∅ i x)))=0 := by
  have h := conn_op (a:=a') (W:=W') i (pderiv j (σ k)) (C.T x)
  rw [ht.hess hi,map_zero,LinearMap.zero_apply,add_zero] at h
  rw [C.vert ht he hi,←h,Q.vanish _ hi]

end DSWBlock.Phase.Grid

end

end zPdRelativePull

section zPdHorizontalPull

/-! Relative pullback transports horizontal sections along translated families. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {A' : Type} [Fintype A'] {a' : A' → K} {W' : A' → Index I}
    {σ : I → Pol I} {m' : I → L (∅:Finset I)}
    (P : Stage (conn a W r ∅) e B (region (mask m) B))
    (Q : Stage (conn a' W' t ∅) e B (region (mask m') B))

lemma project_deriv (x : ZeroSpace P.op B) (i : I) :
    P.proj (conn a W r ∅ i (enter _ _ x.val))=0 := by
  by_cases hi : i∈B
  · rw [P.compression hi,x.property i hi]
  exact P.vanish _ hi _

lemma Draw.horizontal (C : Draw r t σ) (ht : Translation B σ)
    (he : mvPhase a' W'=aeval σ (mvPhase a W)) (g : Separated a W r B m)
    (x : ZeroSpace P.op B) :
    Q.proj (C.T (enter _ _ x.val)) ∈ ZeroSpace Q.op B := by
  intro i hi
  rw [←Q.move i hi,T,transform_conn C.good C.inside he,map_sum]
  refine sum_eq_zero fun k _ => ?_
  let T₀ := Q.proj.comp ((op t (pderiv i (σ k))).comp C.T)
  have hf := (g.available e).factors (flat a W r ∅ e) P T₀ (fun _ hi => C.term Q ht he i k hi)
  change T₀ (conn a W r ∅ k (enter _ _ x.val))=0
  rw [hf,project_deriv P x k,map_zero,map_zero]

lemma Draw.factors (C : Draw r t σ) (ht : Translation B σ)
    (he : mvPhase a' W'=aeval σ (mvPhase a W)) (g : Separated a W r B m)
    (x : Space r ∅) :
    Q.proj (C.T x)=Q.proj (C.T (red P x)) :=
  (g.available e).factors (flat a W r ∅ e) P (Q.proj.comp C.T) (fun _ hi => C.vanish Q ht he hi) x

end DSWBlock.Phase.Grid

end

end zPdHorizontalPull

section zPdNested

/-! A common intermediate radius for comparing evaluations. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {A' : Type} [Fintype A'] {a' : A' → K} {W' : A' → Index I}
    {σ : I → Pol I} {m' : I → L (∅:Finset I)}
    (P : Stage (conn a W r ∅) e B (region (mask m) B))
    (Q : Stage (conn a' W' t ∅) e B (region (mask m') B))

lemma shrink_to {u : Radii Unit I} (h : ∀ i, (s () i).val ≤ (u () i).val) :
    Relax u s ∅ := by
  rintro ⟨⟩
  refine ⟨(),fun v => ?_⟩
  rw [←unpos v,weights_pos,weights_pos]
  exact prod_le_prod₀ (fun i _ => (pow_pos (s () i).2 _).le)
    fun i _ => pow_le_pow_left₀ (s () i).2.le (h i) _

lemma contract_inc (h : Relax r s ∅) (x : Space r ∅) :
    size () (h.inc x) ≤ size () x := by
  obtain ⟨⟨⟩,he⟩ := h ()
  refine size_le (size_nonneg ..) fun u => ?_
  rw [h.app]
  exact (mul_le_mul_of_nonneg_left (he u) (norm_nonneg _)).trans (digit_le ..)

lemma Mild.raise {u : Radii Unit I} {H : Relax r s ∅} {G : Relax r u ∅}
    {T : Space r ∅ →ₗ[K] Space t ∅} (h : Mild H T) (hu : Relax u s ∅) : Mild G T := by
  obtain ⟨b,hb,he⟩ := h
  refine ⟨b,hb,fun x => (he x).trans (mul_le_mul_of_nonneg_left ?_ hb)⟩
  have hh : H.inc x = hu.inc (G.inc x) := by
    refine Subtype.ext (funext fun i => ?_)
    rw [H.app,hu.app,G.app]
  rw [hh]
  exact contract_inc hu _

lemma Thin.join {u : Radii Unit I} (h : Thin s r) (g : Thin u r) :
    ∃ v, Thin v r ∧ Relax v s ∅ ∧ Relax v u ∅ := by
  let v : Radii Unit I := fun _ i => ⟨max (s () i).val (u () i).val,
    (s () i).2.trans_le (le_max_left ..)⟩
  exact ⟨v,fun i => max_lt (h i) (g i),shrink_to fun _ => le_max_left ..,
    shrink_to fun _ => le_max_right ..⟩

lemma Draw.mild (C : Draw r t σ) : Mild C.inside.relax C.T := C.good.cols.mild C.inside

lemma Draw.cost (C : Draw r t σ) : Cost C.T := C.mild.raise C.inside.relax

end DSWBlock.Phase.Grid

end

end zPdNested

section zPdCompose

/-! Composition of strictly convergent polynomial changes of variables. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {A' : Type} [Fintype A'] {a' : A' → K} {W' : A' → Index I}
    {σ : I → Pol I} {m' : I → L (∅:Finset I)}
    (P : Stage (conn a W r ∅) e B (region (mask m) B))
    (Q : Stage (conn a' W' t ∅) e B (region (mask m') B))

variable {τ ξ : I → Pol I}

lemma sub_relation (h : ∀ i, aeval τ (σ i)=ξ i) (p : Pol I) :
    aeval τ (aeval σ p)=aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,aeval_X,h]

lemma Draw.comp (C : Draw r t σ) (D : Draw t v τ) (E : Draw r v ξ)
    (h : ∀ i, aeval τ (σ i)=ξ i) (x : Space r ∅) :
    D.T (C.T x)=E.T x := by
  obtain ⟨w,hw,hC,hE⟩ := C.inside.join E.inside
  have ht : D.T.comp C.T=E.T := by
    refine Mild.ext (h:=hw) ((C.mild.post D.cost).raise hC) (E.mild.raise hE) fun p => ?_
    rw [LinearMap.comp_apply,C.poly,D.poly,E.poly,sub_relation h]
  exact LinearMap.congr_fun ht x

lemma Draw.column (C : Draw r t σ) (u : Index I) :
    C.T (mon r (pos ∅ u))=images t σ u := C.good.cols.hit C.inside _

lemma one_realize (r : Radii Unit I) : realize r 1=oneRow r := by
  change op r 1 (oneRow r)=_
  rw [map_one];rfl

lemma Draw.one (C : Draw r t σ) : C.T (oneRow r)=oneRow t := by
  rw [←one_realize,C.poly,map_one,one_realize]

end DSWBlock.Phase.Grid

end

end zPdCompose

section zPdPoint

/-! Evaluation at the zero base point on rows supported only in base variables. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {A' : Type} [Fintype A'] {a' : A' → K} {W' : A' → Index I}
    {σ : I → Pol I} {m' : I → L (∅:Finset I)}
    (P : Stage (conn a W r ∅) e B (region (mask m) B))
    (Q : Stage (conn a' W' t ∅) e B (region (mask m') B))

def LineCut (B : Finset I) (m : I → L (∅:Finset I)) :=
  ∀ u, u ∈ region (mask m) B ↔ Along B u

lemma image_zero {u : Index I} (hu : u i ≠ 0) (hi : σ i=0) :
    images t σ u=0 := by
  let w := Finsupp.equivFunOnFinite.symm u
  have hw : ⇑w=u := Finsupp.equivFunOnFinite.apply_symm_apply _
  have hl : Finsupp.single i 1 ≤ w := by
    intro j
    rw [hw]
    by_cases h : j=i
    · simpa [h] using Nat.one_le_iff_ne_zero.mpr hu
    simp [h]
  have hd : monomial w (1:K)=monomial (w-Finsupp.single i 1) (1:K)*X i := by
    rw [←pow_one (X i : Pol I),←monomial_add_single,tsub_add_cancel_of_le hl]
  rw [images,hd,map_mul,aeval_X,hi,mul_zero,map_zero]

lemma Draw.evaluate (C : Draw r t σ) (hσ : ∀ i ∈ B, σ i=0)
    (x : Space r ∅) (hx : ∀ u, x.val u≠0 → Along B u) :
    C.T x = x.val 0 • oneRow t := by
  refine Subtype.ext (funext fun v => ?_)
  change (∑' u, x.val (pos ∅ u) * (images t σ u).val v)=_
  rw [tsum_eq_single 0]
  · have hz : images t σ 0=oneRow t := by
      rw [← C.column]
      change C.T (Mult r 0 (oneRow r))=_
      rw [mult_zero,C.one]
    rw [hz];rfl
  intro u hu
  by_cases hm : x.val (pos ∅ u)=0
  · rw [hm,zero_mul]
  have he : ∃ i ∈ B, u i ≠ 0 := by
    by_contra! hn
    apply hu
    funext i
    by_cases hb : i ∈ B
    · exact hn i hb
    simpa using hx _ hm i hb
  obtain ⟨i,hi,h⟩ := he
  rw [image_zero h (hσ i hi),Submodule.coe_zero,Pi.zero_apply,mul_zero]

end DSWBlock.Phase.Grid

end

end zPdPoint
