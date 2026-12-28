import Conjectures.Goldbach.Bsd386Dispersion.Volume042
import Conjectures.Goldbach.Bsd386Dispersion.Volume047
import Mathlib.Analysis.Convex.Deriv
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorLayout
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.ArithPlace
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B09
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B10
import Conjectures.Bsd.ShaAvP443FlatsIndstepV1
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
section
noncomputable section
open CurveBSD.BSD
open CurveBSD.BSD.H
open CurveBSD.BSD.Flat
open ErhDzBsd.NumberTheory.Transcendence.Tensor
open scoped Classical

namespace BX.Transport

variable {P I J K : Type} [Finite I] [Finite J]

omit [Finite I] in
private theorem glue_fixed (F : Format P I) (i : I) (f : P → I) (s : Finset P) :
    ∃ z, ∀ p ∈ s, F.agrees p z (f p) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨i, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨F.mix {p} (f p) x, fun q hq => ?_⟩
    by_cases h : q = p
    · subst q
      exact F.mix_in (Set.mem_singleton p)
    · exact F.trans (F.mix_out (mt Set.mem_singleton_iff.mp h))
        (hx _ ((Finset.mem_insert.mp hq).resolve_left h))

def lay (F : Format P I) : ErhDzBsd.NumberTheory.Transcendence.Tensor.Layout P I where
  rel := F.agrees
  equivalence := F.equivalence
  separate h := F.sep h
  glue i f := by
    obtain ⟨z,hz⟩ := glue_fixed F i f F.finite_support.toFinset
    refine ⟨z, fun p => ?_⟩
    by_cases hp : p ∈ F.support
    · exact hz p (F.finite_support.mem_toFinset.mpr hp)
    · exact F.on_support p hp _ _

theorem on_lay {F : Format P I} {s : Set P} (h : F.On s) :
    (lay F).supp ⊆ s := by
  rintro p ⟨x,y,hxy⟩
  by_contra hp
  exact hxy (h p hp x y)

theorem lay_prod (F : Format P I) (G : Format P J) :
    lay (F.prod G) = (lay F).prod (lay G) := by
  exact Layout.ext fun _ _ _ => Iff.rfl

theorem lay_pow (F : Format P I) (n : ℕ) :
    lay (Format.pi (ι := fun _ : Fin n => I) fun _ => F) = (lay F).pow n := by
  exact Layout.ext fun _ _ _ => Iff.rfl

theorem lay_wire (p q : P) :
    lay ((Format.leg p I).prod (Format.leg q I)) = Layout.wire p q I := by
  refine Layout.ext fun r x y => ?_
  change ((p = r → x.1 = y.1) ∧ (q = r → x.2 = y.2)) ↔
    ((r = p → x.1 = y.1) ∧ (r = q → x.2 = y.2))
  rw [eq_comm (a := p) (b := r), eq_comm (a := q) (b := r)]

variable [Field K]

theorem sep_pure {F : Format P I} {u : I → K} (h : F.Sep u) :
    (lay F).Pure u := by
  by_cases hz : u = 0
  · subst u
    exact Layout.pure_const _ 0
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hz
  change u x ≠ 0 at hx
  let s := F.finite_support.toFinset
  refine ⟨s, u x, fun p i => (u x)⁻¹ * u (F.mix {p} i x), ?_, ?_⟩
  · intro p i j hij
    change F.agrees p i j at hij
    have heq : F.mix {p} i x = F.mix {p} j x := by
      refine F.sep fun q => ?_
      by_cases hq : q ∈ ({p} : Set P)
      · have e := Set.mem_singleton_iff.mp hq
        rw [e]
        exact F.trans (F.trans (F.mix_in (Set.mem_singleton p)) hij)
          (F.symm (F.mix_in (Set.mem_singleton p)))
      · exact F.trans (F.mix_out hq) (F.symm (F.mix_out hq))
    exact congrArg (fun z => (u x)⁻¹ * u z) heq
  · intro i
    apply h.factor x hx s i
    exact fun p hp => F.on_support p (mt F.finite_support.mem_toFinset.mpr hp) i x

theorem lay_action {b c : Box P} (k : Ker b c K) (u : b.I → K) :
    (lay b.fmt).Res u (lay c.fmt) (k.act u) := by
  refine ⟨fun i => k.val i.1 i.2, ?_, fun _ => rfl⟩
  rw [← lay_prod]
  exact sep_pure k.sep

theorem lay_power_val (t : Ten P K) (n : ℕ) :
    (t ^ n).val = tpow t.val n := by
  funext i
  exact (Ten.pow_val t n i).trans (tpow_apply t.val n i).symm

end BX.Transport
end
end
section
noncomputable section
open CurveBSD.BSD
open CurveBSD.BSD.H
open CurveBSD.BSD.Flat
open ErhDzBsd.NumberTheory.Transcendence.Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

namespace BX.Transport

variable {K P : Type} [Field K]

theorem shift_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

def cell (t : Ten P K) : Obj K P := (Raw.of (lay t.fmt) t.val).obj

theorem cell_nonzero (t : Ten P K) : cell t ≠ 0 ↔ t.NZ := Raw.obj_ne

theorem cell_product (t u : Ten P K) : cell (t * u) = cell t * cell u := rfl

def pay (p : Price K P) (t : Ten P K) : WithBot ℝ :=
  if t.NZ then ↑(p (cell t) * Real.log 2) else ⊥

variable (p : Price K P)

theorem pay_out {t : Ten P K} (h : t.NZ) :
    pay p t = ↑(p (cell t) * Real.log 2) := by simp [pay, h]

theorem pay_bot {t : Ten P K} (h : ¬t.NZ) : pay p t = ⊥ := by simp [pay, h]

theorem pay_upper (t : Ten P K) : pay p t ≤ ↑(p (cell t) * Real.log 2) := by
  unfold pay
  split <;> simp

theorem pay_scalar (x : K) : pay p (Ten.scalar x) = LogVal.trivial K x := by
  by_cases hx : x = 0
  · subst x
    rw [pay_bot p ((Ten.scalar_nz 0).not.mpr (not_not.mpr rfl)),LogVal.map_zero]
  have h : (1 : Obj K P).Res (cell (Ten.scalar x)) :=
    Obj.Res.pure (r := Raw.of (lay (Format.tiny P Unit)) (fun _ => x))
      one_ne_zero (Layout.pure_const _ x)
  have hp := p.res h
  rw [p.one] at hp
  rw [pay_out p ((Ten.scalar_nz _).mpr hx), LogVal.trivial_of_ne hx,
      le_antisymm hp (p.nonneg _),zero_mul,WithBot.coe_zero]

theorem pay_mul (t u : Ten P K) : pay p (t * u) = pay p t + pay p u := by
  by_cases ht : t.NZ
  · by_cases hu : u.NZ
    · rw [pay_out p (ht.mul hu),pay_out p ht,pay_out p hu,cell_product,
          p.mul ((cell_nonzero _).mpr ht) ((cell_nonzero _).mpr hu), add_mul,WithBot.coe_add]

    · rw [pay_bot p (fun h => hu ((Ten.mul_nz t u).mp h).2),pay_bot p hu]
      simp
  · rw [pay_bot p (fun h => ht ((Ten.mul_nz t u).mp h).1),pay_bot p ht]
    simp

theorem pay_act {b c : Box P} (k : Ker b c K) (u : b.I → K) :
    pay p (c.tensor (k.act u)) ≤ pay p (b.tensor u) := by
  have h : (cell (b.tensor u)).Res (cell (c.tensor (k.act u))) := lay_action k u
  by_cases ht : (c.tensor (k.act u)).NZ
  · rw [pay_out p ht,pay_out p ((cell_nonzero _).mp (h.ne ((cell_nonzero _).mpr ht))),
        WithBot.coe_le_coe]
    exact mul_le_mul_of_nonneg_right (p.res h) shift_pos.le
  · rw [pay_bot p ht]
    exact bot_le

variable [Laws]

theorem pay_add (s : Finset P) (b : Box P) (hb : b.On s) (u v : b.I → K) :
    pay p (b.tensor (u + v)) ≤ max (pay p (b.tensor u)) (pay p (b.tensor v)) +
      ↑(p.width (Subtype.val : s → P) * Real.log 2) := by
  let g : s → P := Subtype.val
  have hc : (0 : WithBot ℝ) ≤ ↑(p.width g * Real.log 2) := by
    rw [← WithBot.coe_zero,WithBot.coe_le_coe]
    exact mul_nonneg (p.width_nonneg g) shift_pos.le
  by_cases hu : u = 0
  · rw [hu,zero_add]
    exact le_trans (le_max_right _ _) (le_add_of_nonneg_right hc)
  by_cases hv : v = 0
  · rw [hv,add_zero]
    exact le_trans (le_max_left _ _) (le_add_of_nonneg_right hc)
  have hs : (lay b.fmt).supp ⊆ Set.range g := fun a ha => ⟨⟨a,on_lay hb ha⟩,rfl⟩
  have hz : p (cell (b.tensor (u + v))) ≤
      max (p (cell (b.tensor u))) (p (cell (b.tensor v))) + p.width g :=
    p.add_le (lay b.fmt) u v g hs
  apply le_trans (pay_upper p _)
  rw [pay_out p (show (b.tensor u).NZ from hu),pay_out p (show (b.tensor v).NZ from hv)]
  have hc' := mul_le_mul_of_nonneg_right hz shift_pos.le
  rw [add_mul] at hc'
  rcases max_choice (p (cell (b.tensor u))) (p (cell (b.tensor v))) with h | h
  · rw [h] at hc'
    refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
    rw [← WithBot.coe_add,WithBot.coe_le_coe]
    exact hc'
  · rw [h] at hc'
    refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
    rw [← WithBot.coe_add,WithBot.coe_le_coe]
    exact hc'

def asTF : TF P K where
  toFun := pay p
  logVal := LogVal.trivial K
  ne_bot_iff t := by
    by_cases h : t.NZ
    · rw [pay_out p h]
      exact iff_of_true WithBot.coe_ne_bot h
    · rw [pay_bot p h]
      simp [h]
  scalar := pay_scalar p
  mul := pay_mul p
  act_le k _ u := pay_act p k u
  sumControl s := ⟨p.width (Subtype.val : s → P) * Real.log 2,pay_add p s⟩

theorem asTF_real (t : Ten P K) : (asTF p).real t = p (cell t) * Real.log 2 := by
  by_cases h : t.NZ
  · exact WithBot.coe_inj.mp (((asTF p).coe_real h).trans (pay_out p h))
  · have he : cell t = 0 := not_not.mp (mt (cell_nonzero _).mp h)
    rw [(asTF p).real_eq_zero h,he,p.zero,zero_mul]

theorem asTF_realizes [Dist P] (h : p.d = Dist.dist) : (asTF p).Realizes := by
  intro x y
  have he : cell (Ten.wire K x y Bool) = (Raw.edge K x y Bool).obj := by
    change (Raw.of (lay ((Format.leg x Bool).prod (Format.leg y Bool)))
      (wire Bool K)).obj = _
    rw [lay_wire]
  have he' : (Raw.edge K x y Bool).obj = (Raw.edge K x y (Fin 2)).obj :=
    Raw.edge_equiv K x y (Fintype.equivOfCardEq (by decide))
  rw [TF.dist,asTF_real,he,he',mul_div_cancel_right₀ _ shift_pos.ne']
  exact congrFun (congrFun h x) y

end BX.Transport
end
end
section
noncomputable section
open CurveBSD.BSD
open CurveBSD.BSD.H
open ErhDzBsd.NumberTheory.Transcendence
open NumberField

namespace BX.Transport
variable {K : Type} [Field K] [NumberField K] [Places K]

abbrev placeOf (v : FPlace K) : Arith.FinPlace K := v.toPrime

theorem norm_match (v : FPlace K) (x : K) :
    (placeOf v).abv x ^ (placeOf v).deg = v.abs x ^ v.localDegree := by
  rw [Arith.FinPlace.abv_pow_deg,v.abs_apply]
  exact (v.norm_pow_localDegree' x).symm

theorem integral_entry {x : K} (hx : ∀ v : FPlace K, v.abs x ≤ 1) : IsIntegral ℤ x := by
  refine (Arith.FinPlace.isIntegral_iff x).mpr ?_
  intro w
  obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective w
  change (placeOf v).abv x ≤ 1
  apply le_of_pow_le_pow_left₀ (placeOf v).deg_pos.ne' (by norm_num : (0:ℝ) ≤ 1)
  rw [norm_match,one_pow]
  exact pow_le_one₀ (v.abs.nonneg _) (hx v)

def finRate (v : FPlace K) (a : ℝ) : ℝ :=
  -(a * v.localDegree) / ((placeOf v).deg * Real.log 2)

theorem finite_match (v : FPlace K) (a : ℝ) :
    (Arith.Place.fin (placeOf v)).weight * finRate v a = -(wf v * a) / Real.log 2 := by
  change ((placeOf v).deg : ℝ) / (Module.finrank ℚ K : ℝ) * _ = _
  have hn : ((placeOf v).deg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (placeOf v).deg_pos.ne'
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hs : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  unfold wf finRate
  field_simp

theorem finite_bound (v : FPlace K) {x : K} {n : ℕ} {a : ℝ}
    (hx : v.abs x ≤ Real.exp (-(n * a))) :
    (placeOf v).abv x ≤ (2 : ℝ) ^ ((n : ℝ) * finRate v a) := by
  apply le_of_pow_le_pow_left₀ (placeOf v).deg_pos.ne' (by positivity)
  rw [norm_match]
  refine le_trans (pow_le_pow_left₀ (v.abs.nonneg _) hx _) ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      ← Real.exp_nat_mul,← Real.exp_nat_mul]
  apply le_of_eq
  apply congrArg Real.exp
  have hn : ((placeOf v).deg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (placeOf v).deg_pos.ne'
  have hs : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  unfold finRate
  field_simp

theorem infinite_match (σ : IPlace K) :
    (Arith.Place.inf σ.toInfinite).weight = wi σ := by
  unfold wi
  rw [σ.localDegree_eq_mult]
  rfl

theorem infinite_bound {I : Type} [Fintype I] (σ : IPlace K)
    {v : I → K} (hv : v ≠ 0) :
    (∑ i, ‖σ.toInfinite.embedding (v i)‖ ^ 2) ≤
      ((2:ℝ) ^ (Real.log (archNorm σ v) / Real.log 2)) ^ 2 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
      Real.exp_log (archNorm_pos σ hv),archNorm_eq, Real.sq_sqrt (by positivity)]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by
    rw [σ.toInfinite.norm_embedding_eq,σ.abs_eq])

end BX.Transport
end
end
section
noncomputable section
open CurveBSD.BSD
open CurveBSD.BSD.H
open CurveBSD.BSD.Flat
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight (IntegralEntries)
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
open NumberField Filter
open scoped Classical

namespace BX.Transport

variable {P K : Type} [Field K] [NumberField K] [Places K]

abbrev offices (s : Finset (FPlace K)) : Ports K where
  tests := s.image (fun v => Arith.Place.fin (placeOf v)) ∪
    (Finset.univ.image Arith.Place.inf)
  arch σ := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ))

theorem listed_fin (s : Finset (FPlace K)) (v : FPlace K) :
    letI := offices s
    (Arith.Place.fin (placeOf v) ∈ ports K ↔ v ∈ s) := by
  change (Arith.Place.fin (placeOf v) ∈
    s.image (fun w => Arith.Place.fin (placeOf w)) ∪
      (Finset.univ.image Arith.Place.inf) ↔ v ∈ s)
  simp only [Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (⟨w,hw,h⟩ | ⟨σ,_,h⟩)
    · have hwv : w = v := FPlace.equivPrime.injective (Arith.Place.fin.inj h)
      exact hwv ▸ hw
    · cases h
  · exact fun h => .inl ⟨v,h,rfl⟩

def localRate [Ports K] (t : Ten P K) (a : FPlace K → ℝ) : Till K → ℝ
  | .inl q =>
    let v := FPlace.equivPrime.symm q.val
    finRate v (a v)
  | .inr w => Real.log (archNorm (IPlace.equivInfinite.symm w) t.val) / Real.log 2

theorem localRate_fin [Ports K] (t : Ten P K) (a : FPlace K → ℝ)
    (v : FPlace K) (hv : Arith.Place.fin (placeOf v) ∈ ports K) :
    localRate t a (.inl ⟨placeOf v,hv⟩) = finRate v (a v) := by
  simp only [localRate,placeOf,FPlace.toPrime,Equiv.symm_apply_apply]

theorem localRate_neg (t : Ten P K) (s : Finset (FPlace K)) (a : FPlace K → ℝ)
    (hx : t.logHeight < ∑ v ∈ s, wf v * a v) :
    letI := offices s
    tax (localRate t a) < 0 := by
  let _ := offices s
  let _ : Fintype (IPlace K) := Fintype.ofFinite _
  let e : ↥s ≃ FinPorts K :=
    Equiv.subtypeEquiv FPlace.equivPrime (fun v => (listed_fin s v).symm)
  have hfin : ∑ q : FinPorts K, toll (.inl q) * localRate t a (.inl q) =
      -(∑ v ∈ s, wf v * a v) / Real.log 2 := by
    rw [← Equiv.sum_comp e,← Finset.sum_attach s (fun v => wf v * a v),
        ← Finset.sum_neg_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    change (Arith.Place.fin (placeOf v.val)).weight *
      localRate t a (.inl ⟨placeOf v.val,(listed_fin s _).mpr v.property⟩) = _
    rw [localRate_fin,finite_match]
  have hinf : ∑ w : InfinitePlace K, toll (.inr w) * localRate t a (.inr w) =
      t.logHeight / Real.log 2 := by
    rw [← Equiv.sum_comp IPlace.equivInfinite, Ten.logHeight, H.logHeight, H.arch_eq,
        Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    change (Arith.Place.inf w.toInfinite).weight *
      (Real.log (archNorm (IPlace.equivInfinite.symm (IPlace.equivInfinite w)) t.val) /
        Real.log 2) = _
    rw [infinite_match,Equiv.symm_apply_apply,mul_div_assoc]
  rw [tax_neg_iff,Fintype.sum_sum_type,hfin,hinf,← add_div]
  exact div_neg_of_neg_of_pos (by linarith only [hx]) shift_pos

variable [Laws] (p : Price K P)

theorem cheap_split (t : Ten P K) (n : ℕ) (δ : ℝ) (b : (Fin n → t.I) → K)
    (hb : asTF p ((t ^ n).toBox.tensor b) ≤
      ↑((n:ℝ) * ((asTF p).real t - δ))) :
    AtMost p (Raw.of ((lay t.fmt).pow n) b).obj
      (n * (p (cell t) - δ / Real.log 2)) := by
  have he : cell ((t ^ n).toBox.tensor b) = (Raw.of ((lay t.fmt).pow n) b).obj := rfl
  rw [← he]
  intro hn
  change pay p ((t ^ n).toBox.tensor b) ≤ _ at hb
  rw [pay_out p ((cell_nonzero _).mp hn),WithBot.coe_le_coe,asTF_real] at hb
  apply (mul_le_mul_iff_left₀ shift_pos).mp
  rwa [mul_assoc, sub_mul,div_mul_cancel₀ _ shift_pos.ne']

theorem fence_height (hf : ∀ [Ports K], Fence K P p) :
    (asTF p).HeightCondition := by
  intro t ht hi s a _ δ hd hw
  let _ := offices s
  let _ : Fintype t.I := Fintype.ofFinite _
  by_contra! hx
  have ht' : IntegralEntries t.val := fun i => integral_entry (fun v => hi v i)
  refine hf (lay t.fmt) t.val ht ht' (localRate t a) (localRate_neg t s a hx)
    (δ / Real.log 2) (div_pos hd shift_pos) ?_
  rw [frequently_atTop]
  intro l
  obtain ⟨n,hn,h⟩ := hw l
  refine ⟨n,hn,?_⟩
  rintro (⟨q,hq⟩ | w)
  · obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective q
    obtain ⟨b,x,he,hb,hx⟩ := h v ((listed_fin s _).mp hq)
    refine ⟨x,?_,?_⟩
    · simp only [localRate,Equiv.symm_apply_apply]
      exact fun i => finite_bound v (hx i)
    · have he' : tpow t.val n - x = b := by
        rw [← lay_power_val,he,add_sub_cancel_right]
      rw [he']
      exact cheap_split p t n δ b hb
  · obtain ⟨σ,rfl⟩ := IPlace.equivInfinite.surjective w
    refine ⟨tpow t.val n,?_,?_⟩
    · apply Fits.pow
      simp only [localRate,Equiv.symm_apply_apply]
      exact infinite_bound σ ht
    · rw [sub_self,show (Raw.of ((lay t.fmt).pow n) (0 : (Fin n → t.I) → K)).obj = 0
        from Raw.obj_zero.mpr rfl]
      exact AtMost.zero

end BX.Transport
end
end
section
noncomputable section
open CurveBSD.BSD
open CurveBSD.BSD.Flat
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

namespace BX.Transport

def Seed (k : ℕ) : Prop := ∃ p : Price ℚ (EuclideanSpace ℝ (Fin k)), p.d = dist

def Step : Prop := ∀ k : ℕ, 2 ≤ k → Seed k → Seed (k+1)

theorem padded (h : Step) (n : ℕ) : Seed (n + 2) := by
  induction n with
  | zero => exact Conjectures.Bsd.UpperFlatsBarrierOfEucV1.hwAssembled.plane ℚ
  | succ n ih => exact h (n + 2) (Nat.le_add_left 2 n) ih

theorem flat (h : Step) (E K : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Field K] [NumberField K] [Places K] :
    ∃ F : TF E K, F.Triv ∧ F.Realizes ∧ F.HeightCondition := by
  letI : Laws := Conjectures.Bsd.UpperFlatsBarrierOfEucV1.hwAssembled
  let k := Module.finrank ℝ E
  let e := (stdOrthonormalBasis ℝ E).repr
  let j := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castAddEmb (n := k) 2)
  let f : E → EuclideanSpace ℝ (Fin (k+2)) := fun x => j (e x)
  have hi : Isometry f := j.isometry.comp e.isometry
  have hs : ∃ p : Price ℚ (EuclideanSpace ℝ (Fin (k+2))), p.d = dist := padded h k
  obtain ⟨p,hp,_,hf⟩ := exists_fence K hs
  refine ⟨(asTF p).pull f,rfl,?_,(fence_height p hf).pull f⟩
  intro x y
  rw [TF.pull_dist,asTF_realizes p hp (f x) (f y)]
  exact hi.dist_eq _ _

end BX.Transport
end
end
section
open CurveBSD.BSD
open CurveBSD.BSD.Flat
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

theorem BX.Transport.exists_flat_height (E K : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Field K] [NumberField K] [Places K] :
    ∃ F : TF E K, F.Triv ∧ F.Realizes ∧ F.HeightCondition := by
  exact BX.Transport.flat Conjectures.Bsd.ShaAvP443FlatsIndstepV1 E K
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.Flat.Envelope
open H Real WithLp
abbrev Eu (n:ℕ):=EuclideanSpace ℝ (Fin n)
abbrev More (X:Type) (n:ℕ):=WithLp 2 (X×Eu n)
variable {K X:Type} [Field K] [MetricSpace X] [Zero X]
namespace Branch
structure Directions where
 n:ℕ
 U:Type
 [finite:Fintype U]
 [ne:Nonempty U]
 u:U → Eu n
 norm (i) : ‖u i‖ = 1
noncomputable instance projection1064L37p1:BsdAux.TypeOf (@Directions.finite) := @Directions.finite
noncomputable instance projection1064L37p2:BsdAux.TypeOf (@Directions.ne) := @Directions.ne
abbrev scene (d:Directions):Scene (Fan X) where
 Q:=More X d.n
 o:=toLp 2 (0,0)
 U:=d.U
 fold i p:=toLp 2 (p.base,(p.ht:ℝ)•d.u i)
instance:Inhabited Directions:=
 ⟨{ n:=1,U:=Unit,u:=fun _ => EuclideanSpace.single 0 1,norm:=by simp }⟩
lemma fold_dist (d:Directions) (i:d.U) (p q:Fan X):
  dist ((scene d).fold i p) ((scene d).fold i q) =
   √(dist p.base q.base^2+((p.ht:ℝ)-q.ht)^2):=by
 rw [dist_prod]
 simp only [WithLp.fst,WithLp.snd]
 rw [dist_eq_norm,← sub_smul,norm_smul,d.norm,mul_one,Real.norm_eq_abs,sq_abs]
lemma push_tensor {P Q U C J:Type} [Finite U] [Finite C] [Finite J]
  (o:P) (u:U → P) (a:U → C → J → K) (f:P → Q):
  (Capacity.tensor o u a).push f=Capacity.tensor (f o) (fun i => f (u i)) a:=by
 have e:((Format.leg o C).prod (Format.legs (ι:=fun _ => J) u)).map f =
   (Format.leg (f o) C).prod (Format.legs (fun i => f (u i))):=by
  rw [Format.map_prod,Format.map_leg,Format.map_legs]
 exact Ten.of_fmt_eq e _
abbrev test (X K:Type) [Zero X] [Field K]:Ten (Fan X) K:=
 Rotor.ring K Fan.anchor Bool
lemma full {F:TF (Fan X) K} (h:Fan.Straight F)
  (hh:((6*log 2:ℝ):WithBot ℝ)≤F (test X K)):Fan.Full F:=by
 have hne:F (test X K)≠⊥:=((WithBot.bot_lt_coe _).trans_le hh).ne'
 rw [← F.coe_real ((F.ne_bot_iff _).mp hne),WithBot.coe_le_coe,
  test,Rotor.ring,F.real_pi,finsum_eq_sum_of_fintype] at hh
 case ht => exact fun _ => Ten.wire_nz _ _ _
 simp only [TF.real_wire,Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat] at hh
 rw [← Finset.sum_mul] at hh
 have he:=le_of_mul_le_mul_right hh log_two_pos
 have eq i:F.dist (Fan.anchor i) (Fan.anchor (i+1))=2:=by
  refine (h.anchor_le ..).eq_of_not_lt fun lt => ?_
  have hlt : ∑ i:Fin 3,F.dist (Fan.anchor i) (Fan.anchor (i+1)) <
    ∑ _i:Fin 3,(2:ℝ):=
   Finset.sum_lt_sum (fun _ _ => h.anchor_le ..) ⟨i,Finset.mem_univ _,lt⟩
  exact (hlt.trans_le ((show _≤(6:ℝ) by norm_num).trans he)).false
 intro i j hij
 rcases (show ∀ a b:Fin 3,a≠b → b=a+1∨a=b+1 from by decide) i j hij with rfl|rfl
 · exact eq _
 · rw [F.dist_comm,eq]
variable [NumberField K] [Places K] (hp : ∀ n,Provides K (More X n))
def market (hp : ∀ n,Provides K (More X n)):
  Market Fan.page (scene (X:=X)) (.trivial K) where
 test _ F:=F.Realizes∧HasBalance False F
 rad p:=dist p 0
 witness:=⟨default,hp _⟩
 val h:=h.2.triv
 bound {d F} h i p:=by
  have ho:(scene (X:=X) d).o=(scene d).fold i 0:=by
   change _=toLp 2 (0,((0:NNReal):ℝ)•_)
   rw [NNReal.coe_zero,zero_smul]
  rw [h.1,ho,dist_comm,fold_dist,Fan.dist_zero]
  change √(dist p.base 0^2+((p.ht:ℝ)-((0:NNReal):ℝ))^2)≤_
  rw [NNReal.coe_zero,sub_zero]
lemma straight {G} (h:(market hp).rate.Exposed G):Fan.Straight G:=by
 constructor
 · intro i x y a b
   exact (market hp).dist_single h ⟨i,x,a⟩ ⟨i,y,b⟩ rfl fun _ _ hf _ => (hf.1 ..).trans (fold_dist ..)
 · intro i j x
   apply (market hp).dist_zero h
   intro d
   exact ⟨toLp 2 (x,0),fun _ => by simp [scene]⟩
open Filter Filter Topology
lemma high:((6*log 2:ℝ):WithBot ℝ)≤(market hp).rate.price (test X K):=by
 refine (market hp).rate.le_price fun r h => WithBot.coe_le_coe.mpr ?_
 obtain ⟨c,hc,h⟩:=h
 have hl:Tendsto (fun ε => r+(12*log 2+c*9)*ε) (𝓝[>] 0) (𝓝 r):=by
  have hz:Tendsto (fun ε:ℝ => ε) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using (hz.const_mul (12*log 2+c*9)).const_add r
 refine ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun ε (he:0<ε) => ?_)
 obtain ⟨n,_,hn⟩:=capacity ε he
 obtain ⟨F,hf,hb⟩:=hp n
 let e (v:Eu n):More X n:=toLp 2 (0,v)
 have hre:(F.pull e).Realizes:=by
  intro x y
  rw [TF.pull_dist,hf,dist_prod]
  simp [e,sqrt_sq dist_nonneg]
 obtain ⟨a⟩:=hn K (F.pull e) ((F.pull_triv _).mpr hb.triv) hre
 let:=Fintype.ofFinite a.U
 let:=Fintype.ofFinite a.C
 let d:Directions:={ n,U:=a.U,u:=a.u,norm:=a.norm }
 have hu i p:(scene d).fold i (Fan.anchor p)=e (a.u i):=by simp [e,d,scene,Fan.anchor]
 exact Rotor.lower (s:=scene d) (page:=Fan.page) F hb.triv Fan.anchor
  (fun _ => rfl) _ hu a.v he a.L_pos a.logL a.logC a.cardJ
  (by simpa only [TF.pull_apply,push_tensor] using a.high)
  hc (h d F ⟨hf,hb⟩)
include hp
lemma step {dil:ℝ → X → X} (hd:Radial dil):Provides K (Star X):=by
 obtain ⟨G,hG,hg⟩:=Rate.attaining (market hp).rate_root (test X K)
 have hs:=straight hp hG
 have hr:=(market hp).rich fun _ _ h => h.2
 have hm:=(Fan.radial hd).provides (market hp).rate_root hr
  (fun _ h => (straight hp h).tracks hd)
  hG (hs.realizes (full hs ((high hp).trans hg.ge)))
 exact hm.pull Fan.lift fun x y => by
  change dist (Fan.lift x).point (Fan.lift y).point=_
  simp
end Branch
variable [NumberField K] [Places K]
lemma Provides.by_sq {P Q:Type} [MetricSpace P] [MetricSpace Q] (h:Provides K Q)
  (f:P → Q) (hf : ∀ x y,dist (f x) (f y)^2=dist x y^2):Provides K P:=
 h.pull f fun x y => by
  rw [← sqrt_sq dist_nonneg,hf,sqrt_sq dist_nonneg]
variable (K) (B D:Type) [NormedAddCommGroup B] [InnerProductSpace ℝ B] [Fintype D]
lemma space_fin (n:ℕ) : ∀ (E:Type) [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],Provides K (Space E (Fin n)):=by
 induction n with
 | zero =>
   intro E _ _ _
   obtain ⟨F,hf,hr,hh⟩:=BX.Transport.exists_flat_height E K
   have he:Provides K E:=⟨F,hr,balance_of_height hf hh⟩
   apply he.by_sq WithLp.fst
   intro x y
   rw [dist_sq_prod,dist_sq_pi]
   simp
 | succ n ih =>
   intro E _ _ _
   have hp m:Provides K (More (Space E (Fin n)) m):=by
    apply (ih (More E m)).by_sq fun x => toLp 2 (toLp 2 (x.fst.fst,x.snd),x.fst.snd)
    intro x y
    simp only [dist_sq_prod,WithLp.fst,WithLp.snd]
    ring
   apply (Branch.step hp space_radial).by_sq fun x =>
    toLp 2 (toLp 2 (x.fst,toLp 2 fun i => x.snd i.succ),x.snd 0)
   intro x y
   simp only [dist_sq_prod,dist_sq_pi,WithLp.fst,WithLp.snd,Fin.sum_univ_succ]
   ring
variable [FiniteDimensional ℝ B]
lemma space:Provides K (Space B D):=by
 let e:=(Fintype.equivFin D).symm
 apply (space_fin K (Fintype.card D) B).by_sq fun x =>
  toLp 2 (x.fst,toLp 2 fun i => x.snd (e i))
 intro x y
 rw [dist_sq_prod,dist_sq_prod,dist_sq_pi,dist_sq_pi]
 exact congrArg (dist x.fst y.fst^2 + ·) (e.sum_comp fun i => dist (x.snd i) (y.snd i)^2)
lemma space_pi (I:Type) [Fintype I]:
  Provides K (PiLp 2 fun _:I => Space B D):=by
 apply (space K (PiLp 2 fun _:I => B) (I×D)).by_sq fun x =>
  toLp 2 (toLp 2 fun i => (x i).fst,toLp 2 fun j => (x j.1).snd j.2)
 intro x y
 simp only [dist_sq_prod,dist_sq_pi]
 rw [Finset.sum_add_distrib,Fintype.sum_prod_type]
 rfl
end CurveBSD.BSD.Flat.Envelope
end
section
open Filter
namespace CurveBSD
namespace BSD.Flat.Envelope.Resample
open H WithLp Fintype
variable {X I K:Type} [Field K]
lemma quad (G:TF X K) (a b c d):
  G.dist a c^2+G.dist b d^2 ≤
   G.dist a b^2+G.dist b c^2+G.dist d c^2+G.dist a d^2:=by
 obtain ⟨Y,_,_,_,F,f,_,hf,rfl⟩:=
  ClassTF.Midpoint.extend (ClassTF.all_midpoint K) (ClassTF.all_has G)
 simp only [TF.pull_dist,hf _ _]
 rw [dist_comm (f d) (f c),dist_comm (f a) (f d)]
 exact (le_add_of_nonneg_right (by positivity)).trans (CAT.quad_strong ..)
abbrev PowSpace (I X:Type):=PiLp 2 fun _:I => X
abbrev PairSet (s:Finset X):=(↥s × ↥s)
abbrev Word (I:Type) (s:Finset X):=I → PairSet s
abbrev Slice (I:Type) (s:Finset X):=I×Word I s
variable {s:Finset X} [DecidableEq I]
def embed (e:Slice I s) (x:X):PowSpace I X:=
 toLp 2 fun i => if i=e.1 then x else (e.2 i).1
def loc (t:Finset I) (w:Word I s):PowSpace I X:=
 toLp 2 fun i => if i∈t then ((w i).2:X) else (w i).1
def flip (t:Finset I):Equiv.Perm (Word I s):=
 Equiv.piCongrRight fun i => if i∈t then Equiv.prodComm .. else Equiv.refl _
open scoped symmDiff
lemma loc_flip (u t:Finset I) (w:Word I s):
  loc u (flip t w)=loc (t ∆ u) w:=by
 ext i
 by_cases ht:i∈t <;> by_cases hu:i∈u <;>
  simp [loc,flip,ht,hu,Finset.mem_symmDiff]
variable [Fintype I]
def cell (s:Finset X) (G:TF (PowSpace I X) K) (t:Finset I):=
 ∑ w:Word I s,G.dist (loc ∅ w) (loc t w)^2
lemma edge (s:Finset X) (G:TF (PowSpace I X) K) (t u:Finset I):
  ∑ w:Word I s,G.dist (loc t w) (loc u w)^2=cell s G (t ∆ u):=by
 rw [← Equiv.sum_comp (flip t)]
 simp only [loc_flip,symmDiff_self]
 rfl
lemma cell_subadd (s:Finset X) (G:TF (PowSpace I X) K) (t u:Finset I):
  cell s G (t ∆ u)≤cell s G t+cell s G u:=by
 have h:=Finset.sum_le_sum (s:=Finset.univ) fun (w:Word I s) _ =>
  quad G (loc ∅ w) (loc t w) (loc (t ∆ u) w) (loc u w)
 simp only [Finset.sum_add_distrib,edge] at h
 have ha:u ∆ (t ∆ u)=t:=by rw [symmDiff_comm t]; simp
 have hb (x:Finset I) : ∅ ∆ x=x:=bot_symmDiff x
 simp [ha,hb] at h
 linarith
lemma cell_le (s:Finset X) (G:TF (PowSpace I X) K) (t:Finset I):
  cell s G t ≤ ∑ i∈t,cell s G {i}:=by
 induction t using Finset.induction with
 | empty => simp [cell]
 | @insert i t hi ih =>
   have e:insert i t=({i}:Finset I) ∆ t:=by
    ext j; by_cases he:j=i <;> simp [Finset.mem_symmDiff,he,hi]
   rw [Finset.sum_insert hi,e]
   exact (cell_subadd ..).trans (add_le_add le_rfl ih)
def deficit (F G:TF X K) (x y:X):=F.dist x y^2-G.dist x y^2
def bill (s:Finset X) (F G:TF X K):=
 ∑ p:PairSet s,deficit F G p.1 p.2
def swap (i:I):Equiv.Perm (Word I s×PairSet s):=
 Function.Involutive.toPerm (fun z => (Function.update z.1 i z.2,z.1 i)) (by
  intro z; simp)
lemma sum_bill (s:Finset X) (F G:TF (PowSpace I X) K) (i:I):
  ∑ w:Word I s,bill s (F.pull (embed (i,w))) (G.pull (embed (i,w))) =
   card (PairSet s)*(cell s F {i}-cell s G {i}):=by
 unfold bill
 rw [← sum_prod_type', ← Equiv.sum_comp (swap i)]
 have ha (w:Word I s) (p):embed (i,Function.update w i p) (w i).1=loc ∅ w:=by
  ext j
  by_cases hj:j=i <;> simp [embed,loc,hj]
 have hb (w:Word I s) (p):embed (i,Function.update w i p) (w i).2=loc {i} w:=by
  ext j
  by_cases hj:j=i <;> simp [embed,loc,hj]
 rw [sum_prod_type]
 have act (z:Word I s×PairSet s):swap i z=(Function.update z.1 i z.2,z.1 i):=rfl
 simp [deficit,act,ha,hb,← Finset.mul_sum,Finset.sum_sub_distrib,cell,mul_sub]
variable [MetricSpace X]
lemma dist_embed (e:Slice I s) (x y:X):
  dist (embed e x) (embed e y)=dist x y:=by
 rw [← Real.sqrt_sq dist_nonneg,dist_sq_pi,Finset.sum_eq_single e.1]
 · simp [embed]
 · intro j _ hj; simp [embed,hj]
 · simp
lemma dist_loc (t:Finset I) (w:Word I s):
  dist (loc ∅ w) (loc t w)^2 =
   ∑ i∈t,dist ((w i).1:X) (w i).2^2:=by
 rw [dist_sq_pi, ← Finset.sum_subset (Finset.subset_univ t)]
 · exact Finset.sum_congr rfl fun i hi => by simp [loc,hi]
 · intro i _ hi; simp [loc,hi]
variable (s) {F:TF (PowSpace I X) K} (hf:F.Realizes)
include hf
lemma cell_full (t:Finset I) : ∑ i∈t,cell s F {i}=cell s F t:=by
 simp only [cell,hf _ _,dist_loc,Finset.sum_singleton]
 rw [Finset.sum_comm]
lemma total (G:TF (PowSpace I X) K):
  ∑ e:Slice I s,bill s (F.pull (embed e)) (G.pull (embed e)) ≤
   card (PairSet s) *
    ∑ w:Word I s,deficit F G (loc ∅ w) (loc Finset.univ w):=by
 rw [sum_prod_type]
 simp only [sum_bill, ← Finset.mul_sum,Finset.sum_sub_distrib,deficit]
 rw [cell_full s hf]
 exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (cell_le s G _)) (by positivity)
def Dia (s:Finset X) (C:ℕ):Prop:=
 ∀ x y:s,dist (x:X) y≤C*(Real.log 2/2)
omit hf in
lemma dia_exists : ∃ C,Dia s C:=by
 obtain ⟨r,h⟩:=(Set.finite_range (fun p:PairSet s => dist (p.1:X) p.2)).bddAbove
 obtain ⟨C,hC⟩:=exists_nat_gt (r/(Real.log 2/2))
 exact ⟨C,fun x y => le_trans (h ⟨(x,y),rfl⟩)
  ((div_lt_iff₀ (half_pos log_two_pos)).mp hC).le⟩
lemma loc_le {C m:ℕ} (hC:Dia s C) (hc:card I=m^2) (w:Word I s):
  F.dist (loc ∅ w) (loc Finset.univ w) ≤ m * (C * (Real.log 2 / 2)) := by
 refine le_of_sq_le_sq ?_ (by have:=log_two_pos; positivity)
 rw [hf,dist_loc,mul_pow, ← Nat.cast_pow, ← hc, ← nsmul_eq_mul, ← Finset.card_univ,
  ← Finset.sum_const]
 exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hC ..) _
end BSD.Flat.Envelope.Resample
namespace BSD.Flat.Envelope
open H Fintype Real Filter Filter Topology
variable {K X I:Type} [Field K]
lemma loss_pi [Fintype I] (F G:TF X K) {a:I → Ten X K} (ha : ∀ i,(a i).NZ):
  loss F G (Ten.pi a) = ∑ i,loss F G (a i):=by
 simp [loss,TF.real_pi _ _ ha,finsum_eq_sum_of_fintype,Finset.sum_sub_distrib]
lemma loss_pow (F G:TF X K) (a:Ten X K) (n:ℕ):
  loss F G (a^n)=n*loss F G a:=by
 simp [loss,TF.real_pow,mul_sub]
open Resample
variable [NumberField K] [Places K]
namespace Local
variable {F G:TF X K} {v:FPlace K} {r:ℝ} {hr:0<r} (h:Local F v hr G)
include h
lemma deficit_nonneg (x y:X):0≤deficit F G x y:=
 sub_nonneg.mpr (pow_le_pow_left₀ (G.dist_nonneg ..) (h.dist ..) _)
lemma bill_nonneg (s):0≤bill s F G:=
 Finset.sum_nonneg fun _ _ => h.deficit_nonneg ..
lemma deficit_le {s:Finset X} {x y:X} (hx:x∈s) (hy:y∈s):
  deficit F G x y≤bill s F G:=by
 have hd (p:PairSet s):deficit F G p.1 p.2≤bill s F G:=
  Finset.single_le_sum (f:=fun q:PairSet s => deficit F G q.1 q.2)
   (fun _ _ => h.deficit_nonneg ..) (Finset.mem_univ p)
 exact hd (⟨x,hx⟩,⟨y,hy⟩)
lemma wire_cost (x y:X) {B:ℝ} (hx:F.dist x y≤B*(log 2/2)):
  deficit F G x y≤B*loss F G (Ten.wire K x y Bool):=by
 rw [deficit,sq_sub_sq,loss,TF.real_wire,TF.real_wire,Nat.card_eq_fintype_card,
  card_bool,Nat.cast_ofNat,← sub_mul,mul_comm _ (log 2), ← mul_assoc]
 refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (h.dist ..))
 linarith only [h.dist x y,hx]
end Local
namespace Resample
variable (n:ℕ) (s:Finset X)
def eps:=fun n:ℕ => 1/((n:ℝ)+1)
lemma eps_pos:0<eps n:=by unfold eps; positivity
lemma eps_le_one:eps n≤1:=
 (div_le_iff₀ (by positivity)).mpr (by simp)
lemma eps_tendsto:Tendsto eps atTop (𝓝 0):=
 tendsto_one_div_add_atTop_nhds_zero_nat
def fee (d:Demand X K) (F G:TF X K):=
 loss F G d.t+((n:ℝ)+1)*bill s F G
structure Approx (d:Demand X K) (F:TF X K) (p:FPlace K → TF X K):Prop where
 loc (v:FPlace K):v∈d.s → Local F v d.pos (p v)
 le : ∑ v∈d.s,wf v*fee n s d F (p v)≤d.r*d.t.logHeight+eps n
namespace Approx
variable {n s} {d:Demand X K} {F:TF X K} {p:FPlace K → TF X K}
variable (h:Approx n s d F p)
include h
lemma cost : ∑ v∈d.s,wf v*loss F (p v) d.t≤d.r*d.t.logHeight+eps n:=
 (Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
  (le_add_of_nonneg_right (mul_nonneg (by positivity) ((h.loc v hv).bill_nonneg _)))
  (wf_pos v).le).trans h.le
lemma gap {v:FPlace K} (hv:v∈d.s) {x y} (hx:x∈s) (hy:y∈s):
  deficit F (p v) x y≤eps n*((d.r*d.t.logHeight+1)/wf v):=by
 rw [eps,one_div,← div_eq_inv_mul,le_div_iff₀' (by positivity),(le_div_iff₀' (wf_pos v))]
 trans wf v*fee n s d F (p v)
 · exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ((h.loc v hv).deficit_le hx hy)
     (by positivity)).trans (le_add_of_nonneg_left ((h.loc v hv).loss_nonneg d.test)))
    (wf_pos v).le
 · refine (Finset.single_le_sum (f:=fun w => wf w*fee n s d F (p w)) ?_ hv).trans
    (h.le.trans (add_le_add le_rfl (eps_le_one _)))
   exact fun w hw => mul_nonneg (wf_pos w).le (add_nonneg ((h.loc w hw).loss_nonneg d.test)
    (mul_nonneg (by positivity) ((h.loc w hw).bill_nonneg _)))
end Approx
variable (d:Demand X K)
def kappa (K:Type) [Field K] [NumberField K] [Places K]:=
 (Ten.wire K () () Bool).logHeight
def weight (C:ℕ):=(n+1)*card (PairSet s)*C
def overhead (C:ℕ):ℝ:=
 d.r*weight n s C*kappa K
section Bound
variable [Fintype I] [DecidableEq I]
abbrev link (K:Type) [Field K] (w:Word I s):=
 Ten.wire K (loc ∅ w) (loc Finset.univ w) Bool
variable (a:Finset (Slice I s))
def regular:Ten (PowSpace I X) K:=
 Ten.pi fun e:a => d.t.push (embed e.val)
lemma regular_test:Test (regular s d a):=Test.pi fun _ => d.test.push _
lemma regular_height:(regular s d a).logHeight=a.card*d.t.logHeight:=by
 rw [regular,Ten.logHeight_pi (fun _ => (d.test.push _).nz)]
 change ∑ _e:a,d.t.logHeight=_
 simp
lemma regular_loss (F G):loss F G (regular s d a) =
  ∑ e∈a,loss (F.pull (embed e)) (G.pull (embed e)) d.t:=by
 rw [regular,loss_pi _ _ (fun _ => (d.test.push _).nz), ← Finset.sum_attach a]
 rfl
def cache (I K:Type) [Fintype I] [DecidableEq I] [Field K]:Ten (PowSpace I X) K:=
 Ten.pi (link s K)
lemma cache_test:Test (cache s I K):=Test.pi fun _ => Test.wire ..
lemma cache_height:(cache s I K).logHeight=card (Word I s)*kappa K:=by
 rw [cache,Ten.logHeight_pi]
 · change ∑ _w:Word I s,kappa K=_
   rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 · exact fun _ => Ten.wire_nz _ _ _
variable (C m:ℕ)
def bundle:Ten (PowSpace I X) K:=
 regular s d a*cache s I K ^ (m*weight n s C)
lemma bundle_test:Test (bundle n s d a C m):=
 (regular_test ..).mul ((cache_test _).pow _)
lemma bundle_height:d.r*(bundle n s d a C m).logHeight =
  a.card*(d.r*d.t.logHeight)+(card (Word I s)*(m:ℝ))*overhead n s d C:=by
 rw [bundle,Ten.logHeight_mul (regular_test ..).nz (((cache_test _).pow _).nz),
  Ten.logHeight_pow (cache_test _).nz,regular_height,cache_height,Nat.cast_mul,overhead]
 ring
variable [MetricSpace X] {s C m} {F:TF (PowSpace I X) K}
variable (hf:F.Realizes) (hC:Dia s C) (hc:card I=m^2)
include hf hC hc
lemma cache_bound {v G} (h:Local F v d.pos G):
  ∑ e∈a,bill s (F.pull (embed e)) (G.pull (embed e)) ≤
   card (PairSet s)*((m*(C:ℝ))*loss F G (cache s I K)):=by
 refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ a)
  (fun _ _ _ => (h.pull _).bill_nonneg _)).trans ((total s hf G).trans ?_)
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 rw [cache,loss_pi,Finset.mul_sum]
 · refine Finset.sum_le_sum fun w _ => h.wire_cost _ _ ?_
   rw [mul_assoc]
   exact loc_le s hf hC hc w
 · exact fun _ => Ten.wire_nz _ _ _
lemma bundle_bound {v G} (h:Local F v d.pos G):
  ∑ e∈a,fee n s d (F.pull (embed e)) (G.pull (embed e)) ≤
   loss F G (bundle n s d a C m):=by
 rw [bundle,loss_mul _ _ (regular_test ..).nz (((cache_test _).pow _).nz),regular_loss,loss_pow]
 simp only [fee,Finset.sum_add_distrib, ← Finset.mul_sum]
 refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
  (cache_bound d a hf hC hc h) (by positivity)).trans ?_)
 unfold weight
 push_cast
 exact le_of_eq (by ring)
lemma bad_bound (hb:HasBalance False F)
  (ha : ∀ e∈a, ¬∃ p,Approx n s d (F.pull (embed e)) p):
  (a.card:ℝ)*eps n≤(card (Word I s)*(m:ℝ))*overhead n s d C:=by
 let t:=bundle n s d a C m
 obtain ⟨p,hp⟩:=hb.answer ⟨t,bundle_test ..,d.s,d.r,d.pos⟩
 rw [← add_le_add_iff_left ((a.card:ℝ)*(d.r*d.t.logHeight)), ← bundle_height]
 refine le_trans ?_ hp.budget
 trans ∑ e∈a, ∑ v∈d.s,wf v *
   fee n s d (F.pull (embed e)) ((p v).pull (embed e))
 · rw [← mul_add, ← nsmul_eq_mul, ← Finset.sum_const]
   refine Finset.sum_le_sum fun e he => le_of_not_gt fun hl => ha e he ?_
   exact ⟨_,⟨fun v hv => (hp.loc v hv).pull _,hl.le⟩⟩
 · rw [Finset.sum_comm]
   refine Finset.sum_le_sum fun v hv => ?_
   rw [← Finset.mul_sum]
   exact mul_le_mul_of_nonneg_left (bundle_bound n d a hf hC hc (hp.loc v hv)) (wf_pos v).le
lemma exists_slice (hb:HasBalance False F) (hs:s.Nonempty) (hm:0<(m:ℝ))
  (D:Finset (Demand X K)) (hD : ∑ d∈D,overhead n s d C<(m:ℝ)*eps n):
  ∃ e:Slice I s, ∀ d∈D, ∃ p,Approx n s d (F.pull (embed e)) p:=by
 classical
 let:Nonempty (↥s):=hs.to_subtype
 let bad d:=Finset.univ.filter fun e:Slice I s => ¬∃ p,Approx n s d (F.pull (embed e)) p
 by_contra! h
 have hsub:Finset.univ⊆D.biUnion bad:=by
  intro e he
  obtain ⟨d,hd,h'⟩:=h e
  exact Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_filter.mpr ⟨he,not_exists.mpr h'⟩⟩
 have hcard:card (Slice I s) ≤ ∑ d∈D,(bad d).card:=
  (Finset.card_le_card hsub).trans Finset.card_biUnion_le
 have hlt:(card (Slice I s):ℝ)*eps n<(card (Word I s)*(m:ℝ))*(m*eps n):=by
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hD (by positivity))
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (eps_pos _).le).trans ?_
  rw [Nat.cast_sum,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_le_sum fun d _ =>
   bad_bound n d _ hf hC hc hb (fun _ he => (Finset.mem_filter.mp he).2)
 rw [card_prod,hc,Nat.cast_mul,Nat.cast_pow] at hlt
 linarith only [hlt]
end Bound
variable [MetricSpace X]
variable (hp : ∀ i,Provides K (PowSpace (Fin i) X))
include hp
lemma finite (hs:s.Nonempty) (D:Finset (Demand X K)):
  ∃ F:TF X K,F.Triv∧F.Realizes ∧ ∀ d∈D, ∃ p,Approx n s d F p:=by
 obtain ⟨C,hC⟩:=dia_exists s
 obtain ⟨m,hm⟩:=exists_nat_gt (max 0 ((∑ d∈D,overhead n s d C)/eps n))
 obtain ⟨F,hf,hb⟩:=hp (m^2)
 obtain ⟨e,he⟩:=exists_slice n hf hC (card_fin _) hb hs (max_lt_iff.mp hm).1
  D ((div_lt_iff₀ (eps_pos _)).mp (max_lt_iff.mp hm).2)
 exact ⟨F.pull (embed e),(F.pull_triv _).mpr hb.triv,
  fun x y => by rw [TF.pull_dist,hf,dist_embed],he⟩
lemma provides [Nonempty X]:Provides K X True:=by
 classical
 let x:X:=Classical.ofNonempty
 let I:=ℕ×Finset X×Finset (Demand X K)
 choose f ht hr ha using (fun i:I =>
  finite i.1 (insert x i.2.1) hp (Finset.insert_nonempty ..) i.2.2)
 let u:Ultrafilter I:=Ultrafilter.of atTop
 obtain ⟨F,hl⟩:=TF.ultralimit u f
  (fun z => ⟨_,Eventually.of_forall fun i => le_of_eq (congrArg (· z) (ht i))⟩)
  (fun y z => ⟨_,Eventually.of_forall fun i => (hr i y z).le⟩)
 refine ⟨F,limit_realizes hl hr,TF.isClosed_triv.mem_of_tendsto hl
  (Eventually.of_forall ht),fun d => ?_⟩
 let p i:=if h:d∈i.2.2 then (ha i d h).choose else fun _ => F
 have hp' : ∀ᶠ i in (u:Filter I),Approx i.1 (insert x i.2.1) d (f i) (p i):=
  Ultrafilter.of_le _ ((eventually_ge_atTop ((0,∅,{d}):I)).mono fun i hi => by
   have h:d∈i.2.2:=hi.2.2 (Finset.mem_singleton_self _)
   rw [show p i=_ from dite_eq_left h]
   exact (ha i d h).choose_spec)
 have heps:Tendsto (fun i => eps i.1) (u:Filter I) (𝓝 0):=
  eps_tendsto.comp (tendsto_atTop.2 fun n => Ultrafilter.of_le _
   ((eventually_ge_atTop ((n,∅,∅):I)).mono fun _ hi => hi.1))
 refine answer_limit u d p hl (fun v hv => hp'.mono fun _ hi => (hi.loc v hv).logVal)
  (fun v hv => ⟨0,fun t h => hp'.mono fun _ hi => by simpa using (hi.loc v hv).le t h⟩)
  (fun ε he => (hp'.and (heps.eventually (ge_mem_nhds he))).mono fun _ hi =>
   hi.1.cost.trans (add_le_add le_rfl hi.2))
  fun _ v hv y z ε he => ?_
 have hm (b:X) : ∀ᶠ i in (u:Filter I),b∈insert x i.2.1:=
  Ultrafilter.of_le _ ((eventually_ge_atTop ((0,{b},∅):I)).mono fun _ hi =>
   Finset.mem_insert_of_mem (hi.2.1 (Finset.mem_singleton_self _)))
 filter_upwards [hp',hm y,hm z,
  (heps.mul_const ((d.r*d.t.logHeight+1)/wf v)).eventually
   (ge_mem_nhds (by simpa using he))] with i hi hy hz hu
 exact sub_le_iff_le_add'.mp ((hi.gap hv hy hz).trans hu)
end Resample
variable (K)
lemma space_proto (B D:Type) [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [FiniteDimensional ℝ B] [Fintype D]:
  ∃ F:TF (Space B D) K,Proto Space.dilate F:=by
 obtain ⟨F,hf,hb,hd⟩:=space_radial.homog space_mul
  (Resample.provides (fun i => space_pi K B D (Fin i)))
 exact ⟨F,hb.proto hf hd⟩
lemma exists_proto:ProtoExists K:=
 fun n => space_proto K (ProtoBase n) (ProtoD n)
end BSD.Flat.Envelope
end CurveBSD
end
end
namespace CurveBSD
lemma BSD.H.protoExists (K:Type) [Field K] [NumberField K] [Places K]:
  ProtoExists K:=by
 exact BSD.Flat.Envelope.exists_proto K
end CurveBSD
noncomputable section
namespace CurveBSD.BSD.H
lemma exists_supply (F:Type) [Field F] [NumberField F] [Places F]:
  Nonempty (Supply F):=by
 exact Depot.result (protoExists F)
end CurveBSD.BSD.H
section
open Filter
namespace CurveBSD.BSD.H
def supply (F:Type) [Field F] [NumberField F] [Places F]:Supply F:=
 Classical.choice (exists_supply F)
section
open Filter MeasureTheory
open scoped NNReal Topology
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' Λ'' A:Type}
namespace Pose
def atBase (p:Pose) (d:Base):Point:=Space.map (· + (p.size:ℝ)•d) p.center
def dilate (u:ℝ≥0) (p:Pose):Pose:=⟨Space.dilate u p.center,u*p.size⟩
def shift (x:Base) (p:Pose):Pose:=⟨Space.map (· + x) p.center,p.size⟩
def Interp (t:ℝ) (p q r:Pose):Prop:=
 (∃ (P:Page) (x y:Plane),p.center=P.place x∧q.center=P.place y ∧
  r.center=P.place ((1-t)•x+t•y)) ∧
 (r.size:ℝ)=(1-t)*p.size+t*q.size
end Pose
namespace Obs
def pull (f:Λ' → Λ):Obs F Λ → Obs F Λ':=Prod.map (Look.pull f) id
def dilate (u:ℝ≥0) (o:Obs F Λ):Obs F Λ:=(o.1,o.2.dilate u)
def shift (x:Base) (o:Obs F Λ):Obs F Λ:=(o.1,o.2.shift x)
def Interp (t:ℝ) (x y z:Obs F Λ):Prop:=
 x.1=z.1∧y.1=z.1∧Pose.Interp t x.2 y.2 z.2
end Obs
def Config.dilate (u:ℝ≥0) (W:Config F Λ):Config F Λ:=
 W.map (Obs.dilate u)
def Config.shift (x:Base) (W:Config F Λ):Config F Λ:=
 W.map (Obs.shift x)
namespace Band
def base (b:Band) (t:Temp):ℝ:=
 ∫ r,max (2*r-(b.a+b.b)) 0 ∂nu t
def layout (b:Band) (e:Axis) (p:Pose) (t:Temp):Layout Point (ℕ×ℕ):=
 (Layout.leg (p.atBase e) (fun m:ℕ => -(p.size:ℝ)*b.a/t*m)).prod
  (Layout.leg (p.atBase (-e.val)) (fun n:ℕ => -(p.size:ℝ)*b.b/t*n))
variable {K:Type} [Field K]
open Polynomial in
def entry (z:K) (mn:ℕ×ℕ):K:=
 ((X+C z)^mn.1).coeff mn.2
def factor (b:Band) (e:Axis) (z:Λ → K) (p:Pose) (t:Temp):Factor Point K Λ:=
 Factor.of (b.layout e p t) (fun l => entry (z l))*Factor.cash (-((p.size:ℝ)*b.base t))
end Band
def Sensor.factor (s:Sensor F A) (f:Λ → A) (p:Pose) (t:Temp):Factor Point F Λ:=
 .record p.center f * ∏ i,(s.band i).factor s.axis (s.z i∘f) p t
namespace Table.Device
variable (d:Table.Device F A)
def base (side:Base):ℝ:=d.partition ‖side‖ d.p
def layout (side:Base) (p:Pose):Layout Point (d.Col×d.Row):=
 (Layout.leg (p.atBase side) (fun i => (p.size:ℝ)*d.p i)).prod
  (Layout.leg p.center (fun j => (p.size:ℝ)*d.m j))
def factor (side:Base) (f:Λ → A) (p:Pose):Factor Point F Λ:=
 Factor.of (d.layout side p) (fun l ij => d.value (f l) ij.1 ij.2) *
  Factor.cash (-((p.size:ℝ)*d.base side))
end Table.Device
def Scheme.factor (k:Scheme F A) (f:Λ → A) (p:Pose) (t:Temp):Factor Point F Λ:=
 match k with
 | .ink s => s.factor f p t
 | .tab d => (d.data t).factor d.side f p
def Obs.factor (o:Obs F Λ) (t:Temp):=o.1.kind.factor o.1.sym o.2 t
def Config.factor (W:Config F Λ) (t:Temp):Factor Point F Λ:=
 (W.map (fun o => o.factor t)).prod
def Config.loc (W:Config F Λ) (v:FPlace F) (t:Temp):Factor Point (CPlus v.p) Λ:=
 Factor.mapCoeff (CPlus.embed v) (W.factor t)
structure Submean (F:Type) [Field F] [NumberField F] [Places F] where
 place:FPlace F
 mean : ∀ t,Mean ((supply F).Ω place t)
 bound:ℝ
 pos:0<bound
 dom : ∀ t f,Dom f → 0≤f → mean t f≤bound*(supply F).mean place t f
abbrev Submean.full (v:FPlace F):Submean F where
 place:=v
 mean:=(supply F).mean v
 bound:=1
 pos:=zero_lt_one
 dom _ _ _ _:=by simp
abbrev Channel (F:Type) [Field F] [NumberField F] [Places F]:=Option (Submean F)
section
variable [Finite Λ]
def Config.global (W:Config F Λ) (t:Temp):=
 (W.factor t).cost (supply F).geo
def Config.localCost (W:Config F Λ) (v:FPlace F) (t:Temp) (i:(supply F).Ω v t):=
 (W.loc v t).cost ((supply F).loc v t i)
def prePrice (c:Channel F) (W:Config F Λ) (t:Temp):ℝ:=
 match c with
 | none => W.global t
 | some u => u.mean t (W.localCost u.place t)
def price (c:Channel F) (W:Config F Λ):ℝ:=
 limUnder uTemp (prePrice c W)
def deficit (u:Submean F) (W:Config F Λ):ℝ:=
 price none W-price (some u) W
end
open Classical in
def markSum {α β:Type*} [AddCommMonoid β] (s:Multiset α) (f:α → Multiset α → β):=
 (s.map fun a => f a (s.erase a)).sum
def Obs.change (o:Obs F Λ) (k:Scheme F o.1.A):Obs F Λ:=
 (⟨_,o.1.sym,k⟩,o.2)
section
variable [Finite Λ]
def Obs.tariff (o:Obs F Λ) (W:Config F Λ) (k:Scheme F o.1.A):ℝ:=
 (price none (o.change k ::ₘ W)-price none (o ::ₘ W))/o.2.size
def Obs.charge (o:Obs F Λ) (W:Config F Λ):ℝ:=
 if o.2.size=0 then 0 else o.1.kind.charge (o.tariff W)
def Config.charge (W:Config F Λ):ℝ:=
 markSum W Obs.charge
end
def Scheme.rate (k:Scheme F A):ℝ:=
 match k with
 | .ink s => ∑ i,(s.band i).mass*(s.band i).b
 | .tab d => |d.bounded.choose|
def Look.moveFee (k:Look F Λ) (p q:Pose):ℝ:=
 dist p.center q.center*Real.log (Nat.card (Set.range k.sym)) +
  |(p.size:ℝ)-(q.size:ℝ)| * k.kind.rate
end
end CurveBSD.BSD.H
end
namespace CurveBSD
section
namespace BSD.H.Table.Device
open scoped NNReal
variable {F:Type} [Field F] [NumberField F] [Places F] {Λ A:Type}
variable (d:Device F A)
def atTest (side:Base) (f:Λ → A) (x:Point) (s:ℝ≥0) (m:d.Row → ℝ):Factor Point F Λ:=
 Factor.of ((Layout.leg ((⟨x,s⟩:Pose).atBase side) (fun i => (s:ℝ)*d.p i)).prod
  (Layout.leg x m)) (fun l ij => d.value (f l) ij.1 ij.2) *
  Factor.cash (-((s:ℝ)*d.base side))
end BSD.H.Table.Device
namespace BSD.H
open Flat
variable {F:Type} [Field F] [NumberField F] [Places F]
structure Reader {K:Type} [Field K] (t:Temp) (p:TF Point K) (ι:F →+* K):Prop where
 realizes:p.Realizes
 large:p.Large
 scalar (x:F) (c:ℝ) (hc:0≤c) (hx : ∀ v:FPlace F,v.abs x≤Real.exp (c*t)):
  p.logVal (ι x) ≤ ↑c
namespace Reader
lemma integral {K:Type} [Field K] {t:Temp} {p:TF Point K} {ι:F →+* K}
  (h:Reader t p ι) {x:F} (hx : ∀ v:FPlace F,v.abs x≤1):p.logVal (ι x)≤0:=
 h.scalar _ 0 le_rfl fun v => by simpa using hx v
lemma geo (t:Temp):Reader t (supply F).geo (RingHom.id F):=
 ⟨(supply F).geo_realizes,(supply F).geo_large,by
  intro x c hc _
  rw [(supply F).geo_triv]
  simp only [LogVal.trivial,RingHom.id_apply]
  split <;> simp [hc]⟩
lemma loc (v:FPlace F) (t:Temp) (i):
  Reader t ((supply F).loc v t i) (CPlus.embed v):=
 ⟨(supply F).loc_realizes _ _ _,(supply F).loc_large _ _ _,by
  intro x c _ hx
  rw [((supply F).loc_temp v t i).le_iff (by positivity),CPlus.norm_embed]
  exact hx v⟩
end Reader
end BSD.H
end
section
namespace BSD.H
open Flat
open scoped NNReal
namespace Factor
open Format
variable {P K Λ A I J:Type} [Field K] [Finite Λ]
lemma price_budget (p:TF P K) (C:Factor P K Λ)
  {L M:Layout P I} {a:Λ → I → K} {c:ℝ}
  (hf:M.fmt=L.fmt) (h : ∀ i,M.score i≤L.score i+c):
  (C*of M a).price p≤(C*of L a).price p+c:=by
 rw [← price_mul_cash,mul_assoc,of_mul_cash]
 apply price_select p C id _ (fun _ _ => rfl) (fun _ i _ => h i)
 intro x i j ha
 rw [hf] at ha
 exact ha
lemma price_second (p:TF P K) (C:Factor P K Λ)
  {L:Layout P A} {x:P} {f:I → ℝ} {g:J → ℝ}
  {a:Λ → A×I → K} {b:Λ → A×J → K}
  (k:I → J → K)
  (hc : ∀ i j,p.logVal (k i j) ≤ ↑(f i-g j))
  (hf : ∀ l u j,(Function.support (fun i => a l (u,i)*k i j)).Finite)
  (hb : ∀ l u j,b l (u,j) = ∑ᶠ i,a l (u,i)*k i j):
  (C*of (L.prod (.leg x g)) b).price p ≤
   (C*of (L.prod (.leg x f)) a).price p:=by
 classical
 let z (r:A×I) (s:A×J):=(if r.1=s.1 then 1 else 0)*k r.2 s.2
 have fin : ∀ l s,(Function.support (fun r => a l r*z r s)).Finite:=by
  rintro l ⟨u,j⟩
  refine ((hf l u j).image (Prod.mk u)).subset ?_
  rintro ⟨v,i⟩ h
  by_cases e:v=u
  · subst v
    exact ⟨i,by simpa [z] using h,rfl⟩
  exact False.elim (h (by simp [z,e]))
 apply price_kernel₀ p C z _ _ fin
 · rintro l ⟨u,j⟩
   rw [finsum_curry _ (fin l (u,j)),finsum_eq_single _ u]
   · simp [z,hb]
   · intro v e; simp [z,e]
 · refine (Sep.delta _ _ (morph_fst.comp morph_fst) (morph_fst.comp morph_snd)).mul ?_
   exact Local.sep (p:=x) fun _ _ h => congrArg₂ k (h.1.2 rfl) (h.2.2 rfl)
 · rintro ⟨u,i⟩ ⟨v,j⟩
   by_cases e:u=v
   · subst v; simpa [z] using hc i j
   simp [z,e]
omit [Finite Λ] in
lemma of_swap (L:Layout P I) (M:Layout P J) (a:Λ → I×J → K):
  of (L.prod M) a=of (M.prod L) (fun l r => a l (r.2,r.1)):=by
 exact of_equiv (Equiv.prodComm ..) (fun _ _ _ => and_comm) (fun _ => add_comm _ _)
  (fun _ _ => rfl)
end Factor
namespace Table.Device
variable {F:Type} [Field F] [NumberField F] [Places F] {Λ A:Type} [Finite Λ]
variable {K:Type} [Field K] (d:Device F A)
  {t:Temp} {p:TF Point K} {ι:F →+* K} (h:Reader t p ι)
  (C:Factor Point K Λ) (f:Λ → A) (x:Point)
def unit (ι:F →+* K) (y:Point) (c:d.Col → ℝ) (m:d.Row → ℝ):=
 Factor.of ((Layout.leg y c).prod (Layout.leg x m)) (fun l r => ι (d.value (f l) r.1 r.2))
include h in
private lemma unit_zero (y:Point) (c:d.Col → ℝ):
  (C*d.unit f x ι y c 0).price p =
   (C*Factor.record x f).price p+wbIncl (lse (dist y x) fun i => ↑(c i)):=by
 classical
 let w:=(Layout.leg y c).prod (Layout.leg x (0:d.Col → ℝ))
 let D (r:d.Col×d.Col):K:=if r.1=r.2 then 1 else 0
 have eprice:p.price w D=wbIncl (lse (dist y x) fun i => ↑(c i)):=by
  rw [p.price_eq_eval,p.eval_wire]
  simp [h.realizes y x]
 let u:=(Layout.leg y c).prod (Layout.leg x (0:d.Col×A → ℝ))
 let e:Λ → d.Col×(d.Col×A) → K:=
  fun l r => if (r.1,f l)=r.2 then 1 else 0
 have ew:Factor.record x f*Factor.of w (fun _ => D)=Factor.of u e:=by
  rw [mul_comm,Factor.record_def,Factor.of_mul]
  apply Factor.of_equiv (Equiv.prodAssoc ..)
  · simp [u,w,Prod.ext_iff,and_assoc,imp_and]
  · simp [u,w]
  · rintro l ⟨⟨i,j⟩,a⟩
    simp [D,e]
    split_ifs <;> simp_all only [not_false_eq_true,not_true_eq_false,and_true,and_false]
 rw [← eprice, ← Factor.price_mul_fixed,mul_assoc,ew]
 apply le_antisymm
 · apply Factor.price_second p C (fun r j => ι (d.value r.2 r.1 j))
   · exact fun r j => by simpa using h.integral (d.integral r.2 r.1 j)
   · intro l i _
     refine (Set.finite_singleton (i,f l)).subset ?_
     intro r hr
     by_contra g
     exact hr (by simp [e,Ne.symm (show r≠_ from g)])
   · intro l i j
     rw [finsum_eq_single _ (i,f l)]
     · simp [e]
     · intro v hv; simp [e,Ne.symm hv]
 · choose k ki ka kb using d.split
   apply Factor.price_second p C (fun j r => ι (k r.2 r.1 j))
   · exact fun j r => by simpa using h.integral (ki r.2 r.1 j)
   · exact fun _ _ _ => Set.toFinite _
   · rintro l i ⟨j,a⟩
     rw [finsum_eq_sum_of_fintype]
     simp_rw [← map_mul, ← map_sum]
     simp_rw [mul_comm _ (k ..)]
     by_cases ha:f l=a∧i=j
     · rcases ha with ⟨rfl,rfl⟩
       simp [e,ka]
     · rw [kb _ _ _ _ ha]
       simp [e,show ¬ (i=j∧f l=a) from and_comm.not.mp ha]
private lemma lse_partition {H:ℝ} (hp:0<H) (s:ℝ≥0) (c:d.Col → ℝ):
  lse ((s:ℝ)*H) (fun i => ↑((s:ℝ)*c i)) = ↑((s:ℝ)*d.partition H c):=by
 rcases eq_or_ne s 0 with rfl | hs
 · simp [lse_const _ le_rfl]
 have h0:0<(s:ℝ):=by positivity
 apply (wbExpScaled _ (mul_pos h0 hp)).injective
 rw [wbExpScaled_lse,finsum_eq_sum_of_fintype]
 have h (r:ℝ):
   (wbExpScaled _ (mul_pos h0 hp) (↑((s:ℝ)*r)):ℝ)=Real.exp (r/H):=by
  change Real.exp (((s:ℝ)*H)⁻¹*_)=_
  congr 1
  field_simp
 ext
 simp only [NNReal.coe_sum,h]
 rw [partition,mul_div_cancel_left₀ _ hp.ne',Real.exp_log]
 positivity
end Table.Device
namespace Pose
lemma atBase_eq {p:Pose} {P:Page} {x:Plane} (h:p.center=P.place x) (d:Base):
  p.atBase d=P.place (x+(p.size:ℝ)•Base.plane d):=by
 rw [← map_smul,Pages.place_add_ofBase,atBase,h]
lemma dist_atBase (p:Pose) (d:Base):
  dist (p.atBase d) p.center=(p.size:ℝ)*‖d‖ := by
 obtain ⟨_,⟨_,e⟩,_⟩:=Pages.two p.center p.center
 rw [atBase_eq e.symm, ← e,Pages.dist_place,dist_eq_norm,add_sub_cancel_left,norm_smul]
 simp
variable {p q r:Pose} {u:ℝ}
private lemma step (hu:u∈Set.Icc (0:ℝ) 1) (P:Page) (x y:Plane):
  Step u (P.place x) (P.place y) (P.place ((1-u)•x+u•y)):=by
 simp only [Step,Pages.dist_place,dist_eq_norm]
 rw [show x-((1-u)•x+u•y)=u•(x-y) by module,show y-((1-u)•x+u•y)=(1-u)•(-(x-y)) by module]
 rw [norm_smul,norm_smul,norm_neg,Real.norm_of_nonneg hu.1,Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
 exact ⟨rfl,rfl⟩
lemma Interp.center (h:Interp u p q r) (hu:u∈Set.Icc (0:ℝ) 1):
  Step u p.center q.center r.center:=by
 obtain ⟨P,x,y,ex,ey,ez⟩:=h.1
 rw [ex,ey,ez]
 exact step hu ..
lemma Interp.atBase (h:Interp u p q r) (hu:u∈Set.Icc (0:ℝ) 1) (d:Base):
  Step u (p.atBase d) (q.atBase d) (r.atBase d):=by
 obtain ⟨P,x,y,ex,ey,ez⟩:=h.1
 rw [atBase_eq ex,atBase_eq ey,atBase_eq ez,h.2]
 convert step hu .. using 2
 module
lemma interpSize {s t w:ℝ≥0} (x:Point) (h:(w:ℝ)=(1-u)*s+u*t):
  Interp u ⟨x,s⟩ ⟨x,t⟩ ⟨x,w⟩:=by
 obtain ⟨P,⟨a,e⟩,_⟩:=Pages.two x x
 exact ⟨⟨P,a,a,e.symm,e.symm,by rw [← add_smul,sub_add_cancel,one_smul,e]⟩,h⟩
end Pose
namespace Table.Device
variable {F:Type} [Field F] [NumberField F] [Places F] {Λ A:Type} [Finite Λ]
variable {K:Type} [Field K] (d:Device F A)
  {t:Temp} {p:TF Point K} {ι:F →+* K} (h:Reader t p ι)
  {side:Base} (hs:0 < ‖side‖)
  (C:Factor Point K Λ) (f:Λ → A) (x:Point)
include h hs in
lemma price_atTest_impl (s:ℝ≥0) {m:d.Row → ℝ} {a b:ℝ}
  (lo : ∀ i, a ≤ m i) (hi : ∀ i, m i ≤ b) :
  let P:=(C*Factor.record x f).price p
  let Q:=(C*Factor.mapCoeff ι (d.atTest side f x s m)).price p
  P+a≤Q∧Q≤P+b:=by
 have e:(C*Factor.mapCoeff ι (d.atTest side f x s 0)).price p =
   (C*Factor.record x f).price p:=by
  simp only [atTest,map_mul,Factor.mapCoeff_of,Factor.mapCoeff_cash]
  rw [← mul_assoc,Factor.price_mul_cash]
  change (C*d.unit f x ι ((⟨x,s⟩:Pose).atBase side) (fun i => _*d.p i) 0).price p+_=_
  rw [unit_zero d h,(⟨x,s⟩:Pose).dist_atBase side,lse_partition d hs,wbIncl_coe,
   base,add_assoc, ← EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero]
 dsimp only
 rw [← e]
 simp only [atTest,Factor.mapCoeff_of,Factor.of_mul_cash]
 constructor
 · rw [← EReal.le_sub_iff_add_le (by simp) (by simp),sub_eq_add_neg, ← EReal.coe_neg]
   refine Factor.price_budget _ _ rfl ?_
   intro i
   simp
   linarith [lo i.2]
 · refine Factor.price_budget _ _ rfl ?_
   intro i
   simp
   linarith [hi i.2]
omit [Finite Λ] in
lemma interpTest (side:Base) {r:ℝ} (hr:r∈Set.Icc (0:ℝ) 1)
  {u v w:Pose} (hw:Pose.Interp r u v w)
  {m n o:d.Row → ℝ} (h : ∀ i,o i=(1-r)*m i+r*n i):
  Factor.Interp r (d.atTest side f u.center u.size m) (d.atTest side f v.center v.size n)
   (d.atTest side f w.center w.size o):=by
 unfold atTest
 apply Factor.Interp.mul
 · apply Factor.Interp.of
   exact (.prod (.leg (hw.atBase hr side) (fun _ => by rw [hw.2]; ring)) (.leg (hw.center hr) h))
 · apply Factor.Interp.cash; rw [hw.2]; ring
omit [Finite Λ] in
lemma interpFactor (side:Base) {r:ℝ} (hr:r∈Set.Icc (0:ℝ) 1)
  {u v w:Pose} (hw:Pose.Interp r u v w):
  Factor.Interp r (d.factor side f u) (d.factor side f v) (d.factor side f w):=
 d.interpTest f side hr hw (fun _ => by rw [hw.2]; ring)
private lemma anti_of_convex (g:ℝ≥0 → EReal)
  (hc : ∀ (u v w:ℝ≥0) (r:ℝ),r∈Set.Icc (0:ℝ) 1 →
   (w:ℝ)=(1-r)*u+r*v → g w ≤ ↑(1-r)*g u+r*g v)
  {a:EReal} {x y:ℝ} (hb : ∀ s,a+x≤g s∧g s≤a+y):Antitone g:=by
 intro u w h
 by_contra! e
 obtain ⟨c,hc1,hc2⟩:=EReal.exists_between_coe_real e
 obtain ⟨d,hd1,hd2⟩:=EReal.exists_between_coe_real hc2
 have ha:a ≤ ↑(c-x):=by
  rw [EReal.coe_sub,EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact (hb u).1.trans hc1.le
 have lo (r:ℝ) (hr:r∈Set.Ioc (0:ℝ) 1):d≤(1-r)*c+r*(c-x+y):=by
  let v:ℝ≥0:=⟨u+((w:ℝ)-u)/r,add_nonneg u.coe_nonneg (div_nonneg (sub_nonneg.mpr h) hr.1.le)⟩
  have he:=hc u v w r ⟨hr.1.le,hr.2⟩ (by
   rw [show (v:ℝ)=u+((w:ℝ)-u)/r from rfl]; field_simp [hr.1.ne']; ring)
  rw [← EReal.coe_le_coe_iff,EReal.coe_add,EReal.coe_mul,EReal.coe_mul,EReal.coe_add]
  exact (hd2.le.trans he).trans (add_le_add
   (mul_le_mul_of_nonneg_left hc1.le (EReal.coe_nonneg.mpr (sub_nonneg.mpr hr.2)))
   (mul_le_mul_of_nonneg_left ((hb v).2.trans (add_le_add ha le_rfl)) (EReal.coe_nonneg.mpr hr.1.le)))
 have cont:Continuous (fun r:ℝ => (1-r)*c+r*(c-x+y)):=by fun_prop
 have:d≤(1-0)*c+0*(c-x+y):=
  ge_of_tendsto (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
   (Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) (fun _ hr => lo _ hr))
 exact (EReal.coe_lt_coe_iff.mp hd1).not_ge (by simpa using this)
include h hs in
lemma price_atTest_anti_impl (m:d.Row → ℝ):
  Antitone (fun s:ℝ≥0 => (C*Factor.mapCoeff ι (d.atTest side f x s m)).price p):=by
 obtain ⟨a,ha⟩:=(Set.finite_range m).bddBelow
 obtain ⟨b,hb⟩:=(Set.finite_range m).bddAbove
 refine anti_of_convex _ ?_ (fun s => d.price_atTest_impl h hs C f x s
  (fun i => ha (Set.mem_range_self _)) (fun i => hb (Set.mem_range_self _)))
 intro u v w r hr hw
 exact (Factor.Interp.mul (.refl _ C)
  ((d.interpTest f side hr (Pose.interpSize x hw) (m:=m) (n:=m) (o:=m) (fun _ => by ring)).mapCoeff ι)
  ).price_le h.realizes hr
end Table.Device
end BSD.H
namespace BSD.H.Factor
open Flat
variable {P K Λ:Type} [Field K] [Finite Λ] {p:TF P K} {A B C D:Factor P K Λ} {c d:ℝ}
def Allow (p:TF P K) (A B:Factor P K Λ) (c:ℝ):Prop:=
 ∀ C,(C*A).price p≤(C*B).price p+c
namespace Allow
lemma refl (p:TF P K) (A:Factor P K Λ):Allow p A A 0:=fun _ => by simp
lemma mono (h:Allow p A B c) (e:c≤d):Allow p A B d:=
 fun X => (h X).trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr e))
lemma here (h:Allow p A B c):A.price p≤B.price p+c:=by simpa using h 1
lemma left (h:Allow p A B c) (C:Factor P K Λ):Allow p (C*A) (C*B) c:=
 fun X => by simpa only [← mul_assoc] using h (X*C)
lemma right (h:Allow p A B c) (C:Factor P K Λ):Allow p (A*C) (B*C) c:=by
 rw [mul_comm A C,mul_comm B C]
 exact h.left C
lemma trans (h:Allow p A B c) (g:Allow p B C d):Allow p A C (c+d):=by
 intro X
 rw [add_comm c d,EReal.coe_add, ← add_assoc]
 exact (h X).trans (add_le_add (g X) le_rfl)
lemma mul (h:Allow p A B c) (g:Allow p C D d):Allow p (A*C) (B*D) (c+d):=
 (h.right _).trans (g.left _)
lemma prod {ι:Type*} {A B:ι → Factor P K Λ} {c:ι → ℝ}
  {s:Finset ι} (h : ∀ i∈s,Allow p (A i) (B i) (c i)):
  Allow p (∏ i∈s,A i) (∏ i∈s,B i) (∑ i∈s,c i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using refl p (1:Factor P K Λ)
 | @insert i s hi ih =>
   rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
   exact (h i (by simp)).mul (ih fun i hi => h i (by simp [hi]))
end Allow
def EqualRate (p:TF P K) (A B:Factor P K Λ):Prop:=
 ∀ C,(C*A).price p=(C*B).price p
namespace EqualRate
lemma refl (p:TF P K) (A:Factor P K Λ):EqualRate p A A:=fun _ => rfl
lemma trans (h:EqualRate p A B) (g:EqualRate p B C):EqualRate p A C:=
 fun X => (h X).trans (g X)
lemma here (h:EqualRate p A B):A.price p=B.price p:=by simpa using h 1
lemma left (h:EqualRate p A B) (C:Factor P K Λ):EqualRate p (C*A) (C*B):=
 fun X => by simpa only [← mul_assoc] using h (X*C)
lemma right (h:EqualRate p A B) (C:Factor P K Λ):EqualRate p (A*C) (B*C):=by
 rw [mul_comm A C,mul_comm B C]
 exact h.left C
lemma mul (h:EqualRate p A B) (g:EqualRate p C D):EqualRate p (A*C) (B*D):=
 (h.right _).trans (g.left _)
end EqualRate
namespace Gauges
variable {I J:Type} {v:LogVal K} {f:I → ℝ} {X:I → J → K}
private def Spans (v:LogVal K) (f:I → ℝ) (X:I → J → K) (r:ℝ) (y:J → K):Prop:=
 ∃ c:I →₀ K,(∀ i,v (c i) ≤ ↑(f i-r))∧Finsupp.linearCombination K X c=y
namespace Spans
variable {r s:ℝ} {y z:J → K}
private lemma self (i:I):Spans v f X (f i) (X i):=by
 classical
 refine ⟨Finsupp.single i 1,fun j => ?_,by simp⟩
 rcases eq_or_ne i j with rfl | h
 · simp
 · simp [h]
private lemma add (h:Spans v f X r y) (g:Spans v f X r z):Spans v f X r (y+z):=by
 obtain ⟨a,ha,rfl⟩:=h
 obtain ⟨b,hb,rfl⟩:=g
 exact ⟨a+b,fun i => (v.map_add_le_max ..).trans (max_le (ha i) (hb i)),map_add ..⟩
private lemma smul (h:Spans v f X r y) (c:K) (hc:v c ≤ ↑(r-s)):
  Spans v f X s (c•y):=by
 obtain ⟨a,ha,rfl⟩:=h
 refine ⟨c•a,fun i => ?_,map_smul ..⟩
 rw [Finsupp.smul_apply,smul_eq_mul,v.map_mul]
 refine (add_le_add hc (ha i)).trans_eq ?_
 rw [← WithBot.coe_add,add_comm,sub_add_sub_cancel]
private lemma neg (h:Spans v f X r y):Spans v f X r (-y):=by
 rw [← neg_one_smul K]
 apply h.smul
 simp only [sub_self,WithBot.coe_zero]
 by_contra! e
 have he:=add_le_add e.le le_rfl (c:=v (-1))
 rw [zero_add, ← v.map_mul,neg_mul_neg,one_mul,v.map_one] at he
 exact e.not_ge he
private lemma sum {s:Finset I} {z:I → J → K} (h : ∀ i∈s,Spans v f X r (z i)):
  Spans v f X r (∑ i∈s,z i):=by
 classical
 induction s using Finset.induction_on with
 | empty => exact ⟨0,fun _ => by simp,by simp⟩
 | @insert i s hi ih =>
   rw [Finset.sum_insert hi]
   exact (h i (by simp)).add (ih fun i hi => h i (by simp [hi]))
end Spans
private lemma allow_spans {X Y:I → Λ×J → K}
  (x:P) (L:Layout P J) (h : ∀ i,Spans p.logVal f X (f i) (Y i)):
  Allow p
   (of ((Layout.leg x f).prod L) (fun l s => Y s.1 (l,s.2)))
   (of ((Layout.leg x f).prod L) (fun l s => X s.1 (l,s.2))) 0:=by
 intro C
 rw [EReal.coe_zero,add_zero,of_swap,of_swap (Layout.leg x f)]
 choose c hc hy using h
 apply price_second p C (fun i k => c k i) (fun i k => hc k i)
 · intro l u k
   refine (c k).support.finite_toSet.subset ?_
   intro i hi
   exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi)
 · intro l u k
   rw [← hy k,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,
    finsum_eq_sum_of_support_subset _ (s:=(c k).support)]
   · simp [mul_comm]
   · exact fun i hi => Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi)
lemma triangular {F:Type} [Field F] {ι:F →+* K} {X Y:Λ → I×J → F}
  {R:I → I → Prop} (hr:WellFounded R)
  (h : ∀ i, ∃ (s:Finset I) (c:I → F),
   (∀ k∈s,R k i∧p.logVal (ι (c k)) ≤ ↑(f k-f i)) ∧
   ∀ l j,Y l (i,j)=X l (i,j) + ∑ k∈s,c k*X l (k,j))
  (x:P) (L:Layout P J):
  EqualRate p
   (mapCoeff ι (of ((Layout.leg x f).prod L) X))
   (mapCoeff ι (of ((Layout.leg x f).prod L) Y)):=by
 choose s c hc hy using h
 let x' i (r:Λ×J):=ι (X r.1 (i,r.2))
 let y' i (r:Λ×J):=ι (Y r.1 (i,r.2))
 have e i:y' i=x' i + ∑ k∈s i,ι (c i k)•x' k:=by
  funext
  simp [x',y',hy,Finset.sum_apply]
 have h1 i:Spans p.logVal f x' (f i) (y' i):=by
  rw [e i]
  exact (Spans.self _).add (Spans.sum fun k hk =>
   (Spans.self k).smul _ (hc i k hk).2)
 have h2 i:Spans p.logVal f y' (f i) (x' i):=by
  induction i using hr.induction with
  | h i ih =>
    rw [(eq_sub_iff_add_eq.mpr (e i).symm),sub_eq_add_neg]
    exact (Spans.self _).add (Spans.sum fun k hk =>
     (ih k (hc i k hk).1).smul _ (hc i k hk).2).neg
 intro C
 rw [mapCoeff_of,mapCoeff_of]
 have a:=allow_spans x L h1 C
 have b:=allow_spans x L h2 C
 rw [EReal.coe_zero,add_zero] at a b
 exact le_antisymm b a
end Gauges
end BSD.H.Factor
end
end CurveBSD
section
open Filter
namespace CurveBSD.BSD.H
open Filter Flat
variable {F:Type} [Field F] [NumberField F] [Places F]
  {I J:Type}
namespace PF
structure Face (G:Format Point I) (a:I → F) where
 N:Type
 [ft:Fintype N]
 [ne:Nonempty N]
 s:Set (N → I)
 [fin:Finite s]
 rect:(Format.pi fun _ => G).Rect s
 head:s
 fixed : ∀ v:I → ℝ,G.ASep v → ∀ j:s, ∑ n,v (j.val n) = ∑ n,v (head.val n)
 nonzero:(∏ n,a (head.val n))≠0
noncomputable instance projection1090L34p1:BsdAux.TypeOf (@Face.ft) := @Face.ft
noncomputable instance projection1090L34p2:BsdAux.TypeOf (@Face.ne) := @Face.ne
noncomputable instance projection1090L34p3:BsdAux.TypeOf (@Face.fin) := @Face.fin
namespace Face
variable {G:Format Point I} {a:I → F} (S:Face G a)
def tensor:Ten Point F:=
 .of ((Format.pi fun _ => G).sub S.rect) (fun j => ∏ n,a (j.val n))
omit [NumberField F] [Places F] in
lemma nz:S.tensor.NZ:=fun e => S.nonzero (congrFun e S.head)
abbrev mass:ℝ:=Fintype.card S.N
omit [NumberField F] [Places F] in
lemma mass_pos:0<S.mass:=by unfold mass; positivity
def total (v:I → ℝ) := ∑ n,v (S.head.val n)
lemma basic {v} (ha:BasicAt v a):S.tensor.BasicAt v:=
 fun j => BasicAt.pi (fun _ => ha) j.val
omit [NumberField F] [Places F] in
lemma upper {p:TF Point F} {L:Layout Point I} (hf:L.fmt=G)
  {x:ℝ} (h:p.price L a≤x):
  p.real S.tensor+S.total L.score≤S.mass*x:=by
 subst G
 rw [← EReal.coe_le_coe_iff,EReal.coe_add]
 rw [← wbIncl_coe (p.real _),p.coe_real S.nz]
 apply (p.sector_le L a S.rect (c:=S.total L.score)
  (fun j hj => (S.fixed _ L.sep ⟨j,hj⟩).ge)).trans
 rw [show S.mass*x=_ from (nsmul_eq_mul (Fintype.card S.N) x).symm,EReal.coe_nsmul]
 exact nsmul_le_nsmul_right h _
end Face
omit [NumberField F] [Places F] in
lemma exists_face (p:TF Point F) (L:Layout Point I) (a:I → F)
  {x:ℝ} (h:(x:EReal)<p.price L a):
  ∃ S:Face L.fmt a,S.mass*x<p.real S.tensor+S.total L.score:=by
 obtain ⟨N,_,_,s,_,hr,i,hf,hn,h⟩:=p.exists_sector L a h
 let S:Face L.fmt a:=⟨N,s,hr,i,fun _ hv j => hf _ hv _ j.2,hn⟩
 use S
 rw [← WithBot.coe_lt_coe,WithBot.coe_add,p.coe_real S.nz]
 exact h
def here (v:FPlace F) (t:Temp) (i:(supply F).Ω v t):TF Point F:=
 ((supply F).loc v t i).pullCoeff (CPlus.embed v)
lemma le_geo (L:Layout Point I) {v:FPlace F} {a:I → F} (ha:BasicAt v a)
  (t:Temp) (i:(supply F).Ω v t):
  (here v t i).price L a≤(supply F).geo.price L a:=by
 by_contra! h
 obtain ⟨x,hx,hx'⟩:=EReal.exists_between_coe_real h
 obtain ⟨S,hS⟩:=exists_face _ L a hx'
 refine (S.upper rfl hx.le).not_gt (hS.trans_le ?_)
 apply add_le_add_left
 rw [← WithBot.coe_le_coe,TF.coe_real _ S.nz,TF.coe_real _ S.nz]
 exact (supply F).loc_le _ _ _ _ (S.basic ha)
structure Total (f:I → ℝ) (b:ℝ):Prop where
 nonneg : ∀ i,0≤f i
 bound : ∀ s:Finset I, ∑ i∈s,f i≤b
namespace Total
variable {f:I → ℝ} {g:J → ℝ} {b c:ℝ}
lemma nonneg_bound (h:Total f b):0≤b:=by simpa using h.bound ∅
lemma finite [Fintype I] (hn : ∀ i,0≤f i) (h : ∑ i,f i≤b):Total f b:=
 ⟨hn,fun s => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
  (fun i _ _ => hn i)).trans h⟩
lemma prod (h:Total f b) (k:Total g c):
  Total (fun r:I×J => f r.1*g r.2) (b*c):=by
 classical
 refine ⟨fun _ => mul_nonneg (h.nonneg _) (k.nonneg _),fun s => ?_⟩
 have hs:s⊆(s.image Prod.fst) ×ˢ (s.image Prod.snd):=
  fun _ ha => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha,Finset.mem_image_of_mem _ ha⟩
 apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
  mul_nonneg (h.nonneg _) (k.nonneg _))).trans
 rw [Finset.sum_product, ← Finset.sum_mul_sum]
 exact mul_le_mul (h.bound _) (k.bound _) (Finset.sum_nonneg fun _ _ => k.nonneg _) h.nonneg_bound
lemma pi {N:Type} [Fintype N] {I:N → Type} {f : ∀ n,I n → ℝ}
  {b:N → ℝ} (h : ∀ n,Total (f n) (b n)):
  Total (fun r : ∀ n,I n => ∏ n,f n (r n)) (∏ n,b n):=by
 classical
 have hn (r : ∀ n,I n):0 ≤ ∏ n,f n (r n):=
  Finset.prod_nonneg fun _ _ => (h _).nonneg _
 refine ⟨hn,fun s => ?_⟩
 let t n:=s.image (fun r => r n)
 have hs:s⊆Fintype.piFinset t:=
  fun _ ha => Fintype.mem_piFinset.mpr fun _ => Finset.mem_image_of_mem _ ha
 apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hn _)).trans
 rw [← Finset.prod_univ_sum]
 exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (h _).nonneg _)
  (fun _ _ => (h _).bound _)
end Total
def Fits (a:I → F) (g:I → IPlace F → ℝ) (b:ℝ):Prop:=
 ∀ σ,Total (fun i => σ.abs (a i)*Real.exp (-g i σ)) b
lemma fit {a:I → F} {g:I → IPlace F → ℝ} {b:ℝ}
  (h : ∀ (σ:IPlace F) (s:Finset I), ∑ i∈s,σ.abs (a i)*Real.exp (-g i σ)≤b):
  Fits a g b:=
 fun σ => ⟨fun _ => mul_nonneg (σ.abs.nonneg _) (Real.exp_pos _).le,h σ⟩
namespace Fits
lemma prod {a:I → F} {g} {a':J → F} {g'} (h:Fits a g 1) (k:Fits a' g' 1):
  Fits (fun r:I×J => a r.1*a' r.2) (fun r => g r.1+g' r.2) 1:=by
 intro σ
 simpa [neg_add,Real.exp_add,mul_assoc,mul_left_comm,mul_comm] using (h σ).prod (k σ)
lemma sum {Λ:Type} [Finite Λ] {a:Λ → I → F} {g}
  (h : ∀ l,Fits (a l) g 1):
  Fits (fun i => ∑ᶠ l,a l i) g (Nat.card Λ):=by
 let:=Fintype.ofFinite Λ
 apply fit
 intro σ s
 calc
  _ ≤ ∑ i∈s, ∑ l,σ.abs (a l i)*Real.exp (-g i σ):=Finset.sum_le_sum fun i _ => by
   rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul]
   exact mul_le_mul_of_nonneg_right (AbsoluteValue.sum_le ..) (Real.exp_pos _).le
  _≤_:=by
   rw [Finset.sum_comm]
   simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s:=Finset.univ)
    (fun l _ => (h l σ).bound s)
lemma pi {N:Type} [Fintype N] {I:N → Type} {a : ∀ n,I n → F}
  {g : ∀ n,I n → IPlace F → ℝ} {b:N → ℝ}
  (h : ∀ n,Fits (a n) (g n) (b n)):
  Fits (fun r : ∀ n,I n => ∏ n,a n (r n)) (fun r => ∑ n,g n (r n)) (∏ n,b n):=by
 intro σ
 simpa [Finset.sum_apply, ← Finset.sum_neg_distrib,Real.exp_sum,Finset.prod_mul_distrib] using
  Total.pi (fun n => h n σ)
end Fits
private lemma archNorm_le [Fintype I] (a:I → F) (σ:IPlace F):
  archNorm σ a ≤ ∑ i,σ.abs (a i):=by
 rw [archNorm_eq]
 apply Real.sqrt_le_iff.mpr
 refine ⟨Finset.sum_nonneg (fun _ _ => σ.abs.nonneg _), ?_⟩
 simp only [sq]
 rw [Finset.sum_mul]
 exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
  (Finset.single_le_sum (fun _ _ => σ.abs.nonneg _) hi) (σ.abs.nonneg _)
lemma Face.height {G:Format Point I} {a:I → F} (S:Face G a)
  {g} {b:ℝ} (hb:0<b) (h:Fits a g b) (hg : ∀ σ,G.ASep (fun i => g i σ)):
  S.tensor.logHeight≤S.total (fun i => arch (g i))+S.mass*Real.log b:=by
 let z := ∑ n,g (S.head.val n)
 rw [show _+_=arch (z+fun _ => S.mass*Real.log b) by
  rw [map_add,arch_const]
  change _=arch (∑ n,_)+_
  rw [map_sum]; rfl]
 apply logHeight_le S.nz
 let:=Fintype.ofFinite S.s
 intro σ
 have hpow:=(Fits.pi (fun _:S.N => h) σ).bound S.s.toFinset
 rw [Finset.prod_const,Finset.card_univ] at hpow
 have hh:(∑ j:S.s,σ.abs (∏ n,a (j.val n)))*Real.exp (-z σ)≤b^Fintype.card S.N:=by
  rw [Finset.sum_mul]
  refine le_trans (le_of_eq (Finset.sum_bij (fun j _ => j.val)
   (fun j _ => Set.mem_toFinset.mpr j.2) (fun _ _ _ _ h => Subtype.ext h)
   (fun r hr => ⟨⟨r,Set.mem_toFinset.mp hr⟩,Finset.mem_univ _,rfl⟩)
   (fun j _ => ?_))) hpow
  dsimp only [z]
  rw [Finset.sum_apply,Finset.sum_apply,S.fixed _ (hg σ) j]
 rw [Pi.add_apply,Real.exp_add,Face.mass,Real.exp_nat_mul,Real.exp_log hb]
 rw [Real.exp_neg, ← div_eq_mul_inv,div_le_iff₀' (Real.exp_pos _)] at hh
 exact (archNorm_le (fun j:S.s => ∏ n,a (j.val n)) σ).trans hh
lemma array (t:Temp) (s:Finset (FPlace F))
  {L L':Layout Point I} {a:I → F}
  (ha:GoodOutside s a)
  {x:ℝ} {y : ∀ v,(supply F).Ω v t → ℝ}
  (hy : ∀ v,Dom (y v))
  (hx:x≤(supply F).geo.price L a)
  (hl : ∀ v i,(here v t i).price L a≤y v i)
  {g} {b:ℝ} (hb:0<b) (h:Fits a g b) (hg : ∀ σ,L.fmt.ASep (fun i => g i σ))
  {r B:ℝ} (hr:0<r)
  (hf:L'.fmt=L.fmt)
  (hs : ∀ i,L'.score i=L.score i+r*(arch (g i)/(t:ℝ)))
  (hbnd:(supply F).geo.price L' a ≤ ↑(x+r*B)):
  ∑ v∈s,wf v*(x-(supply F).mean v t (y v))≤B+Real.log b/t:=by
 have weak (u:ℝ) (hu:u<x):
   ∑ v∈s,wf v*(u-(supply F).mean v t (y v)) ≤
    (x-u)/r+(B+Real.log b/t):=by
  obtain ⟨S,hS⟩:=exists_face _ _ _ ((EReal.coe_lt_coe_iff.mpr hu).trans_le hx)
  apply le_of_mul_le_mul_left _ S.mass_pos
  apply le_trans _ (le_trans ((supply F).formula t S.tensor S.nz s
   (fun v hv => S.basic (ha v hv))) ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (wf_pos v).le
    have hm:=((supply F).mean v t).mono
     (((supply F).loc_dom v t (S.tensor.mapCoeff _)).add (Dom.const (S.total L.score)))
     ((hy v).smul S.mass) (fun i => S.upper rfl (hl v i))
    rw [map_add,map_smul,Mean.const,smul_eq_mul] at hm
    linarith only [hm,hS]
  · apply (div_le_div_of_nonneg_right (S.height hb h hg) (by positivity)).trans
    have hle:=S.upper hf hbnd
    let z:=S.total (fun i => arch (g i))
    have he:S.total L'.score=S.total L.score+r*(z/t):=by
     simp [Face.total,z,hs,Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    rw [he, ← add_assoc] at hle
    have:z/(t:ℝ)≤S.mass*((x-u)/r+B):=by
     apply le_of_mul_le_mul_left _ hr
     rw [mul_left_comm r S.mass,mul_add r,mul_div_cancel₀ _ hr.ne']
     linarith only [hle,hS]
    rw [add_div, ← add_assoc,mul_add, ← mul_div_assoc]
    exact add_le_add this le_rfl
 let M v:=(supply F).mean v t (y v)
 have h1:Continuous (fun u => ∑ v∈s,wf v*(u-M v)):=by fun_prop
 have h2:Continuous (fun u => (x-u)/r+(B+Real.log b/t)):=by fun_prop
 simpa using le_of_tendsto_of_tendsto
  (h1.continuousWithinAt (x:=x) (s:=Set.Iio x))
  h2.continuousWithinAt (Filter.eventually_of_mem self_mem_nhdsWithin weak)
end PF
variable {Λ:Type}
namespace Factor
def At (v:FPlace F) (A:Factor Point F Λ):Prop:=
 ∃ (I:Type) (L:Layout Point I) (a:Λ → I → F),A=of L a ∧ ∀ l,BasicAt v (a l)
namespace At
variable {v:FPlace F}
lemma mul {A B:Factor Point F Λ} (h:At v A) (k:At v B):At v (A*B):=by
 obtain ⟨_,_,_,rfl,ha⟩:=h
 obtain ⟨_,_,_,rfl,hb⟩:=k
 exact ⟨_,_,_,of_mul ..,fun l => BasicAt.prod (ha l) (hb l)⟩
lemma one:At v (1:Factor Point F Λ):=
 ⟨_,_,_,one_def,fun _ _ => by simp⟩
lemma cash (x:ℝ):At v (Factor.cash x:Factor Point F Λ):=
 ⟨_,_,_,rfl,fun _ _ => by simp⟩
lemma prod {ι:Type*} {f:ι → Factor Point F Λ} (h : ∀ i,At v (f i)) (s:Finset ι):
  At v (∏ i∈s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using one
 | @insert i s hi ih => simpa [hi] using (h i).mul ih
lemma record (f:Λ → I) (x:Point):At v (Factor.record x f:Factor Point F Λ):=by
 classical
 exact ⟨_,_,_,record_def ..,fun _ _ => by split <;> simp⟩
end At
end Factor
variable {v:FPlace F}
lemma BasicAt.sum [Finite Λ] {a:Λ → I → F} (h : ∀ l,BasicAt v (a l)):
  BasicAt v (fun i => ∑ᶠ l,a l i):=by
 intro i
 let:=Fintype.ofFinite Λ
 simp only [finsum_eq_sum_of_fintype]
 classical
 generalize (Finset.univ:Finset Λ)=s
 induction s using Finset.induction_on with
 | empty => simp
 | @insert l s hl ih =>
   rw [Finset.sum_insert hl]
   exact (v.isNonarchimedean_abs ..).trans (max_le (h l i) ih)
lemma Factor.At.le_geo [Finite Λ] {A:Factor Point F Λ} (h:A.At v)
  (t:Temp) (i:(supply F).Ω v t):
  (Factor.mapCoeff (CPlus.embed v) A).price ((supply F).loc v t i)≤A.price (supply F).geo:=by
 obtain ⟨_,_,_,rfl,h⟩:=h
 rw [price_mapCoeff,price_of,price_of]
 exact PF.le_geo _ (BasicAt.sum h) t i
open Polynomial in
lemma Band.entry_le {x:F} (hx:v.abs x≤1) (r:ℕ×ℕ):
  v.abs (Band.entry x r)≤1:=by
 rcases r with ⟨m,n⟩
 dsimp only [Band.entry]
 induction m generalizing n with
 | zero => simp [coeff_one]; split <;> simp
 | succ m ih =>
   rw [pow_succ,mul_add,coeff_add,coeff_mul_C]
   apply (v.isNonarchimedean_abs ..).trans
   refine max_le ?_ (by rw [map_mul]; exact le_trans (mul_le_of_le_one_left (v.abs.nonneg _) (ih n)) hx)
   cases n with
   | zero => simp
   | succ n => rw [coeff_mul_X]; exact ih n
lemma Obs.integral (v:FPlace F) (o:Obs F Λ) (t:Temp):
  Factor.At v (o.factor t):=by
 rcases o with ⟨⟨A,f,s|d⟩,u⟩
 · unfold Obs.factor Scheme.factor
   refine .mul (.record ..) (.prod (fun i => ?_) _)
   exact .mul ⟨_,_,_,rfl,fun _ r => Band.entry_le (s.integral i _ v) r⟩ (.cash _)
 · exact .mul ⟨_,_,_,rfl,fun _ _ => (d.data t).integral _ _ _ v⟩ (.cash _)
lemma Config.integral (v:FPlace F) (W:Config F Λ) (t:Temp):
  Factor.At v (W.factor t):=by
 unfold Config.factor
 induction W using Multiset.induction_on with
 | empty => simpa using Factor.At.one
 | cons o W ih => simpa using (o.integral v t).mul ih
end CurveBSD.BSD.H
end
namespace CurveBSD.BSD.H
open MeasureTheory
open scoped NNReal RealInnerProductSpace
variable {K L Λ:Type} [Field K] [Field L]
def Axis.track (e:Axis) (x:Point) (r:ℝ):Point:=
 Space.map (· + r•e.val) x
@[simp] lemma Axis.track_zero (e:Axis) (x:Point):e.track x 0=x:=
 Space.ext (by simp [track]) rfl
lemma Axis.track_add (e:Axis) (x:Point) (r s:ℝ):
  e.track x (r+s)=e.track (e.track x r) s:=
 Space.ext (by simp [track,add_smul,add_assoc]) rfl
def Axis.ray (e:Axis):ℝ →ₗᵢ[ℝ] Plane:=
 rayIso (show ‖Base.plane e.val‖ = 1 from (Base.plane.norm_map _).trans e.property)
lemma Axis.adj_ray (e:Axis) (q:Plane):adj e.ray q=horizontal e q:=
 (adj_rayIso ..).trans (horizontal_apply ..).symm
lemma Axis.track_place (e:Axis) (P:Page) (u:Plane) (r:ℝ):
  e.track (P.place u) r=P.place (u+e.ray r):=by
 change _=P.place (u+r•Base.plane _)
 rw [← map_smul,Pages.place_add_ofBase]
 rfl
lemma Axis.track_isometry (e:Axis) (x:Point):Isometry (e.track x):=by
 obtain ⟨P,⟨u,rfl⟩,_⟩:=Pages.two x x
 apply Isometry.of_dist_eq
 intro a b
 rw [track_place,track_place,Pages.dist_place,dist_add_left,e.ray.dist_map]
namespace Band
variable (b:Band) (s:ℝ≥0)
def tent (r:ℝ):=min (r-b.a) (b.b-r)
lemma continuous_tent:Continuous b.tent:=by unfold tent; fun_prop
@[simp] lemma tent_pos (r:ℝ):0<b.tent r ↔ r∈b.range:=by simp [tent,range]
@[simp] lemma tent_zero:b.tent 0 = -b.a:=by
 unfold tent
 rw [zero_sub,sub_zero,min_eq_left]
 linarith [b.pos,b.pos_b]
lemma tent_grow {x:ℝ} (hx:x∈b.interval) (r:ℝ):
  (b.grow x).tent r=b.tent r+x:=by
 rw [tent,tent,b.grow_a hx,b.grow_b hx, ← min_add_add_right]
 congr 1 <;> ring
def lineMask:Mask ℝ Unit:=
 .tent (s, -(s:ℝ)*b.a) (-(s:ℝ),(s:ℝ)*b.b)
lemma lineMask_proper:(b.lineMask s).Proper:=by
 rw [lineMask,Mask.tent_proper]
 rcases eq_or_ne s 0 with rfl | h
 · right; simp
 · left
   have h0:0<(s:ℝ):=by positivity
   exact lt_trans (mul_neg_of_neg_of_pos (neg_neg_of_pos h0) b.pos) (mul_pos h0 b.pos_b)
lemma lineMask_profile (r:ℝ):
  (b.lineMask s).profile r=s*b.tent r:=by
 rw [lineMask,Mask.tent_profile,tent,mul_min_of_nonneg _ _ s.coe_nonneg]
 simp only [Pair.eval,Real.inner_apply]
 congr 1 <;> ring
lemma lineMask_beta (r:ℝ):
  (b.lineMask s).beta r=s*max (2*r-(b.a+b.b)) 0:=by
 rw [lineMask,Mask.tent_beta,posPart_def,mul_max_of_nonneg _ _ s.coe_nonneg,mul_zero]
 simp only [Pair.eval,Real.inner_apply]
 congr 1
 ring
lemma lineMask_base (t:Temp):(b.lineMask s).base t=s*b.base t:=by
 simp [base,Mask.base,lineMask_beta,integral_const_mul]
variable (e:Axis) (z:Λ → K)
lemma factor_eq_lineMask (p:Pose) (t:Temp):
  b.factor e z p t=(b.lineMask p.size).fac t (e.track p.center) z:=by
 rw [Mask.fac,lineMask_base,lineMask,Mask.raw_tent]
 simp only [factor,layout,Axis.track,Pose.atBase,neg_smul,smul_neg,neg_mul]
 rfl
lemma mapCoeff_factor (f:K →+* L) (p:Pose) (t:Temp):
  Factor.mapCoeff f (b.factor e z p t)=b.factor e (f∘z) p t:=by
 rw [factor_eq_lineMask,factor_eq_lineMask,Mask.mapCoeff_fac]
 rfl
def mask:Mask Plane Unit:=(b.lineMask s).map (Pair.mapX e.ray)
lemma mask_proper:(b.mask s e).Proper:=(b.lineMask_proper s).mapX _
lemma mask_profile (q:Plane):
  (b.mask s e).profile q=s*b.tent (horizontal e q):=by
 rw [mask,Mask.profile_mapX,Axis.adj_ray,lineMask_profile]
lemma factor_eq_mask (P:Page) (t:Temp):
  b.factor e z ⟨0,s⟩ t=(b.mask s e).fac t P.place z:=by
 have tr:e.track 0=fun r => P.place (e.ray r):=by
  funext r
  simpa using e.track_place P 0 r
 rw [factor_eq_lineMask,mask,Mask.fac_mapX (hp:=b.lineMask_proper s) (ht:=by positivity)]
 simp only [tr]
end Band
lemma Sensor.mapCoeff_factor {F:Type} [Field F] [NumberField F] [Places F] {A:Type}
  (d:Sensor F A) (f:F →+* K) (a:Λ → A) (s:ℝ≥0) (t:Temp) (P:Page):
  Factor.mapCoeff f (d.factor a ⟨0,s⟩ t) =
   Factor.record 0 a *
   ∏ i,((d.band i).mask s d.axis).fac t P.place (fun l => f (d.z i (a l))):=by
 simp only [factor,map_mul,map_prod,Factor.mapCoeff_record,Band.mapCoeff_factor]
 simp_rw [Band.factor_eq_mask (P:=P)]
 rfl
end CurveBSD.BSD.H
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' Λ'' A:Type}
namespace Pose
@[simp] lemma atBase_zero (p:Pose):p.atBase 0=p.center:=by
 simp [atBase,show Space.map (fun x => x) p.center=_ from Space.map_id _]
@[simp] lemma atBase_shift (p:Pose) (x d:Base):
  (p.shift x).atBase d=Space.map (· + x) (p.atBase d):=
 Space.ext (add_right_comm ..) rfl
@[simp] lemma shift_zero (p:Pose):p.shift 0=p:=by
 refine Pose.ext (Space.ext ?_ ?_) ?_ <;> simp [shift]
lemma shift_add (p:Pose) (x y:Base):p.shift (x+y)=(p.shift x).shift y:=by
 refine Pose.ext (Space.ext ?_ ?_) ?_ <;> simp [shift,add_assoc]
end Pose
namespace Obs
@[simp] lemma pull_record (p:Λ' → Λ) (f:Λ → A) (x:Point):
  pull p (record x f)=(record x (f∘p):Obs F Λ'):=rfl
@[simp] lemma pull_id (o:Obs F Λ):pull id o=o:=rfl
@[simp] lemma pull_pull (o:Obs F Λ) (p:Λ' → Λ) (q:Λ'' → Λ'):
  pull q (pull p o)=pull (p∘q) o:=rfl
lemma pull_shift (o:Obs F Λ) (p:Λ' → Λ) (x:Base):
  pull p (o.shift x)=(pull p o).shift x:=rfl
@[simp] lemma shift_record (x:Base) (y:Point) (f:Λ → A):
  shift x (record y f)=(record (Space.map (· + x) y) f:Obs F Λ):=rfl
@[simp] lemma shift_zero (o:Obs F Λ):shift 0 o=o:=by simp [shift]
lemma shift_add (o:Obs F Λ) (x y:Base):o.shift (x+y)=(o.shift x).shift y:=by
 simp [shift,Pose.shift_add]
end Obs
@[simp] lemma Look.recorded_pull (k:Look F Λ) (p:Λ' → Λ):
  (k.pull p).recorded ↔ k.recorded:=by
 rcases k with ⟨_,_,_|_⟩ <;> exact Iff.rfl
namespace Config
lemma pull_def (p:Λ' → Λ) (W:Config F Λ):pull p W=W.map (Obs.pull p):=rfl
@[simp] lemma pull_zero (p:Λ' → Λ):pull p (0:Config F Λ)=0:=rfl
@[simp] lemma pull_cons (p:Λ' → Λ) (o:Obs F Λ) (W:Config F Λ):
  pull p (o ::ₘ W)=o.pull p ::ₘ pull p W:=Multiset.map_cons ..
@[simp] lemma pull_singleton (p:Λ' → Λ) (o:Obs F Λ):
  pull p {o}={o.pull p}:=rfl
@[simp] lemma pull_add_config (p:Λ' → Λ) (W V:Config F Λ):
  pull p (W+V)=pull p W+pull p V:=Multiset.map_add ..
lemma pull_sum {ι:Type*} (p:Λ' → Λ) (s:Finset ι) (f:ι → Config F Λ):
  pull p (∑ i∈s,f i) = ∑ i∈s,pull p (f i):=by
 classical
 induction s using Finset.induction_on <;> simp [*]
@[simp] lemma shift_zero_config (x:Base):shift x (0:Config F Λ)=0:=rfl
@[simp] lemma shift_cons (x:Base) (o:Obs F Λ) (W:Config F Λ):
  shift x (o ::ₘ W)=o.shift x ::ₘ shift x W:=Multiset.map_cons ..
@[simp] lemma shift_singleton (x:Base) (o:Obs F Λ):
  shift x {o}={o.shift x}:=rfl
@[simp] lemma shift_add_config (x:Base) (W V:Config F Λ):
  shift x (W+V)=shift x W+shift x V:=Multiset.map_add ..
@[simp] lemma pull_id (W:Config F Λ):W.pull id=W:=by
 induction W using Multiset.induction_on <;> simp [*]
@[simp] lemma pull_pull (W:Config F Λ) (p:Λ' → Λ) (q:Λ'' → Λ'):
  (W.pull p).pull q=W.pull (p∘q):=by
 induction W using Multiset.induction_on <;> simp [*]
lemma pull_shift (W:Config F Λ) (p:Λ' → Λ) (x:Base):
  (W.shift x).pull p=(W.pull p).shift x:=by
 induction W using Multiset.induction_on <;> simp [*, Obs.pull_shift]
@[simp] lemma shift_zero (W:Config F Λ):W.shift 0=W:=by
 induction W using Multiset.induction_on <;> simp [*]
lemma shift_add (W:Config F Λ) (x y:Base):W.shift (x+y)=(W.shift x).shift y:=by
 induction W using Multiset.induction_on <;> simp [*, Obs.shift_add]
variable {W V:Config F Λ} {x:Point} {f:Λ → A}
lemma Holds.subset (h:W.Holds x f) (e:W⊆V):V.Holds x f:=
 fun _ _ hh => h _ _ fun o bit => hh o (e bit)
lemma Holds.mono (h:W.Holds x f) (e:W≤V):V.Holds x f:=
 h.subset (Multiset.subset_of_le e)
lemma Holds.cons (h:W.Holds x f) (o:Obs F Λ):Holds (o ::ₘ W) x f:=
 h.mono (Multiset.le_cons_self ..)
lemma holds_of_mem {o:Obs F Λ} (ho:o∈W) (hr:o.1.recorded):
  W.Holds o.2.center o.1.sym:=
 fun _ _ h => h o ho hr rfl
lemma holds_record (ho:Obs.record x f∈W):W.Holds x f:=
 holds_of_mem ho trivial
lemma Holds.pull (h:W.Holds x f) (p:Λ' → Λ):(W.pull p).Holds x (f∘p):=
 fun _ _ g => h _ _ fun o ho hr e =>
  g (o.pull p) (Multiset.mem_map.mpr ⟨o,ho,rfl⟩) ((o.1.recorded_pull p).mpr hr) e
lemma Holds.shift (h:W.Holds x f) (b:Base):
  (W.shift b).Holds (Space.map (· + b) x) f:=
 fun _ _ g => h _ _ fun o ho hr e =>
  g (o.shift b) (Multiset.mem_map.mpr ⟨o,ho,rfl⟩) hr (congrArg (Space.map (· + b)) e)
end Config
@[simp] lemma Sensor.factor_bare (p:Pose) (f:Λ → A) (t:Temp):
  Sensor.factor (F:=F) .bare f p t=Factor.record p.center f:=by
 have:IsEmpty (Sensor.bare:Sensor F A).I:=inferInstanceAs (IsEmpty Empty)
 simp [Sensor.factor]
lemma Obs.factor_bare (p:Pose) (f:Λ → A) (t:Temp):
  Obs.factor (F:=F) (.record f,p) t=Factor.record p.center f:=Sensor.factor_bare ..
@[simp] lemma Obs.factor_record (x:Point) (f:Λ → A) (t:Temp):
  Obs.factor (F:=F) (.record x f) t=Factor.record x f:=Obs.factor_bare ..
lemma Obs.factor_pull (o:Obs F Λ) (f:Λ' → Λ) (t:Temp):
  (o.pull f).factor t=Factor.pull f (o.factor t):=by
 rcases o with ⟨⟨A,g,_|_⟩,p⟩ <;>
  simp [factor,pull,Look.pull,Scheme.factor,Sensor.factor,Band.factor,Table.Device.factor,
   Function.comp_def]
lemma Obs.factor_shift (o:Obs F Λ) (x:Base) (t:Temp):
  (o.shift x).factor t=Factor.map (Space.map (· + x)) (o.factor t):=by
 have size (p:Pose):(p.shift x).size=p.size:=rfl
 have center (p:Pose):(p.shift x).center=Space.map (· + x) p.center:=rfl
 rcases o with ⟨⟨A,g,_|_⟩,p⟩ <;>
  simp [factor,shift,Scheme.factor,Sensor.factor,Band.factor,Table.Device.factor,
   Band.layout,Table.Device.layout,size,center]
lemma Obs.holds (o:Obs F Λ) (h:o.1.recorded) (t:Temp):
  (o.factor t).Holds o.2.center o.1.sym:=by
 rcases o with ⟨⟨A,g,_|_⟩,p⟩
 · exact (Factor.holds_record p.center g).mul _
 · cases h
namespace Config
variable (W V:Config F Λ)
@[simp] lemma factor_zero (t:Temp):factor (0:Config F Λ) t=1:=by simp [factor]
@[simp] lemma factor_cons (o:Obs F Λ) (t:Temp):
  factor (o ::ₘ W) t=o.factor t*W.factor t:=by simp [factor]
@[simp] lemma factor_singleton (o:Obs F Λ) (t:Temp):
  factor {o} t=o.factor t:=by simp [factor]
@[simp] lemma factor_add (t:Temp):
  factor (W+V) t=W.factor t*V.factor t:=by simp [factor]
lemma factor_pull (p:Λ' → Λ) (t:Temp):
  (W.pull p).factor t=Factor.pull p (W.factor t):=by
 induction W using Multiset.induction_on <;> simp [*, Obs.factor_pull]
lemma factor_shift (x:Base) (t:Temp):
  (W.shift x).factor t=Factor.map (Space.map (· + x)) (W.factor t):=by
 induction W using Multiset.induction_on <;> simp [*, Obs.factor_shift]
lemma loc_pull (p:Λ' → Λ) (v:FPlace F) (t:Temp):
  (W.pull p).loc v t=Factor.pull p (W.loc v t):=by
 simp [loc,factor_pull,Factor.mapCoeff_pull]
lemma loc_shift (x:Base) (v:FPlace F) (t:Temp):
  (W.shift x).loc v t=Factor.map (Space.map (· + x)) (W.loc v t):=by
 simp [loc,factor_shift,Factor.mapCoeff_map]
variable {W V}
lemma factor_dvd (h:W≤V) (t:Temp):W.factor t∣V.factor t:=by
 obtain ⟨Z,rfl⟩:=exists_add_of_le h
 simp
lemma loc_dvd (h:W≤V) (v:FPlace F) (t:Temp):W.loc v t∣V.loc v t:=
 map_dvd _ (factor_dvd h t)
lemma Holds.factor {x:Point} {f:Λ → A} (h:W.Holds x f) (t:Temp):
  (W.factor t).Holds x f:=by
 intro l l' b
 refine h _ _ fun o ho hr e => ?_
 subst x
 have:o.factor t∣W.factor t:=by
  obtain ⟨_,rfl⟩:=Multiset.exists_cons_of_mem ho
  simp
 exact ((o.holds hr t).dvd this) b
lemma Holds.loc {x:Point} {f:Λ → A} (h:W.Holds x f) (v:FPlace F) (t:Temp):
  (W.loc v t).Holds x f:=
 (h.factor t).mapCoeff _
end Config
section markSum
variable {α β γ:Type*} [AddCommMonoid β]
lemma markSum_eq [DecidableEq α] (s:Multiset α) (f:α → Multiset α → β):
  markSum s f=(s.map fun a => f a (s.erase a)).sum:=by
 classical
 unfold markSum
 congr!
@[simp] lemma markSum_zero (f:α → Multiset α → β):markSum 0 f=0:=by simp [markSum]
lemma markSum_congr (s:Multiset α) {f g:α → Multiset α → β}
  (h : ∀ a t,a ::ₘ t=s → f a t=g a t):
  markSum s f=markSum s g:=by
 classical
 unfold markSum
 exact congrArg Multiset.sum (Multiset.map_congr rfl fun a ha => h a _ (Multiset.cons_erase ha))
lemma markSum_add (s u:Multiset α) (f:α → Multiset α → β):
  markSum (s+u) f=markSum s (fun a t => f a (t+u)) +
   markSum u (fun a t => f a (s+t)):=by
 classical
 unfold markSum
 rw [Multiset.map_add,Multiset.sum_add]
 congr 1 <;> exact congrArg Multiset.sum (Multiset.map_congr rfl fun a ha => by
  obtain ⟨_,rfl⟩:=Multiset.exists_cons_of_mem ha
  simp)
@[simp] lemma markSum_singleton (a:α) (f:α → Multiset α → β):
  markSum {a} f=f a 0:=by simp [markSum]
lemma markSum_cons (a:α) (s:Multiset α) (f:α → Multiset α → β):
  markSum (a ::ₘ s) f=f a s+markSum s (fun b t => f b (a ::ₘ t)):=by
 simpa using markSum_add ({a}:Multiset α) s f
lemma markSum_map (s:Multiset α) (p:α → γ) (f:γ → Multiset γ → β):
  markSum (s.map p) f=markSum s (fun a t => f (p a) (t.map p)):=by
 induction s using Multiset.induction_on generalizing f <;>
  simp [markSum_cons, *]
end markSum
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open MeasureTheory Filter Flat
open scoped NNReal
variable {K Λ:Type} [Field K] [Finite Λ]
lemma Factor.Allow.shared {P:Type} {p:TF P K} (C:Factor P K Λ)
  {ι:Type*} {A B:ι → Factor P K Λ} {c:ι → ℝ} {s:Finset ι}
  (h : ∀ i∈s,Allow p (C*A i) (C*B i) (c i)):
  Allow p (C * ∏ i∈s,A i) (C * ∏ i∈s,B i) (∑ i∈s,c i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using Factor.Allow.refl p C
 | @insert i s hi ih =>
   rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,
    ← mul_assoc]
   apply ((h i (by simp)).right _).trans
   rw [mul_assoc,mul_left_comm C,mul_left_comm C]
   exact (ih fun i hi => h i (by simp [hi])).left _
namespace Band
variable {p:TF Point K} (hp:p.Realizes)
  (e:Axis) (t:Temp) {z:Λ → K} (hz : ∀ l,p.logVal (z l)≤0)
include hp
lemma allow_insert (b:Band) (z:Λ → K) (u:Pose):
  Factor.Allow p 1 (b.factor e z u t) 0:=by
 intro C
 rw [mul_one,EReal.coe_zero,add_zero,factor_eq_lineMask]
 exact Mask.le_price_fac hp (by positivity) (e.track_isometry _) (b.lineMask_proper _) C z
omit hp [Finite Λ] in
private lemma viaHold (x:Point) (d:ℝ)
  (hz : ∀ l,p.logVal (z l)≤0)
  {C:Factor Point K Λ} (hC:C.Holds (e.track x d) z):
  Mask.Avail p t (e.track x) C z (fun r => d*r):=by
 have hφ:(fun r => d*r)=Pair.eval (d,0):=by ext; simp [Pair.eval,mul_comm]
 rw [hφ]
 exact .held _ hC (fun _ => by simpa using hz _)
include hz
lemma allow_add (b:Band) (u:Pose)
  {C:Factor Point K Λ} (hC:C.Holds u.center z):
  Factor.Allow p (C*b.factor e z u t) C (u.size*(b.mass*b.b)):=by
 intro D
 rw [← mul_assoc,factor_eq_lineMask]
 let g:ℝ → ℝ:=(Set.Ioc b.a b.b).indicator (fun _ => u.size*b.b)
 have hnn (r:ℝ):0≤g r:=Set.indicator_nonneg
  (fun _ _ => mul_nonneg u.size.coe_nonneg b.pos_b.le) _
 have hi:Integrable g Lam:=
  (integrable_indicator_iff measurableSet_Ioc).mpr (b.lam_int continuous_const)
 apply (Mask.price_fac_le hp (by positivity) (e.track_isometry _) (b.lineMask_proper _)
  (integrable_nu t hi) [fun r => 0*r] ?_ ?_).trans
 · apply add_le_add le_rfl
   rw [EReal.coe_le_coe_iff]
   refine (integral_mono_measure (nu_real_le _) (Eventually.of_forall hnn) hi).trans_eq ?_
   dsimp only [g]
   rw [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,lam_mass]
   ring
 · simp only [List.mem_singleton]
   rintro _ rfl
   apply viaHold e t _ 0 hz
   rw [e.track_zero]
   exact hC.dvd (dvd_mul_left ..)
 · filter_upwards with r
   refine ⟨hnn _,_,List.mem_singleton.mpr rfl, ?_⟩
   rw [zero_mul,sub_nonpos,lineMask_profile]
   by_cases h:0<b.tent r
   · have hr:=(tent_pos ..).mp h
     rw [show g r=_ from Set.indicator_of_mem (Set.Ioo_subset_Ioc_self hr) _]
     apply mul_le_mul_of_nonneg_left _ u.size.coe_nonneg
     exact (min_le_left ..).trans ((sub_le_self r b.pos.le).trans hr.2.le)
   · exact (mul_nonpos_of_nonneg_of_nonpos u.size.coe_nonneg (not_lt.mp h)).trans (hnn _)
private lemma change (a b:Band) (x:Point) (s:ℝ≥0) (d:ℝ)
  {C:Factor Point K Λ} (hC:C.Holds (e.track x d) z)
  {g:ℝ → ℝ} (hi:Integrable g (nu t)) (hn : ∀ r,0≤g r)
  (hg : ∀ r,0<a.tent r → d*r+s*(a.tent r-b.tent r)≤g r):
  Factor.Allow p (C*a.factor e z ⟨e.track x d,s⟩ t) (C*b.factor e z ⟨x,s⟩ t)
   (∫ r,g r ∂nu t):=by
 intro D
 rw [← mul_assoc, ← mul_assoc D]
 have ha:=allow_insert hp e t b z ⟨x,s⟩ (D*C*a.factor e z ⟨e.track x d,s⟩ t)
 rw [mul_one,EReal.coe_zero,add_zero,mul_right_comm (D*C)] at ha
 apply ha.trans
 rw [factor_eq_lineMask,factor_eq_lineMask]
 have et:e.track (e.track x d)=(fun r => e.track x (r+d)):=
  funext fun r => by rw [add_comm,e.track_add]
 dsimp only
 rw [et, ← Mask.fac_shift]
 apply Mask.price_fac_le (M:= (a.lineMask s).shift d) hp (by positivity) (e.track_isometry x)
  ((a.lineMask_proper s).mapX _) hi
  [fun r => d*r,(b.lineMask s).profile]
 · simp only [List.mem_cons,List.not_mem_nil,or_false]
   rintro _ (rfl|rfl)
   · apply viaHold e t x d hz
     exact hC.dvd (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
   · exact .mask (b.lineMask_proper _) (dvd_mul_left ..)
 · filter_upwards with r
   refine ⟨hn _,?_⟩
   rw [Mask.profile_shift,lineMask_profile,Real.inner_apply]
   by_cases h:0<a.tent r
   · refine ⟨(b.lineMask s).profile,by simp,?_⟩
     rw [lineMask_profile]
     linarith only [hg _ h]
   · refine ⟨fun r => d*r,List.mem_cons_self,?_⟩
     linarith only [mul_nonpos_of_nonneg_of_nonpos s.coe_nonneg (not_lt.mp h),hn r]
lemma allow_shift (b:Band) (x:Point) (s:ℝ≥0)
  {C:Factor Point K Λ} (hC:C.Holds (e.track x 1) z)
  (hs:0<s) {w:ℝ} (hw:0≤w) (h : -w/(s:ℝ)∈b.interval):
  Factor.Allow p
   (C*(b.grow (-w/(s:ℝ))).factor e z ⟨e.track x 1,s⟩ t)
   (C*b.factor e z ⟨x,s⟩ t) (b.spread w):=by
 let g:ℝ → ℝ:=(Set.Ioc b.a b.b).indicator (fun r => max (r-w) 0)
 have hi:Integrable g Lam:=
  (integrable_indicator_iff measurableSet_Ioc).mpr (b.lam_int (by fun_prop))
 have hn r:0≤g r:=Set.indicator_nonneg (fun _ _ => le_max_right ..) _
 apply (change hp e t hz _ _ _ _ _ hC (integrable_nu t hi) hn ?_).mono
 · exact (integral_mono_measure (nu_real_le _) (Eventually.of_forall hn) hi).trans_eq
    (integral_indicator measurableSet_Ioc)
 · intro r
   rw [tent_grow b h]
   intro hr
   have h0:0<b.tent r:=hr.trans_le (add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) s.coe_nonneg))
   have hc:(s:ℝ)≠0:=by positivity
   dsimp only [g]
   rw [add_sub_cancel_left,mul_div_cancel₀ _ hc,Set.indicator_of_mem
    (Set.Ioo_subset_Ioc_self ((tent_pos ..).mp h0)),one_mul]
   rw [← sub_eq_add_neg]
   exact le_max_left ..
private lemma change_here (a b:Band) (u:Pose)
  {C:Factor Point K Λ} (hC:C.Holds u.center z)
  {g:ℝ → ℝ} (hi:Integrable g (nu t)) (hn : ∀ r,0≤g r)
  (hg : ∀ r,0<a.tent r → a.tent r-b.tent r≤g r)
  {w} (hw:(∫ r,g r ∂nu t)≤w):
  Factor.Allow p (C*a.factor e z u t) (C*b.factor e z u t) (u.size*w):=by
 have h:=change hp e t hz a b u.center u.size 0 (C:=C) (by simpa)
  (hi.const_mul u.size) (fun _ => mul_nonneg u.size.coe_nonneg (hn _)) (fun r hr => by
   rw [zero_mul,zero_add]
   exact mul_le_mul_of_nonneg_left (hg _ hr) u.size.coe_nonneg)
 rw [e.track_zero,integral_const_mul] at h
 exact h.mono (mul_le_mul_of_nonneg_left hw u.size.coe_nonneg)
lemma allow_tent (a b:Band) (u:Pose)
  {C:Factor Point K Λ} (hC:C.Holds u.center z)
  {w:ℝ} (hw:0≤w) (h : ∀ r,a.tent r-b.tent r≤w):
  Factor.Allow p (C*a.factor e z u t) (C*b.factor e z u t) (u.size*(w*a.mass)):=by
 let g:ℝ → ℝ:=(Set.Ioc a.a a.b).indicator (fun _ => w)
 have hi:Integrable g Lam:=
  (integrable_indicator_iff measurableSet_Ioc).mpr (a.lam_int continuous_const)
 have hn r:0≤g r:=Set.indicator_nonneg (fun _ _ => hw) _
 apply change_here hp e t hz _ _ _ hC (integrable_nu t hi) hn
 · intro r hr
   dsimp only [g]
   rw [Set.indicator_of_mem (Set.Ioo_subset_Ioc_self ((tent_pos ..).mp hr))]
   exact h r
 · apply (integral_mono_measure (nu_real_le _) (Eventually.of_forall hn) hi).trans_eq
   dsimp only [g]
   rw [integral_indicator measurableSet_Ioc,setIntegral_const,lam_mass,smul_eq_mul,mul_comm]
lemma allow_tap (a b:Band) (u:Pose)
  {C:Factor Point K Λ} (hC:C.Holds u.center z)
  {w:ℝ} (hw:0≤w) (ha:a.a=b.a-w) (hb:a.b=b.b):
  Factor.Allow p (C*a.factor e z u t) (C*b.factor e z u t)
   (u.size*(w/a.a-a.base t+b.base t)):=by
 let B (a:Band) r:=max (2*r-(a.a+a.b)) 0
 have ib (a:Band):Integrable (B a) (nu t):=by
  simpa [show (a.lineMask 1).beta=_ from funext (a.lineMask_beta 1)] using
   (a.lineMask_proper 1).integrable_beta (by positivity:0<(t:ℝ))
 let c:ℝ → ℝ:=(Set.Ioi a.a).indicator (fun _ => w)
 have ic:Integrable c Lam:=
  (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_const (Lam_Ioi_finite a.pos).ne)
 apply change_here hp e t hz a b u hC (((integrable_nu t ic).sub (ib a)).add (ib b))
 · intro r
   change 0≤c r-B a r+B b r
   rw [sub_add_eq_add_sub,sub_nonneg]
   apply max_le
   · by_cases h:r∈Set.Ioi a.a
     · rw [show c r=w from Set.indicator_of_mem h _]
       linarith only [ha,hb,show _≤B b r from le_max_left ..]
     · rw [show c r=0 from Set.indicator_of_notMem h _]
       linarith only [show 0≤B b r from le_max_right .., show r≤a.a from not_lt.mp h,a.lt]
   · exact add_nonneg (Set.indicator_nonneg (fun _ _ => hw) _) (le_max_right ..)
 · intro r hr
   have et (a:Band):a.tent r=r-a.a-B a r:=by
    dsimp only [tent,B]
    rw [min_def,max_def]; split_ifs <;> linarith
   change _≤c r-B a r+B b r
   rw [show c r=w from Set.indicator_of_mem (show r∈Set.Ioi a.a from
    ((tent_pos ..).mp hr).1) _,et,et]
   linarith only [ha]
 · rw [integral_add' ((integrable_nu t ic).sub (ib a)) (ib b),
    integral_sub' (integrable_nu t ic) (ib a)]
   refine add_le_add (sub_le_sub ?_ le_rfl) le_rfl
   apply (integral_mono_measure (nu_real_le _) (Eventually.of_forall
    (Set.indicator_nonneg (fun _ _ => hw))) ic).trans_eq
   rw [integral_indicator measurableSet_Ioi,setIntegral_const,LamReal_Ioi a.pos,smul_eq_mul]
   ring
end Band
namespace Sensor
variable {F:Type} [Field F] [NumberField F] [Places F] {t:Temp} {p:TF Point K}
  {ι:F →+* K} (hr:Reader t p ι) {A:Type} (s:Sensor F A) (f:Λ → A) (u:Pose)
def loaded (ι:F →+* K) (t:Temp):=
 Factor.mapCoeff ι (s.factor f u t)
omit [Finite Λ] in
lemma loaded_eq:
  s.loaded f u ι t=Factor.record u.center f *
   ∏ i,(s.band i).factor s.axis (ι∘(s.z i∘f)) u t:=by
 simp [loaded,factor,Band.mapCoeff_factor]
omit [Finite Λ] [NumberField F] [Places F] in
private lemma held (g:A → F) (x:Point):
  (Factor.record x f:Factor Point K Λ).Holds x (ι∘(g∘f)):=
 fun _ _ b => congrArg (fun a => ι (g a)) (Factor.holds_record x f b)
omit [Finite Λ] in
private lemma zpos (hr:Reader t p ι) (i:s.I) (l:Λ):
  p.logVal ((ι∘(s.z i∘f)) l)≤0:=
 hr.integral (s.integral i _)
include hr
lemma allow_record:
  Factor.Allow p (Factor.record u.center f) (s.loaded f u ι t) 0:=by
 rw [loaded_eq]
 simpa using (Factor.Allow.prod (s:=Finset.univ)
  (fun i _ => (s.band i).allow_insert hr.realizes s.axis t (ι∘(s.z i∘f)) u)
  ).left (Factor.record u.center f)
lemma allow_self:
  Factor.Allow p (s.loaded f u ι t) (Factor.record u.center f)
   (u.size*(Scheme.ink s).rate):=by
 rw [loaded_eq,Scheme.rate,Finset.mul_sum]
 simpa using Factor.Allow.shared (Factor.record u.center f) (s:=Finset.univ)
  (fun i _ => by simpa using
   (s.band i).allow_add hr.realizes s.axis t (s.zpos f hr i) u (held ..))
  (A:=fun i => (s.band i).factor s.axis (ι∘(s.z i∘f)) u t)
  (B:=fun _ => 1)
  (c:=fun i => u.size*((s.band i).mass*(s.band i).b))
lemma allow_move (w:s.I → ℝ) (r:ℝ≥0) (hr':0<r) (hz : ∀ i,0≤w i)
  (hx : ∀ i, -(w i)/(r:ℝ)∈(s.band i).interval):
  let y:=Base.place s.axis.val
  let s':={s with band:=fun i => (s.band i).grow (-(w i)/r)}
  Factor.Allow p (s'.loaded f ⟨y,r⟩ ι t)
   (Factor.record y f*s.loaded f ⟨0,r⟩ ι t) (∑ i,(s.band i).spread (w i)):=by
 dsimp only
 have e:Base.place s.axis.val=s.axis.track 0 1:=by
  rw [Axis.track]
  exact Space.ext (by simp) rfl
 rw [e,loaded_eq,loaded_eq,mul_left_comm _ (Factor.record 0 f)]
 intro C
 rw [mul_comm (Factor.record 0 f), ← mul_assoc C _ (Factor.record 0 f)]
 refine le_trans ?_ (add_le_add (Factor.le_price_record ..) le_rfl)
 exact Factor.Allow.shared _ (fun i _ => (s.band i).allow_shift hr.realizes s.axis t
  (s.zpos f hr i) 0 r (held ..) hr' (hz i) (hx i)) C
omit hr
open Classical in
abbrev patch (i:s.I) (a:Band):Sensor F A:=
 {s with band:=Function.update s.band i a}
lemma patch_self (i:s.I):s.patch i (s.band i)=s:=by simp [patch]
lemma allow_patch (i:s.I) (a b:Band) (c:ℝ)
  (h:Factor.Allow p
   (Factor.record u.center f*a.factor s.axis (ι∘(s.z i∘f)) u t)
   (Factor.record u.center f*b.factor s.axis (ι∘(s.z i∘f)) u t) c):
  Factor.Allow p ((s.patch i a).loaded f u ι t) ((s.patch i b).loaded f u ι t) c:=by
 classical
 have e (a:Band):
   (s.patch i a).loaded f u ι t =
    (Factor.record u.center f*a.factor s.axis (ι∘(s.z i∘f)) u t) *
    ∏ j∈Finset.univ.erase i,(s.band j).factor s.axis (ι∘(s.z j∘f)) u t:=by
  rw [loaded_eq]
  dsimp [patch]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self,mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
 rw [e,e]
 exact h.right _
include hr
lemma allow_tap (i:s.I) (a:Band)
  {w:ℝ} (hw:0≤w) (ha:a.a=(s.band i).a-w) (hb:a.b=(s.band i).b):
  Factor.Allow p ((s.patch i a).loaded f u ι t) (s.loaded f u ι t)
   (u.size*(w/a.a-a.base t+(s.band i).base t)):=by
 simpa [patch_self] using s.allow_patch f u i a (s.band i) _
  (a.allow_tap hr.realizes s.axis t (s.zpos f hr i) (s.band i) u (held ..) hw ha hb)
lemma allow_grow (i:s.I) {x y δ}
  (hx:x∈(s.band i).interval) (hy:y∈(s.band i).interval)
  (hn:0≤δ) (hd:y-x≤δ):
  Factor.Allow p ((s.grow i y).loaded f u ι t) ((s.grow i x).loaded f u ι t)
   (u.size*(δ*((s.band i).grow y).mass)):=by
 exact s.allow_patch f u i _ _ _ (Band.allow_tent hr.realizes s.axis t (s.zpos f hr i)
  _ _ u (held ..) hn (fun r => by rw [Band.tent_grow _ hx,Band.tent_grow _ hy]; linarith only [hd]))
omit hr
end Sensor
omit [Finite Λ]
section Interp
variable {r:ℝ} {u v w:Pose}
lemma Band.interp (e:Axis) (z:Λ → K) (t:Temp)
  (hr:r∈Set.Icc (0:ℝ) 1) (hw:Pose.Interp r u v w)
  (a b c:Band)
  (ha:(w.size:ℝ)*c.a=(1-r)*(u.size*a.a)+r*(v.size*b.a))
  (hb:(w.size:ℝ)*c.b=(1-r)*(u.size*a.b)+r*(v.size*b.b))
  (hac:a.base t=c.base t) (hbc:b.base t=c.base t):
  Factor.Interp r (a.factor e z u t) (b.factor e z v t) (c.factor e z w t):=by
 refine Factor.Interp.mul (.of ?_ _) (.cash ?_)
 · refine Layout.Interp.prod (.leg (hw.atBase hr _) (fun i => ?_)) (.leg (hw.atBase hr _) (fun i => ?_))
   · rw [neg_mul,ha]; ring
   · rw [neg_mul,hb]; ring
 · rw [hac,hbc,hw.2]; ring
lemma Band.interp_self (a:Band) (e:Axis) (z:Λ → K) (t:Temp)
  (hr:r∈Set.Icc (0:ℝ) 1) (hw:Pose.Interp r u v w):
  Factor.Interp r (a.factor e z u t) (a.factor e z v t) (a.factor e z w t):=
 a.interp e z t hr hw _ _ (by rw [hw.2]; ring) (by rw [hw.2]; ring) rfl rfl
lemma Band.base_grow (a:Band) (t:Temp) {x} (hx:x∈a.interval):
  (a.grow x).base t=a.base t:=by
 unfold base
 rw [a.grow_a hx,a.grow_b hx,show a.a-x+(a.b+x)=a.a+a.b by ring]
private lemma interp_prod {ι:Type*} {A B C:ι → Factor Point K Λ}
  (s:Finset ι) (h : ∀ i,Factor.Interp r (A i) (B i) (C i)):
  Factor.Interp r (∏ i∈s,A i) (∏ i∈s,B i) (∏ i∈s,C i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using Factor.Interp.refl r (1:Factor Point K Λ)
 | @insert i s hi ih =>
   rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
   exact (h i).mul ih
variable {F:Type} [Field F] [NumberField F] [Places F]
  {A:Type} (s:Sensor F A) (f:Λ → A) (t:Temp)
lemma Sensor.interp (hr:r∈Set.Icc (0:ℝ) 1) (hw:Pose.Interp r u v w):
  Factor.Interp r (s.factor f u t) (s.factor f v t) (s.factor f w t):=
 (.mul (.record (hw.center hr) _) (interp_prod _ (fun _ => Band.interp_self _ _ _ _ hr hw)))
lemma Sensor.interp_grow (hr:r∈Set.Icc (0:ℝ) 1) (i:s.I)
  {x y z:ℝ} (hx:x∈(s.band i).interval) (hy:y∈(s.band i).interval)
  (e:z=(1-r)*x+r*y) (u:Pose):
  Factor.Interp r ((s.grow i x).factor f u t) ((s.grow i y).factor f u t)
   ((s.grow i z).factor f u t):=by
 classical
 have hz:z∈(s.band i).interval:=
  e.symm ▸ convex_Ioo _ _ hx hy (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel ..)
 have hw:Pose.Interp r u u u:=Pose.interpSize u.center (by ring)
 change Factor.Interp r ((s.patch i ((s.band i).grow x)).factor f u t)
  ((s.patch i ((s.band i).grow y)).factor f u t) ((s.patch i ((s.band i).grow z)).factor f u t)
 dsimp only [patch,factor]
 refine .mul (.refl ..) (interp_prod _ ?_)
 intro j
 by_cases h:j=i
 · subst j
   simp only [Function.update_self]
   apply Band.interp _ _ _ hr hw
   · rw [Band.grow_a _ hx,Band.grow_a _ hy,Band.grow_a _ hz,e]; ring
   · rw [Band.grow_b _ hx,Band.grow_b _ hy,Band.grow_b _ hz,e]; ring
   · rw [Band.base_grow _ _ hx,Band.base_grow _ _ hz]
   · rw [Band.base_grow _ _ hy,Band.base_grow _ _ hz]
 · simp only [Function.update_of_ne h]
   exact .refl ..
end Interp
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Flat Filter Topology
namespace PF
variable {F:Type} [Field F] [NumberField F] [Places F]
  {Λ:Type} [Finite Λ]
def Pays (x B:ℝ) (f:ℝ → Factor Point F Λ):Prop:=
 ∀ D,B<D → ∀ᶠ r in 𝓝[>] (0:ℝ),(f r).price (supply F).geo ≤ ↑(x+r*D)
namespace Pays
variable {x a b:ℝ} {f g:ℝ → Factor Point F Λ}
lemma mono (h:Pays x a f) (e:a≤b):Pays x b f:=
 fun _ hb => h _ (e.trans_lt hb)
lemma of_le (h:Pays x a g) (e : ∀ᶠ r in 𝓝[>] (0:ℝ),
  (f r).price (supply F).geo≤(g r).price (supply F).geo):
  Pays x a f:=
 fun _ ha => (e.and (h _ ha)).mono fun _ h => h.1.trans h.2
lemma of_exact (h : ∀ᶠ r in 𝓝[>] (0:ℝ),(f r).price (supply F).geo ≤ ↑(x+r*a)):
  Pays x a f:=by
 intro D hd
 filter_upwards [self_mem_nhdsWithin,h] with r hr h
 exact h.trans (EReal.coe_le_coe_iff.mpr
  (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd.le (le_of_lt hr))))
lemma add (hf:Pays x a f) (hg:Pays x b g) {h:ℝ → Factor Point F Λ}
  (e : ∀ r:ℝ,Factor.Interp (1/2) (f (2*r)) (g (2*r)) (h r)):
  Pays x (a+b) h:=by
 have ht:Tendsto (fun r => 2*r) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using (tendsto_nhdsWithin_iff.mp (tendsto_id (x:=𝓝[>] (0:ℝ)))).1.const_mul 2
  · filter_upwards [self_mem_nhdsWithin] using fun _ hr => mul_pos (show (0:ℝ)<2 by norm_num) hr
 intro D hd
 filter_upwards [ht.eventually (hf (a+(D-(a+b))/2) (by linarith)),
   ht.eventually (hg (b+(D-(a+b))/2) (by linarith))] with r h1 h2
 apply ((e r).price_le (supply F).geo_realizes (by constructor <;> norm_num)).trans
 apply (add_le_add (mul_le_mul_of_nonneg_left h1 ?_) (mul_le_mul_of_nonneg_left h2 ?_)).trans_eq
 · rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
   congr 1; ring
 all_goals rw [EReal.coe_nonneg]; norm_num
lemma of_chord {r:ℝ} (hr:0<r)
  (h₀:(f 0).price (supply F).geo≤(x:EReal))
  (h₁:(f r).price (supply F).geo ≤ ↑(x+r*a))
  (h : ∀ s,Factor.Interp (s/r) (f 0) (f r) (f s)):
  Pays x a f:=by
 apply of_exact
 filter_upwards [Ioc_mem_nhdsGT hr] with s hs
 have hd:s/r∈Set.Icc (0:ℝ) 1:=⟨div_nonneg hs.1.le hr.le,(div_le_one hr).mpr hs.2⟩
 apply ((h s).price_le (supply F).geo_realizes hd).trans
 apply (add_le_add
  (mul_le_mul_of_nonneg_left h₀ (EReal.coe_nonneg.mpr (sub_nonneg.mpr hd.2)))
  (mul_le_mul_of_nonneg_left h₁ (EReal.coe_nonneg.mpr hd.1))).trans_eq
 rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
 congr 1
 field_simp
 ring
end Pays
def Equivalent (t:Temp) (A B:Factor Point F Λ):Prop:=
 ∀ {K:Type} [Field K] {ι:F →+* K} {p:TF Point K},Reader t p ι →
  Factor.EqualRate p (Factor.mapCoeff ι A) (Factor.mapCoeff ι B)
omit [NumberField F] [Places F] [Finite Λ] in
lemma map_id (A:Factor Point F Λ):
  Factor.mapCoeff (RingHom.id F) A=A:=by
 cases A using Factor.induction; rw [Factor.mapCoeff_of]; rfl
namespace Equivalent
variable {t:Temp} {A B A' B':Factor Point F Λ}
lemma refl (t:Temp) (A:Factor Point F Λ):Equivalent t A A:=
 fun _ => .refl _ _
lemma trans (h:Equivalent t A B) (k:Equivalent t B A'):Equivalent t A A':=
 fun r => (h r).trans (k r)
lemma mul (h:Equivalent t A B) (k:Equivalent t A' B'):
  Equivalent t (A*A') (B*B'):=by
 intro _ _ _ _ r
 rw [map_mul,map_mul]
 exact (h r).mul (k r)
lemma geo (h:Equivalent t A B):Factor.EqualRate (supply F).geo A B:=by
 simpa [map_id] using h (Reader.geo t)
end Equivalent
structure Ledger (F:Type) [Field F] [NumberField F] [Places F]
  (Λ:Type) (t:Temp) where
 I:Type
 entry:Λ → I → F
 basic : ∀ᶠ v in cofinite, ∀ l,BasicAt v (entry l)
 L:ℝ → Layout Point I
 point : ∀ r,(L r).fmt=(L 0).fmt
 pen:I → IPlace F → ℝ
 sep : ∀ σ,(L 0).fmt.ASep (fun i => pen i σ)
 line : ∀ r i,(L r).score i=(L 0).score i+r*(arch (pen i)/(t:ℝ))
 fits : ∀ l,Fits (entry l) pen 1
variable {t:Temp}
namespace Ledger
omit [Finite Λ]
def path (D:Ledger F Λ t) (r:ℝ):Factor Point F Λ:=
 .of (D.L r) D.entry
def prod (D E:Ledger F Λ t):Ledger F Λ t where
 I:=D.I×E.I
 entry l i:=D.entry l i.1*E.entry l i.2
 basic:=by
  filter_upwards [D.basic,E.basic] with _ h g l using (h l).prod (g l)
 L r:=(D.L r).prod (E.L r)
 point r:=by simp only [Layout.prod_fmt]; rw [D.point r,E.point r]
 pen i:=D.pen i.1+E.pen i.2
 sep σ:=((D.sep σ).comp _ Format.morph_fst).add ((E.sep σ).comp _ Format.morph_snd)
 line r i:=by
  simp only [Layout.prod_score,map_add]
  rw [D.line r,E.line r]
  ring
 fits l:=(D.fits l).prod (E.fits l)
lemma path_prod (D E:Ledger F Λ t) (r:ℝ):
  (D.prod E).path r=D.path r*E.path r:=(Factor.of_mul ..).symm
lemma interp (D:Ledger F Λ t) (a b c u:ℝ) (h:c=(1-u)*a+u*b):
  Factor.Interp u (D.path a) (D.path b) (D.path c):=by
 refine .of ?_ _
 rw [← Layout.map_id (D.L a), ← Layout.map_id (D.L b), ← Layout.map_id (D.L c)]
 refine Layout.interp_map ((D.point _).trans (D.point _).symm)
  ((D.point _).trans (D.point _).symm) (fun _ => Step.refl ..) (fun _ => ?_)
 rw [D.line a,D.line b,D.line c,h]; ring
end Ledger
def Funded (t:Temp) (A C:Factor Point F Λ) (x B:ℝ):Prop:=
 ∃ D:Ledger F Λ t,Equivalent t A (D.path 0)∧Pays x B (fun r => C*D.path r)
namespace Funded
variable {A C:Factor Point F Λ} {x a b:ℝ}
lemma mono (h:Funded t A C x a) (e:a≤b):Funded t A C x b:=by
 obtain ⟨D,h,p⟩:=h; exact ⟨D,h,p.mono e⟩
lemma subst {A':Factor Point F Λ} (e:Equivalent t A A') (h:Funded t A' C x a):
  Funded t A C x a:=by
 obtain ⟨D,h,p⟩:=h
 exact ⟨D,e.trans h,p⟩
lemma mul {B:Factor Point F Λ}
  (h:Funded t A (C*B) x a) (k:Funded t B (C*A) x b):Funded t (A*B) C x (a+b):=by
 obtain ⟨D,h,p⟩:=h
 obtain ⟨E,k,q⟩:=k
 refine ⟨D.prod E,by rw [Ledger.path_prod]; exact h.mul k, ?_⟩
 have p':Pays x a (fun r => C*(D.path r*E.path 0)):=by
  refine p.of_le (Eventually.of_forall fun _ => ?_)
  rw [← mul_assoc, ← k.geo,mul_right_comm]
 have q':Pays x b (fun r => C*(D.path 0*E.path r)):=by
  refine q.of_le (Eventually.of_forall fun _ => ?_)
  rw [← mul_assoc, ← ((h.geo.left C).right _).here]
 apply p'.add q'
 intro r
 rw [Ledger.path_prod]
 exact .mul (.refl _ _) (.mul (D.interp _ _ _ _ (by ring)) (E.interp _ _ _ _ (by ring)))
lemma static {I:Type} (L:Layout Point I) (f:Λ → I → F)
  (hb : ∀ᶠ v in cofinite, ∀ l,BasicAt v (f l))
  (hf : ∀ l,Fits (f l) (fun _ _ => 0) 1)
  (hx:(C*Factor.of L f).price (supply F).geo≤(x:EReal)):
  Funded t (Factor.of L f) C x 0:=by
 let D:Ledger F Λ t:=
  ⟨_,f,hb,fun _ => L,fun _ => rfl,fun _ _ => 0,
   fun _ => Format.ASep.const _,fun _ _ => by simp,hf⟩
 refine ⟨D,Equivalent.refl _ _,Pays.of_exact (Eventually.of_forall fun r => ?_)⟩
 rw [mul_zero,add_zero]
 exact hx
lemma record {I:Type} (y:Point) (f:Λ → I)
  (hx:(C*Factor.record y f).price (supply F).geo≤(x:EReal)):
  Funded t (Factor.record y f) C x 0:=by
 classical
 rw [Factor.record_def] at hx ⊢
 refine static _ _ (Eventually.of_forall fun v _ _ => by dsimp only; split <;> simp) ?_ hx
 intro l
 apply fit
 intro σ s
 simp
 split <;> simp
lemma cash (y:ℝ) (hx:(C*Factor.cash y).price (supply F).geo≤(x:EReal)):
  Funded t (Factor.cash y) C x 0:=by
 refine static _ _ (Eventually.of_forall fun v _ _ => by simp) ?_ hx
 intro _ σ
 apply Total.finite <;> simp
lemma one (hx:C.price (supply F).geo≤(x:EReal)):
  Funded t 1 C x 0:=by simpa using cash (C:=C) (t:=t) (x:=x) 0 (by simpa)
lemma multiset {ι:Type*} (T:ι → Factor Point F Λ) (s:Multiset ι)
  (B:ι → Multiset ι → ℝ)
  (hx:(C*(s.map T).prod).price (supply F).geo≤(x:EReal))
  (h : ∀ i u,i ::ₘ u=s → Funded t (T i) (C*(u.map T).prod) x (B i u)):
  Funded t (s.map T).prod C x (markSum s B):=by
 induction s using Multiset.induction_on generalizing C B with
 | empty => simpa using one (t:=t) (C:=C) (x:=x) (by simpa using hx)
 | cons i s ih =>
   simp only [Multiset.map_cons,Multiset.prod_cons, ← mul_assoc] at hx ⊢
   rw [markSum_cons]
   refine (h i s rfl).mul (ih _ hx ?_)
   intro j u eu
   subst s
   simpa [mul_assoc] using h j (i ::ₘ u) (Multiset.cons_swap ..)
variable [Nonempty Λ]
lemma cap (g:Funded t A 1 x a)
  (s:Finset (FPlace F))
  {y : ∀ v,(supply F).Ω v t → ℝ} (hy : ∀ v,Dom (y v))
  (hxy : ∀ v,(supply F).mean v t (y v)≤x)
  (hx:x≤A.price (supply F).geo)
  (hl : ∀ v i,A.price (here v t i)≤y v i):
  ∑ v∈s,wf v*(x-(supply F).mean v t (y v)) ≤
   a+Real.log (Nat.card Λ)/t:=by
 classical
 obtain ⟨D,e,g⟩:=g
 rw [e.geo.here,Ledger.path,Factor.price_of] at hx
 rw [← sub_le_iff_le_add]
 refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
 obtain ⟨r,hr,hb⟩:=(eventually_mem_nhdsWithin.and (g b hb)).exists
 simp only [one_mul,Ledger.path,Factor.price_of] at hb
 let fin:=eventually_cofinite.mp D.basic
 rw [sub_le_iff_le_add]
 refine (Finset.sum_le_sum_of_subset_of_nonneg
  (Finset.subset_union_left (s₂:=fin.toFinset))
  (fun v _ _ => mul_nonneg (wf_pos v).le (sub_nonneg.mpr (hxy v)))).trans ?_
 refine array _ _ ?_ hy hx ?_ (Nat.cast_pos.mpr Nat.card_pos) (Fits.sum D.fits) D.sep hr
  (D.point _) (D.line _) hb
 · intro v hv
   apply BasicAt.sum
   by_contra h
   exact hv (Finset.mem_union_right _ (fin.mem_toFinset.mpr h))
 · intro v i
   specialize hl v i
   rwa [here, ← Factor.price_mapCoeff,(e (.loc v t i)).here,
    Factor.price_mapCoeff,Ledger.path,Factor.price_of] at hl
end Funded
end PF
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' Λ'' A:Type}
variable {ι:Type*} {l:Filter ι}
def UpperLim (f:ι → ℝ) (l:Filter ι) (y:ℝ):Prop:=
 ∀ ⦃z⦄,y<z → ∀ᶠ i in l,f i<z
namespace UpperLim
variable {f g:ι → ℝ} {x y:ℝ}
lemma of_tendsto (h:Tendsto f l (𝓝 x)):UpperLim f l x:=
 fun _ hz => h.eventually (gt_mem_nhds hz)
lemma const (x:ℝ):UpperLim (fun _ => x) l x:=
 of_tendsto tendsto_const_nhds
lemma of_le (h:UpperLim g l x) (e:f ≤ᶠ[l] g):UpperLim f l x:=by
 intro z hz
 filter_upwards [h hz,e] with i hi he using he.trans_lt hi
lemma add (h:UpperLim f l x) (k:UpperLim g l y):
  UpperLim (fun i => f i+g i) l (x+y):=by
 intro z hz
 filter_upwards [h (show x<x+(z-(x+y))/2 by linarith),
  k (show y<y+(z-(x+y))/2 by linarith)] with i hi hj
 linarith
lemma le [l.NeBot] (h:UpperLim g l y) (hf:Tendsto f l (𝓝 x)) (e:f ≤ᶠ[l] g):
  x≤y:=by
 by_contra! z
 obtain ⟨u,yu,ux⟩:=exists_between z
 obtain ⟨i,hi,hi'⟩:=(((h.of_le e) yu).and (hf.eventually (lt_mem_nhds ux))).exists
 exact hi.not_gt hi'
variable {α:Type*}
lemma sum (s:Finset α) {f:ι → α → ℝ} {g:α → ℝ}
  (h : ∀ a∈s,UpperLim (fun i => f i a) l (g a)):
  UpperLim (fun i => ∑ a∈s,f i a) l (∑ a∈s,g a):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using const (l:=l) 0
 | @insert a s ha ih =>
   simp only [Finset.sum_insert ha]
   exact (h a (by simp)).add (ih fun x hx => h x (by simp [hx]))
lemma multiset_sum (s:Multiset α) {f:ι → α → ℝ} {g:α → ℝ}
  (h : ∀ a∈s,UpperLim (fun i => f i a) l (g a)):
  UpperLim (fun i => (s.map (f i)).sum) l ((s.map g).sum):=by
 induction s using Multiset.induction_on with
 | empty => simpa using const (l:=l) 0
 | @cons a s ih =>
   simp only [Multiset.map_cons,Multiset.sum_cons]
   exact (h a (by simp)).add (ih fun x hx => h x (by simp [hx]))
lemma mark_sum (s:Multiset α) {f:ι → α → Multiset α → ℝ} {g}
  (h : ∀ a t,a ::ₘ t=s → UpperLim (fun i => f i a t) l (g a t)):
  UpperLim (fun i => markSum s (f i)) l (markSum s g):=by
 classical
 unfold markSum
 exact multiset_sum s fun a ha => h a _ (Multiset.cons_erase ha)
end UpperLim
lemma Band.tendsto_mass (b:Band):
  Tendsto (fun x => (b.grow x).mass) (𝓝 0) (𝓝 b.mass):=by
 have ta:Tendsto (fun x => (b.grow x).a) (𝓝 0) (𝓝 b.a):=
  (show Tendsto (fun x => b.a-x) (𝓝 0) (𝓝 b.a) from
   by simpa using (tendsto_const_nhds (x:=b.a)).sub (tendsto_id (x:=𝓝 (0:ℝ)))).congr'
    (by filter_upwards [b.interval_mem]; exact fun x hx => (b.grow_a hx).symm)
 have tb:Tendsto (fun x => (b.grow x).b) (𝓝 0) (𝓝 b.b):=
  (show Tendsto (fun x => b.b+x) (𝓝 0) (𝓝 b.b) from
   by simpa using (tendsto_const_nhds (x:=b.b)).add (tendsto_id (x:=𝓝 (0:ℝ)))).congr'
    (by filter_upwards [b.interval_mem]; exact fun x hx => (b.grow_b hx).symm)
 exact (tendsto_const_nhds.div ta b.pos.ne').sub (tendsto_const_nhds.div tb b.pos_b.ne')
namespace Sensor
variable {s:Sensor F A} {d:Scheme F A → ℝ}
lemma slack_nonneg (i : s.I) : 0 ≤ s.slack i :=
 div_nonneg ((arch_const 0).symm.trans_le (arch_mono fun _ => s.cert.nonneg i _)) (s.band i).pos.le
@[simp] lemma resp_zero (s:Sensor F A) (d:Scheme F A → ℝ) (i:s.I):
  s.resp d i 0=d (.ink s):=by simp [resp]
namespace Admissible
variable (h:s.Admissible d)
include h
lemma tendsto_actPlus (i:s.I):
  Tendsto (fun x => (s.resp d i x-d (.ink s))/x) (𝓝[>] 0) (𝓝 (s.actPlus d i)):=by
 have h':=(h i).1.hasDerivWithinAt_rightDeriv_of_mem_interior
  (mem_interior_iff_mem_nhds.mpr (s.band i).interval_mem)
 rw [hasDerivWithinAt_iff_tendsto_slope] at h'
 simpa [show slope (s.resp d i) 0=_ from funext (slope_def_field _ 0),
  actMinus,actPlus] using h'
lemma tendsto_actMinus (i:s.I):
  Tendsto (fun x => (s.resp d i x-d (.ink s))/x) (𝓝[<] 0) (𝓝 (s.actMinus d i)):=by
 have h':=(h i).1.hasDerivWithinAt_leftDeriv_of_mem_interior
  (mem_interior_iff_mem_nhds.mpr (s.band i).interval_mem)
 rw [hasDerivWithinAt_iff_tendsto_slope] at h'
 simpa [show slope (s.resp d i) 0=_ from funext (slope_def_field _ 0),
  actMinus,actPlus] using h'
lemma actMinus_le (i : s.I) : s.actMinus d i ≤ s.actPlus d i :=
 (h i).1.leftDeriv_le_rightDeriv_of_mem_interior
  (mem_interior_iff_mem_nhds.mpr (s.band i).interval_mem)
lemma actMinus_nonneg (i : s.I) : 0 ≤ s.actMinus d i := by
 apply ge_of_tendsto (h.tendsto_actMinus i)
 filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (s.band i).interval_mem]
  with x hx hi
 change x<0 at hx
 apply div_nonneg_of_nonpos _ hx.le
 simpa using neg_nonpos.mpr ((h i).2 x hi 0 (s.band i).zero_mem hx.le).1
lemma actPlus_le (i:s.I):s.actPlus d i≤(s.band i).mass:=by
 apply le_of_tendsto_of_tendsto (h.tendsto_actPlus i)
  ((s.band i).tendsto_mass.mono_left nhdsWithin_le_nhds)
 filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (s.band i).interval_mem]
  with x hx hi
 change 0<x at hx
 simpa [div_le_iff₀' hx] using ((h i).2 0 (s.band i).zero_mem x hi hx.le).2
lemma secPlus (i:s.I) {x} (hx:x∈(s.band i).interval) (hpos:0<x):
  s.actPlus d i≤(s.resp d i x-d (.ink s))/x:=by
 have:=(h i).1.rightDeriv_le_slope_of_mem_interior
  (mem_interior_iff_mem_nhds.mpr (s.band i).interval_mem) hx hpos
 simpa [actPlus,slope_def_field] using this
lemma secMinus (i:s.I) {x} (hx:x∈(s.band i).interval) (hneg:x<0):
  (s.resp d i x - d (.ink s)) / x ≤ s.actMinus d i := by
 have:=(h i).1.slope_le_leftDeriv_of_mem_interior hx
  (mem_interior_iff_mem_nhds.mpr (s.band i).interval_mem) hneg
 rw [slope_comm] at this
 simpa [actMinus,slope_def_field] using this
lemma support (i:s.I) {x} (hx:x∈(s.band i).interval):
  x * s.actMinus d i ≤ s.resp d i x - d (.ink s) := by
 rcases lt_trichotomy x 0 with hneg | rfl | hpos
 · exact (div_le_iff_of_neg' hneg).mp (h.secMinus _ hx hneg)
 · simp
 · exact (le_div_iff₀' hpos).mp ((h.actMinus_le i).trans (h.secPlus _ hx hpos))
lemma charge_le : |s.charge d| ≤ s.ceiling:=by
 unfold charge ceiling
 apply (Finset.abs_sum_le_sum_abs ..).trans
 refine Finset.sum_le_sum fun i _ => (abs_add_le ..).trans ?_
 rw [abs_mul,abs_of_nonneg (slack_nonneg i)]
 gcongr
 split
 · rw [abs_of_nonneg ((h.actMinus_nonneg i).trans (h.actMinus_le i))]
   exact h.actPlus_le i
 · rw [abs_of_nonneg (h.actMinus_nonneg i)]
   exact (h.actMinus_le i).trans (h.actPlus_le i)
end Admissible
variable {d':ι → Scheme F A → ℝ}
lemma admissible_limit [l.NeBot] (h : ∀ᶠ j in l,s.Admissible (d' j))
  (e : ∀ i x,Tendsto (fun j => s.resp (d' j) i x) l (𝓝 (s.resp d i x))):
  s.Admissible d:=by
 intro i
 refine ⟨⟨convex_Ioo ..,?_⟩,?_⟩
 · intro x hx y hy a b an bn ab
   apply le_of_tendsto_of_tendsto (e _ _) (((e _ _).const_smul a).add ((e _ _).const_smul b))
   filter_upwards [h] with j hj using (hj i).1.2 hx hy an bn ab
 · intro x hx y hy xy
   apply isClosed_Icc.mem_of_tendsto ((e i y).sub (e i x))
   filter_upwards [h] with j hj using (hj i).2 x hx y hy xy
private lemma upper_of_bound {X:Type*} {m:Filter X} [m.NeBot]
  {c:ι → ℝ} {u:X → ι → ℝ} {v:X → ℝ} {a:ℝ}
  (h : ∀ᶠ x in m,c ≤ᶠ[l] u x) (e : ∀ x,Tendsto (u x) l (𝓝 (v x)))
  (g:Tendsto v m (𝓝 a)):UpperLim c l a:=by
 intro z hz
 obtain ⟨x,hx,ex⟩:=(h.and (g.eventually (gt_mem_nhds hz))).exists
 exact ((UpperLim.of_tendsto (e x)).of_le hx) ex
lemma charge_usc [l.NeBot] (h : ∀ᶠ j in l,s.Admissible (d' j))
  (e : ∀ i x,Tendsto (fun j => s.resp (d' j) i x) l (𝓝 (s.resp d i x))):
  UpperLim (fun j => s.charge (d' j)) l (s.charge d):=by
 have hd:=admissible_limit h e
 apply UpperLim.sum
 intro i _
 have e0:Tendsto (fun j => d' j (.ink s)) l (𝓝 (d (.ink s))):=by simpa using e i 0
 refine UpperLim.add ?_ (.const _)
 by_cases hf : 0 ≤ s.fee i
 · simp only [hf,ite_true]
   refine upper_of_bound ?_
    (fun x => (((e i x).sub e0).div_const x).const_mul (s.fee i))
    ((hd.tendsto_actPlus i).const_mul _)
   filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (s.band i).interval_mem]
    with x hx hi
   filter_upwards [h] with j hj using mul_le_mul_of_nonneg_left (hj.secPlus i hi hx) hf
 · simp only [hf,ite_false]
   refine upper_of_bound ?_
    (fun x => (((e i x).sub e0).div_const x).const_mul (s.fee i))
    ((hd.tendsto_actMinus i).const_mul _)
   filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (s.band i).interval_mem]
    with x hx hi
   filter_upwards [h] with j hj using
    mul_le_mul_of_nonpos_left (hj.secMinus i hi hx) (le_of_not_ge hf)
end Sensor
variable {d:Scheme F A → ℝ} {d':ι → Scheme F A → ℝ}
lemma IsTariff.limit [l.NeBot] (h : ∀ᶠ j in l,IsTariff (d' j))
  (e : ∀ s,Tendsto (fun j => d' j (.ink s)) l (𝓝 (d (.ink s)))):
  IsTariff d:=
 fun s => Sensor.admissible_limit (h.mono fun _ hj => hj s) (fun _ _ => e _)
lemma isTariff_const (c:ℝ):IsTariff (fun _:Scheme F A => c):=by
 intro s i
 refine ⟨convexOn_const _ (convex_Ioo ..), ?_⟩
 intro x _ y _ xy
 rw [show s.resp (fun _ => c) i=fun _ => c from rfl,sub_self]
 exact ⟨le_rfl,mul_nonneg (sub_nonneg.mpr xy) (Band.mass_pos _).le⟩
lemma Scheme.charge_usc (k:Scheme F A) [l.NeBot] (h : ∀ᶠ j in l,IsTariff (d' j))
  (e : ∀ s,Tendsto (fun j => d' j (.ink s)) l (𝓝 (d (.ink s)))):
  UpperLim (fun j => k.charge (d' j)) l (k.charge d):=by
 cases k with
 | ink s => exact Sensor.charge_usc (h.mono fun _ hj => hj s) (fun _ _ => e _)
 | tab _ => exact .const _
lemma Scheme.charge_le (k:Scheme F A) (h:IsTariff d):
  |k.charge d| ≤ k.ceiling:=by
 cases k with
 | ink s => exact (h s).charge_le
 | tab _ => exact le_rfl
lemma Scheme.ceiling_nonneg (k:Scheme F A):0≤k.ceiling:=
 (abs_nonneg _).trans (k.charge_le (isTariff_const 0))
lemma Sensor.charge_congr (s:Sensor F A) {d e}
  (h : ∀ i,s.resp d i=s.resp e i):s.charge d=s.charge e:=by
 simp only [Sensor.charge,Sensor.actPlus,Sensor.actMinus,h]
lemma Scheme.charge_congr (k:Scheme F A) {d e:Scheme F A → ℝ}
  (h : ∀ s,d (.ink s)=e (.ink s)):k.charge d=k.charge e:=by
 cases k with
 | ink s => exact s.charge_congr (fun _ => funext fun _ => h _)
 | tab _ => rfl
@[simp] lemma Scheme.ceiling_bare:(ink (.bare:Sensor F A)).ceiling=0:=by
 have:IsEmpty (Sensor.bare:Sensor F A).I:=inferInstanceAs (IsEmpty Empty)
 simp [ceiling,Sensor.ceiling]
end CurveBSD.BSD.H
end
end
namespace CurveBSD.BSD.H.Table.Device
open Flat
open scoped NNReal
variable {F:Type} [Field F] [NumberField F] [Places F] {Λ A:Type} [Finite Λ]
variable {K:Type} [Field K] (d:Device F A)
  {t:Temp} {p:TF Point K} {ι:F →+* K} (h:Reader t p ι)
  {side:Base} (hs:0 < ‖side‖)
  (C:Factor Point K Λ) (f:Λ → A) (x:Point)
include h hs
lemma price_atTest (s:ℝ≥0) {m:d.Row → ℝ} {a b:ℝ}
  (lo : ∀ i, a ≤ m i) (hi : ∀ i, m i ≤ b) :
  let P:=(C*Factor.record x f).price p
  let Q:=(C*Factor.mapCoeff ι (d.atTest side f x s m)).price p
  P+a≤Q∧Q≤P+b:=by
 exact d.price_atTest_impl h hs C f x s lo hi
lemma price_atTest_anti (m:d.Row → ℝ):
  Antitone (fun s:ℝ≥0 => (C*Factor.mapCoeff ι (d.atTest side f x s m)).price p):=by
 exact d.price_atTest_anti_impl h hs C f x m
end CurveBSD.BSD.H.Table.Device
