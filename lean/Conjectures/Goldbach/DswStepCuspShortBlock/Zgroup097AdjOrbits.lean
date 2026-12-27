import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup096AdjSymmetry
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup083PdKoszul
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup092PdControl

section zAdjOrbits

/-! Counting diagonal conjugation orbits on tuples by the fixed point formula. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {π : S →+* T} {ι : R →+* T} {τ : S →+* S} {ρ : T →+* T}
  {g : SL S} {u : SL T} {d : ℕ}
variable {K : Type} [Field K] {p : R →+* K} {j : K →+* R} {m : ℕ}

variable [Fintype R] (p : R →+* K)

abbrev fixedAt (g : kernelGroup p) := MulAction.fixedBy (Arr R) g
abbrev fixedTuples (g : kernelGroup p) (m : ℕ) := MulAction.fixedBy (Fin m → Arr R) g

lemma fixed_size (g : kernelGroup p) (m : ℕ) :
    Fintype.card (fixedTuples p g m) = Fintype.card (fixedAt p g)^m := by
  let e : fixedTuples p g m ≃ (Fin m → fixedAt p g) :=
    { toFun x := fun i => ⟨x.val i,congrFun (show g • x.val=x.val from x.property) i⟩
      invFun f := ⟨fun i => (f i).val,funext fun i => (f i).property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin]

lemma fixed_lt (g : kernelGroup p) (hg : ¬Central g.val) :
    Fintype.card (fixedAt p g) < Fintype.card (Arr R) := by
  obtain ⟨A,hA⟩ := not_forall.mp (mt central_of_action hg)
  apply Fintype.card_lt_of_injective_not_surjective (fun x : fixedAt p g => x.val)
    Subtype.val_injective
  intro h
  obtain ⟨x,rfl⟩ := h A
  exact hA x.property

lemma orbit_formula (m : ℕ) :
    ∑ g : kernelGroup p, Fintype.card (fixedAt p g)^m =
      orbitNumber p m * #(based p) := by
  simp only [←fixed_size,←kernel_card,orbitNumber]
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (kernelGroup p) (Fin m → Arr R)

lemma central_kernel :
    #(univ.filter (fun g : kernelGroup p => Central g.val)) ≤ #(signs p) := by
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  exact fun g hg => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2⟩,g.property⟩

end DSWBlock.Cover

end

end zAdjOrbits

section zAdjOrbitCost

/-! All noncentral elements fix a strictly smaller fraction of each additional copy. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {π : S →+* T} {ι : R →+* T} {τ : S →+* S} {ρ : T →+* T}
  {g : SL S} {u : SL T} {d : ℕ}
variable {K : Type} [Field K] {p : R →+* K} {j : K →+* R} {m : ℕ}

variable [Fintype R] (p : R →+* K)

theorem orbit_upper (m : ℕ) :
    orbitNumber p m * #(based p) ≤
      #(signs p)*Fintype.card (Arr R)^m +
        #(based p)*(Fintype.card (Arr R)-1)^m := by
  rw [←orbit_formula]
  rw [←sum_filter_add_sum_filter_not univ (fun g : kernelGroup p => Central g.val)]
  apply Nat.add_le_add
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (central_kernel p))
    rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum fun g _ =>
      Nat.pow_le_pow_left (Fintype.card_le_of_injective (fun x : fixedAt p g => x.val)
        Subtype.val_injective) m
  refine le_trans ?_ (Nat.mul_le_mul_right _
    ((card_filter_le univ (fun g : kernelGroup p => ¬Central g.val)).trans ((card_univ (α:=kernelGroup p)).le.trans (kernel_card p).le)))
  rw [←smul_eq_mul,←sum_const]
  refine sum_le_sum (fun g hg => Nat.pow_le_pow_left ?_ m)
  exact Nat.le_sub_one_of_lt (fixed_lt p g (mem_filter.mp hg).2)

lemma support_pos : 0 < #(based p) :=
  card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,send_one _⟩⟩

variable [Fintype K] {p}

lemma sign_ratio (h : ∀ x, p (j x)=x) :
    (#(signs p):ℝ)/(#(based p):ℝ) ≤ (factor K R)⁻¹ := by
  have hh : 0 < (#(based p):ℝ) := by exact_mod_cast support_pos p
  rw [factor,inv_div,div_le_div_iff₀ hh (mul_pos (by positivity) (centers_pos _)),
    ←based_card h,Nat.cast_mul]
  exact le_trans (le_of_eq (by ring)) (le_trans (mul_le_mul_of_nonneg_right
    (sign_count h) (show 0 ≤ (Fintype.card (SL K):ℝ)*(#(based p):ℝ) by positivity))
    (le_of_eq (by ring)))

end DSWBlock.Cover

end

end zAdjOrbitCost

section zAdjApproach

/-! The orbit fraction tends from above to at most the reciprocal of the cone factor. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {π : S →+* T} {ι : R →+* T} {τ : S →+* S} {ρ : T →+* T}
  {g : SL S} {u : SL T} {d : ℕ}
variable {K : Type} [Field K] {p : R →+* K} {j : K →+* R} {m : ℕ}

variable [Fintype R] [Fintype K]
open Filter
theorem orbit_ratio (h : ∀ x, p (j x)=x) (m : ℕ) :
    (orbitNumber p m:ℝ)/(Fintype.card (Arr R):ℝ)^m ≤ (factor K R)⁻¹ +
      (((Fintype.card (Arr R)-1:ℕ):ℝ)/(Fintype.card (Arr R):ℝ))^m := by
  have hb : 0 < (#(based p):ℝ) := by exact_mod_cast support_pos p
  have hc : 0 < (Fintype.card (Arr R):ℝ) := by positivity
  refine le_trans ?_ (add_le_add (sign_ratio h) le_rfl)
  rw [div_pow]
  field_simp
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (orbit_upper p m)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at hh
  linarith

theorem orbit_limit (h : ∀ x, p (j x)=x) (ε : ℝ) (hε : 0<ε) :
    ∃ m, (orbitNumber p m:ℝ)/(Fintype.card (Arr R):ℝ)^m ≤ (factor K R)⁻¹ + ε := by
  let r := ((Fintype.card (Arr R)-1:ℕ):ℝ)/(Fintype.card (Arr R):ℝ)
  have hr : 0 ≤ r := by unfold r;positivity
  have hl : r < 1 := by
    apply (div_lt_one (by positivity : 0<(Fintype.card (Arr R):ℝ))).mpr
    exact_mod_cast Nat.sub_lt (Fintype.card_pos (α:=Arr R)) one_pos
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hl).eventually
    (gt_mem_nhds hε)).exists
  exact ⟨m,(orbit_ratio h m).trans (add_le_add le_rfl (le_of_lt hm))⟩

end DSWBlock.Cover

end

end zAdjApproach

section zAdjRequirement

/-! The required number of independent horizontal tests is exactly the number of tuple orbits. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {π : S →+* T} {ι : R →+* T} {τ : S →+* S} {ρ : T →+* T}
  {g : SL S} {u : SL T} {d : ℕ}
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
    {κ : K →+* E} {V : K[X]} {N : Arr E}
open DSWBlock.Moment
variable [Fintype (AdjoinRoot V)]

lemma package_of_orbits (hx : X ∣ V) (T : Tower K V)
    (h : T.Evidence (orbitNumber (atZero hx))) : Packages V :=
  ⟨T,orbitNumber (atZero hx),orbit_limit (zero_section hx),h⟩

def PhaseCriterion : Prop :=
  ∀ r : ℕ, ∃ t : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    t ≤ Fintype.card K → Odd (Fintype.card K) → ∀ V : K[X], V.Monic → ∀ hx : X ∣ V,
    V.natDegree=r → V.Splits → ∀ [Fintype (AdjoinRoot V)],
      ∃ T : Tower K V, T.Evidence (orbitNumber (atZero hx))

theorem PhaseCriterion.infinite (h : PhaseCriterion) : AllInfinite := by
  apply AnalyticInput.infinite
  intro r
  obtain ⟨t,ht⟩ := h r
  refine ⟨t,fun K _ _ hk ho V hm hx hd hs _ => ?_⟩
  obtain ⟨T,hT⟩ := ht K hk ho V hm hx hd hs
  exact package_of_orbits hx T hT

end DSWBlock.Cover

end

end zAdjRequirement

section zPdUniversal

/-! Maps out of the quotient by all eliminated directions. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type} {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}
open Forms Forms.Koszul
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module K V]
    {A B₀ : Finset I} {e : Order I} {U : I → Module.End K (Bank w)}
    {cut : I → Set Ω} [Nonempty J]

def Factors (T : Bank w →ₗ[K] V) (P : Stage U e A s) :=
  ∀ x, T x=T (enter w s (P.proj x))

variable {T : Bank w →ₗ[K] V}

lemma Factors.reduce {P : Stage U e A s} {i : I} {a : Set Ω} {F : Pivot w s a}
    (h : Factors T P) (hi : i ∈ A) (hT : ∀ x, T (U i x)=0) (H : Leading F (P.op i)) :
    Factors T (P.shift hi H) := by
  intro x
  have hm (v : Rows w s) : T (enter w s (P.op i v))=0 := by
    rw [←P.compression hi,←h,hT]
  rw [h x]
  change T (enter w s (P.proj x)) =
    T (enter w s (embed w Set.inter_subset_left (H.project (P.proj x))))
  apply sub_eq_zero.mp
  rw [←map_sub,←map_sub,H.same,hm]

lemma Available.unique (g : Available U e B₀ cut) (hk : ∀ i ∉ B₀, ∀ x, T (U i x)=0)
    (hb : ∀ y : Rows w (region cut B₀), T (enter w _ y)=0)
    (h : B₀ ⊆ A) (P : Stage U e A (region cut A)) (hf : Factors T P)
    {n : ℕ} (hn : #A = #B₀+n) : ∀ x, T x=0 := by
  induction n generalizing A with
  | zero =>
    have ha := eq_of_subset_of_card_le h hn.le
    subst A
    exact fun x => (hf x).trans (hb _)
  | succ n ih =>
    obtain ⟨i,hi,h₀⟩ := exists_mem_notMem_of_card_lt_card (by omega : #B₀ < #A)
    obtain ⟨F,⟨H₁⟩⟩ := g A h P i hi h₀
    have he : B₀ ⊆ A.erase i := subset_erase.mpr ⟨h,h₀⟩
    have ha : #(A.erase i) = #B₀+n := by rw [card_erase_of_mem hi];omega
    have hh : ∀ Q : Stage U e (A.erase i) (region cut A ∩ cut i),
        Factors T Q → ∀ x, T x=0 := by
      rw [←region_erase]
      exact fun Q hQ => ih he Q hQ ha
    exact hh _ (hf.reduce hi (hk i h₀) H₁)

end DSWBlock.Phase.Dense

end

end zPdUniversal

section zPdNatural

/-! Uniqueness of reduced values and commutation with horizontal monomials. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type} {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}
open Forms Forms.Koszul
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module K V]
    {A B₀ : Finset I} {e : Order I} {U : I → Module.End K (Bank w)}
    {cut : I → Set Ω} [Nonempty J]

lemma Available.factors (g : Available U e B₀ cut) (h : Flat e univ U)
    (P : Stage U e B₀ (region cut B₀)) (T : Bank w →ₗ[K] V)
    (hk : ∀ i ∉ B₀, ∀ x, T (U i x)=0) : Factors T P := by
  let L := T - T.comp ((enter w _).comp P.proj)
  have hk' (i : I) (hi : i ∉ B₀) (x) : L (U i x) = 0 := by
    simp only [L,LinearMap.sub_apply,LinearMap.comp_apply,hk i hi,P.vanish i hi,map_zero,sub_zero]
  have hp (x : Rows w (region cut B₀)) : L (enter w _ x)=0 := by
    simp only [L,LinearMap.sub_apply,LinearMap.comp_apply,enter,P.fixes,sub_self]
  have hn : #(univ : Finset I) = #B₀ + (Fintype.card I - #B₀) := by
    rw [card_univ,Nat.add_sub_of_le (card_le_univ _)]
  have hz : ∀ Q : Stage U e univ Set.univ, Factors L Q → ∀ x, L x=0 := by
    have hr : region cut univ=Set.univ := Set.eq_univ_of_forall (fun _ i hi => (hi (mem_univ i)).elim)
    let M (u : Set Ω) := ∀ Q : Stage U e univ u, Factors L Q → ∀ x, L x=0
    exact (congrArg M hr).mp (fun Q hQ => g.unique hk' hp (subset_univ _) Q hQ hn)
  exact fun x => sub_eq_zero.mp (hz (Stage.first h) (fun _ => rfl) x)

lemma Available.natural (g : Available U e B₀ cut) (h : Flat e univ U)
    (P : Stage U e B₀ (region cut B₀)) (D : Module.End K (Bank w))
    (hc : ∀ i ∉ B₀, ∀ x, D (U i x)=U i (D x))
    (hd : ∀ y : Rows w (region cut B₀), Supported (region cut B₀) (D (enter w _ y))) (x : Bank w) :
    enter w _ (P.proj (D x)) = D (enter w _ (P.proj x)) := by
  have ht := g.factors h P (P.proj.comp D)
    (fun i hi v => by rw [LinearMap.comp_apply,hc i hi,P.vanish i hi]) x
  rw [LinearMap.comp_apply,LinearMap.comp_apply] at ht
  rw [ht,P.recover _ (hd _)]

end DSWBlock.Phase.Dense

end

end zPdNatural

section zPdLocality

/-! Locality in base variables follows from compatibility with multiplication. -/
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
variable {a W} [Nonempty J] {B : Finset I} {m : I → L (∅:Finset I)}
    (P : Stage (conn a W r ∅) e B (region (mask m) B))

def Along (B : Finset I) (v : L (∅:Finset I)) := ∀ i ∉ B, v.val i = 0

lemma locality (T : Module.End K (Space r ∅)) (u : L (∅:Finset I))
    (hc : ∀ m, Along B m → ∀ x, T (Mult r m x) = Mult r m (T x))
    (x : Space r ∅) (hx : ∀ v, (∀ i ∈ B, v.val i ≤ u.val i) → x.val v=0) :
    (T x).val u=0 := by
  induction B using Finset.induction_on generalizing x with
  | empty =>
    have hz : x=0 := Subtype.ext (funext fun v => hx v (by simp))
    rw [hz,map_zero];rfl
  | @insert i B hi ih =>
    let m := pos (∅:Finset I) (fun k => if k=i then (u.val i).toNat+1 else 0)
    have hm : u.val i < m.val i := by simp [m]
    have ha : Along (insert i B) m := fun k hk => by
      have hn : k≠i := fun h => hk (by simp [h])
      simp [m,hn]
    let y := dropBy r m x
    have hv : ∀ v, (∀ k ∈ B, v.val k ≤ u.val k) → (x - Mult r m y).val v=0 := by
      intro v h
      rw [Submodule.coe_sub,Pi.sub_apply]
      by_cases hl : v.val i ≤ u.val i
      · rw [off_at r m _ v (notMem_empty i) (hl.trans_lt hm),
          hx v (by simp only [Finset.forall_mem_insert];exact ⟨hl,h⟩),sub_zero]
      have hd : ∃ z, m+z=v := by
        apply divides.mpr
        intro k hk
        by_cases he : k=i
        · subst k
          have hn := u.property i (notMem_empty i)
          simp [m];omega
        simpa [m,he] using v.property k hk
      obtain ⟨z,rfl⟩ := hd
      rw [at_add,show y.val z=x.val (m+z) from rfl,sub_self]
    have h' := ih (fun d hd => hc d (fun k hk => hd k
      (fun h => hk (mem_insert_of_mem h)))) _ hv
    rw [map_sub,hc m ha,Submodule.coe_sub,Pi.sub_apply,off_at _ m _ u (notMem_empty i) hm,
      sub_zero] at h'
    exact h'

end DSWBlock.Phase.Grid

end

end zPdLocality

section zPdLinearity

/-! Reduction commutes with all powers of the base variables. -/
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
variable {a W} [Nonempty J] {B : Finset I} {m : I → L (∅:Finset I)}
    (P : Stage (conn a W r ∅) e B (region (mask m) B))

def Vertical (B : Finset I) (m : I → L (∅:Finset I)) :=
  ∀ i ∉ B, ∀ j ∈ B, (m i).val j=0

lemma stays (hp : Vertical B m) {v : L (∅:Finset I)} (hv : Along B v)
    (y : Rows (weights r ∅) (region (mask m) B)) :
    Supported (region (mask m) B) (Mult r v (enter _ _ y)) := by
  intro u hu
  by_cases h : ∃ w, v+w=u
  · obtain ⟨w,rfl⟩ := h
    rw [at_add]
    apply y.property.1 w
    refine fun hw => hu ?_
    intro i hi ht
    apply hw i hi
    apply divides.mpr
    intro j hj
    by_cases hb : j ∈ B
    · rw [hp i hi j hb]
      exact w.property j hj
    simpa [hv j hb] using divides.mp ht j hj
  exact off r _ _ _ h

def red : Module.End K (Space r ∅) :=
  (enter _ _).comp P.proj

lemma red_mult (H : Separated a W r B m) (hp : Vertical B m)
    (v : L (∅:Finset I)) (hv : Along B v) (x : Space r ∅) :
    red P (Mult r v x) = Mult r v (red P x) := by
  refine (H.available e).natural (flat a W r ∅ e) P (Mult r v) ?_ (stays hp hv) x
  intro i hi y
  apply mult_inj r (eps ∅ i)
  rw [mult_commute,restore,restore,expand,hv i hi,Int.cast_zero,zero_smul,add_zero]

lemma red_degree (i : I) (x : Rows (weights r ∅) (region (mask m) B)) :
    red P (degree r ∅ i (enter _ _ x)) = degree r ∅ i (enter _ _ x) := by
  apply P.recover
  intro v hv
  rw [degree_apply,supported_embed _ _ x v hv,mul_zero]

end DSWBlock.Phase.Grid

end

end zPdLinearity

section zPdLowerDegree

/-! Every logarithmic correction strictly raises the order in the base. -/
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
variable {a W} [Nonempty J] {B : Finset I} {m : I → L (∅:Finset I)}
    (P : Stage (conn a W r ∅) e B (region (mask m) B))

def orderAt (B : Finset I) (u : L (∅:Finset I)) := ∑ i ∈ B, (u.val i).toNat

omit [Fintype I] in
lemma smaller {u v w : L (∅:Finset I)} (hi : i ∈ B) (hiw : 0<w.val i)
    (h : ∀ j ∈ B, (w+v).val j ≤ u.val j) : orderAt B v < orderAt B u := by
  refine sum_lt_sum (fun j hj => Int.toNat_le_toNat ?_) ⟨i,hi,?_⟩
  · exact (le_add_of_nonneg_left (w.property j (notMem_empty j))).trans (h j hj)
  have hv := v.property i (notMem_empty i)
  have he := h i hi
  rw [add_at] at he
  omega

lemma aug_zero (H : Separated a W r B m) (hp : Vertical B m)
    (u : L (∅:Finset I)) (hi : i ∈ B)
    (x : Space r ∅) (hx : ∀ v, orderAt B v < orderAt B u → x.val v=0) :
    (red P (aug a W r ∅ i x)).val u = 0 := by
  rw [aug_apply,map_sum,Submodule.coe_sum,Finset.sum_apply]
  refine sum_eq_zero fun l _ => ?_
  by_cases h : W l i=0
  · simp [factor,h]
  rw [map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply]
  suffices (red P (Mult r (pos ∅ (W l)) x)).val u = 0 by rw [this,smul_zero]
  refine locality _ u (red_mult P H hp) _ ?_
  intro v hv
  by_cases hm : ∃ y, pos ∅ (W l)+y=v
  · obtain ⟨y,rfl⟩ := hm
    rw [at_add]
    exact hx y (smaller hi (by simp [Nat.pos_of_ne_zero h]) hv)
  exact off _ _ _ _ hm

end DSWBlock.Phase.Grid

end

end zPdLowerDegree

section zPdHorizontal

/-! Evaluation at the origin determines a horizontal section in arbitrary base dimension. -/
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
variable {a W} [Nonempty J] {B : Finset I} {m : I → L (∅:Finset I)}
    (P : Stage (conn a W r ∅) e B (region (mask m) B))

def AtOrigin (B : Finset I) (x : Space r ∅) := ∀ u, (∀ i ∈ B, u.val i=0) → x.val u=0

lemma red_euler (H : Separated a W r B m) (hp : Vertical B m)
    (x : ZeroSpace P.op B) (hi : i ∈ B) :
    red P (euler a W r ∅ i (enter _ _ x.val))=0 := by
  have ha : Along B (eps ∅ i) := fun j hj => by simp [eps_at,ne_of_mem_of_not_mem hi hj |>.symm]
  rw [← restore,red_mult P H hp _ ha,red,LinearMap.comp_apply,P.compression hi,x.property i hi,
    map_zero,map_zero]

theorem horizontal_zero (H : Separated a W r B m) (hp : Vertical B m)
    (x : ZeroSpace P.op B) (hx : AtOrigin B (enter _ _ x.val)) : x=0 := by
  have hz (u : L (∅:Finset I)) : (enter _ _ x.val).val u=0 := by
    induction u using WellFounded.induction (measure (orderAt B)).wf with
    | h u ih =>
      by_cases hc : ∀ i ∈ B, u.val i=0
      · exact hx u hc
      push Not at hc
      obtain ⟨i,hi,hne⟩ := hc
      have hm := red_euler P H hp x hi
      rw [euler_apply,map_add,red_degree] at hm
      have hv := congrArg (fun y : Space r ∅ => y.val u) hm
      simp only [Submodule.coe_add,Pi.add_apply,Submodule.coe_zero,Pi.zero_apply,
        degree_apply,aug_zero P H hp u hi _ ih,add_zero] at hv
      exact (mul_eq_zero.mp hv).resolve_left (Int.cast_ne_zero.mpr hne)
  exact Subtype.ext (Subtype.ext (funext hz))

end DSWBlock.Phase.Grid

end

end zPdHorizontal

section zPdMvAction

/-! An algebra of finite shift operators on the affine lattice. -/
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

abbrev Pol (I : Type) := MvPolynomial I K

def xmon (r : Radii J I) : Multiplicative (I →₀ ℕ) →* Module.End K (Space r ∅) where
  toFun u := Mult r (pos ∅ u.toAdd)
  map_one' := LinearMap.ext fun x => mult_zero r x
  map_mul' u v := by
    have ha : pos (∅:Finset I) (u*v).toAdd =
        pos ∅ u.toAdd + pos ∅ v.toAdd := by
      refine Subtype.ext (funext fun i => ?_)
      rw [add_at,pos_at,pos_at,pos_at,show (u*v).toAdd = u.toAdd + v.toAdd from rfl,Finsupp.add_apply,Nat.cast_add]
    change Mult r _ = Mult r _ * Mult r _
    rw [ha]
    exact LinearMap.ext fun x => mult_add r _ _ x

def op (r : Radii J I) : Pol I →ₐ[K] Module.End K (Space r ∅) :=
  AddMonoidAlgebra.lift K _ _ (xmon r)

lemma op_monomial (r : Radii J I) (u : I →₀ ℕ) (c : K) :
    op r (monomial u c) = c • Mult r (pos ∅ u) := AddMonoidAlgebra.lift_single (xmon r) u c

lemma op_X (r : Radii J I) (i : I) :
    op r (X i) = Mult r (eps ∅ i) := by
  change op r (monomial (Finsupp.single i 1) 1) = _
  rw [op_monomial,one_smul]
  congr 1
  refine Subtype.ext (funext fun k => ?_)
  by_cases he : k=i <;> simp [eps_at,he]

lemma op_C (r : Radii J I) (c : K) (x : Space r ∅) :
    op r (C c) x = c • x := by
  rw [C_apply,op_monomial,LinearMap.smul_apply]
  exact congrArg (c • ·) (mult_zero ..)

lemma op_comm (r : Radii J I) (p q : Pol I) (x : Space r ∅) :
    op r p (op r q x) = op r q (op r p x) := by
  rw [←Module.End.mul_apply,←map_mul,mul_comm,map_mul,Module.End.mul_apply]

end DSWBlock.Phase.Grid

end

end zPdMvAction

section zPdMvBasis

/-! An affine monomial basis and its coefficient functionals. -/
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

def oneRow (r : Radii J I) : Space r ∅ := ⟨fun u => if u=0 then 1 else 0,by
  refine ⟨by simp, fun j => ⟨1,zero_le_one,fun u => ?_⟩⟩
  by_cases h : u=0 <;> simp [h,weights]⟩

def mon (r : Radii J I) (u : L (∅:Finset I)) := Mult r u (oneRow r)

lemma mon_at (r : Radii J I) (u v : L (∅:Finset I)) :
    (mon r u).val v = if u=v then 1 else 0 := by
  unfold mon
  by_cases h : ∃ w, u+w=v
  · obtain ⟨w,rfl⟩ := h
    rw [at_add]
    change (if w=0 then (1:K) else 0) = _
    simp
  rw [off _ _ _ _ h,if_neg (show u≠v from fun e => h ⟨0,(add_zero _).trans e⟩)]

lemma mon_size (r : Radii J I) (j : J) (u : L (∅:Finset I)) :
    size j (mon r u) ≤ (weights r ∅ j u).val := by
  apply size_le (weights r ∅ j u).2.le
  intro v
  rw [mon_at]
  split_ifs with he
  · simp [he]
  simp [(weights r ∅ j u).2.le]

def realize (r : Radii J I) : Pol I →ₗ[K] Space r ∅ where
  toFun p := op r p (oneRow r)
  map_add' p q := by rw [map_add,LinearMap.add_apply]
  map_smul' c p := by rw [map_smul,LinearMap.smul_apply];rfl

lemma realize_monomial (r : Radii J I) (u : I →₀ ℕ) (c : K) :
    realize r (monomial u c) = c • mon r (pos ∅ u) := by
  unfold realize
  simp only [LinearMap.coe_mk,AddHom.coe_mk,op_monomial,LinearMap.smul_apply,mon]

lemma realize_mul (r : Radii J I) (p q : Pol I) :
    realize r (p*q) = op r p (realize r q) := by
  change op r (p*q) (oneRow r)=_
  rw [map_mul];rfl

end DSWBlock.Phase.Grid

end

end zPdMvBasis

section zPdMvEuler

/-! Logarithmic differentiation of realized affine polynomials. -/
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

lemma log_monomial (i : I) (u : I →₀ ℕ) (c : K) :
    X i * pderiv i (monomial u c) = (u i : K) • monomial u c := by
  rw [pderiv_monomial,←map_smul,smul_eq_mul]
  by_cases h : u i=0
  · simp [h]
  have he : Finsupp.single i 1 ≤ u := by
    intro k
    by_cases hk : k=i
    · simpa [hk] using Nat.one_le_iff_ne_zero.mpr h
    simp [hk]
  change monomial (Finsupp.single i 1) (1:K) * _ = _
  rw [monomial_mul_monomial,add_tsub_cancel_of_le he,one_mul,mul_comm]

lemma one_degree (r : Radii J I) (i : I) : degree r ∅ i (oneRow r)=0 := by
  refine Subtype.ext (funext fun u => ?_)
  rw [degree_apply]
  by_cases hu : u=0 <;> simp [hu,oneRow]

lemma degree_realize (r : Radii J I) (i : I) (p : Pol I) :
    degree r ∅ i (realize r p) = realize r (X i * pderiv i p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,map_add,mul_add,map_add]
  | monomial u c =>
    rw [log_monomial,map_smul,realize_monomial,map_smul,mon,degree_mult,one_degree,map_zero,
      zero_add,pos_at,Int.cast_natCast,smul_comm c]

lemma op_log (r : Radii J I) (i : I) (u : I →₀ ℕ) (c : K) :
    op r (X i * pderiv i (monomial u c)) = ((u i:K)*c) • Mult r (pos ∅ u) := by
  rw [log_monomial,map_smul,op_monomial,smul_smul]

end DSWBlock.Phase.Grid

end

end zPdMvEuler

section zPdMvPhase

/-! Writing the lifted phase as a finite polynomial gives an exact formula for the connection. -/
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

def mvPhase (a : A → K) (W : A → Index I) : Pol I :=
  ∑ l, monomial (Finsupp.equivFunOnFinite.symm (W l)) (dworkGamma pz*a l)

lemma aug_mv (r : Radii J I) (i : I) :
    op r (X i * pderiv i (mvPhase a W)) = aug a W r ∅ i := by
  rw [mvPhase,map_sum,mul_sum,map_sum,aug]
  apply sum_congr rfl
  intro l _
  rw [op_log]
  have hs : ⇑(Finsupp.equivFunOnFinite.symm (W l)) = W l :=
    Finsupp.equivFunOnFinite.apply_symm_apply _
  rw [hs]
  rfl

def twist (p : Pol I) (i : I) (f : Pol I) := pderiv i f + pderiv i p * f

lemma conn_mv (r : Radii J I) (i : I) (p : Pol I) :
    conn a W r ∅ i (realize r p) = realize r (twist (mvPhase a W) i p) := by
  apply mult_inj r (eps ∅ i)
  rw [restore,euler_apply,degree_realize,←aug_mv,←realize_mul,←map_add,←op_X,←realize_mul,
    twist,mul_add,mul_assoc]

end DSWBlock.Phase.Grid

end

end zPdMvPhase

section zPdMvRule

/-! Polynomial chain rule with a phase change. -/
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

lemma partial_pull (σ : I → Pol I) (i : I) (f : Pol I) :
    pderiv i (aeval σ f) = ∑ k, pderiv i (σ k) * aeval σ (pderiv k f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq,mul_add,sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,map_add,hp,mul_add,
      sum_add_distrib,pderiv_X]
    have h (k : I) :
        pderiv i (σ k) * (aeval σ p * aeval σ ((Pi.single k 1 : I → Pol I) j)) =
        if k=j then aeval σ p * pderiv i (σ j) else 0 := by
      by_cases hk : k=j
      · simp [hk,mul_comm]
      simp [hk,Pi.single_eq_of_ne (Ne.symm hk)]
    simp only [h,sum_ite_eq',mem_univ,ite_true,mul_sum]
    rw [add_right_inj]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

lemma twist_pull (σ : I → Pol I) (i : I) (p f : Pol I) :
    twist (aeval σ p) i (aeval σ f) = ∑ k, pderiv i (σ k) * aeval σ (twist p k f) := by
  simp only [twist,partial_pull,map_add, map_mul, mul_add,sum_add_distrib,sum_mul,mul_assoc]

end DSWBlock.Phase.Grid

end

end zPdMvRule

section zPdSmaller

/-! Strict shrinkage of all radii gives decay of weighted coefficients. -/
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


def Thin (s r : Radii Unit I) := ∀ i, (s () i).val < (r () i).val

omit [BasePrime] in
lemma Thin.control (H : Thin s r) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ i, (s () i).val ≤ b * (r () i).val := by
  suffices ∀ A : Finset I, ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧
      ∀ i ∈ A, (s () i).val ≤ b * (r () i).val by
    obtain ⟨b,hb,hu,he⟩ := this univ
    exact ⟨b,hb,hu,fun i => he i (mem_univ i)⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,zero_lt_one,by simp⟩
  | @insert k A hk ih =>
    obtain ⟨b,hb,hu,he⟩ := ih
    exact ⟨max b ((s () k).val/(r () k).val),hb.trans (le_max_left ..),
      max_lt hu ((div_lt_one (r () k).2).mpr (H k)),fun i hi => by
        rcases mem_insert.mp hi with h|h
        · subst i;exact (div_le_iff₀ (r () k).2).mp (le_max_right ..)
        exact (he i h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (r () i).2.le)⟩

omit [BasePrime] in
lemma coeff_le_ratio {b : ℝ} (hb : 0 ≤ b) (he : ∀ i, (s () i).val ≤ b * (r () i).val)
    (u : Index I) :
    (weights s ∅ () (pos ∅ u)).val ≤ b ^ total u * (weights r ∅ () (pos ∅ u)).val := by
  rw [weights_pos,weights_pos,total,←prod_pow_eq_pow_sum,←prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (s () i).2.le _) fun i _ => ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (s () i).2.le (he i) _

lemma Thin.decays (H : Thin s r) (x : Space r ∅) :
    Tendsto (fun u : Index I => ‖x.val (pos ∅ u)‖ * (weights s ∅ () (pos ∅ u)).val)
      cofinite (𝓝 0) := by
  obtain ⟨b,hb,hl,he⟩ := H.control
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hb hl).comp (total_tendsto I)).mul_const (size () x)
  rw [zero_mul] at ht
  refine squeeze_zero (fun u => mul_nonneg (norm_nonneg _) (weights s ∅ () _).2.le) (fun u => ?_) ht
  refine (mul_le_mul_of_nonneg_left (coeff_le_ratio hb he u) (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (digit_le ..) (pow_nonneg hb _)

end DSWBlock.Phase.Grid

end

end zPdSmaller
