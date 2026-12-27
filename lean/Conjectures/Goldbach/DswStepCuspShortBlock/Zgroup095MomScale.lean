import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup094AngleAll
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup093PdFeasible
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup073MeanSpace

section zMomScale

/-! Uniform control of all frequencies and all coefficients on a fixed finite support. -/
noncomputable section
open Finset Polynomial Filter
open scoped Classical
namespace DSWBlock.Moment
variable {S T : Finset ℂ} {z : ℂ} {f : Series} {w : ℂ → ℝ} {q Q D : ℝ} {d : ℕ}
variable {F : ℕ → Series} {A : ℕ → Finset ℂ} {M : ℕ → ℂ → ℝ}

def Growth (Q : ℝ) (f : Series) := ∀ d : ℕ, 0<d → ‖f d‖ ≤ Q^d

def price (Q : ℝ) (p : ℂ[X]) := ∑ i ∈ p.support, ‖p.coeff i‖ * Q^i

lemma price_pos (hQ : 0<Q) (p : ℂ[X]) : 0 ≤ price Q p :=
  sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (pow_pos hQ i).le

lemma Growth.read (h : Growth Q f) (p : ℂ[X]) (hd : 0<d) :
    ‖readout p d f‖ ≤ price Q p * Q^d := by
  rw [readout_apply,price,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,mul_assoc,←pow_add,add_comm i]
  exact mul_le_mul_of_nonneg_left (h (d+i) (by omega)) (norm_nonneg _)

lemma Represents.term (h : Represents S w f) (hg : Growth Q f) (hs : S ⊆ T)
    (hz : z ∈ S) (hd : 0<d) :
    |w z| * ‖z‖^d ≤ price Q (Lagrange.basis T id z) * Q^d := by
  have hh := hg.read (Lagrange.basis T id z) hd
  rw [←probe,h.probe_at hs hz hd,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh

lemma Represents.norm_le (h : Represents S w f) (hg : Growth Q f) (hQ : 0<Q)
    (hz : z ∈ S) (hw : w z ≠ 0) : ‖z‖ ≤ Q := by
  by_contra! hh
  obtain ⟨d,hd⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hQ).mpr hh)).eventually
      (eventually_gt_atTop (price Q (Lagrange.basis S id z) / |w z|)))).exists
  obtain ⟨hn,hd⟩ := hd
  rw [div_pow,div_lt_div_iff₀ (abs_pos.mpr hw) (pow_pos hQ _),mul_comm _ |w z|] at hd
  exact hd.not_ge (h.term hg (Subset.refl _) hz hn)

end DSWBlock.Moment

end

end zMomScale

section zMomExpense

/-! A positive multiplicity bound on the outside disk suffices at recurrent times. -/
noncomputable section
open Finset Polynomial Filter
open scoped Classical
namespace DSWBlock.Moment
variable {S T : Finset ℂ} {z : ℂ} {f : Series} {w : ℂ → ℝ} {q Q D : ℝ} {d : ℕ}
variable {F : ℕ → Series} {A : ℕ → Finset ℂ} {M : ℕ → ℂ → ℝ}

def positive (q : ℝ) (w : ℂ → ℝ) (z : ℂ) := if q < ‖z‖ then max (w z) 0 else 0
def cost (Q : ℝ) (T : Finset ℂ) (z : ℂ) := price Q (Lagrange.basis T id z) * Q / ‖z‖

lemma cost_pos (hQ : 0 < Q) (T : Finset ℂ) (z : ℂ) : 0 ≤ cost Q T z :=
  div_nonneg (mul_nonneg (price_pos hQ _) hQ.le) (norm_nonneg _)

lemma Represents.cost (h : Represents S w f) (hg : Growth Q f) (hs : S ⊆ T)
    (hz : z ∈ S) (h₀ : z ≠ 0) : |w z| ≤ cost Q T z := by
  rw [Moment.cost,le_div_iff₀ (norm_pos_iff.mpr h₀)]
  simpa using h.term hg hs hz one_pos

lemma Represents.charge (h : Represents S w f) (hg : Growth Q f) (hs : S ⊆ T)
    (hQ : 0 < Q) (hq : 0 < q) (hw : Support S w)
    (hz : z ∈ S) (hp : 0 ≤ (z^d).re) :
    ((w z : ℂ)*z^d).re ≤ positive q w z * Q^d + Moment.cost Q T z * q^d := by
  rw [Complex.re_ofReal_mul,positive]
  have hn (B : ℝ) (hb : ‖z‖ ≤ B) : (z^d).re ≤ B^d :=
    (Complex.re_le_norm _).trans (by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) hb _)
  split
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (cost_pos hQ _ _) (pow_pos hq d).le)
    exact mul_le_mul (le_max_left _ _) (hn Q (h.norm_le hg hQ hz (hw z hz).2)) hp (le_max_right _ _)
  rename_i h₁
  rw [zero_mul,zero_add]
  exact mul_le_mul ((le_abs_self _).trans (h.cost hg hs hz (hw z hz).1)) (hn q (le_of_not_gt h₁))
    hp (cost_pos hQ _ _)

lemma Represents.at_recurrence (h : Represents S w f) (hg : Growth Q f) (hs : S ⊆ T)
    (hQ : 0 < Q) (hq : 0 < q) (hw : Support S w) (hd : 0<d)
    (hp : ∀ z ∈ T, 0 ≤ (z^d).re) :
    (f d).re ≤ (∑ z ∈ S, positive q w z) * Q^d +
      (∑ z ∈ T, Moment.cost Q T z) * q^d := by
  rw [h d hd,Complex.re_sum]
  have hc := sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => cost_pos hQ T z)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (pow_pos hq d).le))
  rw [sum_mul,sum_mul,←sum_add_distrib]
  exact sum_le_sum fun z hz => h.charge hg hs hQ hq hw hz (hp z (hs hz))

end DSWBlock.Moment

end

end zMomExpense

section zMomBudget

/-! Passing from all normalized moments to a sharp sparse estimate without a lower trace bound. -/
noncomputable section
open Finset Polynomial Filter
open scoped Classical
namespace DSWBlock.Moment
variable {S T : Finset ℂ} {z : ℂ} {f : Series} {w : ℂ → ℝ} {q Q D : ℝ} {d : ℕ}
variable {F : ℕ → Series} {A : ℕ → Finset ℂ} {M : ℕ → ℂ → ℝ}

def Budget (q b : ℝ) (f : Series) : Prop :=
  ∃ (S : Finset ℂ) (w : ℂ → ℝ), Support S w ∧ Represents S w f ∧
    ∑ z ∈ S, positive q w z ≤ b

def Sparse (q Q D : ℝ) (x : ℕ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∃ d ≥ k, 0 < d ∧ x d ≤ D*Q^d + C*q^d

theorem sparse_estimate {b : ℕ → ℝ} {x : ℕ → ℝ}
    (hq : 0 < q) (hQ : 0 < Q) (hf : FiniteSpan F) (hg : ∀ l, Growth Q (F l))
    (hx : ∀ l d, 0 < d → x d ≤ (F l d).re)
    (hp : ∀ l, Budget q (b l) (F l))
    (hb : ∀ ε : ℝ, 0 < ε → ∃ l, b l ≤ D + ε) : Sparse q Q D x := by
  choose S w hs hm hv using hp
  obtain ⟨T,hT⟩ := common hf hm hs
  let C := ∑ z ∈ T, cost Q T z
  have hc : 0 ≤ C := sum_nonneg fun _ _ => cost_pos hQ _ _
  refine ⟨C+1,by positivity,fun k => ?_⟩
  obtain ⟨d,hd,hu⟩ := Cover.Weights.recurrence (fun z : ↥T => z.val) (k+1)
  have hd' : 0<d := by omega
  have hh (z : ℂ) (hz : z ∈ T) := hu ⟨z,hz⟩
  obtain ⟨l,hl⟩ := hb (q^d/Q^d) (by positivity)
  refine ⟨d,by omega,hd',(hx l d hd').trans ?_⟩
  refine ((hm l).at_recurrence (hg l) (hT l) hQ hq (hs l) hd' hh).trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right ((hv l).trans hl) (pow_pos hQ d).le)
    le_rfl) ?_
  change (D+q^d/Q^d)*Q^d + C*q^d ≤ _
  rw [add_mul,div_mul_cancel₀ _ (pow_pos hQ d).ne']
  linarith

end DSWBlock.Moment

end

end zMomBudget

section zMomStatistic

/-! Normalized moments of a finite-valued statistic. -/
noncomputable section
open Finset Polynomial Filter
open scoped Classical
namespace DSWBlock.Moment
variable {S T : Finset ℂ} {z : ℂ} {f : Series} {w : ℂ → ℝ} {q Q D : ℝ} {d : ℕ}
variable {F : ℕ → Series} {A : ℕ → Finset ℂ} {M : ℕ → ℂ → ℝ}
variable {B : ℕ} {Y : ℕ → Type} [∀ d, Fintype (Y d)] (v : ∀ d, Y d → ℕ)

def sample (B l : ℕ) : Series :=
  fun d => ∑ y, ((v d y : ℂ)/B)^l

def maximumCount (B d : ℕ) : ℝ :=
  ((univ.filter (fun y => v d y=B)).card : ℝ)

lemma sample_span (hv : ∀ d y, v d y ≤ B) : FiniteSpan (sample v B) := by
  let P : (Fin (B+1) → ℂ) →ₗ[ℂ] Series :=
    { toFun := fun u d => ∑ y, u ⟨v d y, Nat.lt_succ_of_le (hv d y)⟩
      map_add' := fun x y => funext fun d => sum_add_distrib
      map_smul' := fun c x => funext fun d => (Finset.mul_sum ..).symm }
  exact finite_span P (fun l i => ((i.val : ℂ)/B)^l) (fun _ => rfl)

lemma sample_growth (hv : ∀ d y, v d y ≤ B) (hB : 0 < B)
    (hs : ∀ d, 0<d → (Fintype.card (Y d):ℝ) ≤ Q^d) (l : ℕ) : Growth Q (sample v B l) := by
  intro d hd
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) ?_) ?_)
  · intro y _
    rw [norm_pow,norm_div,Complex.norm_natCast,Complex.norm_natCast]
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hv d y))
  simpa using hs d hd

lemma sample_majorizes (hB : 0 < B) (l d : ℕ) :
    maximumCount v B d ≤ (sample v B l d).re := by
  rw [sample,Complex.re_sum,maximumCount]
  have he (y : Y d) : (((v d y:ℂ)/B)^l).re = ((v d y:ℝ)/B)^l := by
    simpa only [Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_natCast] using (show (Complex.ofReal (((v d y:ℝ)/B)^l)).re = ((v d y:ℝ)/B)^l from rfl)
  simp_rw [he]
  rw [←nsmul_one,←sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun y => ((v d y:ℝ)/B)^l) (filter_subset (fun y => v d y=B) univ) (fun y _ _ => by positivity))
  exact sum_le_sum fun y hy => by
    rw [(mem_filter.mp hy).2,div_self (by positivity : (B:ℝ)≠0),one_pow]

end DSWBlock.Moment

end

end zMomStatistic

section zMomNormalize

/-! Normalizing the exponential sum and its positive spectral mass. -/
noncomputable section
open Finset Polynomial Filter
open scoped Classical
namespace DSWBlock.Moment
variable {S T : Finset ℂ} {z : ℂ} {f : Series} {w : ℂ → ℝ} {q Q D : ℝ} {d : ℕ}
variable {F : ℕ → Series} {A : ℕ → Finset ℂ} {M : ℕ → ℂ → ℝ}

variable {A : Type} [Nonempty A] {γ : A → ℂ} {m : A → ℤ} {U : Finset A} {C H : ℝ}

theorem normalize (hi : Function.Injective γ) (hC : 0<C)
    (hn : ∀ u ∈ U, γ u ≠ 0 ∧ m u ≠ 0)
    (he : ∀ d, 0<d → f d = ∑ u ∈ U, ((m u:ℂ)/C) * (γ u)^d)
    (hc : ((∑ u ∈ U.filter (fun u => q < ‖γ u‖), (m u).toNat : ℕ) : ℝ) ≤ H) :
    Budget q (H/C) f := by
  let w (z : ℂ) : ℝ := (m (Function.invFun γ z):ℝ)/C
  have hw (u : A) : w (γ u) = (m u:ℝ)/C := by
    simp [w,Function.leftInverse_invFun hi u]
  refine ⟨U.image γ,w,?_,?_,?_⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    rw [hw]
    exact ⟨(hn u hu).1,div_ne_zero (by exact_mod_cast (hn u hu).2) hC.ne'⟩
  · intro d hd
    rw [he d hd,sum_image hi.injOn]
    simp only [hw,Complex.ofReal_div,Complex.ofReal_intCast]
  rw [sum_image hi.injOn]
  refine le_trans ?_ (div_le_div_of_nonneg_right hc hC.le)
  rw [Nat.cast_sum,sum_div,sum_filter]
  refine sum_le_sum (fun u _ => ?_)
  rw [positive,hw]
  split
  · by_cases h : 0 ≤ m u
    · rw [max_eq_left (div_nonneg (by exact_mod_cast h) hC.le)]
      have he : ((m u).toNat : ℝ) = (m u : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
      rw [he]
    have hl : m u ≤ 0 := le_of_not_ge h
    rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hl) hC.le),
      Int.toNat_eq_zero.mpr hl,Nat.cast_zero,zero_div]
  exact le_rfl

end DSWBlock.Moment

end

end zMomNormalize

section zMomSpectral

/-! From integer traces and coupled auxiliary sums to a normalized moment estimate. -/
noncomputable section
open Finset Polynomial Filter
open scoped Classical
namespace DSWBlock.Moment
variable {S T : Finset ℂ} {z : ℂ} {f : Series} {w : ℂ → ℝ} {q Q D : ℝ} {d : ℕ}
variable {F : ℕ → Series} {A : ℕ → Finset ℂ} {M : ℕ → ℂ → ℝ}
open DSWBlock.Phase DSWBlock.Phase.Germ TgfqtLongProof.EvalSum Dwork
variable [BasePrime] {A I : Type} [Fintype I] [Fintype A] {s : ℕ → ℤ} {n c : ℕ}
  {a : A → FF pz d 1} {W : A → Index I} {C L : ℝ}

theorem spectral_budget (hd : 0<d) (P : AffineData a W n c)
    (ht : IntegerTrace (TgfqtLongProof.EvalSum.twisted a W ∅) s) (hD : 0<D) (hL : 0<L) (hC : 0<C)
    (hq : 0<q) (he : ∀ j : ℕ, 0<j → f j = (s j : ℂ)/C/(D:ℂ)^j)
    (H : ∀ k : ℕ, 1 ≤ k → Nonempty (Auxiliary a W k ((q*D)^k*L))) :
    Budget q ((c:ℝ)/C) f := by
  obtain ⟨r,⟨R⟩,hr⟩ := realization_near hd a W P.x P.close
  let U := R.standard hr ht
  obtain ⟨B,hB,hb⟩ := U.bound
  obtain ⟨T,hT,hv⟩ := signed_expansion U.g0 U.h0 U.entG U.entH s U.zero hB hb U.diff
  let γ (z : K) := arch (z⁻¹) / (D : ℂ)
  have hd' : (D:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have hi : Function.Injective γ := fun _ _ h => inv_injective (arch.injective
    ((div_left_inj₀ hd').mp h))
  refine normalize (m:=U.mult) (U:=T) hi hC ?_ ?_ ?_
  · intro z hz
    obtain ⟨hn,hv⟩ := (hT z).mp hz
    exact ⟨div_ne_zero (by simpa using inv_ne_zero hn : arch z⁻¹ ≠ 0) hd',hv⟩
  · intro j hj
    have hp := congrArg arch (hv j hj)
    simp only [map_intCast,map_sum,map_mul,map_pow] at hp
    rw [he j hj,hp,sum_div,sum_div]
    refine sum_congr rfl fun z _ => ?_
    unfold γ
    rw [div_pow]
    unfold Model.mult
    ring
  apply Nat.cast_le.mpr
  refine large_count hd P ht U (mul_pos hq hD) hL H _
    (fun z hz => ((hT z).mp (mem_filter.mp hz).1).1) ?_
  intro z hz
  have hv := (mem_filter.mp hz).2
  unfold γ at hv
  rwa [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD,lt_div_iff₀ hD] at hv

end DSWBlock.Moment

end

end zMomSpectral

section zMomCertificate

/-! A finite-field certificate for a sharp one-sided estimate on the maximum stratum. -/
noncomputable section
open Finset Polynomial Filter
open scoped Classical
namespace DSWBlock.Moment
variable {S T : Finset ℂ} {z : ℂ} {f : Series} {w : ℂ → ℝ} {q Q D : ℝ} {d : ℕ}
variable {F : ℕ → Series} {A : ℕ → Finset ℂ} {M : ℕ → ℂ → ℝ}
open DSWBlock.Phase DSWBlock.Phase.Germ TgfqtLongProof.EvalSum Dwork
variable [BasePrime] {A I : Type} [Fintype I] [Fintype A] {s : ℕ → ℤ} {n c : ℕ}
  {a : A → FF pz d 1} {W : A → Index I} {C L : ℝ}

structure Certificate (q C : ℝ) (c : ℕ) (f : Series) where
  d : ℕ
  hd : 0<d
  I : Type
  A : Type
  [fi : Fintype I]
  [fa : Fintype A]
  a : A → FF pz d 1
  W : A → Index I
  n : ℕ
  P : AffineData a W n c
  s : ℕ → ℤ
  trace : IntegerTrace (TgfqtLongProof.EvalSum.twisted a W ∅) s
  D : ℝ
  L : ℝ
  hD : 0<D
  hL : 0<L
  eqn : ∀ j : ℕ, 0<j → f j = (s j : ℂ)/C/(D:ℂ)^j
  chains : ∀ k : ℕ, 1 ≤ k → Nonempty (Auxiliary a W k ((q*D)^k*L))

lemma Certificate.budget (h : Certificate q C c f) (hq : 0<q) (hC : 0<C) :
    Budget q (c/C) f := by
  obtain @⟨d,hd,I,A,fi,fa,a,W,n,P,s,ht,D,L,hD,hL,he,hA⟩ := h
  exact spectral_budget hd P ht hD hL hC hq he hA

theorem statistic {Y : ℕ → Type} [∀ d, Fintype (Y d)] (v : ∀ d, Y d → ℕ)
    {B : ℕ} (hB : 0<B) (hq : 0<q) (hv : ∀ d y, v d y ≤ B)
    (hy : ∀ d, 0<d → (Fintype.card (Y d):ℝ) ≤ (q^2)^d)
    (b : ℕ → ℕ) (hb : ∀ ε : ℝ, 0 < ε → ∃ l, (b l:ℝ)/(B:ℝ)^l ≤ D + ε)
    (hp : ∀ l, Nonempty (Certificate q ((B:ℝ)^l) (b l) (sample v B l))) :
    Sparse q (q^2) D (maximumCount v B) := by
  refine sparse_estimate hq (pow_pos hq 2) (sample_span v hv)
    (sample_growth v hv hB hy) (fun l d _ => sample_majorizes v hB l d) ?_ hb
  intro l
  obtain ⟨P⟩ := hp l
  exact P.budget hq (by positivity)

end DSWBlock.Moment

end

end zMomCertificate

section zAdjChart

/-! An affine chart loses at most one line of the nilpotent cone. -/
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

variable [Fintype (AdjoinRoot V)] [Fintype (AdjoinRoot (V.map κ))]

lemma chart_count (hm : V.Monic) (hx : X ∣ V) (he : Fintype.card E=Fintype.card K^d) :
    #(scalarCone (powerHom κ) (V.map κ) d) ≤ Fintype.card E +
      #(univ.filter fun p => vote κ V p=Fintype.card (Arr (AdjoinRoot V))) := by
  let B := Fintype.card (Arr (AdjoinRoot V))
  let A := univ.filter fun p => vote κ V p=B
  have hs : scalarCone (powerHom κ) (V.map κ) d ⊆
      (univ.image infRay) ∪ (A.image chart) := by
    intro N hN
    obtain ⟨hn,hc⟩ := mem_filter.mp hN
    by_cases h : N.c=0
    · exact mem_union_left _ (mem_image.mpr ⟨N.b,mem_univ _,(infRay_bij hn h).symm⟩)
    have heq : chart (N.a/N.c,N.c) = N := (affRay_bij hn h).symm
    refine mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,?_⟩,heq⟩)
    rw [vote,heq]
    exact (influence_max (κ:=κ) hm hx hn he).2 hc
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le))
  exact card_image_le.trans (card_univ.le)

structure Tower (K : Type) [Field K] [Fintype K] (V : K[X]) where
  E : ℕ → Type
  [field : ∀ d, Field (E d)]
  [finite : ∀ d, Fintype (E d)]
  ι : ∀ d, K →+* E d
  [fin : ∀ d, Fintype (AdjoinRoot (V.map (ι d)))]
  card : ∀ d, 0<d → Fintype.card (E d)=Fintype.card K^d

instance (T : Tower K V) (n : ℕ) : Field (T.E n) := T.field n
instance (T : Tower K V) (n : ℕ) : Fintype (T.E n) := T.finite n
instance (T : Tower K V) (n : ℕ) : Fintype (AdjoinRoot (V.map (T.ι n))) := T.fin n

def Tower.values (T : Tower K V) (d : ℕ) := vote (T.ι d) V

end DSWBlock.Cover

end

end zAdjChart

section zAdjSparse

/-! A sparse estimate for maximum statistics implies the full cone criterion. -/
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
abbrev Pop (V : K[X]) [Fintype (AdjoinRoot V)] := Fintype.card (Arr (AdjoinRoot V))

variable (T : Tower K V)

lemma Tower.bound (hm : V.Monic) (hx : X ∣ V) (d : ℕ) (p : T.E d × T.E d) :
    T.values d p ≤ Pop V := vote_bound hm hx _

lemma Tower.cones (hm : V.Monic) (hx : X ∣ V)
    (hs : Sparse (Fintype.card K) ((Fintype.card K:ℝ)^2)
      (factor K (AdjoinRoot V))⁻¹ (maximumCount T.values (Pop V))) :
    SparseCone V := by
  let q := (Fintype.card K:ℝ)
  let a := factor K (AdjoinRoot V)
  have ha := factor_pos K (AdjoinRoot V)
  obtain ⟨C,hC,h⟩ := hs
  intro B hB
  refine ⟨a*(C+1),mul_pos ha (by positivity),fun k => ?_⟩
  obtain ⟨d,hd,hd',hv⟩ := h k
  have he := T.card d hd'
  refine ⟨d,hd,T.E d,_,_,T.ι d,he,?_⟩
  have hm' : ((scalarCone (powerHom (T.ι d)) (V.map (T.ι d)) d).card:ℝ) ≤
      (Fintype.card (T.E d):ℝ) + maximumCount T.values (Pop V) d := by
    unfold maximumCount
    exact_mod_cast chart_count (κ:=T.ι d) hm hx he
  have hq : 0≤q := Nat.cast_nonneg _
  have hb : q^d ≤ B^d := pow_le_pow_left₀ hq hB.le d
  rw [he,Nat.cast_pow] at hm' ⊢
  rw [←pow_mul,mul_comm 2 d,pow_mul] at hv
  refine (mul_le_mul_of_nonneg_left hm' ha.le).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) ha.le) ?_
  change a * (q^d+(a⁻¹*(q^d)^2+C*q^d)) ≤ (q^d)^2+a*(C+1)*B^d
  rw [mul_add,mul_add a (a⁻¹*_),←mul_assoc a a⁻¹,mul_inv_cancel₀ ha.ne',one_mul]
  linear_combination a*(C+1)*hb

end DSWBlock.Cover

end

end zAdjSparse

section zAdjCriterion

/-! A criterion for the original estimate solely in terms of the auxiliary phases and their affine counterparts. -/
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

def Tower.Evidence (T : Tower K V) (b : ℕ → ℕ) :=
  ∃ _p : Phase.BasePrime, letI := _p; ∀ l, Nonempty (Certificate (Fintype.card K) ((Pop V:ℝ)^l) (b l) (sample T.values (Pop V) l))

def Packages (V : K[X]) [Fintype (AdjoinRoot V)] :=
  ∃ (T : Tower K V) (b : ℕ → ℕ),
    (∀ ε : ℝ, 0 < ε → ∃ l, (b l:ℝ)/(Pop V:ℝ)^l ≤ (factor K (AdjoinRoot V))⁻¹ + ε) ∧
    T.Evidence b

lemma Packages.sparse (hm : V.Monic) (hx : X ∣ V) (h : Packages V) : SparseCone V := by
  obtain ⟨T,b,hb,p,hp⟩ := h
  letI := p
  refine T.cones hm hx (statistic T.values Fintype.card_pos (by positivity)
    (T.bound hm hx) ?_ b hb hp)
  intro d hd
  rw [Fintype.card_prod,T.card d hd,Nat.cast_mul,Nat.cast_pow,←sq,←pow_mul,
    ←pow_mul,mul_comm 2 d]

def AnalyticInput : Prop :=
  ∀ r : ℕ, ∃ t : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    t ≤ Fintype.card K → Odd (Fintype.card K) → ∀ V : K[X], V.Monic → X ∣ V →
    V.natDegree=r → V.Splits → ∀ [Fintype (AdjoinRoot V)], Packages V

theorem AnalyticInput.infinite (h : AnalyticInput) : AllInfinite := by
  apply SplitCones.infinite
  intro r
  obtain ⟨t,ht⟩ := h r
  exact ⟨t,fun K _ _ hk ho V hm hx hd hs _ => (ht K hk ho V hm hx hd hs).sparse hm hx⟩

end DSWBlock.Cover

end

end zAdjCriterion
