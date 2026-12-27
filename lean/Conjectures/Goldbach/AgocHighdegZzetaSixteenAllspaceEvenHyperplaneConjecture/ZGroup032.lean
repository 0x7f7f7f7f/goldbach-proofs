import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup001
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup031

-- SPDX-License-Identifier: Apache-2.0

section
-- Batch
open CMGold Real Finset
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

structure Batch where
  I : Type
  [finite : Fintype I]
  [ne : Nonempty I]
  u : I → Oˣ

instance Batch.indexFintype (U : Batch) : Fintype U.I := U.finite
instance Batch.indexNonempty (U : Batch) : Nonempty U.I := U.ne

namespace Batch

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {s t : ℝ} {m : ℕ} {U V : Batch}

def raw (U : Batch) (i : U.I) := (U.u i:O)

def safe (U : Batch) (m : ℕ) (t : ℝ) :=
  ∀ i, U.u i ∈ coneE (frozenLevel m) ∧ ‖emb (U.raw i)‖ ≤ exp t

def pair (U V : Batch) : Batch where
  I := U.I × V.I
  u i := U.u i.1 * V.u i.2

def neutral : Batch where
  I := Unit
  u _ := 1

lemma safe_neutral (m : ℕ) : neutral.safe m 0 := by
  intro i
  change (1:Oˣ) ∈ _ ∧ ‖emb ((1:Oˣ):O)‖ ≤ _
  simp [emb_one]

lemma safe.mono (h : U.safe m t) (ht : t ≤ s) : U.safe m s :=
  fun i => ⟨(h i).1, (h i).2.trans (exp_le_exp.mpr ht)⟩

lemma safe.pair (h : U.safe m t) (h' : V.safe m s) : (U.pair V).safe m (t+s) := by
  rintro ⟨i,j⟩
  refine ⟨(coneE _).mul_mem (h i).1 (h' j).1,?_⟩
  change ‖emb (U.raw i * V.raw j)‖ ≤ _
  rw [emb_mul,exp_add]
  exact (norm_mul_le _ _).trans (mul_le_mul (h i).2 (h' j).2 (norm_nonneg _) (exp_pos _).le)

def intensity (U : Batch) (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) :=
  score φ z U.raw ξ

lemma intensity_le (U : Batch) (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) :
    U.intensity φ z ξ ≤ 1 := by
  refine expect_le univ_nonempty fun i _ => ?_
  exact (RCLike.norm_expect_le (K:=ℂ)).trans
    (expect_le univ_nonempty fun _ _ => (ξ.norm_apply _).le)

lemma score_pair (U V : Batch) (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) :
    (U.pair V).intensity φ z ξ ≤ 𝔼 j, U.intensity φ (z*V.raw j) ξ := by
  unfold intensity score
  rw [expect_comm (s:=univ) (t:=univ) (f:=fun j i => wave φ (z*V.raw j) U.raw i ξ)]
  refine expect_le_expect fun i _ => ?_
  let F (y : U.I × V.I) := ξ (φ (z*direction i*(U.raw y.1 * V.raw y.2 - 1)))
  have he (j : V.I) : ‖𝔼 x, F (x,j)‖ = wave φ (z*V.raw j) U.raw i ξ := by
    have hh (x : U.I) : F (x,j) =
        ξ (φ (z*V.raw j*direction i*(U.raw x-1))) * ξ (φ (z*direction i*(V.raw j-1))) := by
      rw [← AddChar.map_add_eq_mul,← map_add]
      unfold F
      congr 2
      ring
    simp only [hh,← expect_mul,norm_mul,AddChar.norm_apply,mul_one,wave]
  change ‖𝔼 y, F y‖ ≤ _
  rw [← univ_product_univ,expect_product,expect_comm]
  exact (RCLike.norm_expect_le (K:=ℂ)).trans_eq (expect_congr rfl fun j _ => he j)

omit [Fintype G] in
lemma pair_swap (U V : Batch) (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) :
    (U.pair V).intensity φ z ξ = (V.pair U).intensity φ z ξ := by
  refine expect_congr rfl fun i _ => congrArg norm ?_
  refine Fintype.expect_equiv (Equiv.prodComm _ _) _ _ fun x => ?_
  change ξ (φ (z*direction i*(U.raw x.1 * V.raw x.2-1))) =
    ξ (φ (z*direction i*(V.raw x.2 * U.raw x.1-1)))
  rw [mul_comm (U.raw _)]

end Batch
end
end Sixteen.Front

end

section
-- Covers
open CMGold Real Finset
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

namespace Batch
variable {s t : ℝ} {m : ℕ} {U V W : Batch}

/-- The larger sample can be estimated by averaging shifted copies of the smaller one. -/
def Covers (U V : Batch) (m : ℕ) (t : ℝ) :=
  ∃ L : Batch, L.safe m t ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G]
    (φ : O →+ G) (z : O) (ξ : AddChar G ℂ),
    U.intensity φ z ξ ≤ 𝔼 i, V.intensity φ (z*L.raw i) ξ

lemma Covers.refl (U : Batch) (m : ℕ) : U.Covers U m 0 := by
  refine ⟨neutral,safe_neutral m,?_⟩
  intro G hG ft φ z ξ
  refine le_expect univ_nonempty fun i _ => ?_
  simp [raw,neutral]

lemma Covers.left (U : Batch) (h : V.safe m t) : (U.pair V).Covers U m t :=
  ⟨V,h,fun φ z ξ => score_pair _ _ φ z ξ⟩

lemma Covers.right (V : Batch) (h : U.safe m t) : (U.pair V).Covers V m t :=
  ⟨U,h,fun φ z ξ => (pair_swap _ _ φ z ξ).trans_le (score_pair _ _ φ z ξ)⟩

lemma Covers.mono (h : U.Covers V m t) (hs : t ≤ s) : U.Covers V m s := by
  obtain ⟨b,hb,h⟩ := h
  exact ⟨b,hb.mono hs,h⟩

lemma Covers.trans (h : U.Covers V m t) (h' : V.Covers W m s) : U.Covers W m (t+s) := by
  obtain ⟨L,hL,h⟩ := h
  obtain ⟨R,hR,h'⟩ := h'
  refine ⟨L.pair R,hL.pair hR,?_⟩
  intro G hG ft φ z ξ
  refine (h φ z ξ).trans ?_
  change _ ≤ 𝔼 i : L.I × R.I, W.intensity φ (z*(L.raw i.1*R.raw i.2)) ξ
  rw [← univ_product_univ,expect_product]
  refine expect_le_expect fun i _ => ?_
  simp_rw [← mul_assoc]
  exact h' φ (z*L.raw i) ξ

end Batch
end
end Sixteen.Front

end

section
-- Twist
open CMGold Real Finset
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {G : Type} [AddCommGroup G] {φ : O →+ G} {z : O} {θ : Freq}
  {s : Finset (AddChar G ℂ)} {ρ : AddChar G ℂ → Freq} {Q B H : ℕ} {D L : ℝ}

def twistPhase (a : Oˣ) (θ : Freq) := θ.compAddMonoidHom (AddMonoidHom.mulLeft (a:O))
lemma twistPhase_apply (a : Oˣ) (θ : Freq) (x : O) : twistPhase a θ x = θ (a*x) := rfl

lemma twistPhase_inj (a : Oˣ) : Function.Injective (twistPhase a) := by
  intro f g h
  ext x
  have he := DFunLike.congr_fun h ((↑a⁻¹:O)*x)
  simpa only [twistPhase_apply,← mul_assoc,Units.mul_inv,one_mul] using he

lemma FinitePhase.twistPhase {f : Freq} (h : FinitePhase Q f) (a : Oˣ) :
    FinitePhase Q (Front.twistPhase a f) := by
  obtain ⟨I,hI,hq,h⟩ := h
  exact ⟨I,hI,hq,fun x y hxy => h _ _
    (show (a:O)*x-(a:O)*y ∈ I by rw [← mul_sub]; exact I.mul_mem_left _ hxy)⟩

def spanRadius (L : ℝ) (B : ℕ) := geoConst K * (geoConst K * exp L) * B

lemma twistPhase_bound {a : Oˣ} (ha : ‖emb (a:O)‖ ≤ exp L)
    (hb : spanRadius L B ≤ H) {x : O} (hx : ht x ≤ B) : ht ((a:O)*x) ≤ H := by
  have hg := geoConst_pos K
  refine (ht_mul_le _ _).trans (le_trans ?_ hb)
  have hu := (ht_le_norm_emb _).trans (mul_le_mul_of_nonneg_left ha hg.le)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu hg.le) hx (ht_nonneg x) (by positivity)

lemma Approx.twistPhase (h : Approx H Q θ ρ (pull φ z) s D) {a : Oˣ}
    (ha : ‖emb (a:O)‖ ≤ exp L) (hb : spanRadius L B ≤ H)
    {d : Finset (AddChar G ℂ)} (hd : d ⊆ s) :
    Approx B Q (Front.twistPhase a θ) (fun ξ => Front.twistPhase a (ρ ξ)) (pull φ (z*a)) d D := by
  intro ξ hξ
  obtain ⟨h₁,h₂,h₃⟩ := h ξ (hd hξ)
  refine ⟨h₁.twistPhase _,?_,(Nat.cast_le.mpr (card_le_card ?_)).trans h₃⟩
  · intro x hx
    have ht := h₂ _ (twistPhase_bound ha hb hx)
    simp only [pull_eval,mul_apply,twistPhase_apply,mul_assoc] at ht ⊢
    exact ht
  intro η hη
  obtain ⟨hη,he⟩ := mem_filter.mp hη
  exact mem_filter.mpr ⟨hd hη,twistPhase_inj a he⟩

end
end Sixteen.Front

end

section
-- Transport
open Real CMGold Finset
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

variable {J I : Type} [Fintype J] [Nonempty J]
  {s : Finset I} {M N t d : ℝ}

lemma high_transfer {g : J → I → ℝ}
    (hg : ∀ j, ∀ i ∈ s, g j i ≤ 1) (ht : 0 ≤ t)
    (hh : ∀ i ∈ s, t+d ≤ 𝔼 j, g j i)
    (hM : ∀ j, ((s.filter fun i => t ≤ g j i).card:ℝ) ≤ M) :
    s.card * d ≤ M := by
  let f (j : J) (i : I) : ℝ := if t ≤ g j i then 1 else 0
  have hp (i) (hi : i ∈ s) : d ≤ 𝔼 j, f j i := by
    have he : (𝔼 j, g j i) ≤ 𝔼 j, (t + f j i) := by
      refine expect_le_expect fun j _ => ?_
      unfold f
      split
      · exact (hg j i hi).trans (le_add_of_nonneg_left ht)
      · rename_i he; simpa using (not_le.mp he).le
    rw [expect_add_distrib,Fintype.expect_const] at he
    exact le_of_add_le_add_left ((hh i hi).trans he)
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum hp).trans ?_
  rw [← expect_sum_comm]
  refine expect_le univ_nonempty fun j _ => ?_
  simpa only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using hM j

namespace Batch
variable {G : Type} [AddCommGroup G] [Fintype G]
  {φ : O →+ G} {z : O} {U V : Batch}
  {m Q H : ℕ} {γ δ D r L : ℝ} {θ : Freq} {ρ : AddChar G ℂ → Freq}
  {s : Finset (AddChar G ℂ)}

lemma Covers.transfer (hc : U.Covers V m L) (h : Damped V.u γ δ t)
    (hb : spanRadius L (horizon t) ≤ H) (hq : Q ≤ exp (4*t))
    (hu : ∀ x, ‖θ x‖ = 1) (hD : 0 ≤ D)
    (ha : Approx H Q θ ρ (pull φ z) s D)
    (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hs : s ⊆ spectrum U.u (γ+r^3+d) φ z) :
    s.card * d ≤ exp (8*t*exponent δ r)*D := by
  obtain ⟨R,hR,hc⟩ := hc
  refine high_transfer (g:=fun i ξ => V.intensity φ (z*R.raw i) ξ)
    (t:=γ+r^3) (fun i ξ _ => intensity_le _ _ _ _) (by positivity)
    (fun ξ hξ => (mem_filter.mp (hs hξ)).2.trans (hc φ z ξ)) ?_
  intro i
  refine h.counting (φ:=φ) (z:=z*R.raw i) hq
    (θ:=twistPhase (R.u i) θ) (fun _ => hu _) hD
    (ha.twistPhase (hR i).2 hb (filter_subset _ _)) hr ?_
  intro ξ hξ
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hξ).2⟩

end Batch
end
end Sixteen.Front

end

section
-- BatchScale
open Finset CMGold Real Filter
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {m : ℕ} {γ δ ε t : ℝ} {z : O}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem sample_at_scale (hm : 0 < m) (hγ : 0 < γ) (hd : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∃ U : Batch, U.safe m ((1+δ)*t) ∧ Damped U.u γ δ t := by
  obtain ⟨E,Z,L,hE,hZ,hL,hs⟩ := scheme hm (show 3 ≤ 3 by decide) hγ hd
    (show 0 < 2*δ by positivity)
  obtain ⟨k,hk⟩ := bandwidth hd
  have hT : Tendsto (fun t : ℝ => 4*t) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ), hT.eventually hs,hk,
    (tendsto_id.const_mul_atTop hd).eventually (eventually_ge_atTop E),
    horizon_bound hd,buffer_small (geoConst K*(4*L)) E hd]
    with t ht h hkb ht' hh hbound
  have hsum : ∑ _ : Fin 4, t = 4*t := by simp
  obtain ⟨I,ft,ne,u,hu,hc,hp⟩ := h (fun _ => t)
    (by rw [hsum]; positivity) hsum.le
  let _ : Fintype I := ft
  rw [hsum] at hc
  let _ : Nonempty I := ne
  let U : Batch := {I:=I, u:=u}
  change E ≤ δ * t at ht'
  have hs : U.safe m ((1+δ)*t) := fun i => ⟨hu.1 i, (hu.unit_norm i).trans
    (exp_le_exp.mpr (by linarith only [ht']))⟩
  refine ⟨U,hs,?_,hh⟩
  intro G hG ftG φ w s B hB D hD hd' r hr hs'
  have hv : ∀ W, Inside m u (L*(4*t)) W → ∀ x ∈ W, CMGold.ht x ≤ size δ t := by
    intro W hw x hx
    have he := hu.word_norm hw (by positivity) hx
    refine (ht_le_norm_emb _).trans ((mul_le_mul_of_nonneg_left he (geoConst_pos K).le).trans ?_)
    exact (le_of_eq (by ring)).trans (hbound.le.trans (size_floor δ t))
  refine (hp.packing hZ (by positivity) hr hc φ w s hv hd' hD
    (size_pos δ t) (hkb.2 _ hB) hs').trans ?_
  rw [← mul_assoc,show 8*((1+4*δ)*t) = (2*δ)*(4*t)+8*((1+3*δ)*t) by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkb.1 (exp_pos _).le) hD

end
end Sixteen.Front

end

section
-- Factors
open Real CMGold Finset Filter
open scoped Classical
namespace Sixteen.Front
noncomputable section

namespace Batch
variable {m : ℕ} {γ δ T t L K' : ℝ} {U V : Batch}

def Layer (U : Batch) (m : ℕ) (γ δ T t : ℝ) :=
  ∃ V : Batch, Damped V.u γ δ t ∧ U.Covers V m (T-(1+δ)*t)

lemma Layer.mono (h : U.Layer m γ δ T t) (hT : T ≤ K') : U.Layer m γ δ K' t := by
  obtain ⟨R,hR,h⟩ := h
  exact ⟨R,hR,h.mono (by linarith only [hT])⟩

lemma Layer.pairLeft (h : U.Layer m γ δ T t) (hV : V.safe m L) :
    (U.pair V).Layer m γ δ (T+L) t := by
  obtain ⟨R,hR,h⟩ := h
  exact ⟨R,hR,((Covers.left U hV).trans h).mono (by linarith)⟩

lemma Layer.pairRight (h : V.Layer m γ δ L t) (hU : U.safe m T) :
    (U.pair V).Layer m γ δ (T+L) t := by
  obtain ⟨R,hR,h⟩ := h
  exact ⟨R,hR,((Covers.right V hU).trans h).mono (by linarith)⟩

lemma Layer.single (m : ℕ) (h : Damped U.u γ δ t) : U.Layer m γ δ ((1+δ)*t) t :=
  ⟨U,h,(Covers.refl _ _).mono (sub_self _).ge⟩

def Layers (U : Batch) (m : ℕ) (γ δ T : ℝ) (d : Finset ℝ) :=
  U.safe m T ∧ ∀ t ∈ d, U.Layer m γ δ T t

lemma combine (d : Finset ℝ)
    (ha : ∀ t ∈ d, ∃ U : Batch, U.safe m ((1+δ)*t) ∧ Damped U.u γ δ t) :
    ∃ U : Batch, U.Layers m γ δ (∑ t ∈ d, (1+δ)*t) d := by
  induction d using Finset.induction_on with
  | empty => exact ⟨neutral,by simp [Layers,safe_neutral]⟩
  | @insert a d had ih =>
    obtain ⟨U,hU,hu⟩ := ha _ (mem_insert_self a d)
    obtain ⟨V,hV,hv⟩ := ih (fun x hx => ha x (mem_insert_of_mem hx))
    rw [sum_insert had]
    refine ⟨U.pair V,hU.pair hV,?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact (Layer.single m hu).pairLeft hV
    · exact (hv t ht).pairRight hU

theorem layers_at_scale (hm : 0 < m) (hγ : 0 < γ) (hd : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ d : Finset ℝ, (∀ t ∈ d, R ≤ t) →
      ∃ U : Batch, U.Layers m γ δ (∑ t ∈ d, (1+δ)*t) d := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (sample_at_scale hm hγ hd)
  exact ⟨max R 1,le_max_right _ _,fun d h =>
    combine d (fun x hx => hR x ((le_max_left _ _).trans (h _ hx)))⟩

end Batch
end
end Sixteen.Front

end

section
-- ScaleNet
open Real Finset Filter
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {δ R T : ℝ}

/-- A finite geometric list of logarithmic lengths whose sum is bounded in
   terms of its last member. -/
def Net (δ R T : ℝ) (d : Finset ℝ) :=
  (∀ t ∈ d, R ≤ t ∧ t ≤ T) ∧ (∑ t ∈ d, (1+δ)*t)*δ ≤ (1+δ)^2*T ∧
    ∀ r : ℝ, R ≤ r → r ≤ T → ∃ t ∈ d, r ≤ t ∧ t ≤ (1+δ)*r

lemma net_one (hd : 0 < δ) (hr : 0 ≤ R) (h : R ≤ T) (hl : T ≤ (1+δ)*R) :
    Net δ R T {T} := by
  refine ⟨by simp [h],?_,fun r h₁ h₂ =>
    ⟨T,mem_singleton_self _,h₂,hl.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))⟩⟩
  rw [sum_singleton]
  linarith only [mul_nonneg (by positivity : 0 ≤ 1+δ) (hr.trans h)]

lemma net_add (hd : 0 < δ) (hr : 0 < R) (h : R ≤ T)
    {d : Finset ℝ} (hi : Net δ R (T/(1+δ)) d) :
    Net δ R T (insert T d) := by
  have he : T/(1+δ) < T := by
    apply div_lt_self (hr.trans_le h); linarith
  have hn : T ∉ d := fun ht => he.not_ge (hi.1 _ ht).2
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨h,le_rfl⟩
    exact ⟨(hi.1 _ ht).1, (hi.1 _ ht).2.trans he.le⟩
  · rw [sum_insert hn]
    have hh : (1+δ)^2*(T/(1+δ)) = (1+δ)*T := by
      have h' : 0 < 1+δ := by positivity
      field_simp
    linarith only [hi.2.1,hh]
  intro r h₁ h₂
  by_cases hb : r ≤ T/(1+δ)
  · obtain ⟨x,hx,hx'⟩ := hi.2.2 r h₁ hb
    exact ⟨x,mem_insert_of_mem hx,hx'⟩
  exact ⟨T,mem_insert_self _ _,h₂,(div_lt_iff₀' (by positivity)).mp (not_le.mp hb) |>.le⟩

theorem net_exists (hd : 0 < δ) (hr : 0 < R) (h : R ≤ T) :
    ∃ d, Net δ R T d := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (T/R) (show 1 < 1+δ by linarith)
  rw [div_lt_iff₀ hr] at hn
  induction n generalizing T with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact (hn.not_ge h).elim
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hn
    by_cases h' : T ≤ (1+δ)*R
    · exact ⟨_,net_one hd hr.le h h'⟩
    obtain ⟨d,hd'⟩ := ih (T:=T/(1+δ))
      ((le_div_iff₀' (by positivity)).mpr (not_le.mp h').le) ((div_lt_iff₀' (by positivity)).mpr hn)
    exact ⟨_,net_add hd hr h hd'⟩

end
end Sixteen.Front

end

section
-- ScaleSeries
open Real Finset Filter
open scoped Classical
namespace Sixteen.Front
noncomputable section

namespace Batch
variable {m : ℕ} {γ δ R T t : ℝ} {U V : Batch}

def Ladder (U : Batch) (m : ℕ) (γ δ R T : ℝ) :=
  U.safe m ((1+2*δ)*T) ∧ U.Layer m γ δ ((1+2*δ)*T) T ∧
    ∀ r : ℝ, R ≤ r → (1+δ)^2*r ≤ δ^2*T →
      ∃ t, r ≤ t ∧ t ≤ (1+δ)*r ∧ U.Layer m γ δ ((1+2*δ)*T) t

lemma ladder_one (hd : 0 < δ) (hr : 0 < R)
    (ht : (1+δ)^2*R ≤ δ^2*T)
    (h : ∀ x : ℝ, R ≤ x → ∃ U : Batch, U.safe m ((1+δ)*x) ∧ Damped U.u γ δ x) :
    ∃ U, Ladder U m γ δ R T := by
  let L := δ^2*T/(1+δ)^2
  have hL : R ≤ L := (le_div_iff₀' (by positivity)).mpr ht
  have hT : R ≤ T := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    linarith only [ht,mul_nonneg (by positivity : 0 ≤ 1+2*δ) hr.le]
  obtain ⟨d,hd₀,hd₁,hd₂⟩ := net_exists hd hr hL
  obtain ⟨V,hV,hv⟩ := combine d (fun x hx => h x (hd₀ x hx).1)
  obtain ⟨U,hU,hu⟩ := h T hT
  have hs : (1+δ)*T + (∑ t ∈ d, (1+δ)*t) ≤ (1+2*δ)*T := by
    have hh : (1+δ)^2 * L = δ^2*T := by unfold L; field_simp
    apply le_of_mul_le_mul_right _ hd
    linarith only [hd₁,hh]
  refine ⟨U.pair V,(hU.pair hV).mono hs,
    ((Layer.single m hu).pairLeft hV).mono hs,?_⟩
  intro r h₁ h₂
  obtain ⟨x,hx,hx₁,hx₂⟩ := hd₂ r h₁ ((le_div_iff₀' (by positivity)).mpr h₂)
  exact ⟨x,hx₁,hx₂,((hv x hx).pairRight hU).mono hs⟩

theorem ladder (hm : 0 < m) (hγ : 0 < γ) (hd : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ T : ℝ in atTop, ∃ U : Batch, U.Ladder m γ δ R T := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (sample_at_scale hm hγ hd)
  refine ⟨max R 1,le_max_right _ _,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop (sq_pos_of_pos hd)).eventually
    (eventually_ge_atTop ((1+δ)^2*max R 1))] with T ht
  exact ladder_one hd (zero_lt_one.trans_le (le_max_right _ _)) ht
    (fun x hx => hR x ((le_max_left _ _).trans hx))

end Batch
end
end Sixteen.Front

end

section
-- InnerScale
open Real Finset Filter CMGold
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {m Q H : ℕ} {γ δ T t D a d : ℝ} {G : Type} [AddCommGroup G] [Fintype G]
  {φ : O →+ G} {z : O} {U : Batch} {θ : Freq} {ρ : AddChar G ℂ → Freq}
  {s : Finset (AddChar G ℂ)}

def Room (δ T : ℝ) (H : ℕ) :=
  (geoConst K)^2 * exp ((1+2*δ)*T) ≤ H

lemma room_eventually (hd : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ H : ℕ, exp ((1+3*δ)*T) ≤ H → Room δ T H := by
  filter_upwards [beats hd (geoConst K^2)] with T h H hH
  unfold Room
  refine le_trans ?_ hH
  rw [show (1+3*δ)*T = δ*T + (1+2*δ)*T by ring,exp_add]
  exact mul_le_mul_of_nonneg_right h (exp_pos _).le

lemma Room.turn (h : Room δ T H) {V : Batch} (hv : Damped V.u γ δ t)
    (hd : 0 ≤ δ) (ht : 0 ≤ t) :
    spanRadius ((1+2*δ)*T-(1+δ)*t) (horizon t) ≤ H := by
  have hg := geoConst_pos K
  refine le_trans ?_ h
  unfold spanRadius
  refine (mul_le_mul_of_nonneg_left hv.2 (by positivity)).trans ?_
  rw [← mul_assoc (geoConst K),mul_assoc ((geoConst K)*(geoConst K)),← exp_add,← sq]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [mul_nonneg hd ht])) (sq_nonneg _)

lemma Batch.Layer.count (hc : U.Layer m γ δ ((1+2*δ)*T) t)
    (hd : 0 ≤ δ) (ht : 0 ≤ t) (hb : Room δ T H) (hq : Q ≤ exp (4*t))
    (hu : ∀ x, ‖θ x‖ = 1) (hD : 0 ≤ D)
    (ha : Approx H Q θ ρ (pull φ z) s D)
    (hγ : 0 ≤ γ) (hr : 0 ≤ a) (hs : s ⊆ spectrum U.u (γ+a^3+d) φ z) :
    s.card * d ≤ exp (8*t*exponent δ a)*D := by
  obtain ⟨V,hV,h⟩ := hc
  exact h.transfer hV (hb.turn hV hd ht) hq hu hD ha hγ hr hs

lemma exponent_nn (hd : 0 ≤ δ) (ha : a ≤ 1) : 0 ≤ exponent δ a := by
  rw [exponent,sub_nonneg,div_le_iff₀ (by positivity)]
  linarith only [ha,hd,sq_nonneg δ]

variable {R x : ℝ}

lemma Batch.Ladder.count (hc : U.Ladder m γ δ R T)
    (hd : 0 ≤ δ) (hR : 0 ≤ R) (h₁ : R ≤ x) (h₂ : (1+δ)^2*x ≤ δ^2*T)
    (hb : Room δ T H) (hq : Q ≤ exp (4*x))
    (hu : ∀ y, ‖θ y‖ = 1) (hD : 0 ≤ D)
    (ha : Approx H Q θ ρ (pull φ z) s D)
    (hγ : 0 ≤ γ) (hr : 0 ≤ a) (hr' : a ≤ 1) (hs : s ⊆ spectrum U.u (γ+a^3+d) φ z) :
    s.card * d ≤ exp (8*x*((1+δ)*exponent δ a))*D := by
  obtain ⟨t,ht,ht',hl⟩ := hc.2.2 x h₁ h₂
  have hqt := hq.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)))
  refine (hl.count hd ((hR.trans h₁).trans ht) hb hqt hu hD ha hγ hr hs).trans ?_
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hD
  linarith only [mul_le_mul_of_nonneg_right ht' (exponent_nn hd hr')]

end
end Sixteen.Front

end

section
-- LocalTest
open Real CMGold Finset
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

variable {H B : ℕ} {f g θ : Freq}
lemma cube_ht {x : O} (hx : x ∈ cubeBase H) : ht x ≤ H := by
  have hn := card_pos.mpr (show (cubeBase H).Nonempty from ⟨x,hx⟩)
  rw [cube_card] at hn
  have hp : 0 < H := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
  have hz : (0:O) ∈ cubeBase H := (cube_mem H 0).mpr (by simp [coord,hp])
  simpa using coneCell_ht (h := H) (n := 0) hx hz

lemma sub_ratio (x : O) (hu : ‖θ x‖ = 1) (f g : Freq) :
    ‖(f/θ) x-(g/θ) x‖ = ‖f x-g x‖ := by
  rw [AddChar.div_apply',AddChar.div_apply',← sub_div,norm_div,hu,div_one]

lemma local_probe (hH : 0 < H) (ht : ∀ x, ‖θ x‖ = 1) (hl : Local H f θ (1/2)) :
    (H:ℝ)^8/4 ≤ probe (cubeBase H) (f/θ) := by
  have hp : (cubeBase H).Nonempty := card_pos.mp (by rw [cube_card]; positivity)
  have he (x) (hx : x ∈ cubeBase H) : ‖(f/θ) x - 1‖ ≤ 1/2 := by
    have hn : θ x ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; norm_num)
    rw [AddChar.div_apply',div_sub_one hn,norm_div,ht,div_one]
    exact hl x (cube_ht hx)
  have hh : ‖amp (cubeBase H) (f/θ) - 1‖ ≤ 1/2 := by
    have h := (RCLike.norm_expect_le (K:=ℂ) (s:=cubeBase H)
      (f:=fun x => (f/θ) x-1)).trans (expect_le hp he)
    rwa [expect_sub_distrib,expect_const hp] at h
  have hy : 1/2 ≤ ‖amp (cubeBase H) (f/θ)‖ := by
    have hb := norm_sub_norm_le (1:ℂ) (amp (cubeBase H) (f/θ))
    rw [norm_one,norm_sub_rev] at hb
    linarith only [hh,hb]
  rw [probe,cube_card,Nat.cast_pow,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((show (1:ℝ)/4 = (1/2)^2 by norm_num).trans_le
    (pow_le_pow_left₀ (by norm_num) hy _)) (by positivity)

lemma Local.symm {d : ℝ} (h : Local B f g d) : Local B g f d := by
  intro x hx
  rw [norm_sub_rev]
  exact h x hx

lemma Local.mono {a b : ℝ} (h : Local B f g a) (hh : H ≤ B) (ha : a ≤ b) :
    Local H f g b := fun x hx => (h x (hx.trans (Nat.cast_le.mpr hh))).trans ha

end
end Sixteen.Front

end

section
-- LocalMass
open Real CMGold Finset Filter
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {Q H n k B : ℕ} {δ t : ℝ} {θ : Freq} {s : Finset Freq}

lemma local_mass (hf : ∀ f ∈ s, FinitePhase Q f) (ht : ∀ x, ‖θ x‖ = 1)
    (hl : ∀ f ∈ s, Local H f θ (1/2)) (hH : 0 < H)
    (hh : Q^2 < B^8) {b : ℕ} (hb : geoConst K*B ≤ b)
    (hn : H ≤ n) (hk : 2*tally n k * cost n b k ≤ 1) :
    (s.card:ℝ)*H^8 ≤ 4*(2*tally n k) := by
  let F : Freq → Freq := fun f => f / θ
  have hd : Degree F s b 1 := by
    apply Degree.unique
    intro i hi j hj hn
    obtain ⟨x,hx,hx'⟩ := (hf i hi).gap (hf j hj) hh hb hn
    refine ⟨x,hx,?_⟩
    change (1:ℝ)/2 ≤ ‖(i/θ) x - (j/θ) x‖
    rw [sub_ratio _ (ht x)]
    exact (by norm_num : (1:ℝ)/2 ≤ 1).trans hx'
  have he : Characters F s := by
    intro i hi x
    unfold F
    rw [AddChar.div_apply',norm_div,(hf i hi).norm,ht,div_one]
  have hu := hd.packing zero_le_one he (hH.trans_le hn) hk (W:=cubeBase H)
    (fun _ hx => (cube_ht hx).trans (Nat.cast_le.mpr hn))
  have hh' : ∑ _f ∈ s, (H:ℝ)^8/4 ≤ 2*tally n k*1 :=
    (sum_le_sum (fun f h => local_probe hH ht (hl f h))).trans hu
  rw [sum_const,nsmul_eq_mul] at hh'
  linarith only [hh']

theorem local_mass_eventually (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ Q H : ℕ, Q ≤ exp (4*x) → 0 < H → H ≤ size δ x →
      ∀ (s : Finset Freq) (θ : Freq), (∀ f ∈ s, FinitePhase Q f) →
      (∀ y, ‖θ y‖ = 1) → (∀ f ∈ s, Local H f θ (1/2)) →
      (s.card:ℝ)*H^8 ≤ 4*exp (8*((1+3*δ)*x)) := by
  obtain ⟨k,hk⟩ := bandwidth hd
  filter_upwards [hk,horizon_bound hd] with x hx hh Q H hq hh' hn s θ hf ht hl
  exact (local_mass hf ht hl hh' (denHeight_gt hq) (Nat.le_ceil _) hn
    (hx.2 _ hh)).trans (mul_le_mul_of_nonneg_left hx.1 (by norm_num))

end
end Sixteen.Front

end

section
-- LocalGrid
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {H : ℕ} {s : Finset (AddChar G ℂ)} {θ : Freq}

lemma translated_square (W : Finset O) (θ : Freq) (hu : ∀ x, ‖θ x‖ = 1)
    (hi : Set.InjOn (fun x => φ (z*x)) (W:Set O)) :
    (𝔼 ξ : AddChar G ℂ, ‖∑ x ∈ W, (pull φ z ξ / θ) x‖^2) = W.card := by
  have he (ξ : AddChar G ℂ) (x y : O) :
      (pull φ z ξ / θ) x * conj ((pull φ z ξ / θ) y) =
        (θ (-x) * conj (θ (-y))) * ξ (φ (z*x) - φ (z*y)) := by
    rw [AddChar.div_apply,AddChar.div_apply]
    simp only [pull_eval,map_mul,AddChar.map_sub_eq_div,
      div_eq_mul_inv,AddChar.inv_apply_eq_conj]
    ring
  simp_rw [← norm_sq_real,map_sum,sum_mul,mul_sum,he]
  rw [← Complex.re_expect,expect_sum_comm,Complex.re_sum]
  have hh (x) (hx : x ∈ W) : (𝔼 ξ : AddChar G ℂ, ∑ y ∈ W,
      θ (-x)*conj (θ (-y)) * ξ (φ (z*x) - φ (z*y))) = 1 := by
    rw [expect_sum_comm,sum_eq_single_of_mem x hx]
    · rw [← mul_expect,sub_self,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
      simp
    intro y hy hxy
    rw [← mul_expect,AddChar.expect_apply_eq_ite,ite_eq_right,mul_zero]
    exact fun hz => hxy (hi hx hy (sub_eq_zero.mp hz)).symm
  rw [sum_congr rfl (fun x hx => congrArg Complex.re (hh x hx))]
  simp

theorem local_grid (hH : 0 < H) (hu : ∀ x, ‖θ x‖ = 1)
    (hi : Set.InjOn (fun x => φ (z*x)) (↑(cubeBase H):Set O))
    (h : ∀ ξ ∈ s, Local H (pull φ z ξ) θ (1/2)) :
    (s.card:ℝ)*H^8 ≤ 4*Fintype.card (AddChar G ℂ) := by
  let W := cubeBase H
  have hs : ((s.card:ℝ)*((H:ℝ)^8/4)) ≤
      ∑ ξ : AddChar G ℂ, probe W (pull φ z ξ / θ) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (fun ξ hξ => local_probe hH hu (h ξ hξ))).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => probe_nn _ _))
  have hh : (𝔼 ξ : AddChar G ℂ, probe W (pull φ z ξ / θ)) ≤ 1 := by
    simp only [probe,amp,expect_eq_sum_div_card (K:=ℂ),norm_div,Complex.norm_natCast,div_pow,
      ← mul_expect,← expect_div,translated_square W θ hu hi]
    have hw : 0 < W.card := by rw [cube_card]; positivity
    field_simp
    exact le_rfl
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity)] at hh
  linarith only [hs,hh]

end
end Sixteen.Front

end

section
-- GridBind
open Real CMGold Finset
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {n H : ℕ} {z : O}

theorem base_inj (hz : z ≠ 0) (hb : geoConst K * ht z * H < n) (a : Oˣ) :
    Set.InjOn (fun x => gridMap n (z*a*x)) (↑(cubeBase H) : Set O) := by
  intro x hx y hy he
  have h₁ : gridMap n (z*x) = gridMap n (z*y) := by
    let q := Ideal.Quotient.mk (principalGrid n)
    change q (z*a*x) = q (z*a*y) at he
    rw [mul_right_comm,mul_right_comm z _ y,map_mul q (z*x),map_mul q (z*y)] at he
    exact (a.isUnit.map q).mul_right_cancel he
  have h₂ := coneCell_ht (h:=H) (n:=0) hx hy
  apply mul_left_cancel₀ hz
  refine gridMap_eq_of_ht ?_ h₁
  rw [← mul_sub]
  exact (ht_mul_le z _).trans_lt
    ((mul_le_mul_of_nonneg_left h₂ (mul_nonneg (geoConst_pos K).le (ht_nonneg _))).trans_lt hb)

variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}

def gridCost (G : Type) [AddCommGroup G] [Fintype G] (H : ℕ) :=
  4*Fintype.card (AddChar G ℂ)/(H:ℝ)^8

theorem grid_degree (hH : 0 < H)
    (hi : Set.InjOn (fun x => φ (z*x)) (↑(cubeBase H):Set O)) (s : Finset (AddChar G ℂ)) :
    Degree (pull φ z) s H (gridCost G H) := by
  intro i hi'
  rw [gridCost,le_div_iff₀ (by positivity)]
  refine local_grid hH (pull_unit φ z i) hi ?_
  intro j hj
  have hn := (mem_filter.mp hj).2
  intro x hx
  rw [norm_sub_rev]
  exact le_of_not_gt (fun he => hn ⟨x,hx,he.le⟩)

lemma horizon_pos (t : ℝ) : 0 < horizon t := by
  have hg := geoConst_pos K
  unfold horizon denHeight
  apply Nat.ceil_pos.mpr
  positivity

lemma horizon_lower (t : ℝ) : exp t ≤ horizon t := by
  refine le_trans ?_ (Nat.le_ceil _)
  refine le_trans ?_ (le_mul_of_one_le_left (Nat.cast_nonneg (denHeight t)) (one_le_geoConst K))
  rw [denHeight,Nat.cast_add,Nat.cast_one]
  linarith only [Nat.le_ceil (exp t)]

end
end Sixteen.Front

end

section
-- MaskMass
open Real CMGold Finset Filter
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {m n : ℕ} {γ δ t D a d L : ℝ} {z : O} {U : Batch}
  [Fintype (Γ n)] {s : Finset (AddChar (Γ n) ℂ)}

lemma Batch.Layer.raw_count (hc : U.Layer m γ δ L t)
    (hz : z ≠ 0) (hb : geoConst K * ht z * horizon t < n) (hγ : 0 ≤ γ) (hr : 0 ≤ a)
    (hs : s ⊆ spectrum U.u (γ+a^3+d) (gridMap n) z) :
    s.card * d ≤ exp (8*t*exponent δ a)*gridCost (Γ n) (horizon t) := by
  obtain ⟨V,hv,R,hR,hc⟩ := hc
  refine high_transfer (g:=fun i ξ => V.intensity (gridMap n) (z*R.raw i) ξ)
    (t:=γ+a^3) (fun i ξ _ => Batch.intensity_le _ _ _ _) (by positivity)
    (fun ξ hξ => (mem_filter.mp (hs hξ)).2.trans (hc _ _ _)) ?_
  intro i
  let A := s.filter fun ξ => γ+a^3 ≤ V.intensity (gridMap n) (z*R.raw i) ξ
  have hd := grid_degree (horizon_pos t) (base_inj hz hb (R.u i)) A
  have he : 0 ≤ gridCost (Γ n) (horizon t) := by unfold gridCost; positivity
  have h := hv.1 (gridMap n) (z*R.raw i) A _ hv.2 _ he hd a hr
    (fun ξ hξ => (mem_filter.mp hξ).2)
  apply le_of_mul_le_mul_right _ (exp_pos (2*(a*(4*t/(1+δ)))))
  refine h.trans_eq ?_
  rw [mul_right_comm (exp _) (gridCost _ _),← exp_add]
  congr 2; unfold exponent; ring

theorem Batch.Layer.global_count (hc : U.Layer m γ δ L t)
    (hz : z ≠ 0) (hb : geoConst K * ht z * horizon t < n) (hγ : 0 ≤ γ) (hr : 0 ≤ a)
    (hs : s ⊆ spectrum U.u (γ+a^3+d) (gridMap n) z) :
    s.card * d ≤ 4*Fintype.card (AddChar (Γ n) ℂ)*exp (8*t*(exponent δ a-1)) := by
  refine (hc.raw_count hz hb hγ hr hs).trans ?_
  rw [gridCost,← mul_div_assoc]
  have h₁ := horizon_lower t
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le h₁ 8)).trans_eq ?_
  rw [mul_comm (exp _),mul_div_assoc,← exp_nat_mul,← exp_sub]
  congr 2; push_cast; ring

lemma grid_room {δ : ℝ} (hd : 0 < δ) (z : O) :
    ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, exp ((1+δ)*t) ≤ n →
      geoConst K * ht z * horizon t < n := by
  have hg := geoConst_pos K
  filter_upwards [horizon_bound hd,
    beats (show 0 < 3*δ/4 by positivity) (geoConst K*ht z+1)] with t hh ht n hn
  refine lt_of_lt_of_le ?_ hn
  rw [show (1+δ)*t = (3*δ/4)*t+(1+δ/4)*t by ring,exp_add]
  have hz := ht_nonneg z
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (by positivity))
    (mul_lt_mul_of_pos_right ((lt_add_one _).trans_le ht) (exp_pos _))

end
end Sixteen.Front

end

section
-- Fields
/- Unit samples split into large cells. Any subcollection of cells
   has a certificate, with the same parameters as the whole collection. -/
open Real Finset CMGold
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {α : Type} {s r : Finset α} {h : α → Logs}
  {m d : ℕ} {E A : ℝ} {U : Batch}

structure Space (d : ℕ) (A : ℝ) (h : α → Logs) (s : Finset α) : Prop where
  room : ∀ x ∈ s, (d:ℝ)*A ≤ ∑ i, h x i
  gap : ∀ x ∈ s, ∀ y ∈ s, ∀ i : Fin 4, i.val < d → h x i < h y i → h x i + A ≤ h y i
  unique : ∀ x ∈ s, ∀ y ∈ s, (∀ i : Fin 4, i.val < d → h x i = h y i) → x = y

def Resides (d : ℕ) (h : α → Logs) (s : Finset α) (E : ℝ) (a : Oˣ) :=
  ∃ x ∈ s, (∀ i, unitLog (wedgeEmb i) a ≤ h x i + E) ∧
    ∀ i : Fin 4, d ≤ i.val → i.val < 3 → h x i - E ≤ unitLog (wedgeEmb i) a

def InSpace (m d : ℕ) (h : α → Logs) (s : Finset α) (E : ℝ) (U : Batch) :=
  ∀ t, U.u t ∈ coneE (frozenLevel m) ∧ Resides d h s E (U.u t)

abbrev Integral := (Oˣ → ℂ) → ℂ

structure Collection (m d C : ℕ) (h : α → Logs) (s : Finset α)
    (γ Z E L M : ℝ) (F : α → Integral) : Prop where
  realize : ∀ r ⊆ s, r.Nonempty → ∃ U : Batch, InSpace m d h r E U ∧
    Fintype.card U.I = r.card * C ∧
    (∀ g : Oˣ → ℂ, ∑ i, g (U.u i) = ∑ x ∈ r, F x g) ∧
    Cert m U.u d γ Z L M

lemma Space.zero (hs : Space 0 A h s) {x : α} (hx : x ∈ s) : s = {x} := by
  ext y
  rw [mem_singleton]
  exact ⟨fun hy => hs.unique y hy x hx (by intro i hi; omega),fun he => he ▸ hx⟩

lemma zero_case {γ M : ℝ} (hγ : 0 ≤ γ) (hm : 1 ≤ M)
    (hr : ∀ g : Logs, 0 ≤ ∑ i, g i → ∃ u : Oˣ, Cap (fun _ : Unit => u) m 0 g E)
    (hs : Space 0 A h s) :
    ∃ F, Collection m 0 1 h s γ 1 E 0 M F := by
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨fun _ _ => 0,⟨fun r h hr => (hr.ne_empty (subset_empty.mp h)).elim⟩⟩
  obtain ⟨u,hu⟩ := hr (h x) (by simpa using hs.room x hx)
  refine ⟨fun _ g => g u,⟨?_⟩⟩
  intro r hd hn
  rw [hs.zero hx] at hd
  have he : r = {x} := by
    obtain ⟨y,hy⟩ := hn
    have hxy : y = x := mem_singleton.mp (hd hy)
    exact Subset.antisymm hd (singleton_subset_iff.mpr (hxy ▸ hy))
  subst r
  let V : Batch := {I:=Unit,u:=fun _ => u}
  refine ⟨V,?_,?_,?_,(leaf m u hγ).mono le_rfl le_rfl hm⟩
  · intro i
    exact ⟨hu.1 (),x,mem_singleton_self x,fun j => hu.2.1 j (),
      fun j hj hj' => hu.2.2 j hj hj' ()⟩
  · simp [V]
  · intro g; simp [V]

end
end Sixteen.Front.Patch

end
