import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup015
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup030

-- SPDX-License-Identifier: Apache-2.0

section
-- Occupancy
open Finset Real
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {I : Type} [Fintype I]
  {u : I → Oˣ} {f : Freq → ℝ} {m : ℕ} {Z γ r R δ M L A : ℝ}
  {P : Finset O → Prop}

omit [Fintype G] in
lemma Admits.mass (h : Admits P M f) (φ : O →+ G) (z : O)
    (s : Finset (AddChar G ℂ)) (ha : 0 ≤ A)
    (ht : ∀ W, P W → ∑ ξ ∈ s, probe W (pull φ z ξ) ≤ A) :
    ∑ ξ ∈ s, f (pull φ z ξ) ≤ M*A := by
  obtain ⟨J,t,v,W,hv,hM,hW,hf⟩ := h
  refine (sum_le_sum (fun ξ _ => hf (pull φ z ξ))).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM ha)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (ht _ (hW i)) (hv i)

lemma probe_total (W : Finset O) (φ : O →+ G) (z : O)
    (hi : Set.InjOn (fun x => φ (z*x)) (W:Set O))
    (s : Finset (AddChar G ℂ)) :
    ∑ ξ ∈ s, probe W (pull φ z ξ) ≤ Fintype.card (AddChar G ℂ) := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun _ _ _ => probe_nn _ _)).trans ?_
  have ht := probe_mean W φ z hi
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),one_mul] at ht
  exact ht

theorem Cert.count (h : Cert m u 3 γ Z L M) (hz : 0 < Z)
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hI : Z*R^3 ≤ Fintype.card I)
    (φ : O →+ G) (z : O) (s : Finset (AddChar G ℂ)) (ha : 0 ≤ A)
    (ht : ∀ W, Inside m u L W → ∑ ξ ∈ s, probe W (pull φ z ξ) ≤ A)
    (hs : ∀ ξ ∈ s, γ+r^3 ≤ score φ z (fun t => (u t:O)) ξ) :
    (s.card:ℝ)*exp (2*(r*R)) ≤ M*A := by
  obtain ⟨f,hf,h⟩ := h
  refine le_trans ?_ (h.mass φ z s ha ht)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun ξ hξ => priced_high φ z ξ hf hz hR hr hI (hs ξ hξ)

def spectrum (u : I → Oˣ) (t : ℝ) (φ : O →+ G) (z : O) : Finset (AddChar G ℂ) :=
  univ.filter fun ξ => t ≤ score φ z (fun x => (u x : O)) ξ

theorem Cert.occupancy (h : Cert m u 3 γ Z L M) (hz : 0 < Z)
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hI : Z*R^3 ≤ Fintype.card I)
    (φ : O →+ G) (z : O)
    (hi : ∀ W, Inside m u L W → Set.InjOn (fun x => φ (z*x)) (W:Set O)) :
    ((spectrum u (γ+r^3) φ z).card:ℝ)*exp (2*(r*R)) ≤ M*Fintype.card (AddChar G ℂ) :=
  h.count hz hR hr hI φ z _ (by positivity)
    (fun W hw => probe_total W φ z (hi W hw) _)
    (fun ξ hξ => (mem_filter.mp hξ).2)

end
end Sixteen.Front

end

section
-- PlaceBound
open Finset NumberField CMGold
open scoped Classical ComplexConjugate
namespace Sixteen.Front
noncomputable section

lemma star_norm (σ : O →+* ℂ) (hi : Function.Injective σ) (x : O) :
    ‖σ (starO x)‖ = ‖σ x‖ := by
  let f := σ.comp starO.toRingHom
  let g := (starRingEnd ℂ).comp σ
  have h : f root16 = g root16 := by
    change σ (starO root16) = conj (σ root16)
    rw [starO_root,map_pow,← Complex.inv_eq_conj
      ((primitive.map_of_injective hi).norm'_eq_one (by decide))]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ];exact (primitive.map_of_injective hi).pow_eq_one)
  have he : f.toIntAlgHom = g.toIntAlgHom :=
    periodBasis.algHom_ext (by rw [periodBasis_gen]; exact h)
  have ht : σ (starO x) = conj (σ x) := DFunLike.congr_fun he x
  rw [ht,RCLike.norm_conj]

theorem places_norm (σ : O →+* ℂ) (hi : Function.Injective σ) (x : O) :
    ∃ i, ‖σ x‖ = ‖wedgeEmb i x‖ := by
  have h : starO (x*starO x) = x*starO x := by
    rw [map_mul,starO_involutive x,mul_comm]
  obtain ⟨i,he⟩ := wedgeEmb_complete σ hi h
  have ht := congrArg (fun t : ℂ => ‖t‖) he
  rw [map_mul,map_mul,norm_mul,norm_mul,star_norm σ hi,star_norm _ (places_injective _)] at ht
  exact ⟨i, (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp ht⟩

theorem emb_bound {x : O} {Y : ℝ} (hy : 0 ≤ Y) (h : ∀ p, ‖wedgeEmb p x‖ ≤ Y) :
    ‖emb x‖ ≤ Y := by
  apply (pi_norm_le_iff_of_nonneg hy).mpr
  intro v
  let σ : O →+* ℂ := v.embedding.comp (algebraMap O K)
  have hi : Function.Injective σ := v.embedding.injective.comp RingOfIntegers.coe_injective
  obtain ⟨i,he⟩ := places_norm σ hi x
  exact he.trans_le (h i)

variable {I : Type} {m n d : ℕ} {L E t : ℝ} {u : I → Oˣ} {W : Finset O}

lemma Cap.unit_norm (h : Cap u m d (fun _ => t) E) (i : I) :
    ‖emb (u i:O)‖ ≤ Real.exp (t+E) :=
  unit_bound (h.1 _) (fun p => h.2.1 p i)

lemma Cap.word_norm (h : Cap u m d (fun _ => t) E) (hW : Inside m u L W)
    (hl : 0 ≤ L) {x} (hx : x ∈ W) : ‖emb x‖ ≤ L*Real.exp (t+E) := by
  refine emb_bound (by positivity) fun p => hW.2 p _ (Real.exp_pos _).le ?_ x hx
  intro i
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr ((u i).isUnit.map _).ne_zero)).mp (h.2.1 p i)

theorem Cap.injects (h : Cap u m d (fun _ => t) E) (hl : 0 ≤ L) {z : O} (hz : z ≠ 0)
    (ht : geoConst K*(‖emb z‖*(2*(L*Real.exp (t+E)))) < n)
    (W : Finset O) (hW : Inside m u L W) :
    Set.InjOn (fun x => gridMap n (z*x)) (W:Set O) := by
  intro x hx y hy he
  apply mul_left_cancel₀ hz
  refine gridMap_eq_of_ht ((ht_le_norm_emb _).trans_lt ?_) he
  rw [← mul_sub,emb_mul,emb_sub]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)))
     (geoConst_pos K).le) ht
  rw [two_mul]
  exact add_le_add (h.word_norm hW hl hx) (h.word_norm hW hl hy)

end
end Sixteen.Front

end

section
-- GlobalCap
open Real Finset NumberField CMGold Filter
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

variable {m : ℕ} {δ γ e ε : ℝ} {z : O}

lemma buffer_small (C E : ℝ) (hd : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, C*t*exp (t+E) < exp ((1+δ)*t) := by
  filter_upwards [eventually_beats_line hd (C*exp E)] with t ht
  rw [exp_add,add_mul,one_mul,exp_add]
  exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left ht (exp_pos _))

def near (z : O) (v : Vertex × Fin 8) :=
  ‖emb (z*(position (flip v.2 v.1)-position v.1))‖

lemma cap_fits (z : O) (E : ℝ) (hE : 0 ≤ E) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ (h : ℕ), exp ((1+δ)*t) ≤ h →
      ∀ {I : Type} {a : I → Oˣ}, Cap a m 3 (fun _ => t) E →
      Fits z m h ε (fun i => (a i:O)) := by
  obtain ⟨C,hc⟩ := (Set.finite_range (near z)).bddAbove
  have hp := geoConst_pos K
  filter_upwards [eventually_ge_atTop (1:ℝ),
    buffer_small (geoConst K*(C*2)/(ε/2)) E hd] with t ht hs h hh I a ha
  refine ⟨fun i => (a i).isUnit,fun i => ((coneE_mem _ _).mp (ha.1 i)).2,?_⟩
  intro v i x
  have hw : ‖emb ((a x:O)-1)‖ ≤ 2*exp (t+E) := by
    rw [emb_sub,emb_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,two_mul]
    exact add_le_add (ha.unit_norm _) (one_le_exp_iff.mpr (by linarith))
  refine (ht_le_norm_emb _).trans ?_
  rw [shift,emb_mul]
  have hC := hc (Set.mem_range_self (v,i))
  have hcn := (norm_nonneg _).trans hC
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul hC hw (norm_nonneg _) hcn)) hp.le).trans ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at hs
  have hhigh := (div_lt_iff₀' (by positivity : 0 < ε/2)).mp (hs.trans_le hh)
  have hmore := le_mul_of_one_le_left (exp_pos (t+E)).le ht
  linarith only [hhigh,mul_le_mul_of_nonneg_left hmore
    (mul_nonneg hp.le (mul_nonneg hcn (by norm_num : (0:ℝ) ≤ 2)))]

def Limited {I : Type} [Fintype I] (u : I → Oˣ) (γ δ e t : ℝ) (z : O) :=
  ∀ (n : ℕ) [Fintype (Γ n)], exp ((1+δ)*t) ≤ n → ∀ r : ℝ, 0 ≤ r →
    ((spectrum u (γ+r^3) (gridMap n) z).card:ℝ) * exp (2*(r*(4*t/(1+δ)))) ≤
      exp (e*(4*t)) * Fintype.card (AddChar (Γ n) ℂ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
theorem cap_at_scale (hm : 0 < m) (hz : z ≠ 0) (hγ : 0 < γ)
    (hd : 0 < δ) (he : 0 < e) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (u : I → Oˣ),
      (∀ h : ℕ, exp ((1+δ)*t) ≤ h → Fits z m h ε (fun i => (u i:O))) ∧
      Limited u γ δ e t z := by
  obtain ⟨E,Z,L,hE,hZ,hL,hs⟩ := scheme hm (show 3 ≤ 3 by decide) hγ hd he
  have hT : Tendsto (fun t : ℝ => 4*t) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ), hT.eventually hs,
    cap_fits (m:=m) z E hE hd hε,buffer_small (geoConst K*(‖emb z‖*(2*(4*L)))) E hd]
    with t ht h ht' hbound
  have hsum : ∑ _ : Fin 4, t = 4*t := by simp
  obtain ⟨I,ft,ne,u,hu,hc,hp⟩ := h (fun _ => t)
    (by rw [hsum]; positivity) hsum.le
  let _ : Fintype I := ft
  rw [hsum] at hc
  refine ⟨I,ft,ne,u,fun n hn => ht' n hn hu,?_⟩
  intro n fn hn r hr
  refine hp.occupancy hZ (by positivity) hr hc (gridMap n) z ?_
  exact hu.injects (by positivity) hz (lt_of_eq_of_lt (by ring) (hbound.trans_le hn))

end
end Sixteen.Front

end

section
-- Spacing
/- Dual mean-square estimates with a nonnegative symmetric bound on the Gram
   entries. They will be applied to short random sums of integer translates. -/
open Finset CMGold
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front
noncomputable section

variable {J A : Type} [Fintype A] {s : Finset J} {B : ℝ}

lemma gram_price {D : J → J → ℝ} (hd : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ D i j)
    (hs : ∀ i ∈ s, ∀ j ∈ s, D i j = D j i)
    (hb : ∀ i ∈ s, ∑ j ∈ s, D i j ≤ B) (c : J → ℂ) :
    ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * D i j ≤ B * ∑ i ∈ s, ‖c i‖^2 := by
  let F i j := ‖c i‖^2 * D i j
  have h₁ : ∑ i ∈ s, ∑ j ∈ s, F i j ≤ B * ∑ i ∈ s, ‖c i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    simp only [F,← mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hb i hi) (sq_nonneg _)
  have h₂ : ∑ i ∈ s, ∑ j ∈ s, F j i ≤ B * ∑ i ∈ s, ‖c i‖^2 := by
    rw [sum_comm]; exact h₁
  have h₃ : (∑ i ∈ s, ∑ j ∈ s, 2*(‖c i‖ * ‖c j‖ * D i j)) ≤
      ∑ i ∈ s, ∑ j ∈ s, (F i j + F j i) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    unfold F
    rw [hs j hj i hi]
    linarith only [mul_nonneg (sq_nonneg (‖c i‖ - ‖c j‖)) (hd i hi j hj)]
  simp only [← mul_sum,sum_add_distrib] at h₃
  linarith only [h₁,h₂,h₃]

lemma gram_average {D : J → J → ℝ} (hd : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ D i j)
    (hs : ∀ i ∈ s, ∀ j ∈ s, D i j = D j i)
    (hb : ∀ i ∈ s, ∑ j ∈ s, D i j ≤ B) (c : J → ℂ)
    (f : J → A → ℂ) (hg : ∀ i ∈ s, ∀ j ∈ s, ‖𝔼 x, f i x * conj (f j x)‖ ≤ D i j) :
    (𝔼 x, ‖∑ i ∈ s, c i * f i x‖^2) ≤ B * ∑ i ∈ s, ‖c i‖^2 := by
  have he (i j : J) (x : A) : c i * f i x * (conj (c j) * conj (f j x)) =
      (c i * conj (c j)) * (f i x * conj (f j x)) := by ring
  refine le_trans ?_ (gram_price hd hs hb c)
  simp_rw [← norm_sq_real,map_sum,map_mul,sum_mul,mul_sum,he]
  rw [← Complex.re_expect,expect_sum_comm,Complex.re_sum]
  refine sum_le_sum fun i hi => ?_
  rw [expect_sum_comm,Complex.re_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_expect]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (hg i hi j hj) (by positivity)

end
end Sixteen.Front

end

section
-- Packet
open Finset CMGold
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front
noncomputable section

variable {J A : Type} [Fintype A] [Nonempty A] {s : Finset J} {B : ℝ}

def Characters (f : J → Freq) (s : Finset J) :=
  ∀ i ∈ s, ∀ x, ‖f i x‖ = 1

def Energy (f : J → Freq) (s : Finset J) (W : Finset O) (B : ℝ) :=
  ∀ c : J → ℂ, ∑ x ∈ W, ‖∑ i ∈ s, c i * f i x‖^2 ≤ B * ∑ i ∈ s, ‖c i‖^2

lemma Energy.price {f : J → Freq} {W : Finset O} (h : Energy f s W B) (hb : 0 ≤ B) :
    ∑ i ∈ s, probe W (f i) ≤ B := by
  let c i := conj (amp W (f i))
  let Y x := ∑ i ∈ s, c i * f i x
  let T := ∑ i ∈ s, ‖c i‖^2
  have hp : ∑ i ∈ s, probe W (f i) = W.card * T := by
    simp only [T,c,RCLike.norm_conj,probe,mul_sum]
  have he : (∑ x ∈ W, Y x).re = W.card * T := by
    rw [show ∑ x ∈ W, Y x = ∑ i ∈ s, ∑ x ∈ W, c i * f i x from sum_comm,Complex.re_sum]
    unfold T
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have ha : ∑ x ∈ W, f i x = W.card * amp W (f i) :=
      (card_mul_expect _ _).symm
    rw [← mul_sum,ha,mul_left_comm,← Complex.ofReal_natCast,Complex.re_ofReal_mul]
    simp only [c,RCLike.norm_conj]
    rw [mul_comm (conj _) _,norm_sq_real]
  have hY : (W.card * T)^2 ≤ W.card * (B * T) := by
    have ht : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
    have hl : W.card * T ≤ ∑ x ∈ W, ‖Y x‖ := by
      rw [← he]
      exact (Complex.re_le_norm _).trans (norm_sum_le _ _)
    refine (pow_le_pow_left₀ (by positivity) hl 2).trans ?_
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    exact mul_le_mul_of_nonneg_left (h c) (Nat.cast_nonneg _)
  rw [hp]
  by_contra! hn
  have ht := mul_lt_mul_of_pos_left hn (hb.trans_lt hn)
  linarith only [hY,ht]

lemma packet_energy {f : J → Freq} {W T : Finset O} {u : A → O} {D : J → J → ℝ}
    (hu : ∀ a, ∀ x ∈ W, x - u a ∈ T)
    (hf : Characters f s)
    (hd : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ D i j)
    (hs : ∀ i ∈ s, ∀ j ∈ s, D i j = D j i)
    (hb : ∀ i ∈ s, ∑ j ∈ s, D i j ≤ B)
    (hg : ∀ i ∈ s, ∀ j ∈ s, ‖𝔼 a, f i (u a) * conj (f j (u a))‖ ≤ D i j) :
    Energy f s W (T.card * B) := by
  intro c
  let Y x := ‖∑ i ∈ s, c i * f i x‖^2
  have he (a : A) : ∑ x ∈ W, Y x ≤ ∑ x ∈ T, Y (x+u a) := by
    let d := (Equiv.subRight (u a)).toEmbedding
    have hh : W.map d ⊆ T := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact hu a x hx
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hh
      (f:=fun x => Y (x+u a)) (fun _ _ _ => sq_nonneg _))
    rw [sum_map]
    exact (sum_congr rfl fun x _ => congrArg Y (sub_add_cancel x (u a))).ge
  refine (le_expect univ_nonempty (fun a _ => he a)).trans ?_
  rw [expect_sum_comm,mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x _ => ?_
  have hh := gram_average hd hs hb (fun i => c i * f i x) (fun i a => f i (u a)) hg
  have he' : ∑ i ∈ s, ‖c i * f i x‖^2 = ∑ i ∈ s, ‖c i‖^2 :=
    sum_congr rfl fun i hi => by rw [norm_mul,hf i hi,mul_one]
  rw [he'] at hh
  simpa only [Y,AddChar.map_add_eq_mul,mul_assoc] using hh

end
end Sixteen.Front

end

section
-- Gaps
open Finset CMGold
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front
noncomputable section

variable {n B : ℕ}

def Apart (B : ℕ) (f g : Freq) :=
  ∃ t, ht t ≤ B ∧ 1/2 ≤ ‖f t - g t‖

lemma Apart.swap {f g : Freq} (h : Apart B f g) : Apart B g f := by
  obtain ⟨t,ht,hh⟩ := h
  exact ⟨t,ht,by rw [norm_sub_rev]; exact hh⟩

lemma apart_irrefl (f : Freq) : ¬ Apart B f f := by simp [Apart]

def Local (B : ℕ) (f g : Freq) (δ : ℝ) :=
  ∀ x, ht x ≤ B → ‖f x-g x‖ ≤ δ

lemma translate_sum (f : O → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    {t : O} (ht : ht t ≤ B) :
    ‖(∑ x ∈ cubeBase n, f (x+t)) - ∑ x ∈ cubeBase n, f x‖ ≤
      4*((n:ℝ)^8 - ((n-2*B:ℕ):ℝ)^8) := by
  have hr := cube_translate (n:=n) ht (fun x => (f x).re)
    (fun x => (Complex.abs_re_le_norm _).trans (hf x))
  have hi := cube_translate (n:=n) ht (fun x => (f x).im)
    (fun x => (Complex.abs_im_le_norm _).trans (hf x))
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.re_sum,
    Complex.im_sum,Complex.im_sum]
  linarith only [hr,hi]

def overlap (n : ℕ) (f g : Freq) :=
  𝔼 x : CubeSample n, f x * conj (g x)

lemma overlap_bound {f g : Freq} (hf : ∀ x, ‖f x‖ = 1)
    (hg : ∀ x, ‖g x‖ = 1) (hn : 0 < n) (h : Apart B f g) :
    ‖overlap n f g‖ ≤ 128*B/n := by
  obtain ⟨t,ht,hg'⟩ := h
  let F (x : O) := f x * conj (g x)
  have hF x : ‖F x‖ = 1 := by simp [F,hf,hg]
  have hp x y : F (x+y) = F x * F y := by
    simp only [F,AddChar.map_add_eq_mul,map_mul]
    ring
  have h₁ : 1/2 ≤ ‖F t - 1‖ := by
    have ht' : g t * conj (g t) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hg]; norm_num
    rw [show F t - 1 = (f t - g t) * conj (g t) by rw [sub_mul,ht'],
        norm_mul,RCLike.norm_conj,hg,mul_one]
    exact hg'
  have h₂ := translate_sum (n:=n) F (fun x => (hF x).le) ht
  simp only [hp,← sum_mul] at h₂
  rw [← mul_sub_one,norm_mul] at h₂
  have h₃ := (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans h₂
  have he : overlap n f g = (∑ x ∈ cubeBase n, F x) / ((n:ℂ)^8) := by
    rw [overlap,Fintype.expect_eq_sum_div_card]
    simp only [Fintype.card_coe,cube_card,Nat.cast_pow]
    congr 1
    exact sum_coe_sort (cubeBase n) F
  rw [he,norm_div,norm_pow,Complex.norm_natCast]
  refine le_trans (b:=4 * cubeLoss n B) ?_ ?_
  · rw [cubeLoss,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [h₃]) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (cubeLoss_le n B hn) (by norm_num : (0:ℝ) ≤ 4)) ?_
  exact le_of_eq (by ring)

end
end Sixteen.Front

end

section
-- Smoothed
open Finset CMGold
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front
noncomputable section

variable {J : Type} {f : J → Freq} {s : Finset J} {n B k : ℕ} {D : ℝ}

def vessel (n k : ℕ) :=
  (cubeBase (2*((k+1)*n)+1)).map (Equiv.subRight (cubeBias ((k+1)*n))).toEmbedding

lemma vessel_card : (vessel n k).card = (2*((k+1)*n)+1)^8 := by
  rw [vessel,card_map,cube_card]

lemma vessel_mem (x : O) (hx : ht x ≤ n) (a : CubeDraw n k) :
    x - cubeSum a ∈ vessel n k := by
  let R := (k+1)*n
  refine mem_map.mpr ⟨x - cubeSum a + cubeBias R,?_,add_sub_cancel_right _ _⟩
  have h₀ : ht (x-cubeSum a) ≤ R := by
    refine (ht_sub_le _ _).trans ((add_le_add hx (cubeSum_bound _)).trans ?_)
    unfold R
    push_cast
    exact le_of_eq (by ring)
  rw [cube_mem]
  intro i
  have h₁ : -(R:ℤ) ≤ coord (x-cubeSum a) i ∧ coord (x-cubeSum a) i ≤ (R:ℤ) := by
    rw [← abs_le]
    exact_mod_cast (ht_le_iff (by positivity)).mp h₀ i
  rw [coord_add,coord_cubeBias]
  change 0 ≤ _ ∧ _ < ((2*R+1:ℕ):ℤ)
  omega

lemma draws_eq (n k : ℕ) (f g : Freq) :
    (𝔼 a : CubeDraw n k, f (cubeSum a) * conj (g (cubeSum a))) =
      overlap n f g ^ k := by
  induction k with
  | zero => simp [cubeSum]
  | succ k ih =>
    rw [pow_succ',← ih,overlap]
    rw [expect_mul]
    simp_rw [mul_expect]
    rw [← expect_product',univ_product_univ]
    symm
    refine Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (k+1) => CubeSample n)) _ _ fun z => ?_
    simp only [Fin.consEquiv_apply,cubeSum,Fin.sum_univ_succ,Fin.cons_succ,Fin.cons_zero,
      AddChar.map_add_eq_mul,map_mul]
    ring

def Degree (f : J → Freq) (s : Finset J) (B : ℕ) (D : ℝ) :=
  ∀ i ∈ s, ((s.filter (fun j => ¬ Apart B (f i) (f j))).card:ℝ) ≤ D

def cost (n B k : ℕ) := (128*(B:ℝ)/n)^k
def tally (n k : ℕ) := ((2*((k:ℝ)+1)*n+1)^8)

lemma tally_positive : 0 < tally n k := by unfold tally; positivity
lemma cost_nn : 0 ≤ cost n B k := by unfold cost; positivity

lemma smoothed {W : Finset O} (hw : ∀ x ∈ W, ht x ≤ n) (hf : Characters f s)
    (hd : Degree f s B D) (hn : 0 < n) (k : ℕ) :
    Energy f s W (tally n k * (D+s.card*cost n B k)) := by
  let L i j := (if ¬ Apart B (f i) (f j) then (1:ℝ) else 0) + cost n B k
  have he : tally n k = (vessel n k).card := by rw [tally,vessel_card]; push_cast; rw [mul_assoc 2]
  have hc := cost_nn (n:=n) (B:=B) (k:=k)
  let _ : Nonempty (CubeSample n) := cubeSample_nonempty hn
  rw [he]
  refine packet_energy (u:=@cubeSum n k) (D:=L)
    (fun a x hx => vessel_mem x (hw x hx) a) hf ?_ ?_ ?_ ?_
  · intro i hi j hj
    unfold L
    split <;> positivity
  · intro i hi j hj
    have he : Apart B (f i) (f j) ↔ Apart B (f j) (f i) := ⟨Apart.swap,Apart.swap⟩
    simp only [L,he]
  · intro i hi
    simp only [L,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,mul_one]
    exact add_le_add_left (hd i hi) _
  intro i hi j hj
  unfold L
  split
  · refine le_add_of_le_of_nonneg ?_ hc
    refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty (fun a _ => ?_))
    simp [hf i hi,hf j hj]
  · rename_i he'
    rw [draws_eq,norm_pow,zero_add]
    exact pow_le_pow_left₀ (norm_nonneg _) (overlap_bound (hf i hi) (hf j hj) hn
      (not_not.mp he')) _

end
end Sixteen.Front

end

section
-- Packing
open Finset CMGold Real
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

variable {J : Type} {f : J → Freq} {s : Finset J} {n B k : ℕ} {D : ℝ}

lemma Degree.bound (hd : Degree f s B D) (hD : 0 ≤ D) (hf : Characters f s)
    (hn : 0 < n) (hk : 2*tally n k * cost n B k ≤ 1) :
    (s.card:ℝ)*cost n B k ≤ D := by
  have hw : ∀ x ∈ ({0} : Finset O), ht x ≤ n := by simp
  have h := (smoothed hw hf hd hn k).price
    (mul_nonneg tally_positive.le (add_nonneg hD (mul_nonneg (Nat.cast_nonneg _) cost_nn)))
  simp only [probe_zero,sum_const,nsmul_eq_mul,mul_one] at h
  have hh := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ D+s.card*cost n B k from add_nonneg hD (mul_nonneg (Nat.cast_nonneg _) cost_nn))
  linarith only [hh,mul_le_mul_of_nonneg_right h (cost_nn (n:=n) (B:=B) (k:=k))]

theorem Degree.packing (hd : Degree f s B D) (hD : 0 ≤ D) (hf : Characters f s)
    (hn : 0 < n) (hk : 2*tally n k * cost n B k ≤ 1)
    {W : Finset O} (hw : ∀ x ∈ W, ht x ≤ n) :
    ∑ i ∈ s, probe W (f i) ≤ 2*tally n k*D := by
  have ht := tally_positive (n:=n) (k:=k)
  have hh := (smoothed hw hf hd hn k).price
    (mul_nonneg ht.le (add_nonneg hD (mul_nonneg (Nat.cast_nonneg _) cost_nn)))
  exact hh.trans (by linarith only
    [mul_le_mul_of_nonneg_left (hd.bound hD hf hn hk) ht.le])

lemma Degree.unique (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Apart B (f i) (f j)) :
    Degree f s B 1 := by
  intro i hi
  have hs : s.filter (fun j => ¬ Apart B (f i) (f j)) ⊆ {i} := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_singleton.mpr (by_contra fun hn => hj' (h _ hi _ hj (Ne.symm hn)))
  exact_mod_cast (card_le_card hs).trans (card_singleton i).le

lemma Degree.mono (h : Degree f s B D) {t : Finset J} (ht : t ⊆ s) :
    Degree f t B D := by
  intro i hi
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ ht))).trans (h i (ht hi))

variable {G : Type} [AddCommGroup G] [Fintype G] {I : Type} [Fintype I]
  {u : I → Oˣ} {m : ℕ} {γ Z H M r R : ℝ}

theorem Cert.packing (h : Cert m u 3 γ Z H M) (hz : 0 < Z)
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hI : Z*R^3 ≤ Fintype.card I)
    (φ : O →+ G) (z : O) (s : Finset (AddChar G ℂ))
    (ht : ∀ W, Inside m u H W → ∀ x ∈ W, ht x ≤ n)
    (hd : Degree (pull φ z) s B D) (hD : 0 ≤ D) (hn : 0 < n)
    (hk : 2*tally n k * cost n B k ≤ 1)
    (hs : ∀ ξ ∈ s, γ+r^3 ≤ score φ z (fun t => (u t:O)) ξ) :
    (s.card:ℝ)*exp (2*(r*R)) ≤ M*(2*tally n k*D) :=
  h.count hz hR hr hI φ z s
    (mul_nonneg (mul_nonneg (by norm_num) tally_positive.le) hD)
    (fun W hw => hd.packing hD (fun i _ => pull_unit _ _ i) hn hk (ht _ hw)) hs

end
end Sixteen.Front

end

section
-- Bandwidth
open CMGold Real Filter
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {δ t : ℝ} {k : ℕ}

def size (δ t : ℝ) := ⌈exp ((1+δ)*t)⌉₊

lemma size_pos (δ t : ℝ) : 0 < size δ t := Nat.ceil_pos.mpr (exp_pos _)
lemma size_floor (δ t : ℝ) : exp ((1+δ)*t) ≤ size δ t := Nat.le_ceil _

lemma beats (hd : 0 < δ) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C ≤ exp (δ*t) :=
  (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hd)).eventually (eventually_ge_atTop C)

lemma tally_small (hd : 0 < δ) (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, 2*tally (size δ t) k ≤ exp (8*((1+3*δ)*t)) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),beats hd (4*((k:ℝ)+1)+1),
    beats (show 0 < 8*δ by positivity) 2] with t ht h h'
  have hu := one_le_exp_iff.mpr (show 0 ≤ (1+δ)*t by positivity)
  have hv : (size δ t:ℝ) ≤ 2*exp ((1+δ)*t) :=
    (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith only [hu])
  have hw : 2*((k:ℝ)+1)*size δ t+1 ≤ exp ((1+2*δ)*t) := by
    rw [show (1+2*δ)*t = δ*t + (1+δ)*t by ring,exp_add]
    linarith only [hu,mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ k+1 by positivity),
      mul_le_mul_of_nonneg_right h (exp_pos ((1+δ)*t)).le]
  unfold tally
  refine (mul_le_mul h' (pow_le_pow_left₀ (by positivity) hw 8) (by positivity)
    (exp_pos _).le).trans_eq ?_
  rw [← exp_nat_mul,← exp_add]
  congr 1; push_cast; ring

lemma cost_small (hd : 0 < δ) (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ B : ℕ, (B:ℝ) ≤ exp ((1+δ/4)*t) →
      cost (size δ t) B k ≤ exp ((k:ℝ)*(-(δ/2)*t)) := by
  filter_upwards [beats (show 0 < δ/4 by positivity) 128] with t h B hB
  have hn := size_pos δ t
  rw [cost,exp_nat_mul]
  refine pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr ?_) _
  refine (mul_le_mul h hB (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (size_floor δ t) (exp_pos _).le)
  rw [← exp_add,← exp_add]
  exact le_of_eq (by congr 1; ring)

lemma bandwidth (hd : 0 < δ) :
    ∃ k : ℕ, ∀ᶠ t : ℝ in atTop,
      2*tally (size δ t) k ≤ exp (8*((1+3*δ)*t)) ∧
      ∀ B : ℕ, (B:ℝ) ≤ exp ((1+δ/4)*t) →
        2*tally (size δ t) k * cost (size δ t) B k ≤ 1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8*(1+3*δ)/(δ/2))
  rw [div_lt_iff₀ (by positivity)] at hk
  refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),tally_small hd k,cost_small hd k] with
    t ht h₁ h₂
  refine ⟨h₁,fun B hb => (mul_le_mul h₁ (h₂ B hb) cost_nn (exp_pos _).le).trans ?_⟩
  rw [← exp_add,exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_right hk.le ht]

end
end Sixteen.Front

end

section
-- Uniform
open Finset CMGold Real Filter
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {m : ℕ} {γ δ ε t : ℝ} {z : O}

def Strong {I : Type} [Fintype I] (u : I → Oˣ) (γ δ t : ℝ) :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] (φ : O →+ G) (z : O)
    (s : Finset (AddChar G ℂ)) (B : ℕ), (B:ℝ) ≤ exp ((1+δ/4)*t) →
    ∀ D : ℝ, 0 ≤ D → Degree (pull φ z) s B D → ∀ r : ℝ, 0 ≤ r →
    (∀ ξ ∈ s, γ+r^3 ≤ score φ z (fun i => (u i:O)) ξ) →
    (s.card:ℝ)*exp (2*(r*(4*t/(1+δ)))) ≤ exp (8*((1+4*δ)*t))*D

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem strong_at_scale (hm : 0 < m) (z : O) (hγ : 0 < γ)
    (hd : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (u : I → Oˣ),
      (∀ h : ℕ, exp ((1+δ)*t) ≤ h → Fits z m h ε (fun i => (u i:O))) ∧
      Strong u γ δ t := by
  obtain ⟨E,Z,L,hE,hZ,hL,hs⟩ := scheme hm (show 3 ≤ 3 by decide) hγ hd
    (show 0 < 2*δ by positivity)
  obtain ⟨k,hk⟩ := bandwidth hd
  have hT : Tendsto (fun t : ℝ => 4*t) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ), hT.eventually hs,hk,
    cap_fits (m:=m) z E hE hd hε,buffer_small (geoConst K*(4*L)) E hd]
    with t ht h hkb ht' hbound
  have hsum : ∑ _ : Fin 4, t = 4*t := by simp
  obtain ⟨I,ft,ne,u,hu,hc,hp⟩ := h (fun _ => t)
    (by rw [hsum]; positivity) hsum.le
  let _ : Fintype I := ft
  rw [hsum] at hc
  refine ⟨I,ft,ne,u,fun n hn => ht' n hn hu,?_⟩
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
-- Denominator
open NumberField Finset CMGold
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {B H Q : ℕ} {I J : Ideal O} {f g : Freq}

def Period (I : Ideal O) (f : Freq) := ∀ x y, x - y ∈ I → f x = f y
def FinitePhase (Q : ℕ) (f : Freq) :=
  ∃ I : Ideal O, I ≠ 0 ∧ I.absNorm ≤ Q ∧ Period I f

lemma Period.mono (h : Period I f) (hle : J ≤ I) : Period J f :=
  fun x y hxy => h x y (hle hxy)

lemma tiny_residue (hi : I ≠ 0) (hh : I.absNorm < H^8) (hb : geoConst K * H ≤ B) (x : O) :
    ∃ y : O, x-y ∈ I ∧ ht y ≤ B := by
  let _ : Finite (O ⧸ I) := (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos hi).ne'
  let _ := Fintype.ofFinite (O ⧸ I)
  let q := (Ideal.Quotient.mk I).toAddMonoidHom
  have hq : Fintype.card (O ⧸ I) < H^8 := by
    rwa [← Nat.card_eq_fintype_card,← Submodule.cardQuot_apply,← Ideal.absNorm_apply]
  have hm a (h : q a = 0) b : q (a*b) = 0 := by
    change Ideal.Quotient.mk I a = 0 at h
    change Ideal.Quotient.mk I (a*b) = 0
    rw [map_mul,h,zero_mul]
  obtain ⟨y,hy,hy'⟩ := small_representative q Ideal.Quotient.mk_surjective hm hq (q x)
  exact ⟨y,Ideal.Quotient.eq.mp hy.symm,hy'.trans hb⟩

lemma Period.norm (h : Period I f) (hi : I ≠ 0) (x : O) : ‖f x‖ = 1 := by
  let q := (Ideal.Quotient.mk I).toAddMonoidHom
  let _ : Finite (O ⧸ I) := (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos hi).ne'
  let _ := Fintype.ofFinite (O ⧸ I)
  let n := Fintype.card (O ⧸ I)
  have hx : n • x - 0 ∈ I := by
    rw [sub_zero,← Ideal.Quotient.eq_zero_iff_mem,map_nsmul]
    exact card_nsmul_eq_zero
  have he := h _ _ hx
  rw [AddChar.map_nsmul_eq_pow,AddChar.map_zero_eq_one] at he
  have hz := congrArg Norm.norm he
  rw [norm_pow,norm_one,← one_pow n] at hz
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (Fintype.card_pos.ne')).mp hz

lemma FinitePhase.norm (h : FinitePhase Q f) (x : O) : ‖f x‖ = 1 := by
  obtain ⟨_,hi,_,hf⟩ := h
  exact hf.norm hi x

end
end Sixteen.Front

end

section
-- RationalGap
open NumberField Finset CMGold
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {B H Q : ℕ} {I : Ideal O} {f g : Freq}

lemma Period.gap (hi : I ≠ 0) (hf : Period I f) (hg : Period I g) (hne : f ≠ g) :
    ∃ x, 1 ≤ ‖f x - g x‖ := by
  let _ : Finite (O ⧸ I) := (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos hi).ne'
  let _ := Fintype.ofFinite (O ⧸ I)
  let q := Ideal.Quotient.mk I
  choose r hr using (Ideal.Quotient.mk_surjective (I:=I))
  let F (x : O) := ‖f x - g x‖
  obtain ⟨t,_,ht⟩ := exists_max_image univ (fun t => F (r t)) univ_nonempty
  let y := r t
  have he (x : O) : F x ≤ F y := by
    have hp : x - r (q x) ∈ I := Ideal.Quotient.eq.mp (hr (q x)).symm
    unfold F
    rw [hf _ _ hp,hg _ _ hp]
    exact ht (q x) (mem_univ _)
  have hp : 0 < F y := by
    by_contra! hn
    apply hne
    ext x
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ((he x).trans hn))
  have hh := he (y+y)
  change ‖f (y+y) - g (y+y)‖ ≤ F y at hh
  rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,← sq,← sq,
    sq_sub_sq,norm_mul] at hh
  have hy : ‖f y + g y‖ ≤ 1 := by
    by_contra! hn
    have hhh := mul_lt_mul_of_pos_right hn hp
    unfold F at *
    linarith only [hh,hhh]
  have hs : 2 ≤ ‖f y + g y‖ + ‖f y - g y‖ := by
    have hu := norm_add_le (f y + g y) (f y - g y)
    rw [show f y + g y + (f y - g y) = 2 * f y by ring,norm_mul,
      hf.norm hi, mul_one] at hu
    simpa using hu
  exact ⟨y,by linarith only [hs,hy]⟩

lemma FinitePhase.gap (hf : FinitePhase Q f) (hg : FinitePhase Q g)
    (hh : Q^2 < H^8) (hb : geoConst K * H ≤ B) (hne : f ≠ g) :
    ∃ x : O, ht x ≤ B ∧ 1 ≤ ‖f x - g x‖ := by
  obtain ⟨I,hi,hiq,hf⟩ := hf
  obtain ⟨J,hj,hjq,hg⟩ := hg
  have hI : I*J ≠ 0 := mul_ne_zero hi hj
  have h₁ : (I*J).absNorm < H^8 := by
    rw [map_mul]
    exact (Nat.mul_le_mul hiq hjq).trans_lt (by rwa [sq] at hh)
  have hfi : Period (I*J) f := hf.mono Ideal.mul_le_left
  have hgi : Period (I*J) g := hg.mono Ideal.mul_le_right
  obtain ⟨x,hx⟩ := Period.gap hI hfi hgi hne
  obtain ⟨y,hy,hy'⟩ := tiny_residue hI h₁ hb x
  exact ⟨y,hy',by rwa [hfi _ _ hy,hgi _ _ hy] at hx⟩

end
end Sixteen.Front

end

section
-- RationalCost
open CMGold Finset Real Filter
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {B H Q : ℕ} {J : Type} {s : Finset J} {f r : J → Freq} {θ : Freq} {D : ℝ}

def Approx (B Q : ℕ) (θ : Freq) (r f : J → Freq) (s : Finset J) (D : ℝ) :=
  ∀ i ∈ s, FinitePhase Q (r i) ∧ Local B (f i) (θ * r i) (1/4) ∧
    ((s.filter fun j => r j = r i).card:ℝ) ≤ D

theorem Approx.degree (h : Approx B Q θ r f s D) (hu : ∀ x, ‖θ x‖ = 1)
    (hh : Q^2 < H^8) (hb : geoConst K * H ≤ B) : Degree f s B D := by
  intro i hi
  obtain ⟨hi₁,hi₂,hi₃⟩ := h i hi
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hi₃
  intro j hj
  obtain ⟨hj,hn⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hj,?_⟩
  by_contra! hne
  obtain ⟨hj₁,hj₂,_⟩ := h j hj
  obtain ⟨x,hx,hx'⟩ := hi₁.gap hj₁ hh hb (Ne.symm hne)
  have ha := hi₂ x hx
  have hb' := hj₂ x hx
  have hl : 1 ≤ ‖(θ*r i) x - (θ*r j) x‖ := by
    rw [mul_apply,mul_apply,← mul_sub,norm_mul,hu,one_mul]
    exact hx'
  refine hn ⟨x,hx,?_⟩
  have he := norm_add_le ((θ*r i) x - f i x) (f i x - (θ*r j) x)
  rw [sub_add_sub_cancel,norm_sub_rev ((θ*r i) x) (f i x)] at he
  have he' := norm_add_le (f i x-f j x) (f j x - (θ*r j) x)
  rw [sub_add_sub_cancel] at he'
  linarith only [hl,ha,hb',he,he']

def denHeight (t : ℝ) := ⌈exp t⌉₊ + 1
def horizon (t : ℝ) := ⌈geoConst K * denHeight t⌉₊

lemma denHeight_gt {Q : ℕ} {t : ℝ} (h : Q ≤ exp (4*t)) : Q^2 < denHeight t ^8 := by
  have hh : exp t < denHeight t := by
    rw [denHeight,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.le_ceil (exp t)]
  have he : exp (4*t)^2 = exp t ^ 8 := by
    rw [← exp_nat_mul,← exp_nat_mul]
    congr 1; push_cast; ring
  have h' := (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans_lt
    (he.trans_lt (pow_lt_pow_left₀ hh (exp_pos _).le (by decide)))
  exact_mod_cast h'

lemma horizon_bound {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, (horizon t:ℝ) ≤ exp ((1+δ/4)*t) := by
  have hg := geoConst_pos K
  filter_upwards [eventually_ge_atTop (0:ℝ),beats (show 0 < δ/4 by positivity)
    (3*geoConst K+1)] with t ht he
  have hf : (denHeight t:ℝ) ≤ 3*exp t := by
    rw [denHeight,Nat.cast_add,Nat.cast_one]
    linarith only [one_le_exp_iff.mpr ht,Nat.ceil_lt_add_one (exp_pos t).le]
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ geoConst K*denHeight t)).le.trans ?_
  rw [add_mul,one_mul,exp_add]
  linarith only [one_le_exp_iff.mpr ht, mul_le_mul_of_nonneg_left he (exp_pos t).le,
    mul_le_mul_of_nonneg_left hf hg.le]

end
end Sixteen.Front

end

section
-- RationalMask
open Real CMGold Finset Filter
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {I : Type} [Fintype I]
  {φ : O →+ G} {z : O} {u : I → Oˣ}
  {m Q : ℕ} {γ δ t D r : ℝ} {θ : Freq} {ρ : AddChar G ℂ → Freq}
  {s : Finset (AddChar G ℂ)}

def exponent (δ r : ℝ) := 1+4*δ-r/(1+δ)

theorem Strong.counting (h : Strong u γ δ t)
    (hh : (horizon t:ℝ) ≤ exp ((1+δ/4)*t)) (hq : Q ≤ exp (4*t))
    (hu : ∀ x, ‖θ x‖ = 1) (hD : 0 ≤ D)
    (ha : Approx (horizon t) Q θ ρ (pull φ z) s D)
    (hr : 0 ≤ r) (hs : s ⊆ spectrum u (γ+r^3) φ z) :
    (s.card:ℝ) ≤ exp (8*t*exponent δ r)*D := by
  have hd := ha.degree hu (denHeight_gt hq) (Nat.le_ceil _)
  have hg := h φ z s _ hh D hD hd r hr (fun ξ hξ => (mem_filter.mp (hs hξ)).2)
  apply le_of_mul_le_mul_right _ (exp_pos (2*(r*(4*t/(1+δ)))))
  refine hg.trans_eq ?_
  rw [mul_right_comm (exp _) D,← exp_add]
  congr 2
  unfold exponent
  ring

def Damped {I : Type} [Fintype I] (u : I → Oˣ) (γ δ t : ℝ) :=
  Strong u γ δ t ∧ (horizon t:ℝ) ≤ exp ((1+δ/4)*t)

theorem damped_at_scale (hm : 0 < m) (z : O) (hγ : 0 < γ)
    (hd : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (u : I → Oˣ),
      (∀ h : ℕ, exp ((1+δ)*t) ≤ h → Fits z m h ε (fun i => (u i:O))) ∧
      Damped u γ δ t := by
  filter_upwards [strong_at_scale hm z hγ hd hε,horizon_bound hd] with t ht h
  obtain ⟨I,fi,ne,u,hu,h'⟩ := ht
  exact ⟨I,fi,ne,u,hu,h',h⟩

theorem Damped.counting (h : Damped u γ δ t) (hq : Q ≤ exp (4*t))
    (hu : ∀ x, ‖θ x‖ = 1) (hD : 0 ≤ D)
    (ha : Approx (horizon t) Q θ ρ (pull φ z) s D)
    (hr : 0 ≤ r) (hs : s ⊆ spectrum u (γ+r^3) φ z) :
    (s.card:ℝ) ≤ exp (8*t*exponent δ r)*D :=
  Strong.counting h.1 h.2 hq hu hD ha hr hs

end
end Sixteen.Front

end

section
-- EdgePrice
open Finset Real
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {A B : Type} {s : Finset A} {t : Finset B} {p : A → B → Prop} {M N : ℝ}

def BoundedRows (s : Finset A) (t : Finset B) (p : A → B → Prop) (M : ℝ) :=
  ∀ x ∈ s, ((t.filter (p x)).card:ℝ) ≤ M

def Output (s : Finset A) (t : Finset B) (p : A → B → Prop) (a : A → ℝ) (b : B → ℝ) :=
  ∑ x ∈ s, ∑ y ∈ t, if p x y then a x * b y else 0

lemma rows_sq (h : BoundedRows s t p M) (a : A → ℝ) :
    (∑ x ∈ s, ∑ y ∈ t, if p x y then (a x)^2 else 0) ≤ M * ∑ x ∈ s, (a x)^2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

theorem output_bound (h : BoundedRows s t p M) (h' : BoundedRows t s (fun i j => p j i) N)
    (a : A → ℝ) (b : B → ℝ) :
    Output s t p a b ^ 2 ≤ M*N * (∑ x ∈ s, (a x)^2)*(∑ y ∈ t, (b y)^2) := by
  let F : A × B → Prop := fun v => p v.1 v.2
  let d := (s ×ˢ t).filter F
  have h₁ : ∑ v ∈ d, a v.1 ^ 2 ≤ M * ∑ x ∈ s, (a x)^2 := by
    rw [sum_filter,sum_product]
    exact rows_sq h a
  have h₂ : ∑ v ∈ d, b v.2 ^ 2 ≤ N * ∑ x ∈ t, (b x)^2 := by
    rw [sum_filter,sum_product,sum_comm]
    exact rows_sq h' b
  have he : Output s t p a b = ∑ v ∈ d, a v.1 * b v.2 := by
    rw [sum_filter,sum_product]; rfl
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq d (fun v => a v.1) (fun v => b v.2)).trans ?_
  exact (mul_le_mul h₁ h₂ (by positivity) ((show 0 ≤ ∑ v ∈ d, a v.1 ^ 2 by
    positivity).trans h₁)).trans_eq (by ring)

end
end Sixteen.Front

end

section
-- RationalSchur
open Real Finset
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {I : Type} [Fintype I]
  {φ : O →+ G} {z w : O} {u v : I → Oˣ}
  {Q : ℕ} {γ δ t D M r a b : ℝ}
  {s l : Finset (AddChar G ℂ)} {p : AddChar G ℂ → AddChar G ℂ → Prop}

def RationalRows (s l : Finset (AddChar G ℂ)) (p : AddChar G ℂ → AddChar G ℂ → Prop)
    (φ : O →+ G) (z : O) (t : ℝ) (Q : ℕ) (D : ℝ) :=
  ∀ x ∈ s, ∃ (θ : Freq) (ρ : AddChar G ℂ → Freq), (∀ y, ‖θ y‖ = 1) ∧
    Approx (horizon t) Q θ ρ (pull φ z) (l.filter (p x)) D

lemma Damped.rows (h : Damped u γ δ t) (hq : Q ≤ exp (4*t))
    (hr : 0 ≤ r) (hs : l ⊆ spectrum u (γ+r^3) φ z)
    (ha : RationalRows s l p φ z t Q D) (hD : 0 ≤ D) :
    BoundedRows s l p (exp (8*t*exponent δ r)*D) := by
  intro x hx
  obtain ⟨_,_,hf,hg⟩ := ha x hx
  exact h.counting hq hf hD hg hr ((filter_subset _ _).trans hs)

def surplus (δ a b : ℝ) := (a+b)/(1+δ)-(1+8*δ)

theorem Damped.schur (hu : Damped u γ δ t) (hv : Damped v γ δ t)
    (hq : Q ≤ exp (4*t)) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : s ⊆ spectrum u (γ+a^3) φ z) (hl : l ⊆ spectrum v (γ+b^3) φ w)
    (h₁ : RationalRows s l p φ w t Q D)
    (h₂ : RationalRows l s (fun i j => p j i) φ z t Q M)
    (x y : AddChar G ℂ → ℝ) :
    (Output s l p x y / exp (4*t)) ^ 2 ≤ exp (-(8*t*surplus δ a b)) * (D*M) *
      (∑ i ∈ s, (x i)^2) * (∑ j ∈ l, (y j)^2) := by
  have hx := output_bound (hv.rows hq hb hl h₁ hD) (hu.rows hq ha hs h₂ hM) x y
  rw [div_pow,div_le_iff₀ (by positivity)]
  refine hx.trans_eq ?_
  have he : exp (8*t*exponent δ b)*exp (8*t*exponent δ a) =
      exp (-(8*t*surplus δ a b))*exp (4*t)^2 := by
    rw [← exp_nat_mul,← exp_add,← exp_add]
    congr 1; unfold exponent surplus; push_cast; ring
  rw [mul_mul_mul_comm (exp _) D,he]
  ring

end
end Sixteen.Front

end
