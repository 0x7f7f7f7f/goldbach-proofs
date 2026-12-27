import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup086

-- SPDX-License-Identifier: Apache-2.0

section
-- UnitStack
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}



variable {F : Parts}

def stack (A : Front.Batch) (F : Parts) (Z : Front.Batch) := (A.pair (gather F)).pair Z

def pile (F : Parts) (Z : Front.Batch) := (gather F).pair Z

def Tested (S : Suite) (U : Front.Batch) (d t : ℝ) :=
  ∀ i, (S i).Accurate U d (t^41)

structure ArrayOf (m : ℕ) (F : Parts) (U : Front.Batch) (S : Suite)
    (d t L K₀ : ℝ) : Prop where
  same : ∀ i, (S i).V = F i
  safe : ∀ i, (S i).W.safe m L
  last : ∀ i, (S i).S.safe m K₀
  tested : Tested S U d t

lemma ArrayOf.sampled {K₀ : ℝ} (ha : ArrayOf m F U S G.d t L K₀) :
    Sampled G S U (t^41) := ⟨ha.tested⟩

structure Gaps (m : ℕ) (d t L : ℝ) (Z : Front.Batch) : Prop where
  safe : Z.safe m L
  flat : FlatMoves Z m L
  space : Spaced Z (t^41)
  card : 1/(Fintype.card Z.I:ℝ) ≤ d^2/2

lemma gap_units (hm : 0 < m) (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, ∃ Z, Gaps m d t (t^42) Z := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(d^2/2))
  have hN' : (0:ℝ) < N := lt_trans (by positivity) hN
  let _ : NeZero N := ⟨(Nat.cast_pos.mp hN').ne'⟩
  obtain ⟨C,hc,h⟩ := Stripe.gap_sample hm N
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop (1:ℝ)] with t ht ht'
  have h₁ : 1 ≤ t^41 := one_le_pow₀ ht'
  obtain ⟨Z,hz,hf,hs,hk⟩ := h (t^41) h₁
  have h₂ : C*t^41 ≤ t^42 := by
    rw [show 42=41+1 by decide,pow_succ,mul_comm C]
    exact mul_le_mul_of_nonneg_left ht (zero_le_one.trans h₁)
  refine ⟨Z,hz.mono h₂,hf.mono h₂,hs,?_⟩
  rw [hk,div_le_iff₀ hN']
  exact le_of_lt ((div_lt_iff₀' (by positivity : (0:ℝ)<d^2/2)).mp hN)

lemma arrange {K₀ : ℝ} (hZ : Gaps m d t K₀ Z) (hA : A.safe m x)
    (hV : ∀ i, V.Covers (F i) m y) :
    ∃ S, ArrayOf m F (A.pair (V.pair Z)) S d t (x+y) K₀ := by
  choose W hw hs using fun i => samples_extend (hV i) hA Z
  exact ⟨fun i => ⟨F i,W i,Z⟩,fun _ => rfl,hw,fun _ => hZ.safe,fun i =>
    ⟨hs i,hZ.card,hZ.space⟩⟩

lemma main_array {K₀ : ℝ} (hZ : Gaps m d t K₀ Z) (hA : A.safe m x) (hU : U.safe m y)
    (hF : ∀ i, (F i).safe m L) :
    ∃ S, ArrayOf m F (A.pair (stack U F Z)) S d t (x+(y+3*L)) K₀ :=
  arrange hZ hA (keep_part hU hF)

lemma visit_array {K₀ : ℝ} (hZ : Gaps m d t K₀ Z) (hA : A.safe m x)
    (hF : ∀ i, (F i).safe m L) :
    ∃ S, ArrayOf m F (A.pair (pile F Z)) S d t (x+3*L) K₀ :=
  arrange hZ hA (covers_gather hF)

end
end Sixteen.Front.Bridge.Rates

end

section
-- UnitSmall
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}



lemma large_ray (b c : Bool) : Tendsto (logRadius b c) atTop atTop :=
  ((Meter.ray ⟨id,tendsto_id⟩ b c).large)

lemma ray_price (b c : Bool) (R : Meter l) :
    (R.pow 41).Slope (R.ray b c).size 0 := by
  cases c
  · exact (R.first_last b).lift (R.right_41 b)
  exact R.right_41 b

lemma ray_cap : ∀ᶠ t : ℝ in atTop, ∀ j : Lane,
    0 < logRadius j.1 j.2 t ∧ logRadius j.1 j.2 t ≤ t^41 := by
  let R : Meter (atTop : Filter ℝ) := ⟨id,tendsto_id⟩
  apply eventually_all.mpr
  intro j
  exact ((R.ray j.1 j.2).pos.and
    (((ray_price j.1 j.2 R).lt (R.pow 41).self zero_lt_one).mono fun _ h => h.le))

lemma reach_thin (hd : 0 < d) (hd' : d ≤ 1/8) (ht : 0 ≤ t) :
    reach d t ≤ (1-d)*t := by
  have h : 1+d ≤ (1-d)*(1+4*d) := by nlinarith
  have hp : 0 ≤ tick d t := by unfold tick; positivity
  have he := mul_le_mul_of_nonneg_right h hp
  rw [mul_assoc (1-d),tick_multiply hd] at he
  exact he

structure Material (m : ℕ) (d t : ℝ) (F : Parts) : Prop where
  small : ∀ i, (F i).safe m ((1-d)*logRadius i.1 i.2 t)
  safe : ∀ i, (F i).safe m (t^41)

lemma chunks (hm : 0 < m) (hd : 0 < d) (hd' : d ≤ 1/8) :
    ∀ᶠ t : ℝ in atTop, ∃ F : Parts, Material m d t F ∧
      ∀ i, Dense m d (logRadius i.1 i.2 t) (F i) := by
  have h₁ := eventually_all.mpr fun i : Lane =>
    (large_ray i.1 i.2).eventually (dense hm hd)
  filter_upwards [h₁,ray_cap] with t hs he
  choose F hF using hs
  have hu (i : Lane) := (hF i).safe.mono (reach_thin hd hd' (he i).1.le)
  exact ⟨F,⟨hu,fun i => (hu i).mono ((mul_le_of_le_one_left (he i).1.le
    (by linarith only [hd])).trans (he i).2)⟩,hF⟩

def Bright (F : Parts) (d t θ : ℝ) :=
  ∀ i : Lane, RankAt i.1 i.2 t (F i) (θ/16-6*d) (visitRank θ)

set_option maxHeartbeats 800000 in
lemma stripes (hm : 0 < m) (hd : 0 < d) (hd' : d ≤ 1/8) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hh : 6*d ≤ θ/32) :
    ∀ᶠ t : ℝ in atTop, ∃ F : Parts, Material m d t F ∧ Bright F d t θ ∧
      ∀ i, FlatMoves (F i) m (t^82) := by
  have hx : 0 < θ/16-6*d := by linarith
  have hx' : θ/16-6*d ≤ 1 := by linarith
  have hs := eventually_all.mpr fun i : Lane =>
    (large_ray i.1 i.2).eventually (Stripe.sample hm hx hx')
  filter_upwards [hs,ray_cap] with t hv he
  choose F hF using hv
  have hu (i : Lane) := (hF i).1.mono
    (show logRadius i.1 i.2 t/2 ≤ (1-d)*logRadius i.1 i.2 t by
      nlinarith only [mul_le_mul_of_nonneg_right hd' (he i).1.le,(he i).1])
  refine ⟨F,⟨hu,fun i => (hu i).mono ((mul_le_of_le_one_left (he i).1.le
    (by linarith only [hd])).trans (he i).2)⟩,?_,?_⟩
  · intro i
    have h₀ := (hF i).2.2 _ (cap_lb _)
    refine ⟨exp_pos _,fun v => (h₀.small v).trans (exp_le_exp.mpr ?_),h₀.same,h₀.idem⟩
    have h : -((θ/16-6*d)/16) ≤ -8*visitRank θ := by unfold visitRank; linarith
    exact mul_le_mul_of_nonneg_right h (he i).1.le
  intro i
  apply (hF i).2.1.mono
  rw [show 82 = 41*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (he i).1.le (he i).2 _

end
end Sixteen.Front.Bridge.Rates

end

section
-- UnitRoom
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh Patch
variable {F F' : Parts} {Y₀ : ℕ}



def pad (s : Zoom) (t : ℝ) := s.ρ*t^100
def under (s : Zoom) (t a : ℝ) := (1-a*s.ρ)*t^100

lemma pad_nn (s : Zoom) (t : ℝ) : 0 ≤ pad s t :=
  mul_nonneg s.rp.le (by positivity)

lemma under_eq (s : Zoom) (t a : ℝ) : under s t a = t^100-a*pad s t := by
  unfold under pad
  ring

lemma pad_money (s : Zoom) (t : ℝ) : 2*pad s t ≤ s.δ*s.time t := by
  have h : 2*s.ρ*(1+14*s.δ) ≤ s.δ := by
    unfold Zoom.ρ
    nlinarith only [s.dp,mul_le_mul_of_nonneg_right s.dt s.dp.le]
  have hc := mul_le_mul_of_nonneg_right h (s.tp t)
  rw [mul_assoc (2*s.ρ),s.clock] at hc
  exact le_trans (by unfold pad; exact (mul_assoc _ _ _).symm.le) hc

lemma joint_margin (h : Joint A m s.γ s.δ r (s.time t)) :
    A.safe m (under s t 16) := by
  apply h.1.1.mono
  rw [under_eq]
  linarith only [pad_money s t,s.clock t,mul_nonneg s.dp.le (s.tp t)]

structure Packing (s : Zoom) (t : ℝ) : Prop where
  low : 1 ≤ t
  cost : 4*t^41 + t^42 ≤ pad s t
  rise : 4*t^82 + t^42 ≤ t^84

set_option maxRecDepth 4096 in
lemma packing (s : Zoom) : ∀ᶠ t : ℝ in atTop, Packing s t := by
  let R : Meter (atTop : Filter ℝ) := ⟨id,tendsto_id⟩
  have h₁ := ((R.step (show 41 < 100 by decide)).scale 4).add
    (R.step (show 42 < 100 by decide))
  have h₂ := ((R.step (show 82 < 84 by decide)).scale 4).add
    (R.step (show 42 < 84 by decide))
  filter_upwards [eventually_ge_atTop (1:ℝ),
      h₁.lt ((R.pow 100).self.scale s.ρ) (by linarith only [s.rp]),
      h₂.lt (R.pow 84).self (by norm_num)] with t ht ha hb
  exact ⟨ht,ha.le,hb.le⟩

lemma Packing.all (h : Packing s t) : t^41 ≤ pad s t ∧ 3*t^41 ≤ pad s t ∧ t^42 ≤ pad s t := by
  have ha := zero_le_one.trans h.low
  have hb : 0 ≤ t^41 := by positivity
  have hc : 0 ≤ t^42 := by positivity
  constructor
  · linarith only [h.cost,hb,hc]
  constructor <;> linarith only [h.cost,hb,hc]


end
end Sixteen.Front.Bridge.Rates

end

section
-- UnitAxes
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh Patch
variable {F F' : Parts} {Y₀ : ℕ}



lemma axes (hm : 0 < m) (hw : 1 ≤ s.ρ*narrowing m) :
    ∀ᶠ t : ℝ in atTop, (horizontal m t).safe m (pad s t) ∧ (column m t).safe m (pad s t) := by
  filter_upwards [scaleT_log,Three.tight_vertical (Three.stride_pos m) s.rp] with t hT hv
  have he : s.ρ/10*t^100 ≤ pad s t := by
    have hh := pad_nn s t
    unfold pad at *
    linarith
  constructor
  · intro i
    change unitScale m i.val ∈ _ ∧ ‖emb (unitScale m i.val:O)‖ ≤ _
    refine ⟨unitScale_frozen _ _,(pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun σ => ?_⟩
    refine (tight_embeddings hm s.rp hw (unitSquare_sub _ _ i.property) σ.embedding).trans ?_
    exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hT.2.2
      (div_nonneg s.rp.le (by norm_num))).trans he)
  intro j
  change Three.vertical j.val ∈ _ ∧ ‖emb (Three.vertical j.val:O)‖ ≤ _
  exact ⟨Three.frozen_vertical j.property,
    (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun σ =>
      (hv j.val j.property σ.embedding).trans (exp_le_exp.mpr he)⟩

lemma attach {K₀ : ℝ} (h : ArrayOf m F ((A.pair U).pair V) S d t L K₀) :
    ArrayOf m F (A.pair (U.pair V)) S d t L K₀ := by
  refine ⟨h.same,h.safe,h.last,fun i => ⟨?_,(h.tested i).2⟩⟩
  intro T hT ht φ z ξ
  refine le_trans (le_of_eq ?_) ((h.tested i).1 φ z ξ)
  refine expect_congr rfl fun j _ => congrArg norm ?_
  refine Fintype.expect_equiv (Equiv.prodAssoc A.I U.I V.I).symm _ _ fun x => ?_
  change ξ (φ (z*direction j*(A.raw x.1*(U.raw x.2.1*V.raw x.2.2)-1))) =
    ξ (φ (z*direction j*(A.raw x.1*U.raw x.2.1*V.raw x.2.2-1)))
  rw [mul_assoc (A.raw _)]

lemma ArrayOf.widen {K₀ : ℝ} (h : ArrayOf m F A S d t L K₀) (hle : L ≤ x) :
    ArrayOf m F A S d t x K₀ :=
  ⟨h.same,fun i => (h.safe i).mono hle,h.last,h.tested⟩


end
end Sixteen.Front.Bridge.Rates

end

section
-- UnitCost
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh Patch
variable {F F' : Parts} {Y₀ : ℕ}



variable {i i' : Oˣ}

def Within (i : Oˣ) (x : ℝ) := ‖emb (i:O)‖ ≤ exp x

lemma Within.mul (hi : Within i x) (hj : Within i' y) : Within (i*i') (x+y) := by
  unfold Within
  rw [Units.val_mul,emb_mul,exp_add]
  exact (norm_mul_le _ _).trans (mul_le_mul hi hj (norm_nonneg _) (exp_pos _).le)

lemma within_one : Within 1 0 := by
  unfold Within
  rw [Units.val_one,emb_one,exp_zero]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun σ => by simp

lemma Within.mono (hi : Within i x) (h : x ≤ y) : Within i y :=
  le_trans hi (exp_le_exp.mpr h)

def fare (z : O) := geoConst K * (geoConst K * ‖emb z‖) + 1

lemma fare_pos (z : O) : 0 < fare z := by
  have := geoConst_pos K
  unfold fare
  positivity

lemma length_mul (hi : Within i x) (z p : O) (hp : ht p ≤ y) :
    ht (z*(i:O)*p) ≤ fare z * exp x * y := by
  have hg := (geoConst_pos K).le
  have he : ‖emb (z*(i:O))‖ ≤ ‖emb z‖ * exp x := by
    rw [emb_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  have hz := (ht_le_norm_emb (z*(i:O))).trans (mul_le_mul_of_nonneg_left he hg)
  refine (ht_mul_le _ _).trans (mul_le_mul ?_ hp (ht_nonneg _) (mul_nonneg
    (fare_pos z).le (exp_pos x).le))
  refine (mul_le_mul_of_nonneg_left hz hg).trans ?_
  rw [← mul_assoc (geoConst K) (‖emb z‖),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le

def toll (z : O) := fare z * (geoConst K + ht (1:O))

lemma toll_pos (z : O) : 0 < toll z :=
  mul_pos (fare_pos _) (add_pos_of_pos_of_nonneg (geoConst_pos K) (ht_nonneg _))

lemma length_move (hi : Within i x) (hj : Within i' y) (hy : 0 ≤ y) (z : O) :
    ht (z*(i:O)*((i':O)-1)) ≤ toll z * exp (x+y) := by
  have hu : ht ((i':O)-1) ≤ (geoConst K+ht (1:O))*exp y := by
    rw [add_mul]
    exact (ht_sub_le _ _).trans (add_le_add
      ((ht_le_norm_emb _).trans (mul_le_mul_of_nonneg_left hj (geoConst_pos K).le))
      (le_mul_of_one_le_right (ht_nonneg _) (one_le_exp hy)))
  refine (length_mul hi z _ hu).trans_eq ?_
  rw [exp_add,toll]
  ring

lemma length_short (hi : Within i x) (hy : 0 ≤ y)
    (h : 2*fare z * exp (x+y) ≤ H) : Short (cap y) H z i := by
  intro v
  refine (length_mul hi z (lift v) ((cube_ht (lift_mem v)).trans (cap_ub hy))).trans ?_
  rw [exp_add] at h
  convert h using 1
  ring


end
end Sixteen.Front.Bridge.Rates

end

section
-- UnitBeam
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh Patch
variable {F F' : Parts} {Y₀ : ℕ}



structure Day (s : Zoom) (Y : ℕ) (z : O) (t : ℝ) : Prop where
  base : (Slide.rootsBox (freezeStep Y) t).safe (freezeStep Y) (pad s t)
  flat : (horizontal (freezeStep Y) t).safe (freezeStep Y) (pad s t)
  rise : (column (freezeStep Y) t).safe (freezeStep Y) (pad s t)
  shine : ∀ U : Front.Batch, U.safe (freezeStep Y) (under s t 6) →
    @shines (Slide.ceiling s.ρ) Y t z (visits U (freezeStep Y) t)

lemma day (hw : 1 ≤ s.ρ*narrowing (freezeStep Y₀)) (hz : z ≠ 0) (hz' : nrm z ≤ Y₀) :
    ∀ᶠ t : ℝ in atTop, Day s Y₀ z t := by
  let m := freezeStep Y₀
  have hm := freezeStep_pos Y₀
  let _ : Reach := Slide.ceiling s.ρ
  filter_upwards [axes hm hw,Slide.logged hm s.rp hw zero_lt_one,
    eventually_all.mpr fun i : Fin 8 => Slide.light hm s.rp s.rt hw (z*direction i)] with
    t ⟨hx,hy⟩ ⟨_,_,hr,hh⟩ he
  refine ⟨hr,hx,hy,fun U hU => ⟨hz,hz',?_⟩⟩
  rintro i ⟨j,w⟩
  have hl := he i _ ((hh U hU j).2 w.val w.property)
  change Light m ((↑(U.u j*Three.vertical w.val):O)*(z*direction i)) t at hl
  rw [mul_comm] at hl
  exact hl

lemma Day.flash (h : Day s Y₀ z t)
    (hu : U.safe (freezeStep Y₀) (under s t 14))
    (hv : V.safe (freezeStep Y₀) (pad s t)) (a : (visits U (freezeStep Y₀) t).I) :
    @shines (Slide.ceiling s.ρ) Y₀ t (z*(visits U (freezeStep Y₀) t).raw a) V := by
  let _ : Reach := Slide.ceiling s.ρ
  let m := freezeStep Y₀
  have hl := h.shine (U.pair V) ((hu.pair hv).mono (by
    rw [under_eq,under_eq]
    linarith only [pad_nn s t]))
  refine ⟨mul_ne_zero hl.1 (Units.ne_zero _),?_,?_⟩
  · rw [mul_comm,Front.Batch.raw,Slide.nrm_unit]
    exact hl.2.1
  intro i j
  have h₀ := hl.2.2 i ((a.1,j),a.2)
  have he : Mesh.ray (z*(visits U m t).raw a) V i j =
      Mesh.ray z (visits (U.pair V) m t) i ((a.1,j),a.2) := by
    change z*(U.raw a.1*(column m t).raw a.2)*direction i*V.raw j =
      z*direction i*(U.raw a.1*V.raw j*(column m t).raw a.2)
    ring
  rw [he]
  exact h₀


end
end Sixteen.Front.Bridge.Rates

end

section
-- UnitScene
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh Patch
variable {F F' : Parts} {Y₀ : ℕ}



structure Scene (s : Zoom) (Y : ℕ) (t d θ : ℝ) (A W V : Front.Batch)
    (J S : Suite) (F H : Parts) : Prop where
  pile : W.safe (freezeStep Y) (s.allowance t)
  safe : (A.pair W).safe (freezeStep Y) (under s t 14)
  small : V.safe (freezeStep Y) (pad s t)
  flat : FlatMoves V (freezeStep Y) (t^84)
  main : Material (freezeStep Y) d t F
  side : Material (freezeStep Y) d t H
  roots : ArrayOf (freezeStep Y) F (Palette.trunk (freezeStep Y) t (A.pair W)) J d t (under s t 13) (t^42)
  pool : ArrayOf (freezeStep Y) H ((horizontal (freezeStep Y) t).pair V) S d t (2*pad s t) (t^42)
  dense : Densities J d t
  bright : Lights S d t θ

lemma samples_of (hm : 0 < m) (hd : 0 < d) (hd' : d ≤ 1/8)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hh : 6*d ≤ θ/32) :
    ∀ᶠ t : ℝ in atTop, ∃ (F H : Parts) (Z : Front.Batch), Gaps m d t (t^42) Z ∧
      Material m d t F ∧ (∀ i, Dense m d (logRadius i.1 i.2 t) (F i)) ∧
      Material m d t H ∧ Bright H d t θ ∧ ∀ i, FlatMoves (H i) m (t^82) := by
  filter_upwards [gap_units hm hd,chunks hm hd hd',stripes hm hd hd' hθ hθ' hh] with
    t ⟨Z,hz⟩ ⟨F,hf,hf'⟩ ⟨H,he,he',hh'⟩
  exact ⟨F,H,Z,hz,hf,hf',he,he',hh'⟩

set_option maxHeartbeats 590000 in
lemma scenes (s : Zoom) (Y : ℕ) (z : O) (hd : 0 < d) (hd' : d ≤ 1/8)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hh : 6*d ≤ θ/32) :
    ∀ᶠ t : ℝ in atTop, Day s Y z t → ∀ A : Front.Batch, A.safe (freezeStep Y) (under s t 16) →
      ∃ W V J S F H, Scene s Y t d θ A W V J S F H := by
  filter_upwards [samples_of (freezeStep_pos Y) hd hd' hθ hθ' hh,packing s] with
    t ⟨F,H,Z,hZ,hf,hf',he,he',hh'⟩ hp hday A hA
  let m := freezeStep Y
  have hw : (pile F Z).safe m (pad s t) := ((safe_gather hf.safe).pair hZ.safe).mono hp.cost
  have hv : (pile H Z).safe m (pad s t) := ((safe_gather he.safe).pair hZ.safe).mono hp.cost
  obtain ⟨J,hJ⟩ := visit_array hZ (hday.base.pair hA) hf.safe
  obtain ⟨S,hS⟩ := visit_array hZ hday.flat he.safe
  refine ⟨pile F Z,pile H Z,J,S,F,H,hw.mono (s.cover_radius t), (hA.pair hw).mono ?_,
    hv,((flat_gather hh').pair hZ.flat).mono hp.rise,hf,he,(attach hJ).widen ?_,
    hS.widen ?_,?_,?_⟩
  · rw [under_eq,under_eq]
    linarith only [pad_nn s t]
  · rw [under_eq,under_eq]
    linarith only [hp.all.2.1,pad_nn s t]
  · linarith only [hp.all.2.1]
  · intro b c
    refine ⟨m,?_⟩
    rw [hJ.same]
    exact hf' (b,c)
  intro b c
  unfold Reading
  rw [hS.same]
  exact he' (b,c)


end
end Sixteen.Front.Bridge.Rates

end

section
-- UnitFrame
-- SPDX-License-Identifier: Apache-2.0


open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh Patch
variable {F F' : Parts} {Y₀ : ℕ}



def pocket (d x : ℝ) := cap ((1-d/2)*x)

lemma pocket_bound (hd : 0 < d) (hd' : d ≤ 1/8) : ∀ᶠ x : ℝ in atTop, ∀ m U,
    Front.Batch.safe U m ((1-d)*x) → sizeFits U 1 (pocket d x) := by
  let R : Meter (atTop : Filter ℝ) := ⟨id,tendsto_id⟩
  have h := eventually_all.mpr fun i : Fin 8 =>
    ((R.fixed (toll_pos (direction i))).mul (R.exp_rate (1-d))).le
      (R.exp_rate (1-d/2)) (by linarith)
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with x he hx m U hu i u
  have hn := mul_nonneg (show 0 ≤ 1-d by linarith only [hd']) hx
  have hl := length_move within_one (show Within (U.u u) ((1-d)*x) from (hu u).2)
    hn (direction i)
  rw [zero_add,Units.val_one,mul_one] at hl
  rw [one_mul]
  exact hl.trans ((he i).trans (cap_lb _))

lemma Meter.on_ray (R : Meter l) (b c : Bool) :
    (R.ray b c).Slope (R.core b).size 0 := by
  cases c
  · exact R.core_first b
  exact R.core_last b

lemma pockets (hd : 0 < d) (hd' : d ≤ 1/8) (b c : Bool) :
    ∀ᶠ t : ℝ in atTop, 64*(pocket d (logRadius b c t):ℝ)/radius b c t/d^2 ≤ bleed b t := by
  let R : Meter (atTop : Filter ℝ) := ⟨id,tendsto_id⟩
  let P := R.ray b c
  have hh := (P.exp_rate (1-d/2)).ceil (by linarith only [hd'])
  have h := (((P.fixed (show (0:ℝ)<64 by norm_num)).mul hh).div P.cap_rate).div
    (P.fixed (show 0 < d^2 by positivity))
  exact h.le ((R.bleed_rate b).lift (R.on_ray b c)) (by linarith only [hd])

lemma sizes (hd : 0 < d) (hd' : d ≤ 1/8) :
    ∀ᶠ t : ℝ in atTop, ∀ G : Gauge, G.d = d → ∀ m F, Material m d t F →
      ∀ i : Lane, SizedFor G i.1 i.2 t (F i) := by
  have h₀ := eventually_all.mpr fun i : Lane =>
    ((large_ray i.1 i.2).eventually (pocket_bound hd hd')).and (pockets hd hd' i.1 i.2)
  filter_upwards [h₀] with t ht G hg m F hf i
  refine ⟨pocket d (logRadius i.1 i.2 t), (ht i).1 m _ (hf.small i), ?_⟩
  rw [hg]
  exact (ht i).2


end
end Sixteen.Front.Bridge.Rates

end

section
-- UnitPermit
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh Patch
variable {F F' : Parts} {Y₀ : ℕ}



def Allows (m : ℕ) (Δ : AddSubgroup O) :=
  ∀ (w : O) (u : Oˣ), u ∈ coneE (frozenLevel m) → w*((u:O)-1) ∈ Δ

lemma allows {ε δ c : ℝ} {T h : ℕ} (Q : ConeSelection m 0 ε δ c C T h ∅) :
    Allows m Q.lattice := by
  intro w u hu
  rw [ConeSelection.lattice,coneLattice_mem]
  constructor
  · rw [map_mul,map_sub,((coneE_mem _ _).mp hu).2,map_one,sub_self,mul_zero]
  simp

def reachW (s : Zoom) (t : ℝ) := localW (4*s.ρ) t

structure Permit (s : Zoom) (z : O) (d t : ℝ) : Prop where
  packing : Packing s t
  bounds : ∀ i : Lane, 0 < logRadius i.1 i.2 t ∧ logRadius i.1 i.2 t ≤ t^41
  size : ∀ G : Gauge, G.d = d → ∀ m F, Material m d t F →
      ∀ i : Lane, SizedFor G i.1 i.2 t (F i)
  short : 2*fare z*exp (under s t 6) ≤ reachW s t
  move : ∀ i, toll (z*direction i)*exp (under s t 6) ≤ reachW s t

set_option maxRecDepth 4096 in
lemma at_reachW (s : Zoom) (hC : 0 < C) :
    ∀ᶠ t : ℝ in atTop, C*exp (under s t 6) ≤ reachW s t := by
  let R : Meter (atTop : Filter ℝ) := ⟨id,tendsto_id⟩
  have h := ((R.bulk.fixed hC).mul (R.bulk.exp_rate (1-6*s.ρ))).le
    (R.bulk.exp_rate (1-4*s.ρ)) (by linarith only [s.rp])
  exact h.mono fun _ hu => hu.trans (cap_lb _)

lemma permits (s : Zoom) (z : O) (hd : 0 < d) (hd' : d ≤ 1/8) :
    ∀ᶠ t : ℝ in atTop, Permit s z d t := by
  filter_upwards [packing s,ray_cap,sizes hd hd',at_reachW s (mul_pos zero_lt_two (fare_pos z)),
    eventually_all.mpr fun i => at_reachW s (toll_pos (z*direction i))] with t hp hr hf hh hm
  exact ⟨hp,hr,hf,hh,hm⟩

variable {i : Oˣ}

lemma Permit.moves (h : Permit s z d t) (ha : Allows m Δ) (hi : Within i x)
    (hv : V.safe m y) (hy : 0 ≤ y) (hc : x+y ≤ under s t 6) :
    Small V (z*(i:O)) Δ (reachW s t) := by
  intro j u
  refine ⟨ha _ _ (hv u).1,?_⟩
  rw [mul_right_comm z (i:O)]
  exact (length_move hi (show Within (V.u u) y from (hv u).2) hy (z*direction j)).trans
    ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr hc) (toll_pos _).le).trans (h.move j))


end
end Sixteen.Front.Bridge.Rates

end

section
-- UnitMeet
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh Patch
variable {F F' : Parts} {Y₀ : ℕ}



variable {i : Oˣ}

lemma ArrayOf.scale (h : ArrayOf m F U S d t L B)
    (j : Lane) (g : (S j).W.I) (a : (S j).S.I) :
    Within ((S j).scale g a) (L+B) :=
  Within.mul (show Within ((S j).W.u g) L from (h.safe j g).2) ((h.last j a).2)

lemma Permit.fit_at (h : Permit s z d t) (ha : Allows m Δ)
    (hg : G.d = d) (hv : Material m d t F)
    (he : ArrayOf m F U S d t y (t^42))
    (hi : Within i x) (hc : x+y ≤ under s t 11) (j : Lane) :
    Fitted j.1 j.2 G t (reachW s t) z i (S j) Δ (reachW s t) := by
  have hb := h.bounds j
  have hh := h.packing.all
  have h₁ : x+(y+t^42)+t^41 ≤ under s t 6 := by
    rw [under_eq] at hc ⊢
    linarith only [hc,hh.1,hh.2.2,pad_nn s t]
  have hm (g a) := hi.mul (he.scale j g a)
  refine ⟨?_, (he.tested j).2.2,?_,?_⟩
  · rw [he.same]
    exact h.size G hg m F hv j
  · intro g a
    rw [mul_assoc z,← Units.val_mul,he.same]
    exact h.moves ha (hm g a) (hv.safe j) (hb.1.le.trans hb.2) h₁
  intro g a
  apply length_short (hm g a) hb.1.le
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    ((add_le_add_right hb.2 _).trans h₁)) (mul_nonneg zero_le_two (fare_pos _).le)).trans h.short

lemma Permit.meet (h : Permit s z d t) (ha : Allows m Δ) (hg : G.d = d)
    (hv : Material m d t F) (he : ArrayOf m F U S d t y (t^42))
    (hu : U.safe m y) (hy : 0 ≤ y) (hi : Within i x) (hc : x+y ≤ under s t 11)
    (Y : ℕ) :
    Readings S U (z*(i:O)) Δ (reachW s t) ∧
    Near (passage Y t) G S (reachW s t) z i Δ (reachW s t) := by
  have hh := h.fit_at ha hg hv he hi hc
  refine ⟨⟨by positivity,h.moves ha hi hu hy ?_,fun a => (hh a).read⟩,
    fun b c => hh (b,c)⟩
  rw [under_eq] at hc ⊢
  linarith only [hc,pad_nn s t]

lemma under_nonneg (s : Zoom) (t : ℝ) : 0 ≤ under s t 13 :=
  mul_nonneg (by linarith only [s.rt]) (by positivity)


end
end Sixteen.Front.Bridge.Rates

end

section
-- UnitPlot
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh Patch
variable {F F' : Parts} {Y₀ : ℕ}



structure Plot (s : Zoom) (Y : ℕ) (z : O) (G : Gauge) (θ : ℝ)
    (U V : Front.Batch) (J S : Suite) : Prop where
  thin : Slide.thin (freezeStep Y) s.ρ G.t U
  main : Sampled G J (Palette.trunk (freezeStep Y) G.t U) (G.t^41)
  side : Sampled G S ((horizontal (freezeStep Y) G.t).pair V) (G.t^41)
  flat : FlatMoves V (freezeStep Y) (G.t^84)
  step : 8*G.t^84/(unitRadius (freezeStep Y) (scaleT G.t)+1:ℝ) ≤ θ/2
  dense : Densities J G.d G.t
  bright : Lights S G.d G.t θ
  shine : @shines (Slide.ceiling s.ρ) Y G.t z (visits U (freezeStep Y) G.t)
  visit : ∀ a, @shines (Slide.ceiling s.ρ) Y G.t
    (z*(visits U (freezeStep Y) G.t).raw a) V
  reads : ∀ Δ, Allows (freezeStep Y) Δ →
    Readings J (Palette.trunk (freezeStep Y) G.t U) z Δ (reachW s G.t) ∧
    Near (passage Y G.t) G J (reachW s G.t) z 1 Δ (reachW s G.t)
  sideways : ∀ Δ, Allows (freezeStep Y) Δ → ∀ a,
    Readings S ((horizontal (freezeStep Y) G.t).pair V)
      (z*(visits U (freezeStep Y) G.t).raw a) Δ (reachW s G.t) ∧
    Near (passage Y G.t) G S (reachW s G.t) z ((visits U (freezeStep Y) G.t).u a)
      Δ (reachW s G.t)

variable {W₀ : Front.Batch} {J : Suite}
lemma Scene.plot
    (h : Scene s Y₀ G.t G.d θ A W₀ V J S F F')
    (hp : Permit s z G.d G.t)
    (hd : Day s Y₀ z G.t)
    (hs : 8*G.t^84/(unitRadius (freezeStep Y₀) (scaleT G.t)+1:ℝ) ≤ θ/2) :
    Plot s Y₀ z G θ (A.pair W₀) V J S := by
  have ht : Slide.thin (freezeStep Y₀) s.ρ G.t (A.pair W₀) := by
    apply h.safe.mono
    change _ ≤ under s G.t 6
    rw [under_eq,under_eq]
    linarith only [pad_nn s G.t]
  refine ⟨ht,h.roots.sampled,h.pool.sampled,h.flat,hs,h.dense,h.bright,hd.shine _ ht,
    hd.flash h.safe h.small,?_,?_⟩
  · intro Δ ha
    have hb := (hd.base.pair h.safe).mono
      (show pad s G.t+under s G.t 14 ≤ under s G.t 13 by rw [under_eq,under_eq];linarith)
    have hc := hp.meet ha (G:=G) rfl h.main h.roots hb (under_nonneg s G.t) within_one
      (by rw [under_eq,under_eq];linarith only [pad_nn s G.t]) Y₀
    rw [Units.val_one,mul_one] at hc
    exact hc
  intro Δ ha a
  have he : Within ((visits (A.pair W₀) (freezeStep Y₀) G.t).u a) (under s G.t 13) := by
    have hb := (h.safe.pair hd.rise).mono
      (show under s G.t 14 + pad s G.t ≤ under s G.t 13 by rw [under_eq,under_eq];linarith)
    exact (hb a).2
  have hb := (hd.flat.pair h.small).mono
    (show pad s G.t + pad s G.t ≤ 2*pad s G.t by linarith)
  exact hp.meet ha (G:=G) rfl h.side h.pool hb (mul_nonneg zero_le_two (pad_nn ..))
    he (by rw [under_eq,under_eq];linarith) Y₀


end
end Sixteen.Front.Bridge.Rates

end

section
-- UnitBuild
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh Patch
variable {F F' : Parts} {Y₀ : ℕ}



lemma plots (hw : 1 ≤ s.ρ*narrowing (freezeStep Y₀)) (hz : z ≠ 0) (hz' : nrm z ≤ Y₀)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hh : 6*d ≤ θ/32) :
    ∀ᶠ t : ℝ in atTop, ∀ G : Gauge, G.d = d → G.t = t →
      ∀ r : ℝ, ∀ A : Front.Batch, Patch.Rich A (freezeStep Y₀) s.γ s.δ r (s.time t) →
        ∃ W V J S, Front.Batch.safe W (freezeStep Y₀) (s.allowance t) ∧
          Plot s Y₀ z G θ (A.pair W) V J S := by
  filter_upwards [permits s z hd hd',day hw hz hz',scenes s Y₀ z hd hd' hθ hθ' hh,
    shift_limit (freezeStep_pos Y₀) hθ] with t hp hday hs hstep G hg ht r A hA
  subst t
  obtain ⟨W,V,J,S,F,H,h⟩ := hs hday A (joint_margin hA.1)
  subst d
  exact ⟨W,V,J,S,h.pile,h.plot hp hday hstep⟩

lemma by_narrowing (p : ProductData) (s : Zoom) (hz : z ≠ 0) (had : Admissible z)
    (hs : s.β ≤ p.σ)
    (h : ∀ θ K₀ : ℝ, 0 < θ → θ ≤ 1 → 0 < K₀ →
      ∀ᶠ Y : ℕ in atTop, 1 ≤ s.ρ*narrowing (freezeStep Y) → nrm z ≤ Y →
        p.Refinement s z (freezeStep Y) θ K₀) :
    Represents z := by
  obtain ⟨w,hw⟩ := exists_nat_gt (1/s.ρ)
  have hw' := ((div_lt_iff₀' s.rp).mp hw).le
  obtain ⟨θ,K₀,ht,ht',hK,hc⟩ := Slide.calm_eventually s.rp s.rt p.waste_pos w hw'
  apply p.represents had
  refine ((narrowing_often w).and_eventually
    (hc.and ((h θ K₀ ht ht' hK).and (eventually_ge_atTop (nrm z))))).mono ?_
  rintro Y ⟨hy,h₁,h₂,hz'⟩
  have hx := h₂ (by rw [hy];exact hw') hz'
  apply p.trials s hz (freezeStep_pos Y) hs hx
  intro ε he he'
  exact h₁ hy p.center hz hz' he (by linarith only [he'])


end
end Sixteen.Front.Bridge.Rates

end

section
-- Ruler
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}



def spanSide (t : ℝ) := gridSide Angles.portion (scaleT t)

structure Ruler (ε : ℝ) where
  t : ℝ
  n : ℕ
  lo : (1+ε/2)*spanSide t < n
  hi : (n:ℝ) ≤ (1+ε)*spanSide t

namespace Ruler

def during (ε : ℝ) := comap (@Ruler.t ε) atTop
def scale (ε : ℝ) : Meter (during ε) := ⟨Ruler.t,tendsto_comap⟩

lemma lift {P : ℝ → ℕ → Prop} (h : ∀ᶠ i in during ε, P i.t i.n) :
    ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, (1+ε/2)*spanSide t < n →
      (n:ℝ) ≤ (1+ε)*spanSide t → P t n := by
  exact (eventually_comap.mp h).mono fun t ht n h₁ h₂ => ht ⟨t,n,h₁,h₂⟩ rfl

lemma side (R : Meter l) : R.bulk.Rate (fun i => (spanSide (R.size i):ℝ)) 1 := by
  refine (R.floor_scale.scale (show 0 < 4*Angles.portion from
    mul_pos (by norm_num) Angles.portion_pos)).squeeze
    (R.floor_scale.scale (mul_pos Angles.portion_pos (show (0:ℝ) < 8 by norm_num))) ?_
  filter_upwards [(scaleT_atTop.comp R.large).eventually (gridSide_bounds Angles.portion_pos)]
    with i hh
  exact ⟨hh.2.1,hh.2.2.trans_eq (mul_assoc _ _ _).symm⟩

lemma grid (he : 0 < ε) : (scale ε).bulk.Rate (fun i => (i.n:ℝ)) 1 :=
  ((side (scale ε)).scale (show 0 < 1+ε/2 by positivity)).squeeze
    ((side (scale ε)).scale (show 0 < 1+ε by positivity))
      (.of_forall fun i => ⟨i.lo.le,i.hi⟩)

lemma reach (s : Zoom) (he : 0 < ε) :
    Ridge (scale ε) Ruler.n (fun i => reachW s i.t) :=
  ⟨grid he,1-4*s.ρ,by linarith only [s.rp],
    ((scale ε).bulk.exp_rate (1-4*s.ρ)).ceil (by linarith only [s.rt])⟩

end Ruler


end
end Sixteen.Front.Bridge.Rates

end

section
-- RulerSlack
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}



def shelfN (s : Zoom) (t : ℝ) := ConeSelection.bigSide s.ρ t

namespace Meter
variable (R : Meter l) (s : Zoom)

lemma time_zero : R.bulk.Rate R.size 0 := R.weak.lift (R.base 100 (by decide))

lemma cost_zero : R.bulk.Rate (fun i => (stepK (R.size i):ℝ)) 0 := by
  have hm := R.mid.weak.lift R.age
  exact (hm.scale (show (0:ℝ)<10000 by norm_num)).ceil_of
    (R.mid.large.eventually (eventually_ge_atTop (1:ℝ)) |>.mono fun _ h => by
      linarith only [h])

lemma shelfN_rate : R.bulk.Rate (fun i => (shelfN s (R.size i):ℝ)) (1-s.ρ) :=
  (R.bulk.exp_rate (1-s.ρ)).floor (by linarith only [s.rt])

lemma reach_rate : R.bulk.Rate (fun i => (reachW s (R.size i):ℝ)) (1-4*s.ρ) :=
  (R.bulk.exp_rate (1-4*s.ρ)).ceil (by linarith only [s.rt])

lemma free_space : ∀ᶠ i in l, R.size i * (reachW s (R.size i):ℝ) ≤ (shelfN s (R.size i):ℝ)/2 := by
  have hm := (R.time_zero.mul (R.reach_rate s)).scale zero_lt_two
  exact (hm.le (R.shelfN_rate s) (by linarith only [s.rp])).mono
    fun _ h => (le_div_iff₀' zero_lt_two).mpr h

lemma band_lt : (1+11*s.δ)*(1/(1+14*s.δ)) < 1-s.ρ := by
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by linarith only [s.dp])]
  unfold Zoom.ρ
  linarith only [s.dp,mul_le_mul_of_nonneg_left s.dt s.dp.le]

set_option maxRecDepth 4096 in
lemma capacity_shelfN (hC : 0 < C) :
    ∀ᶠ i in l, C*(stepK (R.size i):ℝ)*(reachW s (R.size i):ℝ) +
      (blur s:ℝ)*(s.B (R.size i):ℝ) ≤ shelfN s (R.size i) := by
  have hh := (R.cost_zero.scale hC).mul (R.reach_rate s)
  have hb : 0 < (blur s:ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (div_pos (by norm_num) s.dp))
  have hx := ((R.band s).chain (R.zoom_back s)).scale hb
  exact (hh.add hx).le (R.shelfN_rate s) (max_lt (by linarith only [s.rp]) (band_lt s))

lemma buffer (he : 0 < ε) :
    ∀ᶠ i in l, (4:ℝ)*shelfN s (R.size i) ≤ ε/2*spanSide (R.size i) :=
  ((R.shelfN_rate s).scale (show (0:ℝ)<4 by norm_num)).le
    ((Ruler.side R).scale (by positivity)) (by linarith only [s.rp])

end Meter


end
end Sixteen.Front.Bridge.Rates

end
