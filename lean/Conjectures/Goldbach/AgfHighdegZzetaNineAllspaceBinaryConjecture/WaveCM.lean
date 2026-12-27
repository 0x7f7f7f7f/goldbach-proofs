import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.ScalesCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from BandMiddle in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


noncomputable section
open scoped Classical
namespace NineCM.Supply

def pruned (Ω : Set Triple) (T : ℕ) := (primeBox T).filter (· ∈ Ω)

lemma pruned_sub (Ω : Set Triple) (T : ℕ) : pruned Ω T ⊆ primeBox T := Finset.filter_subset _ _
lemma pruned_mem {Ω : Set Triple} {x : Triple} {T : ℕ} (h : x ∈ pruned Ω T) :
    ‖x‖ ≤ (T:ℝ) ∧ good x ∧ T^4 < nval x := primeBox_mem.mp (pruned_sub Ω T h)

end NineCM.Supply
end

variable (Ω : Set NineCM.Triple)

section

/-!
Concrete torus indicators, the real symbol of a symmetric set of units,
and the physical moment estimates needed by the pre-sieve.
-/

open Finset Filter
open Real (log exp sqrt exp_pos)
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace NineCM.Mid
open NineCM.Field Supply Edge

variable {T N : ℕ} {z : Triple} {P U : Finset Triple} {x : Triple}

def moveBy (z : Triple) (U : Finset Triple) (u : U) : Triple := prod u.val z
def shape (z : Triple) (U : Finset Triple) : Finset Triple := U.image (fun u => prod u z)
def mask (P : Finset Triple) (x : Triple) : ℝ := if x ∈ P then 1 else 0
def flag (N : ℕ) (P : Finset Triple) (x : Grid N) : ℂ :=
  if x ∈ P.image (reduce N) then 1 else 0

lemma prod_injective (hz : z ≠ 0) : Function.Injective (fun u => prod u z) := by
  intro x y he
  change prod x z = prod y z at he
  have hz' : ofTriple z ≠ 0 := by
    exact fun h => hz (ofTriple_inj (by rw [h,map_zero]))
  exact ofTriple_inj (mul_right_cancel₀ hz' (by rw [← ofTriple_mul,← ofTriple_mul,he]))

lemma prod_negative (u z : Triple) : prod (-u) z = -prod u z := by
  apply ofTriple_inj
  rw [ofTriple_mul,map_neg,map_neg,ofTriple_mul,neg_mul]

lemma attach_avg {α K : Type} [RCLike K] (U : Finset α) (f : α → K) :
    (𝔼 u : U, f u.val) = 𝔼 u ∈ U, f u := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_univ,Fintype.card_coe,
    ← sum_attach U f,attach_eq_univ]

lemma shape_avg (hz : z ≠ 0) (U : Finset Triple) (f : Triple → ℝ) :
    (𝔼 u : U, f (moveBy z U u)) = 𝔼 y ∈ shape z U, f y := by
  rw [shape,expect_eq_sum_div_card (s:=U.image _),sum_image (prod_injective hz).injOn,
    card_image_of_injective _ (prod_injective hz)]
  exact (attach_avg U (fun u => f (prod u z))).trans (expect_eq_sum_div_card _ _)

def Symmetric (U : Finset Triple) := ∀ u ∈ U, -u ∈ U

lemma symbol_size [NeZero N] (hs : Symmetric U) (z : Triple) (ξ : Freq N) :
    size (reduce N) (moveBy z U) ξ = |symbol z U ξ| := by
  let t := fun u : U => ξ (reduce N (prod u.val z))
  let σ : U ≃ U :=
    { toFun := fun u => ⟨-u.val,hs _ u.property⟩
      invFun := fun u => ⟨-u.val,hs _ u.property⟩
      left_inv := fun u => Subtype.ext (neg_neg _)
      right_inv := fun u => Subtype.ext (neg_neg _) }
  have he : conj (𝔼 u, t u) = 𝔼 u, t u := by
    rw [map_expect]
    apply Fintype.expect_equiv σ
    intro u
    change conj (ξ (reduce N (prod u.val z))) = ξ (reduce N (prod (-u.val) z))
    rw [prod_negative,map_neg,AddChar.map_neg_eq_conj]
  have hr : (𝔼 u, t u) = (symbol z U ξ : ℂ) := by
    rw [symbol,← Complex.re_expect,← attach_avg U]
    change (𝔼 u, t u) = ((𝔼 u, t u).re : ℂ)
    exact (Complex.conj_eq_iff_re.mp he).symm
  change ‖𝔼 u, t u‖ = _
  rw [hr,Complex.norm_real,Real.norm_eq_abs]

lemma prime_sub (T : ℕ) : pruned Ω T ⊆ box3 T :=
  fun _ hx => box_mem.mpr (pruned_mem hx).1

lemma flag_support (hP : P ⊆ box3 T) (x : Grid N) (hx : x ∉ centers N (3*T))
    (y : Triple) (hy : ‖y‖ ≤ 2*T) :
    flag N P (x+reduce N y) = 0 := by
  rw [flag]
  refine ite_eq_right ?_
  intro he
  obtain ⟨v,hv,hev⟩ := mem_image.mp he
  refine hx (mem_image.mpr ⟨v-y,box_mem.mpr ?_,?_⟩)
  · push_cast
    exact (norm_sub_le _ _).trans (by linarith only [hy,box_mem.mp (hP hv)])
  rw [map_sub,hev,add_sub_cancel_right]

lemma flag_reduce (hN : 6*T < N) (hP : P ⊆ box3 T) (hx : ‖x‖ ≤ 3*T) :
    flag N P (reduce N x) = (mask P x:ℂ) := by
  have he : reduce N x ∈ P.image (reduce N) ↔ x ∈ P := by
    refine ⟨fun h => ?_,mem_image_of_mem _⟩
    obtain ⟨v,hv,he⟩ := mem_image.mp h
    have h₁ : x ∈ box3 ((3*T:ℕ):ℝ) := box_mem.mpr (by push_cast; exact hx)
    have h₂ : v ∈ box3 ((3*T:ℕ):ℝ) := box_mem.mpr (by
      push_cast
      linarith only [box_mem.mp (hP hv),norm_nonneg v])
    rwa [grid_inj (by omega : 2*(3*T)<N) h₂ h₁ he] at hv
  by_cases hx' : x ∈ P <;> simp [flag,mask,he,hx']

variable [NeZero N]

lemma flag_fourier (hN : 6*T < N) (hP : P ⊆ box3 T) (ξ : Freq N) :
    Seven.fiberFourier (flag N P) ξ = wave P ξ := by
  have hi : Set.InjOn (reduce N) (P : Set Triple) :=
    (grid_inj (by omega : 2*T < N)).mono hP
  simp only [Seven.fiberFourier,flag,ite_mul,one_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_image hi]
  rfl

omit [NeZero N] in
lemma flag_shift_zero (hP : P ⊆ box3 T) (hs : ∀ u : U, ‖moveBy z U u‖ ≤ T)
    (x : Grid N) (hx : x ∉ centers N (2*T)) :
    shifted (reduce N) (moveBy z U) (flag N P) x = 0 := by
  refine expect_eq_zero fun u _ => ?_
  rw [flag]
  refine ite_eq_right ?_
  intro he
  obtain ⟨v,hv,hev⟩ := mem_image.mp he
  refine hx (mem_image.mpr ⟨v+moveBy z U u,box_mem.mpr ?_,?_⟩)
  · push_cast
    exact (norm_add_le _ _).trans (by linarith only [hs u,box_mem.mp (hP hv)])
  rw [map_add,hev,sub_add_cancel]

omit [NeZero N] in
lemma flag_shift (hN : 6*T < N) (hP : P ⊆ box3 T) (hz : z ≠ 0)
    (hs : ∀ u : U, ‖moveBy z U u‖ ≤ T) (hx : ‖x‖ ≤ 2*T) :
    ‖shifted (reduce N) (moveBy z U) (flag N P) (reduce N x)‖ =
       𝔼 y ∈ shape z U, mask P (x-y) := by
  have he : shifted (reduce N) (moveBy z U) (flag N P) (reduce N x) =
      ((𝔼 y ∈ shape z U, mask P (x-y) : ℝ) : ℂ) := by
    rw [shifted,← shape_avg hz U (fun y => mask P (x-y)),Complex.ofReal_expect]
    refine expect_congr rfl fun u _ => ?_
    rw [← map_sub,flag_reduce hN hP ((norm_sub_le _ _).trans (by linarith only [hx,hs u]))]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  refine expect_nonneg fun y _ => ?_
  unfold mask
  split <;> norm_num

lemma shifted_restrict (hP : P ⊆ box3 T) (hs : ∀ u : U, ‖moveBy z U u‖ ≤ T)
    {k : ℕ} (hk : k ≠ 0) :
    (∑ x, ‖shifted (reduce N) (moveBy z U) (flag N P) x‖^k) =
      ∑ x ∈ centers N (2*T), ‖shifted (reduce N) (moveBy z U) (flag N P) x‖^k := by
  symm
  refine sum_subset (subset_univ _) fun x _ hx => ?_
  rw [flag_shift_zero hP hs x hx,norm_zero,zero_pow hk]

lemma fourth_eq (hN : 6*T < N) (hP : P ⊆ box3 T) (hz : z ≠ 0)
    (hs : ∀ u : U, ‖moveBy z U u‖ ≤ T) :
    (∑ x, ‖shifted (reduce N) (moveBy z U) (flag N P) x‖^4) =
      ∑ x ∈ box3 ((2*T:ℕ):ℝ), (𝔼 y ∈ shape z U, mask P (x-y))^4 := by
  rw [shifted_restrict hP hs (by decide),centers,sum_image (grid_inj (by omega : 2*(2*T)<N))]
  refine sum_congr rfl fun x hx => ?_
  rw [flag_shift hN hP hz hs (by simpa only [box_mem,Nat.cast_mul,Nat.cast_ofNat] using hx)]

lemma second_of_fourth (f : Grid N → ℂ) {M p : ℝ} (hM : 0 ≤ M) (hp : 0 < p)
    (hh : ((centers N (2*T)).card:ℝ) ≤ M/p^2)
    (hs : ∀ x ∉ centers N (2*T), f x = 0)
    (hf : (∑ x, ‖f x‖^4) ≤ M * p^2) :
    ∑ x, ‖f x‖^2 ≤ M := by
  have he : (∑ x, ‖f x‖^2) = ∑ x ∈ centers N (2*T), ‖f x‖^2 := by
    symm
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    rw [hs x hx,norm_zero,zero_pow (by decide)]
  rw [he]
  apply le_of_sq_le_sq _ hM
  have h₁ := sum_mul_sq_le_sq_mul_sq (centers N (2*T)) (fun _ => (1:ℝ)) (fun x => ‖f x‖^2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,
    show ∀ x : ℝ, (x^2)^2=x^4 by intro x;ring] at h₁
  have h₂ := (sum_le_sum_of_subset_of_nonneg (subset_univ (centers N (2*T)))
    (f:=fun x => ‖f x‖^4) (fun _ _ _ => by positivity)).trans hf
  refine h₁.trans ((mul_le_mul hh h₂ (by positivity) (by positivity)).trans_eq ?_)
  field_simp

lemma prime_avoid (hn : T.factorial ∣ N) {P : Label} (hp : Prime P)
    (ht : P.absNorm ≤ T) (x : Grid N) (hx : flag N (pruned Ω T) x ≠ 0) :
    gridMap N P x ≠ 0 := by
  have hh : x ∈ (pruned Ω T).image (reduce N) := by
    by_contra hc
    exact hx (by rw [flag,ite_eq_right hc])
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
  rw [gridMap_small hn hp ht]
  obtain ⟨_,hg,hh⟩ := pruned_mem hv
  exact localMap_ne hp v hg (ht.trans_lt ((Nat.le_self_pow (by decide : 4 ≠ 0) T).trans_lt hh))

def mass (T : ℕ) : ℝ := (2*(T:ℝ)+1)^6 / log T ^ 2

lemma mass_pos (hL : 1 ≤ log T) : 0 < mass T := by
  have h : 0 < log T := by linarith
  unfold mass
  positivity

omit [NeZero N] in
lemma volume (hN : 6*T < N) (hL : 1 ≤ log T) {D : ℝ} (hD : 729 ≤ D)
    {R : ℕ} (hR : R ≤ 3*T) :
    ((centers N R).card:ℝ) ≤ D * mass T/(1/log T)^2 := by
  have hl : 0 < log T := by linarith
  have h : (R:ℝ) ≤ 3*T := by exact_mod_cast hR
  have he : D * mass T/(1/log T)^2 = D * (2*(T:ℝ)+1)^6 := by
    rw [mass]
    field_simp
  rw [he,centers_card (by omega)]
  calc
    _ ≤ (3*(2*(T:ℝ)+1))^6 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := by rw [mul_pow];exact mul_le_mul_of_nonneg_right (by norm_num;exact hD) (by positivity)

set_option maxHeartbeats 500000 in
theorem inputs (hN : 6*T < N) (hn : T.factorial ∣ N)
    (hT : 1 < T) (hL : 1 ≤ log T)
    (hz : z ≠ 0) {C D : ℝ} (hD : 729 ≤ D) {E : Finset Label}
    (hs : ∀ u : U, ‖moveBy z U u‖ ≤ T / log T)
    (h4 : (∑ x ∈ box3 ((2*T:ℕ):ℝ), (𝔼 y ∈ shape z U, mask (pruned Ω T) (x-y))^4) ≤
      D * mass T * (1/log T)^2)
    (hf : ∀ P ∉ E, Prime P → P.absNorm.Prime → P.absNorm ≤ T →
      ∀ b, Seven.Window.prob (fun i => localMap P (moveBy z U i) = b) ≤
        C*(exp (-sqrt (log (P.absNorm:ℝ))) + 1/log T)) :
    Inputs T N (log T) (T/log T) C (1/log T) (D * mass T) E
      (moveBy z U) (flag N (pruned Ω T)) := by
  have hl : 0 < log T := by linarith
  have hm := mass_pos hL
  have hD' : 0 < D := by linarith
  have hs' (u : U) := (hs u).trans (div_le_self (by positivity) hL)
  rw [← fourth_eq hN (prime_sub Ω T) hz hs'] at h4
  refine ⟨by exact_mod_cast (show 0 < T by omega),hN,hn,rfl,hL,by positivity,hs,
    by rw [mul_div_cancel₀ _ hl.ne'],by positivity,by positivity,
    volume hN hL hD le_rfl,?_,h4,flag_support (prime_sub Ω T),?_,hf⟩
  · exact second_of_fourth _ (by positivity) (by positivity)
      (volume hN hL hD (by omega)) (flag_shift_zero (prime_sub Ω T) hs') h4
  exact fun _ _ hp _ ht => prime_avoid Ω hn hp ht

def region (P : Finset Triple) (F : Freq N → Prop) :=
  𝔼 ξ : Freq N, if F ξ then ‖wave P ξ‖^2 else 0

def tail (N : ℕ) [NeZero N] (P U : Finset Triple) (z : Triple) (a : ℝ) :=
  region P (fun ξ : Freq N => a ≤ |symbol z U ξ|)

def WaveWide (N : ℕ) [NeZero N] (P U : Finset Triple) (z : Triple) (a H Y : ℝ) : Prop :=
  ∀ W : Finset (Freq N), (W.card:ℝ) ≤ exp H →
    region P (fun ξ => ∃ χ ∈ W, a/2 ≤ |symbol z U (ξ-χ)|) ≤ Y

lemma threshold_eq (hN : 6*T < N) (hP : P ⊆ box3 T) (hs : Symmetric U)
    (z : Triple) (a : ℝ) :
    threshold N (moveBy z U) (flag N P) a = tail N P U z a := by
  simp only [threshold,tail,region,symbol_size hs,flag_fourier hN hP]

lemma WaveWide.wide (hN : 6*T < N) (hP : P ⊆ box3 T) (hs : Symmetric U)
    {a H Y : ℝ} (h : WaveWide N P U z a H Y) :
    Wide (reduce N) (moveBy z U) (flag N P) a H Y := by
  intro W hw
  simp only [Seven.fiberWeight,mem_filter,mem_univ,true_and,symbol_size hs,flag_fourier hN hP]
  refine (le_of_eq ?_).trans (h W hw)
  refine expect_congr rfl fun ξ _ => ?_
  split_ifs <;> rfl

open Seven.Aux (fourthRoot)

theorem threshold_wave_late (B C : ℝ) {D Z : ℝ} (hD : 729 ≤ D) (hZ : 0 < Z) :
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (E : Finset Label), stepMass E ≤ B →
      ∀ {N : ℕ} [NeZero N], 6*T < N → T.factorial ∣ N →
      ∀ (U : Finset Triple), U.Nonempty → Symmetric U →
      ∀ z : Triple, z ≠ 0 →
      (∀ u : U, ‖moveBy z U u‖ ≤ T / log T) →
      (∑ x ∈ box3 ((2*T:ℕ):ℝ), (𝔼 y ∈ shape z U, mask (pruned Ω T) (x-y))^4) ≤
        D * mass T * (1/log T)^2 →
      (∀ P ∉ E, Prime P → P.absNorm.Prime → P.absNorm ≤ T →
        ∀ b, Seven.Window.prob (fun i => localMap P (moveBy z U i) = b) ≤
          C*(exp (-sqrt (log (P.absNorm:ℝ))) + 1/log T)) →
      ∀ a : ℝ, 1/(log (log T))^400/10 ≤ a → a ≤ 1 →
        WaveWide N (pruned Ω T) U z a ((log (log T))^2)
          (Z*(log (log T))^2/sqrt a*mass T) →
        a * tail N (pruned Ω T) U z a ≤ X * mass T * fourthRoot a := by
  have hD' : 0 < D := by linarith
  obtain ⟨X,hX,h⟩ := threshold_late B C (show 0 < Z/D by positivity)
  have htop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨X*D,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,htop.eventually (eventually_ge_atTop 1),
    htop.eventually h] with T ht hL hl E hE N inst hN hn U hU hs z hz hr h4 hf a ha hu hw
  have : Nonempty U := hU.to_subtype
  have hi := inputs Ω hN hn ht hL hz hD hr h4 hf
  have he : Z/D * (log (log T))^2 / sqrt a * (D*mass T) =
      Z*(log (log T))^2/sqrt a*mass T := by
    field_simp
  have hh := hw.wide hN (prime_sub Ω T) hs
  rw [← he] at hh
  have hr' := hl E hE a ha hu hi hh
  rw [threshold_eq hN (prime_sub Ω T) hs,← mul_assoc X D] at hr'
  exact hr'

end NineCM.Mid

end
end

section

/-!
A common local congruence bound supplies both the fourth moment and the
pre-sieve restriction on individual sampling fibres.
-/

open Finset Real Filter
open Seven (oneDegreePrimes mem_oneDegreePrimes prime_of_prime_norm)
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Mid
open NineCM.Field Supply Edge

variable {T : ℕ} {B C D : ℝ} {E : Finset Label} {z : Triple} {U : Finset Triple}

def Dispersion (T : ℕ) (D : ℝ) (E : Finset Label) (J : Finset Triple) : Prop :=
  ∀ P ∉ E, P.absNorm.Prime → P.absNorm ≤ T → ∀ r : O ⧸ P,
    ((J.filter fun x => Ideal.Quotient.mk P (ofTriple x) = r).card:ℝ) ≤
      D * ((P.absNorm:ℝ)^(-(1/4:ℝ)) + 1/log T) * J.card

lemma shape_card (hz : z ≠ 0) (U : Finset Triple) : (shape z U).card = U.card :=
  card_image_of_injective _ (prod_injective hz)

lemma shape_bound {R : ℝ} (h : ∀ u : U, ‖moveBy z U u‖ ≤ R) (x : Triple)
    (hx : x ∈ shape z U) : ‖x‖ ≤ R := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact h ⟨u,hu⟩

lemma Dispersion.spread (h : Dispersion T D E (shape z U)) (hz : z ≠ 0)
    (hu : U.Nonempty) (hD : 0 ≤ D) (hL : 1 ≤ log T) (P : Label) (he : P ∉ E)
    (hp : Prime P) (hn : P.absNorm.Prime) (ht : P.absNorm ≤ T) (b : LocalField P) :
    Seven.Window.prob (fun i => localMap P (moveBy z U i) = b) ≤
      (D*exp 1)*(exp (-sqrt (log (P.absNorm:ℝ))) + 1/log T) := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  have heq : Seven.Window.prob (fun i =>
      localMap P (moveBy z U i) = Ideal.Quotient.mk (checked P) y) =
      𝔼 x ∈ shape z U, if Ideal.Quotient.mk P (ofTriple x) = Ideal.Quotient.mk P y
        then (1:ℝ) else 0 := by
    rw [← shape_avg hz U (fun x => if Ideal.Quotient.mk P (ofTriple x) =
      Ideal.Quotient.mk P y then (1:ℝ) else 0)]
    refine expect_congr rfl fun i _ => ?_
    simp only [localMap_eq hp]
  rw [heq,expect_eq_sum_div_card,sum_boole,div_le_iff₀
    (show 0 < ((shape z U).card:ℝ) by rw [shape_card hz];exact_mod_cast hu.card_pos)]
  refine (h P he hn ht _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ hD
  rw [mul_add]
  apply add_le_add
  · have hpos := Sieve.norm_pos hp
    have hl := log_nonneg (Sieve.norm_one hp).le
    rw [rpow_def_of_pos hpos,← exp_add,exp_le_exp]
    nlinarith only [sq_nonneg (sqrt (log (P.absNorm:ℝ))-2),sq_sqrt hl]
  exact le_mul_of_one_le_left (by positivity) (one_le_exp (by norm_num))

lemma Dispersion.fibre (h : Dispersion T D E U) (hT : 0 < (T:ℝ)) :
    Sieve.FibreBound U (oneDegreePrimes K (log T) \ E) D (1/4) (D/log T) T := by
  intro P hP _ _ v
  obtain ⟨hp,he⟩ := mem_sdiff.mp hP
  obtain ⟨hn,ht⟩ := (mem_oneDegreePrimes K).mp hp
  rw [exp_log hT] at ht
  exact (h P he hn (Nat.cast_le.mp ht) v).trans_eq (by ring)

private lemma mesh_late (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, D/L * L^((1/4:ℝ)/2) ≤ 1 := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (D^2)] with L hl hd
  have hl' : 0 < L := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ hl',one_mul]
  have h₁ : L^((1/4:ℝ)/2) ≤ sqrt L := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hl (by norm_num)
  have h₂ := (le_abs_self D).trans ((sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt hd))
  exact (mul_le_mul h₂ h₁ (by positivity) (by positivity)).trans_eq (mul_self_sqrt hl'.le)

private lemma fourth_scale {V : ℝ} (hc : 0 < C) (h : V ≤ C*(2*((2*T:ℕ):ℝ)+1)^6 / log T^4)
    (hl : 1 ≤ log T) :
    V ≤ (729+64*C)*mass T*(1/log T)^2 := by
  have hl' : 0 < log T := by linarith
  apply h.trans
  rw [mass,div_pow,one_pow]
  field_simp
  push_cast
  have hv : 2*(2*(T:ℝ))+1 ≤ 2*(2*T+1) := by linarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv 6) hc.le).trans
  rw [mul_pow]
  linarith only [show 0 ≤ (2*(T:ℝ)+1)^6 by positivity]

theorem fourth_late (B : ℝ) (hD : 0 ≤ D) :
    ∃ X : ℝ, 729 ≤ X ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (E : Finset Label), stepMass E ≤ B →
      ∀ (J : Finset Triple), log T ≤ J.card →
        (∀ x ∈ J, ‖x‖ ≤ T) → Dispersion T D E J →
        (∑ x ∈ box3 ((2*T:ℕ):ℝ), (𝔼 y ∈ J, mask (pruned Ω T) (x-y))^4) ≤
          X * mass T * (1/log T)^2 := by
  obtain ⟨C,hC,h⟩ := Sieve.fourth_unrestricted (B:=B) hD (by norm_num : (0:ℝ)<1/4)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨729+64*C,by linarith,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (mesh_late D)] with T hT hp hl hd E he J hj hn hf
  have hp' : 0 < (T:ℝ) := by positivity
  refine fourth_scale hC (hT (2*T) (by omega) (oneDegreePrimes K (log T) \ E) E ?_ ?_
    he J (D/log T) (mask (pruned Ω T)) hj hn (by change 1 ≤ log T at hl; positivity)
    hd (hf.fibre hp') ?_ ?_) hl
  · intro P hP
    exact prime_of_prime_norm K ((mem_oneDegreePrimes K).mp (mem_sdiff.mp hP).1).1
  · intro P hpn hpt
    by_cases hpe : P ∈ E
    · exact Or.inr hpe
    exact Or.inl (mem_sdiff.mpr ⟨(mem_oneDegreePrimes K).mpr
      ⟨hpn,by rw [exp_log hp'];exact_mod_cast hpt⟩,hpe⟩)
  · intro y
    unfold mask
    split <;> norm_num
  · intro y hy
    have hym : y ∈ pruned Ω T := by
      by_contra hc
      exact hy (by rw [mask,ite_eq_right hc])
    obtain ⟨_,hg,hv⟩ := pruned_mem hym
    exact ⟨hg,(Nat.le_self_pow (by decide : 4 ≠ 0) T).trans_lt hv⟩


open Seven.Aux (fourthRoot)

theorem pre_wave_late (B : ℝ) {Z : ℝ} (hD : 0 < D) (hZ : 0 < Z) :
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (E : Finset Label), stepMass E ≤ B →
      ∀ {N : ℕ} [NeZero N], 6*T < N → T.factorial ∣ N →
      ∀ (U : Finset Triple), log T ≤ U.card → Symmetric U →
      ∀ z : Triple, z ≠ 0 →
      (∀ u : U, ‖moveBy z U u‖ ≤ T / log T) → Dispersion T D E (shape z U) →
      ∀ a : ℝ, 1/(log (log T))^400/10 ≤ a → a ≤ 1 →
        WaveWide N (pruned Ω T) U z a ((log (log T))^2)
          (Z*(log (log T))^2/sqrt a*mass T) →
        a * tail N (pruned Ω T) U z a ≤ X * mass T * fourthRoot a := by
  obtain ⟨C,hC,h⟩ := fourth_late Ω B hD.le
  obtain ⟨X,hX,ht⟩ := threshold_wave_late Ω B (D*exp 1) hC hZ
  have htop := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨X,hX,?_⟩
  filter_upwards [h,ht,htop.eventually (eventually_ge_atTop 1)] with T h4 hT hl E he N
    inst hN hn U hu hs z hz hr hd
  change 1 ≤ log T at hl
  have hU : U.Nonempty := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (by linarith))
  have hv : ∀ x ∈ shape z U, ‖x‖ ≤ (T:ℝ) :=
    shape_bound fun u => (hr u).trans (div_le_self (by positivity) hl)
  exact hT E he hN hn U hU hs z hz hr
    (h4 E he _ (by rw [shape_card hz];exact hu) hv hd)
    (hd.spread hz hU hD.le hl)

end NineCM.Mid

end
end
