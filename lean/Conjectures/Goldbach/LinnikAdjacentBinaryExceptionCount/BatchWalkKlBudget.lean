import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkKlStage
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitExponents
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkAxis

section FileWalkKlBudget

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section


def Aggregate (X : ℕ) (η : ℝ) :=
  ∀ (F : Finset ℕ) (ω : ℕ → ℂ), F ⊆ Icc 1 X → (∑ f ∈ F, ‖ω f‖) ≤ 1 →
    (∑ d ∈ Icc 1 X, ∑ e ∈ Icc 1 X, ∑ _ ∈ e.divisors, ∑ _ ∈ e.divisors,
      (1/(e:ℝ)) * (Stage.sliceMass F ω d + Real.sqrt (Stage.sliceMass F ω d / d))) ≤ (X:ℝ)^η

structure Ticket (X : ℕ) (u v δ κ₀ κ A ρ Z η : ℝ) (k : ℕ) : Prop where
  large : 1000 ≤ (X:ℝ)
  factor : 1 ≤ A
  cost : 1 ≤ Z
  dpos : 0 < δ
  dsmall : δ ≤ 1/9
  area : domain δ u v
  init : κ₀ = 1/9-δ/10
  rank : κ₀ ≤ κ
  rough : ρ = (X:ℝ)^κ₀
  estimate : Stage.Estimate X A ρ Z k
  aggregate : Aggregate X η

def pay (X : ℕ) (u v δ A Z η : ℝ) :=
  Z * (100*A^4 * ((X:ℝ)^u * ((X:ℝ)^v)^2) * (X:ℝ)^(-δ/10)) * (X:ℝ)^η

lemma pay_nn (X : ℕ) (u v δ A Z η : ℝ) (hZ : 1 ≤ Z) : 0 ≤ pay X u v δ A Z η := by
  unfold pay
  positivity

namespace Packet

variable {p : Packet} {u v δ κ₀ κ A ρ Z η : ℝ} {k : ℕ}

lemma Data.claim (h : p.Data A ρ Z k) (t : Ticket p.X u v δ κ₀ κ A ρ Z η k)
    (hp : p.P = (p.X:ℝ)^u) (hv : p.V = (p.X:ℝ)^v)
    (hj : p.J ≤ A*(p.X:ℝ)^(2*(u+v)-1))
    (hw : ∀ f ∈ p.F, ‖p.ω f‖ ≤ (p.X:ℝ)^(-κ))
    (hm : (∑ f ∈ p.F, ‖p.ω f‖) ≤ 1) :
    ‖p.original‖ ≤ pay p.X u v δ A Z η := by
  have hZ := t.cost
  have hP := h.P.1
  have hV := h.V.1
  rw [pay,← hp,← hv]
  apply le_trans _ (mul_le_mul_of_nonneg_left (t.aggregate p.F p.ω h.F hm) (by positivity))
  apply h.pack_le (by positivity)
  intro g a
  have ht := h.valid a
  have hb := Stage.budget_le ht t.large t.factor t.dpos t.dsmall t.area t.init t.rank
    t.rough hp hv hj (lower_energy a (by positivity) hw) (lower_energy_sq a) (lower_mass a)
  apply (t.estimate _ ht).trans
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ Z)).trans_eq
  simp only [stage,cost]
  ring

end Packet

end
end AdjacentPair.Projective.Switch

end FileWalkKlBudget

section FileWalkKlBins

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section


abbrev Bin := Bool × ℕ

def dyad (m : ℕ) := 2 ^ Nat.log 2 m
def bins (X : ℕ) : Finset Bin := univ ×ˢ (dyad X).divisors

def signed (s : Bool) (m : ℕ) : ℤ := if s then -(m:ℤ) else m
def code (m : ℤ) : Bin := (decide (m < 0),dyad m.natAbs)
def contents (M : Finset ℤ) (X : ℕ) (t : Bin) :=
  (Icc 1 X).filter fun m => signed t.1 m ∈ M ∧ dyad m = t.2

lemma dyad_pos (m : ℕ) : 0 < dyad m := by unfold dyad;positivity
lemma dyad_le {m : ℕ} (hm : 0 < m) : dyad m ≤ m := Nat.pow_log_le_self 2 hm.ne'
lemma below_dyad (m : ℕ) : m < 2 * dyad m := by
  simpa only [dyad,pow_succ',Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) m

lemma bin_mem {X : ℕ} {m : ℤ} (hm : m.natAbs ≤ X) : code m ∈ bins X := by
  refine mem_product.mpr ⟨mem_univ _,Nat.mem_divisors.mpr ⟨?_,(dyad_pos X).ne'⟩⟩
  exact pow_dvd_pow _ (Nat.log_mono_right hm)

lemma bin_size {X : ℕ} {T : ℝ} (hx : 0 < X)
    (ht : ∀ n : ℕ, 0 < n → n ≤ X → (n.divisors.card:ℝ) ≤ T) :
    ((bins X).card:ℝ) ≤ 2*T := by
  simp only [bins,card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (ht _ (dyad_pos X) (dyad_le hx)) (by norm_num)

lemma signed_abs (s : Bool) (m : ℕ) : (signed s m).natAbs = m := by
  cases s <;> simp [signed]

lemma signed_code (m : ℤ) : signed (code m).1 m.natAbs = m := by
  simp only [signed,code,decide_eq_true_eq]
  split <;> omega

lemma code_signed {m : ℕ} (hm : 0 < m) (s : Bool) : code (signed s m) = (s,dyad m) := by
  apply Prod.ext
  · cases s <;> simp [code,signed,hm]
  exact congrArg dyad (signed_abs _ _)

lemma collect {X : ℕ} {M : Finset ℤ} (h : ∀ m ∈ M, m.natAbs ∈ Icc 1 X) (F : ℤ → ℂ) :
    (∑ m ∈ M, F m) = ∑ t ∈ bins X, ∑ m ∈ contents M X t, F (signed t.1 m) := by
  rw [← sum_fiberwise_of_maps_to (s := M) (t := bins X) (g := code)
    (fun m hm => bin_mem (mem_Icc.mp (h m hm)).2)]
  apply sum_congr rfl
  intro t _
  symm
  apply sum_bij (fun m _ => signed t.1 m)
  · intro m hm
    obtain ⟨hm,hm',hd⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hm',by rw [code_signed (mem_Icc.mp hm).1,hd]⟩
  · intro i _ j _ he
    simpa only [signed_abs] using congrArg Int.natAbs he
  · intro m hm
    obtain ⟨hin,rfl⟩ := mem_filter.mp hm
    exact ⟨m.natAbs,mem_filter.mpr ⟨h m hin,by rw [signed_code];exact hin,rfl⟩,signed_code m⟩
  exact fun _ _ => rfl

lemma batch {T ι : Type*} {S : Finset T} {R : Finset ι} {c f : ι → ℂ} {g : T → ι → ℂ}
    (h : ∀ x ∈ R, f x = ∑ t ∈ S, g t x) :
    (∑ x ∈ R, c x * f x) = ∑ t ∈ S, ∑ x ∈ R, c x * g t x := by
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun x hx => by rw [h _ hx,mul_sum]

lemma neg_kl (q : ℕ) (m n : ℤ) : kl q (-m) (-n) = kl q m n := by
  by_cases hq : q = 0
  · simp [hq,kl]
  have : NeZero q := ⟨hq⟩
  rw [kl_units,kl_units]
  apply sum_bij (fun u _ => -u)
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ h => neg_injective h
  · exact fun u _ => ⟨-u,mem_univ _,neg_neg _⟩
  intro u _
  simp

lemma turn_band {J : ℝ} (hJ : 0 < J) (f : ℤ → ℂ) :
    ∑ i ∈ band (2*J), f i = ∑ i ∈ band (2*J), f (-i) := by
  have ht (i : ℤ) (hi : i ∈ band (2*J)) : -i ∈ band (2*J) := by
    simpa only [mem_band (by positivity : 0 ≤ 2*J),Int.cast_neg,abs_neg] using hi
  symm
  apply sum_bij (fun i _ => -i)
  · exact ht
  · exact fun _ _ _ _ h => neg_injective h
  · exact fun i hi => ⟨-i,ht i hi,neg_neg _⟩
  exact fun _ _ => rfl

def reflect (s : Bool) (f : ℝ → ℂ) := if s then fun x => f (-x) else f

lemma reflect_cut {A : ℝ} {k : ℕ} {w : ℝ → ℂ} (h : Cut k A w) (s : Bool) :
    Cut k A (reflect s w) := by
  cases s
  · exact h
  constructor
  · intro y
    have hh := h.jet (-y)
    change Jet k (fun z => w (-z)) y A
    refine ⟨hh.1.comp contDiff_id.neg,?_⟩
    intro j hj
    simpa [iteratedDeriv_comp_neg,norm_smul] using hh.2 j hj
  intro y hy
  exact h.off (-y) (by rwa [abs_neg])

end
end AdjacentPair.Projective.Switch

end FileWalkKlBins

section FileWalkKlSource

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section


structure Source where
  X : ℕ
  P : ℝ
  V : ℝ
  J : ℝ
  L : Finset ℕ
  F : Finset ℕ
  M : Finset ℤ
  c : ℕ → ℕ → ℂ
  ω : ℕ → ℂ
  a : ℤ → ℂ
  w₁ : ℕ → ℕ → ℝ → ℂ
  w₂ : ℕ → ℕ → ℝ → ℂ
  ψ : ℕ → ℕ → ℝ → ℂ

namespace Source
variable (p : Source)

def packet (t : Bin) : Packet where
  X := p.X
  P := p.P
  V := p.V
  J := p.J
  M := t.2
  L := p.L
  F := p.F
  I := contents p.M p.X t
  c := fun z => p.c z.1 z.2
  ω := p.ω
  a := fun m => p.a (signed t.1 m)
  w₁ := fun z => reflect t.1 (p.w₁ z.1 z.2)
  w₂ := fun z => reflect t.1 (p.w₂ z.1 z.2)
  ψ := fun z => p.ψ z.1 z.2

def input := geometric p.P p.V p.J p.L p.F p.M p.c p.ω p.a p.w₁ p.w₂ p.ψ

def levels := (p.L ×ˢ p.L).filter fun z => z.1.Coprime z.2
def freq (z : Duo) := p.F.filter fun f => f.Coprime (z.1*z.2)

def tone (z : Duo) (f : ℕ) (m : ℤ) :=
  ∑ i ∈ band (2*p.J), p.w₁ z.1 z.2 (i/p.J) *
    ∑ j ∈ band (2*p.J) with det z.1 z.2 i j ≠ 0, p.w₂ z.1 z.2 (j/p.J) *
      ∑ r ∈ Icc 1 ⌊64*p.P⌋₊,
        kl (r*(z.1*z.2)) m (f * det z.1 z.2 i j) / ((r*(z.1*z.2):ℕ):ℂ) *
          p.ψ z.1 z.2 ((r:ℝ)*(z.1*z.2)/(p.P*p.V^2))

def echo (t : Bin) (z : Duo) (f m : ℕ) :=
  ∑ i ∈ band (2*p.J), (p.packet t).w₁ z (i/p.J) *
    ∑ j ∈ (p.packet t).jband z i, (p.packet t).w₂ z (j/p.J) *
      (p.packet t).base z f m (det z.1 z.2 i j)

lemma tone_eq (hJ : 0 < p.J) (t : Bin) (z : Duo) (f m : ℕ) :
    p.tone z f (signed t.1 m) = p.echo t z f m := by
  rcases t with ⟨s,R⟩
  cases s
  · simp only [signed,Bool.false_eq_true,↓reduceIte,tone,echo,packet,Packet.jband,
      Packet.base,Packet.moduli,Packet.vary,reflect]
  have hd (i j : ℤ) : det z.1 z.2 (-i) (-j) = -det z.1 z.2 i j := by unfold det;ring
  rw [tone,echo,turn_band hJ]
  apply sum_congr rfl
  intro i _
  simp only [packet,Packet.jband,reflect,↓reduceIte,signed,Int.cast_neg,neg_div,sum_filter]
  rw [turn_band hJ]
  simp only [hd,neg_ne_zero,Int.cast_neg,neg_div,mul_neg,neg_kl,Packet.base,Packet.moduli,
    Packet.vary]

lemma input_eq :
    p.input = ∑ z ∈ p.levels, p.c z.1 z.2 *
      ∑ f ∈ p.freq z, p.ω f * ∑ m ∈ p.M, p.a m * p.tone z f m := by
  rw [input,geometric,levels,sum_filter,sum_product]
  apply sum_congr rfl
  intro l _
  rw [sum_filter]
  rfl

lemma gather (hJ : 0 < p.J) (hm : ∀ m ∈ p.M, m.natAbs ∈ Icc 1 p.X) :
    p.input = ∑ t ∈ bins p.X, (p.packet t).original := by
  rw [input_eq]
  change _ = ∑ t ∈ bins p.X, ∑ z ∈ p.levels, p.c z.1 z.2 *
    ∑ f ∈ p.freq z, p.ω f * ∑ m ∈ contents p.M p.X t,
      p.a (signed t.1 m) * p.echo t z f m
  apply batch
  intro z _
  apply batch
  intro f _
  rw [collect hm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun m _ => by rw [p.tone_eq hJ]

lemma quiet {t : Bin} (h : ¬ (contents p.M p.X t).Nonempty) :
    (p.packet t).original = 0 := by
  have hi : (p.packet t).I = ∅ := not_nonempty_iff_eq_empty.mp h
  simp [Packet.original,Packet.raw,hi]

end Source

end
end AdjacentPair.Projective.Switch

end FileWalkKlSource

section FileWalkKlResolve

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section


namespace Source

variable (p : Source)
structure Ready (A ρ Z : ℝ) (k : ℕ) : Prop where
  P : 1 ≤ p.P ∧ p.P ≤ p.X
  V : 1 ≤ p.V ∧ p.V ≤ p.X
  J : 1 ≤ p.J ∧ 8*p.J ≤ p.V
  level : ∀ l ∈ p.L, p.V ≤ l ∧ (l:ℝ) ≤ 2*p.V ∧ Squarefree l
  rough : ∀ l ∈ p.L, ∀ r : ℕ, r.Prime → r ∣ l → ρ ≤ r ∧ Z*(p.V/p.J) < r
  F : p.F ⊆ Icc 1 p.X
  small : ∀ f ∈ p.F, (f:ℝ)*(A*p.V)*p.J ≤ p.P^2*p.V^3
  M : ∀ m ∈ p.M, m.natAbs ∈ Icc 1 p.X
  row : ∀ m ∈ p.M, (m.natAbs:ℝ) ≤ A*p.V ∧ ‖p.a m‖ ≤ 1
  coeff : ∀ z ∈ p.levels, ‖p.c z.1 z.2‖ ≤ 1
  smooth : ∀ z ∈ p.levels, Cut k A (p.w₁ z.1 z.2) ∧ Cut k A (p.w₂ z.1 z.2) ∧
    (∀ x, Jet k (p.ψ z.1 z.2) x A) ∧ Restricted (p.ψ z.1 z.2)

variable {p} {A ρ Z u v δ κ₀ κ η : ℝ} {k : ℕ}

lemma Ready.packet_data (h : p.Ready A ρ Z k) {t : Bin} (ht : (contents p.M p.X t).Nonempty) :
    (p.packet t).Data A ρ Z k := by
  obtain ⟨r,hr⟩ := ht
  obtain ⟨hr,hs,hd⟩ := mem_filter.mp hr
  have ht₁ : 0 < t.2 := hd ▸ dyad_pos r
  have ht₂ : t.2 ≤ p.X := hd ▸ (dyad_le (mem_Icc.mp hr).1).trans (mem_Icc.mp hr).2
  have ht₃ : (t.2:ℝ) ≤ A*p.V := by
    have h' := (h.row _ hs).1
    rw [signed_abs] at h'
    exact (Nat.cast_le.mpr (hd ▸ dyad_le (mem_Icc.mp hr).1)).trans h'
  refine ⟨h.P,h.V,h.J,⟨?_,?_,ht₃⟩,h.level,h.rough,h.F,?_,?_,?_,h.coeff,?_⟩
  · change 1 ≤ (t.2:ℝ)
    exact_mod_cast ht₁
  · change (t.2:ℝ) ≤ p.X
    exact_mod_cast ht₂
  · intro f hf
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht₃ (by positivity : (0:ℝ) ≤ f))
      (zero_le_one.trans h.J.1)).trans (h.small _ hf)
  · exact fun _ hm => (mem_filter.mp hm).1
  · intro m hm
    obtain ⟨hm,hs,hd⟩ := mem_filter.mp (show m ∈ contents p.M p.X t from hm)
    change (t.2:ℝ) ≤ m ∧ (m:ℝ) ≤ 2*t.2 ∧ _
    rw [← hd]
    exact ⟨by exact_mod_cast dyad_le (mem_Icc.mp hm).1,by exact_mod_cast (below_dyad m).le,
      (h.row _ hs).2⟩
  intro z hz
  obtain ⟨h₁,h₂,hψ⟩ := h.smooth z hz
  exact ⟨reflect_cut h₁ t.1,reflect_cut h₂ t.1,hψ⟩

lemma Ready.estimate (h : p.Ready A ρ Z k) (b : Ticket p.X u v δ κ₀ κ A ρ Z η k)
    (hp : p.P = (p.X:ℝ)^u) (hv : p.V = (p.X:ℝ)^v)
    (hj : p.J ≤ A*(p.X:ℝ)^(2*(u+v)-1))
    (ht : ∀ n : ℕ, 0 < n → n ≤ p.X → (n.divisors.card:ℝ) ≤ (p.X:ℝ)^η)
    (hw : ∀ f ∈ p.F, ‖p.ω f‖ ≤ (p.X:ℝ)^(-κ))
    (hm : (∑ f ∈ p.F, ‖p.ω f‖) ≤ 1) :
    ‖p.input‖ ≤ 2*(p.X:ℝ)^η * pay p.X u v δ A Z η := by
  have hx : 0 < p.X := by exact_mod_cast (show (0:ℝ) < p.X by linarith [b.large])
  have hc := bin_size hx ht
  have hnn := pay_nn p.X u v δ A Z η b.cost
  rw [p.gather (zero_lt_one.trans_le h.J.1) h.M]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hnn)
  rw [← nsmul_eq_mul,← sum_const]
  apply norm_sum_le_of_le
  intro t _
  by_cases h' : (contents p.M p.X t).Nonempty
  · exact (h.packet_data h').claim b hp hv hj hw hm
  rw [p.quiet h',norm_zero]
  exact hnn

end Source

lemma pay_bound {X u v δ A Z η : ℝ} {n : ℕ}
    (hx : 1 ≤ X) (hn : (n:ℝ) = X) (hη : η = δ/100)
    (hδ : 0 < δ) (hZ : 200*Z*A^4 ≤ X^η) :
    2*X^η * pay n u v δ A Z η ≤ X^(u+2*v-δ/20) := by
  have hxp := zero_lt_one.trans_le hx
  rw [pay,hn]
  calc
    _ = 200*Z*A^4 * (X^η * (X^u*(X^v)^2) * X^(-δ/10) * X^η) := by ring
    _ ≤ X^η * (X^η * (X^u*(X^v)^2) * X^(-δ/10) * X^η) :=
      mul_le_mul_of_nonneg_right hZ (by positivity)
    _ = X^(η+(η+(u+v*2)+(-δ/10)+η)) := by
      rw [← Real.rpow_mul_natCast hxp.le]
      push_cast
      simp only [Real.rpow_add hxp]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)

end
end AdjacentPair.Projective.Switch

end FileWalkKlResolve

section FileWalkKlScale

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section


def Verdict (X : ℕ) (δ κ₀ κ ξ ε σ : ℝ) (K : ℕ) : Prop :=
  ∀ (u v J : ℝ) (L F : Finset ℕ) (M : Finset ℤ)
    (c : ℕ → ℕ → ℂ) (ω : ℕ → ℂ) (a : ℤ → ℂ)
    (w₁ w₂ ψ : ℕ → ℕ → ℝ → ℂ),
  domain δ u v →
  (X:ℝ)^(2*(u+v)-1) ≤ J → J ≤ (X:ℝ)^(2*(u+v)-1+ε) →
  box X v L → coarse X κ₀ L → coarse X (v - (2*(u+v)-1) + δ) L →
  (∀ l ∈ L, Squarefree l) →
  (∀ f ∈ F, 0 < f ∧ (f:ℝ) ≤ (X:ℝ)^(1-ξ/2)) →
  (∀ m ∈ M, m ≠ 0 ∧ (|m|:ℝ) ≤ (X:ℝ)^(v+ε)) →
  (∀ f ∈ F, ‖ω f‖ ≤ (X:ℝ)^(-κ)) → (∑ f ∈ F, ‖ω f‖) ≤ 1 →
  (∀ m ∈ M, ‖a m‖ ≤ 1) →
  (∀ l ∈ L, ∀ l' ∈ L, l.Coprime l' →
    ‖c l l'‖ ≤ 1 ∧
    Smooth X K ε (-2) 2 (w₁ l l') ∧ Smooth X K ε (-2) 2 (w₂ l l') ∧
    Smooth X K ε (1/4) 64 (ψ l l')) →
  ‖geometric ((X:ℝ)^u) ((X:ℝ)^v) J L F M c ω a w₁ w₂ ψ‖ ≤
    (X:ℝ)^(u+2*v-σ)

structure Scale (X : ℕ) (δ κ₀ ξ ε A Z : ℝ) (k : ℕ) : Prop where
  large : 1000 ≤ (X:ℝ)
  dpos : 0 < δ
  init : δ ≤ 1/9 → κ₀ = 1/9 - δ/10
  xpos : 0 < ξ
  epos : 0 < ε
  factor : 1 ≤ A
  cost : 1 ≤ Z
  width : (X:ℝ)^(ε*(k+1:ℝ)) ≤ A
  small : 8*A ≤ (X:ℝ)^δ
  budget : A^2 ≤ (X:ℝ)^(ξ/2)
  shift : Z ≤ (X:ℝ)^δ
  final : 200*Z*A^4 ≤ (X:ℝ)^(δ/100)
  estimate : Stage.Estimate X A ((X:ℝ)^κ₀) Z k
  aggregate : Aggregate X (δ/100)
  tau : ∀ n : ℕ, 0 < n → n ≤ X → (n.divisors.card:ℝ) ≤ (X:ℝ)^(δ/100)

namespace Scale

variable {X k : ℕ} {δ κ₀ κ ξ ε A Z u v J : ℝ} (s : Scale X δ κ₀ ξ ε A Z k)
include s

lemma hx : 1 ≤ (X:ℝ) := by linarith [s.large]
lemma pos : 0 < (X:ℝ) := zero_lt_one.trans_le s.hx

lemma inflate (e : ℝ) : (X:ℝ)^(e+ε) ≤ A*(X:ℝ)^e := by
  rw [Real.rpow_add s.pos,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ s.width
  exact Real.rpow_le_rpow_of_exponent_le s.hx
    (le_mul_of_one_le_right s.epos.le (by simp))

lemma jet {a b : ℝ} {f : ℝ → ℂ} (h : Smooth X k ε a b f) (y : ℝ) : Jet k f y A := by
  refine ⟨h.diff,fun j hj => (h.bound j hj y).trans ?_⟩
  apply le_trans _ s.width
  exact Real.rpow_le_rpow_of_exponent_le s.hx
    (mul_le_mul_of_nonneg_left (add_le_add (by exact_mod_cast hj) le_rfl) s.epos.le)

lemma cut {f : ℝ → ℂ} (h : Smooth X k ε (-2) 2 f) : Cut k A f :=
  ⟨s.jet h,fun y hy => h.off _ (fun hm => (not_le.mpr hy) (abs_le.mpr hm))⟩

lemma rough {r : ℕ} (hj : (X:ℝ)^(2*(u+v)-1) ≤ J)
    (hr : (X:ℝ)^(v-(2*(u+v)-1)+δ) < r) :
    Z*((X:ℝ)^v/J) < r := by
  have hx := s.pos
  have hj' : 0 < J := lt_of_lt_of_le (by positivity) hj
  apply lt_of_le_of_lt _ hr
  rw [Real.rpow_add hx,Real.rpow_sub hx,mul_comm _ ((X:ℝ)^δ)]
  exact mul_le_mul s.shift (div_le_div_of_nonneg_left (by positivity) (by positivity) hj)
    (by positivity) (by positivity)

lemma smallF (hj : J ≤ A*(X:ℝ)^(2*(u+v)-1)) {f : ℕ}
    (hf : (f:ℝ) ≤ (X:ℝ)^(1-ξ/2)) :
    (f:ℝ)*(A*(X:ℝ)^v)*J ≤ ((X:ℝ)^u)^2*((X:ℝ)^v)^3 := by
  have hx := s.pos
  have ha := s.factor
  calc
    _ ≤ (f:ℝ)*(A*(X:ℝ)^v)*(A*(X:ℝ)^(2*(u+v)-1)) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
    _ = (f:ℝ)*A^2*((X:ℝ)^v*(X:ℝ)^(2*(u+v)-1)) := by ring
    _ ≤ (X:ℝ)^(1-ξ/2)*(X:ℝ)^(ξ/2)*((X:ℝ)^v*(X:ℝ)^(2*(u+v)-1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hf s.budget (sq_nonneg _) (by positivity))
        (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le,
        ← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx]
      push_cast
      ring_nf

lemma temp (hd : domain δ u v) (hj : J ≤ A*(X:ℝ)^(2*(u+v)-1)) :
    8*J ≤ (X:ℝ)^v ∧ A*(X:ℝ)^v ≤ X := by
  have hx := s.pos
  have ha := s.factor
  obtain ⟨_,_,hv,hj',_⟩ := hd
  constructor
  · apply (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 8)).trans
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right s.small (by positivity : 0 ≤ (X:ℝ)^(2*(u+v)-1))).trans
    rw [← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le s.hx (by linarith)
  apply (mul_le_mul_of_nonneg_right (show A ≤ (X:ℝ)^δ by linarith [s.small])
    (by positivity : 0 ≤ (X:ℝ)^v)).trans
  rw [← Real.rpow_add hx]
  exact (Real.rpow_le_rpow_of_exponent_le s.hx (show δ+v ≤ 1 by linarith)).trans_eq
    (Real.rpow_one _)

lemma ticket (hd : domain δ u v) (hk : κ₀ ≤ κ) :
    Ticket X u v δ κ₀ κ A ((X:ℝ)^κ₀) Z (δ/100) k := by
  have hδ : δ ≤ 1/9 := by linarith [hd.1,hd.2.1]
  exact ⟨s.large,s.factor,s.cost,s.dpos,hδ,hd,s.init hδ,hk,rfl,s.estimate,s.aggregate⟩

end Scale

end
end AdjacentPair.Projective.Switch

end FileWalkKlScale

section FileWalkKlVerdict

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section


lemma Scale.verdict {X K : ℕ} {δ κ₀ κ ξ ε A Z : ℝ}
    (s : Scale X δ κ₀ ξ ε A Z K) (hk : κ₀ ≤ κ) :
    Verdict X δ κ₀ κ ξ ε (δ/20) K := by
  intro u v J L F M c ω a w₁ w₂ ψ hd hJ hJ' hL hρ hr hsq hF hM hw hm ha hs
  let p : Source := ⟨X,(X:ℝ)^u,(X:ℝ)^v,J,L,F,M,c,ω,a,w₁,w₂,ψ⟩
  have hδ := s.dpos
  have hξ := s.xpos
  have hx := s.hx
  have hu : 0 ≤ u := by linarith [hd.1,hd.2.2.1]
  have hj : 0 ≤ 2*(u+v)-1 := by linarith [hd.1]
  have hv : 0 ≤ v := by linarith [hd.2.2.2.1]
  have huv : u ≤ 1 := by linarith [hd.2.1]
  have hvv : v ≤ 1 := by linarith [hd.2.2.1]
  have hj' := hJ'.trans (s.inflate _)
  obtain ⟨h₁,h₂⟩ := s.temp hd hj'
  have hle {t : ℝ} (ht : t ≤ 1) : (X:ℝ)^t ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hx ht).trans_eq (Real.rpow_one _)
  have hmb (m : ℤ) (hn : m ∈ M) : (m.natAbs:ℝ) ≤ A*(X:ℝ)^v := by
    have he := (hM m hn).2.trans (s.inflate v)
    simpa only [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] using he
  have hb (z : Duo) (hz : z ∈ p.levels) :=
    hs _ (mem_product.mp (mem_filter.mp hz).1).1 _
      (mem_product.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz).2
  have ready : p.Ready A ((X:ℝ)^κ₀) Z K := by
    refine ⟨⟨Real.one_le_rpow hx hu,hle huv⟩,⟨Real.one_le_rpow hx hv,hle hvv⟩,
      ⟨(Real.one_le_rpow hx hj).trans hJ,h₁⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun l hl => ⟨(hL l hl).1,(hL l hl).2,hsq l hl⟩
    · exact fun l hl r hr' hd' =>
        ⟨(hρ l hl r hr' hd').le,s.rough hJ (hr l hl r hr' hd')⟩
    · intro f hf
      exact mem_Icc.mpr ⟨(hF f hf).1,Nat.cast_le.mp ((hF f hf).2.trans (hle (by linarith)))⟩
    · exact fun f hf => s.smallF hj' (hF f hf).2
    · intro m hn
      exact mem_Icc.mpr ⟨Int.natAbs_pos.mpr (hM m hn).1,Nat.cast_le.mp ((hmb m hn).trans h₂)⟩
    · exact fun m hn => ⟨hmb m hn,ha m hn⟩
    · exact fun z hz => (hb z hz).1
    intro z hz
    obtain ⟨_,h₁,h₂,h₃⟩ := hb z hz
    exact ⟨s.cut h₁,s.cut h₂,s.jet h₃,h₃.off⟩
  exact (ready.estimate (s.ticket hd hk) rfl rfl hj' s.tau hw hm).trans
    (pay_bound s.hx rfl rfl s.dpos s.final)

end
end AdjacentPair.Projective.Switch

end FileWalkKlVerdict

section FileWalkGeometric

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section


def shrink (n : ℕ) := vanishing n / (n+1:ℝ)

lemma shrink_pos (n : ℕ) : 0 < shrink n := div_pos (vanishing_pos _) (by positivity)

lemma along (h : Stage.Saving) {δ κ₀ κ ξ : ℝ}
    (hδ : 0 < δ) (hi : δ ≤ 1/9 → κ₀ = 1/9-δ/10)
    (hk : 0 < κ₀) (hκ : κ₀ ≤ κ) (hξ : 0 < ξ)
    {x : ℕ → ℕ} (hx : Tendsto x atTop atTop) :
    ∀ᶠ i : ℕ in atTop, Verdict (x i) δ κ₀ κ ξ (shrink i) (δ/20) i := by
  let X : Gauge := ⟨fun i => (x i:ℝ),tendsto_natCast_atTop_atTop.comp hx⟩
  let A := fun i => (X i)^(vanishing i)
  let ρ := fun i => (X i)^κ₀
  have ha : Slow X A := slow_diagonal X (n := fun i => i) tendsto_id
  have hr : ∀ᶠ i : ℕ in atTop, 1 ≤ ρ i :=
    X.large.mono fun _ h => Real.one_le_rpow h hk.le
  obtain ⟨Z,hz,he⟩ := h X (k := fun i => i) ha hr tendsto_id
  have h₁ := (slow_const X (by norm_num : (1:ℝ) ≤ 8)).mul ha
  have h₂ := ((slow_const X (by norm_num : (1:ℝ) ≤ 200)).mul hz).mul (ha.pow 4)
  have hη : 0 < δ/100 := by positivity
  filter_upwards [X.grow.eventually (eventually_ge_atTop 1000),ha.large,hz.large,he,
    h₁.small _ hδ,(ha.pow 2).small _ (half_pos hξ),hz.small _ hδ,h₂.small _ hη,
    hx.eventually (Stage.budget_sum_le hη),hx.eventually (Ord.tau_small hη)]
      with i hX hA hZ hi' hw hb hs hf hsum hτ
  have hwidth : (x i:ℝ)^(shrink i*(i+1:ℝ)) ≤ A i := by
    rw [shrink,div_mul_cancel₀ _ (by positivity)]
  have t : Scale (x i) δ κ₀ ξ (shrink i) (A i) (Z i) i :=
    ⟨hX,hδ,hi,hξ,shrink_pos i,hA,hZ,hwidth,hw,hb,hs,hf,hi',hsum,hτ⟩
  exact t.verdict hκ

end
end AdjacentPair.Projective.Switch

namespace AdjacentPair.Long
open Filter Projective Projective.Switch

theorem geometric_of_saving (h : Stage.Saving) : Geometric := by
  intro δ hδ
  let κ₀ := 1/9 - min δ (1/9) / 10
  have h₀ : 0 < κ₀ := by unfold κ₀;linarith [min_le_right δ (1/9)]
  have h₁ : κ₀ < 1/9 := by
    have hm : 0 < min δ (1/9) := lt_min hδ (by norm_num)
    unfold κ₀
    linarith
  have hinit : δ ≤ 1/9 → κ₀ = 1/9-δ/10 := fun h => by unfold κ₀;rw [min_eq_left h]
  refine ⟨κ₀,h₀,h₁,?_⟩
  intro κ ξ hk _ hξ _
  by_contra hn
  have fail (i : ℕ) : ∃ X : ℕ, i ≤ X ∧ ¬ Verdict X δ κ₀ κ ξ (shrink i) (δ/20) i := by
    by_contra! h'
    apply hn
    refine ⟨shrink i,δ/20,shrink_pos i,by positivity,i,?_⟩
    filter_upwards [eventually_ge_atTop i] with X hx using h' X hx
  choose x hx hfail using fail
  have hg : Tendsto x atTop atTop := tendsto_atTop_mono hx tendsto_id
  obtain ⟨i,hi⟩ := (along h hδ hinit h₀ hk.le hξ hg).exists
  exact hfail i hi

end AdjacentPair.Long

end FileWalkGeometric

section FileWalkRoute

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

namespace Grid

def modulusPart (axis : Bool) (l l' : ℕ) := if axis then l else l*l'

def partners (axis : Bool) (L : Finset ℕ) (d r f l : ℕ) :=
  if axis then L else (fibre L d r f).filter (l.Coprime)

lemma partner_sub (axis : Bool) (L : Finset ℕ) (d r f l : ℕ) :
    partners axis L d r f l ⊆ L := by
  cases axis
  · exact (filter_subset _ _).trans (fibre_sub _ _ _ _)
  · exact Subset.rfl

abbrev Block := ℕ → ℕ → ℕ → ℕ → ℕ → ℂ

def stage (g : Grid) (axis : Bool) (H : ℝ) (z : Block) :=
  ∑ f ∈ g.F, g.ω f * ∑ d ∈ slab H, side (d/H) *
    ∑ r ∈ slab g.P, side (r/g.P) * ∑ l ∈ fibre g.L d r f,
      ∑ l' ∈ partners axis g.L d r f l, g.c l l' * z d r f l l'

def layer (g : Grid) (axis : Bool) (H : ℝ) (z : Block) :=
  ∑ l ∈ g.L, ∑ l' ∈ g.L with axis = true ∨ l.Coprime l', g.c l l' *
    ∑ f ∈ g.F with f.Coprime (modulusPart axis l l'), g.ω f *
      ∑ r ∈ slab g.P, side (r/g.P) *
        ∑ d ∈ slab H with d.Coprime (r*modulusPart axis l l'), side (d/H) * z d r f l l'

lemma sum_guard {α : Type*} (p : Prop) [Decidable p] (s : Finset α) (f : α → ℂ) :
    (if p then ∑ a ∈ s, f a else 0) = ∑ a ∈ s, if p then f a else 0 := by
  rw [sum_ite_irrel,sum_const_zero]

lemma stage_pair (g : Grid) (axis : Bool) (z : Block) (d r f : ℕ) :
    (∑ l ∈ fibre g.L d r f, ∑ l' ∈ partners axis g.L d r f l, g.c l l' * z d r f l l') =
      ∑ l ∈ g.L, ∑ l' ∈ g.L with axis = true ∨ l.Coprime l',
        if f.Coprime (modulusPart axis l l') ∧ d.Coprime (r*modulusPart axis l l')
        then g.c l l' * z d r f l l' else 0 := by
  cases axis
  · simp only [partners,Bool.false_eq_true,↓reduceIte,false_or,modulusPart,fibre,sum_filter,
      Nat.coprime_mul_iff_right,sum_guard]
    apply sum_congr rfl;intro l _
    apply sum_congr rfl;intro l' _
    split_ifs <;> first | rfl | tauto
  simp only [partners,↓reduceIte,true_or,modulusPart,fibre,sum_filter,
    Nat.coprime_mul_iff_right,sum_guard]
  apply sum_congr rfl;intro l _
  apply sum_congr rfl;intro l' _
  split_ifs <;> first | rfl | tauto

lemma stage_eq (g : Grid) (axis : Bool) (H : ℝ) (z : Block) :
    g.stage axis H z = g.layer axis H z := by
  unfold stage layer
  simp_rw [stage_pair]
  simp only [mul_sum]
  simp_rw [sum_comm (s := slab g.P) (t := g.L),sum_comm (s := slab H) (t := g.L),
    sum_comm (s := g.F) (t := g.L)]
  apply sum_congr rfl;intro l _
  simp_rw [sum_comm (s := slab g.P) (t := g.L.filter _),sum_comm (s := slab H) (t := g.L.filter _),
    sum_comm (s := g.F) (t := g.L.filter _)]
  apply sum_congr rfl;intro l' _
  rw [sum_filter]
  apply sum_congr rfl;intro f _
  rw [sum_comm]
  simp only [sum_guard]
  apply sum_congr rfl;intro r _
  rw [sum_filter]
  apply sum_congr rfl;intro d _
  split_ifs <;> first | (solve | ring) | tauto


def core (g : Grid) (axis : Bool) (H : ℝ) (z : Block) (l l' f : ℕ) :=
  ∑ r ∈ slab g.P, side (r/g.P) *
    ∑ d ∈ slab H with d.Coprime (r*modulusPart axis l l'), side (d/H) * z d r f l l'

def inside (g : Grid) (H : ℝ) (n n' : ℤ) (l l' f : ℕ) :=
  ∑ i ∈ g.I, chi (i/g.J) * ∑ j ∈ g.I with det l l' i j ≠ 0, chi (j/g.J) *
    ∑ r ∈ slab g.P, side (r/g.P) *
      physical H (r*(l*l')) (numer n n' l l' i j) (f*det l l' i j)

variable {g : Grid} {H : ℝ}

lemma core_pair (h : g.Shape) (hh : 0 < H) (P : Pane)
    {l l' : ℕ} (hl : 2*g.J < l) (hl' : 2*g.J < l') (hc : l.Coprime l') (f : ℕ) :
    g.core false H (P.smooth false g.J) l l' f =
      ∑ n ∈ P.span, ∑ n' ∈ P.span, ((P.w n:ℂ)*P.w n') * g.inside H n n' l l' f := by
  unfold core inside physical I
  simp only [modulusPart,Pane.smooth,Bool.false_eq_true,↓reduceIte]
  let Z (r d : ℕ) (n n' : ℤ) :=
    (P.w n:ℂ) * P.w n' * ∑ i ∈ band (2*g.J), chi (i/g.J) *
      ∑ j ∈ band (2*g.J) with det l l' i j ≠ 0, chi (j/g.J) *
        (oscillation H (r*(l*l')) (numer n n' l l' i j) d *
          phase (r*(l*l')) (f*det l l' i j) d)
  have he : ∀ r ∈ slab g.P, ∀ d ∈ (slab H).filter (fun d => d.Coprime (r*(l*l'))),
      side (d/H) * P.product g.J d r f l l' = ∑ n ∈ P.span, ∑ n' ∈ P.span, Z r d n n' :=
    fun _ hr _ hd => P.product_expand hh (mem_filter.mp hd).1 (slab_pos hr)
      hl hl' hc h.j (mem_filter.mp hd).2 f
  rw [sum_congr rfl (g := fun r : ℕ => side (r/g.P) *
    ∑ d ∈ slab H with d.Coprime (r*(l*l')), ∑ n ∈ P.span, ∑ n' ∈ P.span, Z r d n n')
      (fun r hr => congrArg (side (r/g.P) * ·) (sum_congr rfl (he r hr)))]
  unfold Z
  simp only [mul_sum]
  simp_rw [sum_comm (s := (slab H).filter _) (t := P.span),sum_comm (s := slab g.P) (t := P.span),
    sum_comm (s := (slab H).filter _) (t := band (2*g.J)),sum_comm (s := slab g.P) (t := band (2*g.J)),
    sum_comm (s := (slab H).filter _) (t := (band (2*g.J)).filter _),
    sum_comm (s := slab g.P) (t := (band (2*g.J)).filter _)]
  apply sum_congr rfl;intro n _
  apply sum_congr rfl;intro n' _
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro r _
  apply sum_congr rfl;intro d _
  ring


lemma layer_core (g : Grid) (axis : Bool) (H : ℝ) (z : Block) :
    g.layer axis H z = ∑ l ∈ g.L, ∑ l' ∈ g.L with axis = true ∨ l.Coprime l', g.c l l' *
      ∑ f ∈ g.F with f.Coprime (modulusPart axis l l'), g.ω f * g.core axis H z l l' f := rfl

lemma layer_pair (h : g.Shape) (hh : 0 < H) (P : Pane) (hj : 2*g.J < g.V) :
    g.layer false H (P.smooth false g.J) =
      ∑ n ∈ P.span, ∑ n' ∈ P.span, ((P.w n:ℂ)*P.w n') * g.middle n n' H := by
  rw [layer_core]
  simp only [Bool.false_eq_true,false_or,modulusPart,↓reduceIte]
  have hb (n n' : ℤ) : g.middle n n' H =
      ∑ l ∈ g.L, ∑ l' ∈ g.L with l.Coprime l', g.c l l' *
        ∑ f ∈ g.F with f.Coprime (l*l'), g.ω f * g.inside H n n' l l' f := rfl
  simp_rw [hb]
  simp only [mul_sum]
  simp_rw [sum_comm (s := P.span) (t := g.L),sum_comm (s := P.span) (t := g.L.filter _),
    sum_comm (s := P.span) (t := g.F.filter _)]
  apply sum_congr rfl;intro l hl
  apply sum_congr rfl;intro l' hl'
  apply sum_congr rfl;intro f _
  obtain ⟨hl',hc⟩ := mem_filter.mp hl'
  rw [core_pair h hh P (hj.trans_le (h.box _ hl).1) (hj.trans_le (h.box _ hl').1) hc]
  simp only [mul_sum]
  apply sum_congr rfl;intro n _
  apply sum_congr rfl;intro n' _
  ring

lemma core_axis (g : Grid) (hh : 0 < H) (P : Pane) (l l' f : ℕ) :
    g.core true H (P.smooth true g.J) l l' f =
      P.volume * ∑ n ∈ P.span, (P.w n:ℂ) * single g.P g.J H l f n := by
  unfold core single physical
  simp only [modulusPart,Pane.smooth,↓reduceIte]
  let Z (r d : ℕ) := P.volume * ∑ n ∈ P.span, (P.w n:ℂ) *
    ∑ i ∈ band (2*g.J) with i ≠ 0, chi (i/g.J) *
      (oscillation H (r*l) (-n*i) d * phase (r*l) (f*i) d)
  rw [sum_congr rfl (g := fun r : ℕ => side (r/g.P) *
    ∑ d ∈ slab H with d.Coprime (r*l), Z r d)
      (fun r _ => congrArg (side (r/g.P) * ·) (sum_congr rfl (fun d hd =>
        P.straight_expand hh (mem_filter.mp hd).1 g.J r f l)))]
  unfold Z
  simp only [mul_sum]
  simp_rw [sum_comm (s := (slab H).filter _) (t := P.span),sum_comm (s := slab g.P) (t := P.span),
    sum_comm (s := (slab H).filter _) (t := (band (2*g.J)).filter _),
    sum_comm (s := slab g.P) (t := (band (2*g.J)).filter _)]
  apply sum_congr rfl;intro n _
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro r _
  apply sum_congr rfl;intro d _
  ring


lemma pane_sum (P : Pane) {w : ℤ → ℂ} {B : ℝ} (hb : 0 ≤ B) (h : ∀ n ∈ P.span, ‖w n‖ ≤ B) :
    ‖∑ n ∈ P.span, (P.w n:ℂ)*w n‖ ≤ P.span.card*B := by
  apply sum_major _ hb Subset.rfl
  intro n hn
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.nn n)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (P.cap _)).trans (h n hn)

lemma layer_pair_bound (h : g.Shape) (hh : 0 < H) (P : Pane) (hj : 2*g.J < g.V)
    {B : ℝ} (hb : 0 ≤ B) (hm : ∀ n ∈ P.span, ∀ n' ∈ P.span, ‖g.middle n n' H‖ ≤ B) :
    ‖g.layer false H (P.smooth false g.J)‖ ≤ (P.span.card:ℝ)^2 * B := by
  rw [layer_pair h hh P hj,sq,mul_assoc]
  simp only [mul_assoc,← mul_sum]
  exact pane_sum P (by positivity) (fun n hn => pane_sum P hb (hm n hn))

lemma layer_axis_bound (hh : 0 < H) (P : Pane)
    (hw : ∑ f ∈ g.F, ‖g.ω f‖ ≤ 1)
    (hc : ∀ l ∈ g.L, ∀ l' ∈ g.L, ‖g.c l l'‖ ≤ 1)
    {B : ℝ} (hb : 0 ≤ B)
    (hm : ∀ l ∈ g.L, ∀ f ∈ g.F, f.Coprime l → ∀ n ∈ P.span, ‖single g.P g.J H l f n‖ ≤ B) :
    ‖g.layer true H (P.smooth true g.J)‖ ≤ (g.L.card:ℝ)^2 * ((P.span.card:ℝ)^2 * B) := by
  rw [layer_core,sq,mul_assoc,sq,mul_assoc]
  simp only [modulusPart,↓reduceIte,true_or,show g.L.filter (fun _ => True) = g.L by simp]
  apply sum_major _ (by positivity) Subset.rfl;intro l hl
  apply sum_major _ (by positivity) Subset.rfl;intro l' hl'
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hc _ hl _ hl')).trans
  apply average _ (by positivity)
  · intro f hf
    rw [core_axis g hh P,norm_mul]
    exact mul_le_mul P.volume_bound
      (pane_sum P hb (hm l hl _ (mem_filter.mp hf).1 (mem_filter.mp hf).2))
      (norm_nonneg _) (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans hw

def burden (g : Grid) (H : ℝ) :=
  ((slab H).card:ℝ) * ((slab g.P).card * (g.L.card*(g.L.card:ℝ)))

lemma stage_error (axis : Bool) (H : ℝ)
    (hw : ∑ f ∈ g.F, ‖g.ω f‖ ≤ 1)
    (hc : ∀ l ∈ g.L, ∀ l' ∈ g.L, ‖g.c l l'‖ ≤ 1)
    {z w : Block} {B : ℝ} (hb : 0 ≤ B)
    (hz : ∀ f ∈ g.F, ∀ d ∈ slab H, ∀ r ∈ slab g.P,
      ∀ l ∈ fibre g.L d r f, ∀ l' ∈ partners axis g.L d r f l,
      ‖z d r f l l' - w d r f l l'‖ ≤ B) :
    ‖g.stage axis H z - g.stage axis H w‖ ≤ g.burden H * B := by
  unfold stage burden
  simp only [← mul_sub,← sum_sub_distrib,mul_assoc]
  apply average hw (by positivity);intro f hf
  apply sum_major _ (by positivity) Subset.rfl;intro d hd
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (side_norm _)).trans
  apply sum_major _ (by positivity) Subset.rfl;intro r hr
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (side_norm _)).trans
  apply sum_major _ (by positivity) (fibre_sub _ _ _ _);intro l hl
  apply sum_major _ hb (partner_sub _ _ _ _ _ _);intro l' hl'
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (hc _ (fibre_sub _ _ _ _ hl) _ (partner_sub _ _ _ _ _ _ hl'))).trans
      (hz f hf d hd r hr _ hl _ hl')


def actual (P V J : ℝ) (L F : Finset ℕ) (M : Finset ℤ) (c ω : ℕ → ℝ) : Grid where
  P := P
  V := V
  J := J
  L := L
  F := F
  M := M
  c l l' := (↑((c l/625)*(c l'/625)*(V/l)*(V/l')):ℂ)
  ω f := ω f

def target (W : Pane) (axis : Bool) (L : Finset ℕ) (c : ℕ → ℝ) :=
  if axis then W.horiz L c else W.joined L c

def localRaw (W : Pane) (axis : Bool) (d r f l l' : ℕ) :=
  if axis then W.missing d (r*l) f * W.expected d (r*l') else W.tile f d r l l'

lemma target_sum (W : Pane) (axis : Bool) (L : Finset ℕ) (c : ℕ → ℝ) (f d r : ℕ) :
    target W axis L c f d r =
      ∑ l ∈ fibre L d r f, ∑ l' ∈ partners axis L d r f l, c l*c l'*localRaw W axis d r f l l' := by
  cases axis
  · rfl
  simp only [target,localRaw,partners,↓reduceIte,Pane.horiz,Pane.row]
  rw [sum_mul]
  apply sum_congr rfl;intro l _
  rw [mul_sum]
  apply sum_congr rfl;intro l' _
  ring

lemma raw_eq (W : Pane) (axis : Bool) {d r l l' : ℕ} (hd : 0 < d) (hr : 0 < r)
    (hl : 0 < l) (hl' : 0 < l') (f : ℕ) :
    W.raw axis d r f l l' = (↑(((d:ℝ)*r)^2*l*l'*localRaw W axis d r f l l'):ℂ) := by
  have h1 : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h3 : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have h4 : (l':ℂ) ≠ 0 := by exact_mod_cast hl'.ne'
  cases axis
  · simp only [Pane.raw,Pane.main,Pane.full,Pane.volume,localRaw,Pane.tile,Pane.expected,
      Bool.false_eq_true,↓reduceIte,star_mul,Complex.star_def]
    push_cast
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_natCast]
    field_simp
  simp only [Pane.raw,Pane.main,Pane.full,Pane.volume,localRaw,Pane.missing,Pane.expected,
    ↓reduceIte]
  push_cast
  field_simp

variable {P V J : ℝ} {L F : Finset ℕ} {M : Finset ℤ} {c ω : ℕ → ℝ}

lemma actual_cap (hv : 0 < V)
    (hl : ∀ l ∈ L, V ≤ l) (hc : ∀ l ∈ L, |c l| ≤ 625)
    (l : ℕ) (h : l ∈ L) (l' : ℕ) (h' : l' ∈ L) :
    ‖(actual P V J L F M c ω).c l l'‖ ≤ 1 := by
  have ht (l : ℕ) (h : l ∈ L) : |c l / 625| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<625),div_le_one (by norm_num)]
    exact hc l h
  have hu (l : ℕ) (h : l ∈ L) : |V/l| ≤ 1 := by
    rw [abs_div,abs_of_pos hv,abs_of_pos (hv.trans_le (hl _ h)),div_le_one (hv.trans_le (hl _ h))]
    exact hl _ h
  simp only [actual,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (hu _ h')).trans
    ((mul_le_of_le_one_right (by positivity) (hu _ h)).trans
      ((mul_le_of_le_one_right (by positivity) (ht _ h')).trans (ht _ h)))

lemma actual_mass (h : Distribution F ω) :
    ∑ f ∈ F, ‖(actual P V J L F M c ω).ω f‖ ≤ 1 := by
  apply le_trans _ h.mass
  exact sum_le_sum fun f hf => by rw [actual,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (h.nn _ hf)]

lemma actual_shape (hp : 0 < P) (hv : 0 < V) (hj : 0 < J)
    (hl : ∀ l ∈ L, V ≤ l ∧ (l:ℝ) ≤ 2*V) (hc : ∀ l ∈ L, |c l| ≤ 625)
    (h : Distribution F ω) :
    (actual P V J L F M c ω).Shape := by
  refine ⟨hp,hv,hj,hl,fun l h1 l' h2 _ =>
    actual_cap hv (fun i hi => (hl i hi).1) hc l h1 l' h2,?_⟩
  intro f hf
  exact (single_le_sum (f := fun i => ‖(actual P V J L F M c ω).ω i‖)
    (fun _ _ => norm_nonneg _) hf).trans (actual_mass h)


lemma raw_scale (W : Pane) (axis : Bool) (hp : 0 < P) (hv : 0 < V)
    (c : ℕ → ℝ) {d r l l' : ℕ} (hd : 0 < d) (hr : 0 < r)
    (hl : 0 < l) (hl' : 0 < l') (f : ℕ) :
    ((P*V:ℝ)^4:ℂ) * (↑((panel (P*V) P).w d r):ℂ) *
        (↑(c l*c l'*localRaw W axis d r f l l'):ℂ) =
      (625:ℂ)^2 * (side (d/(P*V)) * (side (r/P) *
        ((↑((c l/625)*(c l'/625)*(V/l)*(V/l')):ℂ) * W.raw axis d r f l l'))) := by
  rw [raw_eq W axis hd hr hl hl']
  unfold side
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,← Complex.ofReal_mul]
  norm_cast
  push_cast
  simp only [panel]
  field_simp
  ring

def physicalTotal (W : Pane) (axis : Bool) (P V : ℝ) (L F : Finset ℕ) (c ω : ℕ → ℝ) :=
  ∑ f ∈ F, ω f * (panel (P*V) P).weigh (target W axis L c f)

lemma stage_scale (W : Pane) (axis : Bool) (hp : 0 < P) (hv : 0 < V)
    (hl : ∀ l ∈ L, V ≤ l) (J : ℝ) (F : Finset ℕ) (M : Finset ℤ) (c ω : ℕ → ℝ) :
    ((P*V:ℝ)^4:ℂ) * (physicalTotal W axis P V L F c ω:ℂ) =
      (625:ℂ)^2 * (actual P V J L F M c ω).stage axis (P*V) (W.raw axis) := by
  unfold physicalTotal Frame.weigh stage
  simp only [target_sum,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  apply sum_congr rfl;intro f hf
  apply sum_congr rfl;intro d hd
  apply sum_congr rfl;intro r hr
  apply sum_congr rfl;intro l h1
  apply sum_congr rfl;intro l' h2
  have hl' := Nat.cast_pos.mp (hv.trans_le (hl _ (fibre_sub _ _ _ _ h1)))
  have hl'' := Nat.cast_pos.mp (hv.trans_le (hl _ (partner_sub _ _ _ _ _ _ h2)))
  have he := raw_scale W axis hp hv c (slab_pos hd) (slab_pos hr) hl' hl'' f
  simp only [Complex.ofReal_mul] at he
  simp only [actual,Complex.ofReal_mul]
  linear_combination (ω f:ℂ) * he


lemma transfer_stage (W : Pane) (axis : Bool) (hp : 0 < P) (hv : 0 < V)
    (hl : ∀ l ∈ L, V ≤ l)
    (hc : ∀ l ∈ L, |c l| ≤ 625) (hw : Distribution F ω)
    {E T B : ℝ} (he : 0 ≤ E) (ht : 0 ≤ T) (ht' : ‖W.volume‖ ≤ T)
    (herr : ∀ d ∈ slab (P*V), ∀ r ∈ slab P, ∀ l ∈ L, d.Coprime (r*l) → ∀ f ∈ F,
      ‖W.main d r f l - W.low J d (r*l) f‖ ≤ E)
    (hmain : ∀ d ∈ slab (P*V), ∀ r ∈ slab P, ∀ l ∈ L, ∀ f ∈ F, ‖W.main d r f l‖ ≤ T)
    (hs : ‖(actual P V J L F M c ω).layer axis (P*V) (W.smooth axis J)‖ ≤ B) :
    (P*V)^4 * |physicalTotal W axis P V L F c ω| ≤
      625^2 * ((actual P V J L F M c ω).burden (P*V) * (E*(2*T+E)) + B) := by
  let g := actual P V J L F M c ω
  have ha : ‖g.stage axis (P*V) (W.raw axis) - g.stage axis (P*V) (W.smooth axis J)‖ ≤
      g.burden (P*V) * (E*(2*T+E)) := by
    apply stage_error axis _ (actual_mass hw)
      (fun l h1 l' h2 => actual_cap hv hl hc l h1 l' h2) (by positivity)
    intro f hf d hd r hr l h1 l' h2
    have h11 := (fibre_mem.mp h1).1
    have h12 := (fibre_mem.mp h1).2.1
    have h21 := partner_sub _ _ _ _ _ _ h2
    have hlow := herr d hd r hr l h11 h12 f hf
    cases axis
    · have h22 := (fibre_mem.mp (mem_filter.mp h2).1).2.1
      exact Pane.raw_error false hlow (herr d hd r hr l' h21 h22 f hf)
        (hmain d hd r hr l h11 f hf) (hmain d hd r hr l' h21 f hf) ht'
    have hs' := Pane.raw_error (l' := l) true hlow hlow
      (hmain d hd r hr l h11 f hf) (hmain d hd r hr l h11 f hf) ht'
    simpa only [Pane.raw,Pane.smooth,↓reduceIte] using hs'
  have hh := congrArg norm (stage_scale W axis hp hv hl J F M c ω)
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < P*V)] at hh
  norm_num at hh ⊢
  rw [hh]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_le_norm_add_norm_sub (g.stage axis (P*V) (W.smooth axis J)) _).trans
  rw [norm_sub_rev,add_comm (g.burden _ * _),stage_eq g axis _ (W.smooth axis J)]
  exact add_le_add hs (by rwa [stage_eq g axis _ (W.smooth axis J)] at ha)

end Grid
end
end AdjacentPair.Long

end FileWalkRoute

section FileWalkBalance

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

open Series Grid

/-- A collection of power margins. X is the original scale, Y is a fixed
arbitrarily small power. The equalities isolate the only moving exponents. -/
structure Scales (X Y P V H J : ℝ) (U k : ℕ) (C : ℝ) : Prop where
  x : 1 ≤ X
  y : 10^6 ≤ Y
  p : Y^10000 ≤ P
  v : Y^10000 ≤ V
  h : H = P * V
  j : J = H^2 / X * Y^20
  jlo : X ≤ H^2
  jv : H^2*Y^10000 ≤ X*V
  jp : H*V*Y^10000 ≤ X
  js : H^3*Y^10000 ≤ X^2
  u₀ : H^2*V*Y^70 ≤ U
  u₁ : (U:ℝ) ≤ 2*H^2*V*Y^70
  fee : Series.Budget k C
  small : C ≤ Y
  order : (k:ℝ) ≤ Y
  decay : X^300 ≤ Y^k

namespace Scales

variable {X Y P V H J : ℝ} {U k : ℕ} {C : ℝ} (s : Scales X Y P V H J U k C)
include s

lemma y1 : 1 ≤ Y := by linarith [s.y]
lemma p1 : 1 ≤ P := (one_le_pow₀ s.y1).trans s.p
lemma v1 : 1 ≤ V := (one_le_pow₀ s.y1).trans s.v
lemma h1 : 1 ≤ H := s.h.symm ▸ one_le_mul_of_one_le_of_one_le s.p1 s.v1
lemma j1 : 1 ≤ J := by
  rw [s.j]
  exact one_le_mul_of_one_le_of_one_le
    ((one_le_div (zero_lt_one.trans_le s.x)).mpr s.jlo) (one_le_pow₀ s.y1)

lemma u1 : 0 < U := by
  have hh := s.h1
  have hv := s.v1
  have hy := s.y1
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) s.u₀)

lemma x0 : 0 < X := zero_lt_one.trans_le s.x
lemma y0 : 0 < Y := zero_lt_one.trans_le s.y1
lemma p0 : 0 < P := zero_lt_one.trans_le s.p1
lemma v0 : 0 < V := zero_lt_one.trans_le s.v1
lemma h0 : 0 < H := zero_lt_one.trans_le s.h1
lemma j0 : 0 < J := zero_lt_one.trans_le s.j1

lemma basic :
    10000 * Real.log Y ≤ Real.log P ∧
    10000 * Real.log Y ≤ Real.log V ∧
    Real.log H = Real.log P + Real.log V ∧
    Real.log J = 2*Real.log H - Real.log X + 20 * Real.log Y ∧
    Real.log X ≤ 2 * Real.log H ∧
    2 * Real.log H + 10000 * Real.log Y ≤ Real.log X + Real.log V ∧
    Real.log H + Real.log V + 10000 * Real.log Y ≤ Real.log X ∧
    3*Real.log H + 10000 * Real.log Y ≤ 2*Real.log X := by
  have hp := s.p0
  have hv := s.v0
  have hh := s.h0
  have hx := s.x0
  have hy := s.y0
  have a := Real.log_le_log (by positivity) s.p
  have b := Real.log_le_log (by positivity) s.v
  have c := congrArg Real.log s.h
  have d := congrArg Real.log s.j
  have e := Real.log_le_log hx s.jlo
  have f := Real.log_le_log (by positivity) s.jv
  have g := Real.log_le_log (by positivity) s.jp
  have h := Real.log_le_log (by positivity) s.js
  simp (disch := positivity) only [Real.log_mul,Real.log_pow,Real.log_div] at a b c d e f g h
  norm_num at a b c d e f g h
  exact ⟨a,b,c,d,e,f,g,h⟩

lemma pj : J * Y^1000 ≤ P := by
  have hp := s.p0
  have hj := s.j0
  have hy := s.y0
  rw [← Real.log_le_log_iff (by positivity) hp]
  simp (disch := positivity) only [Real.log_mul,Real.log_pow]
  norm_num
  obtain ⟨a,b,c,d,e,f,g,h⟩ := s.basic
  linarith [Real.log_nonneg s.y1]


structure Prices (X Y P V H J : ℝ) (U : ℕ) : Prop where
  xBig : Y^10000 ≤ X
  pX : P ≤ X
  vX : V ≤ X
  hX : H*Y^10000 ≤ X
  jX : J*Y^1000 ≤ X
  uX : (U:ℝ) ≤ X^4
  uBig : Y^1000 ≤ U
  jP : J*Y^2000 ≤ P
  jV : J*Y^2000 ≤ V
  jH : J*Y^2000 ≤ Real.sqrt H
  jHH : J^2*Y^4000 ≤ H
  hj : Y^1000*H*P ≤ X
  freq : J*Y^2000 ≤ H^2
  uCover : X*V*J*Y^4 ≤ U
  uPhase : (U:ℝ) ≤ H^2*V*Y^80
  ud : H^2*(V*Y^60)*Y^4 ≤ U
  hY : Y^10000 ≤ H
  mX : V*Y^60 ≤ X
  mQ : Y^1000*Y^60 ≤ H
  vol : X^2*Y^1000 ≤ X^3
  wLow : H^2*Y^4 ≤ X/Y^16*J
  wHigh : X*J*Y^4 ≤ H^2*Y^30
  wHigh2 : X*V*J*Y^4 ≤ H*(H*V)*Y^30

set_option maxHeartbeats 1800000 in
lemma prices : Prices X Y P V H J U := by
  have hx := s.x0
  have hy := s.y0
  have hp := s.p0
  have hv := s.v0
  have hh := s.h0
  have hj := s.j0
  have hu : (0:ℝ) < U := Nat.cast_pos.mpr s.u1
  have ha := Real.log_le_log (by positivity) s.u₀
  have hb := Real.log_le_log hu s.u₁
  simp (disch := positivity) only [Real.log_mul,Real.log_pow] at ha hb
  norm_num at ha hb
  have hc := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ Y by linarith [s.y])
  have hd := Real.log_nonneg s.y1
  obtain ⟨a,b,c,d,e,f,g,h⟩ := s.basic
  constructor
  all_goals
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    try simp (disch := positivity) only [Real.log_mul,Real.log_pow,Real.log_div,Real.log_sqrt]
    try norm_num
    linarith only [a,b,c,d,e,f,g,h,ha,hb,hc,hd]


structure Charges (X Y P V H J : ℝ) (k : ℕ) : Prop where
  decay : X^40 * Y * (1/Y)^k ≤ 1/X^100
  direct1 : Y^101*(H*V/Y^1000) ≤ (H*V/Y^800)/2
  direct2 : 1/X^100 ≤ (H*V/Y^800)/2
  mid1 : 5*H*(H*V/Y^800) ≤ (H^2*V/Y^500)/2
  mid2 : (2*V)^2*(2000*H*Y^2*J^2/V) ≤ (H^2*V/Y^500)/4
  mid3 : (2*V)^2*(125*J^2*P*(1/X^100)) ≤ (H^2*V/Y^500)/4
  ax1 : 5*J*(50*H*Y) ≤ (H^2/(V*Y^500))/3
  ax2 : 5*J*(5*P*(1/X^100)) ≤ (H^2/(V*Y^500))/3
  ax3 : 5*J*(5*P*(30*H*Y*(Y^60)^2/Real.sqrt H)) ≤ (H^2/(V*Y^500))/3
  pair1 : (6*X)^2*(H^2*V/Y^500) ≤ X^2*H^2*V/Y^450
  pair2 : (2*V)^2*((6*X)^2*(H^2/(V*Y^500))) ≤ X^2*H^2*V/Y^450
  raw : X^8*(1/X^100)*(3*X^8) ≤ X^2*H^2*V/Y^450
  pay : 625^2*(2*(X^2*H^2*V/Y^450)) ≤ H^4*(X^2/(P*H*Y^400))
  fee1 : 1024*625^2*(6*X*Y^3*(2*Y)) ≤ (X^2/(P*H*Y^400))/2
  fee2 : 1024*625^2*(3*(5*H)*(5*P)*(2*V)*(24*X/H^2)) ≤ (X^2/(P*H*Y^400))/2
  energy : (4*H)*(2*P)*(Y^2*625)^2*(4*(X^2/(P*H*Y^400))) ≤ (X/Y^20)^2
  ready1 : Y^30*(20*H*V) ≤ (1/Y)*(H*(V*Y^60))
  ready2 : Y^30*(10*H) ≤ (1/Y)*(H*Y^60)
  ready3 : 20*H*V*(100*H*Y*(1/Y)^k) ≤ 1/X^100
  ready4 : 10*H*(100*H*Y*(1/Y)^k) ≤ 1/X^100

set_option maxHeartbeats 4200000 in
lemma charges : Charges X Y P V H J k := by
  have hx := s.x0
  have hy := s.y0
  have hp := s.p0
  have hv := s.v0
  have hh := s.h0
  have hj := s.j0
  have ha := Real.log_le_log (by positivity) s.decay
  simp only [Real.log_pow] at ha
  norm_num at ha
  have c2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ Y by linarith [s.y])
  have c3 := Real.log_le_log (by norm_num : (0:ℝ) < 3) (show 3 ≤ Y by linarith [s.y])
  have c4 := Real.log_le_log (by norm_num : (0:ℝ) < 4) (show 4 ≤ Y by linarith [s.y])
  have c5 := Real.log_le_log (by norm_num : (0:ℝ) < 5) (show 5 ≤ Y by linarith [s.y])
  have c6 := Real.log_le_log (by norm_num : (0:ℝ) < 6) (show 6 ≤ Y by linarith [s.y])
  have c10 := Real.log_le_log (by norm_num : (0:ℝ) < 10) (show 10 ≤ Y by linarith [s.y])
  have c20 := Real.log_le_log (by norm_num : (0:ℝ) < 20) (show 20 ≤ Y by linarith [s.y])
  have c24 := Real.log_le_log (by norm_num : (0:ℝ) < 24) (show 24 ≤ Y by linarith [s.y])
  have c30 := Real.log_le_log (by norm_num : (0:ℝ) < 30) (show 30 ≤ Y by linarith [s.y])
  have c50 := Real.log_le_log (by norm_num : (0:ℝ) < 50) (show 50 ≤ Y by linarith [s.y])
  have c100 := Real.log_le_log (by norm_num : (0:ℝ) < 100) (show 100 ≤ Y by linarith [s.y])
  have c125 := Real.log_le_log (by norm_num : (0:ℝ) < 125) (show 125 ≤ Y by linarith [s.y])
  have c625 := Real.log_le_log (by norm_num : (0:ℝ) < 625) (show 625 ≤ Y by linarith [s.y])
  have c1024 := Real.log_le_log (by norm_num : (0:ℝ) < 1024) (show 1024 ≤ Y by linarith [s.y])
  have c2000 := Real.log_le_log (by norm_num : (0:ℝ) < 2000) (show 2000 ≤ Y by linarith [s.y])
  have hd := Real.log_nonneg s.y1
  obtain ⟨a,b,c,d,e,f,g,h⟩ := s.basic
  constructor
  all_goals
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [Real.log_mul,Real.log_pow,Real.log_div,Real.log_sqrt,Real.log_one]
    norm_num
    linarith only [a,b,c,d,e,f,g,h,ha,hd,c2,c3,c4,c5,c6,c10,c20,c24,c30,c50,c100,c125,c625,c1024,c2000]

end Scales
end
end AdjacentPair.Long

end FileWalkBalance

section FileWalkReady

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

open Series Grid
namespace Scales

variable {X Y P V H J : ℝ} {U k : ℕ} {C : ℝ} (s : Scales X Y P V H J U k C)
include s

set_option maxRecDepth 4096 in
lemma jlt : 2*J < V := by
  have hg : 2 < Y := by linarith only [s.y]
  have h' : Y ≤ Y^2000 := le_self_pow₀ s.y1 (by decide : 2000 ≠ 0)
  have me := mul_le_mul_of_nonneg_left h' s.j0.le
  linarith only [mul_lt_mul_of_pos_left hg s.j0,me,s.prices.jV]

lemma k5 : (k:ℝ) ≤ 5*H := by
  have h := (le_self_pow₀ s.y1 (by decide : 10000 ≠ 0)).trans s.prices.hY
  linarith [s.order,s.h1]

lemma dual_control {M : ℝ} (hm : 1 ≤ M) :
    DualControl H (Y^30) M (1/Y) (1/X^100) k C := by
  have hy := s.y0
  exact ⟨s.fee,s.h1,s.k5,one_le_pow₀ s.y1,hm,by positivity,by positivity⟩

lemma mode_bounds {l l' r : ℕ} (hl : V ≤ l ∧ (l:ℝ) ≤ 2*V)
    (hl' : V ≤ l' ∧ (l':ℝ) ≤ 2*V) (hr : r ∈ slab P) :
    H/2 ≤ (↑(r*l:ℕ):ℝ) ∧ (↑(r*l:ℕ):ℝ) ≤ 10*H ∧
    H*V/2 ≤ (↑(r*(l*l'):ℕ):ℝ) ∧ (↑(r*(l*l'):ℕ):ℝ) ≤ 20*H*V := by
  obtain ⟨ha,hb⟩ := slab_bounds s.p0 hr
  have hp := s.p0
  have hv := s.v0
  have hj := mul_le_mul ha hl.1 hv.le (by positivity)
  have ht := mul_le_mul hb hl.2 (by positivity) (by positivity)
  rw [s.h]
  push_cast
  have h1 := mul_le_mul hj hl'.1 hv.le (by positivity)
  have h2 := mul_le_mul ht hl'.2 (by positivity) (by positivity)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma y4 : 1000 ≤ Y^4 := (show 1000 ≤ Y by linarith only [s.y]).trans
  (le_self_pow₀ s.y1 (by decide : 4 ≠ 0))

set_option maxRecDepth 4096 in
lemma modes_room : 4*Y^60 < H := by
  have h' : Y ≤ Y^1000 := le_self_pow₀ s.y1 (by decide : 1000 ≠ 0)
  have hg : 4 < Y := by linarith only [s.y]
  have hy := s.y0
  have hq : 0 < Y^60 := by positivity
  linarith only [mul_lt_mul_of_pos_right hg hq,mul_le_mul_of_nonneg_right h' hq.le,s.prices.mQ]

lemma ready_axis {l r : ℕ} (hl : V ≤ l ∧ (l:ℝ) ≤ 2*V) (hr : r ∈ slab P)
    {i n : ℤ} (hi : i ∈ band (2*J)) (hn : |(n:ℝ)| ≤ 6*X) :
    Ready H (Y^30) (Y^60) (1/Y) (1/X^100) k C (r*l) (-n*i) := by
  obtain ⟨ha,hb,_⟩ := s.mode_bounds hl hl hr
  have hh := s.h0
  have hx := s.x0
  have hy := s.y0
  have hj := s.j0
  have hc := s.fee.large
  have hq : 0 < (↑(r*l:ℕ):ℝ) := lt_of_lt_of_le (by positivity) ha
  refine ⟨?_,by linarith [s.modes_room],?_,?_⟩
  · rw [source,abs_div,abs_of_pos (mul_pos hh hq),div_le_iff₀ (by positivity),
      Int.cast_mul,Int.cast_neg,abs_mul,abs_neg]
    apply (mul_le_mul hn ((mem_band (by positivity)).mp hi) (abs_nonneg _) (by positivity)).trans
    have h1 := mul_le_mul_of_nonneg_left s.y4 (by positivity : 0 ≤ X*J)
    have h2 := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ Y^30*H)
    linarith only [h1,h2,s.prices.wHigh,mul_pos hx hj]
  · exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans s.charges.ready2
  apply le_trans _ s.charges.ready4
  gcongr
  exact s.small

lemma ready_pair {l l' r : ℕ} (hl : V ≤ l ∧ (l:ℝ) ≤ 2*V)
    (hl' : V ≤ l' ∧ (l':ℝ) ≤ 2*V) (hr : r ∈ slab P)
    {i j n n' : ℤ} (hi : i ∈ band (2*J)) (hj' : j ∈ band (2*J))
    (hn : |(n:ℝ)| ≤ 6*X) (hn' : |(n':ℝ)| ≤ 6*X) :
    Ready H (Y^30) (V*Y^60) (1/Y) (1/X^100) k C (r*(l*l')) (numer n n' l l' i j) := by
  obtain ⟨_,_,ha,hb⟩ := s.mode_bounds hl hl' hr
  have hh := s.h0
  have hx := s.x0
  have hy := s.y0
  have hj := s.j0
  have hv := s.v0
  have hc := s.fee.large
  have hq : 0 < (↑(r*(l*l'):ℕ):ℝ) := lt_of_lt_of_le (by positivity) ha
  refine ⟨?_,by linarith [mul_lt_mul_of_pos_right s.modes_room hv],?_,?_⟩
  · have hu {a b : ℤ} {t : ℕ} (ht : (t:ℝ) ≤ 2*V) (h : |(a:ℝ)| ≤ 6*X)
        (h' : b ∈ band (2*J)) : |(a:ℝ)*t*b| ≤ 6*X*(2*V)*(2*J) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
      have hi' := (mem_band (by positivity : 0 ≤ 2*J)).mp h'
      gcongr
    rw [source,abs_div,abs_of_pos (mul_pos hh hq),div_le_iff₀ (by positivity),numer]
    push_cast
    apply (abs_sub _ _).trans
    apply (add_le_add (hu hl.2 hn' hj') (hu hl'.2 hn hi)).trans
    have h1 := mul_le_mul_of_nonneg_left s.y4 (by positivity : 0 ≤ X*V*J)
    have h2 := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ Y^30*H)
    push_cast at h2
    linarith only [h1,h2,s.prices.wHigh2,mul_pos (mul_pos hx hv) hj]
  · exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans s.charges.ready1
  apply le_trans _ s.charges.ready3
  gcongr
  exact s.small

set_option maxRecDepth 4096 in
lemma fit {L F : Finset ℕ} {c ω : ℕ → ℝ}
    (hl : ∀ l ∈ L, V ≤ l ∧ (l:ℝ) ≤ 2*V) (hc : ∀ l ∈ L, |c l| ≤ 625)
    (hw : Distribution F ω) {n n' : ℤ} (hn : |(n:ℝ)| ≤ 6*X) (hn' : |(n':ℝ)| ≤ 6*X)
    {d : ℕ} (hd : d ∈ slab H) :
    (actual P V J L F (modes (V*Y^60)) c ω).Fit n n' d U (Y^100) := by
  have hh := s.h0
  have hv := s.v0
  have hx := s.x0
  have hy := s.y0
  have hj := s.j0
  have hp := s.p0
  have h1 (a : ℤ) (ha : |(a:ℝ)| ≤ 6*X) (l : ℕ) (h : l ∈ L) :
      |(a:ℝ)| * l * J ≤ U/8 := by
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul ha (hl l h).2
      (by positivity) (by positivity)) hj.le
    have h3 := mul_le_mul_of_nonneg_left s.y4 (by positivity : 0 ≤ X*V*J)
    linarith only [h2,h3,s.prices.uCover,mul_pos (mul_pos hx hv) hj]
  refine ⟨actual_shape hp hv hj hl hc hw,s.u1,one_le_pow₀ s.y1,?_,?_,
    h1 n hn,h1 n' hn',?_⟩
  · have he : Y^100 ≤ U := (pow_le_pow_right₀ s.y1 (by decide : 100 ≤ 1000)).trans s.prices.uBig
    unfold modulus
    push_cast
    linarith only [he,show (0:ℝ) < Y^100 by positivity]
  · have hd0 := slab_pos hd
    have hs : |(actual P V J L F (modes (V*Y^60)) c ω).speed d| = ((d:ℝ)*P*V^2)⁻¹ := by
      unfold speed
      simp only [actual,abs_of_pos (by positivity : 0 < ((d:ℝ)*P*V^2)⁻¹)]
    rw [hs,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have h2 : H^2*V/2 ≤ (d:ℝ)*P*V^2 := by
      have ha := mul_le_mul_of_nonneg_right (slab_bounds hh hd).1 (by positivity : 0 ≤ P*V^2)
      rw [s.h] at ha ⊢
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Y^100)
    have h4 := mul_le_mul_of_nonneg_left
      (s.y4.trans (pow_le_pow_right₀ s.y1 (by decide : 4 ≤ 20)))
      (by positivity : 0 ≤ H^2*V*Y^80)
    unfold modulus
    push_cast
    linarith only [h3,h4,s.prices.uPhase,show 0 < H^2*V*Y^80 by positivity]
  intro m hm
  have ha := (mem_band (by positivity : 0 ≤ V*Y^60)).mp (mem_erase.mp hm).2
  have hb := (slab_bounds hh hd).2
  have ht := mul_le_mul_of_nonneg_left s.y4 (by positivity : 0 ≤ H^2*(V*Y^60))
  apply le_trans (b := (5*H)^2*(V*Y^60))
  · gcongr
  linarith only [ht,s.prices.ud,show 0 ≤ H^2*(V*Y^60) by positivity]


lemma xBig : 10^6 ≤ X := s.y.trans
  ((le_self_pow₀ s.y1 (by decide : 10000 ≠ 0)).trans s.prices.xBig)

lemma square_cap {A : ℝ} (ha : A ≤ X) : 5*A ≤ X^2 := by
  nlinarith [s.xBig]

lemma mode_count : ((modes (V*Y^60)).card:ℝ) ≤ X^2 := by
  have hv := s.v0
  have hy := s.y0
  apply (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans
  apply (card_band (by positivity)).trans
  linarith [s.square_cap le_rfl,s.prices.mX,s.x]

lemma set_count {L : Finset ℕ} (hl : ∀ l ∈ L, V ≤ l ∧ (l:ℝ) ≤ 2*V) :
    (L.card:ℝ) ≤ 2*V := by
  have hv := s.v0
  simpa using mult_count (D := L) (p := 1) (by decide) (H := 2*V)
    (by positivity) (fun _ h => ⟨Nat.cast_pos.mp (hv.trans_le (hl _ h).1),(hl _ h).2⟩)

lemma set_count' {L : Finset ℕ} (hl : ∀ l ∈ L, V ≤ l ∧ (l:ℝ) ≤ 2*V) :
    (L.card:ℝ) ≤ X^2 := (s.set_count hl).trans
      (by linarith [s.square_cap s.prices.vX,s.v1])

lemma jcount : ((band (2*J)).card:ℝ) ≤ X^2 := by
  have hj := s.j1
  have hu := (le_mul_of_one_le_right s.j0.le (one_le_pow₀ s.y1)).trans s.prices.jX
  exact (card_band (by positivity)).trans (by linarith [s.square_cap hu])

lemma hX : H ≤ X := (le_mul_of_one_le_right s.h0.le (one_le_pow₀ s.y1)).trans s.prices.hX

lemma volume {L F : Finset ℕ}
    (hl : ∀ l ∈ L, V ≤ l ∧ (l:ℝ) ≤ 2*V) (hf : (F.card:ℝ) ≤ X^2) (c ω : ℕ → ℝ) :
    (actual P V J L F (modes (V*Y^60)) c ω).volume ≤ X^14 := by
  simp only [Grid.volume,actual,Grid.I]
  have h1 := s.jcount
  have h2 := s.set_count' hl
  have h3 := s.mode_count
  have h4 := (slab_card s.p0).trans (s.square_cap s.prices.pX)
  rw [show X^14 = X^2*(X^2*(X^2*(X^2*(X^2*(X^2*X^2))))) by ring]
  gcongr

lemma burden {L F : Finset ℕ} {M : Finset ℤ}
    (hl : ∀ l ∈ L, V ≤ l ∧ (l:ℝ) ≤ 2*V) (c ω : ℕ → ℝ) :
    (actual P V J L F M c ω).burden H ≤ X^8 := by
  simp only [Grid.burden,actual]
  have h1 := (slab_card s.h0).trans (s.square_cap s.hX)
  have h2 := s.set_count' hl
  have h3 := (slab_card s.p0).trans (s.square_cap s.prices.pX)
  rw [show X^8 = X^2*(X^2*(X^2*X^2)) by ring]
  gcongr


variable {L F : Finset ℕ} {c ω : ℕ → ℝ} {n n' : ℤ}
  (hl : ∀ l ∈ L, V ≤ l ∧ (l:ℝ) ≤ 2*V) (hc : ∀ l ∈ L, |c l| ≤ 625)
  (hw : Distribution F ω) (hn : |(n:ℝ)| ≤ 6*X) (hn' : |(n':ℝ)| ≤ 6*X)
  {A K : ℕ} {ε D : ℝ} (hx : 1 ≤ (A:ℝ)) (he : 0 ≤ ε) (hd : Series.Budget K D)
  (hs : D*(Y^100)^K ≤ (A:ℝ)^ε) (hf : (F.card:ℝ) ≤ X^2)
  (hg : (actual P V J L F (modes (V*Y^60)) c ω).Estimate A K ε (H*V/Y^1000))
include hl hc hw hn hn' hx he hd hs hf hg

set_option maxRecDepth 4096 in
lemma direct_le {d : ℕ} (hb : d ∈ slab H) :
    ‖(actual P V J L F (modes (V*Y^60)) c ω).visit
      ((actual P V J L F (modes (V*Y^60)) c ω).direct n n' d)‖ ≤ H*V/Y^800 := by
  have hu : (k:ℝ) ≤ 2*U := by
    have hy := (le_self_pow₀ s.y1 (by decide : 1000 ≠ 0)).trans s.prices.uBig
    linarith only [hy,s.order,s.y0]
  have hX := s.x0
  have hy := s.y0
  have hh := s.h0
  have hv := s.v0
  have hc0 := s.fee.large
  have hx' := s.x
  apply ((s.fit hl hc hw hn hn' hb).direct_le hx he hd hs hg s.fee hu).trans
  apply le_trans _ (add_halves (H*V/Y^800)).le
  apply add_le_add
  · apply le_trans _ s.charges.direct1
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (card_band (by positivity)).trans
    rw [pow_succ]
    have h : 1 ≤ Y^100 := one_le_pow₀ s.y1
    nlinarith only [h,mul_le_mul_of_nonneg_left (show 3 ≤ Y by linarith only [s.y])
      (by positivity : 0 ≤ Y^100)]
  apply le_trans _ s.charges.direct2
  apply le_trans _ s.charges.decay
  have h1 : (modulus U:ℝ) ≤ X^5 := by
    unfold modulus
    push_cast
    rw [pow_succ X 4,mul_comm (X^4)]
    exact mul_le_mul (by linarith [s.xBig]) s.prices.uX (by positivity) hX.le
  have h2 : 48/Y^100 ≤ 1/Y := by
    rw [div_le_div_iff₀ (by positivity) hy,one_mul]
    exact (mul_le_mul_of_nonneg_right
      ((show (48:ℝ) ≤ 1000 by norm_num).trans s.y4) hy.le).trans
        ((pow_succ Y 4).symm.le.trans (pow_le_pow_right₀ s.y1 (by decide : 5 ≤ 100)))
  apply le_trans (b := X^14*(X^5*(X*Y*(1/Y)^k)))
  · apply mul_le_mul (s.volume hl hf c ω) _ (by positivity) (by positivity)
    gcongr
    · linarith [s.xBig]
    · exact s.small
  rw [show X^14*(X^5*(X*Y*(1/Y)^k)) = X^20 * Y * (1/Y)^k by ring]
  gcongr
  norm_num


lemma middle
    (hfe : ∀ f ∈ F, 0 < f) (ht : ∀ l ∈ L, (l.divisors.card:ℝ) ≤ Y)
    (hy : ∀ l ∈ L, ∀ l' ∈ L, ∀ f ∈ F, ∀ i ∈ band (2*J), ∀ j ∈ band (2*J), det l l' i j ≠ 0 →
      (((f:ℤ)*det l l' i j).natAbs.divisors.card:ℝ) ≤ Y) :
    ‖(actual P V J L F (modes (V*Y^60)) c ω).middle n n' H‖ ≤ H^2*V/Y^500 := by
  let g := actual P V J L F (modes (V*Y^60)) c ω
  have h : g.Shape := actual_shape s.p0 s.v0 s.j0 hl hc hw
  have hv := s.v0
  have hp := s.p0
  have hh := s.h0
  have hx0 := s.x0
  have hy0 := s.y0
  have hj := s.j0
  have hM : 1 ≤ V*Y^60 := one_le_mul_of_one_le_of_one_le s.v1 (one_le_pow₀ s.y1)
  have herr := middle_error (n := n) (n' := n') h (actual_mass hw) s.j1 rfl
    (s.dual_control hM) hfe ht (fun l h1 l' h2 i hi j hj' r hr =>
      s.ready_pair (hl _ h1) (hl _ h2) hr hi hj' hn hn') hy
  apply (middle_le h hh (by positivity) herr (fun _ hb => s.direct_le hl hc hw hn hn'
    hx he hd hs hf hg hb)).trans
  apply le_trans _ (add_halves (H^2*V/Y^500)).le
  apply add_le_add s.charges.mid1
  change (L.card:ℝ)^2*pairCost H P V J Y (1/X^100) ≤ _
  apply le_trans (b := (2*V)^2*pairCost H P V J Y (1/X^100))
  · apply mul_le_mul_of_nonneg_right _ (by unfold pairCost;positivity)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (s.set_count hl) _
  rw [pairCost,mul_add]
  linarith only [s.charges.mid2,s.charges.mid3]

omit hc hw hn' hx he hd hs hf hg hl in
lemma single {l f : ℕ} (h1 : V ≤ l ∧ (l:ℝ) ≤ 2*V) (hf' : 0 < f)
    (ht : ∀ r ∈ slab P, ((r*l).divisors.card:ℝ) ≤ Y)
    (hy : ∀ i ∈ band (2*J), i ≠ 0 → (((f:ℤ)*i).natAbs.divisors.card:ℝ) ≤ Y) :
    ‖Grid.single P J H l f n‖ ≤ H^2/(V*Y^500) := by
  apply (single_bound s.p0 s.j1 (Nat.cast_pos.mp (s.v0.trans_le h1.1)) hf' s.y0.le
    (s.dual_control (one_le_pow₀ (n := 60) s.y1))
    (fun _ hr => (s.mode_bounds h1 h1 hr).1) (fun _ hi _ hr => s.ready_axis h1 hr hi hn)
    ht hy).trans
  unfold axisCost
  linarith only [s.charges.ax1,s.charges.ax2,s.charges.ax3]

end Scales
end
end AdjacentPair.Long

end FileWalkReady
