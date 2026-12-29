import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B002
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

-- OAI.NumberTheory.RankCircuits.Bose.Jet
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open Polynomial

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

def Tight (v : AbsoluteValue K ℝ) (p : K[X]) := ∀ n, v (p.coeff n) ≤ 1

lemma small_sum (hv : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, v (f i) ≤ 1) : v (∑ i ∈ s, f i) ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  exact (hv.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

namespace Tight

variable {p q : K[X]}

lemma one : Tight v 1 := fun n => by simp [coeff_one]; split <;> simp

lemma var : Tight v X := fun n => by rw [coeff_X]; split <;> simp

lemma const {a : K} (ha : v a ≤ 1) : Tight v (C a) :=
  fun n => by rw [coeff_C]; split <;> simp [ha]

lemma neg (hp : Tight v p) : Tight v (-p) := fun n => by simpa using hp n

lemma add (hp : Tight v p) (hq : Tight v q) (hv : IsNonarchimedean v) :
    Tight v (p+q) := fun n => by
  rw [coeff_add]; exact (hv ..).trans (max_le (hp _) (hq _))

lemma mul (hp : Tight v p) (hq : Tight v q) (hv : IsNonarchimedean v) :
    Tight v (p*q) := fun n => by
  rw [coeff_mul]
  exact small_sum hv _ _ (fun _ _ => by
    rw [map_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (hp _) (v.nonneg _) (hq _))

lemma pow (hp : Tight v p) (hv : IsNonarchimedean v) (n : ℕ) :
    Tight v (p^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hp hv

lemma prod (hv : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → K[X])
    (h : ∀ i ∈ s, Tight v (f i)) : Tight v (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ h g => h.mul g hv) one h

end Tight

namespace Jet

def atPair : K[X] →ₐ[K] (Bool → K[X]) :=
  AlgHom.pi (fun b => aeval (if b then -(X+1) else X))

lemma atPair_X (b : Bool) :
    atPair (X : K[X]) b = if b then -(X+1) else X := by
  simp [atPair]

lemma atPair_X_tight (hv : IsNonarchimedean v) (b : Bool) :
    Tight v (atPair X b) := by
  rw [atPair_X]
  split
  · exact (Tight.var.add .one hv).neg
  · exact Tight.var

abbrev Slot := ℕ × Bool

def read (a : Slot) : (Bool → K[X]) →ₗ[K] K :=
  (lcoeff K a.1).comp (show (Bool → K[X]) →ₗ[K] K[X] from {
    toFun := fun f => f a.2, map_add' := fun _ _ => rfl,
    map_smul' := fun _ _ => rfl })

lemma read_apply (a : Slot) (f : Bool → K[X]) :
    read a f = (f a.2).coeff a.1 := rfl

def quad : K[X] := (X+1)*X

@[simp] lemma atPair_quad (b : Bool) : atPair (quad : K[X]) b = quad := by
  cases b <;> simp [quad,atPair_X]
  ring

lemma quad_tight (hv : IsNonarchimedean v) : Tight v quad :=
  (Tight.var.add .one hv).mul .var hv

lemma quad_monic : Monic (quad : K[X]) := (monic_X_add_C 1).mul monic_X

@[simp] lemma quad_deg : (quad : K[X]).natDegree = 2 := by
  have h : Monic (X+1 : K[X]) := monic_X_add_C 1
  have e : (X+1 : K[X]).natDegree = 1 := natDegree_X_add_C 1
  rw [quad,h.natDegree_mul monic_X,e,natDegree_X]

lemma coeff_mul_quad_pow (p : K[X]) (n e : ℕ) (h : e ≤ n) :
    (p * quad^n).coeff e = if e = n then p.coeff 0 else 0 := by
  rw [quad,mul_pow,← mul_assoc,coeff_mul_X_pow']
  rcases h.eq_or_lt with rfl | h
  · have c : ((X + 1 : K[X]) ^ e).coeff 0 = 1 := by
      change constantCoeff ((X + 1 : K[X]) ^ e) = _
      rw [map_pow]
      simp
    simp [c]
  · simp [h.not_ge,h.ne]

def color (b : Bool) : K[X] := if b then -X else X+1

def encode (a : Slot) : K[X] := color a.2 * quad^a.1

lemma encode_tight (hv : IsNonarchimedean v) (a) : Tight v (encode a) := by
  refine Tight.mul ?_ ((quad_tight hv).pow hv _) hv
  rw [color]
  split
  · exact Tight.var.neg
  · exact Tight.var.add .one hv

lemma encode_degree (a) : (encode a : K[X]).natDegree ≤ 2*a.1 + 1 := by
  have d : (color a.2 : K[X]).natDegree = 1 := by
    rw [color]
    split
    · simp
    · exact natDegree_X_add_C 1
  rw [encode]
  exact (natDegree_mul_le).trans (by rw [d,natDegree_pow,quad_deg]; omega)

lemma color_value (b c : Bool) :
    (atPair (color b : K[X]) c).coeff 0 = if b = c then 1 else 0 := by
  cases b <;> cases c <;> simp [color,atPair_X]

lemma prod_encode {ι : Type} [Fintype ι] (a : ι → Slot) (r : Slot)
    (h : r.1 ≤ ∑ i, (a i).1) :
    read r (atPair (∏ i, encode (a i))) =
      (if r.1 = ∑ i, (a i).1 then ∏ i, (if (a i).2 = r.2 then 1 else 0) else (0:K)) := by
  simp only [encode,read_apply,map_prod,map_mul,map_pow,
    Finset.prod_apply, Pi.mul_apply,Pi.pow_apply,atPair_quad]

  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, coeff_mul_quad_pow _ _ _ h,
    coeff_zero_prod]
  simp only [color_value]

def radix (n : ℕ) : K[X] := X^(n % 2) * quad^(n/2)

lemma radix_monic (n) : Monic (radix n : K[X]) :=
  (monic_X_pow _).mul (quad_monic.pow _)

lemma radix_degree (n) : (radix n : K[X]).natDegree = n := by
  rw [radix,(monic_X_pow _).natDegree_mul (quad_monic.pow _),natDegree_X_pow,
    natDegree_pow,quad_deg]
  omega

lemma radix_tight (hv : IsNonarchimedean v) (n) : Tight v (radix n) :=
  (Tight.var.pow hv _).mul ((quad_tight hv).pow hv _) hv

lemma pair_radix_tight (hv : IsNonarchimedean v) (n b) :
    Tight v (atPair (radix n) b) := by
  simp only [radix,map_mul,map_pow,Pi.mul_apply,Pi.pow_apply,atPair_quad]
  exact ((atPair_X_tight hv _).pow hv _).mul ((quad_tight hv).pow hv _) hv

lemma read_radix (r : Slot) (n) (h : r.1 < n/2) :
    read r (atPair (radix n : K[X])) = 0 := by
  rw [read_apply,radix,map_mul,map_pow _ quad,Pi.mul_apply,Pi.pow_apply,atPair_quad,
    coeff_mul_quad_pow _ _ _ h.le,ite_eq_right h.ne]

def spot (i : ℕ) : Slot := (i/2,decide (i % 2 = 1))

private def sign (i : ℕ) : K := if i % 2=1 then -1 else 1

private lemma pivotal {i n : ℕ} (h : i ≤ n) :
    sign i * read (spot i) (atPair (radix n : K[X])) = if i=n then 1 else 0 := by
  rw [read_apply,radix,map_mul,map_pow,map_pow,Pi.mul_apply,Pi.pow_apply,
    Pi.pow_apply,atPair_quad,coeff_mul_quad_pow _ _ (spot i).1 (Nat.div_le_div_right h)]
  simp only [atPair_X,sign,spot]
  rcases h.eq_or_lt with rfl | h
  · rcases (show i % 2=1 ∨ i % 2=0 by omega) with h|h <;> simp [h]
  · rw [ite_eq_right h.ne]
    by_cases e : i/2 = n/2
    · simp [e,show i % 2=0 by omega,show n % 2=1 by omega]
    · simp [e]

def reconstruct (d : ℕ) (w : ℕ → K) : (Bool → K[X]) →ₗ[K] K :=
  ∑ i ∈ Finset.range (d+1), w i • read (spot i)

private theorem fit (hv : IsNonarchimedean v) (d : ℕ) (lo) (hl : lo ≤ d+1) :
    ∃ w : ℕ → K, (∀ i, v (w i) ≤ 1) ∧
      ∀ n, lo ≤ n → n ≤ d →
        reconstruct d w (atPair (radix n)) = (radix n).coeff d := by
  induction hl using Nat.decreasingInduction with
  | self => exact ⟨fun _ => 0,by simp,by intros; omega⟩
  | of_succ lo hlo ih =>
    obtain ⟨w,hw,e⟩ := ih
    let b := (radix lo).coeff d - reconstruct d w (atPair (radix lo))
    have hb : v b ≤ 1 := by
      unfold b
      rw [sub_eq_add_neg]
      refine (hv ..).trans (max_le (radix_tight hv _ _) ?_)
      simp only [AbsoluteValue.map_neg,reconstruct,LinearMap.sum_apply,LinearMap.smul_apply,
        smul_eq_mul]
      exact small_sum hv _ _ (fun i _ => by
        rw [map_mul]
        exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (hw _) (v.nonneg _) (pair_radix_tight hv _ _ _))

    refine ⟨fun i => w i + if i=lo then b * sign lo else 0, fun i => ?_, ?_⟩
    · refine (hv ..).trans (max_le (hw _) ?_)
      split
      · rw [sign]; split <;> simpa
      · simp
    · intro n hn hd
      rw [reconstruct]
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_range,hlo, ite_true,LinearMap.add_apply,
        LinearMap.smul_apply,smul_eq_mul]
      change reconstruct d w _ + _ = _
      rw [mul_assoc,pivotal hn]
      rcases hn.eq_or_lt with eq | hn
      · subst n; simp [b]
      · simp [e n hn hd,hn.ne]

theorem reconstruction (hv : IsNonarchimedean v) (d : ℕ) :
    ∃ w : ℕ → K, (∀ i, v (w i) ≤ 1) ∧
      ∀ p : K[X], p.natDegree ≤ d → reconstruct d w (atPair p) = p.coeff d := by
  obtain ⟨w,hw,e⟩ := fit hv d 0 (by omega)
  suffices hall : ∀ n, n ≤ d+1 → ∀ p : K[X],
      (∀ i, n ≤ i → p.coeff i = 0) →
      reconstruct d w (atPair p) = p.coeff d by
    exact ⟨w,hw,fun p hp => hall _ le_rfl p (fun _ hi =>
      coeff_eq_zero_of_natDegree_lt (by omega))⟩
  intro n hn
  induction n with
  | zero =>
    intro p hp
    rw [show p = 0 by ext; simp [hp]]
    simp
  | succ n ih =>
    intro p hp
    have hz := ih (by omega) (p - p.coeff n • radix n) (fun i hi => by
      rw [coeff_sub,Polynomial.coeff_smul]
      rcases hi.eq_or_lt with rfl | hi
      · have hd : (radix n : K[X]).coeff n = 1 := by
          simpa only [radix_degree] using (radix_monic (K:=K) n).coeff_natDegree
        rw [hd,smul_eq_mul,mul_one,sub_self]
      · rw [hp i hi,coeff_eq_zero_of_natDegree_lt (p:=radix n) (by rwa [radix_degree]),
          smul_zero,sub_self])
    rw [map_sub,map_smul,map_sub,map_smul,coeff_sub,Polynomial.coeff_smul,
      e n (Nat.zero_le _) (by omega)] at hz
    exact sub_left_inj.mp hz

def pulse (a : Slot) : Bool → K[X] := fun b => if a.2 = b then X ^ a.1 else 0

lemma prod_pulse {ι : Type} [Fintype ι] (a : ι → Slot) (r : Slot) :
    read r (∏ i, pulse (a i)) =
      (if r.1 = ∑ i, (a i).1 then ∏ i, (if (a i).2 = r.2 then 1 else 0) else (0:K)) := by
  rw [read_apply, Finset.prod_apply]
  by_cases e : ∀ i, (a i).2 = r.2
  · simp [pulse,e,Finset.prod_pow_eq_pow_sum,coeff_X_pow]
  push Not at e
  obtain ⟨i,hi⟩ := e
  have hz : pulse (a i) r.2 = (0:K[X]) := by simp [pulse,hi]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,coeff_zero,
    Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
  simp

theorem decompose (f : Bool → K[X]) :
    ∃ s : Finset Slot, f = ∑ a ∈ s, read a f • pulse a := by
  obtain ⟨n,hn⟩ := (Set.finite_range fun b => (f b).natDegree).bddAbove
  refine ⟨(Finset.range (n+1)) ×ˢ Finset.univ, ?_⟩
  funext b
  rw [Finset.sum_apply,Finset.sum_product]
  simp [Pi.smul_apply,pulse,read_apply]

  simpa only [smul_eq_C_mul] using
    (f b).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hn ⟨b,rfl⟩))

lemma prod_radix_degree {ι : Type} [Fintype ι] (n : ι → ℕ) :
    (∏ i, radix (n i) : K[X]).natDegree = ∑ i, n i := by
  rw [natDegree_prod _ _ (fun _ _ => (radix_monic _).ne_zero)]
  simp [radix_degree]

lemma prod_radix_coeff {ι : Type} [Fintype ι] (n : ι → ℕ) {d} (h : ∑ i, n i ≤ d) :
    (∏ i, radix (n i) : K[X]).coeff d = if d = ∑ i, n i then 1 else 0 := by
  rw [← prod_radix_degree (K:=K)] at h ⊢
  rcases h.eq_or_lt with rfl | h
  · rw [ite_eq_left rfl]
    exact (monic_prod_of_monic _ _ (fun _ _ => radix_monic _)).coeff_natDegree
  · rw [ite_eq_right h.ne',coeff_eq_zero_of_natDegree_lt h]
end Jet
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.EllipticRank.ANG.Polyhedron
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Set
open scoped Classical
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

def PolyCone (s : Set A) :=
  ∃ T : Finset (A →L[ℝ] ℝ), ∀ x, x ∈ s ↔ ∀ f ∈ T, f x ≤ 0

namespace PolyCone

lemma half (f : A →L[ℝ] ℝ) : PolyCone {x | f x ≤ 0} :=
  ⟨{f}, by simp⟩

lemma inter {s t : Set A} (h : PolyCone s) (j : PolyCone t) :
    PolyCone (s ∩ t) := by
  obtain ⟨F,h⟩ := h
  obtain ⟨G,j⟩ := j
  exact ⟨F ∪ G, by simp [h,j,or_imp,forall_and]⟩

lemma preimage {s : Set A} (h : PolyCone s) (g : B →L[ℝ] A) :
    PolyCone (g ⁻¹' s) := by
  obtain ⟨F,h⟩ := h
  exact ⟨F.image (·.comp g), by simp [h]⟩

lemma sweep {s : Set A} (h : PolyCone s) (a : A) :
    PolyCone {x | ∃ t : ℝ, x + t • a ∈ s} := by
  obtain ⟨F,h⟩ := h
  let Z := F.filter fun f => f a = 0
  let n (f : A →L[ℝ] ℝ) := -(f a)⁻¹ • f
  let L := (F.filter fun f => f a < 0).image n
  let H := (F.filter fun f => 0 < f a).image n
  refine ⟨Z ∪ Finset.image₂ (· - ·) L H, fun x => ?_⟩
  have neg (t : ℝ) (f : A →L[ℝ] ℝ) (e : f a < 0) :
      f (x + t • a) ≤ 0 ↔ n f x ≤ t := by
    rw [map_add,map_smul]
    simp only [n,smul_apply,smul_eq_mul,neg_mul]
    rw [← mul_neg, ← div_eq_inv_mul, div_le_iff_of_neg e]
    constructor <;> intro hle <;> linarith only [hle]
  have pos (t : ℝ) (f : A →L[ℝ] ℝ) (e : 0 < f a) :
      f (x + t • a) ≤ 0 ↔ t ≤ n f x := by
    rw [map_add,map_smul]
    simp only [n,smul_apply,smul_eq_mul,neg_mul]
    rw [← mul_neg, le_inv_mul_iff₀ e]
    constructor <;> intro hle <;> linarith only [hle]
  constructor
  · rintro ⟨t,m⟩ r hr
    rw [h] at m
    rcases Finset.mem_union.mp hr with z | pair
    · obtain ⟨u,e⟩ := Finset.mem_filter.mp z
      simpa [e] using m _ u
    · obtain ⟨l,ml,g,mg,rfl⟩ := Finset.mem_image₂.mp pair
      simp only [L,H,Finset.mem_image,Finset.mem_filter] at ml mg
      obtain ⟨_,⟨p,hp⟩,rfl⟩ := ml
      obtain ⟨_,⟨q,hq⟩,rfl⟩ := mg
      rw [sub_apply]
      exact sub_nonpos.mpr (((neg t _ hp).mp (m _ p)).trans ((pos t _ hq).mp (m _ q)))
  · intro g
    obtain ⟨t,lo,hi⟩ : ∃ t, (∀ f ∈ L, f x ≤ t) ∧ ∀ f ∈ H, t ≤ f x := by
      rcases L.eq_empty_or_nonempty with e | m
      · obtain ⟨t,j⟩ := (H.image (· x)).bddBelow
        exact ⟨t, by simp [e], fun _ p => j (Finset.mem_image_of_mem _ p)⟩
      refine ⟨L.sup' m (· x), fun f p => Finset.le_sup' (f := (· x)) p, fun f p =>
        Finset.sup'_le _ _ fun r q => ?_⟩
      simpa using g (r-f) (Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨r,q,f,p,rfl⟩))
    refine ⟨t,(h _).mpr fun f m => ?_⟩
    rcases lt_trichotomy (f a) 0 with e|e|e
    · exact (neg t f e).mpr (lo _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨m,e⟩)))
    · simpa [e] using g f (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,e⟩))
    · exact (pos t f e).mpr (hi _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨m,e⟩)))

private lemma span {I : Type} {s : Set A} (h : PolyCone s) (a : I → A)
    (F : Finset I) :
    PolyCone {x | ∃ t : I → ℝ, x + ∑ i ∈ F, t i • a i ∈ s} := by
  induction F using Finset.induction with
  | empty => simpa
  | insert i F m ih =>
    convert ih.sweep (a i) using 1
    ext x
    simp only [mem_ofPred, Finset.sum_insert m, add_assoc]
    refine ⟨fun ⟨t,g⟩ => ⟨_,t,g⟩, fun ⟨v,t,g⟩ => ⟨Function.update t i v,?_⟩⟩
    rw [Function.update_self,
      Finset.sum_congr (g := fun i => t i • a i) rfl (fun j mj => by
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)])]
    exact g

lemma proj {s : Set (A × B)} (h : PolyCone s) [FiniteDimensional ℝ B] :
    PolyCone {x | ∃ y, (x,y) ∈ s} := by
  let b := Module.finBasis ℝ B
  convert (h.span (fun i => ((0 : A),b i)) Finset.univ).preimage
    (ContinuousLinearMap.inl ℝ A B) using 1
  ext x
  have eq (t : Fin (Module.finrank ℝ B) → ℝ) :
      (x,(0:B)) + ∑ i, t i • ((0:A), b i) = (x, ∑ i, t i • b i) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  simp only [mem_ofPred,mem_preimage,ContinuousLinearMap.inl_apply,eq]
  constructor
  · rintro ⟨y,m⟩
    exact ⟨b.repr y, by simpa only [b.sum_repr] using m⟩
  · rintro ⟨_,m⟩; exact ⟨_,m⟩

open Wind

lemma sector {ι : Type} [Fintype ι] (k : Sector ι) : PolyCone k.cone :=
  ⟨k.faces, fun _ => Sector.cone_faces⟩

end PolyCone
end OAI.NumberTheory.EllipticRank.ANG
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Wharf
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits

namespace Wharf
open Real

variable (d : Gate.Dial)

lemma bound : 0 < d.eps ∧ d.eps ≤ (d.n : ℝ)⁻¹^100 := by
  exact ⟨d.eps_pos,by
    have hn : 0 < (d.n:ℝ) := lt_of_lt_of_le (by norm_num) d.n_large
    have h := d.n_H.trans ((le_self_pow₀
      ((by norm_num : (1:ℝ) ≤ 1000000).trans d.H_large) (by decide : (10000:ℕ) ≠ 0)).trans d.H_s)
    exact d.eps_s.trans ((pow_le_pow_of_le_one d.s_pos.le (d.s_small.trans (by norm_num))
      (by decide : 100 ≤ (1000000:ℕ))).trans
      (pow_le_pow_left₀ d.s_pos.le ((le_inv_comm₀ d.s_pos hn).mpr h) _))⟩

lemma small : d.eps ≤ 1/4 := by
  have h : (4:ℝ) ≤ d.n := (by norm_num : (4:ℝ) ≤ 1000000).trans d.n_large
  have hn : 0 < (d.n:ℝ) := lt_of_lt_of_le (by norm_num) h
  rw [one_div]
  refine (bound d).2.trans ?_
  rw [inv_pow]
  exact (inv_le_inv₀ (pow_pos hn _) (by norm_num)).mpr
    (h.trans (le_self_pow₀ (by linarith) (by decide)))

lemma beat : (d.N*((d.n : ℝ)*d.N+1)) * d.eps ≤ 1 := by
  have h : (1:ℝ) ≤ d.n := (by norm_num : (1:ℝ) ≤ 1000000).trans d.n_large
  have hN : (1:ℝ) ≤ d.N := (by norm_num : (1:ℝ) ≤ 1000000).trans d.N_large
  have le := (le_self_pow₀ hN (by decide : (10000:ℕ) ≠ 0)).trans d.N_n
  have u : (d.n:ℝ) * d.N + 1 ≤ (d.n:ℝ)^3 := by
    have v := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ d.n by linarith only [d.n_large])
      (sq_nonneg (d.n:ℝ))
    linarith only [v,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg d.n),one_le_pow₀ h (n := 2)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left u (by positivity)) d.eps_pos.le)
  have hn := zero_lt_one.trans_le h
  apply (mul_le_mul_of_nonneg_left (bound d).2 (by positivity : 0 ≤ (d.N:ℝ)*d.n^3)).trans
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos hn _),one_mul]
  exact (mul_le_mul_of_nonneg_right le (pow_nonneg hn.le 3)).trans
    (by rw [← pow_succ']; exact pow_le_pow_right₀ h (by decide))

lemma room : d.N + 7 + (d.N:ℝ)^2 + d.n * (d.N * (d.N * (2*(d.N:ℝ)⁻¹^100))) ≤
    d.n * (d.N:ℝ)⁻¹^10 := by
  have h : (1:ℝ) ≤ d.N := (by norm_num : (1:ℝ) ≤ 1000000).trans d.N_large
  have hn := zero_lt_one.trans_le h
  have a : d.N + 7 + (d.N:ℝ)^2 ≤ (d.N:ℝ)^3 := by
    have t := mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ d.N by linarith only [d.N_large])
      (sq_nonneg (d.N:ℝ))
    linarith only [t,d.N_large,le_self_pow₀ h (by decide : (2:ℕ) ≠ 0)]
  have b : (d.N:ℝ)^3 ≤ d.n * (d.N:ℝ)⁻¹^10 / 2 := by
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by norm_num),le_div_iff₀ (pow_pos hn _)]
    have q : (d.N:ℝ)^14 ≤ d.n := (pow_le_pow_right₀ h (by decide : 14 ≤ (10000:ℕ))).trans d.N_n
    exact le_trans (by
      convert mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ d.N by linarith only [d.N_large])
        (pow_pos hn 13).le using 1 <;> ring) q
  apply (add_le_add (a.trans b)
    (show _ ≤ d.n * (d.N:ℝ)⁻¹^10 / 2 from ?_)).trans_eq
  · ring
  · rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [inv_pow,inv_pow]
    field_simp
    have g : (4:ℝ) ≤ d.N := by linarith only [d.N_large]
    convert g.trans (le_self_pow₀ h (by decide : (88:ℕ) ≠ 0)) using 1 <;> ring

lemma wage : 100 * exp (-((d.N:ℝ)^2)) ≤
    d.eps^2 / (1+d.eps^2) * d.eps^101 := by
  have a : 200 * log d.eps⁻¹ ≤ (d.N:ℝ)^2 := by
    have u : log d.eps⁻¹ ≤ d.N := by
      rcases le_total (log d.eps⁻¹) 1 with h|h
      · exact h.trans ((by norm_num : (1:ℝ) ≤ 1000000).trans d.N_large)
      exact (le_self_pow₀ h (by decide : (10000:ℕ) ≠ 0)).trans d.eps_N
    rw [sq]
    exact (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 200)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [d.N_large]) (Nat.cast_nonneg d.N))
  have b : exp (-((d.N:ℝ)^2)) ≤ d.eps^200 := by
    rw [log_inv] at a
    calc
      _ ≤ exp ((200:ℕ) * log d.eps) := exp_le_exp.mpr (by push_cast; linarith only [a])
      _ = _ := by rw [exp_nat_mul,exp_log d.eps_pos]
  have h : d.eps ≤ 1 := (small d).trans (by norm_num)
  have v : d.eps^97 ≤ 1/256 :=
    (pow_le_pow_of_le_one d.eps_pos.le h (by decide : 4 ≤ (97:ℕ))).trans
      ((pow_le_pow_left₀ d.eps_pos.le (small d) 4).trans (by norm_num))
  have q := pow_le_pow_of_le_one d.eps_pos.le h (by decide : 0 ≤ (2:ℕ))
  rw [pow_zero] at q
  rw [div_mul_eq_mul_div,← pow_add,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b
    (by norm_num : (0:ℝ) ≤ 100)) (by positivity : 0 ≤ 1+d.eps^2)).trans ?_
  have he := d.eps_pos
  have k := mul_le_mul v (show 1+d.eps^2 ≤ 2 by linarith) (by positivity) (by norm_num)
  calc
    _ = d.eps^(2+101) * (100*(d.eps^97*(1+d.eps^2))) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith only [k])

end Wharf

end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Apex.ACT.Cert
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind

structure Problem (ι : Type) [Fintype ι] where
  X : Type
  Y : Type
  Z : Type
  [xfin : Finite X]
  [yfin : Finite Y]
  [zfin : Finite Z]
  sx : X → Sector ι
  sy : Y → Sector ι
  sz : Z → Sector ι
  edge : X → Y → Z → Prop

instance cabLaunchInst0235x1 : (fun {t : Sort _} (_ : t) => t) (@Problem.xfin) := @Problem.xfin
instance cabLaunchInst0235x2 : (fun {t : Sort _} (_ : t) => t) (@Problem.yfin) := @Problem.yfin
instance cabLaunchInst0235x3 : (fun {t : Sort _} (_ : t) => t) (@Problem.zfin) := @Problem.zfin

variable {ι : Type} [Fintype ι]

def Problem.Range (A : Problem ι) (a b : ℝ) : Prop :=
  ∀ x y z, A.edge x y z →
  ∀ p ∈ (A.sx x).cone, ∀ q ∈ (A.sy y).cone,
    p + q ∈ (A.sz z).cone → (p + q) none = 1 → q none ∈ Set.Icc a b

structure Grouping (A : Problem ι) where
  X : Type
  Y : Type
  Z : Type
  gx : A.X → X
  gy : A.Y → Y
  gz : A.Z → Z
  E : X → Y → Z → Prop
  [xfin : Finite X]
  [yfin : Finite Y]
  [zfin : Finite Z]

instance cabLaunchInst0235x4 : (fun {t : Sort _} (_ : t) => t) (@Grouping.xfin) := @Grouping.xfin
instance cabLaunchInst0235x5 : (fun {t : Sort _} (_ : t) => t) (@Grouping.yfin) := @Grouping.yfin
instance cabLaunchInst0235x6 : (fun {t : Sort _} (_ : t) => t) (@Grouping.zfin) := @Grouping.zfin

variable {A : Problem ι}

def Grouping.Valid (G : Grouping A) : Prop :=
  ∀ x y z, A.edge x y z ↔ G.E (G.gx x) (G.gy y) (G.gz z)

def Grouping.CoverX (G : Grouping A) (g : G.X) (p : Mom ι) :=
  ∃ x, G.gx x = g ∧ p ∈ (A.sx x).cone

def Grouping.CoverY (G : Grouping A) (g : G.Y) (p : Mom ι) :=
  ∃ y, G.gy y = g ∧ p ∈ (A.sy y).cone

def Grouping.CoverZ (G : Grouping A) (g : G.Z) (p : Mom ι) :=
  ∃ z, G.gz z = g ∧ p ∈ (A.sz z).cone

namespace ACT

structure Spec (ι : Type) where
  q : ℝ
  h : ℝ
  δ : ℝ
  P : ℝ
  axes : Finset (Option ι)

structure Spec.Valid (s : Spec ι) : Prop where
  q_pos : 0 < s.q
  q_le : s.q ≤ 1 / 10^6
  h_pos : 0 < s.h
  h_le : s.h ≤ s.q
  δ_pos : 0 < s.δ
  δ_le : s.δ ≤ s.q * s.h
  P_ge : 1 / s.q ≤ s.P
  axes_card : s.axes.card ≤ 12
  axes_none : none ∈ s.axes

def box (c w : Mom ι) : Set (Mom ι) := {p | ∀ k, |p k - c k| ≤ w k / 2}

structure Block (G : Grouping A) where
  I : Type
  R : Type
  J : Type
  [ifin : Finite I]
  [rfin : Finite R]
  [jfin : Finite J]
  x : I → J → G.X
  y : R → I → G.Y
  z : R → J → G.Z
  t : ℝ
  C : J → Mom ι
  D : Mom ι
  w : Mom ι
  Rx : ℝ
  Ry : ℝ
  χ : Face ι
  fx : I → J → Mom ι → ℝ
  fy : R → I → Mom ι → ℝ
  fz : R → J → Mom ι → ℝ

instance cabLaunchInst0235x7 : (fun {t : Sort _} (_ : t) => t) (@Block.ifin) := @Block.ifin
instance cabLaunchInst0235x8 : (fun {t : Sort _} (_ : t) => t) (@Block.rfin) := @Block.rfin
instance cabLaunchInst0235x9 : (fun {t : Sort _} (_ : t) => t) (@Block.jfin) := @Block.jfin

namespace Block

variable {G : Grouping A} (B : Block G)

def wz (s : Spec ι) (k : Option ι) : ℝ :=
  if k ∈ s.axes then B.w k else (1+B.t) * B.w k

def wy (s : Spec ι) (k : Option ι) : ℝ :=
  if k ∈ s.axes then 6 * B.w k / s.P else B.t * B.w k

def bx (j : B.J) := box (B.C j) B.w
def by' (s : Spec ι) := box B.D (B.wy s)
def bz (s : Spec ι) (j : B.J) := box (B.C j + B.D) (B.wz s)

def claim : ℝ := Nat.card B.I * (Nat.card B.J : ℝ) * dens ι B.Rx * ∏ k : ι, B.w (some k)

structure Valid (s : Spec ι) (M : ℝ) : Prop where
  match_edge (i r j) : G.E (B.x i j) (B.y r i) (B.z r j)
  t_pos : 0 < B.t
  t_le : B.t ≤ s.P
  w_pos (k) : 0 < B.w k
  C_none (j) : B.C j none = 1
  D_none : B.D none = s.δ
  w_none : B.w none = s.h
  Rx_pos : 0 < B.Rx
  Ry_pos : 0 < B.Ry
  radius_x : ∀ j, ∀ p ∈ B.bx j, radius p ≤ B.Rx
  radius_y : ∀ p ∈ B.by' s, radius p ≤ B.Ry
  χ_y : ∀ p ∈ B.by' s, |B.χ p - 1| ≤ s.h / 8
  vert_y : ∀ p ∈ B.by' s, |p none - s.δ| ≤ s.q * s.δ
  cover_x : ∀ i j, ∀ p ∈ B.bx j, G.CoverX (B.x i j) p
  cover_y : ∀ r i, ∀ p ∈ B.by' s, G.CoverY (B.y r i) p
  cover_z : ∀ r j, ∀ p ∈ B.bz s j, G.CoverZ (B.z r j) p
  cols : s.P ^ 200 * Nat.card B.J * M ≤ Nat.card B.I
  rows : Nonempty B.J →
    (1 - s.q) * Nat.card B.I * (1+B.t)^s.axes.card *
      (1 + (B.Ry/B.Rx)^(dim ι+1) / B.t^dim ι) ≤ Nat.card B.R
  fx_cont (i j) : Continuous (B.fx i j)
  fy_cont (r i) : Continuous (B.fy r i)
  fz_cont (r j) : Continuous (B.fz r j)
  score_eq : ∀ i r j, ∀ p ∈ B.bx j, ∀ q ∈ B.by' s, p + q ∈ B.bz s j →
    B.fx i j p + B.fy r i q = B.fz r j (p+q)

end Block

structure Cert (A : Problem ι) where
  G : Grouping A
  s : Spec ι
  Key : Type
  [finite_key : Finite Key]
  B : Key → Block G

instance cabLaunchInst0235x10 : (fun {t : Sort _} (_ : t) => t) (@Cert.finite_key) := @Cert.finite_key

namespace Cert
variable (T : Cert A)

def claim : ℝ :=
  (1 - 10^4 * T.s.q) * Real.log 2 * ∑ᶠ k, (T.B k).claim

structure Valid (M : ℝ) : Prop where
  range : A.Range ((1 - T.s.q) * T.s.δ) ((1 + T.s.q) * T.s.δ)
  spec : T.s.Valid
  grouping : T.G.Valid
  block : ∀ k, (T.B k).Valid T.s M
  chi : ∀ a b c i j r i' r' j',
    T.G.E ((T.B a).x i j) ((T.B b).y r i') ((T.B c).z r' j') →
      (T.B a).χ = (T.B c).χ ∧ (T.B b).χ = (T.B c).χ
  select : ∀ a b c i j r i' r' j',
    T.G.E ((T.B a).x i j) ((T.B b).y r i') ((T.B c).z r' j') →
    ∀ p ∈ (T.B a).bx j, ∀ q ∈ (T.B b).by' T.s, p+q ∈ (T.B c).bz T.s j' →
    (T.B a).fx i j p + (T.B b).fy r i' q ≤ (T.B c).fz r' j' (p+q) →
      a = c ∧ b = c ∧ HEq i i' ∧ HEq r r' ∧ HEq j j'

end Cert

def Activates (A : Problem ι) (M claim : ℝ) : Prop :=
  ∃ T : Cert A, T.Valid M ∧ claim ≤ T.claim

end ACT
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Burke.Flag
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial Matrix

open Burke Route

namespace Fleet

def priority (F : Fleet) : F.Slot → ℤ
  | ⟨_,.inl (i,j)⟩ => cx i j
  | ⟨_,.inr (k,i)⟩ => cy k i

def weight (F : Fleet) : Weight F.Slot :=
  Finsupp.liftAddHom (fun s =>
    ⟨⟨fun n => n * F.priority s, by simp⟩,fun _ _ => by simp [add_mul]⟩)

lemma weight_one {F : Fleet} (s : F.Slot) :
    F.weight (Finsupp.single s 1) = F.priority s := by simp [weight]

variable (F : Fleet)
variable (K : Type) [CommRing K]

def quad (e : F.Entry) : MvPolynomial F.Slot K :=
  ∑ i, X (F.x e.1 i e.2.2) * X (F.y e.1 e.2.1 i)

end Fleet

namespace Flag

variable {F : Fleet} (k : F.I) (r : Route (F.c k).l (F.c k).m (F.c k).n)

def xw (i : r.Node) (a : (F.c k).Col) : F.Slot →₀ ℕ :=
  if h : r.Mark i then Finsupp.single (F.x k a (lane h)) 1 else 0

def yw (j : r.Node) (a : (F.c k).Col) : F.Slot →₀ ℕ :=
  Finsupp.single (F.y k (r.row j) a) 1

def tracks (f : r.Node → (F.c k).Col) (p : Equiv.Perm r.Node) :=
  ∑ i, (xw k r i (f i) + yw k r (p i) (f i))

theorem charge (f : r.Node → (F.c k).Col) (p : Equiv.Perm r.Node) :
    F.weight (tracks k r f p) = r.charge f p := by
  rw [tracks,map_sum,Route.charge]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_add,yw,Fleet.weight_one]
  congr 1
  rw [xw,cx']
  split
  · rw [Fleet.weight_one]; rfl
  · rw [map_zero]

def path := tracks k r Subtype.val 1

variable (K : Type) [CommRing K]

def mat : Matrix r.Node r.Node (MvPolynomial F.Slot K) :=
  of fun j i => if h : r.Mark i then
    F.quad K ⟨k, r.row j, lane h⟩ else X (F.y k (r.row j) i)

def factor (i : r.Node) (a : (F.c k).Col) : MvPolynomial F.Slot K :=
  if h : r.Mark i then X (F.x k a (lane h)) else if a = i then 1 else 0

def sel (f : r.Node → (F.c k).Col) : Matrix r.Node r.Node (MvPolynomial F.Slot K) :=
  of fun j i => factor k r K i (f i) * X (F.y k (r.row j) (f i))

theorem det_sum : (mat k r K).det = ∑ f, (sel k r K f).det := by
  have mult j i : mat k r K j i =
      ∑ a, factor k r K i a * X (F.y k (r.row j) a) := by
    by_cases h : r.Mark i
    · simp [mat,factor,h,Fleet.quad]
    · simp [mat,factor,h]
  simp_rw [det_apply',mult,Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]; rfl

def Good (f : r.Node → (F.c k).Col) :=
  Function.Injective f ∧ ∀ i, ¬ r.Mark i → f i = i

theorem det_zero {f : r.Node → (F.c k).Col} (h : ¬ Good k r f) :
    (sel k r K f).det = 0 := by
  refine (Matrix.det_mul_row (fun i => factor k r K i (f i))
    (of fun j i => X (F.y k (r.row j) (f i)))).trans ?_
  by_cases inj : Function.Injective f
  · have : ¬ ∀ i, ¬ r.Mark i → f i = i := fun rule => h ⟨inj,rule⟩
    push Not at this
    obtain ⟨i,hm,ne⟩ := this
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [factor,dite_eq_right hm, ite_eq_right ne])) _
  · obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp inj
    exact mul_eq_zero_of_right _ (det_zero_of_column_eq ne fun _ => by simp [e])

theorem term_lead {f : r.Node → (F.c k).Col} (h : Good k r f) (p : Equiv.Perm r.Node) :
    Lead F.weight (∏ i, sel k r K f (p i) i) (tracks k r f p) := by
  refine Lead.prod _ (fun i _ => ?_)
  rw [sel,of_apply]
  apply Lead.mul _ (Lead.mon _ _)
  rw [factor,xw]
  split
  · exact Lead.mon _ _
  · rw [ite_eq_left (h.2 i ‹_›)]
    exact Lead.mon _ _

theorem coeff_edge (b : F.Slot →₀ ℕ) (low : F.weight b ≤ F.weight (path k r)) :
    (mat k r K).det.coeff b = (monomial (path k r) 1).coeff b := by
  have off (f : r.Node → (F.c k).Col) (h : Good k r f) (p : Equiv.Perm r.Node)
      (ne : ¬ (f = Subtype.val ∧ p = 1)) :
      ((Equiv.Perm.sign p : ℤ) • ∏ i, sel k r K f (p i) i).coeff b = 0 := by
    rw [coeff_smul]
    apply smul_eq_zero_of_right
    by_contra nz
    have cheap := ((term_lead k r K h p).lower nz).trans low
    rw [charge,path,charge] at cheap
    exact ne (r.priority f p h.1 h.2 cheap)
  rw [det_sum,coeff_sum,Finset.sum_eq_single_of_mem Subtype.val (Finset.mem_univ _)]
  · have good : Good k r Subtype.val := ⟨Subtype.val_injective,fun _ _ => rfl⟩
    rw [det_apply,coeff_sum,Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _),map_one,one_smul]
    · exact (term_lead k r K good 1).coeff_match low
    · exact fun p _ ne => off _ good p (fun h => ne h.2)
  · intro f _ ne
    by_cases h : Good k r f
    · rw [det_apply,coeff_sum]
      exact Finset.sum_eq_zero fun p _ => off f h p (fun e => ne e.1)
    · rw [det_zero k r K h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

theorem lead : Lead F.weight (mat k r K).det (path k r) where
  one := (coeff_edge k r K _ le_rfl).trans (by simp [coeff_monomial])
  vanish b ne low := (coeff_edge k r K b low).trans (by simp [coeff_monomial,ne.symm])

end Flag
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Burke.Single
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Die Finset

variable {I J : Type} [Fintype I] [Fintype J] {A : I → ℝ} {f : (I → ℕ) → ℝ}
variable {x : J → I} {y : I}

theorem single (h : ∀ i, 0 ≤ A i) (inj : Function.Injective x) (ne : ∀ j, x j ≠ y)
    (pay : ∀ z : I → ℕ, (∑ j, z (x j)) ≤ z y → (∑ j, (z (x j):ℝ)) ≤ f z)
    (nn : ∀ z, 0 ≤ f z)
    {a : ℝ} (hf : (iid A).Mean f a) :
    let M := ∑ j, A (x j)
    M * (1 - (2*M+1)/(A y+1)) ≤ a := by
  intro M
  let n (z : I → ℕ) := ∑ j, z (x j)
  let ship (z : I → ℕ) (i : I) := z i + if i=y then n z else 0
  have ship_n z : n (ship z) = n z := by simp [n,ship,ne]
  have hi : Function.Injective ship := by
    intro z w e
    have g := congrArg n e
    simp only [ship_n] at g
    funext i
    exact Nat.add_right_cancel (show z i + (if i=y then n z else 0) = _
      from by rw [g]; simpa [ship,g] using congrFun e i)
  have hy := h y
  have wage (z) : (iid A).w z * ((n z:ℝ) - (A y+1)⁻¹ * (n z:ℝ)^2)
      ≤ (iid A).w (ship z) * f (ship z) := by
    have py : (n z:ℝ) ≤ f (ship z) := by
      rw [←ship_n z]
      unfold n; rw [Nat.cast_sum]
      apply pay
      change n (ship z) ≤ _
      rw [ship_n]
      simp [ship]
    rw [show (iid A).w (ship z) = (iid A).w z * ratio (A y)^n z by
      simp only [iid,Die.pi,geom,Function.comp_apply,ship,pow_add,←mul_assoc]
      rw [prod_mul_distrib]
      simp [apply_ite]]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (?_ : _ ≤ _) ((iid A).nn z)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left py (pow_nonneg (ratio_nonneg _) _))
    rw [show ratio (A y) = 1 + -(A y+1)⁻¹ by rw [ratio, max_eq_left hy]; field_simp <;> ring]
    nlinarith only [mul_le_mul_of_nonneg_right
      (one_add_mul_le_pow (show -2 ≤ -(A y+1)⁻¹ by
        have hi : (A y+1)⁻¹ ≤ 1 := by
          rw [← one_div]
          exact (div_le_one (by positivity)).mpr (by linarith)
        linarith) (n z)) (Nat.cast_nonneg (n z))]
  let V := ∑ j, A (x j)*(A (x j)+1)
  have m1 : (iid A).Mean (fun z => (n z:ℝ)) M := by simpa [M,n] using iid_first h x
  have m2 : (iid A).Mean (fun z => (n z:ℝ)^2) (V+M^2) := by
    convert! ((iid_second h inj).add (m1.scale (2*M))).sub (mean_const _ (M^2)) using 1
    · ext; simp only [n,M,Nat.cast_sum]; ring
    · unfold V; ring
  have vv : V ≤ M*(M+1) := by
    calc
      _ ≤ ∑ j, A (x j)*(M+1) := by
        apply sum_le_sum; intro j hj
        exact mul_le_mul_of_nonneg_left
          (by gcongr; exact single_le_sum (fun _ _ => h _) hj) (h _)
      _ = _ := by rw [← sum_mul]
  refine le_trans (b := M - (A y+1)⁻¹ * (V+M^2)) ?_ ?_
  · rw [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left vv (show 0 ≤ (A y+1)⁻¹ by positivity)]
  apply hasSum_le_of_sum_le (m1.sub (m2.scale _))
  intro s
  refine (sum_le_sum (fun z _ => wage z)).trans ?_
  simpa only [sum_map] using! sum_le_hasSum (s.map ⟨_,hi⟩)
    (fun z _ => mul_nonneg ((iid A).nn z) (nn z)) hf

end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Burke.Survey
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Burke Finset

variable {σ I : Type} [Fintype I]

namespace Parts

theorem add_count {d k : ℕ} (i : I) (h : k ≤ d) :
    Fintype.card (Parts I (d-k)) ≤ #{p : Parts I d | k ≤ p i} := by
  let f (p : Parts I (d-k)) : Parts I d :=
    ⟨fun j => p j + if i=j then k else 0, by simp [sum_add_distrib,p.total,h]⟩
  have hi : Function.Injective f := by
    intro p q e
    apply Parts.ext; funext j
    exact add_right_cancel (congrArg (fun a : Parts I d => a j) e)
  rw [←card_univ, ← card_image_of_injective _ hi]
  apply card_le_card
  intro p hp
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  simp [f]

variable [Nonempty I]

theorem ratio_le {a : ℝ} {d : ℕ} (ha : 0 ≤ a) (hd : Fintype.card I * a ≤ d+1) :
    Burke.ratio a * Fintype.card (Parts I (d+1)) ≤ (Fintype.card (Parts I d) : ℝ) := by
  let N := Fintype.card I
  have hn : 0 < N := Fintype.card_pos
  have e : (d+1)*Fintype.card (Parts I (d+1)) = (N+d)*Fintype.card (Parts I d) := by
    rw [card,card]
    change (d+1)*(N+(d+1)-1).choose _ = _
    have h := Nat.add_one_mul_choose_eq (N+d-1) d
    rw [show N+d-1+1 = N+d by omega] at h
    simpa [←add_assoc,mul_comm,N] using h.symm
  have r : ratio a ≤ (d+1)/(N+d:ℝ) := by
    rw [ratio,max_eq_left ha, div_le_div_iff₀ (by positivity) (by positivity)]
    unfold N
    linarith only [hd,ha]
  refine (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
  exact_mod_cast e.le

theorem pow_card {a : ℝ} (ha : 0 ≤ a) (k : ℕ) {d : ℕ}
    (hd : Fintype.card I * a + k ≤ d) :
    ratio a ^ k * Fintype.card (Parts I d) ≤ (Fintype.card (Parts I (d-k)) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have lt : k < d := by
      suffices (k:ℝ)+1 ≤ d by exact_mod_cast this
      push_cast at hd
      linarith only [hd, mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) ha]
    rw [pow_succ',mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (by push_cast at hd; linarith only [hd])) (ratio_nonneg a)).trans ?_
    rw [show d-k = d-(k+1)+1 by omega]
    exact ratio_le ha (by rw [Nat.cast_sub lt]; push_cast at *; linarith only [hd])

theorem geom_le (i : I) {a : ℝ} {k d : ℕ} (s : Finset ℕ) (ha : 0 ≤ a)
    (hd : Fintype.card I * a + k ≤ d) :
    (∑ n ∈ s with k ≤ n, (geom a).w n) ≤
      ∑ p : Parts I d with k ≤ p i, (Fintype.card (Parts I d) : ℝ)⁻¹ := by
  have h : (∑ n ∈ s with k ≤ n, (geom a).w n) ≤ ratio a ^ k := by
    simpa [sum_filter] using sum_le_hasSum s
      (fun n _ => mul_nonneg ((geom a).nn n)
        (by split <;> norm_num : 0 ≤ if k ≤ n then (1:ℝ) else 0))
      (geom_tail a k)
  rw [sum_const,nsmul_eq_mul,←div_eq_mul_inv]
  apply h.trans
  rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact (pow_card ha k hd).trans (Nat.cast_le.mpr (add_count i (by exact_mod_cast (show (k:ℝ) ≤ d by linarith only [hd, mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) ha]))))

end Parts

variable [Fintype σ]

open Filter
open scoped Topology

theorem survey {A : σ → ℝ} (nn : ∀ s, 0 ≤ A s) (f : (σ → ℕ) → ℝ)
    (mono : Monotone f) (fn : ∀ z, 0 ≤ f z)
    {a b : ℝ} (h : (iid A).Mean f a) (lt : b < a) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J] (i : J) (D : σ → ℕ),
      (∀ s, Fintype.card J * A s + N ≤ D s) →
      b ≤ (∑ m : Reg J D, f (m.copy i)) / Fintype.card (Reg J D) := by
  have hh : Tendsto (fun t : Finset _ => ∑ z ∈ t, (iid A).w z * f z)
      atTop (𝓝 a) := h
  obtain ⟨t, ht⟩ := (hh.eventually (eventually_gt_nhds lt)).exists
  let N := t.sup fun z => univ.sup z
  refine ⟨N, fun J _ i D hd => ?_⟩
  have : Nonempty J := ⟨i⟩
  have hdraw := Draw.dominate
    (Y := fun s => Parts J (D s))
    (fun _ p => p i) (fun s => (geom (A s)).w) (fun s => (geom (A s)).nn)
    (fun s _ => (Fintype.card (Parts J (D s)):ℝ)⁻¹) (fun _ _ => by positivity)
    f mono fn (fun _ => range (N+1))
    (fun s k hk => Parts.geom_le i _ (nn s) <| by linarith only [hd s, show (k:ℝ) ≤ N by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)])
    (t := t) (fun z hz s => mem_range.mpr <| Nat.lt_succ_of_le <|
      (le_sup (f := z) (mem_univ s)).trans (le_sup (f := fun z => univ.sup z) hz))
  refine (ht.le.trans hdraw).trans ?_
  rw [←mul_sum,div_eq_inv_mul]
  simp [Reg,Fintype.card_pi]
  exact le_rfl

end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Burke.Turn
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Die Finset

variable {I : Type} [Fintype I] {A : I → ℝ}

abbrev State (I : Type) := I → ℕ

def Stable (A : I → ℝ) (f : State I → State I) :=
  Function.Bijective f ∧ ∀ z, (iid A).w (f z) = (iid A).w z

theorem Stable.id (A : I → ℝ) : Stable A id :=
  ⟨Function.bijective_id,fun _ => rfl⟩

theorem Stable.comp {f g} (hf : Stable A f) (hg : Stable A g) : Stable A (f ∘ g) :=
  ⟨hf.1.comp hg.1,fun _ => (hf.2 _).trans (hg.2 _)⟩

theorem Stable.mean {f} (h : Stable A f) {v : State I → ℝ} {a : ℝ}
    (hv : (iid A).Mean v a) : (iid A).Mean (fun z => v (f z)) a :=
  Die.pull (Equiv.ofBijective f h.1) (fun z => (h.2 z).symm) hv

section
variable {I : Type} (i j k : I)

def turn (z : State I) (t : I) : ℕ :=
  if t=i ∨ t=j then z t - min (z i) (z j) + z k
  else if t=k then min (z i) (z j) else z t

end

theorem stable_turn {i j k : I} (h : ratio (A k) = ratio (A i) * ratio (A j))
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) : Stable A (turn i j k) := by
  constructor
  · apply Function.Involutive.bijective
    intro z
    ext t
    simp only [turn,b.symm,c.symm]
    by_cases e : t=i
    · rw [e]; simp; omega
    by_cases e' : t=j
    · rw [e']; simp; omega
    simp [e,e']
    split <;> subst_vars <;> omega
  intro z
  simp only [iid,Die.pi,Function.comp_apply, geom, prod_mul_distrib]
  congr 1
  let s : Finset I := {i,j,k}
  rw [←prod_mul_prod_compl s, ← prod_mul_prod_compl s (fun t => ratio (A t)^z t)]
  congr 1
  · simp only [s,prod_insert (show i ∉ ({j,k} : Finset I) by simp [a,b]),
      prod_insert (show j ∉ ({k} : Finset I) by simp [c]),prod_singleton,h,mul_pow]
    have ei : turn i j k z i + turn i j k z k = z i + z k := by
      simp [turn,b.symm,c.symm]; omega
    have ej : turn i j k z j + turn i j k z k = z j + z k := by
      simp [turn,b.symm,c.symm]; omega
    calc
      _ = ratio (A i) ^ (turn i j k z i + turn i j k z k) *
          ratio (A j) ^ (turn i j k z j + turn i j k z k) := by ring
      _ = _ := by rw [ei,ej]; ring
  · refine prod_congr rfl fun t ht => ?_
    simp [s] at ht
    simp [turn,ht]

end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Loss
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Reg

open Real Finset OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData Filter

variable {K : Type} [Field K] [CharZero K]
  (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (k : ℝ) (hk : 0 ≤ k)

private def charge (n : ℕ) := - k * log (v (n : K))

private lemma charge_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    charge v k (m*n) = charge v k m + charge v k n := by
  unfold charge
  rw [Nat.cast_mul, map_mul,
    log_mul (v.pos (Nat.cast_ne_zero.mpr hm.ne')).ne' (v.pos (Nat.cast_ne_zero.mpr hn.ne')).ne',
    mul_add]

private lemma charge_prod {I : Type} (u : Finset I) (f : I → ℕ) (hf : ∀ i, 0 < f i) :
    charge v k (∏ i ∈ u, f i) = ∑ i ∈ u, charge v k (f i) := by
  induction u using Finset.cons_induction with
  | empty => simp [charge]
  | cons i u _ ih =>
    rw [prod_cons, charge_mul _ _ (hf i) (prod_pos (fun _ _ => hf _)), ih, sum_cons]

private lemma small_mul {ε : ℝ} (hε : 0 < ε) (C : ℝ) : ∃ δ : ℝ, 0 < δ ∧ C * δ ≤ ε :=
  ⟨ε / (|C|+1), by positivity,
    (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
        (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))⟩

include hv hk

omit [CharZero K] in
private lemma slope {ε : ℝ} (hε : 0 < ε) :
    ∃ a B : ℝ, ∀ n : ℕ, 0 ≤ a*n - charge v k n.factorial ∧
      a*n - charge v k n.factorial ≤ ε*n + B := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ v p < 1
  · obtain ⟨p, hp, low⟩ := h
    have : Fact p.Prime := ⟨hp⟩
    let C := charge v k p
    have c : 0 ≤ C := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hk)
      (log_nonpos (v.nonneg _) low.le)
    obtain ⟨δ, pos, le⟩ := small_mul hε C
    refine ⟨C / (p-1), C * (2/δ), fun n => ?_⟩
    rw [show C / (p-1) * n - charge v k n.factorial = C * defect p n by
      unfold defect C charge
      rw [av_natCast hv low n.factorial_ne_zero, log_pow]
      ring]
    refine ⟨mul_nonneg c (defect_nonneg _), (mul_le_mul_of_nonneg_left (defect_le δ pos n) c).trans ?_⟩
    rw [mul_add, ← mul_assoc]
    gcongr

  · push Not at h
    refine ⟨0, 0, fun n => ?_⟩
    have u : v n.factorial = 1 := by
      rw [← Nat.prod_factorization_pow_eq_self n.factorial_ne_zero, Finsupp.prod,
        Nat.support_factorization, Nat.cast_prod, v.map_prod]
      exact prod_eq_one fun p hp => by
        rw [Nat.cast_pow, map_pow,
          le_antisymm (hv.apply_natCast_le_one (by simp) (map_one _)) (h p (Nat.mem_primeFactors.mp hp).1), one_pow]
    simp only [charge, u, log_one, mul_zero, sub_zero, zero_mul, add_zero]
    exact ⟨le_rfl, by positivity⟩

private lemma parts_loss {δ : ℝ} (pos : 0 < δ) :
    ∃ B : ℝ, ∀ {I : Type} [Fintype I] {n} (p : Parts I n),
      charge v k (Nat.multinomial univ p) ≤ δ*n + Fintype.card I * B := by
  obtain ⟨a, B, h⟩ := slope v hv k hk pos
  refine ⟨B, ?_⟩
  intro I _ n p
  have e := congrArg (charge v k) (Nat.multinomial_spec univ p)
  rw [charge_mul _ _ (prod_pos (fun _ _ => Nat.factorial_pos _)) (Nat.multinomial_pos ..),
    charge_prod _ _ _ _ (fun _ => Nat.factorial_pos _), p.total] at e
  have le := sum_le_sum fun i (_ : i ∈ univ) => (h (p i)).2
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, ← mul_sum, ← Nat.cast_sum, p.total] at le
  linarith [(h n).1]

lemma eventually_loss {σ : Type} [Fintype σ] (M : σ → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ w : AbsoluteValue K ℝ,
      (∀ x, log (w x) = k * log (v x) / t) →
      ∀ {I : Type} [Fintype I] {D : σ → ℕ},
      (∀ s, (D s : ℝ) ≤ M s * t * Fintype.card I) →
      ∀ m : Reg I D, exp (-(ε * Fintype.card I)) ≤ w m.mult := by
  obtain ⟨δ, pos, le⟩ := small_mul (half_pos hε) (∑ s, M s)
  obtain ⟨B, h⟩ := parts_loss v hv k hk pos
  filter_upwards [eventually_gt_atTop 0,
    eventually_ge_atTop ((Fintype.card σ * B) / (ε/2))] with t tp ht
  intro w lw I _ D high m
  rw [← le_log_iff_exp_le (w.pos (Nat.cast_ne_zero.mpr m.mult_pos.ne')),
    lw, le_div_iff₀ tp, neg_mul, neg_le, ← neg_mul]
  change charge v k m.mult ≤ _
  rw [Reg.mult, charge_prod _ _ _ _ (fun _ => Nat.multinomial_pos ..)]
  apply (sum_le_sum fun s _ =>
    (h (m s)).trans (add_le_add_left (mul_le_mul_of_nonneg_left (high s) pos.le) _)).trans
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, ← sum_mul, ← sum_mul]
  have n := Nat.cast_nonneg (α := ℝ) (Fintype.card I)
  linarith only [mul_le_mul_of_nonneg_right le (mul_nonneg tp.le n),
    mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hε)).mp ht) n]

end Reg
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Rotate
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Finset

variable {I σ : Type} [Fintype I] [Fintype σ] {D : σ → ℕ}

namespace Reg

private lemma sep (D : σ → ℕ) (o : I) (u : Finset (I × σ)) :
    ∃ w : Weight (I × σ),
      (∀ m : Reg I D, w (pure D o).expo ≤ w m.expo) ∧
      ∀ m n : Reg I D, w m.expo = w n.expo →
        ∀ k ∈ u, m.expo k = n.expo k := by
  have : Nonempty I := ⟨o⟩
  induction u using Finset.cons_induction with
  | empty => exact ⟨0, fun _ => le_rfl, by simp⟩
  | cons k u _ ih =>
    obtain ⟨w, low, inj⟩ := ih
    rcases k with ⟨i,s⟩
    let d : Weight (I × σ) :=
      { toFun := fun a => if o = i then -(a (i,s) : ℤ) else a (i,s)
        map_zero' := by simp
        map_add' := by intros; split <;> simp [add_comm] }
    have dl (m : Reg I D) : d (pure D o).expo ≤ d m.expo := by
      by_cases e : o = i
      · subst i
        have h : m s o ≤ D s := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ o)).trans_eq
          (m s).total
        simpa [d, pure, Parts.whole_self]
      · simp [d, e, pure, Parts.whole_ne e]
    let L := w (pure D o).expo
    let H := univ.sup' univ_nonempty fun m : Reg I D => w m.expo
    let B := H - L + 1
    have hi (m : Reg I D) : w m.expo ≤ H := le_sup' (fun n => w n.expo) (mem_univ m)
    have blo (m n : Reg I D) : w m.expo < B + w n.expo := by
      have h : L ≤ w n.expo := low n
      have := hi m; omega
    have b : 0 ≤ B := by have := blo (pure D o) (pure D o); omega
    let f : Weight (I × σ) :=
      { toFun := fun a => w a + B * d a
        map_zero' := by simp
        map_add' := by intros; rw [map_add, map_add]; ring }
    have strict (m n : Reg I D) (lt : d m.expo < d n.expo) : f m.expo < f n.expo := by
      have := mul_le_mul_of_nonneg_left (show d m.expo + 1 ≤ d n.expo by omega) b
      rw [mul_add, mul_one] at this
      change w m.expo + B * d m.expo < w n.expo + B * d n.expo
      have := blo m n; omega
    refine ⟨f, fun m => add_le_add (low m) (mul_le_mul_of_nonneg_left (dl m) b), ?_⟩
    intro m n h j hj
    have e : d m.expo = d n.expo :=
      le_antisymm (le_of_not_gt fun lt => (strict _ _ lt).ne h.symm)
        (le_of_not_gt fun lt => (strict _ _ lt).ne h)
    rcases mem_cons.mp hj with rfl | mem
    · simp only [d, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e
      split at e <;> omega
    exact inj m n (by simpa [f, e] using h) _ mem

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)

private def rotor (t : Tilt I) (w : Weight (I × σ))
    (inj : Function.Injective fun m : Reg I D => w m.expo) :
    Pivot.Spin (ι := Reg I D) v ℤ where
  A := Matrix.of t.entry
  B := Matrix.of t.entry
  inv := by ext m n; rw [Matrix.one_apply]; exact t.square m n
  low _ _ := (t.coeff_guard _ _).2 v hv
  blow _ _ := (t.coeff_guard _ _).2 v hv
  wt m := w m.expo
  inj := inj

private lemma rotor_lead (t : Tilt I) (w : Weight (I × σ))
    (inj : Function.Injective fun m : Reg I D => w m.expo)
    (i : Reg I D) (x : Reg I D → K)
    (h : Pivot.Leads (rotor v hv t w inj) i x) :
    Lead w (∑ j, x j • t.act (j.mon (K := K))) i.expo := by
  let s := rotor v hv t w inj
  have coeff (k : Reg I D) :
      (∑ j, x j • t.act (j.mon (K := K))).coeff k.expo = s.A.mulVec x k := by
    rw [MvPolynomial.coeff_sum]
    exact sum_congr rfl fun j _ => by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]; rfl
  refine ⟨(coeff i).trans h.1, ?_⟩
  intro a ne le
  by_cases ha : grade a = D
  · obtain ⟨k, rfl⟩ := range_expo ha
    exact (coeff k).trans (h.2 k (le.lt_of_ne (inj.ne (ne_of_apply_ne _ ne))))
  rw [MvPolynomial.coeff_sum]
  exact sum_eq_zero fun j _ => by
    rw [MvPolynomial.coeff_smul, Reg.mon, (t.coeff_guard _ _).1 (by simpa using Ne.symm ha),
      smul_zero]

include hv in

theorem rotate [Nonempty I] (u : Set (Reg I D → ℝ)) (cl : IsClosed u)
    (mid : ∀ p ∈ u, ∀ q ∈ u, (fun i => (p i + q i) / 2) ∈ u)
    (rotate_step : ∀ p ∈ u, ∀ q (t : Tilt I) (x : Reg I D → Reg I D → K)
      (w : Weight (I × σ)),
      (∀ i j, v (x i j) ≤ Real.exp (p j - q i)) →
      (∀ i, Lead w (∑ j, x i j • t.act (j.mon (K := K))) i.expo) →
      q ∈ u)
    {p} (hp : p ∈ u) {e : ℝ} (loss : ∀ m : Reg I D, Real.exp (-e) ≤ v (m.mult : K)) :
    ∃ q ∈ u, ∀ i, (∑ j, p j) / Fintype.card (Reg I D) - e ≤ q i := by
  have stable t w inj : Pivot.Stable u (rotor v hv t w inj) := by
    intro p q C step h
    exact rotate_step _ h _ t C.col w step.bound
      (fun i => rotor_lead v hv t w inj _ _ (step.leads i))
  let o : I := Classical.ofNonempty
  obtain ⟨w, lo, h⟩ := sep D o univ
  have inj : Function.Injective fun m : Reg I D => w m.expo :=
    fun _ _ e => expo_inj (Finsupp.ext fun j => h _ _ e j (mem_univ _))
  exact Pivot.two hv cl mid hp _
    (stable ⟨o,false⟩ w inj)
    (stable ⟨o,true⟩ (-w) (fun _ _ e => inj (neg_inj.mp e))) (pure D o) lo
    (Tilt.ones ⟨o,false⟩ rfl) (fun j => neg_le_neg (lo j)) e
    (fun j => (loss j).trans_eq (congrArg v (Tilt.expands ⟨o,true⟩ rfl j).symm))

end Reg
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Wind.Chart
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open OAI.NumberTheory.RankCircuits
open scoped RealInnerProductSpace

variable (ι : Type) [Fintype ι]

abbrev Chart (S : Scene) (ι : Type) [Fintype ι] := S.Apt (EuclideanSpace ℝ ι)
abbrev Space := FloorSpace (EuclideanSpace ℝ ι)

variable {S : Scene}

abbrev frame {ι : Type} [Fintype ι] (a : Chart S ι) := Spectrum.Frame.ofApt a

def mom : Space ι ≃L[ℝ] Mom ι :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => Option.elim' x.fst x.snd
    invFun := fun y => Scene.xy (y none) (WithLp.toLp _ (y ∘ some))
    left_inv _ := rfl
    right_inv _ := by ext (_|i) <;> rfl
    map_add' _ _ := by ext (_|i) <;> rfl
    map_smul' _ _ := by ext (_|i) <;> rfl
  }

variable {ι}

@[simp] theorem mom_none (p : Space ι) : mom ι p none = p.fst := rfl
@[simp] theorem mom_some (p : Space ι) (i) : mom ι p (some i) = p.snd i := rfl
@[simp] theorem fst_mom_symm (p : Mom ι) : ((mom ι).symm p).fst = p none := rfl
@[simp] theorem snd_mom_symm (p : Mom ι) (i) : ((mom ι).symm p).snd i = p (some i) := rfl

@[simp] theorem radius_mom (p : Space ι) : radius (mom ι p) = ‖p‖ := by
  rw [← sq_eq_sq₀ (radius_nonneg _) (norm_nonneg _), radius_sq, WithLp.prod_norm_sq_eq_of_L2]
  simp [Fintype.sum_option, EuclideanSpace.norm_sq_eq]

variable (ι)

def dual : Face ι ≃L[ℝ] Space ι :=
  ((mom ι).symm.arrowCongr (.refl ℝ ℝ)).trans
    (InnerProductSpace.toDual ℝ (Space ι)).symm.toContinuousLinearEquiv

variable {ι}

@[simp] theorem dual_inner (a : Face ι) (x : Space ι) :
    ⟪dual ι a, x⟫ = a (mom ι x) := by
  simp [dual]

@[simp] theorem dual_void : dual ι (coord none) = Scene.up _ := by
  apply ext_inner_right ℝ
  intro p
  rw [dual_inner]
  simp [Scene.up, WithLp.prod_inner_apply]

def here (a : Chart S ι) (f : Face ι) : S.Site := a.site (dual ι f)

theorem here_vertical (a : Chart S ι) (r : ℝ) :
    here a (r • coord none) = S.core r := by simp [here]

theorem here_add_vertical (a : Chart S ι) (r : ℝ) (f : Face ι) :
    here a (f + r • coord none) = Scene.shift r (here a f) := by
  unfold here
  rw [map_add, map_smul, dual_void, a.site_shift]

end OAI.NumberTheory.EllipticRank.Wind
end
end

-- OAI.NumberTheory.EllipticRank.Geo.Env
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq

def Large (L : (fixed ℝ)) : Prop := 0 < L ∧ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (Ej 4) 1 L) ∧ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 (hlog L) ((n : (fixed ℝ))))

theorem large_Ej (j : ℕ) (h : 4 < j) : Large (Ej j) := by
  refine ⟨zero_lt_two.trans_le (Ej_two_le _), Ej_gap h, ?_⟩
  intro h₀
  have bp := (log_Ej_trigger j).1
  have ep := (log_Ej_trigger j).2
  have pos := trop_hnatCast (Ejbits j)
  have hs := (Ejbits_trigger j).2.2
  have sub : OAI.NumberTheory.RankCircuits.Growth.Grow ((Qbits 510000000):(fixed ℝ)) (hlog (Ej j)) 1 :=
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans
      (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le (by
        rw [abs_of_nonneg (show 0 ≤ hlog (Ej j) by linarith), abs_of_nonneg pos]
        exact bp)) hs
  have hn := OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.weaken h₀) sub
  have hp := OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.pow hn 1048576
  rw [n_trigger.2,one_pow,←Q_exp] at hp
  have hq := logQ_large 510000000
  apply hq.2.2
  apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.mono_scale
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans
      (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le (by
        rw [Q_exp,abs_of_pos (Q_pos _),abs_of_pos (Q_pos _)]
        exact Q_strictMono.monotone (Nat.zero_le _))) hp)
  refine ⟨2,?_⟩
  have hu := (Qbits_cmp 510000000).2
  unfold OAI.NumberTheory.RankCircuits.Growth.scale
  rw [abs_one,mul_one,abs_of_pos (lt_of_lt_of_le zero_lt_two (le_max_left _ _)),
    abs_of_nonneg (trop_hnatCast _),abs_of_pos hq.1]
  rcases le_total 2 (hlog (Q 510000000)) with hl|hl
  · rw [max_eq_right hl]
    exact max_le (by nlinarith) (by nlinarith)
  · rw [max_eq_left hl]
    exact max_le (by norm_num) (by linarith)

def env (L : (fixed ℝ)) : (fixed Housing.Env) := hmap₂ envelope N0 L

open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
theorem env_ballast (L : (fixed ℝ)) : hmap Housing.Env.d (env L) = ballast := by
  unfold ballast
  unfold env
  generalize N0 = x
  obtain ⟨j₀,u₀,u₁,hu₀,hu₁⟩ := pair_rep_hy (x) (L)
  exact Rep.unique (P743Read.mapRep Housing.Env.d (P743Read.mapRep₂ envelope hu₀ hu₁))
    (pnp 200 hu₀)

theorem env_s (L : (fixed ℝ)) : hmap Housing.Env.s (env L) = hexp (- (N0 : (fixed ℝ))^40) := by
  unfold env
  generalize N0 = x
  obtain ⟨j₀,u₀,u₁,hu₀,hu₁⟩ := pair_rep_hy (x) (L)
  exact Rep.unique (P743Read.mapRep Housing.Env.s (P743Read.mapRep₂ envelope hu₀ hu₁))
    (Lift.rep_map Real.exp (pn (pnp 40 (phnat (α := ℝ) hu₀))))

theorem env_zmin (L : (fixed ℝ)) : hmap Housing.Env.zmin (env L) = hexp L := by
  unfold env
  generalize N0 = x
  obtain ⟨j₀,u₀,u₁,hu₀,hu₁⟩ := pair_rep_hy (x) (L)
  exact Rep.unique (P743Read.mapRep Housing.Env.zmin (P743Read.mapRep₂ envelope hu₀ hu₁))
    (Lift.rep_map Real.exp hu₁)

theorem env_M (L : (fixed ℝ)) : hmap Housing.Env.M (env L) = hexp (L^20) := by
  unfold env
  generalize N0 = x
  obtain ⟨j₀,u₀,u₁,hu₀,hu₁⟩ := pair_rep_hy (x) (L)
  exact Rep.unique (P743Read.mapRep Housing.Env.M (P743Read.mapRep₂ envelope hu₀ hu₁))
    (Lift.rep_map Real.exp (pnp 20 hu₁))

theorem env_eps (L : (fixed ℝ)) : hmap Housing.Env.eps (env L) = hexp (-L^30) := by
  unfold env
  generalize N0 = x
  obtain ⟨j₀,u₀,u₁,hu₀,hu₁⟩ := pair_rep_hy (x) (L)
  exact Rep.unique (P743Read.mapRep Housing.Env.eps (P743Read.mapRep₂ envelope hu₀ hu₁))
    (Lift.rep_map Real.exp (pn (pnp 30 hu₁)))

end OAI.NumberTheory.EllipticRank.Geo
end
end

-- OAI.NumberTheory.EllipticRank.Housing.Action
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.HX
variable {G : Scale} {kx : Sig G} {C : HX G kx}

open OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
private abbrev houseEnvPack (e : fixed Env) :=
  push _ (fun _ => Env) _ empty e

private abbrev houseStock (e : fixed Env) :=
  readType _ (fun p => Stock p.2.d) (houseEnvPack e)

private abbrev housePair (e : fixed Env) (S : houseStock e) :=
  push _ (fun p => Stock p.2.d) _ (houseEnvPack e) S

private abbrev houseFiber (e : fixed Env) (S : houseStock e) (F : ∀ {d : ℕ}, Stock d → Type) :=
  readType _ (fun p => F p.2) (housePair e S)

set_option maxHeartbeats 1000000 in
private theorem housePairRep (e : fixed Env) (S : houseStock e) :
    ∃ j, ∃ x, Models j (housePair e S) x := by
  obtain ⟨j,E,h⟩ := exists_rep_hy e
  have m := models_push _ (fun _ => Env) _ _ _ _ _ models_empty h
  have r : Rep j (houseStock e) (fun i => Stock (E i).d) :=
    rep_readType _ (fun p => Stock p.2.d) (houseEnvPack e) _ m
  obtain ⟨v,X,hX⟩ := r.exists_rep S
  exact ⟨_,_,models_push _ (fun p => Stock p.2.d) _ (houseEnvPack e) _ _ _ (m.reidx v) hX⟩

private def houseIdentity (e : fixed Env) (S : houseStock e) : houseFiber e S (@Stock.Scalar) :=
  read _ (fun p => p.2.Scalar) (fun p => p.2.identity) (housePair e S) _ (by
    obtain ⟨j,y,m⟩ := housePairRep e S
    exact fits _ _ _ _ _ _ m (rep_readType _ _ _ _ m))

private def houseBinary (e : fixed Env) (S : houseStock e)
    (F G H : ∀ {d : ℕ}, Stock d → Type)
    (op : ∀ {d : ℕ} (T : Stock d), F T → G T → H T)
    (a : houseFiber e S F) (b : houseFiber e S G) : houseFiber e S H :=
  let v := push _ (fun p => F p.2) _ (housePair e S) a
  let w := push _ (fun p => G p.1.2) _ v b
  read _ (fun p => H p.1.1.2) (fun p => op p.1.1.2 p.1.2 p.2) w _ (by
    obtain ⟨j,y,m⟩ := housePairRep e S
    have f := rep_readType _ (fun p => F p.2) (housePair e S) _ m
    have g := rep_readType _ (fun p => G p.2) (housePair e S) _ m
    have h := rep_readType _ (fun p => H p.2) (housePair e S) _ m
    obtain ⟨r,A,hA⟩ := f.exists_rep a
    obtain ⟨s,B,hB⟩ := (g.reidx r).exists_rep b
    have l := models_push _ (fun p => F p.2) _ (housePair e S) a _ _ (m.reidx r) hA
    have k := models_push _ (fun p => G p.1.2) _ v b _ _ (l.reidx s) hB
    exact fits _ _ _ _ _ _ k ((h.reidx r).reidx s))

private abbrev houseTest (e : fixed Env) (S : houseStock e) (F : ∀ {d : ℕ}, Stock d → Type)
    (p : ∀ (t : Env) (T : Stock t.d), F T → Prop) (a : houseFiber e S F) :=
  let v := push _ (fun u => F u.2) _ (housePair e S) a
  readProp _ (fun u => p u.1.1.2 u.1.2 u.2) v

private abbrev houseSumTest (e : fixed Env) (S : houseStock e) (F : ∀ {d : ℕ}, Stock d → Type)
    (p : ∀ {d : ℕ} (T : Stock d), F T → F T → Prop) (a b : houseFiber e S F) :=
  let v := push _ (fun u => F u.2) _ (housePair e S) a
  let w := push _ (fun u => F u.1.2) _ v b
  readProp _ (fun u => p u.1.1.2 u.1.2 u.2) w

private abbrev houseSquare (e : fixed Env) (S : houseStock e)
    (a b c d : houseFiber e S (@Stock.Table)) :=
  let v := push _ (fun u => u.2.Table) _ (housePair e S) a
  let w := push _ (fun u => u.1.2.Table) _ v b
  let x := push _ (fun u => u.1.1.2.Table) _ w c
  let y := push _ (fun u => u.1.1.1.2.Table) _ x d
  readProp _ (fun u => Square u.1.1.1.1.1.2 u.1.1.1.1.2 u.1.1.1.2 u.1.1.2 u.1.2 u.2) y

set_option synthInstance.maxSize 2048 in
structure Action (e : (fixed Env)) (S : (houseStock e)) (V : C.Obj) where
  scalar : (houseFiber e S (@Stock.Scalar)) → (HX.Hom V V)
  gate : (houseFiber e S (@Stock.Table)) → (HX.Hom V V)
  legal_scalar : Legal scalar
  legal_gate : Legal gate
  identity : scalar (houseIdentity e S) = HX.Hom.id V
  mul {a b : (houseFiber e S (@Stock.Scalar))} : (houseTest e S (@Stock.Scalar) (fun _ T => Scalar T) a) → (houseTest e S (@Stock.Scalar) (fun _ T => Scalar T) b) →
    scalar (houseBinary e S (@Stock.Scalar) (@Stock.Scalar) (@Stock.Scalar) (Stock.mul) a b) = (scalar a).comp (scalar b)
  (add_scalar {a b : (houseFiber e S (@Stock.Scalar))} : (houseTest e S (@Stock.Scalar) (fun _ T => Scalar T) a) → (houseTest e S (@Stock.Scalar) (fun _ T => Scalar T) b) → (houseSumTest e S (@Stock.Scalar) (fun T x y => Scalar T (x+y)) a b) →
    scalar (houseBinary e S (@Stock.Scalar) (@Stock.Scalar) (@Stock.Scalar) (fun _ x y => x + y) a b) = scalar a + scalar b)
  (add_gate {a b : (houseFiber e S (@Stock.Table))} : (houseTest e S (@Stock.Table) (fun _ T => Gate T) a) → (houseTest e S (@Stock.Table) (fun _ T => Gate T) b) → (houseSumTest e S (@Stock.Table) (fun T x y => Gate T (x+y)) a b) →
    gate (houseBinary e S (@Stock.Table) (@Stock.Table) (@Stock.Table) (fun _ x y => x + y) a b) = gate a + gate b)
  post {u : (houseFiber e S (@Stock.Scalar))} {a : (houseFiber e S (@Stock.Table))} : (houseTest e S (@Stock.Scalar) (fun _ T => Scalar T) u) → (houseTest e S (@Stock.Table) (fun _ T => Gate T) a) →
    gate (houseBinary e S (@Stock.Scalar) (@Stock.Table) (@Stock.Table) (Stock.post) u a) = (scalar u).comp (gate a)
  pre {a : (houseFiber e S (@Stock.Table))} {u : (houseFiber e S (@Stock.Scalar))} : (houseTest e S (@Stock.Table) (fun _ T => Gate T) a) → (houseTest e S (@Stock.Scalar) (fun _ T => Scalar T) u) →
    gate (houseBinary e S (@Stock.Table) (@Stock.Scalar) (@Stock.Table) (Stock.pre) a u) = (gate a).comp (scalar u)
  missing {a : (houseFiber e S (@Stock.Table))} : (houseTest e S (@Stock.Table) (fun _ T => Gate T) a) → (houseTest e S (@Stock.Table) Missing a) → gate a = 0
  square {a b c d : (houseFiber e S (@Stock.Table))} :
    (houseTest e S (@Stock.Table) (fun _ T => Gate T) a) → (houseTest e S (@Stock.Table) (fun _ T => Gate T) b) → (houseTest e S (@Stock.Table) (fun _ T => Gate T) c) → (houseTest e S (@Stock.Table) (fun _ T => Gate T) d) →
    (houseSquare e S a b c d) → (gate a).comp (gate b) = (gate c).comp (gate d)

end OAI.NumberTheory.EllipticRank.Housing
end
end

-- OAI.NumberTheory.EllipticRank.Housing.Bounds
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

namespace Env.Valid

variable {e : Env} (v : e.Valid)
include v

theorem small :
    1000 ≤ (e.d : ℝ) ∧ 0 < e.s ∧ (e.d : ℝ)^2 * e.s ≤ 1 :=
  ⟨v.d_lo, v.s_pos, v.s_hi⟩

theorem scales :
    1000 ≤ (e.d : ℝ) ∧ 0 < e.s ∧ (e.d : ℝ)^2 * e.s ≤ 1 ∧
    1 / e.s ^ 1000 ≤ e.zmin ∧ e.zmin ≤ e.M ∧
    0 < e.eps ∧ e.eps * e.M ^ 10 ≤ 1 :=
  ⟨v.d_lo, v.s_pos, v.s_hi, v.z_lo, v.m_lo, v.eps_pos, v.eps_hi⟩

theorem M_pos : 0 < e.M := by exact (one_div_pos.mpr (pow_pos v.s_pos _)).trans_le (v.z_lo.trans v.m_lo)

theorem z_pos : 0 < e.zmin := by exact (one_div_pos.mpr (pow_pos v.s_pos _)).trans_le v.z_lo

theorem d_pos : 0 < e.d := by exact (Nat.cast_pos (α := ℝ)).mp (lt_of_lt_of_le (by norm_num) v.d_lo)

theorem d_real_pos : 0 < (e.d : ℝ) := by exact lt_of_lt_of_le (by norm_num) v.d_lo

theorem delta_pos : 0 < e.delta :=
  mul_pos v.eps_pos (pow_pos v.s_pos _)

theorem guard_pos : 0 < e.guard := pow_pos v.s_pos _
set_option maxRecDepth 4096 in
theorem margin_pos : 0 < e.margin := by
  unfold Env.margin
  exact pow_pos v.s_pos 100
set_option maxRecDepth 32768 in
theorem dust_pos : 0 < e.dust := by
  unfold Env.dust
  have h (m : ℕ) : 0 < e.s ^ m := pow_pos v.s_pos m
  exact h 1000

theorem guard_lt : e.guard < 1 := by
  unfold Env.guard
  have a : e.s < 1 := by
    have hh := mul_le_mul_of_nonneg_right
      (show 2 ≤ (e.d:ℝ)^2 by nlinarith only [v.d_lo]) v.s_pos.le
    linarith only [hh,v.s_hi]
  exact pow_lt_one₀ v.s_pos.le a (by decide)

end Env.Valid

variable {d : ℕ}

def Rect.Solid (R : Rect d) : Prop := ∀ i, 0 < R.w i
def Cell.Solid (x : Cell d) : Prop := x.box.Solid

def Cell.core (x : Cell d) (s : ℝ) : Cell d :=
  {x with box := x.box.core s}

@[simp] theorem Rect.core_zero (R : Rect d) : R.core 0 = R := by
  apply Rect.ext <;> simp [core]

@[simp] theorem Cell.core_zero (x : Cell d) : x.core 0 = x := by simp [core]

@[simp] theorem Cell.withH_tag (x : Cell d) (h : ℝ) (i : Tag) :
    (x.withH h).tag i = if i = 0 then h else x.tag i := rfl
@[simp] theorem Cell.withH_box (x : Cell d) (h : ℝ) : (x.withH h).box = x.box := rfl
@[simp] theorem Cell.withH_z (x : Cell d) (h : ℝ) : (x.withH h).z = x.z := rfl
@[simp] theorem Cell.withH_payload (x : Cell d) (h : ℝ) : (x.withH h).payload = x.payload := rfl

variable {s : ℝ}

theorem Rect.Solid.core {R : Rect d} (h : R.Solid) (hs : s < 1) :
    (R.core s).Solid :=
  fun i => mul_pos (sub_pos.mpr hs) (h i)

theorem Cell.Solid.core {x : Cell d} (h : x.Solid) (hs : s < 1) :
    (x.core s).Solid := Rect.Solid.core h hs

theorem Rect.Solid.vol_pos {R : Rect d} (h : R.Solid) : 0 < R.vol :=
  Finset.prod_pos fun i _ => h i

theorem Rect.core_vol (R : Rect d) (s : ℝ) :
    (R.core s).vol = (1-s)^d * R.vol := by
  simp [vol, core, Finset.prod_mul_distrib]

variable {e : Env} {x : Cell e.d} {b : Brick e.d}

theorem GoodCell.z_pos (hx : GoodCell e x) (v : e.Valid) : 0 < x.z :=
  v.z_pos.trans_le hx.z_lo

theorem GoodCell.solid (hx : GoodCell e x) (v : e.Valid) : x.Solid :=
  fun i => (one_div_pos.mpr v.M_pos).trans_le (hx.lo i)

theorem GoodCell.vol_pos (hx : GoodCell e x) (v : e.Valid) : 0 < x.box.vol :=
  Rect.Solid.vol_pos (hx.solid v)

theorem GoodCell.payload_pos (hx : GoodCell e x) (v : e.Valid) : 0 < x.payload :=
  div_pos (hx.vol_pos v) (pow_pos (hx.z_pos v) _)

theorem GoodBrick.solid (hb : GoodBrick e b) (v : e.Valid) : b.box.Solid :=
  fun i => (one_div_pos.mpr v.M_pos).trans_le (hb.lo i)

theorem GoodCell.withH (hx : GoodCell e x) (v : e.Valid) {h : ℝ} (hh : |h| ≤ 1) :
    GoodCell e (x.withH h) :=
  { hx with
    tag_bdd := fun i => by
      rw [Cell.withH_tag]
      split
      · exact hh.trans (le_trans (by norm_num) v.d_lo)
      · exact hx.tag_bdd i }

end OAI.NumberTheory.EllipticRank.Housing
end
end

-- OAI.NumberTheory.EllipticRank.Housing.Closure
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

variable {d : ℕ} {S : Stock d} {G : S.Table} {u v : S.Scalar}
variable {z x i : S.slot} {y : S.Y}

namespace Stock

private theorem exists_edge {I : Type} (a b : I → ℤ)
    (h : ∑ᶠ i, a i * b i ≠ 0) : ∃ i, a i ≠ 0 ∧ b i ≠ 0 := by
  by_contra k
  have : ∀ i, a i * b i = 0 := fun i =>
    by_contra fun hi => k ⟨i, mul_ne_zero_iff.mp hi⟩
  exact h (by simp [this])

theorem edge_mul (h : S.mul u v z x ≠ 0) :
    ∃ i, u z i ≠ 0 ∧ v i x ≠ 0 := exists_edge (u z) (v · x) h

theorem edge_post (h : S.post u G z x y ≠ 0) :
    ∃ i, u z i ≠ 0 ∧ G i x y ≠ 0 := exists_edge (u z) (G · x y) h

theorem edge_pre (h : S.pre G u z x y ≠ 0) :
    ∃ i, G z i y ≠ 0 ∧ u i x ≠ 0 := exists_edge (G z · y) (u · x) h
end Stock

namespace Scalar

variable (a : Scalar S u)
include a

theorem place (h : u z x ≠ 0) : S.place z = S.place x :=
  congrArg S.cell (a.color h)

theorem row_zero (h : u z i ≠ 0) (ne : x ≠ i) : u z x = 0 :=
  not_ne_iff.mp fun k => ne (a.row k h)

theorem col_zero (h : u i x ≠ 0) (ne : z ≠ i) : u z x = 0 :=
  not_ne_iff.mp fun k => ne (a.col k h)

theorem mul_left (h : u z i ≠ 0) : S.mul u v z x = u z i * v i x :=
  finsum_eq_single (fun j => u z j * v j x) i fun _ ne => by rw [a.row_zero h ne, zero_mul]

theorem mul_right (h : u i x ≠ 0) : S.mul v u z x = v z i * u i x :=
  finsum_eq_single (fun j => v z j * u j x) i fun _ ne => by rw [a.col_zero h ne, mul_zero]

theorem post_apply (h : u z i ≠ 0) : S.post u G z x y = u z i * G i x y :=
  finsum_eq_single (fun j => u z j * G j x y) i fun _ ne => by rw [a.row_zero h ne, zero_mul]

theorem pre_apply (h : u i x ≠ 0) : S.pre G u z x y = G z i y * u i x :=
  finsum_eq_single (fun j => G z j y * u j x) i fun _ ne => by rw [a.col_zero h ne, mul_zero]

theorem mul (b : Scalar S v) : Scalar S (S.mul u v) where
  trit z x := by
    by_cases h : S.mul u v z x = 0
    · simp [h]
    obtain ⟨i, ai, bi⟩ := Stock.edge_mul h
    rw [a.mul_left ai, abs_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (a.trit ..) (abs_nonneg _) (b.trit ..)
  row h k := by
    obtain ⟨i, ai, bi⟩ := Stock.edge_mul h
    obtain ⟨j, aj, bj⟩ := Stock.edge_mul k
    obtain rfl := a.row ai aj
    exact b.row bi bj
  col h k := by
    obtain ⟨i, ai, bi⟩ := Stock.edge_mul h
    obtain ⟨j, aj, bj⟩ := Stock.edge_mul k
    obtain rfl := b.col bi bj
    exact a.col ai aj
  color h := by
    obtain ⟨i, ai, bi⟩ := Stock.edge_mul h
    exact (a.color ai).trans (b.color bi)

theorem neg : Scalar S (-u) where
  trit z x := by simpa using a.trit z x
  row h k := a.row (by simpa using h) (by simpa using k)
  col h k := a.col (by simpa using h) (by simpa using k)
  color h := a.color (by simpa using h)

omit a
theorem zero : Scalar S 0 := by constructor <;> simp

theorem identity : Scalar S S.identity where
  trit z x := by by_cases h : z=x <;> simp [Stock.identity,h]
  row h k := by simp [Stock.identity] at h k; exact h.symm.trans k
  col h k := by simp [Stock.identity] at h k; exact h.trans k.symm
  color h := by simp [Stock.identity] at h; rw [h]

end Scalar

namespace Gate

theorem zero : Gate S 0 := by constructor <;> simp

theorem neg (g : Gate S G) : Gate S (-G) where
  trit z x y := by simpa using g.trit z x y
  tags h := g.tags (by simpa using h)

theorem post (g : Gate S G) (a : Scalar S u) : Gate S (S.post u G) where
  trit z x y := by
    by_cases h : S.post u G z x y = 0
    · simp [h]
    obtain ⟨i, ai, gi⟩ := Stock.edge_post h
    rw [a.post_apply ai, abs_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (a.trit ..) (abs_nonneg _) (g.trit ..)
  tags h := by
    obtain ⟨i, ai, gi⟩ := Stock.edge_post h
    rw [a.place ai]
    exact g.tags gi

theorem pre (g : Gate S G) (a : Scalar S u) : Gate S (S.pre G u) where
  trit z x y := by
    by_cases h : S.pre G u z x y = 0
    · simp [h]
    obtain ⟨i, gi, ai⟩ := Stock.edge_pre h
    rw [a.pre_apply ai, abs_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (g.trit ..) (abs_nonneg _) (a.trit ..)
  tags h := by
    obtain ⟨i, gi, ai⟩ := Stock.edge_pre h
    rw [← a.place ai]
    exact g.tags gi

end Gate
end OAI.NumberTheory.EllipticRank.Housing
end
end

-- OAI.NumberTheory.RankCircuits.Leaf.Channel
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Leaf

structure Channel (P : Type) where
  Out : Type
  [finite : Finite Out]
  k : P → Prob Out

instance {P : Type} (c : Channel P) : Finite c.Out := c.finite

variable {P Q A B : Type}

namespace Channel

def delta [Finite A] (X : P → A) : Channel P :=
  ⟨A, fun p => Prob.point (X p)⟩

def pull (K : Channel P) (S : Q → P) : Channel Q :=
  ⟨K.Out, fun q => K.k (S q)⟩

def prod (K L : Channel P) : Channel P :=
  ⟨K.Out × L.Out, fun p => (K.k p).prod (L.k p)⟩

def map (K : Channel P) [Finite A] (f : K.Out → A) : Channel P :=
  ⟨A, fun p => (K.k p).map f⟩

def Equ (K L : Channel P) : Prop :=
  ∃ e : K.Out ≃ L.Out, ∀ p, (K.k p).map e = L.k p

end Channel

def TV [Finite P] [Nonempty P] (K L : P → Prob A) : ℝ :=
  (unif P).avg fun p => (K p).tv (L p)

namespace Prob
variable (p q : Prob A)

theorem tv_le {c : ℝ} (h : ∀ s, p.event s - q.event s ≤ c) :
    p.tv q ≤ c :=
  h _

theorem tv_le_one : p.tv q ≤ 1 :=
  (sub_le_self _ (q.event_nonneg _)).trans (p.event_le_one _)

@[simp] theorem tv_self : p.tv p = 0 := sub_self _

variable [Finite A]

theorem test {f : A → ℝ} (h : ∀ x, f x ∈ Set.Icc 0 1) :
    p.avg f - q.avg f ≤ p.tv q := by
  let := Fintype.ofFinite A
  unfold tv event
  simp only [avg_eq_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← sub_mul, ← sub_mul]
  split
  · rename_i hx
    exact mul_le_mul_of_nonneg_left (h x).2 (sub_nonneg.mpr hx)
  · rename_i hx
    exact mul_le_mul_of_nonpos_left (h x).1 (sub_nonpos.mpr (not_le.mp hx).le)

theorem tv_nonneg : 0 ≤ p.tv q := by
  simpa [Prob.avg_const] using p.test q (f := fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)

theorem event_le (s : A → Prop) : p.event s - q.event s ≤ p.tv q :=
  p.test q (fun x => by split <;> constructor <;> norm_num)

theorem tv_triangle (r : Prob A) : p.tv r ≤ p.tv q + q.tv r := by
  apply tv_le
  intro s
  rw [← sub_add_sub_cancel (p.event s) (q.event s) (r.event s)]
  exact add_le_add (p.event_le q s) (q.event_le r s)

omit [Finite A] in
theorem event_not (s : A → Prop) : p.event (fun x => ¬ s x) = 1 - p.event s := by
  unfold event
  rw [eq_sub_iff_add_eq, ← p.avg_add]
  apply Eq.trans _ (p.avg_const 1)
  exact p.avg_congr (fun x => by by_cases h : s x <;> simp [h])

theorem tv_comm : p.tv q = q.tv p := by
  have aux (p q : Prob A) : p.tv q ≤ q.tv p := by
    apply tv_le
    intro s
    have := q.event_le p (fun x => ¬s x)
    rwa [event_not, event_not, sub_sub_sub_cancel_left] at this
  exact le_antisymm (aux p q) (aux q p)

theorem tv_map (f : A → B) : (p.map f).tv (q.map f) ≤ p.tv q :=
  tv_le _ _ fun s => p.event_le q (fun x => s (f x))

theorem tv_equiv [Finite B] (e : A ≃ B) :
    (p.map e).tv (q.map e) = p.tv q := by
  apply le_antisymm (tv_map ..)
  simpa using tv_map (p.map e) (q.map e) e.symm

omit [Finite A] in
theorem event_prod (r : Prob B) (s : A × B → Prop) :
    (p.prod r).event s = p.avg (fun x => r.event (fun y => s (x,y))) := rfl

theorem tv_prod [Finite B] (r t : Prob B) :
    (p.prod r).tv (q.prod t) ≤ p.tv q + r.tv t := by
  apply tv_le
  intro s
  rw [← sub_add_sub_cancel _ ((q.prod r).event s), event_prod, event_prod, event_prod]
  apply add_le_add (p.test q fun x => ⟨event_nonneg .., event_le_one ..⟩)
  rw [← avg_sub]
  exact q.avg_le fun x => r.event_le t _

theorem tv_le_bad (bad : A → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ x, ¬bad x → (1-ε)*p.mass x ≤ q.mass x) :
    p.tv q ≤ ε + p.event bad := by
  apply tv_le
  intro s
  let := Fintype.ofFinite A
  calc p.event s - q.event s ≤ p.avg (fun x => ε + if bad x then 1 else 0) := by
        unfold event
        rw [avg_eq_sum, avg_eq_sum, avg_eq_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro x _
        rw [← sub_mul, mul_add]
        have := mul_nonneg (p.mass_nonneg x) hε
        by_cases hb : bad x
        · rw [ite_eq_left hb]
          split <;> linarith [p.mass_nonneg x, q.mass_nonneg x]
        · rw [ite_eq_right hb]
          split <;> linarith [hg x hb]
       _ = _ := by rw [avg_add, avg_const, event]

end Prob

section

variable [Finite P] [Nonempty P] (K L : P → Prob A)

@[simp] theorem TV_self : TV K K = 0 := by
  simp [TV,Prob.avg_const]

theorem TV_le_one : TV K L ≤ 1 := (unif P).avg_le fun _ => Prob.tv_le_one ..

variable [Finite A]

theorem TV_nonneg : 0 ≤ TV K L := (unif P).le_avg fun _ => Prob.tv_nonneg ..

theorem TV_comm : TV K L = TV L K := (unif P).avg_congr fun _ => Prob.tv_comm ..

theorem TV_triangle (R : P → Prob A) : TV K R ≤ TV K L + TV L R := by
  unfold TV
  rw [← Prob.avg_add]
  exact (unif P).avg_mono fun _ => Prob.tv_triangle ..

theorem TV_map (f : P → A → B) :
    TV (fun p => (K p).map (f p)) (fun p => (L p).map (f p)) ≤ TV K L :=
  (unif P).avg_mono fun _ => Prob.tv_map ..

theorem TV_prod [Finite B] (R T : P → Prob B) :
    TV (fun p => (K p).prod (R p)) (fun p => (L p).prod (T p)) ≤ TV K L + TV R T := by
  unfold TV
  rw [← Prob.avg_add]
  exact (unif P).avg_mono fun _ => Prob.tv_prod ..

end

end OAI.NumberTheory.RankCircuits.Leaf
end
end

-- OAI.NumberTheory.RankCircuits.Leaf.Entropy
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Leaf

open scoped BigOperators Classical
open Finset

variable {P A B C I : Type*}

section ProbEntropy

namespace Prob

theorem entropy_nonneg (p : Prob A) : 0 ≤ p.entropy :=
  p.le_avg (fun x =>
    neg_nonneg.mpr (Real.log_nonpos (p.mass_nonneg x) (p.mass_le_one x)))

variable [Finite A]

theorem entropy_map_le (p : Prob A) (f : A → B) :
    (p.map f).entropy ≤ p.entropy := by
  rw [entropy, entropy, avg_map]
  exact p.avg_mono_support fun x hx =>
    neg_le_neg (Real.log_le_log hx (p.mass_map_ge f x))

theorem entropy_le_cross (p q : Prob A)
    (h : ∀ x, 0 < p.mass x → 0 < q.mass x) :
    p.entropy ≤ p.avg (fun x => -Real.log (q.mass x)) := by
  let := Fintype.ofFinite A
  have key (x : A) :
      p.mass x * -Real.log (p.mass x) ≤
      p.mass x * -Real.log (q.mass x) + (q.mass x - p.mass x) := by
    rcases (p.mass_nonneg x).eq_or_lt with h0|hx
    · simpa [← h0] using q.mass_nonneg x
    have t := Real.log_le_sub_one_of_pos (div_pos (h x hx) hx)
    rw [Real.log_div (h x hx).ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at t
    linarith only [t]
  have sum := sum_le_sum (fun x (_ : x ∈ univ) => key x)
  simpa only [entropy, avg_eq_sum, sum_add_distrib, sum_sub_distrib, sum_mass,
    sub_self, add_zero] using sum

theorem entropy_le_log_card (p : Prob A) : p.entropy ≤ Real.log (Nat.card A) := by
  let := p.nonempty
  simpa [Real.log_inv,Prob.avg_const] using p.entropy_le_cross (unif A)
    (fun x _ => by rw [mass_unif]; exact inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos))

variable [Finite B]

omit [Finite A] [Finite B] in
private lemma marg_pos (p : Prob (A × B)) (z : A × B) (hz : 0 < p.mass z) :
    0 < (p.map Prod.fst).mass z.1 ∧ 0 < (p.map Prod.snd).mass z.2 :=
  ⟨hz.trans_le (p.mass_map_ge ..), hz.trans_le (p.mass_map_ge ..)⟩

private lemma marg (p : Prob (A × B)) :
    (p.map Prod.fst).entropy + (p.map Prod.snd).entropy =
    p.avg (fun z => -Real.log (((p.map Prod.fst).prod (p.map Prod.snd)).mass z)) := by
  rw [entropy, entropy, avg_map, avg_map, ← avg_add]
  refine le_antisymm (p.avg_mono_support (fun z hz => ?_)) (p.avg_mono_support (fun z hz => ?_)) <;>
    rw [mass_prod, Real.log_mul (marg_pos p z hz).1.ne' (marg_pos p z hz).2.ne', neg_add]

theorem entropy_subadd (p : Prob (A × B)) :
    p.entropy ≤ (p.map Prod.fst).entropy + (p.map Prod.snd).entropy := by
  rw [marg]
  exact p.entropy_le_cross _ fun z hz => by
    rw [mass_prod]
    exact mul_pos (marg_pos p z hz).1 (marg_pos p z hz).2

theorem entropy_prod (p : Prob A) (q : Prob B) :
    (p.prod q).entropy = p.entropy + q.entropy := by
  have h := marg (p.prod q)
  rw [map_fst, map_snd] at h
  exact h.symm

end Prob

theorem entropy_unif (A : Type*) [Finite A] [Nonempty A] :
    (unif A).entropy = Real.log (Nat.card A) := by
  simp [Prob.entropy, Real.log_inv, Prob.avg_const]

end ProbEntropy

variable [Finite P] [Nonempty P]

theorem H_nonneg (X : P → A) : 0 ≤ H X := Prob.entropy_nonneg _

theorem H_le_log_card [Finite A] (X : P → A) :
    H X ≤ Real.log (Nat.card A) := Prob.entropy_le_log_card _

theorem Factors.H_le {X : P → A} {Y : P → B} (h : Factors X Y) :
    H X ≤ H Y := by
  rw [H, H, Prob.entropy, Prob.entropy, law, law, Prob.avg_map, Prob.avg_map]
  refine (unif P).avg_mono_support fun p hp => neg_le_neg
    (Real.log_le_log (hp.trans_le ((unif P).mass_map_ge Y p)) ?_)
  rw [Prob.mass_map, Prob.mass_map]
  exact (unif P).event_mono (fun _ e => h e)

theorem Same.H_eq {X : P → A} {Y : P → B} (h : Same X Y) :
    H X = H Y := le_antisymm h.1.H_le h.2.H_le

theorem H_of_subsingleton [Subsingleton A] (X : P → A) : H X = 0 := by
  have : Nonempty A := Nonempty.map X inferInstance
  exact le_antisymm (by simpa using H_le_log_card X) (H_nonneg X)

theorem Uniform.H_eq [Finite A] [Nonempty A] {X : P → A} (h : Uniform X) :
    H X = Real.log (Nat.card A) := (congrArg Prob.entropy h).trans (entropy_unif A)

theorem Uniform.H_comp [Finite A] [Nonempty A] {X : P → A} (h : Uniform X)
    (f : A → B) : H (fun p => f (X p)) = H f :=
  congrArg Prob.entropy (h.map f)

private def shrink (X : P → A) (p : P) : Set.range X := ⟨X p, p, rfl⟩

omit [Finite P] [Nonempty P] in
private lemma same_shrink (X : P → A) : Same X (shrink X) :=
  ⟨fun _ _ h => congrArg Subtype.val h, fun _ _ h => Subtype.ext h⟩

omit [Finite P] [Nonempty P] in
private lemma same_pair (X : P → A) (Y : P → B) :
    Same (fun p => (X p, Y p)) (fun p => (shrink X p, shrink Y p)) :=
  ⟨fun _ _ h => Prod.ext ((same_shrink X).1 (congrArg Prod.fst h))
    ((same_shrink Y).1 (congrArg Prod.snd h)),
   fun _ _ h => Prod.ext ((same_shrink X).2 (congrArg Prod.fst h))
    ((same_shrink Y).2 (congrArg Prod.snd h))⟩

theorem H_pair_le (X : P → A) (Y : P → B) :
    H (fun p => (X p, Y p)) ≤ H X + H Y := by
  rw [(same_shrink X).H_eq, (same_shrink Y).H_eq, (same_pair X Y).H_eq]
  exact Prob.entropy_subadd (law (fun p => (shrink X p, shrink Y p)))

theorem Indep.H_pair {X : P → A} {Y : P → B} (h : Indep X Y) :
    H (fun p => (X p, Y p)) = H X + H Y := by
  rw [(same_shrink X).H_eq, (same_shrink Y).H_eq, (same_pair X Y).H_eq]
  exact (congrArg Prob.entropy (h.of (same_shrink X).2 (same_shrink Y).2)).trans
    (Prob.entropy_prod ..)

section Family

variable {T : I → Type*} (X : ∀ i, P → T i)

omit [Finite P] [Nonempty P] in
private lemma same_insert (s : Set I) (i : I) :
    Same (join X (insert i s)) (fun p => (X i p, join X s p)) := by
  constructor
  · intro a b h; funext ⟨j,hj⟩
    rcases hj with rfl|hj
    · exact congrArg Prod.fst h
    exact congrFun (congrArg Prod.snd h) ⟨j,hj⟩
  · intro a b h
    exact Prod.ext (congrFun h ⟨i,Set.mem_insert ..⟩)
      (funext fun j => congrFun h ⟨j,.inr j.property⟩)

theorem H_join_le (s : Finset I) : H (join X s) ≤ ∑ i ∈ s, H (X i) := by
  induction s using Finset.induction_on with
  | empty => rw [coe_empty, H_of_subsingleton, sum_empty]
  | insert i s hi ih =>
    rw [coe_insert, sum_insert hi, (same_insert ..).H_eq]
    exact (H_pair_le ..).trans (add_le_add le_rfl ih)

theorem Mutual.H_join {X : ∀ i, P → T i} (h : Mutual X) (s : Finset I) :
    H (join X s) = ∑ i ∈ s, H (X i) := by
  induction s using Finset.induction_on with
  | empty => rw [coe_empty, H_of_subsingleton, sum_empty]
  | insert i s hi ih =>
    rw [coe_insert, sum_insert hi, (same_insert ..).H_eq, ← ih]
    apply Indep.H_pair
    exact (h s).symm.of (fun _ _ e => congrFun e ⟨i,hi⟩) (Factors.refl _)

variable [Fintype I]

omit [Finite P] [Nonempty P] in
private lemma same_univ :
    Same (fun p i => X i p) (join X (univ : Finset I)) :=
  ⟨fun _ _ e => funext fun i => congrFun e ⟨i, mem_univ _⟩,
   fun _ _ e => funext fun i => congrFun e i.1⟩

theorem H_pi_le : H (fun p i => X i p) ≤ ∑ i, H (X i) := by
  rw [(same_univ X).H_eq]
  exact H_join_le ..

theorem Mutual.H_pi {X : ∀ i, P → T i} (h : Mutual X) :
    H (fun p i => X i p) = ∑ i, H (X i) := by
  rw [(same_univ X).H_eq]
  exact h.H_join _

end Family

theorem uniform_coordinate {T : I → Type*} [Finite I]
    [∀ i, Finite (T i)] [∀ i, Nonempty (T i)] (i : I) :
    Uniform (fun p : ∀ i, T i => p i) :=
  (Uniform.equiv (Equiv.piSplitAt i T)).comp Uniform.fst

theorem H_iid (X : P → A) (I : Type*) [Fintype I] :
    H (fun p : I → P => fun i => X (p i)) = Fintype.card I * H X := by
  have h : Mutual (fun i (p : I → P) => X (p i)) :=
    Mutual.pi.of (fun _ _ _ => congrArg X)
  rw [h.H_pi]
  simp_rw [fun i => (uniform_coordinate (T := fun _ => P) (I := I) i).H_comp X]
  simp

end OAI.NumberTheory.RankCircuits.Leaf
end
end

-- OAI.NumberTheory.RankCircuits.Momentum.Defect
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace Theta

variable {x : ℝ}

lemma D_nonneg (h : 0 < x) : 0 ≤ D x := by
  refine le_of_tendsto D_atTop ?_
  filter_upwards [eventually_ge_atTop x] with y hy using D_anti h (h.trans_le hy) hy

def F (x : ℝ) : ℝ := if 0 < x then 1 - D x else 0

lemma tendsto_F {l : Filter ℝ} (h : ∀ᶠ x in l, 0 < x) {a : ℝ} (ha : Tendsto D l (𝓝 a)) :
    Tendsto F l (𝓝 (1 - a)) :=
  (tendsto_const_nhds.sub ha).congr' (by filter_upwards [h] with x hx; simp [F, hx])

lemma tendsto_F_zero {l : Filter ℝ} (h : ∀ᶠ x in l, x ≤ 0) : Tendsto F l (𝓝 0) :=
  tendsto_const_nhds.congr' (by filter_upwards [h] with x hx; simp [F,hx.not_gt])

def defectCDF : StieltjesFunction ℝ where
  toFun := F
  mono' := by
    intro x y h
    by_cases hx : 0 < x
    · rw [F, F, ite_eq_left hx, ite_eq_left (hx.trans_le h)]
      exact sub_le_sub_left (D_anti hx (hx.trans_le h) h) _
    · rw [F, F, ite_eq_right hx]
      split
      · exact sub_nonneg.mpr (D_le_one ‹_›)
      · exact le_rfl
  right_continuous' x := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    rcases lt_trichotomy x 0 with h | rfl | h
    · rw [F, ite_eq_right h.not_gt]
      exact tendsto_F_zero (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h))
    · simpa [F] using tendsto_F (l := 𝓝[>] 0) self_mem_nhdsWithin D_atZero
    · rw [F, ite_eq_left h]
      exact tendsto_F (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h))
        (D_cont h).continuousWithinAt

lemma defectCDF_top : Tendsto defectCDF atTop (𝓝 1) := by
  change Tendsto F _ _
  simpa using tendsto_F (eventually_gt_atTop 0) D_atTop

lemma defectCDF_bot : Tendsto defectCDF atBot (𝓝 0) :=
  tendsto_F_zero (eventually_le_atBot 0)

instance : IsProbabilityMeasure defectCDF.measure := by
  constructor
  simp [defectCDF.measure_univ defectCDF_bot defectCDF_top]

lemma ae_pos_defect : ∀ᵐ x ∂defectCDF.measure, 0 < x := by
  rw [ae_iff]
  simp only [not_lt]
  change defectCDF.measure (Iic 0) = 0
  rw [defectCDF.measure_Iic defectCDF_bot 0]
  change ENNReal.ofReal (F 0 - _) = _
  simp [F]

lemma defect_tail (h : 0 < x) :
    defectCDF.measure (Ioi x) = ENNReal.ofReal (D x) := by
  rw [defectCDF.measure_Ioi defectCDF_top]
  change ENNReal.ofReal (_ - F x) = _
  rw [F, ite_eq_left h, sub_sub_cancel]

end Theta

def defectLaw (t : ℝ) : Measure ℝ :=
  Theta.defectCDF.measure.map ((t * √(2*π)) * ·)

instance (t) : IsProbabilityMeasure (defectLaw t) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

variable {t x : ℝ}

lemma defectLaw_tail (ht : 0 < t) (hx : 0 < x) :
    defectLaw t (Ioi x) = ENNReal.ofReal (Theta.D (x / (t * √(2*π)))) := by
  rw [defectLaw, tail_map (by positivity), Theta.defect_tail (by positivity)]

lemma defectLaw_small (ht : 0 < t) (hx : 0 < x) (h : 2 ≤ t * √(2*π) / x) :
    defectLaw t (Iic x) ≤ ENNReal.ofReal (exp (-(t * √(2*π) / x))) := by
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    defectLaw_tail ht hx, measure_univ, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Theta.D_nonneg (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  simpa [inv_div] using Theta.D_error (show 0 < x / (t * √(2*π)) by positivity) (by rwa [inv_div])

instance : IsProbabilityMeasure intervalLaw := by
  constructor
  simp [intervalLaw]

lemma intervalLaw_eq : intervalLaw = volume.restrict (Ioo 0 1) := by
  rw [intervalLaw, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

lemma intervalLaw_ae : ∀ᵐ u ∂intervalLaw, u ∈ Ioo 0 1 := by
  rw [intervalLaw_eq]
  exact ae_restrict_mem measurableSet_Ioo

lemma measurable_rayleigh : Measurable rayleigh := by unfold rayleigh; fun_prop

lemma rayleigh_pos {u} (hu : u ∈ Ioo 0 1) : 0 < rayleigh u :=
  sqrt_pos.mpr (mul_pos_of_neg_of_neg (by norm_num) (log_neg hu.1 hu.2))

lemma rayleigh_lt {u} (hu : 0 < u) (hx : 0 < x) :
    x < rayleigh u ↔ u < exp (-(x^2)/2) := by
  rw [rayleigh, lt_sqrt hx.le, ← log_lt_iff_lt_exp hu]
  constructor <;> intro <;> linarith

def radius (t : ℝ) (n : ℕ) (u : ℝ) := t * rayleigh u / ((n:ℝ) + 1)

lemma measurable_radius (t) (n) : Measurable (radius t n) := by
  unfold radius rayleigh; fun_prop

lemma radialLaw_eq (t) :
    radialLaw t = ENNReal.ofReal (2 / t) • Measure.sum fun n => intervalLaw.map (radius t n) :=
  rfl

instance (t) : SFinite (radialLaw t) := by rw [radialLaw_eq]; infer_instance

lemma radius_tail (ht : 0 < t) (hx : 0 < x) (n) :
    intervalLaw.map (radius t n) (Ioi x) =
      ENNReal.ofReal (Theta.f (x / (t * √(2*π))) n) := by
  rw [Measure.map_apply (measurable_radius t n) measurableSet_Ioi, intervalLaw_eq,
    Measure.restrict_apply (measurableSet_Ioi.preimage (measurable_radius ..))]
  set y := x * (n+1:ℝ) / t
  have yp : 0 < y := by unfold y; positivity
  have hf : Theta.f (x / (t * √(2*π))) n = exp (-(y^2)/2) := by
    rw [Theta.f, Theta.c]
    congr 1
    unfold y
    field_simp
    rw [sq_sqrt (by positivity)]
  rw [hf, ← sub_zero (exp _), ← volume_Ioo]
  congr 1
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
  rw [radius, lt_div_iff₀ (by positivity), ← div_lt_iff₀' ht]
  constructor
  · exact fun ⟨h,hu,_⟩ => ⟨hu,(rayleigh_lt hu yp).mp h⟩
  · exact fun ⟨hu,h⟩ => ⟨(rayleigh_lt hu yp).mpr h, hu,
      h.trans_le (exp_le_one_iff.mpr (by nlinarith))⟩

lemma radialLaw_tail (ht : 0 < t) (hx : 0 < x) :
    radialLaw t (Ioi x) =
      ENNReal.ofReal (2 / t * Theta.T (x / (t * √(2*π)))) := by
  rw [radialLaw_eq, Measure.smul_apply, Measure.sum_apply _ measurableSet_Ioi,
    smul_eq_mul, ENNReal.ofReal_mul (by positivity), Theta.T,
    ENNReal.ofReal_tsum_of_nonneg (Theta.f_nonneg _) (Theta.sum_f (by positivity)).summable]
  simp_rw [radius_tail ht hx]

lemma ae_pos_radialLaw (ht : 0 < t) : ∀ᵐ r ∂radialLaw t, 0 < r := by
  rw [radialLaw_eq]
  apply ae_pos_smul
  rw [ae_iff, Measure.sum_apply _ (show MeasurableSet {a : ℝ | ¬0 < a} from (measurableSet_Ioi (a := (0 : ℝ))).compl)]
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  rw [← ae_iff, ae_map_iff (measurable_radius t n).aemeasurable measurableSet_Ioi]
  filter_upwards [intervalLaw_ae] with u hu
  exact div_pos (mul_pos ht (rayleigh_pos hu)) (by positivity)

lemma homogeneousLaw_eq (ht : 0 < t) :
    homogeneousLaw = radialLaw t + ENNReal.ofReal t⁻¹ • defectLaw t := by
  refine eq_of_tail ae_pos_homogeneousLaw
    (ae_add_measure_iff.mpr ⟨ae_pos_radialLaw ht, ae_pos_smul _
      (ae_pos_map (by positivity) Theta.ae_pos_defect)⟩) ?_ ?_
  · intro x hx
    rw [homogeneousLaw_tail hx]
    exact ENNReal.ofReal_lt_top
  · intro x hx
    rw [Measure.add_apply, Measure.smul_apply, homogeneousLaw_tail hx,
      radialLaw_tail ht hx, defectLaw_tail ht hx, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (mul_nonneg (by positivity) (Theta.T_nonneg _))
        (mul_nonneg (by positivity) (Theta.D_nonneg (by positivity)))]
    congr 1
    rw [Theta.D, inv_div, scaleInv]
    field_simp; ring

lemma map_radialLaw {a : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (radialLaw t).map (a * ·) = ENNReal.ofReal a • radialLaw (a*t) := by
  refine eq_of_tail (ae_pos_map ha (ae_pos_radialLaw ht))
    (ae_pos_smul _ (ae_pos_radialLaw (mul_pos ha ht))) ?_ ?_
  · intro x hx
    rw [tail_map ha, radialLaw_tail ht (div_pos hx ha)]
    exact ENNReal.ofReal_lt_top
  · intro x hx
    rw [tail_map ha, radialLaw_tail ht (div_pos hx ha), Measure.smul_apply,
      radialLaw_tail (mul_pos ha ht) hx, smul_eq_mul, ← ENNReal.ofReal_mul ha.le]
    congr 1
    field_simp

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma map_ν {a : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (ν E t).map (a • ·) = ENNReal.ofReal a • ν E (a*t) := by
  rw [ν, map_blend E ha.ne', map_radialLaw ha ht, blend_smul, ν]

def defect (t : ℝ) : Measure E :=
  ENNReal.ofReal t⁻¹ • blend E (defectLaw t)

lemma blend_add (μ ρ : Measure ℝ) [SFinite μ] [SFinite ρ] :
    blend E (μ + ρ) = blend E μ + blend E ρ := by
  unfold blend
  rw [Measure.prod_add, Measure.map_add _ _ (by fun_prop), Measure.restrict_add]

lemma Λ_eq (ht : 0 < t) : Λ E = ν E t + defect E t := by
  rw [Λ_eq_blend, homogeneousLaw_eq ht, blend_add, blend_smul, defect, ν]

lemma defect_univ_le (t) : defect E t univ ≤ ENNReal.ofReal t⁻¹ := by
  rw [defect, Measure.smul_apply, blend, smul_eq_mul]
  apply mul_le_of_le_one_right bot_le
  apply le_trans (Measure.restrict_le_self _)
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]

instance (t) : IsFiniteMeasure (defect E t) :=
  ⟨(defect_univ_le E t).trans_lt ENNReal.ofReal_lt_top⟩

omit [BorelSpace E] in
lemma ν_of_nonpos (ht : t ≤ 0) : ν E t = 0 := by
  rw [ν, blend, radialLaw,
    ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos (by norm_num) ht)]
  simp

lemma ν_le_Λ (t) : ν E t ≤ Λ E := by
  rcases lt_or_ge 0 t with ht|ht
  · rw [Λ_eq E ht]; intro s; rw [Measure.add_apply]; exact le_self_add
  · rw [ν_of_nonpos E ht]; exact bot_le

lemma ν_tail_lt_top (t) {s : ℝ} (hs : 0 < s) :
    ν E t {x | s < ‖x‖} < ∞ :=
  (ν_le_Λ E t _).trans_lt (Λ_tail_lt_top E hs)

instance (t) : SigmaFinite (ν E t) :=
  ⟨⟨⟨spanningSets (Λ E), fun _ => trivial,
    fun n => (ν_le_Λ E t _).trans_lt (measure_spanningSets_lt_top _ n),
    iUnion_spanningSets _⟩⟩⟩

end OAI.NumberTheory.RankCircuits.Momentum
end
end

-- OAI.NumberTheory.RankCircuits.Over.Embeddings
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Over

open NumberField Module

variable {K R ι : Type*} [Field K] [NumberField K] [CommRing R]

variable {S : Type*} [CommRing S] [IsGalois ℚ K]

def atColor (f : R →+* S) (v : K →+* S) (σ : Gal(K/ℚ)) : Over K R →+* S :=
  lift f ((v.comp σ.toAlgHom.toRingHom).comp (algebraMap (𝓞 K) K))

omit [IsGalois ℚ K] in
@[simp] lemma atColor_tmul (f : R →+* S) (v : K →+* S) (σ : Gal(K/ℚ)) (x y) :
    atColor f v σ (TensorProduct.tmul ℤ x y) = f x * v (σ y) :=
  lift_tmul ..

lemma coord_zero_of_colors (f : R →+* S) (v : K →+* S) (x : Over K R)
    (hx : ∀ σ, atColor f v σ x = 0) (i) :
    f (coord (RingOfIntegers.basis K) i x) = 0 := by
  classical
  let d := (integralBasis K).traceDual i
  suffices ∀ y, f (coord (RingOfIntegers.basis K) i y) =
      ∑ σ, atColor f v σ y * v (σ d) by simp [this, hx]
  intro y
  induction y using OAI_S2Pin.TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ h g => simp [h,g, add_mul, Finset.sum_add_distrib]
  | tmul a b =>
    have h := (integralBasis K).traceDual.traceDual_repr_apply
      (algebraMap (𝓞 K) K b) i
    rw [Basis.traceDual_traceDual, integralBasis_repr_apply] at h
    change _ = Algebra.trace ℚ K ((b : K) * d) at h
    have g := trace_eq_sum_automorphisms (K := ℚ) ((b : K) * d)
    rw [← h] at g
    simpa [mul_assoc, Finset.mul_sum] using congrArg (fun z => f a * v z) g

omit [IsGalois ℚ K] in
lemma regular_ofL (K : Type*) [Field K] [NumberField K] {a : R} (ha : IsRegular a) :
    IsRegular (ofL K a) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro x y h
  beta_reduce at h
  exact ext (RingOfIntegers.basis K) fun i => ha.left (by
    beta_reduce
    rw [← coord_ofL_mul, ← coord_ofL_mul, h])

lemma dvd_of_color (f : R →+* S) (v : K →+* S)
    (a : R) (ha : IsRegular a) (hker : ∀ r, a ∣ r ↔ f r = 0)
    (b : Gal(K/ℚ) → Over K R) (hp : ∏ σ, b σ = ofL K a)
    (hb : ∀ σ, atColor f v σ (b σ) = 0) (σ) (x) :
    b σ ∣ x ↔ atColor f v σ x = 0 := by
  classical
  constructor
  · rintro ⟨z,rfl⟩; rw [map_mul, hb, zero_mul]
  intro h
  let c := ∏ τ ∈ Finset.univ.erase σ, b τ
  have e : c * b σ = ofL K a := by
    rw [← hp]
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ _)
  have h' (τ) : atColor f v τ (c * x) = 0 := by
    rw [map_mul]
    by_cases hne : τ = σ
    · subst τ; rw [h,mul_zero]
    obtain ⟨y,hy⟩ : b τ ∣ c := Finset.dvd_prod_of_mem _ (by simp [hne])
    rw [hy,map_mul,hb,zero_mul,zero_mul]

  obtain ⟨z,hz⟩ : ofL K a ∣ c*x :=
    (ofL_dvd (RingOfIntegers.basis K) ..).mpr fun i =>
      (hker _).mpr (coord_zero_of_colors f v _ h' i)
  have hr : IsRegular (c * b σ) := e.symm ▸ regular_ofL K ha
  rw [← e, mul_assoc] at hz
  exact ⟨z,hr.of_mul_left.left hz⟩

end OAI.NumberTheory.RankCircuits.Over
end
end

-- OAI.NumberTheory.RankCircuits.Prism
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField IsLocalRing
variable {K : Type} [Field K] [NumberField K]
  {p : Nat.Primes} {J : ℤ} {v : FinEmb K p}

abbrev WPrism.Shift (J : ℤ) := {j : ℤ // j ≤ J}
abbrev WPrism.Node (K : Type) [Field K] [NumberField K] (J : ℤ) :=
  Shift J × Gal(K/ℚ)

open WPrism
structure PrismRaw (v : FinEmb K p) (J : ℤ) where
  R : Type
  [ring : CommRing R]
  [isDomain : IsDomain R]
  [localRing : IsLocalRing R]
  u : R
  μ : ℝ
  map : R →+* Ainf p
  e : WPrism.Shift J → ℕ
  Xi : WPrism.Shift J → R
  β : WPrism.Node K J → Over K R
  c : WPrism.Node K J → WPrism.Node K J → ℕ

namespace PrismRaw

instance cabLaunchInst0177x1 : (fun {t : Sort _} (_ : t) => t) (@ring) := @ring
instance cabLaunchInst0177x2 : (fun {t : Sort _} (_ : t) => t) (@isDomain) := @isDomain
instance cabLaunchInst0177x3 : (fun {t : Sort _} (_ : t) => t) (@localRing) := @localRing

variable (P : PrismRaw v J)
abbrev T := Over K P.R
abbrev U : P.T := Over.ofL K P.u
def q := Nat.card (P.R ⧸ maximalIdeal P.R)

def ζ (j : Shift J) : P.R →+* Cp p := (W.ghost j.val).comp P.map

def changeColor (v : FinEmb K p) (σ : Gal(K/ℚ)) : FinEmb K p :=
  v.comp σ.toAlgHom.toRingHom

def eval (i : Node K J) : P.T →+* Cp p :=
  Over.lift (P.ζ i.1) ((changeColor v i.2).comp (algebraMap _ _))

@[simp] lemma eval_ofL (i : Node K J) (x : P.R) :
    P.eval i (Over.ofL K x) = P.ζ i.1 x := Over.lift_ofL ..

@[simp] lemma eval_ofR (i : Node K J) (x : 𝓞 K) :
    P.eval i (Over.ofR _ x) = v (i.2 x) := Over.lift_ofR ..

end PrismRaw

structure WPrism (v : FinEmb K p) (J : ℤ) extends PrismRaw v J where
  q_gt : 1 < toPrismRaw.q
  p_prime : Prime (p.val : toPrismRaw.R)
  u_prime : Prime toPrismRaw.u
  p_ndvd : ¬ (p.val : toPrismRaw.R) ∣ toPrismRaw.u
  u_ndvd : ¬ toPrismRaw.u ∣ (p.val : toPrismRaw.R)
  maximal : maximalIdeal toPrismRaw.R = Ideal.span {(p.val : toPrismRaw.R), toPrismRaw.u}
  μ_pos : 0 < toPrismRaw.μ
  teich : W.IsTeich (toPrismRaw.map toPrismRaw.u)
  teich_norm : ‖W.ghost 0 (toPrismRaw.map toPrismRaw.u)‖ = Real.exp (-toPrismRaw.μ)
  e_pos (j) : 0 < toPrismRaw.e j
  e_mul (j) : toPrismRaw.e j * toPrismRaw.μ = (p.val : ℝ) ^ (-j.val) * Real.log p.val

  ζ_lifts (j : Shift J) (x : K) (hx : ‖v x‖ ≤ 1) : ∃ r, toPrismRaw.ζ j r = v x

  Xi_eq (j) : ∃ a b : R, IsUnit a ∧ IsUnit b ∧
    Xi j = p.val * a - u ^ e j * b
  prod_beta (j) : ∏ σ, β (j,σ) = Over.ofL K (Xi j)
  beta_reg (i) : IsRegular (β i)
  beta_dvd (i x) : β i ∣ x ↔ toPrismRaw.eval i x = 0
  U_not (i) : ¬ β i ∣ toPrismRaw.U
  p_not (i) : ¬ β i ∣ (p.val : toPrismRaw.T)
  beta_unit (i x) (h : ‖toPrismRaw.eval i x‖ = 1) :
    ∃ y, β i ∣ x*y - 1
  beta_card (i) : Nat.card (toPrismRaw.T ⧸ Ideal.span {β i, toPrismRaw.U}) = toPrismRaw.q
  c_eq {i k} (hne : i ≠ k) : ∃ a : R, IsUnit a ∧
    β i ∣ β k - toPrismRaw.U ^ c i k * Over.ofL K a
  c_symm (i k) : c i k = c k i
  c_self (i) : c i i = 0
  c_sum (j σ) : (∑ τ, (c (j,σ) (j,τ) : ℝ)) * μ =
    (p.val : ℝ) ^ (-j.val) * diffLog K p
  c_sum_ne (j σ j') (hne : j ≠ j') :
    ∑ τ, c (j,σ) (j',τ) = e (max j j')

  c_residue {i k} (h : 0 < c i k) (m : ℕ) (hm : k.1.val = i.1.val + m)
    (x : K) (hx : ‖v (i.2 x)‖ ≤ 1) :
    ‖v (k.2 x) - v (i.2 x) ^ (p.val ^ m)‖ < 1
  c_norm {i k} (h : 0 < c i k) (x : K) : ‖v (k.2 x)‖ = ‖v (i.2 x)‖
  c_frob (hu : Unram K p) {i k} (h : 0 < c i k) (m : ℕ) (hm : k.1.val = i.1.val + m) :
    k.2 = frobeniusAt v ^ m * i.2

  ram_lb (h : ¬ Unram K p) : Real.log p.val / 2 ≤ diffLog K p

class PrismAPI : Prop where
  fine {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
    (v : FinEmb K p) (J : ℤ) (ε : ℝ) (h : 0 < ε) :
    ∃ P : WPrism v J, P.μ < ε
  local_frac {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (x : K) (hx : ‖v x‖ ≤ 1) :
    ∃ a b : 𝓞 K, ‖v a‖ = 1 ∧ (a : K) * x = b

namespace WPrism
variable (P : WPrism v J)

lemma beta_prime (i) : Prime (P.β i) := by
  have : Nontrivial P.T := (P.eval i).domain_nontrivial
  refine ⟨(P.beta_reg i).ne_zero, ?_, ?_⟩
  · intro h; exact P.p_not i (h.dvd)
  · intro a b; simp [P.beta_dvd]

lemma eval_beta_ne_zero {i k} (hne : i ≠ k) : P.eval i (P.β k) ≠ 0 := by
  obtain ⟨a,ha,h⟩ := P.c_eq hne
  rw [P.beta_dvd, map_sub, sub_eq_zero] at h
  rw [h, map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero _ ((P.beta_dvd ..).not.mp (P.U_not _)))
    ((ha.map _).map _).ne_zero

lemma beta_ndvd {i k} (hne : i ≠ k) : ¬ P.β i ∣ P.β k :=
  (P.beta_dvd ..).not.mpr (P.eval_beta_ne_zero hne)

lemma nat_unit (n : ℕ) (h : ¬ p.val ∣ n) : IsUnit (n : P.R) := by
  rw [← notMem_maximalIdeal]
  intro hn
  have hp : (p.val : P.R) ∈ maximalIdeal P.R := not_not.mp (mt notMem_maximalIdeal.mp P.p_prime.not_isUnit)
  have hc := (p.prop.coprime_iff_not_dvd.mpr h).isCoprime.map (Int.castRingHom P.R)
  simp only [map_natCast] at hc
  obtain ⟨a,b,h⟩ := hc
  exact (notMem_maximalIdeal.mpr isUnit_one) (h ▸ add_mem (Ideal.mul_mem_left _ _ hp)
    (Ideal.mul_mem_left _ _ hn))

lemma c_unram (hu : Unram K p) (j : Shift J) (σ τ : Gal(K/ℚ)) :
    P.c (j,σ) (j,τ) = 0 := by
  by_contra! h
  have eq := P.c_frob hu (Nat.pos_of_ne_zero h) 0 (by simp)
  have : τ = σ := by simpa using eq
  exact h (by rw [this, P.c_self])

lemma c_unram_lt (hu : Unram K p) {j j' : Shift J} (hlt : j < j')
    (m : ℕ) (hm : j'.val = j.val + m) (σ : Gal(K/ℚ)) :
    P.c (j,σ) (j',frobeniusAt v ^ m * σ) = P.e j' := by
  have h := P.c_sum_ne j σ j' hlt.ne
  rw [max_eq_right hlt.le, Finset.sum_eq_single (frobeniusAt v ^ m * σ)] at h
  · exact h
  · intro τ _ hn
    by_contra! hc
    exact hn (P.c_frob hu (Nat.pos_of_ne_zero hc) m hm)
  · simp

end WPrism
end OAI.NumberTheory.RankCircuits
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Local.Coat
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

variable {R : Type} [CommRing R] {x y z a b : R}

def Coat (z x y : R) (m : ℕ) :=
  ∀ n k : ℕ, n + m ≤ k+1 → z^k ∈ box (x^n) y

lemma coat_one (z x : R) : Coat z x 1 0 :=
  fun _ _ _ => box_of_dvd_right _ (one_dvd _)

lemma Coat.insert {m} (h : Coat z x y m) (ha : z ∈ box x a) : Coat z x (a*y) (m+1) := by
  intro n
  induction n with
  | zero =>
    intro k _
    rw [pow_zero]
    exact box_of_dvd _ (one_dvd _)
  | succ n ih =>
    rintro (_|k) hk
    · omega
    have h₁ : x*z^k ∈ box (x^(n+1)) (a*y) := by
      rw [pow_succ', box_comm]
      apply mul_box
      rw [box_comm]
      exact ih k (by omega)
    have h₂ : a*z^k ∈ box (x^(n+1)) (a*y) := mul_box a (h _ _ (by omega))
    obtain ⟨u,v,e⟩ := mem_box.mp ha
    rw [show z^(k+1) = u*(x*z^k) + v*(a*z^k) by linear_combination z^k*e]
    exact add_mem (Ideal.mul_mem_left _ _ h₁) (Ideal.mul_mem_left _ _ h₂)

lemma Coat.ins_pow {m} (h : Coat z x y m) (n : ℕ) (ha : z ∈ box x a) :
    Coat z x (a^n*y) (n+m) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_assoc, add_right_comm n 1 m]
    exact ih.insert ha

lemma coat_pow (ha : z ∈ box x a) (m : ℕ) : Coat z x (a^m) m := by
  simpa using (coat_one _ _).ins_pow m ha

lemma box_pow (h : z ∈ box x y) {n m k : ℕ} (hk : n+m ≤ k+1) :
    z^k ∈ box (x^n) (y^m) := coat_pow h m n k hk

variable {ι : Type} {s : Finset ι}

lemma coat_prod {f : ι → R} (h : ∀ i ∈ s, z ∈ box x (f i)) (m : ι → ℕ) :
    Coat z x (∏ i ∈ s, (f i)^(m i)) (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coat_one z x
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact (ih h.2).ins_pow _ h.1

lemma box_mul (h : a ∈ box x y) (k : b ∈ box x z) : a*b ∈ box x (y*z) := by
  obtain ⟨u,v,rfl⟩ := mem_box.mp h
  obtain ⟨w,t,rfl⟩ := mem_box.mp k
  exact mem_box.mpr ⟨x*u*w+u*z*t+y*v*w, v*t, by ring⟩

lemma box_prod {f g : ι → R} (h : ∀ i ∈ s, f i ∈ box x (g i)) :
    (∏ i ∈ s, f i) ∈ box x (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact box_right x 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact box_mul h.1 (ih h.2)

lemma box_eq {u v : R} (hu : IsUnit u) (hv : IsUnit v) (h : x ∣ y*u-z*v) :
    box x y = box x z := by
  obtain ⟨b,e⟩ := h
  obtain ⟨w,w'⟩ := hu.exists_right_inv
  obtain ⟨t,t'⟩ := hv.exists_right_inv
  exact le_antisymm
    (box_le (box_left x z) (mem_box.mpr ⟨b*w,v*w, by linear_combination w*e-y*w'⟩))
    (box_le (box_left x y) (mem_box.mpr ⟨-(b*t),u*t, by linear_combination -t*e-z*t'⟩))

end OAI.NumberTheory.RankCircuits.WPrism
end
end

-- OAI.NumberTheory.RankCircuits.Scene.Entropy
section
namespace OAI.NumberTheory.RankCircuits.Scene

open Leaf Spectrum
open scoped RealInnerProductSpace

structure Entropy (S : Scene) (P : Type) [Finite P] [Nonempty P] where
  Z {A : Type} (X : P → A) : S.Y
  M {A : Type} (X : P → A) : S.Y
  Z_same {A B : Type} {X : P → A} {Y : P → B} : Same X Y → Z X = Z Y
  M_same {A B : Type} {X : P → A} {Y : P → B} : Same X Y → M X = M Y
  nested {A B : Type} {X : P → A} {Y : P → B} : Factors X Y →
    ∃ (F : Frame S) (x y b : F.E),
      F.apt.y x = Z X ∧ F.apt.y y = Z Y ∧ F.apt.y b = M Y ∧
      ‖x‖ ^ 2 = H X ∧ ‖y‖ ^ 2 = H Y ∧ ‖b‖ ^ 2 = H (@id P) - H Y ∧
      ⟪x, y⟫ = H X ∧ ⟪x, b⟫ = 0
  indep {A B : Type} {X : P → A} {Y : P → B} : Indep X Y →
    ∃ (F : Frame S) (x y : F.E),
      F.apt.y x = Z X ∧ F.apt.y y = Z Y ∧
      ‖x‖ ^ 2 = H X ∧ ‖y‖ ^ 2 = H Y ∧ ⟪x, y⟫ = 0 ∧
      F.apt.y (x+y) = Z (fun p => (X p,Y p)) ∧
      (Function.Injective (fun p => (X p,Y p)) → F.apt.y (-x) = M Y)
  family {I : Type} [Finite I] {A : I → Type} {X : ∀ i, P → A i} : Mutual X →
    ∃ (F : Frame S) (x : I → F.E),
      (∀ i, F.apt.y (x i) = Z (X i)) ∧
      (∀ i, ‖x i‖ ^ 2 = H (X i)) ∧
      (∀ i j, i ≠ j → ⟪x i, x j⟫ = 0) ∧
      ∀ s : Finset I, F.apt.y (∑ i ∈ s, x i) = Z (join X s)

end OAI.NumberTheory.RankCircuits.Scene
end

-- OAI.NumberTheory.RankCircuits.Sharp.Test.Widen
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum
open scoped TensorProduct Pointwise

namespace Widen

variable {S : Scene} {C A : Type*} [CommRing C] [CommRing A] [Algebra C A]
  (K : Type*) [CommRing K] (p : Action S C A) (F : Frame S)

def op (U : Set F.M) : K ⊗[ℤ] A →ₗ[K] K ⊗[ℤ] A :=
  ((p.e F U).restrictScalars ℤ).baseChange K

@[simp]
lemma op_tmul (U : Set F.M) (k : K) (a : A) :
    op K p F U (k ⊗ₜ a) = k ⊗ₜ p.e F U a :=
  LinearMap.baseChange_tmul ..

lemma times {U V W : Set F.M} (hu : IsCell U) (hv : IsCell V)
    (hw : IsCell W) (h : U + V ⊆ W) (a b) :
    op K p F W (op K p F U a * op K p F V b) =
      op K p F U a * op K p F V b := by
  induction a using OAI_S2Pin.TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ ha hb => rw [map_add,add_mul,map_add,ha,hb]
  | tmul =>
    induction b using OAI_S2Pin.TensorProduct.inductionWithZero with
    | zero => simp
    | add _ _ ha hb => rw [map_add,mul_add,map_add,ha,hb]
    | tmul =>
      rw [op_tmul,op_tmul,Algebra.TensorProduct.tmul_mul_tmul,op_tmul,
        p.mul F hu hv hw h (p.idempotent F hu _) (p.idempotent F hv _)]

lemma crossing {G : Frame S} {U V}
    (h : Tandem false F G U V) (a) :
    op K p G V (op K p F U a) = op K p F U a := by
  induction a using OAI_S2Pin.TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,ha,hb]
  | tmul => rw [op_tmul,op_tmul,p.cross h (p.idempotent F h.cell _)]

def action : Action S K (K ⊗[ℤ] A) where
  e := op K p
  univ F a := by
    induction a using OAI_S2Pin.TensorProduct.inductionWithZero <;> simp_all [p.univ]
  empty F a := by
    induction a using OAI_S2Pin.TensorProduct.inductionWithZero <;> simp_all [p.empty]
  cut F _ _ _ h a := by
    induction a using OAI_S2Pin.TensorProduct.inductionWithZero with
    | zero => simp
    | tmul => simp only [op_tmul, ← TensorProduct.tmul_add,p.cut F h]
    | add _ _ ha hb =>
      simp only [map_add]
      rw [add_add_add_comm,ha,hb]
  inter F _ _ hU hV a := by
    induction a using OAI_S2Pin.TensorProduct.inductionWithZero <;> simp_all [p.inter F hU hV]
  one F _ h h0 := by rw [Algebra.TensorProduct.one_def,op_tmul,p.one F h h0]
  one_zero F _ h h0 := by
    rw [Algebra.TensorProduct.one_def,op_tmul,p.one_zero F h h0,TensorProduct.tmul_zero]
  mul F _ _ _ hu hv hw h _ _ ha hb := by
    rw [← ha, ← hb]
    exact times K p F hu hv hw h _ _
  cross h _ ha := by
    rw [← ha]
    exact crossing K p _ h _

lemma tmul (U : Set F.M) (k : K) (a : A) :
    (action K p).e F U (k ⊗ₜ a) = k ⊗ₜ p.e F U a :=
  op_tmul ..

end Widen

end OAI.NumberTheory.RankCircuits.Sharp
end
end

-- OAI.NumberTheory.RankCircuits.Sharp.Tripods
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum

abbrev Axis := Fin 7

structure Tripods (S : Scene) where
  ray : Axis → Fin 3 → S.Y
  line : ∀ (i : Axis) (r s : Fin 3), r ≠ s →
    ∃ a : S.Apt ℝ, a.y 1 = ray i r ∧ a.y (-1) = ray i s
  pair : ∀ (i j : Axis), i ≠ j → ∀ (r s r' s' : Fin 3), r ≠ s → r' ≠ s' →
    ∃ (G : Frame S) (x y : G.E), x ≠ 0 ∧ y ≠ 0 ∧
      G.apt.y x = ray i r ∧ G.apt.y (-x) = ray i s ∧
      G.apt.y y = ray j r' ∧ G.apt.y (-y) = ray j s'

end OAI.NumberTheory.RankCircuits.Sharp
end
end

-- OAI.NumberTheory.RankCircuits.Spectrum.Model
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectrum

structure Model (S : Scene) (K : Type) [NormedField K] where
  A : Type*
  [normed : NormedCommRing A]
  [complete : CompleteSpace A]
  [ultra : IsUltrametricDist A]
  [algebra : NormedAlgebra K A]
  unit : ‖(1 : A)‖ ≤ 1
  power (a : A) (n : ℕ) (hn : 0 < n) : ‖a ^ n‖ = ‖a‖ ^ n
  act : Action S K A
  contraction (F : Frame S) {U : Set F.M} (h : IsCell U) (a : A) :
    ‖act.e F U a‖ ≤ ‖a‖

instance cabLaunchInst0030x1 : (fun {t : Sort _} (_ : t) => t) (@Model.normed) := @Model.normed
instance cabLaunchInst0030x2 : (fun {t : Sort _} (_ : t) => t) (@Model.complete) := @Model.complete
instance cabLaunchInst0030x3 : (fun {t : Sort _} (_ : t) => t) (@Model.ultra) := @Model.ultra
instance cabLaunchInst0030x4 : (fun {t : Sort _} (_ : t) => t) (@Model.algebra) := @Model.algebra

inductive Word (S : Scene) (K : Type) (α : Type)
| leaf (f : α → K)
| add : Word S K α → Word S K α → Word S K α
| mul : Word S K α → Word S K α → Word S K α
| cut (F : Frame S) (U : Set F.M) (h : IsCell U) : Word S K α → Word S K α

universe u

variable {S : Scene} {K α β γ : Type}
namespace Word

def map (x : α → β) : Word S K β → Word S K α
| .leaf f => .leaf (f ∘ x)
| .add v w => .add (v.map x) (w.map x)
| .mul v w => .mul (v.map x) (w.map x)
| .cut F U h w => .cut F U h (w.map x)

lemma map_map (x : α → β) (y : β → γ) (w : Word S K γ) :
    (w.map y).map x = w.map (y ∘ x) := by
  induction w <;> simp [map, *, Function.comp_assoc]

@[simp] lemma map_id (w : Word S K α) : w.map id = w := by
  induction w <;> simp [map, *]

def All (p : (α → K) → Prop) : Word S K α → Prop
| .leaf f => p f
| .add v w => v.All p ∧ w.All p
| .mul v w => v.All p ∧ w.All p
| .cut _ _ _ w => w.All p

lemma all_map (p) (x : α → β) (w : Word S K β) :
    (w.map x).All p ↔ w.All (fun f => p (f ∘ x)) := by
  induction w <;> simp [map, All, *]

lemma all_of_forall {p} (h : ∀ f, p f) (w : Word S K α) : w.All p := by
  induction w <;> simp [All, *]

end Word

variable [NormedField K]

structure Model.Symbol (M : Model S K) (α : Type) where
  val : (α → K) →ₐ[K] M.A
  bound (f) {c} (hc : 0 ≤ c) (hf : ∀ a, ‖f a‖ ≤ c) : ‖val f‖ ≤ c

namespace Model.Symbol
variable {M : Model S K} (x : M.Symbol α)

def eval (x : M.Symbol α) : Word S K α → M.A
| .leaf f => x.val f
| .add v w => x.eval v + x.eval w
| .mul v w => x.eval v * x.eval w
| .cut F U _ w => M.act.e F U (x.eval w)

def map (f : α → β) : M.Symbol β where
  val := x.val.comp (AlgHom.pi fun a => Pi.evalAlgHom _ _ (f a))
  bound g _ hc h := x.bound (g ∘ f) hc fun _ => h _

lemma val_map (f : α → β) (g) : (x.map f).val g = x.val (g ∘ f) := rfl

lemma eval_map (f : α → β) (w) : (x.map f).eval w = x.eval (w.map f) := by
  induction w <;> simp only [eval, *, Word.map, val_map]

end Model.Symbol

def Realizable (N : Word S K α → ℝ) : Prop :=
  ∃ (M : Model.{u} S K) (x : M.Symbol α), ∀ w, ‖x.eval w‖ = N w

lemma Realizable.map {N : Word S K α → ℝ} (h : Realizable.{u} N) (f : α → β) :
    Realizable.{u} (N ∘ Word.map f) := by
  obtain ⟨M,x,h⟩ := h
  exact ⟨M,x.map f,fun w => by rw [Model.Symbol.eval_map, h, Function.comp_apply]⟩

def ModelCompact (S : Scene) (K : Type) [NormedField K] : Prop :=
  ∀ (α : Type) [Finite α],
    IsCompact {N : Word S K α → ℝ | Realizable.{1} N}

end OAI.NumberTheory.RankCircuits.Spectrum
end
end
