import Mathlib
import Conjectures.Erdos.P89.ExceptionalCount

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- SignificantSet -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

open Passing
variable {ω ε C₀ c₀ ξ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def connect (i : ℂ × (ι → F.K)) (y : ℂ) := q.accepts (q.label y-i)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def links := graph P P q.label q.connect
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def holes := graph P P q.label (complement q.connect)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def missing (A : Finset ℂ) := graph A A q.label (complement q.connect)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mem_links : s ∈ q.links ↔ (s.1 ∈ P ∧ s.2 ∈ P) ∧ q.paired s.2 s.1 := graph_mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mem_missing : s ∈ q.missing A ↔ (s.1 ∈ A ∧ s.2 ∈ A) ∧ ¬q.paired s.2 s.1 := graph_mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mem_holes : s ∈ q.holes ↔ (s.1 ∈ P ∧ s.2 ∈ P) ∧ ¬q.paired s.2 s.1 := graph_mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem links_add : (q.links.card:ℝ)+q.holes.card = (P.card:ℝ)^2 := by
  rw [sq]; exact graph_add .. 

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem hits_add (h : D ⊆ P ×ˢ P) : hits D q.links + hits D q.holes = D.card :=
  (hits_split D P P q.label q.connect).symm.trans (hits_full h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem accepts_unique {i j : ℂ × (ι → F.K)} (hi : q.accepts i) (hj : q.accepts j)
    (he : i.1 = j.1) : i = j := by
  rcases i with ⟨u,v⟩; rcases j with ⟨w,x⟩
  change u=w at he; subst w
  obtain ⟨_,hi,he⟩ := hi
  obtain ⟨_,hj,he'⟩ := hj
  have hh : v = x := add_left_cancel (he.trans he'.symm)
  exact Prod.ext rfl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rows_bound : rows P (P.image q.label) q.connect ≤ exp K * P.card := by
  refine rows_le fun y _ => le_trans (Nat.cast_le.mpr ?_) q.offsets
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    exact q.chart.mem _ hx
  intro i hi j hj he
  have h : q.label y-i = q.label y-j := q.accepts_unique
    (mem_filter.mp hi).2 (mem_filter.mp hj).2 (by simp [he])
  exact sub_right_inj.mp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem count_links (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε) :
    hits D q.links ≤ ω * (C*q.links.card+ε*(1+exp K)*(P.card:ℝ)^2) :=
  hu.subgraph hω hε (Subset.refl _) q.rows_bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem count_holes (hu : Upper P D ω C (δ*δ)) (hl : Lower P D ω c₀ (δ*δ))
    (hω : 0 ≤ ω) (hc : 0 ≤ C) (hc₀ : 0 ≤ c₀) (hδ : 0 ≤ δ) (hd : δ ≤ 1) :
    ω*(c₀*q.holes.card) ≤ 2*hits D q.holes + ω*(δ*(C*exp K+exp K+5)*(P.card:ℝ)^2) :=
  graph_coverage hu hl hω hc hc₀ hδ hd (exp_pos _).le q.rows_bound

end Setup

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

open Passing
variable {ω ε C₀ c₀ ξ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def labelPrice (K Z : ℝ) := K + K*(Z+7)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def codes (ι : Type) [Fintype ι] [DecidableEq ι] (Z : ℝ) :=
  Fintype.piFinset (fun _ : ι => interval ⌈2*exp Z⌉₊)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem short_code (hx : x ∈ P) :
    q.pivot.tag (q.chart.coeff x) ∈ (codes ι Z).image q.pivot.tag := by
  let y := mask ℤ (short q.chart.M Z) (q.chart.coeff x)
  have he : ints F y = mask F.K (short q.chart.M Z) (ints F (q.chart.coeff x)) := by
    ext i
    by_cases hi : i ∈ short q.chart.M Z <;> simp [y,mask,ints,hi]
  refine mem_image.mpr ⟨y,?_,by rw [Pivot.tag, he, Pivot.project_mask]; rfl⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  apply interval_of_abs
  by_cases hi : i ∈ short q.chart.M Z
  · simpa [y,mask,hi] using (q.chart.bound _ hx i).trans
      (mul_le_mul_of_nonneg_left (mem_short.mp hi).le (by norm_num : (0:ℝ) ≤ 2))
  simp [y,mask,hi]; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem label_bound : ((P.image q.label).card:ℝ) ≤ exp (labelPrice K Z) := by
  have h : P.image q.label ⊆ q.chart.A ×ˢ (codes ι Z).image q.pivot.tag := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨q.chart.mem _ hx,q.short_code hx⟩
  refine (Nat.cast_le.mpr (card_le_card h)).trans ?_
  rw [card_product,Nat.cast_mul,labelPrice,exp_add]
  apply mul_le_mul q.offsets _ (Nat.cast_nonneg _) (exp_pos _).le
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [codes,Fintype.card_piFinset, prod_const, card_univ,interval_count,Nat.cast_pow]
  push_cast
  have hz := q.Z_nonneg
  have hi : 2*(⌈2*exp Z⌉₊:ℝ)+1 ≤ exp (Z+7) := by
    rw [exp_add]
    have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*exp Z)
    nlinarith [one_le_exp hz,add_one_le_exp 7]
  refine (pow_le_pow_left₀ (by positivity) hi _).trans ?_
  rw [← exp_nat_mul]
  gcongr
  exact q.rank

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem count_missing (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε) (ha : A ⊆ P) :
    hits D (q.missing A) ≤ ω * (C*(q.missing A).card +
      ε*(1+exp (labelPrice K Z))*P.card*A.card) :=
  hu.fine hω hε ha (complement q.connect) q.label_bound

end Setup

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

open Passing
variable {ω ε C₀ c₀ ξ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem many_links (hρ : 0 < ρ) (hl : ρ*(P.card:ℝ)^2 ≤ q.links.card) :
    q.line ∧ ∃ Q ⊆ P, ρ*P.card ≤ Q.card ∧ ∃ t, ∀ z ∈ Q, q.pivot.Good (z-t) := by
  have hn : (0:ℝ) < P.card := by exact_mod_cast q.small.nonempty.card_pos
  have he : ∀ s ∈ q.links, s.1 ∈ P := fun _ hs => (q.mem_links.mp hs).1.1
  obtain ⟨E,hE,hc,hf⟩ := Spatial.popular_fiber (f := Prod.fst) he hn le_rfl
    (mul_pos hρ hn).le (by rw [mul_assoc, ← sq]; exact hl)
  have h0 : (0:ℝ) < E.card := lt_of_lt_of_le (mul_pos hρ hn) hc
  obtain ⟨s,hs⟩ := card_pos.mp (by exact_mod_cast h0 : 0 < E.card)
  have hi : Set.InjOn Prod.snd (E : Set Segment) :=
    fun _ h _ h' h'' => Prod.ext (hf _ h _ h') h''
  refine ⟨(q.mem_links.mp (hE hs)).2.1,E.image Prod.snd,?_,?_,s.1,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (q.mem_links.mp (hE hx)).1.2
  · rwa [card_image_of_injOn hi]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hm,hp⟩ := q.mem_links.mp (hE hx)
  rw [hf s hs x hx]
  exact q.paired_good (mem_product.mpr hm) hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem box (hρ : 0 < ρ) (hl : ρ*(P.card:ℝ)^2 ≤ q.links.card)
    (hs : Source P U F H X) (hx : 0 ≤ X)
    (ht : (Fintype.card ι:ℝ)*F.degree+1 ≤ exp (reducedPrice (Fintype.card ι) a Z))
    (hd : frameCost F (F.degree*H) ≤ T) (hT : a ≤ T)
    (hq : exp (rayPrice F (Fintype.card ι) q.k H X a Z) ≤ ρ * exp T) :
    ∃ Q ⊆ P, ρ*P.card ≤ Q.card ∧ Nonempty (BoxData Q F T) := by
  obtain ⟨hr,Q,hQ,hc,t,hw⟩ := q.many_links hρ hl
  refine ⟨Q,hQ,hc,ray_box q.chart q.pivot hr q.long hs q.small q.H_nonneg hx q.a_nonneg
    q.Z_nonneg ht hd hT ?_ hw⟩
  exact (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hc (exp_pos _).le)

end Setup

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open Passing
variable {ω ε C₀ c₀ ξ : ℝ} {Γ : Finset Motion} {V₀ : Motion → Finset Segment}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Record := (_ : Motion) × Segment
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def feature (x : Record) := (x.1.u,vec x.2)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def matched (x : Record) := (x.2.1,x.1.act x.2.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem identify (x y : Record) (he : feature x = feature y) (hm : matched x = matched y) :
    x = y := by
  rcases x with ⟨⟨u,v⟩,x,y₁⟩
  rcases y with ⟨⟨w,t⟩,z,a⟩
  simp only [feature,matched,act,vec,Prod.mk.injEq] at he hm
  obtain ⟨rfl,he⟩ := he
  obtain ⟨rfl,hm⟩ := hm
  rw [add_right_inj] at hm
  rw [sub_left_inj] at he
  subst a; subst t; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem domain_count (hs : ∀ g ∈ Γ, ∀ s ∈ V₀ g, s.1 ∈ domain P g)
    (hh : (((Γ.sigma V₀).image feature).card:ℝ) ≤ N) :
    ∑ g ∈ Γ, ((V₀ g).card:ℝ) ≤ N*(P.card:ℝ)^2 := by
  let T := Γ.sigma V₀
  have he : T.card ≤ ((T.image feature) ×ˢ (P ×ˢ P)).card := by
    refine card_le_card_of_injOn (fun x => (feature x,matched x)) ?_ ?_
    · intro x hx
      obtain ⟨hg,hs'⟩ := mem_sigma.mp hx
      exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_product.mpr
        (mem_domain.mp (hs x.1 hg x.2 hs'))⟩
    intro x _ y _ h
    exact identify x y (Prod.mk.inj h).1 (Prod.mk.inj h).2
  rw [card_product,card_product,← sq] at he
  rw [← Nat.cast_sum, ← card_sigma]
  exact (Nat.cast_le.mpr he).trans (by
    rw [Nat.cast_mul,Nat.cast_pow]; exact mul_le_mul_of_nonneg_right hh (sq_nonneg _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem linear_count (P : Finset ℂ) (hh : ∀ g ∈ Γ, g.u ∈ U) :
    ∑ g ∈ Γ, mass P g ≤ (U.card:ℝ)*(P.card:ℝ)^2 := by
  have he : ∑ g ∈ Γ, Motion.k P g ≤ U.card*P.card^2 := by
    rw [← sum_fiberwise_of_maps_to (g := Motion.u) hh]
    refine (sum_le_sum (g := fun _ => P.card^2) ?_).trans ?_
    · intro u _
      exact first_moment _ _ u fun g h => (mem_filter.mp h).2
    rw [sum_const,smul_eq_mul]
  unfold mass
  exact_mod_cast he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mass_pos (P : Finset ℂ) (g : Motion) : 0 ≤ mass P g := Nat.cast_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem domain_sub (P : Finset ℂ) (g : Motion) : domain P g ⊆ P := filter_subset ..
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open Passing
variable {ω ε C₀ c₀ ξ : ℝ} {Γ : Finset Motion} {V₀ : Motion → Finset Segment}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem act_first (h : c ∈ Motion.all P) : c.1.1 ∈ domain P (ofPair c) ∧
    (ofPair c).act c.1.1 = c.2.1 := by
  obtain ⟨he,hh⟩ := mem_matchesOf.mp (left_mem h)
  obtain ⟨hl,hr⟩ := mem_product.mp he
  exact ⟨mem_domain.mpr ⟨hl,hh.symm ▸ hr⟩,hh⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem act_second (h : c ∈ Motion.all P) : c.1.2 ∈ domain P (ofPair c) ∧
    (ofPair c).act c.1.2 = c.2.2 := by
  obtain ⟨he,hh⟩ := mem_matchesOf.mp (right_mem h)
  obtain ⟨hl,hr⟩ := mem_product.mp he
  exact ⟨mem_domain.mpr ⟨hl,hh.symm ▸ hr⟩,hh⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mass_lower (h : c ∈ Motion.all P) : 2 ≤ mass P (ofPair c) := by
  have hn := (mem_offDiag.mp (mem_comparisons.mp h).1).2.2
  have hh : {c.1.1,c.1.2} ⊆ domain P (ofPair c) :=
    insert_subset (act_first h).1 (singleton_subset_iff.mpr (act_second h).1)
  have he := card_le_card hh
  rw [card_pair hn] at he
  unfold mass Motion.k
  exact_mod_cast he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem same_motion {d : Comparison} (h : c ∈ Motion.all P) (h' : d ∈ Motion.all P)
    (he : ofPair c = ofPair d) (hs : c.1 = d.1) : c = d := by
  refine Prod.ext hs (Prod.ext ?_ ?_)
  · rw [← (act_first h).2, he, hs,(act_first h').2]
  · rw [← (act_second h).2, he, hs,(act_second h').2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem comparison_sum (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ D)
    (hh : ∀ c ∈ S, c.1 ∈ V₀ (ofPair c)) :
    (S.card:ℝ) ≤ ∑ g ∈ S.image ofPair, hits D (V₀ g) := by
  have he : Set.MapsTo ofPair ↑S ↑(S.image ofPair) :=
    fun _ h => mem_image_of_mem _ h
  rw [card_eq_sum_card_fiberwise he,Nat.cast_sum]
  apply sum_le_sum
  intro g _
  refine Nat.cast_le.mpr (card_le_card_of_injOn Prod.fst ?_ ?_)
  · intro c h
    obtain ⟨hc,rfl⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨hd c hc,hh c hc⟩
  intro c hc d h' he'
  obtain ⟨hc,hec⟩ := mem_filter.mp hc
  obtain ⟨hd,hed⟩ := mem_filter.mp h'
  exact same_motion (hs hc) (hs hd) (hec.trans hed.symm) he'
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

open Passing
variable {ω ε C₀ c₀ ξ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cost_raw {Γ : Finset Motion}
    (hg : ∀ g ∈ Γ, g.u ∈ U ∧ ¬Limited F g.u b) :
    ∑ g ∈ Γ, ((q.missing (domain P g)).card:ℝ) ≤ exp (204*K-b/32)*(P.card:ℝ)^3 := by
  let V₀ := fun g => q.missing (domain P g)
  have hs : ∀ g ∈ Γ, ∀ s ∈ V₀ g, s.1 ∈ domain P g :=
    fun _ _ _ h => (q.mem_missing.mp h).1.1
  have he : ∀ x ∈ (Γ.sigma V₀).image feature, q.counted x.1 x.2 := by
    intro x hx
    obtain ⟨⟨g,s⟩,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hg',h⟩ := mem_sigma.mp hy
    obtain ⟨⟨hp,ht⟩,hn⟩ := q.mem_missing.mp h
    obtain ⟨hp,hp'⟩ := mem_domain.mp hp
    obtain ⟨ht,ht'⟩ := mem_domain.mp ht
    have ha : (g.act s.1, g.act s.2) ∈ P ×ˢ P := mem_product.mpr ⟨hp',ht'⟩
    exact q.register (s := s) (mem_product.mpr ⟨hp,ht⟩) ha (hg g hg').1 (hg g hg').2
      (by simp [feature,vec,act,mul_sub]) hn
  refine (domain_count hs (q.exceptional_count he)).trans ?_
  exact le_of_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem middle_cost (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε) (hc : 0 ≤ C)
    (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ D)
    (hh : ∀ c ∈ S, (ofPair c).u ∈ U ∧ ¬Limited F (ofPair c).u b ∧ ¬q.paired c.1.2 c.1.1) :
    (S.card:ℝ) ≤ ω * (C*exp (204*K-b/32) + ε*(1+exp (labelPrice K Z))*U.card) * (P.card:ℝ)^3 := by
  let Γ := S.image ofPair
  have hg : ∀ g ∈ Γ, g.u ∈ U ∧ ¬Limited F g.u b := by
    intro g h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact ⟨(hh _ hc).1,(hh _ hc).2.1⟩
  have h1 := q.cost_raw hg
  have h2 := linear_count P (Γ := Γ) (U := U) fun g h => (hg g h).1
  have he := comparison_sum (V₀ := fun g => q.missing (domain P g)) hs hd fun c h =>
    q.mem_missing.mpr ⟨⟨(act_first (hs h)).1,(act_second (hs h)).1⟩,(hh c h).2.2⟩
  have h3 := sum_le_sum (s := Γ) (fun g _ => q.count_missing hu hω hε (domain_sub P g))
  simp only [← mul_sum,sum_add_distrib] at h3
  refine (he.trans h3).trans ?_
  have h4 := mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ ε*(1+exp (labelPrice K Z))*P.card)
  unfold mass Motion.k at h4
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hc) h4) hω).trans ?_
  exact le_of_eq (by ring)

end Setup

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open Passing
variable {ω ε C₀ c₀ ξ : ℝ} {Γ : Finset Motion} {V₀ : Motion → Finset Segment}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem domain_pairs (hu : Upper P D ω C ε) (hs : S ⊆ Motion.all P)
    (hd : ∀ c ∈ S, c.1 ∈ D) :
    (S.card:ℝ) ≤ ω*(C*(∑ g ∈ S.image ofPair, mass P g ^ 2) +
      2*ε*P.card*(∑ g ∈ S.image ofPair, mass P g)) := by
  have he := comparison_sum (V₀ := fun g => domain P g ×ˢ domain P g)
    hs hd (fun c h => mem_product.mpr ⟨(act_first (hs h)).1,(act_second (hs h)).1⟩)
  have hf (g : Motion) : hits D (domain P g ×ˢ domain P g) ≤
      ω*(C*mass P g ^ 2 + 2*ε*P.card*mass P g) := by
    refine (hu _ (domain_sub P g) _ (domain_sub P g)).trans ?_
    unfold mass Motion.k
    exact le_of_eq (by ring)
  refine he.trans ((sum_le_sum fun g _ => hf g).trans ?_)
  simp only [← mul_sum,sum_add_distrib]; exact le_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem height_count (hh : ∀ g ∈ Γ, Limited F g.u H) (hH : 0 ≤ H) :
    ((Γ.image Motion.u).card:ℝ) ≤ exp ((F.degree+1)*(H+101)) := by
  apply count_estimate _ hH
  intro u hu
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hu
  exact hh _ hg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem few_matches (hm : ∀ g ∈ Γ, mass P g ≤ exp (-X)*P.card)
    (hr : ∀ g ∈ Γ, g.u ∈ U) :
    ∑ g ∈ Γ, mass P g ^ 2 ≤ exp (-X)*U.card*(P.card:ℝ)^3 := by
  have hh := linear_count P hr
  calc
    _ ≤ ∑ g ∈ Γ, exp (-X)*P.card*mass P g := sum_le_sum fun g hg => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hm g hg) (mass_pos ..)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (le_of_eq (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem many_matches (hC : SparseCount C) (hc : 0 ≤ C) (hn : 2 ≤ P.card)
    (hx : 0 ≤ X) (hu : ∀ g ∈ Γ, ‖g.u‖ = 1)
    (hm : ∀ g ∈ Γ, 2 ≤ mass P g ∧ exp (-X)*P.card ≤ mass P g) :
    ∑ g ∈ Γ, mass P g ^ 2 ≤ 8*C*(1+X)*(P.card:ℝ)^3 := by
  let v := max 2 (exp (-X)*P.card)
  have hn' : (2:ℝ) ≤ P.card := by exact_mod_cast hn
  have hv : v ≤ P.card := max_le hn'
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (exp_le_one_iff.mpr (by linarith)))
  have he := (hC.full_band hc hu (le_max_left ..) hv (fun g h => ⟨max_le (hm g h).1
    (hm g h).2, mass_le _ _⟩)).1
  have hpos : (0:ℝ) < P.card := by linarith
  have ht := log_le_log (by positivity : 0 < exp (-X)*P.card) (le_max_right 2 _)
  rw [log_mul (exp_pos _).ne' hpos.ne',log_exp] at ht
  have hl : 1+log P.card-log v ≤ 1+X := by unfold v; linarith
  exact he.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans (le_of_eq (by ring)))
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open Passing
variable {ω ε C₀ c₀ ξ : ℝ} {Γ : Finset Motion} {V₀ : Motion → Finset Segment}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem moment_cost (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε) (hc : 0 ≤ C)
    (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ D)
    (hr : ∀ g ∈ S.image ofPair, g.u ∈ U)
    (hh : ∑ g ∈ S.image ofPair, mass P g ^ 2 ≤ d*(P.card:ℝ)^3) :
    (S.card:ℝ) ≤ ω*(C*d+2*ε*U.card)*(P.card:ℝ)^3 := by
  have he := mul_le_mul_of_nonneg_left (linear_count P hr) (by positivity : 0 ≤ 2*ε*P.card)
  exact (domain_pairs hu hs hd).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hh hc) he) hω).trans (le_of_eq (by ring)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tailCost (C ε X H : ℝ) := (C*exp (-X)+2*ε)*exp H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem comparisons_few (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε) (hc : 0 ≤ C)
    (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ D)
    (hr : ∀ c ∈ S, (ofPair c).u ∈ U)
    (hm : ∀ c ∈ S, mass P (ofPair c) ≤ exp (-X)*P.card)
    (hh : (U.card:ℝ) ≤ exp H) :
    (S.card:ℝ) ≤ ω*tailCost C ε X H*(P.card:ℝ)^3 := by
  have hr' : ∀ g ∈ S.image ofPair, g.u ∈ U := by
    rintro g h; obtain ⟨c,hc,rfl⟩ := mem_image.mp h; exact hr c hc
  refine (moment_cost hu hω hε hc hs hd hr' (few_matches (X := X) ?_ hr')).trans ?_
  · rintro g h; obtain ⟨c,hc,rfl⟩ := mem_image.mp h; exact hm c hc
  rw [← mul_assoc C,← add_mul]
  unfold tailCost
  gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem comparisons_small (hC : SparseCount C₀) (hc₀ : 0 ≤ C₀) (hn : 2 ≤ P.card)
    (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε) (hc : 0 ≤ C)
    (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ D)
    (hx : 0 ≤ X) (hb : 0 ≤ b) (hr : ∀ c ∈ S, Limited F (ofPair c).u b) :
    (S.card:ℝ) ≤ ω*(8*C*C₀*(1+X)+tailCost C ε X ((F.degree+1)*(b+101)))*(P.card:ℝ)^3 := by
  let Γ := S.image ofPair
  let U := Γ.image Motion.u
  have ht : ∀ g ∈ Γ, ‖g.u‖ = 1 ∧ 2 ≤ mass P g ∧ Limited F g.u b := by
    intro g h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact ⟨Motion.unit (hs hc),mass_lower (hs hc),hr c hc⟩
  have hh := height_count (Γ := Γ) (fun g h => (ht g h).2.2) hb
  let small := fun g => mass P g ≤ exp (-X)*P.card
  have he : ∀ g ∈ Γ, g.u ∈ U := fun g hg => mem_image_of_mem _ hg
  have h1 := few_matches (Γ := Γ.filter small)
    (P := P) (X := X) (fun g h => (mem_filter.mp h).2) (fun g h => he g (mem_filter.mp h).1)
  have h2 := many_matches (Γ := Γ.filter (fun g => ¬small g)) hC hc₀ hn hx
    (fun g h => (ht g (mem_filter.mp h).1).1)
    (fun g h => ⟨(ht g (mem_filter.mp h).1).2.1,le_of_not_ge (mem_filter.mp h).2⟩)
  have h3 := add_le_add h1 h2
  rw [sum_filter_add_sum_filter_not, ← add_mul] at h3
  refine (moment_cost hu hω hε hc hs hd he h3).trans ?_
  have h4 : (U.card:ℝ) ≤ exp ((F.degree+1)*(b+101)) := hh
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ C*exp (-X)+2*ε)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hω) (by positivity)
  unfold tailCost
  linarith only [h5]
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open Passing
variable {ω ε C₀ c₀ ξ : ℝ} {Γ : Finset Motion} {V₀ : Motion → Finset Segment}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rotation (c : Comparison) := (ofPair c).u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def used (P : Finset ℂ) (S : Finset Comparison) (X : ℝ) :=
  insert 1 ((S.filter fun c => exp (-X)*P.card ≤ mass P (ofPair c)).image rotation)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem used_of_mem (h : c ∈ S) (hx : rotation c ∉ used P S X) :
    mass P (ofPair c) ≤ exp (-X)*P.card := by
  by_contra! ht
  exact hx (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨h,ht.le⟩)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem used_mem (h : u ∈ used P S X) :
    u = 1 ∨ ∃ c ∈ S, exp (-X)*P.card ≤ mass P (ofPair c) ∧ rotation c = u := by
  rw [used,mem_insert,mem_image] at h
  exact h.imp_right fun ⟨c,hc,he⟩ => ⟨c,(mem_filter.mp hc).1,(mem_filter.mp hc).2,he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem used_limited (hh : ∀ c ∈ S, Limited G (rotation c) H) (hH : 0 ≤ H)
    (h : u ∈ used P S X) : Limited G u H := by
  rcases used_mem h with rfl|⟨c,hc,_,rfl⟩
  · exact Limited.one.mono hH
  exact hh _ hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem used_unit (hs : S ⊆ Motion.all P) (h : u ∈ used P S X) : ‖u‖ = 1 := by
  rcases used_mem h with rfl|⟨c,hc,_,rfl⟩
  · simp
  exact Motion.unit (hs hc)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem used_early (P : Finset ℂ) (S : Finset Comparison) (G : StableField) (J X : ℝ) :
    (((used P S X).image (early G J)).card:ℝ) ≤
      ((S.image (early G J ∘ rotation)).card:ℝ)+1 := by
  have he : (used P S X).image (early G J) ⊆ insert (early G J 1)
      (S.image (early G J ∘ rotation)) := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rcases used_mem hu with rfl|⟨c,hc,_,rfl⟩
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_image_of_mem (early G J ∘ rotation) hc)
  exact_mod_cast (card_le_card he).trans (card_insert_le ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem used_hit (hs : S ⊆ Motion.all P) (hx : 0 ≤ X)
    (h : u ∈ used P S X) : Hit P u X := by
  have hu := nz_of_unit (used_unit hs h)
  rcases used_mem h with rfl|⟨c,hc,hh,rfl⟩
  · exact Hit.unit _ hx
  let g := ofPair c
  have he : Function.Injective g.act := affine_inj hu _
  refine ⟨g.v, (domain P g).image g.act,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hy
    exact (mem_domain.mp hx').2
  · exact image_subset_image (f := g.act) (domain_sub P g)
  rw [card_image_of_injective _ he]
  have hm := mul_le_mul_of_nonneg_left hh (exp_pos X).le
  rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] at hm
  exact hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem used_field (hs : S ⊆ Motion.all P) (hx : 0 ≤ X)
    (hh : ∀ c ∈ S, Limited G (rotation c) H) (hH : 0 ≤ H) :
    ∃ F, F.K ≤ G.K ∧ F.degree ≤ G.degree ∧ Source P (used P S X) F H X := by
  have hl : ∀ u ∈ used P S X, Limited G u H := fun _ h => used_limited hh hH h
  obtain ⟨F,hf,hd,hg⟩ := generate (fun u h => (hl u h).mem) (fun _ h => used_unit hs h)
  exact ⟨F,hf,hd,hg,mem_insert_self ..,fun _ h => nz_of_unit (used_unit hs h),
    fun u h => limited_down hf (hg.1 u h) (hl u h),fun _ h => used_hit hs hx h⟩
end Erdos89.Rotation

end
end


/- GroupingBox -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open Growth

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem uniform_param {α : Type*} {P₀ : ℝ → α → Prop}
    (size : α → ℝ) (hsize : ∀ i, 0 ≤ size i) (ha : 0 < a)
    (h : ∀ f : ℝ → α, Rate (fun x => size (f x)) a → ∀ᶠ x in atTop, P₀ x (f x)) :
    ∀ᶠ x in atTop, ∀ i, size i ≤ exp (a*x) → P₀ x i := by
  rcases isEmpty_or_nonempty α with he|hc
  · exact Eventually.of_forall fun _ i => isEmptyElim i
  let c := Classical.choice hc
  have ht (x : ℝ) : ∃ i, (size i ≤ exp (a*x) ∨ i = c) ∧
      (P₀ x i → ∀ j, size j ≤ exp (a*x) → P₀ x j) := by
    by_cases hc : ∀ j, size j ≤ exp (a*x) → P₀ x j
    · exact ⟨c,Or.inr rfl,fun _ => hc⟩
    push Not at hc
    obtain ⟨j,hj,hk⟩ := hc
    exact ⟨j,Or.inl hj,fun h => (hk h).elim⟩
  choose f hf hg using ht
  have hr : Rate (fun x => size (f x)) a := by
    intro b hb
    filter_upwards [grows (ha.trans hb) (size c), eventually_ge_atTop 0] with x hx hx'
    rw [abs_of_nonneg (hsize _)]
    rcases hf x with h|h
    · exact h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx'))
    · rwa [h]
  exact (h f hr).mono fun x hx => hg x hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem uniform_field {P₀ : ℝ → StableField → Prop} (ha : 0 < a)
    (h : ∀ f : ℝ → StableField, Rate (fun x => ((f x).degree:ℝ)) a → ∀ᶠ x in atTop, P₀ x (f x)) :
    ∀ᶠ x in atTop, ∀ i : StableField, (i.degree:ℝ) ≤ exp (a*x) → P₀ x i :=
  uniform_param _ (fun _ => Nat.cast_nonneg _) ha h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem uniform_nat {P₀ : ℝ → ℕ → Prop} (ha : 0 < a)
    (h : ∀ f : ℝ → ℕ, Rate (fun x => (f x:ℝ)) a → ∀ᶠ x in atTop, P₀ x (f x)) :
    ∀ᶠ x in atTop, ∀ i : ℕ, (i:ℝ) ≤ exp (a*x) → P₀ x i :=
  uniform_param _ (fun _ => Nat.cast_nonneg _) ha h


end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open Growth Project Passing
namespace Bounds
variable {ω ε C₀ c₀ ξ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem small_prices :
    ∀ᶠ x : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.001*x) →
      ∀ r : ℕ, (r:ℝ) ≤ exp (0.11*x) →
      let H := exp (2*x)
      let a := exp (5*x)
      let Z := exp (8*x)
      H+(shiftCost F H+(shiftCost F H+5))+1 ≤ a ∧
      F.degree*pivotPrice r a Z ≤ exp (12*x) ∧
      projPrice F r a Z ≤ exp (12*x) ∧
      (r:ℝ)*F.degree+1 ≤ a ∧
      frameCost F (F.degree*H) ≤ exp (20*x) := by
  apply uniform_field (by norm_num)
  intro F hf
  apply uniform_nat (by norm_num)
  intro r hr
  dsimp
  unfold shiftCost initialCost projPrice reducedPrice pivotPrice frameCost
  simp only [eventually_and]
  constructor
  · ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  constructor
  · ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  constructor
  · ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  constructor <;> ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem volume_bound :
    ∀ᶠ x : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.001*x) →
      ∀ r : ℕ, (r:ℝ) ≤ exp (0.11*x) → ∀ k : ℕ, (k:ℝ) ≤ exp (0.11*x) →
      rayPrice F r k (exp (2*x)) (exp (4*x)) (exp (5*x)) (exp (8*x)) + exp (0.11*x)
        ≤ exp (20*x) := by
  apply uniform_field (by norm_num)
  intro F hf
  apply uniform_nat (by norm_num)
  intro r hr
  apply uniform_nat (by norm_num)
  intro k hk
  unfold rayPrice volumePrice rayInput enlargement rounding reducedPrice pivotPrice frameCost
    wordPrice unionPrice
  ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))

end Bounds
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open Growth Project Passing
namespace Bounds
variable {ω ε C₀ c₀ ξ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem order_bounds :
    ∀ᶠ x : ℝ in atTop, ∀ G : StableField, (G.degree:ℝ) ≤ exp (0.001*x) →
      orderLimit G (exp (2*x)) ≤ big 0.11 x ∧
      alphLimit G (exp (12*x)+exp (2*x)) (exp (2*x)) ≤ exp (20*x) ∧
      (G.degree:ℝ)*(20*x)*128 ≤ exp (0.012*x) := by
  apply uniform_field (by norm_num)
  intro G hg
  have h1 : ∀ᶠ x in atTop,
      (2*(((G x).degree+1)*exp (2*x)+2)+1)*(2*exp 1+1) ≤ exp (3*x) := by ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h2 : ∀ᶠ x in atTop, ((G x).degree:ℝ)*(3*x) ≤ exp (0.11*x) := by ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h3 : ∀ᶠ x in atTop, alphLimit (G x) (exp (12*x)+exp (2*x)) (exp (2*x)) ≤ exp (20*x) := by
    unfold alphLimit
    ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h4 : ∀ᶠ x in atTop, ((G x).degree:ℝ)*(20*x)*128 ≤ exp (0.012*x) := by ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h1,h2,h3,h4] with x h1 h2 h3 h4
  refine ⟨?_,h3,h4⟩
  rw [orderLimit, ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) h1 _).trans
    (by rw [← exp_nat_mul]; exact exp_le_exp.mpr h2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem roster_bounds :
    ∀ᶠ x : ℝ in atTop, ∀ G : StableField, (G.degree:ℝ) ≤ exp (0.001*x) →
      ∀ U : Finset ℂ, (∀ u ∈ U, Limited G u (exp (2*x))) → (∀ u ∈ U, ‖u‖ = 1) →
      ((U.image (early G (exp (0.012*x)))).card:ℝ) ≤ big 0.11 x →
      Roster G U (exp (2*x)) (exp (0.012*x)) (exp (0.11*x)) (exp (12*x)) := by
  have he : ∀ᶠ x : ℝ in atTop, (exp (2*x)+1)*totalWeight ≤ big 0.11 x := by
    unfold big
    apply Rate.subpower _ (by norm_num : (0:ℝ) < 0.11)
    (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add)
  filter_upwards [order_bounds,he,eventually_ge_atTop 0] with x hx he hx' G hG U hu hv hh
  obtain ⟨h₁,h₂,h₃⟩ := hx G hG
  exact ⟨hu,hv,(exp_pos _).le,exp_pos _,(exp_pos _).le,hh,
    ⟨20*x,by positivity,h₂,h₃⟩,h₁,he⟩

end Bounds
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open Growth Project Passing
namespace Bounds
variable {ω ε C₀ c₀ ξ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Grouping (P U : Finset ℂ) (F : StableField) (ι : Type) [Fintype ι] [DecidableEq ι] (X : ℝ) :=
  Project.Setup P U F ι (exp (2*X)) (exp (0.11*X)) (exp (5*X)) (exp (8*X)) (exp (0.2*X))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev significant (P : Finset ℂ) (S : Finset Comparison) (X : ℝ) := used P S (exp (4*X))

structure Information (P : Finset ℂ) (S : Finset Comparison) (G : StableField) (X : ℝ) : Prop where
  degree : (G.degree:ℝ) ≤ exp (0.001*X)
  sub : S ⊆ Motion.all P
  height : ∀ c ∈ S, Limited G (rotation c) (exp (2*X))
  early_bound : ((S.image (early G (exp (0.012*X)) ∘ rotation)).card:ℝ) + 1 ≤ big 0.11 X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem build_setup :
    ∀ᶠ x : ℝ in atTop, ∀ (P : Finset ℂ) (S : Finset Comparison) (G : StableField) (Y : ℝ),
      Information P S G x → Y ≤ exp (0.11*x) → big 9 x < P.card → ∀ l : Layout P Y,
      ∃ F, F.K ≤ G.K ∧ F.degree ≤ G.degree ∧
        Source P (significant P S x) F (exp (2*x)) (exp (4*x)) ∧
        Nonempty (Grouping P (significant P S x) F (Fin l.r) x) := by
  have ha : ∀ᶠ x : ℝ in atTop, exp (2*x)+9 ≤ exp (5*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hh : ∀ᶠ x : ℝ in atTop, exp (0.11*x)*(101+exp (8*x)) ≤ exp (9*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [small_prices,roster_bounds,grows (by norm_num : (0:ℝ)<0.2) 10,
    grows (by norm_num : (0:ℝ)<5) 21,ha,hh,eventually_ge_atTop (0:ℝ)]
    with x h1 h2 h3 h4 h5 h6 hx P S G Y info hy hp l
  obtain ⟨F,hF,hd,hs⟩ := used_field info.sub (exp_pos (4*x)).le info.height (exp_pos _).le
  have hG := (Nat.cast_le.mpr hd).trans info.degree
  have hn : 0 ≤ Y := (Nat.cast_nonneg _).trans l.rank
  obtain ⟨o,ho⟩ := l.wide hn (exp_pos (8*x)).le (lt_of_le_of_lt
    (exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hy (by positivity)).trans h6)) hp)
  obtain ⟨p₀⟩ := Project.model F l.chart.β l.chart.M (exp (5*x)) (exp (8*x))
  have hr := l.rank.trans hy
  obtain ⟨h7,h8,h9,_⟩ := h1 F hG l.r hr
  have ht := h2 G info.degree _ (fun u h => used_limited info.height (exp_pos _).le h)
    (fun _ h => used_unit info.sub h) ((used_early P S G _ (exp (4*x))).trans info.early_bound)
  refine ⟨F,hF,hd,hs,⟨⟨l.chart,p₀,o,mt mem_short.mp (not_lt.mpr ho),l.k,l.small,
    l.doubling.trans hy,?_,l.cover.trans (exp_le_exp.mpr hy),
    l.upper.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hy) (Nat.cast_nonneg _)),
    G,_,_,ht,hs.height,h3,?_,?_,h4,h5,h7,?_,?_⟩⟩⟩
  · rwa [Fintype.card_fin]
  · gcongr; norm_num
  · gcongr; norm_num
  · rwa [Fintype.card_fin]
  · rwa [Fintype.card_fin]

end Bounds
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open Growth Project Passing
namespace Bounds
variable {ω ε C₀ c₀ ξ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def BoxReady (X : ℝ) := ∀ (P U : Finset ℂ) (F : StableField) (ι : Type)
      [Fintype ι] [DecidableEq ι] (q : Grouping P U F ι X), (F.degree:ℝ) ≤ exp (0.001*X) →
      Source P U F (exp (2*X)) (exp (4*X)) → ∀ ρ : ℝ, exp (-exp (0.11*X)) ≤ ρ →
      ρ*(P.card:ℝ)^2 ≤ q.links.card →
      ∃ Q ⊆ P, ρ*P.card ≤ Q.card ∧ Nonempty (BoxData Q F (exp (20*X)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem box_ready : ∀ᶠ x : ℝ in atTop, BoxReady x := by
  filter_upwards [small_prices,volume_bound,eventually_ge_atTop (0:ℝ)] with x h1 h2 hx
  intro P U F ι _ _ q hd hs ρ hr hp
  obtain ⟨_,_,_,ht,hf⟩ := h1 F hd _ q.rank
  have hv := h2 F hd _ q.rank _ q.doubling
  refine q.box ((exp_pos _).trans_le hr) hp hs (exp_pos _).le ?_ hf ?_ ?_
  · refine ht.trans ?_
    refine le_trans ?_ (add_one_le_exp _)
    unfold reducedPrice pivotPrice
    have : 0 ≤ (Fintype.card ι:ℝ)*(Fintype.card ι+(exp (5*x) + exp (8*x))) := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  · gcongr; norm_num
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith

end Bounds
end Erdos89.Rotation

end
end
